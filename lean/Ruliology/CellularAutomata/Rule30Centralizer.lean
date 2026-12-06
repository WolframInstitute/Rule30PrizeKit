module

public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift

/-!
# The centralizer of Rule 30: only shifts of its own iterates commute with it

Which cellular automata commute with Rule 30? A cellular automaton here is a map `G` on `Int → Bool` that commutes
with the shifts and reads a window of some radius `r` (`ShiftCommutes` and `OriginLocal r`, the two conditions of
`Rule30CurtisHedlundShift`). The white map commutes with Rule 30, the shifts do, and its iterates do. There is
nothing else, at any radius.

* `rule30_centralizer`: if `G` has radius `r` and `G ∘ stepCfg = stepCfg ∘ G`, then `G` is the white map or
  `G = shiftCfg d ∘ evolOp t` with `|d| + t ≤ r`. `rule30_centralizer_iff` is the statement in both directions
  (`shift_evol_commutes` and `shift_evol_ca` are the converse), and `shift_evol_unique` says that the map
  determines `d` and `t`.
* `rule30_symmetries_are_shifts`: an injective cellular automaton that commutes with Rule 30 is a shift. The
  symmetries of Rule 30 are the translations.
* `rule30_shift_no_roots`: if the `k`-th iterate of a cellular automaton is a shift of Rule 30, then `k = 1`. No
  shift of Rule 30 is the square, the cube, … of a cellular automaton. `rule30_no_roots` is the case of Rule 30
  itself.
* `rule30_centralizer_commutative`: two cellular automata that commute with Rule 30 commute with each other.
* `elementary_commuting_with_rule30`: among the 256 elementary rules exactly five commute with Rule 30, the rules
  0, 240, 204, 170 and 30.

Prior work. Coven, Hedlund and Rhodes (*The commuting block maps problem*, Trans. Amer. Math. Soc. 249 (1979)
113-138) study the maps that commute with a block map `x₀ + φ(x₁, …, x_k)`. Their Theorem 4.11: if `φ` contains
the product `x₁ ⋯ x_k`, every commuting map is, up to a shift, a sum of an odd number of iterates of the map.
Rule 30 read one cell to the right per tick is such a map, with `φ = x₁ + x₂ + x₁ x₂`. Their exact answers
(Theorems 5.3 and 6.11) are for `x₀ + (x₁ + δ₁) ⋯ (x_k + δ_k)`: the iterates alone for rules 120 and 225, every
odd sum for rules 180 and 210. Rule 30 is the complement of the rule 225 map and is not of that form. Rhodes
(*The sums of powers theorem for commuting block maps*, Trans. Amer. Math. Soc. 271 (1982) 225-236) extends the
exact answers to products over every `m`-th cell, which again leaves Rule 30 out, and proves that a block map of
a class that contains Rule 30 in this frame is not a power of another block map (his Theorem 2.6). His second
paper of that year (*The principal part of a block map*, J. Combin. Theory Ser. A 33 (1982) 48-64) is about
compositions, with no commuting assumed: by its Theorem 4.9, Rule 30 in this frame is not a composition of two
block maps unless one of them is the identity or the complement. It has no result on commuting maps.

What this module adds is that for Rule 30 the sum has one term, with a self-contained proof that does not pass
through sums of iterates. Of the consequences, the one about roots is known: it is the case of Rule 30 of
Rhodes's Theorem 2.6, and it follows from his Theorem 4.9 as well. It is proved here from the list. The one about symmetries also follows without the list, from step 1 below and
Ferguson's formula for the window of a composition (2.10 of the 1979 paper). The commutativity uses the list.

The proof reads Rule 30 one cell to the right per tick, `phi x j = x j xor (x (j + 1) or x (j + 2))`, on one-sided
sequences. A commuting automaton becomes a function `g` of the cells `0, …, n - 1` with
`g (phi x) = g x xor (g (sh x) or g (sh (sh x)))` (`LocalOn`, `Commutes`), and the claim is that `g` is white or
reads cell `i` of the `j`-th iterate of `phi`, with `i + 2 j < n` (`centralizer_one_sided`). Induction on `n`:

1. *The left end.* `phi` is linear in cell `0`, so the sensitivity of `g` to cell `0` is a function that `phi`
   leaves alone (`sens0_inv`), and such a function is constant (`inv_const`: every word is a `phi`-image, and
   behind a white cell `m + 1`, flipping cell `m + 2` flips cell `m` of the image and no earlier cell). So either
   `g` ignores cell `0`, and is a commuting function of `n - 1` cells read one cell on, or `g` is linear in
   cell `0`. This step is Theorem 2.12 of Coven, Hedlund and Rhodes for maps that are linear in the first
   variable, and `inv_const` is the case of Rule 30 of Ferguson's theorem (their 2.11).
2. *The right end.* Let `g` be linear in cell `0` and read `m + 2` cells, and let `ρ` be the sensitivity of `g` to
   its last cell. Rule 30 is not linear in its right cell, but `or` is linear in one input where the other is
   white. Flipping cell `m + 3` of `x` in the commutation relation therefore gives two laws: if cell `m + 2` of `x`
   is black and `g (sh x)` is white, then `ρ (sh (sh x))` is white (`rel_black`); if cell `m + 2` is white, then
   `ρ (phi x) = (not g (sh x)) and ρ (sh (sh x))` (`rel_white`). The second law would spread `ρ = white` from the
   white word to every word, so `ρ` is black at the white word (`rho_zero`). With the first law, `g` is then white
   on the black sequence (`ones_white`), as it is on the white one.
3. *Fibres.* If two sequences have the same image under `phi` and `g` agrees on them far to the right, `g` agrees
   on them, because the commutation relation determines `g` leftward (`fibre_merge`). Every word is joined in this
   way to the word of its fibre that ends in two white cells: continue both by tails that are eventually constant,
   one pair of tails for each value of the last two cells (`fibre_canon`). So `g = g₁ ∘ phi` for a function `g₁`
   of `m` cells, which again commutes with `phi` (`factor_through_phi`), and the induction closes.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Centralizer
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift

/-! ### 1. The one-sided frame -/

/-- Drop the first cell of a one-sided sequence. -/
def sh (x : Nat → Bool) : Nat → Bool := fun j => x (j + 1)

/-- Rule 30 read one cell to the right per tick: `phi x j = x j xor (x (j+1) or x (j+2))`. -/
def phi (x : Nat → Bool) : Nat → Bool := fun j => xor (x j) (x (j + 1) || x (j + 2))

/-- `phiN j` is `phi` applied `j` times. -/
def phiN : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, x => x
  | j + 1, x => phiN j (phi x)

/-- `shN k` is `sh` applied `k` times. -/
def shN : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, x => x
  | k + 1, x => sh (shN k x)

/-- Put one cell in front of a sequence. -/
def cons (b : Bool) (x : Nat → Bool) : Nat → Bool
  | 0 => b
  | j + 1 => x j

/-- The constant sequence. -/
def cst (c : Bool) : Nat → Bool := fun _ => c

/-- Flip cell `k`. -/
def flipAt (k : Nat) (x : Nat → Bool) : Nat → Bool := fun j => if j = k then !(x j) else x j

/-- `g` reads only the cells `0, …, n - 1`. -/
def LocalOn (n : Nat) (g : (Nat → Bool) → Bool) : Prop :=
  ∀ x y : Nat → Bool, (∀ i, i < n → x i = y i) → g x = g y

/-- The cellular automaton `x ↦ (j ↦ g (shN j x))` commutes with `phi`. -/
def Commutes (g : (Nat → Bool) → Bool) : Prop :=
  ∀ x : Nat → Bool, g (phi x) = xor (g x) (g (sh x) || g (sh (sh x)))

/-- Does flipping cell `k` change the value of `g`? -/
def sens (k : Nat) (g : (Nat → Bool) → Bool) (x : Nat → Bool) : Bool := xor (g x) (g (flipAt k x))

/-- The preimage of the first `m` cells under `phi` that is white from cell `m` on. -/
def canon : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, _ => cst false
  | m + 1, v => cons (xor (v 0) (canon m (sh v) 0 || canon m (sh v) 1)) (canon m (sh v))

/-- `x` on the cells `0, …, m + 1`, then `c`, then `d` for ever. -/
def glue (m : Nat) (x : Nat → Bool) (c d : Bool) : Nat → Bool :=
  fun i => if i < m + 2 then x i else if i = m + 2 then c else d

/-- Black on the cells `0, …, n - 1`, white after. -/
def ramp (n : Nat) : Nat → Bool := fun i => decide (i < n)

private theorem xor_cancel (a b : Bool) : xor (xor a b) b = a := by cases a <;> cases b <;> rfl

private theorem flipAt_ne {k j : Nat} {x : Nat → Bool} (h : j ≠ k) : flipAt k x j = x j := ite_eq_right h

private theorem flipAt_eq (k : Nat) (x : Nat → Bool) : flipAt k x k = !(x k) := ite_eq_left rfl

private theorem shN_apply : ∀ (k : Nat) (x : Nat → Bool) (j : Nat), shN k x j = x (j + k)
  | 0, _, _ => rfl
  | k + 1, x, j => by
    show shN k x (j + 1) = x (j + (k + 1))
    rw [shN_apply k x (j + 1)]
    exact congrArg x (by omega)

private theorem shN_phi : ∀ (k : Nat) (x : Nat → Bool), phi (shN k x) = shN k (phi x)
  | 0, _ => rfl
  | k + 1, x => by
    show sh (phi (shN k x)) = sh (shN k (phi x))
    rw [shN_phi k x]

private theorem phiN_sh : ∀ (j : Nat) (x : Nat → Bool), phiN j (sh x) = sh (phiN j x)
  | 0, _ => rfl
  | j + 1, x => phiN_sh j (phi x)

private theorem comm_zero {g : (Nat → Bool) → Bool} (hc : Commutes g) : g (cst false) = false := by
  have h : g (cst false) = xor (g (cst false)) (g (cst false) || g (cst false)) := hc (cst false)
  revert h
  generalize g (cst false) = a
  cases a <;> decide

private theorem canon_spec : ∀ (m : Nat) (v : Nat → Bool),
    (∀ i, i < m → phi (canon m v) i = v i) ∧ (∀ i, m ≤ i → canon m v i = false)
  | 0, _ => ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
  | m + 1, v => by
    obtain ⟨h1, h2⟩ := canon_spec m (sh v)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => exact xor_cancel (v 0) (canon m (sh v) 0 || canon m (sh v) 1)
      | succ i => exact h1 i (by omega)
    · cases i with
      | zero => omega
      | succ i => exact h2 i (by omega)

/-- Leftward determinism: the first `m` cells of `phi z` and the cells `m`, `m + 1` of `z` fix the cells
`0, …, m + 1` of `z`. -/
private theorem phi_fibre_unique : ∀ (m : Nat) (z z' : Nat → Bool),
    (∀ i, i < m → phi z i = phi z' i) → z m = z' m → z (m + 1) = z' (m + 1) →
    ∀ i, i < m + 2 → z i = z' i
  | 0, _, _, _, h0, h1 => fun i hi => by
    have hi' : i = 0 ∨ i = 1 := by omega
    rcases hi' with h | h
    · rw [h]; exact h0
    · rw [h]; exact h1
  | m + 1, z, z', hP, h0, h1 => fun i _ => by
    have ih := phi_fibre_unique m (sh z) (sh z') (fun i hi => hP (i + 1) (by omega)) h0 h1
    cases i with
    | zero =>
      have e1 : z 1 = z' 1 := ih 0 (by omega)
      have e2 : z 2 = z' 2 := ih 1 (by omega)
      have e0 : phi z 0 = phi z' 0 := hP 0 (by omega)
      have hz : z 0 = xor (phi z 0) (z 1 || z 2) := (xor_cancel (z 0) (z 1 || z 2)).symm
      have hz' : z' 0 = xor (phi z' 0) (z' 1 || z' 2) := (xor_cancel (z' 0) (z' 1 || z' 2)).symm
      rw [hz, hz', e0, e1, e2]
    | succ i => exact ih i (by omega)

private theorem local_of_flip {n : Nat} {s : (Nat → Bool) → Bool} (hl : LocalOn (n + 1) s)
    (hf : ∀ x, s (flipAt n x) = s x) : LocalOn n s := by
  intro x y hxy
  by_cases hm : x n = y n
  · exact hl x y (fun i hi => by
      by_cases h : i < n
      · exact hxy i h
      · have hin : i = n := by omega
        rw [hin]; exact hm)
  · have hf' : s (flipAt n x) = s y := hl _ _ (fun i hi => by
      by_cases h : i < n
      · rw [flipAt_ne (show i ≠ n by omega)]; exact hxy i h
      · have hin : i = n := by omega
        rw [hin, flipAt_eq]
        revert hm
        generalize x n = a
        generalize y n = b
        cases a <;> cases b <;> decide)
    exact (hf x).symm.trans hf'

/-! ### 2. Functions that `phi` leaves alone are constant -/

private theorem flip_invariant {m : Nat} {s : (Nat → Bool) → Bool} (hl : LocalOn (m + 1) s)
    (hi : ∀ x, s (phi x) = s x) (u : Nat → Bool) : s (flipAt m u) = s u := by
  obtain ⟨h1, h2⟩ := canon_spec (m + 1) u
  have hw1 : canon (m + 1) u (m + 1) = false := h2 (m + 1) (Nat.le_refl _)
  have hw2 : canon (m + 1) u (m + 2) = false := h2 (m + 2) (by omega)
  have e1 : s (flipAt (m + 2) (canon (m + 1) u)) = s (canon (m + 1) u) :=
    hl _ _ (fun i hi => flipAt_ne (show i ≠ m + 2 by omega))
  have e2 : s (phi (canon (m + 1) u)) = s u := hl _ _ h1
  have e3 : s (phi (flipAt (m + 2) (canon (m + 1) u))) = s (flipAt m u) := by
    refine hl _ _ (fun i hi => ?_)
    show xor (flipAt (m + 2) (canon (m + 1) u) i)
        (flipAt (m + 2) (canon (m + 1) u) (i + 1) || flipAt (m + 2) (canon (m + 1) u) (i + 2)) = flipAt m u i
    rw [flipAt_ne (show i ≠ m + 2 by omega), flipAt_ne (show i + 1 ≠ m + 2 by omega)]
    by_cases him : i = m
    · rw [him, flipAt_eq, flipAt_eq, hw1, hw2, ← h1 m (by omega)]
      show xor (canon (m + 1) u m) (false || !false) =
        !(xor (canon (m + 1) u m) (canon (m + 1) u (m + 1) || canon (m + 1) u (m + 2)))
      rw [hw1, hw2]
      generalize canon (m + 1) u m = a
      cases a <;> rfl
    · rw [flipAt_ne (show i + 2 ≠ m + 2 by omega), flipAt_ne him]
      exact h1 i hi
  exact e3.symm.trans ((hi _).trans (e1.trans ((hi _).symm.trans e2)))

private theorem inv_const : ∀ (n : Nat) (s : (Nat → Bool) → Bool), LocalOn n s →
    (∀ x, s (phi x) = s x) → ∀ x y, s x = s y
  | 0, _, hl, _ => fun x y => hl x y (fun i hi => absurd hi (Nat.not_lt_zero i))
  | m + 1, s, hl, hi => inv_const m s (local_of_flip hl (flip_invariant hl hi)) hi

/-! ### 3. The left end: `g` ignores cell `0` or is linear in it -/

private theorem phi_flip0 (x : Nat → Bool) : phi (flipAt 0 x) = flipAt 0 (phi x) := by
  funext i
  cases i with
  | zero =>
    show xor (flipAt 0 x 0) (flipAt 0 x 1 || flipAt 0 x 2) = flipAt 0 (phi x) 0
    rw [flipAt_eq, flipAt_eq, flipAt_ne (show 1 ≠ 0 by decide), flipAt_ne (show 2 ≠ 0 by decide)]
    show xor (!(x 0)) (x 1 || x 2) = !(xor (x 0) (x 1 || x 2))
    generalize x 0 = a
    generalize (x 1 || x 2) = b
    cases a <;> cases b <;> rfl
  | succ i =>
    show xor (flipAt 0 x (i + 1)) (flipAt 0 x (i + 2) || flipAt 0 x (i + 3)) = flipAt 0 (phi x) (i + 1)
    rw [flipAt_ne (show i + 1 ≠ 0 by omega), flipAt_ne (show i + 2 ≠ 0 by omega),
      flipAt_ne (show i + 3 ≠ 0 by omega), flipAt_ne (show i + 1 ≠ 0 by omega)]
    rfl

private theorem sens_local {n k : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn n g) :
    LocalOn n (sens k g) := by
  intro x y h
  have e1 : g x = g y := hl x y h
  have e2 : g (flipAt k x) = g (flipAt k y) := hl _ _ (fun i hi => by
    by_cases hik : i = k
    · have hk : x k = y k := by rw [← hik]; exact h i hi
      rw [hik, flipAt_eq, flipAt_eq, hk]
    · rw [flipAt_ne hik, flipAt_ne hik]; exact h i hi)
  show xor (g x) (g (flipAt k x)) = xor (g y) (g (flipAt k y))
  rw [e1, e2]

private theorem sens0_inv {g : (Nat → Bool) → Bool} (hc : Commutes g) (x : Nat → Bool) :
    sens 0 g (phi x) = sens 0 g x := by
  have c1 := hc x
  have c2 := hc (flipAt 0 x)
  have e : sh (flipAt 0 x) = sh x := funext (fun i => flipAt_ne (show i + 1 ≠ 0 by omega))
  rw [phi_flip0, e] at c2
  show xor (g (phi x)) (g (flipAt 0 (phi x))) = xor (g x) (g (flipAt 0 x))
  rw [c1, c2]
  generalize g x = a
  generalize g (flipAt 0 x) = b
  generalize (g (sh x) || g (sh (sh x))) = c
  cases a <;> cases b <;> cases c <;> rfl

private theorem dep_of_not_local {n : Nat} {g : (Nat → Bool) → Bool} (hn : ¬ LocalOn n g)
    (hl : LocalOn (n + 1) g) : ∃ x, sens n g x = true := by
  refine Classical.byContradiction (fun hne => hn (local_of_flip hl (fun x => ?_)))
  cases hs : sens n g x with
  | true => exact absurd ⟨x, hs⟩ hne
  | false =>
    have hs' : xor (g x) (g (flipAt n x)) = false := hs
    revert hs'
    generalize g x = a
    generalize g (flipAt n x) = b
    cases a <;> cases b <;> decide

/-! ### 4. The right end -/

private theorem rho_local {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g) :
    LocalOn (m + 1) (sens (m + 1) g) := by
  refine local_of_flip (sens_local hl) (fun x => ?_)
  show xor (g (flipAt (m + 1) x)) (g (flipAt (m + 1) (flipAt (m + 1) x))) = xor (g x) (g (flipAt (m + 1) x))
  have e : flipAt (m + 1) (flipAt (m + 1) x) = x := by
    funext i
    by_cases h : i = m + 1
    · rw [h, flipAt_eq, flipAt_eq]
      generalize x (m + 1) = a
      cases a <;> rfl
    · rw [flipAt_ne h, flipAt_ne h]
  rw [e]
  exact Bool.xor_comm _ _

private theorem flip_far {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g) (hc : Commutes g)
    (x : Nat → Bool) :
    g (phi (flipAt (m + 3) x)) = xor (g x) (g (sh x) || g (flipAt (m + 1) (sh (sh x)))) := by
  have c := hc (flipAt (m + 3) x)
  have e1 : g (flipAt (m + 3) x) = g x := hl _ _ (fun i hi => flipAt_ne (show i ≠ m + 3 by omega))
  have e2 : g (sh (flipAt (m + 3) x)) = g (sh x) :=
    hl _ _ (fun i hi => flipAt_ne (show i + 1 ≠ m + 3 by omega))
  have e3 : sh (sh (flipAt (m + 3) x)) = flipAt (m + 1) (sh (sh x)) := by
    funext i
    show flipAt (m + 3) x (i + 2) = flipAt (m + 1) (sh (sh x)) i
    by_cases h : i = m + 1
    · rw [h]
      show flipAt (m + 3) x (m + 3) = flipAt (m + 1) (sh (sh x)) (m + 1)
      rw [flipAt_eq, flipAt_eq]
      rfl
    · rw [flipAt_ne (show i + 2 ≠ m + 3 by omega), flipAt_ne h]
      rfl
  rw [e1, e2, e3] at c
  exact c

private theorem flip_far_black {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g)
    (x : Nat → Bool) (hx : x (m + 2) = true) : g (phi (flipAt (m + 3) x)) = g (phi x) := by
  refine hl _ _ (fun i hi => ?_)
  show xor (flipAt (m + 3) x i) (flipAt (m + 3) x (i + 1) || flipAt (m + 3) x (i + 2)) =
    xor (x i) (x (i + 1) || x (i + 2))
  rw [flipAt_ne (show i ≠ m + 3 by omega), flipAt_ne (show i + 1 ≠ m + 3 by omega)]
  by_cases h : i = m + 1
  · rw [h]
    show xor (x (m + 1)) (x (m + 2) || flipAt (m + 3) x (m + 3)) = xor (x (m + 1)) (x (m + 2) || x (m + 3))
    rw [hx]
    rfl
  · rw [flipAt_ne (show i + 2 ≠ m + 3 by omega)]

private theorem flip_far_white {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g)
    (x : Nat → Bool) (hx : x (m + 2) = false) :
    g (phi (flipAt (m + 3) x)) = g (flipAt (m + 1) (phi x)) := by
  refine hl _ _ (fun i hi => ?_)
  show xor (flipAt (m + 3) x i) (flipAt (m + 3) x (i + 1) || flipAt (m + 3) x (i + 2)) =
    flipAt (m + 1) (phi x) i
  rw [flipAt_ne (show i ≠ m + 3 by omega), flipAt_ne (show i + 1 ≠ m + 3 by omega)]
  by_cases h : i = m + 1
  · rw [h]
    show xor (x (m + 1)) (x (m + 2) || flipAt (m + 3) x (m + 3)) = flipAt (m + 1) (phi x) (m + 1)
    rw [flipAt_eq, flipAt_eq]
    show xor (x (m + 1)) (x (m + 2) || !(x (m + 3))) = !(xor (x (m + 1)) (x (m + 2) || x (m + 3)))
    rw [hx]
    generalize x (m + 1) = a
    generalize x (m + 3) = b
    cases a <;> cases b <;> rfl
  · rw [flipAt_ne (show i + 2 ≠ m + 3 by omega), flipAt_ne h]
    rfl

/-- Cell `m + 2` black: if `g` is white one cell on, the last cell does not matter two cells on. -/
private theorem rel_black {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g) (hc : Commutes g)
    (x : Nat → Bool) (hx : x (m + 2) = true) (hg : g (sh x) = false) :
    sens (m + 1) g (sh (sh x)) = false := by
  have c := hc x
  have c' := flip_far hl hc x
  rw [flip_far_black hl x hx, c, hg] at c'
  show xor (g (sh (sh x))) (g (flipAt (m + 1) (sh (sh x)))) = false
  revert c'
  generalize g x = a
  generalize g (sh (sh x)) = b
  generalize g (flipAt (m + 1) (sh (sh x))) = d
  cases a <;> cases b <;> cases d <;> decide

/-- Cell `m + 2` white: the sensitivity of `g` to its last cell passes through `phi`. -/
private theorem rel_white {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g) (hc : Commutes g)
    (x : Nat → Bool) (hx : x (m + 2) = false) :
    sens (m + 1) g (phi x) = (!g (sh x) && sens (m + 1) g (sh (sh x))) := by
  have c := hc x
  have c' := flip_far hl hc x
  rw [flip_far_white hl x hx] at c'
  show xor (g (phi x)) (g (flipAt (m + 1) (phi x))) =
    (!g (sh x) && xor (g (sh (sh x))) (g (flipAt (m + 1) (sh (sh x)))))
  rw [c, c']
  generalize g x = a
  generalize g (sh x) = b
  generalize g (sh (sh x)) = d
  generalize g (flipAt (m + 1) (sh (sh x))) = e
  cases a <;> cases b <;> cases d <;> cases e <;> rfl

private theorem cons_flip (u : Nat → Bool) : cons true u = flipAt 0 (cons false u) := by
  funext i
  cases i with
  | zero => exact (flipAt_eq 0 (cons false u)).symm
  | succ i => exact (flipAt_ne (show i + 1 ≠ 0 by omega)).symm

private theorem exists_cons_white {g : (Nat → Bool) → Bool} (hlp : ∀ x, g (flipAt 0 x) = !g x)
    (u : Nat → Bool) : ∃ b, g (cons b u) = false := by
  cases h : g (cons false u) with
  | false => exact ⟨false, h⟩
  | true => exact ⟨true, (congrArg g (cons_flip u)).trans ((hlp _).trans (congrArg not h))⟩

private theorem rho_black {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g) (hc : Commutes g)
    (hlp : ∀ x, g (flipAt 0 x) = !g x) (u : Nat → Bool) (hu : u m = true) :
    sens (m + 1) g u = false := by
  obtain ⟨b, hb⟩ := exists_cons_white hlp u
  exact rel_black hl hc (cons false (cons b u)) hu hb

private theorem rho_zero {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g) (hc : Commutes g)
    (hdep : ∃ x, sens (m + 1) g x = true) : sens (m + 1) g (cst false) = true := by
  cases h0 : sens (m + 1) g (cst false) with
  | true => rfl
  | false =>
    exfalso
    have hrl := rho_local hl
    have Q : ∀ k, k ≤ m + 1 → ∀ u : Nat → Bool, (∀ i, k ≤ i → i ≤ m → u i = false) →
        sens (m + 1) g u = false := by
      intro k
      induction k with
      | zero =>
        intro _ u hu
        exact (hrl u (cst false) (fun i hi => hu i (Nat.zero_le i) (by omega))).trans h0
      | succ k ih =>
        intro hk u hu
        obtain ⟨hz1, hz2⟩ := canon_spec (k + 1) u
        have hx : canon (k + 1) u (m + 2) = false := hz2 (m + 2) (by omega)
        have hq : sens (m + 1) g (sh (sh (canon (k + 1) u))) = false :=
          ih (by omega) _ (fun i hi _ => hz2 (i + 2) (by omega))
        have hs := rel_white hl hc (canon (k + 1) u) hx
        rw [hq, Bool.and_false] at hs
        refine (hrl u (phi (canon (k + 1) u)) (fun i hi => ?_)).trans hs
        by_cases hik : i < k + 1
        · exact (hz1 i hik).symm
        · have hui : u i = false := hu i (by omega) (by omega)
          show u i = xor (canon (k + 1) u i) (canon (k + 1) u (i + 1) || canon (k + 1) u (i + 2))
          rw [hui, hz2 i (by omega), hz2 (i + 1) (by omega), hz2 (i + 2) (by omega)]
          rfl
    obtain ⟨x1, hx1⟩ := hdep
    have h := Q (m + 1) (Nat.le_refl _) x1 (fun i hi1 hi2 => by omega)
    rw [h] at hx1
    exact absurd hx1 (by decide)

private theorem ones_white {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g) (hc : Commutes g)
    (hlp : ∀ x, g (flipAt 0 x) = !g x) (hdep : ∃ x, sens (m + 1) g x = true) : g (cst true) = false := by
  have hL := rho_zero hl hc hdep
  have hx : ramp (m + 2) (m + 2) = false := decide_eq_false (Nat.lt_irrefl _)
  have hs := rel_white hl hc (ramp (m + 2)) hx
  have hP : sens (m + 1) g (phi (ramp (m + 2))) = sens (m + 1) g (cst false) :=
    rho_local hl _ _ (fun i hi => by
      show xor (decide (i < m + 2)) (decide (i + 1 < m + 2) || decide (i + 2 < m + 2)) = false
      rw [decide_eq_true (show i < m + 2 by omega), decide_eq_true (show i + 1 < m + 2 by omega)]
      rfl)
  rw [hP, hL] at hs
  have hg : g (sh (ramp (m + 2))) = false := by
    revert hs
    generalize g (sh (ramp (m + 2))) = a
    generalize sens (m + 1) g (sh (sh (ramp (m + 2)))) = b
    cases a <;> cases b <;> decide
  have hr : xor (g (sh (ramp (m + 2)))) (g (flipAt (m + 1) (sh (ramp (m + 2))))) = false :=
    rho_black hl hc hlp (sh (ramp (m + 2))) (decide_eq_true (show m + 1 < m + 2 by omega))
  rw [hg] at hr
  have hf : g (flipAt (m + 1) (sh (ramp (m + 2)))) = false := by
    revert hr
    generalize g (flipAt (m + 1) (sh (ramp (m + 2)))) = a
    cases a <;> decide
  refine (hl _ _ (fun i hi => ?_)).trans hf
  by_cases h : i = m + 1
  · rw [h, flipAt_eq]
    show true = !(decide (m + 1 + 1 < m + 2))
    rw [decide_eq_false (show ¬ (m + 1 + 1 < m + 2) by omega)]
    rfl
  · rw [flipAt_ne h]
    show true = decide (i + 1 < m + 2)
    rw [decide_eq_true (show i + 1 < m + 2 by omega)]

/-! ### 5. Fibres of `phi` -/

/-- Two sequences with the same image under `phi`, on which `g` agrees far to the right, have the same `g`:
the commutation relation determines `g` leftward. -/
private theorem fibre_merge {g : (Nat → Bool) → Bool} (hc : Commutes g) (x x' : Nat → Bool)
    (hP : ∀ i, phi x i = phi x' i) (N : Nat) (hN : ∀ k, N ≤ k → g (shN k x) = g (shN k x')) :
    g x = g x' := by
  have hPe : phi x = phi x' := funext hP
  have key : ∀ d k, N ≤ k + d → g (shN k x) = g (shN k x') := by
    intro d
    induction d with
    | zero => intro k hk; exact hN k hk
    | succ d ih =>
      intro k hk
      have h1 : g (sh (shN k x)) = g (sh (shN k x')) := ih (k + 1) (by omega)
      have h2 : g (sh (sh (shN k x))) = g (sh (sh (shN k x'))) := ih (k + 2) (by omega)
      have c := hc (shN k x)
      have c' := hc (shN k x')
      have e : phi (shN k x) = phi (shN k x') := by rw [shN_phi, shN_phi, hPe]
      rw [e, c', h1, h2] at c
      revert c
      generalize g (shN k x) = a
      generalize g (shN k x') = b
      generalize (g (sh (shN k x')) || g (sh (sh (shN k x')))) = e'
      cases a <;> cases b <;> cases e' <;> decide
  exact key N 0 (by omega)

private theorem tail_white {g : (Nat → Bool) → Bool} (h0 : g (cst false) = false) (h1 : g (cst true) = false)
    (x : Nat → Bool) (N : Nat) (c : Bool) (hx : ∀ i, N ≤ i → x i = c) (k : Nat) (hk : N ≤ k) :
    g (shN k x) = false := by
  have e : shN k x = cst c := funext (fun j => by rw [shN_apply]; exact hx _ (by omega))
  rw [e]
  cases c
  · exact h0
  · exact h1

private theorem glue_lt {m : Nat} {x : Nat → Bool} {c d : Bool} {i : Nat} (h : i < m + 2) :
    glue m x c d i = x i := ite_eq_left h

private theorem glue_eq (m : Nat) (x : Nat → Bool) (c d : Bool) : glue m x c d (m + 2) = c := by
  show (if m + 2 < m + 2 then x (m + 2) else if m + 2 = m + 2 then c else d) = c
  rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]

private theorem glue_gt {m : Nat} {x : Nat → Bool} {c d : Bool} {i : Nat} (h : m + 3 ≤ i) :
    glue m x c d i = d := by
  show (if i < m + 2 then x i else if i = m + 2 then c else d) = d
  rw [ite_eq_right (show ¬ i < m + 2 by omega), ite_eq_right (show ¬ i = m + 2 by omega)]

/-- `g` takes the same value on a word and on the word of its `phi`-fibre that ends in two white cells. -/
private theorem fibre_canon {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g) (hc : Commutes g)
    (h0 : g (cst false) = false) (h1 : g (cst true) = false) (x z : Nat → Bool) (a b : Bool)
    (ha : x m = a) (hb : x (m + 1) = b) (hP : ∀ i, i < m → phi z i = phi x i)
    (hzm : z m = false) (hzm1 : z (m + 1) = false) : g x = g z := by
  have e1 : g x = g (glue m x a (a && b)) := hl _ _ (fun i hi => (glue_lt hi).symm)
  have e2 : g z = g (glue m z (!a && b) (xor a b)) := hl _ _ (fun i hi => (glue_lt hi).symm)
  refine e1.trans (Eq.trans ?_ e2.symm)
  refine fibre_merge hc _ _ (fun i => ?_) (m + 3) (fun k hk => ?_)
  · by_cases c1 : i < m
    · show xor (glue m x a (a && b) i) (glue m x a (a && b) (i + 1) || glue m x a (a && b) (i + 2)) =
        xor (glue m z (!a && b) (xor a b) i)
          (glue m z (!a && b) (xor a b) (i + 1) || glue m z (!a && b) (xor a b) (i + 2))
      rw [glue_lt (show i < m + 2 by omega), glue_lt (show i + 1 < m + 2 by omega),
        glue_lt (show i + 2 < m + 2 by omega), glue_lt (show i < m + 2 by omega),
        glue_lt (show i + 1 < m + 2 by omega), glue_lt (show i + 2 < m + 2 by omega)]
      exact (hP i c1).symm
    · by_cases c2 : i = m
      · rw [c2]
        show xor (glue m x a (a && b) m) (glue m x a (a && b) (m + 1) || glue m x a (a && b) (m + 2)) =
          xor (glue m z (!a && b) (xor a b) m)
            (glue m z (!a && b) (xor a b) (m + 1) || glue m z (!a && b) (xor a b) (m + 2))
        rw [glue_lt (show m < m + 2 by omega), glue_lt (show m + 1 < m + 2 by omega), glue_eq,
          glue_lt (show m < m + 2 by omega), glue_lt (show m + 1 < m + 2 by omega), glue_eq,
          ha, hb, hzm, hzm1]
        cases a <;> cases b <;> rfl
      · by_cases c3 : i = m + 1
        · rw [c3]
          show xor (glue m x a (a && b) (m + 1)) (glue m x a (a && b) (m + 2) || glue m x a (a && b) (m + 3)) =
            xor (glue m z (!a && b) (xor a b) (m + 1))
              (glue m z (!a && b) (xor a b) (m + 2) || glue m z (!a && b) (xor a b) (m + 3))
          rw [glue_lt (show m + 1 < m + 2 by omega), glue_eq, glue_gt (show m + 3 ≤ m + 3 by omega),
            glue_lt (show m + 1 < m + 2 by omega), glue_eq, glue_gt (show m + 3 ≤ m + 3 by omega),
            hb, hzm1]
          cases a <;> cases b <;> rfl
        · by_cases c4 : i = m + 2
          · rw [c4]
            show xor (glue m x a (a && b) (m + 2)) (glue m x a (a && b) (m + 3) || glue m x a (a && b) (m + 4)) =
              xor (glue m z (!a && b) (xor a b) (m + 2))
                (glue m z (!a && b) (xor a b) (m + 3) || glue m z (!a && b) (xor a b) (m + 4))
            rw [glue_eq, glue_gt (show m + 3 ≤ m + 3 by omega), glue_gt (show m + 3 ≤ m + 4 by omega),
              glue_eq, glue_gt (show m + 3 ≤ m + 3 by omega), glue_gt (show m + 3 ≤ m + 4 by omega)]
            cases a <;> cases b <;> rfl
          · show xor (glue m x a (a && b) i) (glue m x a (a && b) (i + 1) || glue m x a (a && b) (i + 2)) =
              xor (glue m z (!a && b) (xor a b) i)
                (glue m z (!a && b) (xor a b) (i + 1) || glue m z (!a && b) (xor a b) (i + 2))
            rw [glue_gt (show m + 3 ≤ i by omega), glue_gt (show m + 3 ≤ i + 1 by omega),
              glue_gt (show m + 3 ≤ i + 2 by omega), glue_gt (show m + 3 ≤ i by omega),
              glue_gt (show m + 3 ≤ i + 1 by omega), glue_gt (show m + 3 ≤ i + 2 by omega)]
            cases a <;> cases b <;> rfl
  · rw [tail_white h0 h1 _ (m + 3) (a && b) (fun i hi => glue_gt hi) k hk,
      tail_white h0 h1 _ (m + 3) (xor a b) (fun i hi => glue_gt hi) k hk]

/-- The main step: a commuting `g` on `m + 2` cells that is linear in its first cell and reads its last
one is `g₁ ∘ phi` for a commuting `g₁` on `m` cells. -/
private theorem factor_through_phi {m : Nat} {g : (Nat → Bool) → Bool} (hl : LocalOn (m + 2) g)
    (hc : Commutes g) (hlp : ∀ x, g (flipAt 0 x) = !g x) (hdep : ∃ x, sens (m + 1) g x = true) :
    LocalOn m (fun v => g (canon m v)) ∧ Commutes (fun v => g (canon m v)) ∧
      ∀ x, g x = g (canon m (phi x)) := by
  have h0 := comm_zero hc
  have h1 := ones_white hl hc hlp hdep
  have hfac : ∀ x, g x = g (canon m (phi x)) := fun x =>
    fibre_canon hl hc h0 h1 x (canon m (phi x)) (x m) (x (m + 1)) rfl rfl
      (canon_spec m (phi x)).1 ((canon_spec m (phi x)).2 m (Nat.le_refl m))
      ((canon_spec m (phi x)).2 (m + 1) (by omega))
  have hloc1 : ∀ v v' : Nat → Bool, (∀ i, i < m → v i = v' i) → g (canon m v) = g (canon m v') := by
    intro v v' h
    refine hl _ _ (phi_fibre_unique m _ _ (fun i hi => ?_) ?_ ?_)
    · rw [(canon_spec m v).1 i hi, (canon_spec m v').1 i hi]; exact h i hi
    · rw [(canon_spec m v).2 m (Nat.le_refl m), (canon_spec m v').2 m (Nat.le_refl m)]
    · rw [(canon_spec m v).2 (m + 1) (by omega), (canon_spec m v').2 (m + 1) (by omega)]
  refine ⟨hloc1, fun v => ?_, hfac⟩
  show g (canon m (phi v)) = xor (g (canon m v)) (g (canon m (sh v)) || g (canon m (sh (sh v))))
  have hz := (canon_spec (m + 2) v).1
  have t1 : g (canon m (phi v)) = g (canon m (phi (phi (canon (m + 2) v)))) := hloc1 _ _ (fun i hi => by
    show xor (v i) (v (i + 1) || v (i + 2)) =
      xor (phi (canon (m + 2) v) i) (phi (canon (m + 2) v) (i + 1) || phi (canon (m + 2) v) (i + 2))
    rw [hz i (by omega), hz (i + 1) (by omega), hz (i + 2) (by omega)])
  have t4 : g (canon (m + 2) v) = g (canon m v) :=
    (hfac _).trans (hloc1 _ _ (fun i hi => hz i (by omega)))
  have t5 : g (sh (canon (m + 2) v)) = g (canon m (sh v)) :=
    (hfac _).trans (hloc1 _ _ (fun i hi => hz (i + 1) (by omega)))
  have t6 : g (sh (sh (canon (m + 2) v))) = g (canon m (sh (sh v))) :=
    (hfac _).trans (hloc1 _ _ (fun i hi => hz (i + 2) (by omega)))
  rw [t1, ← hfac (phi (canon (m + 2) v)), hc (canon (m + 2) v), t4, t5, t6]

/-! ### 6. The one-sided theorem -/

private theorem centralizer_aux : ∀ (N n : Nat), n < N → ∀ g : (Nat → Bool) → Bool, LocalOn n g →
    Commutes g → (∀ x, g x = false) ∨ ∃ i j, i + 2 * j < n ∧ ∀ x, g x = phiN j x i := by
  intro N
  induction N with
  | zero => intro n hn; exact absurd hn (Nat.not_lt_zero n)
  | succ N ih =>
    intro n hn g hl hc
    have h0 := comm_zero hc
    cases n with
    | zero =>
      exact Or.inl (fun x => (hl x (cst false) (fun i hi => absurd hi (Nat.not_lt_zero i))).trans h0)
    | succ n =>
      by_cases hln : LocalOn n g
      · rcases ih n (by omega) g hln hc with h | ⟨i, j, hij, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, j, by omega, h⟩
      · have hdep := dep_of_not_local hln hl
        have hconst := inv_const (n + 1) (sens 0 g) (sens_local hl) (sens0_inv hc)
        cases hs : sens 0 g (cst false) with
        | false =>
          have hig : ∀ x, g (flipAt 0 x) = g x := fun x => by
            have h : xor (g x) (g (flipAt 0 x)) = false := (hconst x (cst false)).trans hs
            revert h
            generalize g x = a
            generalize g (flipAt 0 x) = b
            cases a <;> cases b <;> decide
          have hfac : ∀ x, g x = g (cons false (sh x)) := fun x => by
            cases hx : x 0 with
            | false =>
              refine congrArg g (funext (fun i => ?_))
              cases i with
              | zero => exact hx
              | succ i => rfl
            | true =>
              refine (hig x).symm.trans (congrArg g (funext (fun i => ?_)))
              cases i with
              | zero => exact (flipAt_eq 0 x).trans (congrArg not hx)
              | succ i => exact flipAt_ne (show i + 1 ≠ 0 by omega)
          have hl1 : LocalOn n (fun y => g (cons false y)) := fun v v' h =>
            hl _ _ (fun i hi => by
              cases i with
              | zero => rfl
              | succ i => exact h i (by omega))
          have hc1 : Commutes (fun y => g (cons false y)) := fun y => by
            have c := hc (cons false y)
            have a1 := hfac (phi (cons false y))
            have a2 := hfac y
            have a3 := hfac (sh y)
            show g (cons false (phi y)) =
              xor (g (cons false y)) (g (cons false (sh y)) || g (cons false (sh (sh y))))
            rw [← a2, ← a3]
            exact a1.symm.trans c
          rcases ih n (by omega) _ hl1 hc1 with h | ⟨i, j, hij, h⟩
          · exact Or.inl (fun x => (hfac x).trans (h (sh x)))
          · refine Or.inr ⟨i + 1, j, by omega, fun x => ?_⟩
            have h' : g (cons false (sh x)) = phiN j (sh x) i := h (sh x)
            exact (hfac x).trans (h'.trans (congrFun (phiN_sh j x) i))
        | true =>
          have hlp : ∀ x, g (flipAt 0 x) = !g x := fun x => by
            have h : xor (g x) (g (flipAt 0 x)) = true := (hconst x (cst false)).trans hs
            revert h
            generalize g x = a
            generalize g (flipAt 0 x) = b
            cases a <;> cases b <;> decide
          cases n with
          | zero =>
            refine Or.inr ⟨0, 0, by omega, fun x => ?_⟩
            show g x = x 0
            cases hx : x 0 with
            | false =>
              exact (hl x (cst false) (fun i hi => by
                have hi0 : i = 0 := by omega
                rw [hi0]; exact hx)).trans h0
            | true =>
              have e : g x = g (flipAt 0 (cst false)) := hl _ _ (fun i hi => by
                have hi0 : i = 0 := by omega
                rw [hi0, flipAt_eq]; exact hx)
              exact e.trans ((hlp _).trans (congrArg not h0))
          | succ m =>
            obtain ⟨hl1, hc1, hfac⟩ := factor_through_phi hl hc hlp hdep
            rcases ih m (by omega) _ hl1 hc1 with h | ⟨i, j, hij, h⟩
            · exact Or.inl (fun x => (hfac x).trans (h (phi x)))
            · exact Or.inr ⟨i, j + 1, by omega, fun x => (hfac x).trans (h (phi x))⟩

/-- **The centralizer of Rule 30, one-sided form.** A function of the first `n` cells whose cellular
automaton commutes with `phi` is identically white, or reads cell `i` of the `j`-th iterate of `phi` for
some `i + 2 j < n`. -/
theorem centralizer_one_sided (n : Nat) (g : (Nat → Bool) → Bool) (hl : LocalOn n g) (hc : Commutes g) :
    (∀ x, g x = false) ∨ ∃ i j, i + 2 * j < n ∧ ∀ x, g x = phiN j x i :=
  centralizer_aux (n + 1) n (Nat.lt_succ_self n) g hl hc

/-! ### 7. Cellular automata on `Int → Bool` -/

/-- A one-sided sequence placed with its cell `0` at position `-r`. -/
def emb (r : Nat) (y : Nat → Bool) : Int → Bool := fun i => y (i + (r : Int)).toNat

/-- The local function of `G` read through the window `[-r, r]`. -/
def trace (r : Nat) (G : (Int → Bool) → (Int → Bool)) : (Nat → Bool) → Bool := fun y => G (emb r y) 0

private theorem trace_local {r : Nat} {G : (Int → Bool) → (Int → Bool)} (hloc : OriginLocal r G) :
    LocalOn (2 * r + 1) (trace r G) := by
  intro y y' h
  refine hloc _ _ (fun j hj1 hj2 => ?_)
  show y (j + (r : Int)).toNat = y' (j + (r : Int)).toNat
  exact h _ (by omega)

private theorem trace_commutes {r : Nat} {G : (Int → Bool) → (Int → Bool)} (hs : ShiftCommutes G)
    (hloc : OriginLocal r G) (hc : ∀ x, G (stepCfg x) = stepCfg (G x)) : Commutes (trace r G) := by
  intro y
  have hA : G (emb r (phi y)) 0 = G (shiftCfg 1 (stepCfg (emb r y))) 0 := by
    refine hloc _ _ (fun j hj1 hj2 => ?_)
    show xor (y (j + (r : Int)).toNat) (y ((j + (r : Int)).toNat + 1) || y ((j + (r : Int)).toNat + 2)) =
      xor (y (j + 1 - 1 + (r : Int)).toNat) (y (j + 1 + (r : Int)).toNat || y (j + 1 + 1 + (r : Int)).toNat)
    rw [show (j + 1 - 1 + (r : Int)).toNat = (j + (r : Int)).toNat by omega,
      show (j + 1 + (r : Int)).toNat = (j + (r : Int)).toNat + 1 by omega,
      show (j + 1 + 1 + (r : Int)).toNat = (j + (r : Int)).toNat + 2 by omega]
  have hB : G (shiftCfg 1 (stepCfg (emb r y))) 0 = G (stepCfg (emb r y)) 1 := hs 1 _ 0
  have hC : G (stepCfg (emb r y)) 1 = xor (G (emb r y) 0) (G (emb r y) 1 || G (emb r y) 2) :=
    congrFun (hc (emb r y)) 1
  have hD : G (emb r y) 1 = G (emb r (sh y)) 0 := by
    have h1 : G (shiftCfg 1 (emb r y)) 0 = G (emb r y) 1 := hs 1 _ 0
    refine h1.symm.trans (hloc _ _ (fun j hj1 hj2 => ?_))
    show y (j + 1 + (r : Int)).toNat = y ((j + (r : Int)).toNat + 1)
    rw [show (j + 1 + (r : Int)).toNat = (j + (r : Int)).toNat + 1 by omega]
  have hE : G (emb r y) 2 = G (emb r (sh (sh y))) 0 := by
    have h2 : G (shiftCfg 2 (emb r y)) 0 = G (emb r y) 2 := hs 2 _ 0
    refine h2.symm.trans (hloc _ _ (fun j hj1 hj2 => ?_))
    show y (j + 2 + (r : Int)).toNat = y ((j + (r : Int)).toNat + 1 + 1)
    rw [show (j + 2 + (r : Int)).toNat = (j + (r : Int)).toNat + 1 + 1 by omega]
  show G (emb r (phi y)) 0 = xor (G (emb r y) 0) (G (emb r (sh y)) 0 || G (emb r (sh (sh y))) 0)
  rw [hA, hB, hC, hD, hE]

private theorem phiN_evolOp : ∀ (j : Nat) (x : Int → Bool) (w : Nat → Bool) (c : Int),
    (∀ n : Nat, w n = x (c + (n : Int))) →
    ∀ n : Nat, phiN j w n = evolOp j x (c + (n : Int) + (j : Int))
  | 0, x, w, c, h => fun n => (h n).trans (congrArg x (by omega))
  | j + 1, x, w, c, h => fun n => by
    have h' : ∀ n : Nat, phi w n = stepCfg x (c + 1 + (n : Int)) := fun n => by
      show xor (w n) (w (n + 1) || w (n + 2)) =
        xor (x (c + 1 + (n : Int) - 1)) (x (c + 1 + (n : Int)) || x (c + 1 + (n : Int) + 1))
      have e1 : x (c + 1 + (n : Int) - 1) = x (c + (n : Int)) := congrArg x (by omega)
      have e2 : x (c + 1 + (n : Int)) = x (c + ((n + 1 : Nat) : Int)) := congrArg x (by omega)
      have e3 : x (c + 1 + (n : Int) + 1) = x (c + ((n + 2 : Nat) : Int)) := congrArg x (by omega)
      rw [e1, e3, e2, h n, h (n + 1), h (n + 2)]
    have ih := phiN_evolOp j (stepCfg x) (phi w) (c + 1) h' n
    exact ih.trans (congrArg (evolOp j (stepCfg x)) (by omega))

/-- **The centralizer of Rule 30.** A cellular automaton of any radius `r` on `Int → Bool` that commutes
with Rule 30 is the white map or a shift of an iterate of Rule 30, `shiftCfg d ∘ evolOp t`, with
`|d| + t ≤ r`. -/
theorem rule30_centralizer (r : Nat) (G : (Int → Bool) → (Int → Bool)) (hs : ShiftCommutes G)
    (hloc : OriginLocal r G) (hc : ∀ x, G (stepCfg x) = stepCfg (G x)) :
    (∀ x i, G x i = false) ∨
      ∃ (d : Int) (t : Nat), d.natAbs + t ≤ r ∧ ∀ x i, G x i = shiftCfg d (evolOp t x) i := by
  have hG : ∀ (x : Int → Bool) (i : Int),
      G x i = trace r G (fun n => x (i - (r : Int) + (n : Int))) := by
    intro x i
    have h1 : G (shiftCfg i x) 0 = G x (0 + i) := hs i x 0
    rw [Int.zero_add] at h1
    refine h1.symm.trans (hloc _ _ (fun j hj1 hj2 => ?_))
    show x (j + i) = x (i - (r : Int) + (((j + (r : Int)).toNat : Nat) : Int))
    exact congrArg x (by omega)
  rcases centralizer_one_sided (2 * r + 1) (trace r G) (trace_local hloc) (trace_commutes hs hloc hc)
    with h | ⟨i0, j, hij, h⟩
  · exact Or.inl (fun x i => (hG x i).trans (h _))
  · refine Or.inr ⟨(i0 : Int) + (j : Int) - (r : Int), j, by omega, fun x i => ?_⟩
    have hb := phiN_evolOp j x (fun n => x (i - (r : Int) + (n : Int))) (i - (r : Int)) (fun n => rfl) i0
    refine (hG x i).trans ((h _).trans (hb.trans ?_))
    show evolOp j x (i - (r : Int) + (i0 : Int) + (j : Int)) =
      evolOp j x (i + ((i0 : Int) + (j : Int) - (r : Int)))
    exact congrArg (evolOp j x) (by omega)

/-! ### 8. The converse and uniqueness -/

private theorem evolOp_step_outer : ∀ (t : Nat) (x : Int → Bool), evolOp (t + 1) x = stepCfg (evolOp t x)
  | 0, _ => rfl
  | t + 1, x => evolOp_step_outer t (stepCfg x)

private theorem stepCfg_shiftCfg (d : Int) (x : Int → Bool) :
    stepCfg (shiftCfg d x) = shiftCfg d (stepCfg x) := by
  funext i
  show rule (x (i - 1 + d)) (x (i + d)) (x (i + 1 + d)) = rule (x (i + d - 1)) (x (i + d)) (x (i + d + 1))
  rw [show i - 1 + d = i + d - 1 by omega, show i + 1 + d = i + d + 1 by omega]

private theorem evolOp_shiftCfg : ∀ (t : Nat) (e : Int) (x : Int → Bool),
    evolOp t (shiftCfg e x) = shiftCfg e (evolOp t x)
  | 0, _, _ => rfl
  | t + 1, e, x => by
    show evolOp t (stepCfg (shiftCfg e x)) = shiftCfg e (evolOp t (stepCfg x))
    rw [stepCfg_shiftCfg, evolOp_shiftCfg t e (stepCfg x)]

/-- The light cone: cell `k` after `t` steps reads the cells `k - t, …, k + t`. -/
private theorem evolOp_local : ∀ (t : Nat) (x y : Int → Bool) (k : Int),
    (∀ j, k - (t : Int) ≤ j → j ≤ k + (t : Int) → x j = y j) → evolOp t x k = evolOp t y k
  | 0, _, _, k, h => h k (by omega) (by omega)
  | t + 1, x, y, k, h => by
    refine evolOp_local t (stepCfg x) (stepCfg y) k (fun j hj1 hj2 => ?_)
    show rule (x (j - 1)) (x j) (x (j + 1)) = rule (y (j - 1)) (y j) (y (j + 1))
    rw [h (j - 1) (by omega) (by omega), h j (by omega) (by omega), h (j + 1) (by omega) (by omega)]

/-- The converse: a shift of an iterate of Rule 30 commutes with Rule 30. -/
theorem shift_evol_commutes (d : Int) (t : Nat) (x : Int → Bool) :
    shiftCfg d (evolOp t (stepCfg x)) = stepCfg (shiftCfg d (evolOp t x)) := by
  rw [stepCfg_shiftCfg]
  exact congrArg (shiftCfg d) (evolOp_step_outer t x)

/-- `shiftCfg d ∘ evolOp t` is a cellular automaton of radius `|d| + t`. -/
theorem shift_evol_ca (d : Int) (t : Nat) :
    ShiftCommutes (fun x => shiftCfg d (evolOp t x)) ∧
      OriginLocal (d.natAbs + t) (fun x => shiftCfg d (evolOp t x)) := by
  refine ⟨fun e x i => ?_, fun x y h => ?_⟩
  · show evolOp t (shiftCfg e x) (i + d) = evolOp t x (i + e + d)
    rw [evolOp_shiftCfg]
    show evolOp t x (i + d + e) = evolOp t x (i + e + d)
    exact congrArg (evolOp t x) (by omega)
  · show evolOp t x (0 + d) = evolOp t y (0 + d)
    exact evolOp_local t x y (0 + d) (fun j hj1 hj2 => h j (by omega) (by omega))

/-- **The centralizer of Rule 30, both directions.** A cellular automaton of radius `r` commutes with
Rule 30 if and only if it is the white map or `shiftCfg d ∘ evolOp t` with `|d| + t ≤ r`. -/
theorem rule30_centralizer_iff (r : Nat) (G : (Int → Bool) → (Int → Bool)) (hs : ShiftCommutes G)
    (hloc : OriginLocal r G) :
    (∀ x, G (stepCfg x) = stepCfg (G x)) ↔
      ((∀ x i, G x i = false) ∨
        ∃ (d : Int) (t : Nat), d.natAbs + t ≤ r ∧ ∀ x i, G x i = shiftCfg d (evolOp t x) i) := by
  refine ⟨rule30_centralizer r G hs hloc, fun h x => ?_⟩
  rcases h with h | ⟨d, t, _, h⟩
  · funext i
    show G (stepCfg x) i = rule (G x (i - 1)) (G x i) (G x (i + 1))
    rw [h (stepCfg x) i, h x (i - 1), h x i, h x (i + 1)]
    rfl
  · have hG : ∀ x, G x = shiftCfg d (evolOp t x) := fun x => funext (h x)
    rw [hG, hG]
    exact shift_evol_commutes d t x

/-- The single black cell. -/
def delta : Int → Bool := fun j => decide (j = 0)

private theorem evol_delta_outside : ∀ (t : Nat) (i : Int), (i < -(t : Int) ∨ (t : Int) < i) →
    evolOp t delta i = false
  | 0, i, h => by
    show decide (i = 0) = false
    exact decide_eq_false (by omega)
  | t + 1, i, h => by
    rw [evolOp_step_outer]
    show rule (evolOp t delta (i - 1)) (evolOp t delta i) (evolOp t delta (i + 1)) = false
    rw [evol_delta_outside t (i - 1) (by omega), evol_delta_outside t i (by omega),
      evol_delta_outside t (i + 1) (by omega)]
    rfl

private theorem evol_delta_west : ∀ t : Nat, evolOp t delta (-(t : Int)) = true
  | 0 => by decide
  | t + 1 => by
    rw [evolOp_step_outer]
    show rule (evolOp t delta (-((t + 1 : Nat) : Int) - 1)) (evolOp t delta (-((t + 1 : Nat) : Int)))
      (evolOp t delta (-((t + 1 : Nat) : Int) + 1)) = true
    rw [evol_delta_outside t (-((t + 1 : Nat) : Int) - 1) (Or.inl (by omega)),
      evol_delta_outside t (-((t + 1 : Nat) : Int)) (Or.inl (by omega)),
      show -((t + 1 : Nat) : Int) + 1 = -(t : Int) by omega, evol_delta_west t]
    rfl

private theorem evol_delta_east : ∀ t : Nat, evolOp t delta (t : Int) = true
  | 0 => by decide
  | t + 1 => by
    rw [evolOp_step_outer]
    show rule (evolOp t delta (((t + 1 : Nat) : Int) - 1)) (evolOp t delta ((t + 1 : Nat) : Int))
      (evolOp t delta (((t + 1 : Nat) : Int) + 1)) = true
    rw [show ((t + 1 : Nat) : Int) - 1 = (t : Int) by omega, evol_delta_east t,
      evol_delta_outside t ((t + 1 : Nat) : Int) (Or.inr (by omega)),
      evol_delta_outside t (((t + 1 : Nat) : Int) + 1) (Or.inr (by omega))]
    rfl

/-- The shift and the number of steps are determined by the map: `shiftCfg d ∘ evolOp t` for different
pairs `(d, t)` are different maps. -/
theorem shift_evol_unique (d d' : Int) (t t' : Nat)
    (h : ∀ x i, shiftCfg d (evolOp t x) i = shiftCfg d' (evolOp t' x) i) : d = d' ∧ t = t' := by
  have hw : ∀ (d d' : Int) (t t' : Nat), (∀ i, evolOp t delta (i + d) = evolOp t' delta (i + d')) →
      -(t' : Int) - d' ≤ -(t : Int) - d ∧ (t : Int) - d ≤ (t' : Int) - d' := by
    intro d d' t t' h
    refine ⟨?_, ?_⟩
    · by_cases hn : -(t' : Int) - d' ≤ -(t : Int) - d
      · exact hn
      · exfalso
        have h1 := h (-(t : Int) - d)
        rw [show -(t : Int) - d + d = -(t : Int) by omega, evol_delta_west,
          evol_delta_outside t' (-(t : Int) - d + d') (Or.inl (by omega))] at h1
        exact absurd h1 (by decide)
    · by_cases hn : (t : Int) - d ≤ (t' : Int) - d'
      · exact hn
      · exfalso
        have h1 := h ((t : Int) - d)
        rw [show (t : Int) - d + d = (t : Int) by omega, evol_delta_east,
          evol_delta_outside t' ((t : Int) - d + d') (Or.inr (by omega))] at h1
        exact absurd h1 (by decide)
  have h1 := hw d d' t t' (fun i => h delta i)
  have h2 := hw d' d t' t (fun i => (h delta i).symm)
  exact ⟨by omega, by omega⟩

/-! ### 9. Consequences -/

/-- **The symmetries of Rule 30 are the shifts.** An injective cellular automaton that commutes with
Rule 30 is a shift. -/
theorem rule30_symmetries_are_shifts (r : Nat) (G : (Int → Bool) → (Int → Bool)) (hs : ShiftCommutes G)
    (hloc : OriginLocal r G) (hc : ∀ x, G (stepCfg x) = stepCfg (G x))
    (hinj : ∀ x y, G x = G y → x = y) : ∃ d : Int, d.natAbs ≤ r ∧ ∀ x i, G x i = x (i + d) := by
  have hne : (fun _ : Int => true) ≠ (fun _ : Int => false) :=
    fun e => Bool.noConfusion (show true = false from congrFun e 0)
  rcases rule30_centralizer r G hs hloc hc with h | ⟨d, t, hdt, h⟩
  · exact absurd (hinj (fun _ => true) (fun _ => false)
      (funext (fun i => (h _ i).trans (h _ i).symm))) hne
  · cases t with
    | zero => exact ⟨d, by omega, fun x i => h x i⟩
    | succ t =>
      refine absurd (hinj (fun _ => true) (fun _ => false) (funext (fun i => ?_))) hne
      have e : stepCfg (fun _ => true) = stepCfg (fun _ => false) := funext (fun _ => rfl)
      refine (h _ i).trans (Eq.trans ?_ (h _ i).symm)
      show evolOp t (stepCfg (fun _ => true)) (i + d) = evolOp t (stepCfg (fun _ => false)) (i + d)
      rw [e]

/-- `iterOp G k` is `G` applied `k` times. -/
def iterOp (G : (Int → Bool) → (Int → Bool)) : Nat → (Int → Bool) → (Int → Bool)
  | 0, x => x
  | k + 1, x => iterOp G k (G x)

private theorem iterOp_comm (G : (Int → Bool) → (Int → Bool)) : ∀ (k : Nat) (x : Int → Bool),
    G (iterOp G k x) = iterOp G k (G x)
  | 0, _ => rfl
  | k + 1, x => iterOp_comm G k (G x)

private theorem evolOp_add : ∀ (s t : Nat) (x : Int → Bool), evolOp (s + t) x = evolOp t (evolOp s x)
  | 0, t, x => by rw [Nat.zero_add]; rfl
  | s + 1, t, x => by rw [Nat.succ_add]; exact evolOp_add s t (stepCfg x)

private theorem iterOp_shift_evol (G : (Int → Bool) → (Int → Bool)) (d : Int) (t : Nat)
    (hG : ∀ x, G x = shiftCfg d (evolOp t x)) :
    ∀ k : Nat, ∃ D : Int, ∀ x, iterOp G k x = shiftCfg D (evolOp (k * t) x)
  | 0 => ⟨0, fun x => by
      rw [Nat.zero_mul]
      funext i
      show x i = x (i + 0)
      rw [Int.add_zero]⟩
  | k + 1 => by
    obtain ⟨D, hD⟩ := iterOp_shift_evol G d t hG k
    refine ⟨d + D, fun x => ?_⟩
    show iterOp G k (G x) = shiftCfg (d + D) (evolOp ((k + 1) * t) x)
    have h1 : evolOp (k * t) (shiftCfg d (evolOp t x)) = shiftCfg d (evolOp (k * t) (evolOp t x)) :=
      evolOp_shiftCfg (k * t) d (evolOp t x)
    rw [hD (G x), hG x, h1, ← evolOp_add,
      show (k + 1) * t = t + k * t by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]]
    funext i
    show evolOp (t + k * t) x (i + D + d) = evolOp (t + k * t) x (i + (d + D))
    exact congrArg (evolOp (t + k * t) x) (by omega)

/-- **No shift of Rule 30 has a root.** If the `k`-th iterate of a cellular automaton `G` (of any radius) is
Rule 30 followed by a shift, then `k = 1`. The shift makes the statement independent of the frame in which
Rule 30 is read; for Rule 30 read one cell to the right per tick it is a case of Theorem 2.6 of Rhodes (1982). -/
theorem rule30_shift_no_roots (r : Nat) (G : (Int → Bool) → (Int → Bool)) (hs : ShiftCommutes G)
    (hloc : OriginLocal r G) (e : Int) (k : Nat) (hk : ∀ x, iterOp G k x = shiftCfg e (stepCfg x)) :
    k = 1 := by
  have hc : ∀ x, G (stepCfg x) = stepCfg (G x) := fun x => by
    have h1 : G (shiftCfg e (stepCfg x)) = shiftCfg e (stepCfg (G x)) := by
      rw [← hk x, iterOp_comm G, hk]
    funext i
    have h2 : G (shiftCfg e (stepCfg x)) (i - e) = G (stepCfg x) (i - e + e) := hs e (stepCfg x) (i - e)
    have h3 : G (shiftCfg e (stepCfg x)) (i - e) = stepCfg (G x) (i - e + e) := congrFun h1 (i - e)
    rw [show i - e + e = i by omega] at h2 h3
    exact h2.symm.trans h3
  have hstep : stepCfg delta 1 = true := by decide
  have hk1 : shiftCfg e (stepCfg delta) (1 - e) = true := by
    show stepCfg delta (1 - e + e) = true
    rw [show 1 - e + e = 1 by omega]
    exact hstep
  rcases rule30_centralizer r G hs hloc hc with h | ⟨d, t, _, h⟩
  · exfalso
    cases k with
    | zero =>
      exact absurd (shift_evol_unique 0 e 0 1 (fun x i => by
        show x (i + 0) = stepCfg x (i + e)
        rw [Int.add_zero]
        exact congrFun (hk x) i)).2 (by decide)
    | succ k =>
      have hw : ∀ (k : Nat) (x : Int → Bool), (∀ i, x i = false) → ∀ i, iterOp G k x i = false := by
        intro k
        induction k with
        | zero => intro x hx i; exact hx i
        | succ k ih => intro x _ i; exact ih (G x) (h x) i
      have e' : iterOp G k (G delta) (1 - e) = shiftCfg e (stepCfg delta) (1 - e) :=
        congrFun (hk delta) (1 - e)
      rw [hw k (G delta) (h delta) (1 - e), hk1] at e'
      exact absurd e' (by decide)
  · have hG : ∀ x, G x = shiftCfg d (evolOp t x) := fun x => funext (h x)
    obtain ⟨D, hD⟩ := iterOp_shift_evol G d t hG k
    have hkt : k * t = 1 := (shift_evol_unique D e (k * t) 1
      (fun x i => (congrFun (hD x) i).symm.trans (congrFun (hk x) i))).2
    cases k with
    | zero => rw [Nat.zero_mul] at hkt; exact absurd hkt (by decide)
    | succ k =>
      cases t with
      | zero => rw [Nat.mul_zero] at hkt; exact absurd hkt (by decide)
      | succ t =>
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at hkt
        omega

/-- **Rule 30 has no roots.** If the `k`-th iterate of a cellular automaton `G` (of any radius) is
Rule 30, then `k = 1`: Rule 30 is not the square, the cube, … of any cellular automaton. -/
theorem rule30_no_roots (r : Nat) (G : (Int → Bool) → (Int → Bool)) (hs : ShiftCommutes G)
    (hloc : OriginLocal r G) (k : Nat) (hk : ∀ x, iterOp G k x = stepCfg x) : k = 1 :=
  rule30_shift_no_roots r G hs hloc 0 k (fun x => (hk x).trans (funext (fun i => by
    show stepCfg x i = stepCfg x (i + 0)
    rw [Int.add_zero])))

private theorem evolOp_white : ∀ t : Nat, evolOp t (fun _ => false) = fun _ => false
  | 0 => rfl
  | t + 1 => by
    show evolOp t (stepCfg (fun _ => false)) = fun _ => false
    rw [show stepCfg (fun _ => false) = fun _ => false from funext (fun _ => rfl)]
    exact evolOp_white t

/-- **The centralizer is commutative.** Two cellular automata that commute with Rule 30 commute with each
other. -/
theorem rule30_centralizer_commutative (r₁ r₂ : Nat) (G₁ G₂ : (Int → Bool) → (Int → Bool))
    (hs₁ : ShiftCommutes G₁) (hl₁ : OriginLocal r₁ G₁) (hc₁ : ∀ x, G₁ (stepCfg x) = stepCfg (G₁ x))
    (hs₂ : ShiftCommutes G₂) (hl₂ : OriginLocal r₂ G₂) (hc₂ : ∀ x, G₂ (stepCfg x) = stepCfg (G₂ x))
    (x : Int → Bool) : G₁ (G₂ x) = G₂ (G₁ x) := by
  have hwhite : ∀ (d : Int) (t : Nat), shiftCfg d (evolOp t (fun _ => false)) = fun _ => false :=
    fun d t => by rw [evolOp_white]; rfl
  rcases rule30_centralizer r₁ G₁ hs₁ hl₁ hc₁ with h₁ | ⟨d₁, t₁, _, h₁⟩
  · have e₁ : ∀ y, G₁ y = fun _ => false := fun y => funext (h₁ y)
    rcases rule30_centralizer r₂ G₂ hs₂ hl₂ hc₂ with h₂ | ⟨d₂, t₂, _, h₂⟩
    · have e₂ : ∀ y, G₂ y = fun _ => false := fun y => funext (h₂ y)
      rw [e₁, e₂]
    · have e₂ : ∀ y, G₂ y = shiftCfg d₂ (evolOp t₂ y) := fun y => funext (h₂ y)
      rw [e₁, e₁, e₂, hwhite]
  · have e₁ : ∀ y, G₁ y = shiftCfg d₁ (evolOp t₁ y) := fun y => funext (h₁ y)
    rcases rule30_centralizer r₂ G₂ hs₂ hl₂ hc₂ with h₂ | ⟨d₂, t₂, _, h₂⟩
    · have e₂ : ∀ y, G₂ y = fun _ => false := fun y => funext (h₂ y)
      rw [e₂, e₂, e₁, hwhite]
    · have e₂ : ∀ y, G₂ y = shiftCfg d₂ (evolOp t₂ y) := fun y => funext (h₂ y)
      rw [e₁, e₂, e₁, e₂, evolOp_shiftCfg, evolOp_shiftCfg, ← evolOp_add, ← evolOp_add, Nat.add_comm t₁ t₂]
      funext i
      show evolOp (t₂ + t₁) x (i + d₁ + d₂) = evolOp (t₂ + t₁) x (i + d₂ + d₁)
      exact congrArg (evolOp (t₂ + t₁) x) (by omega)

/-- The elementary cellular automaton with local rule `f`. -/
def eca (f : Bool → Bool → Bool → Bool) (x : Int → Bool) : Int → Bool :=
  fun i => f (x (i - 1)) (x i) (x (i + 1))

/-- The cells `a b c` at the positions `-1, 0, 1`. -/
def triple (a b c : Bool) : Int → Bool := fun j => if j = -1 then a else if j = 0 then b else c

private theorem eca_ca (f : Bool → Bool → Bool → Bool) : ShiftCommutes (eca f) ∧ OriginLocal 1 (eca f) := by
  refine ⟨fun d x i => ?_, fun x y h => ?_⟩
  · show f (x (i - 1 + d)) (x (i + d)) (x (i + 1 + d)) = f (x (i + d - 1)) (x (i + d)) (x (i + d + 1))
    rw [show i - 1 + d = i + d - 1 by omega, show i + 1 + d = i + d + 1 by omega]
  · show f (x (0 - 1)) (x 0) (x (0 + 1)) = f (y (0 - 1)) (y 0) (y (0 + 1))
    rw [h (0 - 1) (by omega) (by omega), h 0 (by omega) (by omega), h (0 + 1) (by omega) (by omega)]

/-- **The elementary rules that commute with Rule 30.** Among the 256 elementary cellular automata exactly
five commute with Rule 30: the white map (rule 0), the two shifts (rules 240 and 170), the identity
(rule 204) and Rule 30 itself. -/
theorem elementary_commuting_with_rule30 (f : Bool → Bool → Bool → Bool) :
    (∀ x, eca f (stepCfg x) = stepCfg (eca f x)) ↔
      ((f = fun _ _ _ => false) ∨ (f = fun a _ _ => a) ∨ (f = fun _ b _ => b) ∨ (f = fun _ _ c => c) ∨
        f = rule) := by
  constructor
  · intro hc
    have hf : ∀ a b c, f a b c = eca f (triple a b c) 0 := fun a b c => rfl
    rcases rule30_centralizer 1 (eca f) (eca_ca f).1 (eca_ca f).2 hc with h | ⟨d, t, hdt, h⟩
    · exact Or.inl (funext fun a => funext fun b => funext fun c => (hf a b c).trans (h _ 0))
    · have hcases : (t = 0 ∧ d = -1) ∨ (t = 0 ∧ d = 0) ∨ (t = 0 ∧ d = 1) ∨ (t = 1 ∧ d = 0) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl (funext fun a => funext fun b => funext fun c => (hf a b c).trans (h _ 0)))
      · exact Or.inr (Or.inr (Or.inl
          (funext fun a => funext fun b => funext fun c => (hf a b c).trans (h _ 0))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (funext fun a => funext fun b => funext fun c => (hf a b c).trans (h _ 0)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (funext fun a => funext fun b => funext fun c => (hf a b c).trans (h _ 0)))))
  · intro h x
    rcases h with h | h | h | h | h
    · subst h; rfl
    · subst h
      funext i
      show rule (x (i - 1 - 1)) (x (i - 1)) (x (i - 1 + 1)) = rule (x (i - 1 - 1)) (x (i - 1)) (x (i + 1 - 1))
      rw [show i - 1 + 1 = i + 1 - 1 by omega]
    · subst h; rfl
    · subst h
      funext i
      show rule (x (i + 1 - 1)) (x (i + 1)) (x (i + 1 + 1)) = rule (x (i - 1 + 1)) (x (i + 1)) (x (i + 1 + 1))
      rw [show i + 1 - 1 = i - 1 + 1 by omega]
    · subst h; rfl

end Ruliology.CellularAutomata.Rule30Centralizer
