module

public import Ruliology.CellularAutomata.Rule30EveryKLine

/-!
# Rule 30: defects in the `(0001)^∞` ether always grow, and right-front parity towers have finite tests

A *defect* of a configuration `E'` relative to a background `E` is the set of sites where they
differ (`defect E E' x = xor (E' x) (E x)`). `ExactLeft L D` and `ExactRight R D` say that `L` and
`R` are the leftmost and rightmost sites of `D`. Every theorem holds for every configuration of
the line, with `evol` the kit's Rule 30 evolution (`Rule30Realization.evol`).

Rule 30 is left-permutive, so the right edge of a finite defect moves right by exactly one cell
per step on every background (`defect_right_edge_iter`; compare `Rule30LightCone.evol_flip_leftmost`).
What can a defect's *left* edge do? A bounded finite glider on a periodic background would need
it to keep pace with the right edge. This module shows that on the ether `E3 t = evol E3Init t`,
the row `(0001)^∞` (black at the sites `≡ 3 mod 4`, spatial period 4, temporal period 8), it cannot.

* **The `(0001)^∞` ether forces growth** (`e3_forced_expansion`). For every finite defect of `E3`
  at an even time `2k`, with exact left edge `L0` and exact right edge `R0`, at every later time
  `2k + t` the defect is still finite, its right edge is `R0 + t`, its left edge `L_t` satisfies
  `L_t ≤ L0 - ⌊t/8⌋ + 1`, and its width `W(t) = R0 + t - L_t + 1` satisfies
  `8 W(t) ≥ 9t + 8 W(0) - 15`. So the width of every finite perturbation of this ether grows at
  rate at least `9/8`, and the ether carries no glider: no finite perturbation stays bounded. The
  proof is a sound causal-diagonal automaton (`certDiagEmpty_sound`, `forced_expansion_induction`)
  whose frontier the kernel checks empty at horizon 8 (`E3_causal_diag_certs`).
  `E3_unconditional_forced_expansion_and_E4_bridge` also records the conditional horizon-20 bridge
  for the ether `E4` on `(00111)^∞`; its two hypotheses are not discharged here.
* **Odd factors of a period are invisible to the right front** (`odd_factor_right_front_reduction`).
  Read the defect along the diagonals `R0 + t - k` behind its right edge: the bits `α k t` obey the
  triangular parity tower `α (k+1) (t+1) = α (k+1) t ⊕ F(e, α k t, α (k-1) t)`, driven by the
  background `e`. If the background column data are `Q`-periodic, `Q ∣ P0` and `m` is odd, then
  every `P0 * m`-periodic solution of the tower is already `P0`-periodic.
* **Finite tower tests** (`right_front_tower_kills_E5_E2_E4`). Soundness and emptiness at period
  28 for `E5Fast`, 2, 4, 8 and 16 for `E2Init`, and 5 and 10 for `E4Fast`, at the listed offsets.
  Applying these to physical walls requires matching the background data and period hypotheses.
* **The left front of a defect** (`defect_left_advance_iff`, `width1_persistence_forces_width_ge3`).
  The left edge advances in one step exactly under an explicit three-cell condition on the
  background and the defect, and a single-cell defect that stays a single cell for one step has
  width at least 3 one step later, on every background.
* **Light-speed configurations of period two** (`sigma2_plus1_exact_classification`). `F^2 x =
  σ^{-2} x` (two steps of Rule 30 move `x` two cells right) holds exactly when every equal
  adjacent pair `x k = x (k+1)` is followed by two white cells, that is, when `x` is white, the
  alternating row, or alternating up to a single equal pair followed by white. `Rule30MovingWaves`
  bounds the words of such configurations at every period below 12; at period 2 this is the
  complete list.

Nothing here concerns the single-seed centre column. These are statements about perturbations of
periodic backgrounds, the standard raw material of gliders, walls and collision-based computation.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EtherExpansion

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30EveryKLine (stepLine evol_succ)

private theorem evol_zero_fn (u : Int → Bool) : evol u 0 = u := rfl

/-! ## Section 1: Exact 1D Rule 30, Ethers `E2..E5` & Defect Edge Laws -/

theorem r30Iter_add (a b : Nat) (u : Int → Bool) :
    evol u (a + b) = evol (evol u b) a := by
  induction a with
  | zero => simp [evol_zero_fn]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this, evol_succ, evol_succ, ih]

def defect (E E' : Int → Bool) (x : Int) : Bool := xor (E' x) (E x)

def ExactLeft (L : Int) (D : Int → Bool) : Prop :=
  D L = true ∧ ∀ x : Int, x < L → D x = false

def ExactRight (R : Int) (D : Int → Bool) : Prop :=
  D R = true ∧ ∀ x : Int, R < x → D x = false

theorem defect_step_law (E E' : Int → Bool) (x : Int) :
    defect (stepLine E) (stepLine E') x =
      xor (defect E E' (x - 1))
        (xor ((xor (E x) (defect E E' x)) || (xor (E (x + 1)) (defect E E' (x + 1))))
             (E x || E (x + 1))) := by
  (try unfold defect); (try unfold stepLine); (try unfold rule)
  cases E (x - 1) <;> cases E' (x - 1) <;> cases E x <;> cases E' x <;>
    cases E (x + 1) <;> cases E' (x + 1) <;> rfl

theorem defect_right_edge_iter (t : Nat) (E E' : Int → Bool) (R0 : Int)
    (hR : ExactRight R0 (defect E E')) :
    ExactRight (R0 + (t : Int)) (defect (evol E t) (evol E' t)) := by
  induction t with
  | zero => simpa [evol_succ, evol_zero_fn] using hR
  | succ t ih =>
    have eR : R0 + ((t + 1 : Nat) : Int) = R0 + (t : Int) + 1 := by omega
    rw [eR]
    refine ⟨?_, ?_⟩
    · (try simp only [evol_succ])
      rw [defect_step_law, show R0 + (t : Int) + 1 - 1 = R0 + (t : Int) by omega,
          ih.1, ih.2 (R0 + (t : Int) + 1) (by omega), ih.2 (R0 + (t : Int) + 1 + 1) (by omega)]
      cases evol E t (R0 + (t : Int) + 1) <;> cases evol E t (R0 + (t : Int) + 1 + 1) <;> rfl
    · intro x hx; (try simp only [evol_succ])
      rw [defect_step_law, ih.2 (x - 1) (by omega), ih.2 x (by omega), ih.2 (x + 1) (by omega)]
      cases evol E t x <;> cases evol E t (x + 1) <;> rfl

theorem defect_left_lower_bound (t : Nat) (E E' : Int → Bool) (L0 : Int)
    (hL : ∀ x : Int, x < L0 → defect E E' x = false) :
    ∀ x : Int, x < L0 - (t : Int) → defect (evol E t) (evol E' t) x = false := by
  induction t with
  | zero => intro x hx; exact hL x (by omega)
  | succ t ih =>
    intro x hx; (try simp only [evol_succ])
    rw [defect_step_law, ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]
    cases evol E t x <;> cases evol E t (x + 1) <;> rfl

/-- Existence of exact leftmost defect site whenever bounded below and nonempty. -/
theorem exists_exactLeft_of_bound (Lmin R : Int) (D : Int → Bool)
    (hlow : ∀ x : Int, x < Lmin → D x = false) (hR : D R = true) :
    ∃ L : Int, Lmin ≤ L ∧ L ≤ R ∧ ExactLeft L D := by
  have hLR : Lmin ≤ R := by
    by_cases h : Lmin ≤ R
    · exact h
    · exfalso; have := hlow R (by omega); rw [hR] at this; cases this
  have hmin : ∀ N : Nat, (∃ d : Nat, d ≤ N ∧ D (Lmin + (d : Int)) = true) →
      ∃ d0 : Nat, d0 ≤ N ∧ D (Lmin + (d0 : Int)) = true ∧ ∀ j : Nat, j < d0 → D (Lmin + (j : Int)) = false := by
    intro N; induction N with
    | zero =>
      intro ⟨d, hd, hD⟩; have hd0 : d = 0 := by omega
      subst hd0; exact ⟨0, Nat.le_refl 0, hD, fun j hj => by omega⟩
    | succ N ih =>
      intro ⟨d, hd, hD⟩
      by_cases hprev : ∃ d' : Nat, d' ≤ N ∧ D (Lmin + (d' : Int)) = true
      · obtain ⟨d0, hd0, hD0, hlt0⟩ := ih hprev
        exact ⟨d0, by omega, hD0, hlt0⟩
      · refine ⟨N + 1, Nat.le_refl _, ?_, ?_⟩
        · have hdeq : d = N + 1 := by
            by_cases hle : d ≤ N
            · exfalso; exact hprev ⟨d, hle, hD⟩
            · omega
          rwa [← hdeq]
        · intro j hj
          cases hc : D (Lmin + (j : Int))
          · rfl
          · exfalso; exact hprev ⟨j, by omega, hc⟩
  obtain ⟨d0, hd0le, hD0, hlt0⟩ := hmin (R - Lmin).toNat
    ⟨(R - Lmin).toNat, Nat.le_refl _, by rw [show Lmin + ((R - Lmin).toNat : Int) = R by omega]; exact hR⟩
  refine ⟨Lmin + (d0 : Int), by omega, by omega, hD0, fun x hx => ?_⟩
  by_cases h1 : x < Lmin
  · exact hlow x h1
  · rw [show x = Lmin + ((x - Lmin).toNat : Int) by omega]
    exact hlt0 (x - Lmin).toNat (by omega)

/-- Periodic ether helper: `E2` (`01`), `E3` (`0001`), `E4` (`00111`), `E5` (`0000001`). -/
def E2Init (x : Int) : Bool := (x % 2) == 1
def E3Init (x : Int) : Bool := (x % 4) == 3
def E4Init (x : Int) : Bool := let r := x % 5; r == 2 || r == 3 || r == 4
def E5Init (x : Int) : Bool := (x % 7) == 6

def E2 (t : Nat) : Int → Bool := evol E2Init t
def E3 (t : Nat) : Int → Bool := evol E3Init t
def E4 (t : Nat) : Int → Bool := evol E4Init t
def E5 (t : Nat) : Int → Bool := evol E5Init t

/-- Helper: if `u` is `S`-periodic (`u (x + S) = u x`), then `stepLine u` is `S`-periodic. -/
theorem r30Step_periodic (S : Int) (u : Int → Bool) (h : ∀ x, u (x + S) = u x) :
    ∀ x, stepLine u (x + S) = stepLine u x := by
  intro x; (try unfold stepLine)
  rw [show x + S - 1 = x - 1 + S by omega, show x + S + 1 = x + 1 + S by omega, h, h, h]

theorem r30Iter_periodic (t : Nat) (S : Int) (u : Int → Bool) (h : ∀ x, u (x + S) = u x) :
    ∀ x, evol u t (x + S) = evol u t x := by
  induction t with
  | zero => exact h
  | succ t ih => exact r30Step_periodic S (evol u t) ih

theorem periodic_mul_int (S : Int) (u : Int → Bool) (h : ∀ x, u (x + S) = u x) (q r : Int) :
    u (r + S * q) = u r := by
  cases q with
  | ofNat n =>
    induction n with
    | zero => simp
    | succ n ih =>
      change u (r + S * ((n + 1 : Nat) : Int)) = u r
      rw [show r + S * ((n + 1 : Nat) : Int) = (r + S * (n : Int)) + S by
        rw [Int.natCast_add, Int.mul_add, show S * ((1 : Nat) : Int) = S by simp, Int.add_assoc]]
      rw [h]; exact ih
  | negSucc n =>
    induction n with
    | zero =>
      have h1 := h (r + S * Int.negSucc 0)
      rw [show r + S * Int.negSucc 0 + S = r by
        change r + S * (-1) + S = r; rw [Int.mul_neg, Int.mul_one]; omega] at h1
      exact h1.symm
    | succ n ih =>
      have h1 := h (r + S * Int.negSucc (n + 1))
      rw [show r + S * Int.negSucc (n + 1) + S = r + S * Int.negSucc n by
        change r + S * (-(n + 2 : Int)) + S = r + S * (-(n + 1 : Int))
        simp [Int.mul_neg, Int.mul_add]; omega] at h1
      exact h1.symm.trans ih

/-- Exact shift symmetries of `E2`, `E3`, `E4`. -/
theorem E2_step_eq (x : Int) : stepLine E2Init x = E2Init x := by
  have hper : ∀ z, E2Init (z + 2) = E2Init z := by intro z; unfold E2Init; simp
  have hbase : ∀ i : Nat, i < 2 → stepLine E2Init (i : Int) = E2Init (i : Int) := by decide
  have hdecomp : x = x % 2 + 2 * (x / 2) := by omega
  conv => lhs; rw [hdecomp]
  rw [periodic_mul_int 2 (stepLine E2Init) (r30Step_periodic 2 _ hper) (x / 2) (x % 2)]
  have hlt : (x % 2).toNat < 2 := by omega
  have heq : ((x % 2).toNat : Int) = x % 2 := by omega
  rw [← heq, hbase _ hlt, heq]
  unfold E2Init; simp

theorem E4_shift_sym (x : Int) : stepLine E4Init x = E4Init (x + 2) := by
  have hper : ∀ z, E4Init (z + 5) = E4Init z := by intro z; unfold E4Init; simp
  have hbase : ∀ i : Nat, i < 5 → stepLine E4Init (i : Int) = E4Init ((i : Int) + 2) := by decide
  have hdecomp : x = x % 5 + 5 * (x / 5) := by omega
  conv => lhs; rw [hdecomp]
  rw [periodic_mul_int 5 (stepLine E4Init) (r30Step_periodic 5 _ hper) (x / 5) (x % 5)]
  have hlt : (x % 5).toNat < 5 := by omega
  have heq : ((x % 5).toNat : Int) = x % 5 := by omega
  rw [← heq, hbase _ hlt, heq]
  unfold E4Init; simp [Int.add_emod]

theorem E3_step2_shift_sym (x : Int) : evol E3Init 2 x = E3Init (x + 1) := by
  have hper : ∀ z, E3Init (z + 4) = E3Init z := by intro z; unfold E3Init; simp
  have hper2 : ∀ z, evol E3Init 2 (z + 4) = evol E3Init 2 z := r30Iter_periodic 2 4 E3Init hper
  have hbase : ∀ i : Nat, i < 4 → evol E3Init 2 (i : Int) = E3Init ((i : Int) + 1) := by decide
  have hdecomp : x = x % 4 + 4 * (x / 4) := by omega
  conv => lhs; rw [hdecomp]
  rw [periodic_mul_int 4 (evol E3Init 2) hper2 (x / 4) (x % 4)]
  have hlt : (x % 4).toNat < 4 := by omega
  have heq : ((x % 4).toNat : Int) = x % 4 := by omega
  rw [← heq, hbase _ hlt, heq]
  unfold E3Init; simp [Int.add_emod]

/-! ## Section 2: Exact Causal-Diagonal Automaton & Theorem 4 (`E3` Unconditional & `E4` Bridge) -/

/-- Exact 1-step diagonal column update: given `H`-bit columns `c2` (at `pos - 2`), `c1` (at `pos - 1`),
and new bottom bit `b0` (at `t = 0, pos`), computes the `(H + 1)`-bit column `c0` at `pos` via
`d_{t+1}(pos) = rule (d_t(pos-2)) (d_t(pos-1)) (d_t(pos))`. -/
def diagNextColGo (c2 c1 : Nat) : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, t, cur, acc =>
    let acc' := if cur then acc ||| (1 <<< t) else acc
    let nxt := rule (c2.testBit t) (c1.testBit t) cur
    diagNextColGo c2 c1 rem (t + 1) nxt acc'

def diagNextCol (H c2 c1 : Nat) (b0 : Bool) : Nat :=
  diagNextColGo c2 c1 (H + 1) 0 b0 0

def bgColGo (E : Nat → Int → Bool) (t0 : Nat) (pos : Int) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let acc' := if E (t0 + k) (pos - (k : Int)) then acc ||| (1 <<< k) else acc
    bgColGo E t0 pos k acc'

def bgCol (E : Nat → Int → Bool) (H t0 : Nat) (pos : Int) : Nat :=
  bgColGo E t0 pos H 0

/-- Deduplicated list insertion for `(c1, c0)` state pairs. -/
def insertPair (p : Nat × Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  if l.contains p then l else p :: l

/-- Advance the frontier by 1 column at `pos`, keeping ONLY branches whose top bit `t = H`
STILL MATCHES `E(t0 + H, pos - H)` (i.e., branches that have NOT yet produced a defect at `t = H`). -/
def advanceDiagStep (E : Nat → Int → Bool) (H t0 : Nat) (pos : Int)
    (allowBoth : Bool) (forcedBit : Bool) (front : List (Nat × Nat)) : List (Nat × Nat) :=
  let topTarget := E (t0 + H) (pos - (H : Int))
  let maskH := (1 <<< H) - 1
  let tryBit (c2 c1 : Nat) (b : Bool) (acc : List (Nat × Nat)) : List (Nat × Nat) :=
    let c0 := diagNextCol H c2 c1 b
    if c0.testBit H == topTarget then
      insertPair (c1, c0 &&& maskH) acc
    else acc
  front.foldl (fun acc (c2, c1) =>
    if allowBoth then
      let acc1 := tryBit c2 c1 false acc
      tryBit c2 c1 true acc1
    else
      tryBit c2 c1 forcedBit acc) []

/-- Run the exact causal-diagonal automaton from `pos = L0` for `steps` columns (`L0 .. L0 + steps - 1`),
starting from the unique background history `(bgCol (L0-2), bgCol (L0-1))` with forced flipped bit at `L0`.
Returns `true` iff the frontier is EMPTY after `steps` columns (certifying `L(t0 + H) ≤ L0 + steps - 1 - H`). -/
def certDiagEmptyLoop (E : Nat → Int → Bool) (H t0 : Nat) : Nat → Int → List (Nat × Nat) → Bool
  | 0, _, front => front.isEmpty
  | rem + 1, pos, front =>
    if front.isEmpty then true
    else certDiagEmptyLoop E H t0 rem (pos + 1) (advanceDiagStep E H t0 pos true false front)

def certDiagEmpty (E : Nat → Int → Bool) (H t0 : Nat) (L0 : Int) (steps : Nat) : Bool :=
  let cInit2 := bgCol E H t0 (L0 - 2)
  let cInit1 := bgCol E H t0 (L0 - 1)
  let bFlip := !(E t0 L0)
  let f1 := advanceDiagStep E H t0 L0 false bFlip [(cInit2, cInit1)]
  if steps == 0 then false else certDiagEmptyLoop E H t0 (steps - 1) (L0 + 1) f1

/-- Fast table-backed `E3` evaluator for `decide` (`S = 4, T = 8`). -/
def E3Fast (t : Nat) (x : Int) : Bool :=
  let r := ((x % 4 + 4) % 4).toNat
  match t % 8 with
  | 0 => r == 3
  | 1 => r == 0 || r == 2 || r == 3
  | 2 => r == 2
  | 3 => r == 3 || r == 1 || r == 2
  | 4 => r == 1
  | 5 => r == 2 || r == 0 || r == 1
  | 6 => r == 0
  | _ => r == 1 || r == 3 || r == 0

theorem E3Fast_eq_E3 (t : Nat) (x : Int) : E3Fast t x = E3 t x := by
  -- Prove `E3Fast` satisfies `E3Fast 0 x = E3Init x` and `E3Fast (t+1) x = stepLine (E3Fast t) x`!
  have h0 : ∀ z, E3Fast 0 z = E3Init z := by
    intro z; unfold E3Fast E3Init
    have hmod : ((z % 4 + 4) % 4).toNat = (z % 4).toNat := by omega
    have hlt : (z % 4).toNat < 4 := by omega
    have heq : ((z % 4).toNat : Int) = z % 4 := by omega
    simp only [Nat.zero_mod, hmod]
    have h4 : ∀ i : Nat, i < 4 → (i == 3) = ((i : Int) == 3) := by decide
    rw [h4 _ hlt, heq]
  have hstep : ∀ s z, E3Fast (s + 1) z = stepLine (E3Fast s) z := by
    intro s z
    have hper : ∀ k w, E3Fast k (w + 4) = E3Fast k w := by
      intro k w; unfold E3Fast
      have h1 : (w + 4) % 4 = w % 4 := by omega
      rw [h1]
    have hmod : ∀ k w, E3Fast k w = E3Fast k (w % 4) := by
      intro k w; unfold E3Fast; simp
    have hchk : ∀ r8 < 8, ∀ r4 : Nat, r4 < 4 →
        E3Fast (r8 + 1) (r4 : Int) = stepLine (E3Fast r8) (r4 : Int) := by decide
    have hper_t : ∀ k w, E3Fast k w = E3Fast (k % 8) w := by
      intro k w; unfold E3Fast; simp
    have hs1 : E3Fast (s + 1) z = E3Fast (s % 8 + 1) (z % 4) := by
      rw [hmod (s + 1) z]; unfold E3Fast
      have hm : (s + 1) % 8 = (s % 8 + 1) % 8 := by omega
      rw [hm]
    have hs2 : stepLine (E3Fast s) z = stepLine (E3Fast (s % 8)) (z % 4) := by
      (try unfold stepLine)
      rw [hper_t s (z - 1), hper_t s z, hper_t s (z + 1)]
      have h1 : E3Fast (s % 8) (z - 1) = E3Fast (s % 8) (z % 4 - 1) := by
        unfold E3Fast
        have he : ((z - 1) % 4 + 4) % 4 = ((z % 4 - 1) % 4 + 4) % 4 := by omega
        rw [he]
      have h2 : E3Fast (s % 8) z = E3Fast (s % 8) (z % 4) := hmod _ _
      have h3 : E3Fast (s % 8) (z + 1) = E3Fast (s % 8) (z % 4 + 1) := by
        unfold E3Fast
        have he : ((z + 1) % 4 + 4) % 4 = ((z % 4 + 1) % 4 + 4) % 4 := by omega
        rw [he]
      rw [h1, h2, h3]
    rw [hs1, hs2]
    have hlt4 : (z % 4).toNat < 4 := by omega
    have heq4 : ((z % 4).toNat : Int) = z % 4 := by omega
    rw [← heq4]; exact hchk (s % 8) (Nat.mod_lt s (by omega)) _ hlt4
  induction t generalizing x with
  | zero => exact h0 x
  | succ t ih =>
    rw [hstep t x]; (try unfold stepLine)
    rw [ih (x - 1), ih x, ih (x + 1)]; rfl

/-- Soundness of `diagNextCol`: bit `t` (`t ≤ H`) of `diagNextCol H c2 c1 b0` equals the exact
Rule 30 diagonal evolution `d_t(pos)` whenever `c2, c1` encode `d_t(pos - 2), d_t(pos - 1)` for `t < H`. -/
theorem diagNextCol_sound (H : Nat) (E' : Int → Bool) (pos : Int) (c2 c1 : Nat)
    (hc2 : ∀ t, t < H → c2.testBit t = evol E' t (pos - 2 - (t : Int)))
    (hc1 : ∀ t, t < H → c1.testBit t = evol E' t (pos - 1 - (t : Int))) :
    ∀ t, t ≤ H → (diagNextCol H c2 c1 (E' pos)).testBit t = evol E' t (pos - (t : Int)) := by
  -- Prove invariant of `diagNextCol.go`:
  have hgo : ∀ rem t cur acc,
      t + rem = H + 1 →
      (0 < rem → cur = evol E' t (pos - (t : Int))) →
      (∀ i, i < t → acc.testBit i = evol E' i (pos - (i : Int))) →
      (∀ i, t ≤ i → acc.testBit i = false) →
      ∀ i, i ≤ H → (diagNextColGo c2 c1 rem t cur acc).testBit i = evol E' i (pos - (i : Int)) := by
    intro rem; induction rem with
    | zero =>
      intro t cur acc hsum _ hlt _ i hi
      unfold diagNextColGo; exact hlt i (by omega)
    | succ rem ih =>
      intro t cur acc hsum hcur hlt hge i hi
      have hcur' : cur = evol E' t (pos - (t : Int)) := hcur (by omega)
      unfold diagNextColGo
      dsimp only
      apply ih (t + 1) (rule (c2.testBit t) (c1.testBit t) cur)
        (if cur then acc ||| (1 <<< t) else acc) (by omega)
      · intro hrem
        have htH : t < H := by omega
        rw [hc2 t htH, hc1 t htH, hcur']
        change rule (evol E' t (pos - 2 - (t : Int))) (evol E' t (pos - 1 - (t : Int))) (evol E' t (pos - (t : Int))) =
          rule (evol E' t (pos - ((t + 1 : Nat) : Int) - 1)) (evol E' t (pos - ((t + 1 : Nat) : Int))) (evol E' t (pos - ((t + 1 : Nat) : Int) + 1))
        have e1 : pos - ((t + 1 : Nat) : Int) - 1 = pos - 2 - (t : Int) := by omega
        have e2 : pos - ((t + 1 : Nat) : Int) = pos - 1 - (t : Int) := by omega
        have e3 : pos - 1 - (t : Int) + 1 = pos - (t : Int) := by omega
        rw [e1, e2, e3]
      · intro j hj
        by_cases hjt : j < t
        · cases cur with
          | false => exact hlt j hjt
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have hnot : ¬ (j ≥ t) := by omega
            simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
            exact hlt j hjt
        · have hjeq : j = t := by omega
          subst hjeq; rw [← hcur']
          cases hc : cur with
          | false => exact hge j (Nat.le_refl j)
          | true => simp [Nat.testBit_or, Nat.testBit_shiftLeft]
      · intro j hj
        cases cur with
        | false => exact hge j (by omega)
        | true =>
          simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
          rw [hge j (by omega), Bool.false_or]
          have h10 : (1 : Nat).testBit (j - t) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
              (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [h10]
      · exact hi
  exact hgo (H + 1) 0 (E' pos) 0 (by omega) (fun _ => by simp [evol_zero_fn]) (fun _ hi => by omega) (fun _ _ => by simp)

/-- Soundness of `certDiagEmpty`: if `certDiagEmpty E H t0 L0 steps = true`, then EVERY perturbed
configuration `E'` agreeing with `E t0` on `x < L0` and differing at `L0` produces a defect at time
`t0 + H` at some site `x ≤ L0 + steps - 1 - H`! -/
theorem certDiagEmpty_sound (E : Nat → Int → Bool) (hE : ∀ t, E (t + 1) = stepLine (E t))
    (H t0 : Nat) (L0 : Int) (steps : Nat) (hsteps : 1 ≤ steps)
    (hcert : certDiagEmpty E H t0 L0 steps = true)
    (E' : Int → Bool) (hL : ExactLeft L0 (defect (E t0) E')) :
    ∃ x : Int, x ≤ L0 + (steps : Int) - 1 - (H : Int) ∧ defect (E (t0 + H)) (evol E' H) x = true := by
  -- Proof by contradiction: if `∀ x ≤ L0 + steps - 1 - H, evol E' H x = E (t0 + H) x`,
  -- then the actual column pair `(col(pos-1), col(pos))` stays in the frontier at every step,
  -- contradicting `front.isEmpty = true`!
  apply Classical.byContradiction; intro hno
  have hmatch : ∀ x : Int, x ≤ L0 + (steps : Int) - 1 - (H : Int) → evol E' H x = E (t0 + H) x := by
    intro x hx
    cases hd : defect (E (t0 + H)) (evol E' H) x
    · unfold defect at hd; cases ha : evol E' H x <;> cases hb : E (t0 + H) x <;> simp_all
    · exfalso; exact hno ⟨x, hx, hd⟩
  have hE_iter : ∀ s, E (t0 + s) = evol (E t0) s := by
    intro s; induction s with
    | zero => rfl
    | succ s ih => rw [← Nat.add_assoc, hE, ih]; rfl
  -- Exact column bitmask of `E'` at `pos`:
  let trueCol (pos : Int) : Nat := bgCol (fun t x => evol E' (t - t0) x) H t0 pos
  have hbg_bit : ∀ (F : Nat → Int → Bool) (pos : Int) (t : Nat), t < H →
      (bgCol F H t0 pos).testBit t = F (t0 + t) (pos - (t : Int)) := by
    intro F pos t ht
    have hgo : ∀ k acc, k ≤ H → (∀ i, k ≤ i → i < H → acc.testBit i = F (t0 + i) (pos - (i : Int))) →
        (∀ i, i < k → acc.testBit i = false) →
        ∀ i, i < H → (bgColGo F t0 pos k acc).testBit i = F (t0 + i) (pos - (i : Int)) := by
      intro k; induction k with
      | zero => intro acc _ hge _ i hi; unfold bgColGo; exact hge i (Nat.zero_le i) hi
      | succ k ih =>
        intro acc hk hge hlt i hi; unfold bgColGo; dsimp only
        apply ih _ (by omega)
        · intro j hj1 hj2
          by_cases hjk : k = j
          · subst hjk
            cases hc : F (t0 + k) (pos - (k : Int)) with
            | false => exact hlt k (by omega)
            | true => simp [Nat.testBit_or, Nat.testBit_shiftLeft]
          · cases F (t0 + k) (pos - (k : Int)) with
            | false => exact hge j (by omega) hj2
            | true =>
              simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              have h10 : (1 : Nat).testBit (j - k) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [h10, hge j (by omega) hj2]
        · intro j hj
          cases F (t0 + k) (pos - (k : Int)) with
          | false => exact hlt j (by omega)
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have hnot : ¬ (j ≥ k) := by omega
            simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
            exact hlt j (by omega)
        · exact hi
    exact hgo H 0 (Nat.le_refl H) (fun _ h1 h2 => by omega) (fun _ _ => by simp) t ht
  -- `trueCol (L0 - 2)` and `trueCol (L0 - 1)` equal `bgCol E H t0 (L0 - 2)` and `bgCol E H t0 (L0 - 1)`:
  have hcol_agree : ∀ pos : Int, pos < L0 → trueCol pos = bgCol E H t0 pos := by
    intro pos hpos
    apply Nat.eq_of_testBit_eq; intro t
    by_cases ht : t < H
    · rw [hbg_bit _ pos t ht, hbg_bit E pos t ht]
      have hsub : t0 + t - t0 = t := Nat.add_sub_cancel_left t0 t
      rw [hsub, hE_iter t]
      have hdef := defect_left_lower_bound t (E t0) E' L0 hL.2 (pos - (t : Int)) (by omega)
      unfold defect at hdef
      cases ha : evol E' t (pos - (t : Int)) <;> cases hb : evol (E t0) t (pos - (t : Int)) <;> simp_all
    · -- Both `< 2^H` so bit `t ≥ H` is `false`!
      have hlt_bg : ∀ (F : Nat → Int → Bool) (p : Int) (k acc : Nat),
          (∀ j, H ≤ j → acc.testBit j = false) → k ≤ H → (bgColGo F t0 p k acc).testBit t = false := by
        intro F p k; induction k with
        | zero => intro acc hacc _; unfold bgColGo; exact hacc t (by omega)
        | succ k ih =>
          intro acc hacc hk; unfold bgColGo; dsimp only
          apply ih _ (fun j hj => ?_) (by omega)
          cases F (t0 + k) (p - (k : Int)) with
          | false => exact hacc j hj
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have h10 : (1 : Nat).testBit (j - k) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [hacc j hj, h10]
      dsimp only [trueCol]; unfold bgCol
      rw [hlt_bg _ pos H 0 (fun _ _ => by simp) (Nat.le_refl H),
          hlt_bg E pos H 0 (fun _ _ => by simp) (Nat.le_refl H)]
  -- Helper: membership preservation under `insertPair` and `advanceDiagStep`:
  have hmem_insert : ∀ (p q : Nat × Nat) (l : List (Nat × Nat)),
      (p = q ∨ q ∈ l) → q ∈ insertPair p l := by
    intro p q l h
    unfold insertPair
    split
    · rename_i hcon
      rcases h with rfl | hmem
      · exact List.contains_iff_mem.mp hcon
      · exact hmem
    · rcases h with rfl | hmem
      · exact List.Mem.head _
      · exact List.Mem.tail _ hmem
  have hadv_mem : ∀ (pos : Int) (allowBoth : Bool) (forcedBit : Bool) (front : List (Nat × Nat)),
      (trueCol (pos - 2), trueCol (pos - 1)) ∈ front →
      (allowBoth = true ∨ forcedBit = E' pos) →
      evol E' H (pos - (H : Int)) = E (t0 + H) (pos - (H : Int)) →
      (trueCol (pos - 1), trueCol pos) ∈ advanceDiagStep E H t0 pos allowBoth forcedBit front := by
    intro pos allowBoth forcedBit front hmem hbit htop
    have hc2 : ∀ t, t < H → (trueCol (pos - 2)).testBit t = evol E' t (pos - 2 - (t : Int)) := by
      intro t ht; rw [hbg_bit _ (pos - 2) t ht, Nat.add_sub_cancel_left]
    have hc1 : ∀ t, t < H → (trueCol (pos - 1)).testBit t = evol E' t (pos - 1 - (t : Int)) := by
      intro t ht; rw [hbg_bit _ (pos - 1) t ht, Nat.add_sub_cancel_left]
    have hnxt := diagNextCol_sound H E' pos (trueCol (pos - 2)) (trueCol (pos - 1)) hc2 hc1
    have htop_eq : (diagNextCol H (trueCol (pos - 2)) (trueCol (pos - 1)) (E' pos)).testBit H =
        E (t0 + H) (pos - (H : Int)) := (hnxt H (Nat.le_refl H)).trans htop
    have hmask_eq : (diagNextCol H (trueCol (pos - 2)) (trueCol (pos - 1)) (E' pos)) &&& ((1 <<< H) - 1) = trueCol pos := by
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_and]
      have hmask_bit : ((1 <<< H) - 1).testBit t = decide (t < H) := by
        have h1 : 1 <<< H = 2 ^ H := by simp [Nat.shiftLeft_eq]
        rw [h1, Nat.testBit_two_pow_sub_one]
      rw [hmask_bit]
      by_cases ht : t < H
      · simp only [ht, decide_true, Bool.and_true]
        rw [hnxt t (by omega), hbg_bit _ pos t ht, Nat.add_sub_cancel_left]
      · simp only [ht, decide_false, Bool.and_false]
        have hlt_bg : ∀ (F : Nat → Int → Bool) (p : Int) (k acc : Nat),
            (∀ j, H ≤ j → acc.testBit j = false) → k ≤ H → (bgColGo F t0 p k acc).testBit t = false := by
          intro F p k; induction k with
          | zero => intro acc hacc _; unfold bgColGo; exact hacc t (by omega)
          | succ k ih =>
            intro acc hacc hk; unfold bgColGo; dsimp only
            apply ih _ (fun j hj => ?_) (by omega)
            cases F (t0 + k) (p - (k : Int)) with
            | false => exact hacc j hj
            | true =>
              simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              have h10 : (1 : Nat).testBit (j - k) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [hacc j hj, h10]
        exact (hlt_bg _ pos H 0 (fun _ _ => by simp) (Nat.le_refl H)).symm
    -- Show foldl preserves membership and adds `(trueCol (pos-1), trueCol pos)` when visiting `(trueCol (pos-2), trueCol (pos-1))`:
    unfold advanceDiagStep
    dsimp only
    let stepFn := fun (acc : List (Nat × Nat)) (p : Nat × Nat) =>
      let c2 := p.1; let c1 := p.2
      if allowBoth then
        let acc1 := if (diagNextCol H c2 c1 false).testBit H == E (t0 + H) (pos - (H : Int)) then
          insertPair (c1, diagNextCol H c2 c1 false &&& ((1 <<< H) - 1)) acc else acc
        if (diagNextCol H c2 c1 true).testBit H == E (t0 + H) (pos - (H : Int)) then
          insertPair (c1, diagNextCol H c2 c1 true &&& ((1 <<< H) - 1)) acc1 else acc1
      else
        if (diagNextCol H c2 c1 forcedBit).testBit H == E (t0 + H) (pos - (H : Int)) then
          insertPair (c1, diagNextCol H c2 c1 forcedBit &&& ((1 <<< H) - 1)) acc else acc
    have hfold_mono : ∀ (l acc : List (Nat × Nat)) (q : Nat × Nat), q ∈ acc → q ∈ l.foldl stepFn acc := by
      intro l; induction l with
      | nil => intro acc q hq; exact hq
      | cons hd tl ih =>
        intro acc q hq; apply ih
        dsimp only [stepFn]; split
        · split
          · split <;> (try apply hmem_insert; right) <;> (try apply hmem_insert; right) <;> exact hq
          · split
            · exact hmem_insert _ _ _ (Or.inr hq)
            · exact hq
        · split
          · exact hmem_insert _ _ _ (Or.inr hq)
          · exact hq
    have hfold_hit : ∀ (l acc : List (Nat × Nat)),
        (trueCol (pos - 2), trueCol (pos - 1)) ∈ l →
        (trueCol (pos - 1), trueCol pos) ∈ l.foldl stepFn acc := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro acc hm
        cases hm with
        | head =>
          dsimp only [List.foldl]
          apply hfold_mono
          dsimp only [stepFn]
          rcases hbit with rfl | rfl
          · simp only [↓reduceIte]
            cases hEp : E' pos
            · rw [hEp] at htop_eq hmask_eq
              have hbeq : ((diagNextCol H (trueCol (pos - 2)) (trueCol (pos - 1)) false).testBit H ==
                  E (t0 + H) (pos - (H : Int))) = true := beq_iff_eq.mpr htop_eq
              simp only [hbeq, ↓reduceIte, hmask_eq]
              split
              · exact hmem_insert _ _ _ (Or.inr (hmem_insert _ _ _ (Or.inl rfl)))
              · exact hmem_insert _ _ _ (Or.inl rfl)
            · rw [hEp] at htop_eq hmask_eq
              have hbeq : ((diagNextCol H (trueCol (pos - 2)) (trueCol (pos - 1)) true).testBit H ==
                  E (t0 + H) (pos - (H : Int))) = true := beq_iff_eq.mpr htop_eq
              simp only [hbeq, ↓reduceIte, hmask_eq]
              exact hmem_insert _ _ _ (Or.inl rfl)
          · split
            · cases hEp : E' pos
              · rw [hEp] at htop_eq hmask_eq
                have hbeq : ((diagNextCol H (trueCol (pos - 2)) (trueCol (pos - 1)) false).testBit H ==
                    E (t0 + H) (pos - (H : Int))) = true := beq_iff_eq.mpr htop_eq
                simp only [hbeq, ↓reduceIte, hmask_eq]
                split
                · exact hmem_insert _ _ _ (Or.inr (hmem_insert _ _ _ (Or.inl rfl)))
                · exact hmem_insert _ _ _ (Or.inl rfl)
              · rw [hEp] at htop_eq hmask_eq
                have hbeq : ((diagNextCol H (trueCol (pos - 2)) (trueCol (pos - 1)) true).testBit H ==
                    E (t0 + H) (pos - (H : Int))) = true := beq_iff_eq.mpr htop_eq
                simp only [hbeq, ↓reduceIte, hmask_eq]
                exact hmem_insert _ _ _ (Or.inl rfl)
            · have hbeq : ((diagNextCol H (trueCol (pos - 2)) (trueCol (pos - 1)) (E' pos)).testBit H ==
                  E (t0 + H) (pos - (H : Int))) = true := beq_iff_eq.mpr htop_eq
              simp only [hbeq, ↓reduceIte, hmask_eq]
              exact hmem_insert _ _ _ (Or.inl rfl)
        | tail _ htl => exact ih _ htl
    exact hfold_hit front [] hmem
  -- Now trace `certDiagEmpty` from `L0` to `L0 + steps - 1`:
  unfold certDiagEmpty at hcert
  have hne0 : (steps == 0) = false := beq_false_of_ne (by omega)
  simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hcert
  have hflip : (!(E t0 L0)) = E' L0 := by
    have h1 := hL.1; unfold defect at h1
    cases ha : E t0 L0 <;> cases hb : E' L0 <;> simp_all
  have hf1 : (trueCol (L0 - 1), trueCol L0) ∈
      advanceDiagStep E H t0 L0 false (!(E t0 L0)) [(bgCol E H t0 (L0 - 2), bgCol E H t0 (L0 - 1))] := by
    apply hadv_mem L0 false (!(E t0 L0))
    · rw [hcol_agree (L0 - 2) (by omega), hcol_agree (L0 - 1) (by omega)]; exact List.Mem.head _
    · exact Or.inr hflip
    · exact hmatch (L0 - (H : Int)) (by omega)
  have hloop : ∀ (rem : Nat) (pos : Int) (front : List (Nat × Nat)),
      pos + (rem : Int) = L0 + (steps : Int) →
      (trueCol (pos - 2), trueCol (pos - 1)) ∈ front →
      certDiagEmptyLoop E H t0 rem pos front = false := by
    intro rem; induction rem with
    | zero =>
      intro pos front _ hm
      unfold certDiagEmptyLoop
      cases front with
      | nil => cases hm
      | cons _ _ => rfl
    | succ rem ih =>
      intro pos front hpos hm
      unfold certDiagEmptyLoop
      cases hfr : front with
      | nil => rw [hfr] at hm; cases hm
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        apply ih (pos + 1) _ (by omega)
        have hstep_mem := hadv_mem pos true false (hd :: tl) (by rw [← hfr]; exact hm) (Or.inl rfl)
          (hmatch (pos - (H : Int)) (by omega))
        rw [show pos + 1 - 2 = pos - 1 by omega, show pos + 1 - 1 = pos by omega]
        exact hstep_mem
  have hfalse := hloop (steps - 1) (L0 + 1) _ (by omega)
    (by rw [show L0 + 1 - 2 = L0 - 1 by omega, show L0 + 1 - 1 = L0 by omega]; exact hf1)
  rw [hfalse] at hcert; cases hcert

set_option maxRecDepth 50000 in
/-- Kernel-verified exact causal-diagonal certificates for `E3` (`0001`, `S=4, T=8`):
- Even `t0 ∈ {0, 2, 4, 6}`, `H = 8`: `max dL = -1` (`steps = 8`),
- Even `t0 ∈ {0, 2, 4, 6}`, `H = 1..7`: `max dL ≤ 1` (`steps = H + 2`),
- Odd `t0 ∈ {1, 3, 5, 7}`, `H = 1`: `max dL ≤ 6` (`steps = 8`). -/
theorem E3_causal_diag_certs :
    (∀ k < 4, ∀ r : Nat, r < 4 → certDiagEmpty E3Fast 8 (2 * k) (r : Int) 8 = true) ∧
    (∀ k < 4, ∀ r : Nat, r < 4 → ∀ H < 8, 1 ≤ H → certDiagEmpty E3Fast H (2 * k) (r : Int) (H + 2) = true) ∧
    (∀ k < 4, ∀ r : Nat, r < 4 → certDiagEmpty E3Fast 1 (2 * k + 1) (r : Int) 8 = true) := by
  decide

/-- General all-`t` forced linear expansion induction from a period-`H` certificate `dL ≤ -1`. -/
theorem forced_expansion_induction (E : Nat → Int → Bool) (hE : ∀ t, E (t + 1) = stepLine (E t))
    (H Dmax : Nat) (hH : 1 ≤ H)
    (hstepH : ∀ t0 L0 E', ExactLeft L0 (defect (E t0) E') →
      ∃ x : Int, x ≤ L0 - 1 ∧ defect (E (t0 + H)) (evol E' H) x = true)
    (hrem : ∀ r t0 L0 E', r < H → ExactLeft L0 (defect (E t0) E') →
      ∃ x : Int, x ≤ L0 + (Dmax : Int) ∧ defect (E (t0 + r)) (evol E' r) x = true)
    (t0 : Nat) (L0 R0 : Int) (E' : Int → Bool)
    (hL0 : ExactLeft L0 (defect (E t0) E')) (hR0 : ExactRight R0 (defect (E t0) E')) :
    ∀ t : Nat, ∃ Lt : Int, ExactLeft Lt (defect (E (t0 + t)) (evol E' t)) ∧
      ExactRight (R0 + (t : Int)) (defect (E (t0 + t)) (evol E' t)) ∧
      Lt ≤ L0 - ((t / H : Nat) : Int) + (Dmax : Int) ∧
      (H : Int) * ((R0 + (t : Int) - Lt + 1)) ≥
        ((H + 1 : Nat) : Int) * (t : Int) + (H : Int) * (R0 - L0 + 1) - (H : Int) * (Dmax : Int) - ((H - 1 : Nat) : Int) := by
  have hE_iter : ∀ a b, E (a + b) = evol (E a) b := by
    intro a b; induction b with
    | zero => rfl
    | succ b ih => rw [← Nat.add_assoc, hE, ih]; rfl
  -- Induction on `q` for `t = q * H`:
  have hq : ∀ q : Nat, ∃ Lq : Int, ExactLeft Lq (defect (E (t0 + q * H)) (evol E' (q * H))) ∧
      Lq ≤ L0 - (q : Int) := by
    intro q; induction q with
    | zero => exact ⟨L0, by simpa [evol_succ, evol_zero_fn] using hL0, by omega⟩
    | succ q ih =>
      obtain ⟨Lq, hLq, hLq_le⟩ := ih
      have hx := hstepH (t0 + q * H) Lq (evol E' (q * H)) hLq
      obtain ⟨x, hxle, hxdef⟩ := hx
      have hadd : (q + 1) * H = H + q * H := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hlow := defect_left_lower_bound H (E (t0 + q * H)) (evol E' (q * H)) Lq hLq.2
      rw [← hE_iter (t0 + q * H) H] at hlow
      obtain ⟨L', _, hL'x, hL'ex⟩ := exists_exactLeft_of_bound (Lq - (H : Int)) x _ hlow hxdef
      refine ⟨L', ?_, by omega⟩
      rw [hadd, r30Iter_add, show t0 + (H + q * H) = t0 + q * H + H by omega]
      exact hL'ex
  intro t
  let q := t / H
  let r := t % H
  obtain ⟨Lq, hLq, hLq_le⟩ := hq q
  have htr : t = r + q * H := by dsimp only [q, r]; rw [Nat.add_comm, Nat.mul_comm]; exact (Nat.div_add_mod t H).symm
  obtain ⟨x, hxle, hxdef⟩ := hrem r (t0 + q * H) Lq (evol E' (q * H)) (Nat.mod_lt t (by omega)) hLq
  have hlow := defect_left_lower_bound r (E (t0 + q * H)) (evol E' (q * H)) Lq hLq.2
  rw [← hE_iter (t0 + q * H) r] at hlow
  obtain ⟨Lt, _, hLtx, hLtex⟩ := exists_exactLeft_of_bound (Lq - (r : Int)) x _ hlow hxdef
  have hRt := defect_right_edge_iter t (E t0) E' R0 hR0
  rw [← hE_iter t0 t] at hRt
  refine ⟨Lt, ?_, hRt, ?_, ?_⟩
  · rw [htr, r30Iter_add, show t0 + (r + q * H) = t0 + q * H + r by omega]; exact hLtex
  · dsimp only [q] at hLq_le; omega
  · have hdiv : (H : Int) * ((t / H : Nat) : Int) ≥ (t : Int) - ((H - 1 : Nat) : Int) := by
      have h1 : t = H * (t / H) + t % H := (Nat.div_add_mod t H).symm
      have h2 : t % H ≤ H - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt t (by omega))
      have hnat : t ≤ H * (t / H) + (H - 1) :=
        Nat.le_trans (Nat.le_of_eq h1) (Nat.add_le_add_left h2 (H * (t / H)))
      have hint : (t : Int) ≤ ((H * (t / H) + (H - 1) : Nat) : Int) := Int.ofNat_le.mpr hnat
      rw [Int.natCast_add, Int.natCast_mul] at hint
      omega
    have hmulH : (H : Int) * (R0 + (t : Int) - Lt + 1) ≥
        (H : Int) * (R0 + (t : Int) - (L0 - ((t / H : Nat) : Int) + (Dmax : Int)) + 1) := by
      have hle : R0 + (t : Int) - (L0 - ((t / H : Nat) : Int) + (Dmax : Int)) + 1 ≤ R0 + (t : Int) - Lt + 1 := by omega
      exact Int.mul_le_mul_of_nonneg_left hle (by omega)
    have hexp : (H : Int) * (R0 + (t : Int) - (L0 - ((t / H : Nat) : Int) + (Dmax : Int)) + 1) =
        (H : Int) * (t : Int) + (H : Int) * ((t / H : Nat) : Int) + (H : Int) * (R0 - L0 + 1) - (H : Int) * (Dmax : Int) := by
      have h1 : R0 + (t : Int) - (L0 - ((t / H : Nat) : Int) + (Dmax : Int)) + 1 =
          (t : Int) + ((t / H : Nat) : Int) + (R0 - L0 + 1) - (Dmax : Int) := by omega
      rw [h1]; simp [Int.mul_add, Int.mul_sub]
    have hH1 : ((H + 1 : Nat) : Int) * (t : Int) = (H : Int) * (t : Int) + (t : Int) := by
      rw [Int.natCast_add, Int.add_mul, show ((1 : Nat) : Int) * (t : Int) = (t : Int) by simp]
    omega

/-- At every even starting time a finite nonempty E3 defect satisfies
`8 W(t) ≥ 9t + 8 W(0) - 15`. E4 shifts by two after one step. Under the two stated
left-edge hypotheses its bound is `20 W(t) ≥ 21t + 20 W(0) - 20 Dmax - 19`. -/
theorem E3_unconditional_forced_expansion_and_E4_bridge :
    (∀ (k : Nat) (L0 R0 : Int) (E' : Int → Bool),
      ExactLeft L0 (defect (E3 (2 * k)) E') → ExactRight R0 (defect (E3 (2 * k)) E') →
      ∀ t : Nat, ∃ Lt : Int, ExactLeft Lt (defect (E3 (2 * k + t)) (evol E' t)) ∧
        ExactRight (R0 + (t : Int)) (defect (E3 (2 * k + t)) (evol E' t)) ∧
        Lt ≤ L0 - ((t / 8 : Nat) : Int) + 1 ∧
        8 * (R0 + (t : Int) - Lt + 1) ≥ 9 * (t : Int) + 8 * (R0 - L0 + 1) - 15) ∧
    (∀ x : Int, stepLine E4Init x = E4Init (x + 2)) ∧
    (∀ (Dmax : Nat),
      (∀ t0 L0 E', ExactLeft L0 (defect (E4 t0) E') →
        ∃ x : Int, x ≤ L0 - 1 ∧ defect (E4 (t0 + 20)) (evol E' 20) x = true) →
      (∀ r t0 L0 E', r < 20 → ExactLeft L0 (defect (E4 t0) E') →
        ∃ x : Int, x ≤ L0 + (Dmax : Int) ∧ defect (E4 (t0 + r)) (evol E' r) x = true) →
      ∀ t0 L0 R0 E', ExactLeft L0 (defect (E4 t0) E') → ExactRight R0 (defect (E4 t0) E') →
      ∀ t : Nat, ∃ Lt : Int, ExactLeft Lt (defect (E4 (t0 + t)) (evol E' t)) ∧
        ExactRight (R0 + (t : Int)) (defect (E4 (t0 + t)) (evol E' t)) ∧
        Lt ≤ L0 - ((t / 20 : Nat) : Int) + (Dmax : Int) ∧
        20 * (R0 + (t : Int) - Lt + 1) ≥ 21 * (t : Int) + 20 * (R0 - L0 + 1) - 20 * (Dmax : Int) - 19) := by
  have hE3_step : ∀ t, E3 (t + 1) = stepLine (E3 t) := fun _ => rfl
  have hE4_step : ∀ t, E4 (t + 1) = stepLine (E4 t) := fun _ => rfl
  -- Transfer `E3_causal_diag_certs` to any even `t0 = 2 * k` and any `L0 : Int` by `(mod 8, mod 4)` periodicity:
  have hE3_cert_any : ∀ (k : Nat) (L0 : Int) (H steps : Nat),
      certDiagEmpty E3Fast H (2 * (k % 4)) ((L0 % 4 + 4) % 4) steps = true →
      certDiagEmpty E3 H (2 * k) L0 steps = true := by
    intro k L0 H steps hc
    have hE3_per : ∀ s x, E3Fast (2 * (k % 4) + s) (((L0 % 4 + 4) % 4) + x) = E3 (2 * k + s) (L0 + x) := by
      intro s x
      rw [← E3Fast_eq_E3 (2 * k + s) (L0 + x)]
      unfold E3Fast
      have ht : (2 * (k % 4) + s) % 8 = (2 * k + s) % 8 := by omega
      have hx : ((((L0 % 4 + 4) % 4 + x) % 4 + 4) % 4) = ((L0 + x) % 4 + 4) % 4 := by omega
      rw [ht, hx]
    -- Show `certDiagEmpty` only evaluates `E (t0 + s) (L0 + dx)`!
    have hbg_eq : ∀ dx : Int, bgCol E3Fast H (2 * (k % 4)) (((L0 % 4 + 4) % 4) + dx) =
        bgCol E3 H (2 * k) (L0 + dx) := by
      intro dx; unfold bgCol
      have hgo : ∀ m acc, bgColGo E3Fast (2 * (k % 4)) (((L0 % 4 + 4) % 4) + dx) m acc =
          bgColGo E3 (2 * k) (L0 + dx) m acc := by
        intro m; induction m with
        | zero => intro _; rfl
        | succ m ih =>
          intro acc; unfold bgColGo
          have he := hE3_per m (dx - (m : Int))
          rw [show ((L0 % 4 + 4) % 4) + dx - (m : Int) = ((L0 % 4 + 4) % 4) + (dx - (m : Int)) by omega,
              show L0 + dx - (m : Int) = L0 + (dx - (m : Int)) by omega, he]
          exact ih _
      exact hgo H 0
    have hadv_eq : ∀ dx allowBoth fb front,
        advanceDiagStep E3Fast H (2 * (k % 4)) (((L0 % 4 + 4) % 4) + dx) allowBoth fb front =
        advanceDiagStep E3 H (2 * k) (L0 + dx) allowBoth fb front := by
      intro dx allowBoth fb front; unfold advanceDiagStep
      have he := hE3_per H (dx - (H : Int))
      rw [show ((L0 % 4 + 4) % 4) + dx - (H : Int) = ((L0 % 4 + 4) % 4) + (dx - (H : Int)) by omega,
          show L0 + dx - (H : Int) = L0 + (dx - (H : Int)) by omega, he]
    have hloop_eq : ∀ rem dx front,
        certDiagEmptyLoop E3Fast H (2 * (k % 4)) rem (((L0 % 4 + 4) % 4) + dx) front =
        certDiagEmptyLoop E3 H (2 * k) rem (L0 + dx) front := by
      intro rem; induction rem with
      | zero => intro _ _; rfl
      | succ rem ih =>
        intro dx front; unfold certDiagEmptyLoop
        split
        · rfl
        · rw [hadv_eq dx true false front,
              show ((L0 % 4 + 4) % 4) + dx + 1 = ((L0 % 4 + 4) % 4) + (dx + 1) by omega,
              show L0 + dx + 1 = L0 + (dx + 1) by omega]
          exact ih (dx + 1) _
    unfold certDiagEmpty at hc ⊢
    have h0 := hE3_per 0 0; simp only [Nat.add_zero, Int.add_zero] at h0
    have hm2 := hbg_eq (-2); have hm1 := hbg_eq (-1)
    have hstep0 := hadv_eq 0 false (!(E3 (2 * k) L0)) [(bgCol E3 H (2 * k) (L0 - 2), bgCol E3 H (2 * k) (L0 - 1))]
    simp only [Int.add_zero] at hstep0
    have h1 := hloop_eq (steps - 1) 1
    rw [show ((L0 % 4 + 4) % 4) + (-2) = ((L0 % 4 + 4) % 4) - 2 by omega,
        show L0 + (-2) = L0 - 2 by omega] at hm2
    rw [show ((L0 % 4 + 4) % 4) + (-1) = ((L0 % 4 + 4) % 4) - 1 by omega,
        show L0 + (-1) = L0 - 1 by omega] at hm1
    dsimp only at hc ⊢
    rw [h0, hm2, hm1, hstep0, h1] at hc
    exact hc
  refine ⟨?_, E4_shift_sym, fun Dmax h20 hrem t0 L0 R0 E' hL0 hR0 =>
    forced_expansion_induction E4 hE4_step 20 Dmax (by omega) h20 hrem t0 L0 R0 E' hL0 hR0⟩
  intro k L0 R0 E' hL0 hR0
  -- Apply `forced_expansion_induction` on `E3` at even times (using `E3_even` step of 8 ticks):
  have hstep8 : ∀ (k' : Nat) (L' : Int) (F : Int → Bool),
      ExactLeft L' (defect (E3 (2 * k')) F) →
      ∃ x : Int, x ≤ L' - 1 ∧ defect (E3 (2 * k' + 8)) (evol F 8) x = true := by
    intro k' L' F hLF
    have hr_lt : ((L' % 4 + 4) % 4).toNat < 4 := by omega
    have hr_eq : ((((L' % 4 + 4) % 4).toNat : Nat) : Int) = (L' % 4 + 4) % 4 := by omega
    have hc := E3_causal_diag_certs.1 (k' % 4) (Nat.mod_lt k' (by omega)) _ hr_lt
    rw [hr_eq] at hc
    have hcert := hE3_cert_any k' L' 8 8 hc
    have hres := certDiagEmpty_sound E3 hE3_step 8 (2 * k') L' 8 (by omega) hcert F hLF
    obtain ⟨x, hx, hd⟩ := hres
    exact ⟨x, by omega, hd⟩
  have hrem8 : ∀ (r k' : Nat) (L' : Int) (F : Int → Bool), r < 8 →
      ExactLeft L' (defect (E3 (2 * k')) F) →
      ∃ x : Int, x ≤ L' + 1 ∧ defect (E3 (2 * k' + r)) (evol F r) x = true := by
    intro r k' L' F hr hLF
    cases r with
    | zero => exact ⟨L', by omega, by simpa [evol_succ, evol_zero_fn] using hLF.1⟩
    | succ r' =>
      have hr_lt : ((L' % 4 + 4) % 4).toNat < 4 := by omega
      have hr_eq : ((((L' % 4 + 4) % 4).toNat : Nat) : Int) = (L' % 4 + 4) % 4 := by omega
      have hc := E3_causal_diag_certs.2.1 (k' % 4) (Nat.mod_lt k' (by omega)) _ hr_lt (r' + 1) (by omega) (by omega)
      rw [hr_eq] at hc
      have hcert := hE3_cert_any k' L' (r' + 1) (r' + 3) hc
      have hres := certDiagEmpty_sound E3 hE3_step (r' + 1) (2 * k') L' (r' + 3) (by omega) hcert F hLF
      obtain ⟨x, hx, hd⟩ := hres
      exact ⟨x, by omega, hd⟩
  -- Induction on `q = t / 8` staying on even times `2 * (k + 4 * q)`:
  have hE3_iter : ∀ a b, E3 (a + b) = evol (E3 a) b := by
    intro a b; induction b with
    | zero => rfl
    | succ b ih => rw [← Nat.add_assoc, hE3_step, ih]; rfl
  have hq : ∀ q : Nat, ∃ Lq : Int, ExactLeft Lq (defect (E3 (2 * k + q * 8)) (evol E' (q * 8))) ∧
      Lq ≤ L0 - (q : Int) := by
    intro q; induction q with
    | zero => exact ⟨L0, by simpa [evol_succ, evol_zero_fn] using hL0, by omega⟩
    | succ q ih =>
      obtain ⟨Lq, hLq, hLq_le⟩ := ih
      have heven : 2 * k + q * 8 = 2 * (k + 4 * q) := by omega
      rw [heven] at hLq
      obtain ⟨x, hxle, hxdef⟩ := hstep8 (k + 4 * q) Lq (evol E' (q * 8)) hLq
      have hlow := defect_left_lower_bound 8 (E3 (2 * (k + 4 * q))) (evol E' (q * 8)) Lq hLq.2
      rw [← hE3_iter (2 * (k + 4 * q)) 8] at hlow
      obtain ⟨L', _, hL'x, hL'ex⟩ := exists_exactLeft_of_bound (Lq - 8) x _ hlow hxdef
      refine ⟨L', ?_, by omega⟩
      have hadd : (q + 1) * 8 = 8 + q * 8 := by omega
      rw [hadd, r30Iter_add, show 2 * k + (8 + q * 8) = 2 * (k + 4 * q) + 8 by omega]
      exact hL'ex
  intro t
  let q := t / 8
  let r := t % 8
  obtain ⟨Lq, hLq, hLq_le⟩ := hq q
  have heven : 2 * k + q * 8 = 2 * (k + 4 * q) := by omega
  rw [heven] at hLq
  obtain ⟨x, hxle, hxdef⟩ := hrem8 r (k + 4 * q) Lq (evol E' (q * 8)) (Nat.mod_lt t (by omega)) hLq
  have hlow := defect_left_lower_bound r (E3 (2 * (k + 4 * q))) (evol E' (q * 8)) Lq hLq.2
  rw [← hE3_iter (2 * (k + 4 * q)) r] at hlow
  obtain ⟨Lt, _, hLtx, hLtex⟩ := exists_exactLeft_of_bound (Lq - (r : Int)) x _ hlow hxdef
  have hRt := defect_right_edge_iter t (E3 (2 * k)) E' R0 hR0
  rw [← hE3_iter (2 * k) t] at hRt
  have htr : t = r + q * 8 := by dsimp only [q, r]; omega
  refine ⟨Lt, ?_, hRt, ?_, ?_⟩
  · rw [htr, r30Iter_add, show 2 * k + (r + q * 8) = 2 * (k + 4 * q) + r by omega]; exact hLtex
  · dsimp only [q] at hLq_le; omega
  · dsimp only [q] at hLq_le; omega

/-! ## Section 3: General Odd-Factor / 2-Adic Right-Front Parity Tower Reduction Lemma (Theorem 5 Part 1) -/

/-- Exact right-front tower forcing function `F_k(t)` from background bits `e_k(t), e_{k-1}(t)`
and lower tower layers `α_{k-1}(t), α_{k-2}(t)`. -/
def towerF (ek ek1 ak1 ak2 : Bool) : Bool :=
  xor ((xor ek ak1) || (xor ek1 ak2)) (ek || ek1)

/-- XOR sum `⊕_{i=0}^{n-1} f(t0 + i)`. -/
def xorRange (f : Nat → Bool) (t0 : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => xor (xorRange f t0 n) (f (t0 + n))

theorem xorRange_add (f : Nat → Bool) (t0 a b : Nat) :
    xorRange f t0 (a + b) = xor (xorRange f t0 a) (xorRange f (t0 + a) b) := by
  induction b with
  | zero => simp [xorRange]
  | succ b ih =>
    have : a + (b + 1) = (a + b) + 1 := by omega
    rw [this, xorRange, xorRange, ih, show t0 + (a + b) = t0 + a + b by omega]
    cases xorRange f t0 a <;> cases xorRange f (t0 + a) b <;> cases f (t0 + a + b) <;> rfl

theorem xorRange_periodic_mul (f : Nat → Bool) (P0 m t0 : Nat)
    (hper : ∀ t, f (t + P0) = f t) :
    xorRange f t0 (P0 * m) = if m % 2 == 1 then xorRange f t0 P0 else false := by
  have hshift : ∀ q, xorRange f (t0 + P0 * q) P0 = xorRange f t0 P0 := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      have h1 : ∀ n, xorRange f (t0 + P0 * (q + 1)) n = xorRange f (t0 + P0 * q) n := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn =>
          unfold xorRange; rw [ihn]
          have harg : t0 + P0 * (q + 1) + n = (t0 + P0 * q + n) + P0 := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [harg, hper]
      rw [h1 P0, ih]
  induction m with
  | zero => simp [xorRange]
  | succ m ih =>
    have hm : P0 * (m + 1) = P0 * m + P0 := by rw [Nat.mul_add, Nat.mul_one]
    rw [hm, xorRange_add, ih, hshift m]
    by_cases hodd : m % 2 = 1
    · have h1 : (m % 2 == 1) = true := beq_iff_eq.mpr hodd
      have h2 : ((m + 1) % 2 == 1) = false := beq_false_of_ne (by omega)
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      cases xorRange f t0 P0 <;> rfl
    · have h1 : (m % 2 == 1) = false := beq_false_of_ne hodd
      have h2 : ((m + 1) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Bool.false_xor]

theorem tower_step_range (α F : Nat → Bool) (hstep : ∀ t, α (t + 1) = xor (α t) (F t)) (t0 n : Nat) :
    α (t0 + n) = xor (α t0) (xorRange F t0 n) := by
  induction n with
  | zero => simp [xorRange]
  | succ n ih =>
    have : t0 + (n + 1) = (t0 + n) + 1 := by omega
    rw [this, hstep, ih, xorRange]
    cases α t0 <;> cases xorRange F t0 n <;> cases F (t0 + n) <;> rfl

/-- **`odd_factor_right_front_reduction`.**
1. **Exact Right-Front Tower Recurrence:** For any background `E` (`E (t+1) = stepLine (E t)`) and
   perturbed `E'` (`E' (t+1) = stepLine (E' t)`) with `ExactRight R0 (defect (E 0) (E' 0))`, setting
   `α k t := defect (E t) (E' t) (R0 + t - k)` and `e k t := E t (R0 + t + 1 - k)` gives:
   - `α 0 t = true` for all `t`,
   - `α (k + 1) (t + 1) = xor (α (k + 1) t) (towerF (e (k + 1) t) (e k t) (α k t) (if k = 0 then false else α (k - 1) t))`.
2. **General Odd-Factor Reduction Lemma:** If `e k` is `Q`-periodic for all `k`, `Q ∣ P0`, `m` is odd,
   and `α k` is `(P0 * m)`-periodic for all `k`, then `α k` is AUTOMATICALLY `P0`-periodic for ALL `k : Nat`! -/
theorem odd_factor_right_front_reduction :
    (∀ (E E' : Nat → Int → Bool) (R0 : Int),
      (∀ t, E (t + 1) = stepLine (E t)) → (∀ t, E' (t + 1) = stepLine (E' t)) →
      ExactRight R0 (defect (E 0) (E' 0)) →
      let α (k t : Nat) : Bool := defect (E t) (E' t) (R0 + (t : Int) - (k : Int))
      let e (k t : Nat) : Bool := E t (R0 + (t : Int) + 1 - (k : Int))
      (∀ t, α 0 t = true) ∧
      (∀ k t, α (k + 1) (t + 1) =
        xor (α (k + 1) t) (towerF (e (k + 1) t) (e k t) (α k t) (if k = 0 then false else α (k - 1) t)))) ∧
    (∀ (e α : Nat → Nat → Bool) (Q P0 m : Nat),
      Q ∣ P0 → m % 2 = 1 →
      (∀ k t, e k (t + Q) = e k t) →
      (∀ t, α 0 t = true) →
      (∀ k t, α (k + 1) (t + 1) =
        xor (α (k + 1) t) (towerF (e (k + 1) t) (e k t) (α k t) (if k = 0 then false else α (k - 1) t))) →
      (∀ k t, α k (t + P0 * m) = α k t) →
      ∀ k t, α k (t + P0) = α k t) := by
  constructor
  · intro E E' R0 hE hE' hR0 α e
    have hE_it : ∀ t, E t = evol (E 0) t := by
      intro t; induction t with | zero => rfl | succ t ih => rw [hE, ih]; rfl
    have hE'_it : ∀ t, E' t = evol (E' 0) t := by
      intro t; induction t with | zero => rfl | succ t ih => rw [hE', ih]; rfl
    have hRt : ∀ t : Nat, ExactRight (R0 + (t : Int)) (defect (E t) (E' t)) := by
      intro t; rw [hE_it t, hE'_it t]; exact defect_right_edge_iter t (E 0) (E' 0) R0 hR0
    refine ⟨fun t => by dsimp only [α]; rw [show R0 + (t : Int) - ((0 : Nat) : Int) = R0 + (t : Int) by omega]; exact (hRt t).1, ?_⟩
    intro k t
    dsimp only [α, e]; rw [hE t, hE' t, defect_step_law]
    unfold towerF
    have e1 : R0 + ((t + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) - 1 = R0 + (t : Int) - ((k + 1 : Nat) : Int) := by omega
    have e2 : R0 + ((t + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) = R0 + (t : Int) - (k : Int) := by omega
    have e3 : R0 + (t : Int) - (k : Int) + 1 = R0 + (t : Int) + 1 - (k : Int) := by omega
    have e4 : R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int) = R0 + (t : Int) - (k : Int) := by omega
    rw [e1, e2, e3, e4]
    cases k with
    | zero =>
      simp only [↓reduceIte]
      have hgt : R0 + (t : Int) < R0 + (t : Int) + 1 - ((0 : Nat) : Int) := by omega
      rw [(hRt t).2 _ hgt]
    | succ k' =>
      have hne : ¬ (k' + 1 = 0) := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      have e5 : R0 + (t : Int) + 1 - ((k' + 1 : Nat) : Int) = R0 + (t : Int) - (k' : Int) := by omega
      rw [e5]
  · intro e α Q P0 m hQP hm he hα0 hstep hperPm
    obtain ⟨q, hq⟩ := hQP
    have heP0 : ∀ k t, e k (t + P0) = e k t := by
      intro k t; rw [hq]
      have hmul : ∀ c s, e k (s + Q * c) = e k s := by
        intro c; induction c with
        | zero => intro s; simp
        | succ c ih => intro s; rw [show s + Q * (c + 1) = (s + Q * c) + Q by rw [Nat.mul_add, Nat.mul_one]; omega, he, ih]
      exact hmul q t
    -- Strong induction on `k`:
    have hstrong : ∀ N k, k ≤ N → ∀ t, α k (t + P0) = α k t := by
      intro N; induction N with
      | zero =>
        intro k hk t
        have hk0 : k = 0 := by omega
        subst hk0
        rw [hα0, hα0]
      | succ N ih =>
        intro k hk t
        by_cases hle : k ≤ N
        · exact ih k hle t
        · have hkeq : k = N + 1 := by omega
          subst hkeq
          let F (s : Nat) : Bool := towerF (e (N + 1) s) (e N s) (α N s) (if N = 0 then false else α (N - 1) s)
          have hFper : ∀ s, F (s + P0) = F s := by
            intro s; dsimp only [F]
            rw [heP0 (N + 1) s, heP0 N s, ih N (Nat.le_refl N) s]
            by_cases hN0 : N = 0
            · simp [hN0]
            · simp only [hN0, ↓reduceIte, ih (N - 1) (by omega) s]
          have hPm := tower_step_range (α (N + 1)) F (hstep N) t (P0 * m)
          rw [hperPm (N + 1) t, xorRange_periodic_mul F P0 m t hFper, beq_iff_eq.mpr hm] at hPm
          simp only [↓reduceIte] at hPm
          have hxor0 : xorRange F t P0 = false := by
            cases h1 : α (N + 1) t <;> cases h2 : xorRange F t P0 <;> simp_all
          have hP0 := tower_step_range (α (N + 1)) F (hstep N) t P0
          rw [hP0, hxor0, Bool.xor_false]
    intro k t; exact hstrong k k (Nat.le_refl k) t

/-! ## Section 4: `E5` `k=1` Algebraic Kill & `E2`/`E4` Right-Front Tower Certificates (Theorem 5 Part 2) -/

/-- Exact `E5` (`0000001`, `S=7, T=4`) evaluator. -/
def E5Fast (t : Nat) (x : Int) : Bool :=
  let r := ((x % 7 + 7) % 7).toNat
  match t % 4 with
  | 0 => r == 6
  | 1 => r == 0 || r == 5 || r == 6
  | 2 => r == 1 || r == 4 || r == 5
  | _ => r == 0 || r == 1 || r == 2 || r == 3 || r == 4 || r == 6

/-- Exact `E4` (`00111`, `S=5, T=5`) evaluator via `E4(t, x) = E4Init(x + 2t)`. -/
def E4Fast (t : Nat) (x : Int) : Bool :=
  let r := (((x + 2 * (t : Int)) % 5 + 5) % 5).toNat
  r == 2 || r == 3 || r == 4

/-- Bitwise `P`-bit right-front tower solver (tracks surviving `(α_{k-1}, α_k)` pairs as `Nat × Nat`
`P`-bit masks). Returns `true` iff the tower becomes EMPTY within `maxK` layers! -/
def popcountMaskGo (m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => popcountMaskGo m k (if m.testBit k then acc + 1 else acc)

def popcountMask (P m : Nat) : Nat := popcountMaskGo m P 0

def xorMask (P m : Nat) : Bool := (popcountMask P m) % 2 == 1

def integrateMaskGo (F : Nat) : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, t, cur, acc =>
    let acc' := if cur then acc ||| (1 <<< t) else acc
    integrateMaskGo F rem (t + 1) (xor cur (F.testBit t)) acc'

def integrateMask (P F : Nat) (b0 : Bool) : Nat := integrateMaskGo F P 0 b0 0

def bgRightMaskGo (E : Nat → Int → Bool) (R0 : Int) (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | t + 1, acc =>
    let acc' := if E t (R0 + (t : Int) + 1 - (k : Int)) then acc ||| (1 <<< t) else acc
    bgRightMaskGo E R0 k t acc'

def bgRightMask (E : Nat → Int → Bool) (P : Nat) (R0 : Int) (k : Nat) : Nat :=
  bgRightMaskGo E R0 k P 0

def towerFMask (P ek ek1 ak1 ak2 : Nat) : Nat :=
  let maskP := (1 <<< P) - 1
  (((ek ^^^ ak1) ||| (ek1 ^^^ ak2)) ^^^ (ek ||| ek1)) &&& maskP

def towerStepLayer (E : Nat → Int → Bool) (P : Nat) (R0 : Int) (k : Nat)
    (states : List (Nat × Nat)) : List (Nat × Nat) :=
  let ek := bgRightMask E P R0 k
  let ek1 := bgRightMask E P R0 (k - 1)
  states.foldl (fun acc (ak2, ak1) =>
    let F := towerFMask P ek ek1 ak1 ak2
    if xorMask P F then acc
    else
      let a0 := integrateMask P F false
      let a1 := integrateMask P F true
      insertPair (ak1, a1) (insertPair (ak1, a0) acc)) []

def towerCertEmptyGo (E : Nat → Int → Bool) (P : Nat) (R0 : Int) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, st => st.isEmpty
  | rem + 1, k, st =>
    if st.isEmpty then true
    else towerCertEmptyGo E P R0 rem (k + 1) (towerStepLayer E P R0 k st)

def towerCertEmpty (E : Nat → Int → Bool) (P : Nat) (R0 : Int) (maxK : Nat) : Bool :=
  let allOnes := (1 <<< P) - 1
  towerCertEmptyGo E P R0 maxK 1 [(0, allOnes)]

def packAGo (α : Nat → Nat → Bool) (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | t + 1, acc => packAGo α k t (if α k t then acc ||| (1 <<< t) else acc)

/-- Exact soundness of `towerCertEmpty`: if `towerCertEmpty E P R0 maxK = true`, then NO `P`-periodic
right-front tower solution `α` exists for background `E` at right edge `R0`! -/
theorem towerCertEmpty_sound (E : Nat → Int → Bool) (P : Nat) (_hP : 1 ≤ P) (R0 : Int) (maxK : Nat)
    (hcert : towerCertEmpty E P R0 maxK = true)
    (α : Nat → Nat → Bool)
    (hα0 : ∀ t, α 0 t = true)
    (hstep : ∀ k t, α (k + 1) (t + 1) =
      xor (α (k + 1) t) (towerF (E t (R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int)))
                                (E t (R0 + (t : Int) + 1 - (k : Int)))
                                (α k t) (if k = 0 then false else α (k - 1) t)))
    (hper : ∀ k t, α k (t + P) = α k t) : False := by
  -- Pack `α k` on `t = 0..P-1` into a `P`-bit mask `packA k`:
  let packA (k : Nat) : Nat := packAGo α k P 0
  have hpack_bit : ∀ k t, t < P → (packA k).testBit t = α k t := by
    intro k t ht
    have hgo : ∀ m acc, m ≤ P → (∀ i, m ≤ i → i < P → acc.testBit i = α k i) →
        (∀ i, i < m → acc.testBit i = false) →
        ∀ i, i < P → (packAGo α k m acc).testBit i = α k i := by
      intro m; induction m with
      | zero => intro acc _ hge _ i hi; unfold packAGo; exact hge i (Nat.zero_le i) hi
      | succ m ih =>
        intro acc hm hge hlt i hi; unfold packAGo
        apply ih _ (by omega)
        · intro j hj1 hj2
          by_cases hjm : m = j
          · subst hjm; cases h : α k m
            · exact hlt m (by omega)
            · simp [Nat.testBit_or, Nat.testBit_shiftLeft]
          · cases α k m with
            | false => exact hge j (by omega) hj2
            | true =>
              simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              have h10 : (1 : Nat).testBit (j - m) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [h10, hge j (by omega) hj2]
        · intro j hj
          cases α k m with
          | false => exact hlt j (by omega)
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have hnot : ¬ (j ≥ m) := by omega
            simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
            exact hlt j (by omega)
        · exact hi
    exact hgo P 0 (Nat.le_refl P) (fun _ h1 h2 => by omega) (fun _ _ => by simp) t ht
  have hpack_hi : ∀ k t, P ≤ t → (packA k).testBit t = false := by
    intro k t ht
    have hgo : ∀ m acc, (∀ j, P ≤ j → acc.testBit j = false) → m ≤ P → (packAGo α k m acc).testBit t = false := by
      intro m; induction m with
      | zero => intro acc hacc _; unfold packAGo; exact hacc t ht
      | succ m ih =>
        intro acc hacc hm; unfold packAGo
        apply ih _ (fun j hj => ?_) (by omega)
        cases α k m with
        | false => exact hacc j hj
        | true =>
          simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
          have h10 : (1 : Nat).testBit (j - m) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
              (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hacc j hj, h10]
    exact hgo P 0 (fun _ _ => by simp) (Nat.le_refl P)
  have hbg_bit : ∀ k t, t < P → (bgRightMask E P R0 k).testBit t = E t (R0 + (t : Int) + 1 - (k : Int)) := by
    intro k t ht
    have hgo : ∀ m acc, m ≤ P → (∀ i, m ≤ i → i < P → acc.testBit i = E i (R0 + (i : Int) + 1 - (k : Int))) →
        (∀ i, i < m → acc.testBit i = false) →
        ∀ i, i < P → (bgRightMaskGo E R0 k m acc).testBit i = E i (R0 + (i : Int) + 1 - (k : Int)) := by
      intro m; induction m with
      | zero => intro acc _ hge _ i hi; unfold bgRightMaskGo; exact hge i (Nat.zero_le i) hi
      | succ m ih =>
        intro acc hm hge hlt i hi; unfold bgRightMaskGo; dsimp only
        apply ih _ (by omega)
        · intro j hj1 hj2
          by_cases hjm : m = j
          · subst hjm; cases h : E m (R0 + (m : Int) + 1 - (k : Int))
            · exact hlt m (by omega)
            · simp [Nat.testBit_or, Nat.testBit_shiftLeft]
          · cases E m (R0 + (m : Int) + 1 - (k : Int)) with
            | false => exact hge j (by omega) hj2
            | true =>
              simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              have h10 : (1 : Nat).testBit (j - m) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [h10, hge j (by omega) hj2]
        · intro j hj
          cases E m (R0 + (m : Int) + 1 - (k : Int)) with
          | false => exact hlt j (by omega)
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have hnot : ¬ (j ≥ m) := by omega
            simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
            exact hlt j (by omega)
        · exact hi
    exact hgo P 0 (Nat.le_refl P) (fun _ h1 h2 => by omega) (fun _ _ => by simp) t ht
  have hpack0 : packA 0 = (1 <<< P) - 1 := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [show 1 <<< P = 2 ^ P by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]
    by_cases ht : t < P
    · rw [hpack_bit 0 t ht, hα0 t]; simp [ht]
    · rw [hpack_hi 0 t (by omega)]; simp [ht]
  have hmem_insert : ∀ (p q : Nat × Nat) (l : List (Nat × Nat)),
      (p = q ∨ q ∈ l) → q ∈ insertPair p l := by
    intro p q l h; unfold insertPair; split
    · rename_i hcon; rcases h with rfl | hmem; exact List.contains_iff_mem.mp hcon; exact hmem
    · rcases h with rfl | hmem; exact List.Mem.head _; exact List.Mem.tail _ hmem
  -- `xorMask P F` equals `xorRange (fun t => F.testBit t) 0 P`:
  have hxor_eq : ∀ F, xorMask P F = xorRange (fun t => F.testBit t) 0 P := by
    intro F; unfold xorMask popcountMask
    have hgo : ∀ m acc, ((popcountMaskGo F m acc) % 2 == 1) = xor (acc % 2 == 1) (xorRange (fun t => F.testBit t) 0 m) := by
      intro m; induction m with
      | zero => intro acc; unfold popcountMaskGo xorRange; simp
      | succ m ih =>
        intro acc; unfold popcountMaskGo xorRange
        rw [ih, Nat.zero_add]
        cases F.testBit m with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have h1 : ((acc + 1) % 2 == 1) = !(acc % 2 == 1) := by
            by_cases h : acc % 2 = 1
            · rw [beq_iff_eq.mpr h, beq_false_of_ne (by omega)]; rfl
            · rw [beq_false_of_ne h, beq_iff_eq.mpr (by omega)]; rfl
          rw [h1]; cases (acc % 2 == 1) <;> cases xorRange (fun t => F.testBit t) 0 m <;> rfl
    have h0 := hgo P 0; simpa using h0
  -- `integrateMask P F (α (k+1) 0) = packA (k+1)` when `F.testBit t = F_{k+1}(t)`:
  have hinteg : ∀ k F, (∀ t, t < P → F.testBit t =
      towerF (E t (R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int)))
             (E t (R0 + (t : Int) + 1 - (k : Int)))
             (α k t) (if k = 0 then false else α (k - 1) t)) →
      integrateMask P F (α (k + 1) 0) = packA (k + 1) := by
    intro k F hF
    apply Nat.eq_of_testBit_eq; intro t
    have hgo : ∀ rem idx cur acc,
        idx + rem = P →
        cur = α (k + 1) idx →
        (∀ i, i < idx → acc.testBit i = α (k + 1) i) →
        (∀ i, idx ≤ i → acc.testBit i = false) →
        (integrateMaskGo F rem idx cur acc).testBit t = if t < P then α (k + 1) t else false := by
      intro rem; induction rem with
      | zero =>
        intro idx cur acc hsum _ hlt hge
        unfold integrateMaskGo
        by_cases ht : t < P
        · simp only [ht, ↓reduceIte]; exact hlt t (by omega)
        · simp only [ht, ↓reduceIte]; exact hge t (by omega)
      | succ rem ih =>
        intro idx cur acc hsum hcur hlt hge
        unfold integrateMaskGo; dsimp only
        apply ih (idx + 1) (xor cur (F.testBit idx)) (if cur then acc ||| (1 <<< idx) else acc) (by omega)
        · rw [hcur, hF idx (by omega), hstep k idx]
        · intro i hi
          by_cases hit : i < idx
          · cases cur with
            | false => exact hlt i hit
            | true =>
              simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              have hnot : ¬ (i ≥ idx) := by omega
              simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
              exact hlt i hit
          · have hieq : i = idx := by omega
            subst hieq; rw [← hcur]
            cases hc : cur with
            | false => exact hge i (Nat.le_refl i)
            | true => simp [Nat.testBit_or, Nat.testBit_shiftLeft]
        · intro i hi
          cases cur with
          | false => exact hge i (by omega)
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            rw [hge i (by omega), Bool.false_or]
            have h10 : (1 : Nat).testBit (i - idx) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [h10]
    unfold integrateMask
    rw [hgo P 0 (α (k + 1) 0) 0 (by omega) rfl (fun _ hi => by omega) (fun _ _ => by simp)]
    by_cases ht : t < P
    · simp only [ht, ↓reduceIte]; exact (hpack_bit (k + 1) t ht).symm
    · simp only [ht, ↓reduceIte]; exact (hpack_hi (k + 1) t (by omega)).symm
  -- Show `(if k = 0 then 0 else packA (k - 1), packA k)` stays in `st` at every layer `k`:
  have hlayer : ∀ k st,
      ((if k = 0 then 0 else packA (k - 1)), packA k) ∈ st →
      (packA k, packA (k + 1)) ∈ towerStepLayer E P R0 (k + 1) st := by
    intro k st hm
    let ak2 := if k = 0 then 0 else packA (k - 1)
    let ak1 := packA k
    let F := towerFMask P (bgRightMask E P R0 (k + 1)) (bgRightMask E P R0 k) ak1 ak2
    have hF_bit : ∀ t, t < P → F.testBit t =
        towerF (E t (R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int)))
               (E t (R0 + (t : Int) + 1 - (k : Int)))
               (α k t) (if k = 0 then false else α (k - 1) t) := by
      intro t ht
      dsimp only [F]; unfold towerFMask towerF
      rw [Nat.testBit_and, show 1 <<< P = 2 ^ P by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]
      simp only [ht, decide_true, Bool.and_true, Nat.testBit_xor, Nat.testBit_or,
        hbg_bit (k + 1) t ht, hbg_bit k t ht]
      have h1 : ak1.testBit t = α k t := hpack_bit k t ht
      have h2 : ak2.testBit t = if k = 0 then false else α (k - 1) t := by
        dsimp only [ak2]; split; simp; exact hpack_bit (k - 1) t ht
      rw [h1, h2]
    have hxorF : xorMask P F = false := by
      rw [hxor_eq F]
      have hrange : xorRange (fun t => F.testBit t) 0 P =
          xorRange (fun t => towerF (E t (R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int)))
                                    (E t (R0 + (t : Int) + 1 - (k : Int)))
                                    (α k t) (if k = 0 then false else α (k - 1) t)) 0 P := by
        have hcongr : ∀ m (f g : Nat → Bool), (∀ i, i < m → f i = g i) → xorRange f 0 m = xorRange g 0 m := by
          intro m f g hfg; induction m with
          | zero => rfl
          | succ m ih => unfold xorRange; rw [ih (fun i hi => hfg i (by omega)), Nat.zero_add, hfg m (by omega)]
        exact hcongr P _ _ hF_bit
      rw [hrange]
      have hts := tower_step_range (α (k + 1)) _ (hstep k) 0 P
      have hp0 : α (k + 1) P = α (k + 1) 0 := by simpa using hper (k + 1) 0
      rw [Nat.zero_add, hp0] at hts
      cases ha : α (k + 1) 0 <;> cases hx : xorRange _ 0 P <;> simp_all
    have hint_eq := hinteg k F hF_bit
    unfold towerStepLayer; dsimp only
    let ek := bgRightMask E P R0 (k + 1)
    let ek1 := bgRightMask E P R0 (k + 1 - 1)
    let stepFn := fun (acc : List (Nat × Nat)) (p : Nat × Nat) =>
      let Fm := towerFMask P ek ek1 p.2 p.1
      if xorMask P Fm then acc
      else insertPair (p.2, integrateMask P Fm true) (insertPair (p.2, integrateMask P Fm false) acc)
    have hmono : ∀ (l acc : List (Nat × Nat)) (q : Nat × Nat), q ∈ acc → q ∈ l.foldl stepFn acc := by
      intro l; induction l with
      | nil => intro acc q hq; exact hq
      | cons hd tl ih =>
        intro acc q hq; apply ih; dsimp only [stepFn]; split
        · exact hq
        · exact hmem_insert _ _ _ (Or.inr (hmem_insert _ _ _ (Or.inr hq)))
    have hhit : ∀ (l acc : List (Nat × Nat)), (ak2, ak1) ∈ l → (ak1, packA (k + 1)) ∈ l.foldl stepFn acc := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro acc hmem
        cases hmem with
        | head =>
          dsimp only [List.foldl]
          apply hmono
          dsimp only [stepFn]
          have hFeq : towerFMask P ek ek1 ak1 ak2 = F := rfl
          rw [hFeq, hxorF]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases ha0 : α (k + 1) 0
          · rw [ha0] at hint_eq; rw [hint_eq]
            exact hmem_insert _ _ _ (Or.inr (hmem_insert _ _ _ (Or.inl rfl)))
          · rw [ha0] at hint_eq; rw [hint_eq]
            exact hmem_insert _ _ _ (Or.inl rfl)
        | tail _ htl => exact ih _ htl
    exact hhit st [] hm
  -- Trace `towerCertEmptyGo`:
  unfold towerCertEmpty at hcert
  have hgo_false : ∀ rem k st,
      ((if k = 0 then 0 else packA (k - 1)), packA k) ∈ st →
      towerCertEmptyGo E P R0 rem (k + 1) st = false := by
    intro rem; induction rem with
    | zero =>
      intro k st hm; unfold towerCertEmptyGo
      cases st with | nil => cases hm | cons _ _ => rfl
    | succ rem ih =>
      intro k st hm; unfold towerCertEmptyGo
      cases hst : st with
      | nil => rw [hst] at hm; cases hm
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        apply ih (k + 1) _
        have h1 := hlayer k (hd :: tl) (by rw [← hst]; exact hm)
        have hne : ¬ (k + 1 = 0) := by omega
        simpa [hne] using h1
  have hinit : ((if 0 = 0 then 0 else packA (0 - 1)), packA 0) ∈ [(0, (1 <<< P) - 1)] := by
    simp only [↓reduceIte, hpack0]; exact List.Mem.head _
  have hfalse := hgo_false maxK 0 [(0, (1 <<< P) - 1)] hinit
  rw [hfalse] at hcert; cases hcert

set_option maxRecDepth 50000 in
/-- Kernel-verified right-front parity tower certificates:
- `E5` (`Q = 28`): `k = 1` weight `15` (odd), killing `P_0 = 28` immediately at `k = 1`!
- `E2` (`Q = 2`): `P_0 ∈ {2, 4, 8, 16}` ALL EMPTY (killing all `p` with `32 ∤ p` via odd-factor reduction)!
- `E4` (`Q = 5`): `P_0 = 5` (`k = 4`) and `P_0 = 10` (`k = 10`) BOTH EMPTY! -/
theorem right_front_tower_certs :
    (∀ r : Nat, r < 7 → popcountMask 28 (towerFMask 28 (bgRightMask E5Fast 28 (r : Int) 1) (bgRightMask E5Fast 28 (r : Int) 0) ((1 <<< 28) - 1) 0) = 15) ∧
    (∀ r : Nat, r < 7 → towerCertEmpty E5Fast 28 (r : Int) 1 = true) ∧
    (∀ r : Nat, r < 2 → towerCertEmpty (fun _ x => E2Init x) 2 (r : Int) 1 = true) ∧
    (∀ r : Nat, r < 2 → towerCertEmpty (fun _ x => E2Init x) 4 (r : Int) 2 = true) ∧
    (∀ r : Nat, r < 2 → towerCertEmpty (fun _ x => E2Init x) 8 (r : Int) 4 = true) ∧
    (∀ r : Nat, r < 2 → towerCertEmpty (fun _ x => E2Init x) 16 (r : Int) 5 = true) ∧
    (∀ r : Nat, r < 5 → towerCertEmpty E4Fast 5 (r : Int) 4 = true) ∧
    (∀ r : Nat, r < 5 → towerCertEmpty E4Fast 10 (r : Int) 10 = true) := by
  decide

/-- Soundness of towerCertEmpty and finite certificates for E5Fast at 28,
E2Init at 2, 4, 8 and 16, and E4Fast at 5 and 10 over the indicated offsets. -/
theorem right_front_tower_kills_E5_E2_E4 :
    (∀ (E : Nat → Int → Bool) (P : Nat), 1 ≤ P → ∀ (R0 : Int) (maxK : Nat), towerCertEmpty E P R0 maxK = true →
      ∀ α : Nat → Nat → Bool, (∀ t, α 0 t = true) →
        (∀ k t, α (k + 1) (t + 1) =
          xor (α (k + 1) t) (towerF (E t (R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int)))
                                    (E t (R0 + (t : Int) + 1 - (k : Int)))
                                    (α k t) (if k = 0 then false else α (k - 1) t))) →
        (∀ k t, α k (t + P) = α k t) → False) ∧
    ((∀ r : Nat, r < 7 → popcountMask 28 (towerFMask 28 (bgRightMask E5Fast 28 (r : Int) 1) (bgRightMask E5Fast 28 (r : Int) 0) ((1 <<< 28) - 1) 0) = 15) ∧
     (∀ r : Nat, r < 7 → towerCertEmpty E5Fast 28 (r : Int) 1 = true) ∧
     (∀ r : Nat, r < 2 → towerCertEmpty (fun _ x => E2Init x) 2 (r : Int) 1 = true) ∧
     (∀ r : Nat, r < 2 → towerCertEmpty (fun _ x => E2Init x) 4 (r : Int) 2 = true) ∧
     (∀ r : Nat, r < 2 → towerCertEmpty (fun _ x => E2Init x) 8 (r : Int) 4 = true) ∧
     (∀ r : Nat, r < 2 → towerCertEmpty (fun _ x => E2Init x) 16 (r : Int) 5 = true) ∧
     (∀ r : Nat, r < 5 → towerCertEmpty E4Fast 5 (r : Int) 4 = true) ∧
     (∀ r : Nat, r < 5 → towerCertEmpty E4Fast 10 (r : Int) 10 = true)) :=
  ⟨towerCertEmpty_sound, right_front_tower_certs⟩

/-- **Every finite perturbation of the `(0001)^∞` ether grows at speed at least `9/8`.** The
unconditional part of `E3_unconditional_forced_expansion_and_E4_bridge`. -/
theorem e3_forced_expansion (k : Nat) (L0 R0 : Int) (E' : Int → Bool)
    (hL : ExactLeft L0 (defect (E3 (2 * k)) E')) (hR : ExactRight R0 (defect (E3 (2 * k)) E'))
    (t : Nat) :
    ∃ Lt : Int, ExactLeft Lt (defect (E3 (2 * k + t)) (evol E' t)) ∧
      ExactRight (R0 + (t : Int)) (defect (E3 (2 * k + t)) (evol E' t)) ∧
      Lt ≤ L0 - ((t / 8 : Nat) : Int) + 1 ∧
      8 * (R0 + (t : Int) - Lt + 1) ≥ 9 * (t : Int) + 8 * (R0 - L0 + 1) - 15 :=
  E3_unconditional_forced_expansion_and_E4_bridge.1 k L0 R0 E' hL hR t

/-! ## Section 5: The left front of a defect (Theorem 1, parts 3 and 4) -/

theorem defect_right_edge_step (E E' : Int → Bool) (R : Int) (hR : ExactRight R (defect E E')) :
    ExactRight (R + 1) (defect (stepLine E) (stepLine E')) := by
  refine ⟨?_, ?_⟩
  · rw [defect_step_law, show R + 1 - 1 = R by omega, hR.1, hR.2 (R + 1) (by omega), hR.2 (R + 1 + 1) (by omega)]
    cases E (R + 1) <;> cases E (R + 1 + 1) <;> rfl
  · intro x hx
    rw [defect_step_law, hR.2 (x - 1) (by omega), hR.2 x (by omega), hR.2 (x + 1) (by omega)]
    cases E x <;> cases E (x + 1) <;> rfl

theorem defect_left_edge_step (E E' : Int → Bool) (L : Int) (hL : ExactLeft L (defect E E')) :
    (∀ x : Int, x < L - 1 → defect (stepLine E) (stepLine E') x = false) ∧
    defect (stepLine E) (stepLine E') (L - 1) = !(E (L - 1)) := by
  constructor
  · intro x hx
    rw [defect_step_law, hL.2 (x - 1) (by omega), hL.2 x (by omega), hL.2 (x + 1) (by omega)]
    cases E x <;> cases E (x + 1) <;> rfl
  · rw [defect_step_law, hL.2 (L - 1 - 1) (by omega), hL.2 (L - 1) (by omega),
        show L - 1 + 1 = L by omega, hL.1]
    cases E (L - 1) <;> cases E L <;> rfl

theorem defect_left_advance_iff (E E' : Int → Bool) (L : Int) (hL : ExactLeft L (defect E E')) :
    (defect (stepLine E) (stepLine E') (L - 1) = false ∧ defect (stepLine E) (stepLine E') L = false) ↔
    (E (L - 1) = true ∧
      ((defect E E' (L + 1) = false ∧ E (L + 1) = true) ∨
       (defect E E' (L + 1) = true ∧ E L ≠ E (L + 1)))) := by
  have h1 := (defect_left_edge_step E E' L hL).2
  have h2 : defect (stepLine E) (stepLine E') L =
      xor ((!(E L)) || xor (E (L + 1)) (defect E E' (L + 1))) (E L || E (L + 1)) := by
    rw [defect_step_law, hL.2 (L - 1) (by omega), hL.1]
    cases E L <;> cases E (L + 1) <;> cases defect E E' (L + 1) <;> rfl
  rw [h1, h2]
  cases E (L - 1) <;> cases E L <;> cases E (L + 1) <;> cases defect E E' (L + 1) <;> decide

theorem width1_persistence_forces_width_ge3 (E E' : Int → Bool) (x0 : Int)
    (hW0 : ∀ x : Int, defect E E' x = (x == x0))
    (hW1 : ∀ x : Int, defect (stepLine E) (stepLine E') x = (x == x0 + 1)) :
    E (x0 - 1) = true ∧ E (x0 + 1) = true ∧ stepLine E x0 = false ∧
    defect (evol E 2) (evol E' 2) x0 = true ∧
    defect (evol E 2) (evol E' 2) (x0 + 2) = true := by
  have hL0 : ExactLeft x0 (defect E E') :=
    ⟨by rw [hW0]; simp, fun x hx => by rw [hW0]; exact beq_false_of_ne (by omega)⟩
  have hR0 : ExactRight x0 (defect E E') :=
    ⟨by rw [hW0]; simp, fun x hx => by rw [hW0]; exact beq_false_of_ne (by omega)⟩
  have hadv := (defect_left_advance_iff E E' x0 hL0).mp
    ⟨by rw [hW1]; exact beq_false_of_ne (by omega), by rw [hW1]; exact beq_false_of_ne (by omega)⟩
  have hd1 : defect E E' (x0 + 1) = false := by rw [hW0]; exact beq_false_of_ne (by omega)
  have hEm1 : E (x0 - 1) = true := hadv.1
  have hEp1 : E (x0 + 1) = true := by
    rcases hadv.2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · rw [hd1] at h; cases h
  have hE1x0 : stepLine E x0 = false := by
    (try unfold stepLine); (try unfold rule); rw [hEm1, hEp1]; cases E x0 <;> rfl
  have hL1 : ExactLeft (x0 + 1) (defect (stepLine E) (stepLine E')) :=
    ⟨by rw [hW1]; simp, fun x hx => by rw [hW1]; exact beq_false_of_ne (by omega)⟩
  have hR1 : ExactRight (x0 + 1) (defect (stepLine E) (stepLine E')) :=
    ⟨by rw [hW1]; simp, fun x hx => by rw [hW1]; exact beq_false_of_ne (by omega)⟩
  have hD2L := (defect_left_edge_step (stepLine E) (stepLine E') (x0 + 1) hL1).2
  have hD2R := (defect_right_edge_step (stepLine E) (stepLine E') (x0 + 1) hR1).1
  rw [show x0 + 1 - 1 = x0 by omega, hE1x0] at hD2L
  rw [show x0 + 1 + 1 = x0 + 2 by omega] at hD2R
  exact ⟨hEm1, hEp1, hE1x0, hD2L, hD2R⟩

/-! ## Section 6: Light-speed configurations of period two (Theorem 3) -/

def g2Formula (z1 z2 z3 z4 : Bool) : Bool :=
  (!(xor z1 z2)) && (z3 || z4)

theorem r30Iter2_eq_xor_g2 (Z : Int → Bool) (x : Int) :
    evol Z 2 x = xor (Z (x - 2)) (g2Formula (Z (x - 1)) (Z x) (Z (x + 1)) (Z (x + 2))) := by
  simp only [evol_succ, evol_zero_fn, stepLine, rule, g2Formula]
  have e1 : x - 1 - 1 = x - 2 := by omega
  have e2 : x - 1 + 1 = x := by omega
  have e3 : x + 1 - 1 = x := by omega
  have e4 : x + 1 + 1 = x + 2 := by omega
  rw [e1, e2, e3, e4]
  cases Z (x - 2) <;> cases Z (x - 1) <;> cases Z x <;> cases Z (x + 1) <;> cases Z (x + 2) <;> rfl

/-- **`sigma2_plus1_exact_classification`.**
1. Exact formula `evol Z 2 x = xor (Z (x - 2)) ((!(xor (Z (x - 1)) (Z x))) && (Z (x + 1) || Z (x + 2)))`.
2. `X0 ∈ Σ_2^{(+1)}` (`∀ x, evol X0 2 x = X0 (x - 2)`) if and only if
   `∀ k : Int, X0 k = X0 (k + 1) → X0 (k + 2) = false ∧ X0 (k + 3) = false`.
3. Exact 3-way classification of `Σ_2^{(+1)}`:
   - `(01)^∞`: `∀ k, X0 k ≠ X0 (k + 1)`, OR
   - `0^∞`: `∀ x, X0 x = false`, OR
   - Speed-`+1` heteroclinic wall `(01)^∞ → 0^∞` (both parities `X0 m = X0 (m + 1) ∈ {false, true}`):
     `∃ m : Int, (∀ x ≤ m - 1, X0 x ≠ X0 (x + 1)) ∧ X0 m = X0 (m + 1) ∧ (∀ x ≥ m + 2, X0 x = false)`. -/
theorem sigma2_plus1_exact_classification :
    (∀ Z x, evol Z 2 x = xor (Z (x - 2)) (g2Formula (Z (x - 1)) (Z x) (Z (x + 1)) (Z (x + 2)))) ∧
    (∀ X0 : Int → Bool,
      (∀ x : Int, evol X0 2 x = X0 (x - 2)) ↔
      (∀ k : Int, X0 k = X0 (k + 1) → X0 (k + 2) = false ∧ X0 (k + 3) = false)) ∧
    (∀ X0 : Int → Bool,
      (∀ x : Int, evol X0 2 x = X0 (x - 2)) ↔
      ((∀ k : Int, X0 k ≠ X0 (k + 1)) ∨
       (∀ x : Int, X0 x = false) ∨
       (∃ m : Int, (∀ x : Int, x ≤ m - 1 → X0 x ≠ X0 (x + 1)) ∧
         X0 m = X0 (m + 1) ∧ (∀ x : Int, m + 2 ≤ x → X0 x = false)))) := by
  have hiff : ∀ X0 : Int → Bool,
      (∀ x : Int, evol X0 2 x = X0 (x - 2)) ↔
      (∀ k : Int, X0 k = X0 (k + 1) → X0 (k + 2) = false ∧ X0 (k + 3) = false) := by
    intro X0
    constructor
    · intro h k heq
      have hx := h (k + 1)
      rw [r30Iter2_eq_xor_g2] at hx
      unfold g2Formula at hx
      have e1 : k + 1 - 1 = k := by omega
      have e2 : k + 1 + 1 = k + 2 := by omega
      have e3 : k + 1 + 2 = k + 3 := by omega
      rw [e1, e2, e3, heq] at hx
      cases h0 : X0 (k + 1 - 2) <;> cases h1 : X0 (k + 1) <;>
        cases h2 : X0 (k + 2) <;> cases h3 : X0 (k + 3) <;> simp_all
    · intro h x
      rw [r30Iter2_eq_xor_g2]
      unfold g2Formula
      by_cases heq : X0 (x - 1) = X0 x
      · have hz := h (x - 1) (by rw [show x - 1 + 1 = x by omega]; exact heq)
        rw [show x - 1 + 2 = x + 1 by omega, show x - 1 + 3 = x + 2 by omega] at hz
        rw [hz.1, hz.2]; cases X0 (x - 2) <;> cases X0 (x - 1) <;> cases X0 x <;> rfl
      · cases h1 : X0 (x - 1) <;> cases h2 : X0 x <;> simp_all
  refine ⟨r30Iter2_eq_xor_g2, hiff, ?_⟩
  intro X0
  rw [hiff X0]
  constructor
  · intro h
    -- Propagation lemma: if `X0 k = X0 (k + 1)`, then `∀ x ≥ k + 2, X0 x = false`!
    have hprop : ∀ k : Int, X0 k = X0 (k + 1) → ∀ n : Nat, X0 (k + 2 + (n : Int)) = false := by
      intro k hk n
      have hpair : ∀ q : Nat, X0 (k + 2 + 2 * (q : Int)) = false ∧ X0 (k + 2 + 2 * (q : Int) + 1) = false := by
        intro q; induction q with
        | zero =>
          have h0 := h k hk
          refine ⟨?_, ?_⟩
          · rw [show k + 2 + 2 * ((0 : Nat) : Int) = k + 2 by omega]; exact h0.1
          · rw [show k + 2 + 2 * ((0 : Nat) : Int) + 1 = k + 3 by omega]; exact h0.2
        | succ q ih =>
          have hnext := h (k + 2 + 2 * (q : Int)) (by rw [ih.1, ih.2])
          refine ⟨?_, ?_⟩
          · rw [show k + 2 + 2 * ((q + 1 : Nat) : Int) = k + 2 + 2 * (q : Int) + 2 by omega]; exact hnext.1
          · rw [show k + 2 + 2 * ((q + 1 : Nat) : Int) + 1 = k + 2 + 2 * (q : Int) + 3 by omega]; exact hnext.2
      have hq := hpair (n / 2)
      by_cases hev : n % 2 = 0
      · rw [show k + 2 + (n : Int) = k + 2 + 2 * ((n / 2 : Nat) : Int) by omega]; exact hq.1
      · rw [show k + 2 + (n : Int) = k + 2 + 2 * ((n / 2 : Nat) : Int) + 1 by omega]; exact hq.2
    -- Classical trichotomy on `E_eq = {k | X0 k = X0 (k + 1)}`:
    by_cases hne : ∃ k : Int, X0 k = X0 (k + 1)
    · by_cases hlb : ∃ b : Int, ∀ k : Int, X0 k = X0 (k + 1) → b ≤ k
      · -- Nonempty and bounded below: find minimum `m`!
        obtain ⟨k0, hk0⟩ := hne
        obtain ⟨b, hb⟩ := hlb
        have hmin : ∀ N : Nat, (∃ d : Nat, d ≤ N ∧ X0 (b + (d : Int)) = X0 (b + (d : Int) + 1)) →
            ∃ d0 : Nat, d0 ≤ N ∧ X0 (b + (d0 : Int)) = X0 (b + (d0 : Int) + 1) ∧
              ∀ j : Nat, j < d0 → X0 (b + (j : Int)) ≠ X0 (b + (j : Int) + 1) := by
          intro N; induction N with
          | zero =>
            intro ⟨d, hd, hEq⟩; have hd0 : d = 0 := by omega
            subst hd0; exact ⟨0, Nat.le_refl 0, hEq, fun j hj => by omega⟩
          | succ N ih =>
            intro ⟨d, hd, hEq⟩
            by_cases hprev : ∃ d' : Nat, d' ≤ N ∧ X0 (b + (d' : Int)) = X0 (b + (d' : Int) + 1)
            · obtain ⟨d0, hd0, hEq0, hlt0⟩ := ih hprev
              exact ⟨d0, by omega, hEq0, hlt0⟩
            · refine ⟨N + 1, Nat.le_refl _, ?_, ?_⟩
              · have hdeq : d = N + 1 := by
                  by_cases hle : d ≤ N
                  · exfalso; exact hprev ⟨d, hle, hEq⟩
                  · omega
                rwa [← hdeq]
              · intro j hj heqj; exact hprev ⟨j, by omega, heqj⟩
        have hb0 : b ≤ k0 := hb k0 hk0
        obtain ⟨d0, _, hd0eq, hd0min⟩ := hmin (k0 - b).toNat
          ⟨(k0 - b).toNat, Nat.le_refl _, by rw [show b + ((k0 - b).toNat : Int) = k0 by omega]; exact hk0⟩
        right; right
        refine ⟨b + (d0 : Int), ?_, hd0eq, ?_⟩
        · intro x hx heqx
          have hxb : b ≤ x := hb x heqx
          exact hd0min (x - b).toNat (by omega) (by rw [show b + ((x - b).toNat : Int) = x by omega]; exact heqx)
        · intro x hx
          rw [show x = b + (d0 : Int) + 2 + ((x - (b + (d0 : Int) + 2)).toNat : Int) by omega]
          exact hprop (b + (d0 : Int)) hd0eq _
      · -- Unbounded below: `∀ x, X0 x = false`!
        right; left; intro x
        have hex : ∃ k : Int, X0 k = X0 (k + 1) ∧ k < x - 2 := by
          apply Classical.byContradiction; intro hno
          apply hlb; refine ⟨x - 2, fun k hk => ?_⟩
          apply Classical.byContradiction; intro hlt
          exact hno ⟨k, hk, by omega⟩
        obtain ⟨k, hk, hkx⟩ := hex
        rw [show x = k + 2 + ((x - (k + 2)).toNat : Int) by omega]
        exact hprop k hk _
    · -- `E_eq = empty`: `(01)^∞`!
      left; intro k heq; exact hne ⟨k, heq⟩
  · intro h k hk
    rcases h with h01 | h0 | ⟨m, hlt, _, hge⟩
    · exfalso; exact h01 k hk
    · exact ⟨h0 (k + 2), h0 (k + 3)⟩
    · have hkm : m ≤ k := by
        by_cases h1 : k ≤ m - 1
        · exfalso; exact hlt k h1 hk
        · omega
      exact ⟨hge (k + 2) (by omega), hge (k + 3) (by omega)⟩

end Rule30EtherExpansion
end Ruliology.CellularAutomata
