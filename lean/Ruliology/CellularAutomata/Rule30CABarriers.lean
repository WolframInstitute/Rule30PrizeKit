module

public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
# Irreducible cellular-automaton barriers for `Q01` and linear Galois deadlines

This module strengthens the kit's period-2 barrier and linear-relative suite
(`Rule30ZeroBoundaryBarriers`, `Rule30PlantedSurvivor`, `Rule30WallDeadlines`,
`Rule30ZeroWallDiagonals`) in three directions.

1. **Column-1 bounded lag and factor complexity in the ZBL.** For every nonzero finitely
   supported start `L` of `Rule30ZeroBoundary.zrow`, column `-1` (`col1 L t = zrow L t 1`)
   determines the start prefix (`zrow_agree_of_col1`), has bounded lag at every slack
   (`col1_bounded_lag`), and has unbounded additive factor-complexity excess
   `factorCount (col1 L) n - n → ∞` (`col1_complexity`).

2. **Irreducible zero-boundary local CA (`Z2`).** The radius-2, pure-white-wall, strictly
   left-permutive local cellular automaton
   `Z2 L (t + 1) k = xor (Z2 L t (k + 2)) (xor (Z2 L t k || Z2 L t (k - 2)) (Z2 L t (k + 1) && Z2 L t k))`
   couples odd and even depths nonlinearly in both directions in one tick
   (`Z2_irreducible_odd_to_even`, `Z2_irreducible_even_to_odd`), yet embeds
   `Rule30ZeroBoundary.zrow` bit-for-bit on even depths (`Z2_embed_zrow`). Every nonzero
   finite start on even depths is immortal (`Z2_immortal`, keeping depth `1` white forever)
   with strictly growing support (`Z2_edge`), verbatim `Rule30ZeroWallDiagonals.TailLeft`
   left diagonals (`Z2_tailLeft`, `Z2_periodic`, `Z2_white_unbounded`, `Z2_black_unbounded`),
   exact bounded lag (`Z2_col2_bounded_lag`), and unbounded complexity excess
   `factorCount (Z2_col2 L) n - n → ∞` (`Z2_col2_complexity`). Thus no proof combining
   locality, left-permutivity, growing finite support, `TailLeft` diagonals, bounded lag,
   and super-linear factor complexity can alone force mortality without exploiting how
   rule 30 couples parities along surviving orbits.

3. **Irreducible driven-boundary single-operator 2-adic IFS (`Girr`).** The causal 2-adic
   isometry `Girr z = z ^^^ ((z <<< 2) ||| (z <<< 4)) ^^^ ((z <<< 1) &&& (z <<< 2)) ^^^ 2`
   (`Girr_isometry`) couples odd and even bit positions in both directions
   (`Girr_irreducible_odd_to_even`, `Girr_irreducible_even_to_odd`), yet the single-operator
   iteration `GirrStep w = Girr (w >>> 2)` keeps every spread start `spreadNat v` (`v > 0`)
   inside the two black-bit-1 residues `{2, 3} mod 4` forever (`GirrStep_immortal`),
   embeds `Rule30ZeroBoundary.IntegerForm.F` bit-for-bit on even high bits
   (`GirrStep_embed_zrow`), and emits the exact column-1 stream of `zrow` as its low-bit
   residue sequence (`GirrStep_residue_eq_col1`, `GirrStep_residue_complexity`).

4. **Elementary linear `F_2[x]` Galois dichotomy and unbounded excess.** For the 2-step
   linear iteration `w ↦ p(x) * (w >>> 2)` with residues `{0, 1} mod 4` (degree-4 `p`):
   `p(x) = 1 + x^2 + x^4` admits growing immortal starts (`linEven_immortal`), whereas
   `p(x) = 1 + x + x^4` is provably mortal for every `w ≥ 4` (`linGen_mortal`, via an
   elementary `x = 1` infinite-descent proof over `F_2[x, y]`) yet admits no linear deadline
   or finite-excess bound: for every `m ≥ 2` some `4 ≤ w < 2 ^ (2 * m)` survives at least
   `2 * m - 2` steps (`linGen_unbounded_excess`), contrasting with the `O(1)`-excess
   deadlines of rules 90 and 150 in `Rule30WallDeadlines`.

Nothing here decides `Q01` or Problem 1.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30CABarriers

open Rule30Jen (EventuallyPeriodic)
open Rule30LeftReset (EvPer)
open Rule30LeftUnbounded (pigeonhole code code_lt code_inj)
open Rule30ZeroBoundary
open Rule30ZeroWallDiagonals

/-! ### Section 1: Column-1 bounded lag and factor complexity in the ZBL -/

/-- Column `-1` (depth `1`) of the zero-boundary left half at time `t`. -/
def col1 (L : Nat → Bool) (t : Nat) : Bool := zrow L t 1

/-- If two ZBL starts produce identical column-`-1` readings at times `0, …, n - 1`,
they agree at every depth `1 ≤ k ≤ n`. -/
theorem zrow_agree_of_col1 {L₁ L₂ : Nat → Bool} :
    ∀ n, (∀ r, r < n → zrow L₁ r 1 = zrow L₂ r 1) →
      ∀ k, 1 ≤ k → k ≤ n → L₁ k = L₂ k
  | 0, _, _, h1, h2 => by omega
  | n + 1, h, k, h1, h2 => by
    have ih := zrow_agree_of_col1 n (fun r hr => h r (by omega))
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · exact ih k h1 (by omega)
    · obtain rfl : k = n + 1 := by omega
      exact Classical.byContradiction fun hne =>
        pivot (fun i hi1 hi2 => ih i hi1 hi2) hne (h n (by omega))

/-- Agreeing length-`n` blocks of `col1 L` force the ZBL rows at times `i` and `j` to agree
through depth `n`. -/
theorem zrow_rows_agree_of_col1 {L : Nat → Bool} {i j n : Nat}
    (h : ∀ r, r < n → col1 L (i + r) = col1 L (j + r)) :
    ∀ k, 1 ≤ k → k ≤ n → zrow L i k = zrow L j k := by
  apply zrow_agree_of_col1 n
  intro r hr
  rw [← zrow_shift, ← zrow_shift]
  exact h r hr

/-- **Bounded lag of column `-1` for every nonzero finite ZBL start.** -/
theorem col1_bounded_lag {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) :
    ∀ K, ∃ B, ∀ i j n, i < j → j ≤ n + K →
      (∀ r, r < n → col1 L (i + r) = col1 L (j + r)) → j - i ≤ B := by
  intro K
  obtain ⟨b, hb, T, hT⟩ := E_black_unbounded hm hedge hfin (m + K)
  refine ⟨max b T, fun i j n hij hjn h => Nat.le_of_not_lt fun hlag => ?_⟩
  have hm1 := Nat.le_max_left b T
  have hm2 := Nat.le_max_right b T
  have hblack : zrow L j (m + j - b) = true := hT j (by omega)
  have hwhite : zrow L i (m + j - b) = false := (zrow_edge hm hedge hfin i).2 (m + j - b) (by omega)
  have heq : zrow L i (m + j - b) = zrow L j (m + j - b) :=
    zrow_rows_agree_of_col1 h (m + j - b) (by omega) (by omega)
  rw [heq, hblack] at hwhite
  exact Bool.noConfusion hwhite

/-- **Unbounded additive factor-complexity excess of column `-1` for every nonzero finite ZBL
start.** -/
theorem col1_complexity {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (col1 L) n :=
  complexity_of_bounded_lag (col_not_eventually_periodic hm hedge hfin)
    (col1_bounded_lag hm hedge hfin)

/-! ### Section 2: Pillar 1 — Irreducible zero-boundary left-permutive CA `Z2` -/

/-- One-step lookup helper with a pure white wall (`false` for depth `0`). -/
def cellAt (r : Nat → Bool) (k : Nat) : Bool :=
  if k = 0 then false else r k

/-- The radius-2, pure-white-wall, strictly left-permutive irreducible local cellular automaton
`Z2`: at every depth `k ≥ 1`,
`Z2 L (t + 1) k = xor (Z2 L t (k + 2)) (xor (Z2 L t k || Z2 L t (k - 2)) (Z2 L t (k + 1) && Z2 L t k))`. -/
def Z2 (L : Nat → Bool) : Nat → Nat → Bool
  | 0, k => if k = 0 then false else L k
  | t + 1, k =>
    if k = 0 then false
    else
      let left := Z2 L t (k + 2)
      let mid := Z2 L t k
      let right2 := if k < 2 then false else Z2 L t (k - 2)
      let cross := Z2 L t (k + 1) && mid
      xor left (xor (mid || right2) cross)

theorem Z2_wall (L : Nat → Bool) : ∀ t, Z2 L t 0 = false
  | 0 => rfl
  | _ + 1 => rfl

theorem Z2_zero (L : Nat → Bool) {k : Nat} (hk : 1 ≤ k) : Z2 L 0 k = L k := by
  unfold Z2
  have hne : k ≠ 0 := by omega
  simp [hne]

theorem Z2_succ (L : Nat → Bool) (t k : Nat) (hk : 1 ≤ k) :
    Z2 L (t + 1) k =
      xor (Z2 L t (k + 2))
        (xor (Z2 L t k || (if k < 2 then false else Z2 L t (k - 2)))
          (Z2 L t (k + 1) && Z2 L t k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

/-- **Strict left-permutivity of `Z2`**: `Z2 L t (k + 2)` is uniquely recovered from
`Z2 L (t + 1) k` and cells at depth `≤ k + 1`. -/
theorem Z2_inv (L : Nat → Bool) (t k : Nat) (hk : 1 ≤ k) :
    Z2 L t (k + 2) =
      xor (Z2 L (t + 1) k)
        (xor (Z2 L t k || (if k < 2 then false else Z2 L t (k - 2)))
          (Z2 L t (k + 1) && Z2 L t k)) := by
  rw [Z2_succ L t k hk]
  generalize Z2 L t (k + 2) = a
  generalize (xor (Z2 L t k || (if k < 2 then false else Z2 L t (k - 2)))
    (Z2 L t (k + 1) && Z2 L t k)) = b
  cases a <;> cases b <;> rfl

/-- **Irreducibility (odd → even in one tick):** flipping an odd depth (`k = 3`) changes an even
depth (`k = 2`) in one step of `Z2`. -/
theorem Z2_irreducible_odd_to_even :
    let LA : Nat → Bool := fun k => decide (k = 2)
    let LB : Nat → Bool := fun k => decide (k = 2 ∨ k = 3)
    (∀ j, LA (2 * j) = LB (2 * j)) ∧ Z2 LA 1 2 ≠ Z2 LB 1 2 := by
  refine ⟨fun j => ?_, ?_⟩
  · have h3 : 2 * j ≠ 3 := by omega
    simp [h3]
  · decide

/-- **Irreducibility (even → odd in one tick):** flipping an even depth (`k = 2`) changes an odd
depth (`k = 1`) in one step of `Z2`. -/
theorem Z2_irreducible_even_to_odd :
    let LC : Nat → Bool := fun k => decide (k = 1)
    let LD : Nat → Bool := fun k => decide (k = 1 ∨ k = 2)
    (∀ j, LC (2 * j + 1) = LD (2 * j + 1)) ∧ Z2 LC 1 1 ≠ Z2 LD 1 1 := by
  refine ⟨fun j => ?_, ?_⟩
  · have h2 : 2 * j + 1 ≠ 2 := by omega
    simp [h2]
  · decide

/-- Embed a ZBL start `L` onto the even depths (`2, 4, 6, …`), leaving all odd depths white. -/
def spread (L : Nat → Bool) (k : Nat) : Bool :=
  if k % 2 = 0 then L (k / 2) else false

theorem spread_even (L : Nat → Bool) (j : Nat) : spread L (2 * j) = L j := by
  unfold spread
  have h1 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp [h1, h2]

theorem spread_odd (L : Nat → Bool) (j : Nat) : spread L (2 * j + 1) = false := by
  unfold spread
  simp

/-- **Bit-for-bit embedding of `Rule30ZeroBoundary.zrow` inside `Z2`.**
On every spread start, `Z2` evolves as `zrow` on even depths and remains identically white on
every odd depth. -/
theorem Z2_embed_zrow (L : Nat → Bool) :
    ∀ t j, Z2 (spread L) t (2 * j) = zrow L t j ∧ Z2 (spread L) t (2 * j + 1) = false := by
  intro t
  induction t with
  | zero =>
    intro j
    constructor
    · cases j with
      | zero => exact Z2_wall (spread L) 0
      | succ j =>
        rw [Z2_zero (spread L) (by omega), spread_even, zrow_zero]
    · rw [Z2_zero (spread L) (by omega), spread_odd]
  | succ t ih =>
    intro j
    constructor
    · cases j with
      | zero => exact Z2_wall (spread L) (t + 1)
      | succ j =>
        rw [Z2_succ (spread L) t (2 * (j + 1)) (by omega)]
        have hlt : ¬ (2 * (j + 1) < 2) := by omega
        have hsub : 2 * (j + 1) - 2 = 2 * j := by omega
        have hadd2 : 2 * (j + 1) + 2 = 2 * (j + 2) := by omega
        have hadd1 : 2 * (j + 1) + 1 = 2 * (j + 1) + 1 := rfl
        simp only [hlt, ↓reduceIte, hsub, hadd2]
        rw [(ih (j + 2)).1, (ih (j + 1)).1, (ih j).1, (ih (j + 1)).2, Bool.false_and,
          Bool.xor_false, zrow_succ]
    · rw [Z2_succ (spread L) t (2 * j + 1) (by omega)]
      have hadd2 : 2 * j + 1 + 2 = 2 * (j + 1) + 1 := by omega
      rw [hadd2, (ih (j + 1)).2, (ih j).2, Bool.and_false, Bool.xor_false]
      cases j with
      | zero => simp
      | succ j =>
        have hlt : ¬ (2 * (j + 1) + 1 < 2) := by omega
        have hsub : 2 * (j + 1) + 1 - 2 = 2 * j + 1 := by omega
        simp only [hlt, ↓reduceIte, hsub, (ih j).2]
        rfl

/-- **Immortality of `Z2`:** every spread start keeps depth `1` white forever. -/
theorem Z2_immortal (L : Nat → Bool) (t : Nat) : Z2 (spread L) t 1 = false :=
  (Z2_embed_zrow L t 0).2

/-- **Strictly growing finite support of `Z2`:** if `L` has last black cell at depth `m ≥ 1`,
the last black cell of `Z2 (spread L) t` is at depth `2 * (m + t)`. -/
theorem Z2_edge {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (t : Nat) :
    Z2 (spread L) t (2 * (m + t)) = true ∧ ∀ k, 2 * (m + t) < k → Z2 (spread L) t k = false := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [(Z2_embed_zrow L t (m + t)).1]
    exact (zrow_edge hm hedge hfin t).1
  · by_cases hev : k % 2 = 0
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j := ⟨k / 2, by omega⟩
      rw [(Z2_embed_zrow L t j).1]
      exact (zrow_edge hm hedge hfin t).2 j (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
      exact (Z2_embed_zrow L t j).2

/-- Even-sublattice left diagonals of `Z2`, measured from the moving edge `2 * (m + t)`. -/
def E2 (L : Nat → Bool) (m j t : Nat) : Bool :=
  Z2 (spread L) t (2 * (m + t - j))

theorem E2_eq_E (L : Nat → Bool) (m j t : Nat) : E2 L m j t = E L m j t :=
  (Z2_embed_zrow L t (m + t - j)).1

/-- **Verbatim `TailLeft` for `Z2`**: the left diagonals of `Z2 (spread L)` satisfy the exact
kit `Rule30ZeroWallDiagonals.TailLeft` interface. -/
theorem Z2_tailLeft {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) : TailLeft (E2 L m) := by
  have hfun : E2 L m = E L m := funext fun j => funext fun t => E2_eq_E L m j t
  rw [hfun]
  exact E_tailLeft hm hedge hfin

theorem Z2_periodic {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (j : Nat) : EvPer (E2 L m j) (2 ^ j) :=
  tail_periodic (Z2_tailLeft hm hedge hfin) j

theorem Z2_white_unbounded {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (N : Nat) :
    ∃ j, N < j ∧ ∃ T, ∀ t, T ≤ t → E2 L m j t = false :=
  tail_white_unbounded (Z2_tailLeft hm hedge hfin) N

theorem Z2_black_unbounded {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) (N : Nat) :
    ∃ j, N < j ∧ ∃ T, ∀ t, T ≤ t → E2 L m j t = true :=
  tail_black_unbounded (Z2_tailLeft hm hedge hfin) N

/-- The depth-2 observation stream of `Z2 (spread L)`. -/
def Z2_col2 (L : Nat → Bool) (t : Nat) : Bool := Z2 (spread L) t 2

theorem Z2_col2_eq_col1 (L : Nat → Bool) : Z2_col2 L = col1 L :=
  funext fun t => (Z2_embed_zrow L t 1).1

/-- **`Z2_col2` has bounded lag at every slack.** -/
theorem Z2_col2_bounded_lag {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) :
    ∀ K, ∃ B, ∀ i j n, i < j → j ≤ n + K →
      (∀ r, r < n → Z2_col2 L (i + r) = Z2_col2 L (j + r)) → j - i ≤ B := by
  rw [Z2_col2_eq_col1]
  exact col1_bounded_lag hm hedge hfin

/-- **`Z2_col2` has unbounded additive factor-complexity excess `factorCount - n → ∞`.** -/
theorem Z2_col2_complexity {L : Nat → Bool} {m : Nat} (hm : 1 ≤ m) (hedge : L m = true)
    (hfin : ∀ k, m < k → L k = false) :
    ∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount (Z2_col2 L) n := by
  rw [Z2_col2_eq_col1]
  exact col1_complexity hm hedge hfin

/-! ### Section 3: Pillar 2 — Irreducible driven-boundary 2-adic IFS `Girr` -/

/-- Causal 2-adic isometry coupling odd and even bit positions in both directions while keeping
bit `1` black on spread starts. -/
def Girr (z : Nat) : Nat :=
  z ^^^ ((z <<< 2) ||| (z <<< 4)) ^^^ ((z <<< 1) &&& (z <<< 2)) ^^^ 2

/-- Single-operator 2-shift iteration matching the form `w_{n+1} = G(w_n >>> 2)`. -/
def GirrStep (w : Nat) : Nat := Girr (w >>> 2)

theorem testBit_Girr (z i : Nat) :
    (Girr z).testBit i =
      xor (xor (xor (z.testBit i)
        ((decide (2 ≤ i) && z.testBit (i - 2)) || (decide (4 ≤ i) && z.testBit (i - 4))))
        ((decide (1 ≤ i) && z.testBit (i - 1)) && (decide (2 ≤ i) && z.testBit (i - 2))))
        (decide (i = 1)) := by
  unfold Girr
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, ge_iff_le]
  have h2 : (2 : Nat).testBit i = decide (i = 1) := by
    rcases i with _ | _ | i
    · decide
    · decide
    · have hlt : (2 : Nat) < 2 ^ (i + 2) := by
        have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
        rw [Nat.pow_succ, Nat.pow_succ]
        omega
      rw [Nat.testBit_lt_two_pow hlt]
      simp
  rw [h2]

/-- **Causal 2-adic locality of `Girr`:** bit `i` of `Girr z` depends only on bits `≤ i` of `z`,
and linearly on bit `i`. -/
theorem Girr_causal {z₁ z₂ : Nat} :
    ∀ N, (∀ i, i < N → z₁.testBit i = z₂.testBit i) →
      ∀ i, i < N → (Girr z₁).testBit i = (Girr z₂).testBit i := by
  intro N h i hi
  rw [testBit_Girr, testBit_Girr, h i hi]
  by_cases h1 : 1 ≤ i <;> by_cases h2 : 2 ≤ i <;> by_cases h4 : 4 ≤ i <;>
    simp [h1, h2, h4]
  all_goals
    first
    | omega
    | rw [h (i - 1) (by omega), h (i - 2) (by omega), h (i - 4) (by omega)]
    | rw [h (i - 1) (by omega), h (i - 2) (by omega)]
    | rw [h (i - 1) (by omega)]
    | rfl

/-- **2-adic injectivity of `Girr` mod `2 ^ N`.** -/
theorem Girr_inj_mod {z₁ z₂ : Nat} :
    ∀ N, (∀ i, i < N → (Girr z₁).testBit i = (Girr z₂).testBit i) →
      ∀ i, i < N → z₁.testBit i = z₂.testBit i
  | 0, _, _, hi => by omega
  | N + 1, h, i, hi => by
    have ih := Girr_inj_mod N (fun j hj => h j (by omega))
    rcases Nat.lt_or_ge i N with hlt | hge
    · exact ih i hlt
    · obtain rfl : N = i := by omega
      have hN := h N (by omega)
      rw [testBit_Girr, testBit_Girr] at hN
      have hlow :
          xor ((decide (2 ≤ N) && z₁.testBit (N - 2)) || (decide (4 ≤ N) && z₁.testBit (N - 4)))
              ((decide (1 ≤ N) && z₁.testBit (N - 1)) && (decide (2 ≤ N) && z₁.testBit (N - 2))) =
          xor ((decide (2 ≤ N) && z₂.testBit (N - 2)) || (decide (4 ≤ N) && z₂.testBit (N - 4)))
              ((decide (1 ≤ N) && z₂.testBit (N - 1)) && (decide (2 ≤ N) && z₂.testBit (N - 2))) := by
        by_cases h1 : 1 ≤ N <;> by_cases h2 : 2 ≤ N <;> by_cases h4 : 4 ≤ N <;>
          simp [h1, h2, h4]
        all_goals
          first
          | omega
          | rw [ih (N - 1) (by omega), ih (N - 2) (by omega), ih (N - 4) (by omega)]
          | rw [ih (N - 1) (by omega), ih (N - 2) (by omega)]
          | rw [ih (N - 1) (by omega)]
          | rfl
      -- Rearrange the XORs via Bool case split
      have hre : ∀ a b c d : Bool,
          xor (xor (xor a b) c) d = xor a (xor (xor b c) d) := by
        intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      rw [hre, hre] at hN
      have hlow' :
          xor (xor ((decide (2 ≤ N) && z₁.testBit (N - 2)) || (decide (4 ≤ N) && z₁.testBit (N - 4)))
              ((decide (1 ≤ N) && z₁.testBit (N - 1)) && (decide (2 ≤ N) && z₁.testBit (N - 2))))
              (decide (N = 1)) =
          xor (xor ((decide (2 ≤ N) && z₂.testBit (N - 2)) || (decide (4 ≤ N) && z₂.testBit (N - 4)))
              ((decide (1 ≤ N) && z₂.testBit (N - 1)) && (decide (2 ≤ N) && z₂.testBit (N - 2))))
              (decide (N = 1)) := by
        rw [hlow]
      rw [hlow'] at hN
      generalize z₁.testBit N = a at hN ⊢
      generalize z₂.testBit N = b at hN ⊢
      generalize (xor (xor ((decide (2 ≤ N) && z₂.testBit (N - 2)) || (decide (4 ≤ N) && z₂.testBit (N - 4)))
          ((decide (1 ≤ N) && z₂.testBit (N - 1)) && (decide (2 ≤ N) && z₂.testBit (N - 2))))
          (decide (N = 1))) = c at hN
      cases a <;> cases b <;> cases c <;> first | rfl | exact Bool.noConfusion hN

/-- Explicit causal inverse of `Girr` modulo `2 ^ N`. -/
def GirrInv (y : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let z := GirrInv y i
    let rhs :=
      xor (xor ((decide (2 ≤ i) && z.testBit (i - 2)) || (decide (4 ≤ i) && z.testBit (i - 4)))
        ((decide (1 ≤ i) && z.testBit (i - 1)) && (decide (2 ≤ i) && z.testBit (i - 2))))
        (decide (i = 1))
    let bit := xor (y.testBit i) rhs
    if bit then z ||| (2 ^ i) else z

theorem GirrInv_succ (y i : Nat) :
    GirrInv y (i + 1) =
      if xor (y.testBit i)
        (xor (xor ((decide (2 ≤ i) && (GirrInv y i).testBit (i - 2)) ||
            (decide (4 ≤ i) && (GirrInv y i).testBit (i - 4)))
          ((decide (1 ≤ i) && (GirrInv y i).testBit (i - 1)) &&
            (decide (2 ≤ i) && (GirrInv y i).testBit (i - 2))))
          (decide (i = 1)))
      then GirrInv y i ||| 2 ^ i else GirrInv y i := rfl

theorem testBit_GirrInv_ge_self (y : Nat) : ∀ N j, N ≤ j → (GirrInv y N).testBit j = false
  | 0, j, _ => by simp [GirrInv]
  | i + 1, j, hj => by
    rw [GirrInv_succ]
    split
    · rw [Nat.testBit_or, Nat.testBit_two_pow, testBit_GirrInv_ge_self y i j (by omega)]
      simp [show i ≠ j by omega]
    · exact testBit_GirrInv_ge_self y i j (by omega)

theorem testBit_GirrInv_lt (y : Nat) :
    ∀ N k, k < N → (GirrInv y (N + 1)).testBit k = (GirrInv y N).testBit k := by
  intro N k hk
  rw [GirrInv_succ]
  split
  · rw [Nat.testBit_or, Nat.testBit_two_pow]
    simp [show N ≠ k by omega]
  · rfl

theorem testBit_GirrInv_ge (y : Nat) :
    ∀ N M k, N ≤ M → k < N → (GirrInv y M).testBit k = (GirrInv y N).testBit k := by
  intro N M k hNM hk
  induction M with
  | zero => omega
  | succ M ih =>
    rcases Nat.lt_or_ge M N with hlt | hge
    · obtain rfl : M + 1 = N := by omega
      rfl
    · rw [testBit_GirrInv_lt y M k (by omega), ih hge]

/-- **2-adic surjectivity (right inverse) of `Girr` mod `2 ^ N`.** -/
theorem Girr_GirrInv (y : Nat) :
    ∀ N i, i < N → (Girr (GirrInv y N)).testBit i = y.testBit i := by
  intro N i hi
  have h1 : (Girr (GirrInv y N)).testBit i = (Girr (GirrInv y (i + 1))).testBit i :=
    Girr_causal (i + 1) (fun j hj => testBit_GirrInv_ge y (i + 1) N j (by omega) hj) i (by omega)
  rw [h1, testBit_Girr]
  have hprev : ∀ j, j < i → (GirrInv y (i + 1)).testBit j = (GirrInv y i).testBit j :=
    fun j hj => testBit_GirrInv_lt y i j hj
  have hbi : (GirrInv y (i + 1)).testBit i =
      xor (y.testBit i)
        (xor (xor ((decide (2 ≤ i) && (GirrInv y i).testBit (i - 2)) ||
            (decide (4 ≤ i) && (GirrInv y i).testBit (i - 4)))
          ((decide (1 ≤ i) && (GirrInv y i).testBit (i - 1)) &&
            (decide (2 ≤ i) && (GirrInv y i).testBit (i - 2))))
          (decide (i = 1))) := by
    rw [GirrInv_succ]
    generalize (xor (y.testBit i)
      (xor (xor ((decide (2 ≤ i) && (GirrInv y i).testBit (i - 2)) ||
          (decide (4 ≤ i) && (GirrInv y i).testBit (i - 4)))
        ((decide (1 ≤ i) && (GirrInv y i).testBit (i - 1)) &&
          (decide (2 ≤ i) && (GirrInv y i).testBit (i - 2))))
        (decide (i = 1)))) = bit
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact testBit_GirrInv_ge_self y i i (Nat.le_refl i)
    · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, decide_true, Bool.or_true]
  rw [hbi]
  have hlow :
      xor (xor ((decide (2 ≤ i) && (GirrInv y (i + 1)).testBit (i - 2)) ||
          (decide (4 ≤ i) && (GirrInv y (i + 1)).testBit (i - 4)))
        ((decide (1 ≤ i) && (GirrInv y (i + 1)).testBit (i - 1)) &&
          (decide (2 ≤ i) && (GirrInv y (i + 1)).testBit (i - 2))))
        (decide (i = 1)) =
      xor (xor ((decide (2 ≤ i) && (GirrInv y i).testBit (i - 2)) ||
          (decide (4 ≤ i) && (GirrInv y i).testBit (i - 4)))
        ((decide (1 ≤ i) && (GirrInv y i).testBit (i - 1)) &&
          (decide (2 ≤ i) && (GirrInv y i).testBit (i - 2))))
        (decide (i = 1)) := by
    by_cases h1' : 1 ≤ i <;> by_cases h2' : 2 ≤ i <;> by_cases h4' : 4 ≤ i <;>
      simp [h1', h2', h4']
    all_goals
      first
      | omega
      | rw [hprev (i - 1) (by omega), hprev (i - 2) (by omega), hprev (i - 4) (by omega)]
      | rw [hprev (i - 1) (by omega), hprev (i - 2) (by omega)]
      | rw [hprev (i - 1) (by omega)]
      | rfl
  have hre : ∀ a b c d : Bool,
      xor (xor (xor a b) c) d = xor a (xor (xor b c) d) := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [hre, hlow]
  generalize y.testBit i = a
  generalize (xor (xor ((decide (2 ≤ i) && (GirrInv y i).testBit (i - 2)) ||
      (decide (4 ≤ i) && (GirrInv y i).testBit (i - 4)))
    ((decide (1 ≤ i) && (GirrInv y i).testBit (i - 1)) &&
      (decide (2 ≤ i) && (GirrInv y i).testBit (i - 2))))
    (decide (i = 1))) = b
  cases a <;> cases b <;> rfl

/-- **Exact 2-adic isometry theorem for `Girr`:** for every `N`, `Girr` induces a bijection on
`Nat` modulo `2 ^ N` with explicit causal inverse `GirrInv`. -/
theorem Girr_isometry (N : Nat) :
    (∀ z₁ z₂, Girr z₁ % 2 ^ N = Girr z₂ % 2 ^ N → z₁ % 2 ^ N = z₂ % 2 ^ N) ∧
    (∀ y, Girr (GirrInv y N) % 2 ^ N = y % 2 ^ N) := by
  constructor
  · intro z₁ z₂ h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < N
    · simp only [hi, decide_true, Bool.true_and]
      exact Girr_inj_mod N (fun j hj => by
        have := congrArg (fun x => x.testBit j) h
        simp only [Nat.testBit_mod_two_pow, hj, decide_true, Bool.true_and] at this
        exact this) i hi
    · simp [hi]
  · intro y
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < N
    · simp only [hi, decide_true, Bool.true_and]
      exact Girr_GirrInv y N i hi
    · simp [hi]

/-- **Irreducibility of `Girr` (odd → even):** flipping odd bit `1` flips even bit `2`. -/
theorem Girr_irreducible_odd_to_even :
    (1 : Nat).testBit 0 = (3 : Nat).testBit 0 ∧
    (Girr 1).testBit 2 ≠ (Girr 3).testBit 2 := by
  decide

/-- **Irreducibility of `Girr` (even → odd):** flipping even bit `2` flips odd bit `3`. -/
theorem Girr_irreducible_even_to_odd :
    (2 : Nat).testBit 1 = (6 : Nat).testBit 1 ∧
    (Girr 2).testBit 3 ≠ (Girr 6).testBit 3 := by
  decide

/-- Spread the bits of `v` onto even positions `0, 2, 4, …`. -/
def spreadBits : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let v := n + 1
    (v % 2) + 4 * spreadBits (v / 2)
termination_by n => n

theorem testBit_spreadBits_even (v : Nat) : ∀ j, (spreadBits v).testBit (2 * j) = v.testBit j := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro j
    cases v with
    | zero => simp [spreadBits]
    | succ n =>
      unfold spreadBits
      dsimp only
      have hdiv : (n + 1) / 2 < n + 1 := by omega
      cases j with
      | zero =>
        rw [Nat.testBit_zero, Nat.testBit_zero]
        have : ((n + 1) % 2 + 4 * spreadBits ((n + 1) / 2)) % 2 = (n + 1) % 2 := by omega
        rw [this]
      | succ j =>
        rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
        have hq : ((n + 1) % 2 + 4 * spreadBits ((n + 1) / 2)) / 2 / 2 =
            spreadBits ((n + 1) / 2) := by omega
        rw [hq, ih ((n + 1) / 2) hdiv j, Nat.testBit_succ]

theorem testBit_spreadBits_odd (v : Nat) : ∀ j, (spreadBits v).testBit (2 * j + 1) = false := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro j
    cases v with
    | zero => simp [spreadBits]
    | succ n =>
      unfold spreadBits
      dsimp only
      have hdiv : (n + 1) / 2 < n + 1 := by omega
      cases j with
      | zero =>
        rw [Nat.testBit_succ, Nat.testBit_zero]
        have : ((n + 1) % 2 + 4 * spreadBits ((n + 1) / 2)) / 2 % 2 = 0 := by omega
        rw [this]; rfl
      | succ j =>
        rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
        have hq : ((n + 1) % 2 + 4 * spreadBits ((n + 1) / 2)) / 2 / 2 =
            spreadBits ((n + 1) / 2) := by omega
        rw [hq, ih ((n + 1) / 2) hdiv j]

/-- Pack `(lowBit, v)` into an immortal `Girr` state: bit `1` is `1`, all higher odd bits are `0`,
bit `0` is `b`, and even bits `2 * (j + 1)` hold bit `j` of `v`. -/
def packState (b : Bool) (v : Nat) : Nat :=
  (if b then 1 else 0) + 2 + 4 * spreadBits v

theorem testBit_packState_zero (b : Bool) (v : Nat) :
    (packState b v).testBit 0 = b := by
  unfold packState
  rw [Nat.testBit_zero]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · have : (0 + 2 + 4 * spreadBits v) % 2 = 0 := by omega
    rw [this]; rfl
  · have : (1 + 2 + 4 * spreadBits v) % 2 = 1 := by omega
    rw [this]; rfl

theorem testBit_packState_one (b : Bool) (v : Nat) :
    (packState b v).testBit 1 = true := by
  unfold packState
  rw [Nat.testBit_succ, Nat.testBit_zero]
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
  · have : (0 + 2 + 4 * spreadBits v) / 2 % 2 = 1 := by omega
    rw [this]; rfl
  · have : (1 + 2 + 4 * spreadBits v) / 2 % 2 = 1 := by omega
    rw [this]; rfl

theorem testBit_packState_even_succ (b : Bool) (v j : Nat) :
    (packState b v).testBit (2 * (j + 1)) = v.testBit j := by
  unfold packState
  rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  have hq : ((if b then 1 else 0) + 2 + 4 * spreadBits v) / 2 / 2 = spreadBits v := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  rw [hq, testBit_spreadBits_even]

theorem testBit_packState_odd_succ (b : Bool) (v j : Nat) :
    (packState b v).testBit (2 * (j + 1) + 1) = false := by
  unfold packState
  rw [show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  have hq : ((if b then 1 else 0) + 2 + 4 * spreadBits v) / 2 / 2 = spreadBits v := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  rw [hq, testBit_spreadBits_odd]

/-- **One-step conjugation of `GirrStep` on `packState`:** `GirrStep` preserves the black-bit-1
invariant, evolves `v` by `Rule30ZeroBoundary.IntegerForm.F`, and emits bit `0` of `v` as the
next low residue bit. -/
theorem GirrStep_packState (b : Bool) (v : Nat) :
    GirrStep (packState b v) = packState (v.testBit 0) (IntegerForm.F v) := by
  have hshr : packState b v >>> 2 = spreadBits v := by
    unfold packState
    rw [Nat.shiftRight_eq_div_pow]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  unfold GirrStep
  rw [hshr]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_Girr]
  by_cases hev : i % 2 = 0
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j := ⟨i / 2, by omega⟩
    cases j with
    | zero =>
      rw [testBit_packState_zero]
      have h0 : (spreadBits v).testBit (2 * 0) = v.testBit 0 := testBit_spreadBits_even v 0
      simp only [Nat.mul_zero, show ¬(2 ≤ 0) by omega, show ¬(4 ≤ 0) by omega,
        show ¬(1 ≤ 0) by omega, show (0 : Nat) ≠ 1 by omega, decide_false, Bool.false_and,
        Bool.false_or, Bool.xor_false]
      exact testBit_spreadBits_even v 0
    | succ j =>
      rw [testBit_packState_even_succ]
      have hne1 : 2 * (j + 1) ≠ 1 := by omega
      have h1 : 1 ≤ 2 * (j + 1) := by omega
      have h2 : 2 ≤ 2 * (j + 1) := by omega
      have hsub1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
      have hsub2 : 2 * (j + 1) - 2 = 2 * j := by omega
      simp only [hne1, decide_false, Bool.xor_false, h1, h2, decide_true, Bool.true_and,
        hsub1, hsub2, testBit_spreadBits_odd, Bool.false_and, testBit_spreadBits_even]
      cases j with
      | zero =>
        rw [IntegerForm.testBit_F_zero]
        simp only [show ¬(4 ≤ 2 * (0 + 1)) by omega, decide_false, Bool.false_and, Bool.or_false]
      | succ j =>
        have h4 : 4 ≤ 2 * (j + 1 + 1) := by omega
        have hsub4 : 2 * (j + 1 + 1) - 4 = 2 * j := by omega
        simp only [h4, decide_true, Bool.true_and, hsub4, testBit_spreadBits_even]
        exact (IntegerForm.testBit_F_succ v j).symm
  · obtain ⟨j, rfl⟩ : ∃ j, i = 2 * j + 1 := ⟨i / 2, by omega⟩
    cases j with
    | zero =>
      rw [testBit_packState_one]
      have hodd : (spreadBits v).testBit (2 * 0 + 1) = false := testBit_spreadBits_odd v 0
      simp only [Nat.mul_zero, Nat.zero_add, show ¬(2 ≤ 1) by omega, show ¬(4 ≤ 1) by omega,
        decide_false, decide_true, Bool.false_and, Bool.and_false, Bool.false_or, Bool.xor_false]
      exact (by simpa using hodd : (spreadBits v).testBit 1 = false) ▸ rfl
    | succ j =>
      rw [testBit_packState_odd_succ]
      have hne1 : 2 * (j + 1) + 1 ≠ 1 := by omega
      have h1 : 1 ≤ 2 * (j + 1) + 1 := by omega
      have h2 : 2 ≤ 2 * (j + 1) + 1 := by omega
      have hsub2 : 2 * (j + 1) + 1 - 2 = 2 * j + 1 := by omega
      simp only [hne1, decide_false, Bool.xor_false, h1, h2, decide_true, Bool.true_and,
        hsub2, testBit_spreadBits_odd, Bool.and_false, Bool.false_or]
      by_cases h4 : 4 ≤ 2 * (j + 1) + 1
      · have hsub4 : 2 * (j + 1) + 1 - 4 = 2 * (j - 1) + 1 := by omega
        simp [h4, hsub4, testBit_spreadBits_odd]
      · simp [h4]

/-- Canonical immortal start `spreadNat v = packState false v = 2 + 4 * spreadBits v`. -/
def spreadNat (v : Nat) : Nat := packState false v

/-- **Multi-step conjugation of `GirrStep`:** for every `v` and `n`, the `n`-th iterate of
`GirrStep` stays in `packState` with high even bits equal to `IntegerForm.iter IntegerForm.F n v`. -/
theorem GirrStep_iter_spreadNat (v : Nat) :
    ∀ n, IntegerForm.iter GirrStep (n + 1) (spreadNat v) =
      packState ((IntegerForm.iter IntegerForm.F n v).testBit 0)
        (IntegerForm.iter IntegerForm.F (n + 1) v)
  | 0 => GirrStep_packState false v
  | n + 1 => by
    show GirrStep (IntegerForm.iter GirrStep (n + 1) (spreadNat v)) = _
    rw [GirrStep_iter_spreadNat v n, GirrStep_packState]
    rfl

/-- **Immortality of `GirrStep` in `{2, 3} mod 4`:** every start `spreadNat v` stays in the two
black-bit-1 residues `{2, 3} mod 4` for all `n ≥ 0`. -/
theorem GirrStep_immortal (v n : Nat) :
    IntegerForm.iter GirrStep n (spreadNat v) % 4 = 2 ∨
    IntegerForm.iter GirrStep n (spreadNat v) % 4 = 3 := by
  have hpack : ∀ b u, packState b u % 4 = 2 ∨ packState b u % 4 = 3 := by
    intro b u
    unfold packState
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  cases n with
  | zero => exact hpack false v
  | succ n =>
    rw [GirrStep_iter_spreadNat v n]
    exact hpack _ _

/-- **Exact residue-stream identity:** the low-bit residue sequence of `GirrStep` from
`spreadNat v` is bit-for-bit `Rule30ZeroBoundary.zrow (rowOfNat v) n 1`. -/
theorem GirrStep_residue_eq_col1 (v n : Nat) :
    (IntegerForm.iter GirrStep (n + 1) (spreadNat v)).testBit 0 =
      col1 (IntegerForm.rowOfNat v) n := by
  rw [GirrStep_iter_spreadNat v n, testBit_packState_zero]
  exact (IntegerForm.zrow_rowOfNat_col1 v n).symm

/-- Every positive natural number `v` gives a nonzero finite ZBL row with a last black cell. -/
theorem rowOfNat_has_last_black {v : Nat} (hv : 0 < v) :
    ∃ m, 1 ≤ m ∧ IntegerForm.rowOfNat v m = true ∧
      ∀ k, m < k → IntegerForm.rowOfNat v k = false := by
  refine ⟨Nat.log2 v + 1, by omega, ?_, fun k hk => ?_⟩
  · show v.testBit (Nat.log2 v) = true
    exact Nat.testBit_log2 (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    show v.testBit i = false
    apply Nat.testBit_lt_two_pow
    have hlt : v < 2 ^ (Nat.log2 v + 1) := Nat.lt_log2_self
    have hle : 2 ^ (Nat.log2 v + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    omega

/-- **Unbounded factor-complexity excess of the `GirrStep` residue stream:** for every `v > 0`,
the immortal orbit `spreadNat v` emits a non-periodic residue stream with bounded lag and
`factorCount s n - n → ∞`. -/
theorem GirrStep_residue_complexity {v : Nat} (hv : 0 < v) :
    let s : Nat → Bool := fun n => (IntegerForm.iter GirrStep (n + 1) (spreadNat v)).testBit 0
    (¬ EventuallyPeriodic s) ∧
    (∀ K, ∃ N, ∀ n, N ≤ n → n + K < factorCount s n) := by
  obtain ⟨m, hm, hedge, hfin⟩ := rowOfNat_has_last_black hv
  have hs : (fun n => (IntegerForm.iter GirrStep (n + 1) (spreadNat v)).testBit 0) =
      col1 (IntegerForm.rowOfNat v) := funext (GirrStep_residue_eq_col1 v)
  dsimp only
  rw [hs]
  exact ⟨col_not_eventually_periodic hm hedge hfin, col1_complexity hm hedge hfin⟩

/-! ### Section 4: Pillar 3 — Elementary linear `F_2[x]` Galois dichotomy and unbounded excess -/

/-- XOR sum of `f 0, …, f (n - 1)`. -/
def xorSum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorSum n f) (f n)

theorem xorSum_congr : ∀ n (f g : Nat → Bool), (∀ i, i < n → f i = g i) →
    xorSum n f = xorSum n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    unfold xorSum
    rw [xorSum_congr n f g (fun i hi => h i (by omega)), h n (by omega)]

theorem xorSum_false : ∀ n, xorSum n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by unfold xorSum; rw [xorSum_false n]; rfl

theorem xorSum_xor : ∀ n (f g : Nat → Bool),
    xorSum n (fun i => xor (f i) (g i)) = xor (xorSum n f) (xorSum n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show xor (xorSum n (fun i => xor (f i) (g i))) (xor (f n) (g n)) =
      xor (xor (xorSum n f) (f n)) (xor (xorSum n g) (g n))
    rw [xorSum_xor n f g]
    generalize xorSum n f = a
    generalize xorSum n g = b
    generalize f n = c
    generalize g n = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem xorSum_succ_shift : ∀ n (f : Nat → Bool),
    xorSum (n + 1) f = xor (f 0) (xorSum n (fun i => f (i + 1)))
  | 0, f => by simp [xorSum]
  | n + 1, f => by
    show xor (xorSum (n + 1) f) (f (n + 1)) = xor (f 0) (xor (xorSum n (fun i => f (i + 1))) (f (n + 1)))
    rw [xorSum_succ_shift n f]
    generalize f 0 = a
    generalize xorSum n (fun i => f (i + 1)) = b
    generalize f (n + 1) = c
    cases a <;> cases b <;> cases c <;> rfl

theorem xorSum_rev : ∀ n (f : Nat → Bool),
    xorSum n (fun i => f (n - 1 - i)) = xorSum n f
  | 0, _ => rfl
  | n + 1, f => by
    have h0' : xorSum (n + 1) (fun i => f (n + 1 - 1 - i)) = xorSum (n + 1) (fun i => f (n - i)) :=
      xorSum_congr (n + 1) _ _ (fun i _ => by rw [show n + 1 - 1 - i = n - i by omega])
    rw [h0', xorSum_succ_shift n (fun i => f (n - i))]
    have h0 : n - 0 = n := by omega
    rw [h0]
    have hcongr : xorSum n (fun i => f (n - (i + 1))) = xorSum n (fun i => f (n - 1 - i)) :=
      xorSum_congr n _ _ (fun i _ => by rw [show n - (i + 1) = n - 1 - i by omega])
    rw [hcongr, xorSum_rev n f]
    show xor (f n) (xorSum n f) = xor (xorSum n f) (f n)
    cases f n <;> cases xorSum n f <;> rfl

theorem xorSum_single : ∀ n (k : Nat) (f : Nat → Bool), k < n →
    (∀ i, i < n → i ≠ k → f i = false) → xorSum n f = f k
  | 0, _, _, hk, _ => by omega
  | n + 1, k, f, hk, hzero => by
    show xor (xorSum n f) (f n) = f k
    rcases Nat.lt_or_ge k n with hlt | hge
    · rw [xorSum_single n k f hlt (fun i hi hne => hzero i (by omega) hne),
        hzero n (by omega) (by omega), Bool.xor_false]
    · obtain rfl : n = k := by omega
      have hpre : xorSum n f = false := by
        rw [xorSum_congr n f (fun _ => false) (fun i hi => hzero i (by omega) (by omega)),
          xorSum_false]
      rw [hpre, Bool.false_xor]

/-- Carryless polynomial multiplication in `F_2[x]` encoded on `Nat`. -/
def pmul (a b : Nat) : Nat :=
  if a = 0 then 0
  else (if a % 2 = 1 then b else 0) ^^^ (pmul (a / 2) b <<< 1)
termination_by a

theorem pmul_zero_left (b : Nat) : pmul 0 b = 0 := by
  unfold pmul; rfl

theorem pmul_step {a : Nat} (ha : a ≠ 0) (b : Nat) :
    pmul a b = (if a % 2 = 1 then b else 0) ^^^ (pmul (a / 2) b <<< 1) := by
  conv => lhs; unfold pmul
  simp [ha]

theorem testBit_pmul (a b : Nat) :
    ∀ k, (pmul a b).testBit k = xorSum (k + 1) (fun i => a.testBit i && b.testBit (k - i)) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro k
    by_cases ha : a = 0
    · subst ha
      rw [pmul_zero_left, Nat.zero_testBit]
      rw [xorSum_congr (k + 1) _ (fun _ => false) (fun i _ => by simp), xorSum_false]
    · rw [pmul_step ha, Nat.testBit_xor, Nat.testBit_shiftLeft]
      cases k with
      | zero =>
        simp only [xorSum, Bool.false_xor, Nat.sub_zero, show ¬(1 ≤ 0) by omega, decide_false,
          Bool.false_and, Bool.xor_false, Nat.testBit_zero]
        by_cases hm : a % 2 = 1
        · simp [hm]
        · simp [hm]
      | succ k =>
        rw [xorSum_succ_shift (k + 1) (fun i => a.testBit i && b.testBit (k + 1 - i))]
        have h1 : 1 ≤ k + 1 := by omega
        have hsub : k + 1 - 1 = k := by omega
        simp only [ge_iff_le, h1, decide_true, Bool.true_and, hsub]
        rw [ih (a / 2) (by omega) k]
        have hhead : (if a % 2 = 1 then b else 0).testBit (k + 1) = (a.testBit 0 && b.testBit (k + 1)) := by
          rw [Nat.testBit_zero]
          by_cases hm : a % 2 = 1 <;> simp [hm]
        rw [hhead, Nat.sub_zero]
        congr 1
        apply xorSum_congr (k + 1)
        intro i _
        rw [Nat.testBit_succ, show k + 1 - (i + 1) = k - i by omega]

theorem pmul_comm (a b : Nat) : pmul a b = pmul b a := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_pmul, testBit_pmul, ← xorSum_rev (k + 1) (fun i => b.testBit i && a.testBit (k - i))]
  apply xorSum_congr (k + 1)
  intro i hi
  rw [show k + 1 - 1 - i = k - i by omega, show k - (k - i) = i by omega, Bool.and_comm]

theorem pmul_zero_right (a : Nat) : pmul a 0 = 0 := by
  rw [pmul_comm, pmul_zero_left]

theorem pmul_one_left (b : Nat) : pmul 1 b = b := by
  rw [pmul_step (by omega), show (1 : Nat) % 2 = 1 by decide, show (1 : Nat) / 2 = 0 by decide,
    pmul_zero_left]
  simp

theorem pmul_one_right (a : Nat) : pmul a 1 = a := by
  rw [pmul_comm, pmul_one_left]

theorem pmul_xor_left (a b c : Nat) : pmul (a ^^^ b) c = pmul a c ^^^ pmul b c := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, testBit_pmul, testBit_pmul, testBit_pmul, ← xorSum_xor]
  apply xorSum_congr (k + 1)
  intro i _
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit (k - i) <;> rfl

theorem pmul_xor_right (a b c : Nat) : pmul a (b ^^^ c) = pmul a b ^^^ pmul a c := by
  rw [pmul_comm, pmul_xor_left, pmul_comm b a, pmul_comm c a]

theorem pmul_shiftLeft_right (a b s : Nat) : pmul a (b <<< s) = pmul a b <<< s := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_pmul, Nat.testBit_shiftLeft]
  by_cases hs : s ≤ k
  · simp only [ge_iff_le, hs, decide_true, Bool.true_and]
    rw [testBit_pmul]
    have hsplit : ∀ m, m ≤ k + 1 →
        xorSum m (fun i => a.testBit i && (b <<< s).testBit (k - i)) =
        xorSum (min m (k - s + 1)) (fun i => a.testBit i && b.testBit (k - s - i)) := by
      intro m hm
      induction m with
      | zero => simp [xorSum]
      | succ m ih =>
        show xor (xorSum m (fun i => a.testBit i && (b <<< s).testBit (k - i)))
            (a.testBit m && (b <<< s).testBit (k - m)) =
          xorSum (min (m + 1) (k - s + 1)) (fun i => a.testBit i && b.testBit (k - s - i))
        by_cases hms : m < k - s + 1
        · have hmin1 : min (m + 1) (k - s + 1) = m + 1 := by omega
          have hmin2 : min m (k - s + 1) = m := by omega
          rw [ih (by omega), hmin1, hmin2]
          show xor (xorSum m (fun i => a.testBit i && b.testBit (k - s - i)))
              (a.testBit m && (b <<< s).testBit (k - m)) =
            xor (xorSum m (fun i => a.testBit i && b.testBit (k - s - i)))
              (a.testBit m && b.testBit (k - s - m))
          rw [Nat.testBit_shiftLeft]
          have hge : s ≤ k - m := by omega
          have hsub : k - m - s = k - s - m := by omega
          simp [hge, hsub]
        · have hmin1 : min (m + 1) (k - s + 1) = k - s + 1 := by omega
          have hmin2 : min m (k - s + 1) = k - s + 1 := by omega
          rw [ih (by omega), hmin1, hmin2, Nat.testBit_shiftLeft]
          have hlt : ¬ (s ≤ k - m) := by omega
          simp [hlt]
    have e := hsplit (k + 1) (Nat.le_refl _)
    rw [show min (k + 1) (k - s + 1) = k - s + 1 by omega] at e
    exact e
  · simp only [ge_iff_le, hs, decide_false, Bool.false_and]
    rw [xorSum_congr (k + 1) _ (fun _ => false) (fun i _ => by
      rw [Nat.testBit_shiftLeft]
      have hlt : ¬ (s ≤ k - i) := by omega
      simp [hlt]), xorSum_false]

theorem pmul_shiftLeft_left (a b s : Nat) : pmul (a <<< s) b = pmul a b <<< s := by
  rw [pmul_comm, pmul_shiftLeft_right, pmul_comm]

theorem pmul_assoc (a b c : Nat) : pmul (pmul a b) c = pmul a (pmul b c) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp [pmul_zero_left]
    · rw [pmul_step ha b, pmul_xor_left, pmul_shiftLeft_left, ih (a / 2) (by omega),
        pmul_step ha (pmul b c)]
      by_cases hm : a % 2 = 1 <;> simp [hm, pmul_zero_left]

/-- **`F_2[x]` is an integral domain:** `pmul a b = 0` implies `a = 0` or `b = 0`. -/
theorem pmul_eq_zero {a b : Nat} (h : pmul a b = 0) : a = 0 ∨ b = 0 := by
  refine Classical.byContradiction fun hne => ?_
  have ha : a ≠ 0 := fun h0 => hne (Or.inl h0)
  have hb : b ≠ 0 := fun h0 => hne (Or.inr h0)
  have hbit : (pmul a b).testBit (Nat.log2 a + Nat.log2 b) = true := by
    rw [testBit_pmul]
    rw [xorSum_single (Nat.log2 a + Nat.log2 b + 1) (Nat.log2 a) _ (by omega)]
    · rw [show Nat.log2 a + Nat.log2 b - Nat.log2 a = Nat.log2 b by omega,
        Nat.testBit_log2 ha, Nat.testBit_log2 hb]
      rfl
    · intro i hi hne'
      rcases Nat.lt_or_ge i (Nat.log2 a) with hlt | hge
      · have hgt : Nat.log2 b < Nat.log2 a + Nat.log2 b - i := by omega
        have hb0 : b.testBit (Nat.log2 a + Nat.log2 b - i) = false := by
          apply Nat.testBit_lt_two_pow
          have h1 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
          have h2 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ (Nat.log2 a + Nat.log2 b - i) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hb0]
      · have hgt : Nat.log2 a < i := by omega
        have ha0 : a.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have h1 : a < 2 ^ (Nat.log2 a + 1) := Nat.lt_log2_self
          have h2 : 2 ^ (Nat.log2 a + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [ha0]
  rw [h, Nat.zero_testBit] at hbit
  exact Bool.noConfusion hbit

theorem pmul_mod_two_pow (a b M : Nat) :
    pmul a b % 2 ^ M = pmul (a % 2 ^ M) (b % 2 ^ M) % 2 ^ M := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hk : k < M
  · simp only [hk, decide_true, Bool.true_and]
    rw [testBit_pmul, testBit_pmul]
    apply xorSum_congr (k + 1)
    intro i hi
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [show i < M by omega, show k - i < M by omega]
  · simp [hk]

/-- Evaluation of `a ∈ F_2[x]` at `x = 1` (XOR parity of all bits). -/
def eval1 (a : Nat) : Bool :=
  if a = 0 then false
  else xor (decide (a % 2 = 1)) (eval1 (a / 2))
termination_by a

theorem eval1_zero : eval1 0 = false := by unfold eval1; rfl

theorem eval1_step {a : Nat} (ha : a ≠ 0) :
    eval1 a = xor (decide (a % 2 = 1)) (eval1 (a / 2)) := by
  conv => lhs; unfold eval1
  simp [ha]

theorem eval1_xor (a b : Nat) : eval1 (a ^^^ b) = xor (eval1 a) (eval1 b) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp [eval1_zero]
    · by_cases hb : b = 0
      · subst hb; simp [eval1_zero]
      · by_cases hab : a ^^^ b = 0
        · have heq : a = b := by
            apply Nat.eq_of_testBit_eq; intro k
            have := congrArg (fun x => x.testBit k) hab
            rw [Nat.testBit_xor, Nat.zero_testBit] at this
            cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp [h1, h2] at this ⊢
          subst heq; simp [hab, eval1_zero]
        · rw [eval1_step hab, eval1_step ha, eval1_step hb]
          have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_xor, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ,
              Nat.testBit_xor]
          have hmod : decide ((a ^^^ b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1)) := by
            rw [← Nat.testBit_zero, ← Nat.testBit_zero, ← Nat.testBit_zero, Nat.testBit_xor]
          rw [hdiv, hmod, ih (a / 2) (by omega) (b / 2)]
          generalize decide (a % 2 = 1) = x1
          generalize decide (b % 2 = 1) = x2
          generalize eval1 (a / 2) = y1
          generalize eval1 (b / 2) = y2
          cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

theorem eval1_shiftLeft_one (a : Nat) : eval1 (a <<< 1) = eval1 a := by
  by_cases ha : a = 0
  · subst ha; simp [eval1_zero]
  · have hne : a <<< 1 ≠ 0 := by rw [Nat.shiftLeft_eq]; omega
    rw [eval1_step hne, Nat.shiftLeft_eq]
    have h1 : (a * 2 ^ 1) % 2 = 0 := by omega
    have h2 : (a * 2 ^ 1) / 2 = a := by omega
    simp [h1, h2]

theorem eval1_shiftLeft (a : Nat) : ∀ s, eval1 (a <<< s) = eval1 a
  | 0 => by simp
  | s + 1 => by
    rw [show a <<< (s + 1) = (a <<< s) <<< 1 by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ, Nat.pow_one,
        Nat.mul_assoc],
      eval1_shiftLeft_one, eval1_shiftLeft a s]

theorem eval1_pmul (a b : Nat) : eval1 (pmul a b) = (eval1 a && eval1 b) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp [pmul_zero_left, eval1_zero]
    · rw [pmul_step ha, eval1_xor, eval1_shiftLeft_one, ih (a / 2) (by omega), eval1_step ha]
      by_cases hm : a % 2 = 1 <;> simp [hm, eval1_zero]
      cases eval1 (a / 2) <;> cases eval1 b <;> rfl

/-- Exact division by `x + 1` (code `3`) via prefix XOR. -/
def divX1Aux (a : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let prev := divX1Aux a k
    if xor (a.testBit k) (if k = 0 then false else prev.testBit (k - 1))
    then prev ||| 2 ^ k else prev

theorem divX1Aux_succ (a k : Nat) :
    divX1Aux a (k + 1) =
      if xor (a.testBit k) (if k = 0 then false else (divX1Aux a k).testBit (k - 1))
      then divX1Aux a k ||| 2 ^ k else divX1Aux a k := rfl

theorem testBit_divX1Aux_ge (a : Nat) : ∀ n j, n ≤ j → (divX1Aux a n).testBit j = false
  | 0, j, _ => by simp [divX1Aux]
  | k + 1, j, hj => by
    rw [divX1Aux_succ]
    generalize (xor (a.testBit k) (if k = 0 then false else (divX1Aux a k).testBit (k - 1))) = bit
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact testBit_divX1Aux_ge a k j (by omega)
    · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow,
        testBit_divX1Aux_ge a k j (by omega)]
      simp [show k ≠ j by omega]

theorem testBit_divX1Aux_lt (a : Nat) :
    ∀ k j, j < k → (divX1Aux a (k + 1)).testBit j = (divX1Aux a k).testBit j := by
  intro k j hj
  rw [divX1Aux_succ]
  generalize (xor (a.testBit k) (if k = 0 then false else (divX1Aux a k).testBit (k - 1))) = bit
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow]
    simp [show k ≠ j by omega]

theorem testBit_divX1Aux_stable (a : Nat) :
    ∀ n m j, n ≤ m → j < n → (divX1Aux a m).testBit j = (divX1Aux a n).testBit j := by
  intro n m j hnm hj
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m n with hlt | hge
    · obtain rfl : m + 1 = n := by omega
      rfl
    · rw [testBit_divX1Aux_lt a m j (by omega), ih hge]

theorem testBit_divX1Aux_eq (a : Nat) :
    ∀ n k, k < n →
      (divX1Aux a n).testBit k = xorSum (k + 1) (fun i => a.testBit i) := by
  intro n k hk
  induction k with
  | zero =>
    rw [testBit_divX1Aux_stable a 1 n 0 (by omega) (by omega), divX1Aux_succ]
    simp only [xorSum, Bool.false_xor, ↓reduceIte, Bool.xor_false]
    cases a.testBit 0 <;> simp [divX1Aux]
  | succ k ih =>
    rw [testBit_divX1Aux_stable a (k + 2) n (k + 1) (by omega) (by omega)]
    have hprev : (divX1Aux a (k + 1)).testBit k = xorSum (k + 1) (fun i => a.testBit i) := by
      rw [← testBit_divX1Aux_stable a (k + 1) n k (by omega) (by omega)]
      exact ih (by omega)
    have hstep : (divX1Aux a (k + 2)).testBit (k + 1) =
        xor (a.testBit (k + 1)) ((divX1Aux a (k + 1)).testBit k) := by
      rw [divX1Aux_succ]
      simp only [show k + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
      generalize xor (a.testBit (k + 1)) ((divX1Aux a (k + 1)).testBit k) = bit
      cases bit
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact testBit_divX1Aux_ge a (k + 1) (k + 1) (Nat.le_refl _)
      · simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_two_pow, decide_true, Bool.or_true]
    rw [hstep, hprev]
    show xor (a.testBit (k + 1)) (xorSum (k + 1) (fun i => a.testBit i)) =
      xor (xorSum (k + 1) (fun i => a.testBit i)) (a.testBit (k + 1))
    cases a.testBit (k + 1) <;> cases xorSum (k + 1) (fun i => a.testBit i) <;> rfl

theorem eval1_eq_xorSum (a : Nat) :
    ∀ n, a < 2 ^ n → eval1 a = xorSum n (fun i => a.testBit i) := by
  intro n
  induction n generalizing a with
  | zero =>
    intro h; obtain rfl : a = 0 := by omega
    simp [eval1_zero, xorSum]
  | succ n ih =>
    intro h
    rw [xorSum_succ_shift n (fun i => a.testBit i)]
    by_cases ha : a = 0
    · subst ha
      rw [eval1_zero, Nat.zero_testBit, Bool.false_xor]
      rw [xorSum_congr n _ (fun _ => false) (fun i _ => by simp), xorSum_false]
    · rw [eval1_step ha, ← Nat.testBit_zero]
      have hdiv : a / 2 < 2 ^ n := by rw [Nat.pow_succ] at h; omega
      rw [ih (a / 2) hdiv]
      congr 1
      apply xorSum_congr n
      intro i _
      exact (Nat.testBit_succ a i).symm

theorem pmul_three (q : Nat) : pmul 3 q = q ^^^ (q <<< 1) := by
  rw [pmul_step (by omega), show (3 : Nat) % 2 = 1 by decide, show (3 : Nat) / 2 = 1 by decide,
    pmul_one_left]
  simp

/-- If `eval1 a = false`, then `a = pmul 3 q` for `q = divX1Aux a (Nat.log2 a)` with `q < a`
when `a > 0`. -/
theorem div_by_x_plus_one {a : Nat} (ha : 0 < a) (hev : eval1 a = false) :
    ∃ q, q < a ∧ pmul 3 q = a := by
  let d := Nat.log2 a
  let q := divX1Aux a d
  refine ⟨q, ?_, ?_⟩
  · have hqlt : q < 2 ^ d := by
      have hge : ∀ j, d ≤ j → q.testBit j = false := testBit_divX1Aux_ge a d
      refine Nat.lt_of_not_ge fun hle => ?_
      have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hqpos : q ≠ 0 := by omega
      have hlog : d ≤ Nat.log2 q := (Nat.le_log2 hqpos).mpr hle
      have h1 : q.testBit (Nat.log2 q) = true := Nat.testBit_log2 hqpos
      rw [hge (Nat.log2 q) hlog] at h1
      exact Bool.noConfusion h1
    have ha_ge : 2 ^ d ≤ a := Nat.log2_self_le (by omega)
    omega
  · rw [pmul_three]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
    rcases Nat.lt_or_ge k d with hlt | hge
    · cases k with
      | zero =>
        rw [testBit_divX1Aux_eq a d 0 hlt]
        simp [xorSum]
      | succ k =>
        have h1 : k + 1 ≥ 1 := by omega
        rw [testBit_divX1Aux_eq a d (k + 1) hlt]
        simp only [h1, decide_true, Bool.true_and, Nat.add_sub_cancel]
        rw [testBit_divX1Aux_eq a d k (by omega)]
        show xor (xor (xorSum (k + 1) (fun i => a.testBit i)) (a.testBit (k + 1)))
          (xorSum (k + 1) (fun i => a.testBit i)) = a.testBit (k + 1)
        generalize xorSum (k + 1) (fun i => a.testBit i) = s
        cases s <;> cases a.testBit (k + 1) <;> rfl
    · rw [testBit_divX1Aux_ge a d k hge, Bool.false_xor]
      rcases Nat.lt_or_ge d k with hgt | heq
      · have hge1 : d ≤ k - 1 := by omega
        have ha0 : a.testBit k = false := by
          apply Nat.testBit_lt_two_pow
          have h1 : a < 2 ^ (d + 1) := Nat.lt_log2_self
          have h2 : 2 ^ (d + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have h1 : k ≥ 1 := by omega
        simp only [h1, decide_true, Bool.true_and, ha0]
        exact testBit_divX1Aux_ge a d (k - 1) hge1
      · obtain rfl : k = d := by omega
        have halog : a.testBit d = true := Nat.testBit_log2 (by omega)
        have hlt_a : a < 2 ^ (d + 1) := Nat.lt_log2_self
        have hev_sum : false = xor (xorSum d (fun i => a.testBit i)) (a.testBit d) := by
          have e := eval1_eq_xorSum a (d + 1) hlt_a
          rw [hev] at e
          exact e
        rw [halog] at hev_sum
        have hd_pos : 0 < d := by
          cases hd : d with
          | zero =>
            rw [hd] at hev_sum
            simp [xorSum] at hev_sum
          | succ _ => omega
        have hsum_d : xorSum d (fun i => a.testBit i) = true := by
          cases hs : xorSum d (fun i => a.testBit i)
          · rw [hs] at hev_sum; exact Bool.noConfusion hev_sum
          · rfl
        have h1 : d ≥ 1 := by omega
        simp only [h1, decide_true, Bool.true_and]
        rw [testBit_divX1Aux_eq a d (d - 1) (by omega), show d - 1 + 1 = d by omega, hsum_d, halog]

theorem pmul_triple_scale (c x y z : Nat) :
    pmul (pmul c x) (pmul (pmul c y) (pmul c z)) = pmul (pmul c (pmul c c)) (pmul x (pmul y z)) := by
  have h2 : ∀ a b, pmul (pmul c a) (pmul c b) = pmul (pmul c c) (pmul a b) := by
    intro a b
    rw [pmul_assoc c a (pmul c b), ← pmul_assoc a c b, pmul_comm a c, pmul_assoc c a b,
      ← pmul_assoc c c (pmul a b)]
  rw [h2 y z, pmul_assoc c x _, ← pmul_assoc x (pmul c c) _, pmul_comm x (pmul c c),
    pmul_assoc (pmul c c) x _, ← pmul_assoc c (pmul c c) _]

/-- The homogeneous cubic `Fhom U V = x^2 U^3 + x^3 U^2 V + (x + 1) U V^2 + x V^3` in `F_2[x]`. -/
def Fhom (U V : Nat) : Nat :=
  (pmul U (pmul U U) <<< 2) ^^^ (pmul (pmul U U) V <<< 3) ^^^
    pmul 3 (pmul U (pmul V V)) ^^^ (pmul V (pmul V V) <<< 1)

theorem Fhom_scale (c U V : Nat) :
    Fhom (pmul c U) (pmul c V) = pmul (pmul c (pmul c c)) (Fhom U V) := by
  unfold Fhom
  simp only [pmul_xor_right, pmul_shiftLeft_right]
  have h1 := pmul_triple_scale c U U U
  have h2 : pmul (pmul (pmul c U) (pmul c U)) (pmul c V) =
      pmul (pmul c (pmul c c)) (pmul (pmul U U) V) := by
    rw [pmul_assoc (pmul c U) (pmul c U) (pmul c V), pmul_triple_scale c U U V, pmul_assoc U U V]
  have h3 : pmul 3 (pmul (pmul c U) (pmul (pmul c V) (pmul c V))) =
      pmul (pmul c (pmul c c)) (pmul 3 (pmul U (pmul V V))) := by
    rw [pmul_triple_scale c U V V, ← pmul_assoc 3 _ _, pmul_comm 3 (pmul c (pmul c c)),
      pmul_assoc (pmul c (pmul c c)) 3 _]
  have h4 := pmul_triple_scale c V V V
  rw [h1, h2, h3, h4]

theorem eval1_three : eval1 3 = false := by
  rw [eval1_step (by omega), show (3 : Nat) % 2 = 1 by decide, show (3 : Nat) / 2 = 1 by decide,
    eval1_step (by omega), show (1 : Nat) % 2 = 1 by decide, show (1 : Nat) / 2 = 0 by decide,
    eval1_zero]
  rfl

theorem pmul_three_cube_ne_zero : pmul 3 (pmul 3 3) ≠ 0 := by
  rw [pmul_three, pmul_three]
  decide

/-- **Three-line infinite descent for `Fhom`:** `Fhom U V = 0` forces `V = 0` (no nonzero
rational root of `F(x, y) = 0` over `F_2(x)`). -/
theorem Fhom_eq_zero : ∀ V U, Fhom U V = 0 → V = 0 := by
  intro V
  induction V using Nat.strongRecOn with
  | ind V ih =>
    intro U hF
    by_cases hV : V = 0
    · exact hV
    · have hev : eval1 (Fhom U V) = false := by rw [hF, eval1_zero]
      unfold Fhom at hev
      simp only [eval1_xor, eval1_shiftLeft, eval1_pmul] at hev
      rw [eval1_three] at hev
      have hUV : eval1 U = false ∧ eval1 V = false := by
        cases h1 : eval1 U <;> cases h2 : eval1 V <;> simp [h1, h2] at hev ⊢
      have hU_ne : U ≠ 0 := by
        intro hU0; subst hU0
        unfold Fhom at hF
        simp only [pmul_zero_left, pmul_zero_right, Nat.zero_shiftLeft, Nat.zero_xor,
          Nat.xor_zero] at hF
        have hV3 : pmul V (pmul V V) = 0 := by
          have : pmul V (pmul V V) * 2 ^ 1 = 0 := by rw [← Nat.shiftLeft_eq]; exact hF
          omega
        rcases pmul_eq_zero hV3 with h0 | h0
        · exact hV h0
        · rcases pmul_eq_zero h0 with h0' | h0' <;> exact hV h0'
      obtain ⟨U1, _, hU1⟩ := div_by_x_plus_one (by omega) hUV.1
      obtain ⟨V1, hV1_lt, hV1⟩ := div_by_x_plus_one (by omega) hUV.2
      rw [← hU1, ← hV1, Fhom_scale] at hF
      rcases pmul_eq_zero hF with h0 | hF1
      · exact absurd h0 pmul_three_cube_ne_zero
      · have hV1_zero := ih V1 hV1_lt U1 hF1
        rw [hV1_zero, pmul_zero_right] at hV1
        exact absurd hV1.symm hV

/-! #### Linear `F_2[x]` 2-step maps: `1 + x^2 + x^4` (immortal) vs `1 + x + x^4` (mortal with unbounded excess) -/

/-- The 2-step linear map for the inseparable polynomial `p(x) = 1 + x^2 + x^4` (code `21`). -/
def linEvenStep (w : Nat) : Nat := pmul 21 (w >>> 2)

/-- The 2-step linear map for the generic polynomial `p(x) = 1 + x + x^4` (code `19`). -/
def linGenStep (w : Nat) : Nat := pmul 19 (w >>> 2)

theorem pmul_21 (z : Nat) : pmul 21 z = z ^^^ (z <<< 2) ^^^ (z <<< 4) := by
  have h21 : (21 : Nat) = 1 ^^^ (1 <<< 2) ^^^ (1 <<< 4) := by decide
  rw [h21, pmul_xor_left, pmul_xor_left, pmul_shiftLeft_left, pmul_shiftLeft_left, pmul_one_left]

theorem pmul_19 (z : Nat) : pmul 19 z = z ^^^ (z <<< 1) ^^^ (z <<< 4) := by
  have h19 : (19 : Nat) = 1 ^^^ (1 <<< 1) ^^^ (1 <<< 4) := by decide
  rw [h19, pmul_xor_left, pmul_xor_left, pmul_shiftLeft_left, pmul_shiftLeft_left, pmul_one_left]

/-- **Immortality of the even linear map `1 + x^2 + x^4`:** every start with all odd-indexed
bits zero stays in `{0, 1} mod 4` forever, and `w = 4` stays `≥ 4` (growing) forever. -/
theorem linEven_preserves_odd_zero {w : Nat} (h : ∀ j, w.testBit (2 * j + 1) = false) :
    ∀ j, (linEvenStep w).testBit (2 * j + 1) = false := by
  intro j
  unfold linEvenStep
  rw [pmul_21, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, show 2 + (2 * j + 1) = 2 * (j + 1) + 1 by omega, h (j + 1)]
  have h2 : (decide (2 * j + 1 ≥ 2) && (w >>> 2).testBit (2 * j + 1 - 2)) = false := by
    by_cases hc : 2 ≤ 2 * j + 1
    · rw [Nat.testBit_shiftRight, show 2 + (2 * j + 1 - 2) = 2 * j + 1 by omega, h j]
      simp
    · simp [hc]
  have h4 : (decide (2 * j + 1 ≥ 4) && (w >>> 2).testBit (2 * j + 1 - 4)) = false := by
    by_cases hc : 4 ≤ 2 * j + 1
    · rw [Nat.testBit_shiftRight, show 2 + (2 * j + 1 - 4) = 2 * (j - 1) + 1 by omega, h (j - 1)]
      simp
    · simp [hc]
  rw [h2, h4]; rfl

theorem pmul_ge_four_of_pos {p z : Nat} (hp : 16 ≤ p) (hz : 0 < z) : 4 ≤ pmul p z := by
  have hne : pmul p z ≠ 0 := fun h0 => by
    rcases pmul_eq_zero h0 with h1 | h2 <;> omega
  have hlog : 4 ≤ Nat.log2 p := (Nat.le_log2 (by omega)).mpr (by omega)
  have hbit : (pmul p z).testBit (Nat.log2 p + Nat.log2 z) = true := by
    rw [testBit_pmul, xorSum_single (Nat.log2 p + Nat.log2 z + 1) (Nat.log2 p) _ (by omega)]
    · rw [show Nat.log2 p + Nat.log2 z - Nat.log2 p = Nat.log2 z by omega,
        Nat.testBit_log2 (by omega), Nat.testBit_log2 (by omega)]
      rfl
    · intro i hi hne'
      rcases Nat.lt_or_ge i (Nat.log2 p) with hlt | hge
      · have hz0 : z.testBit (Nat.log2 p + Nat.log2 z - i) = false := by
          apply Nat.testBit_lt_two_pow
          have h1 : z < 2 ^ (Nat.log2 z + 1) := Nat.lt_log2_self
          have h2 : 2 ^ (Nat.log2 z + 1) ≤ 2 ^ (Nat.log2 p + Nat.log2 z - i) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hz0]
      · have hp0 : p.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have h1 : p < 2 ^ (Nat.log2 p + 1) := Nat.lt_log2_self
          have h2 : 2 ^ (Nat.log2 p + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hp0]
  refine Nat.le_of_not_lt fun hlt => ?_
  have hlt2 : pmul p z < 2 ^ (Nat.log2 p + Nat.log2 z) := by
    have hpow : 16 ≤ 2 ^ (Nat.log2 p + Nat.log2 z) := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 4 ≤ Nat.log2 p + Nat.log2 z by omega)
      exact this
    omega
  rw [Nat.testBit_lt_two_pow hlt2] at hbit
  exact Bool.noConfusion hbit

theorem linEven_immortal :
    ∀ n, IntegerForm.iter linEvenStep n 4 % 4 < 2 ∧ 4 ≤ IntegerForm.iter linEvenStep n 4 := by
  have hall : ∀ n, (∀ j, (IntegerForm.iter linEvenStep n 4).testBit (2 * j + 1) = false) ∧
      4 ≤ IntegerForm.iter linEvenStep n 4 := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun j => ?_, by show 4 ≤ 4; omega⟩
      show (4 : Nat).testBit (2 * j + 1) = false
      cases j with
      | zero => decide
      | succ j =>
        apply Nat.testBit_lt_two_pow
        have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 3 ≤ 2 * (j + 1) + 1 by omega)
        omega
    | succ n ih =>
      refine ⟨linEven_preserves_odd_zero ih.1, ?_⟩
      show 4 ≤ pmul 21 (IntegerForm.iter linEvenStep n 4 >>> 2)
      have hpos : 0 < IntegerForm.iter linEvenStep n 4 >>> 2 := by
        rw [Nat.shiftRight_eq_div_pow]; omega
      exact pmul_ge_four_of_pos (by omega) hpos
  intro n
  refine ⟨?_, (hall n).2⟩
  have hb1 : (IntegerForm.iter linEvenStep n 4).testBit 1 = false := (hall n).1 0
  rw [Nat.testBit_succ, Nat.testBit_zero] at hb1
  have hmod : IntegerForm.iter linEvenStep n 4 / 2 % 2 = 0 := by
    by_cases h1 : IntegerForm.iter linEvenStep n 4 / 2 % 2 = 1
    · simp [h1] at hb1
    · omega
  omega

/-- Linearity of `linGenStep` under XOR. -/
theorem linGenStep_xor (a b : Nat) :
    linGenStep (a ^^^ b) = linGenStep a ^^^ linGenStep b := by
  unfold linGenStep
  have hshr : (a ^^^ b) >>> 2 = (a >>> 2) ^^^ (b >>> 2) := by
    apply Nat.eq_of_testBit_eq; intro k
    simp [Nat.testBit_xor, Nat.testBit_shiftRight]
  rw [hshr, pmul_xor_right]

theorem iter_linGenStep_xor : ∀ n a b,
    IntegerForm.iter linGenStep n (a ^^^ b) =
      IntegerForm.iter linGenStep n a ^^^ IntegerForm.iter linGenStep n b
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show linGenStep (IntegerForm.iter linGenStep n (a ^^^ b)) =
      linGenStep (IntegerForm.iter linGenStep n a) ^^^ linGenStep (IntegerForm.iter linGenStep n b)
    rw [iter_linGenStep_xor n a b, linGenStep_xor]

/-- **Unbounded excess for `p(x) = 1 + x + x^4` (no linear deadline):** for every `m ≥ 2`,
there exists a non-constant polynomial `4 ≤ w < 2 ^ (2 * m)` surviving at least `2 * m - 2`
steps (excess `≥ m - 2 → ∞`). -/
theorem linGen_unbounded_excess {m : Nat} (hm : 2 ≤ m) :
    ∃ w, 4 ≤ w ∧ w < 2 ^ (2 * m) ∧
      ∀ n, n < 2 * m - 2 → IntegerForm.iter linGenStep n w % 4 < 2 := by
  let g : Nat → Nat := fun u =>
    code (fun i => (IntegerForm.iter linGenStep (i + 1) (4 * u)).testBit 1) (2 * m - 3)
  have hlt_pow : 2 ^ (2 * m - 3) < 2 ^ (2 * m - 2) := by
    rw [show 2 * m - 2 = (2 * m - 3) + 1 by omega, Nat.pow_succ]
    have hp : 1 ≤ 2 ^ (2 * m - 3) := Nat.one_le_two_pow
    omega
  have hex : ∃ u₁ u₂, u₁ < 2 ^ (2 * m - 2) ∧ u₂ < 2 ^ (2 * m - 2) ∧ u₁ ≠ u₂ ∧ g u₁ = g u₂ := by
    refine Classical.byContradiction fun hno => ?_
    have hle := pigeonhole (2 ^ (2 * m - 3)) (2 ^ (2 * m - 2)) g
      (fun u _ => code_lt _ _)
      (fun u₁ u₂ h1 h2 heq => Classical.byContradiction fun hne => hno ⟨u₁, u₂, h1, h2, hne, heq⟩)
    omega
  obtain ⟨u₁, u₂, hu1, hu2, hne, hgeq⟩ := hex
  let u := u₁ ^^^ u₂
  have hu_pos : 0 < u := by
    refine Nat.pos_of_ne_zero fun h0 => hne ?_
    apply Nat.eq_of_testBit_eq; intro k
    have := congrArg (fun x => x.testBit k) h0
    rw [Nat.testBit_xor, Nat.zero_testBit] at this
    cases h1 : u₁.testBit k <;> cases h2 : u₂.testBit k <;> simp [h1, h2] at this ⊢
  have hu_lt : u < 2 ^ (2 * m - 2) := Nat.xor_lt_two_pow hu1 hu2
  refine ⟨4 * u, by omega, ?_, fun n hn => ?_⟩
  · have hpow : 2 ^ (2 * m) = 4 * 2 ^ (2 * m - 2) := by
      have h2m : 2 * m = (2 * m - 2) + 2 := by omega
      conv => lhs; rw [h2m]
      rw [Nat.pow_succ, Nat.pow_succ]
      omega
    omega
  · have hb1 : (IntegerForm.iter linGenStep n (4 * u)).testBit 1 = false := by
      cases n with
      | zero =>
        show (4 * u).testBit 1 = false
        rw [Nat.testBit_succ, Nat.testBit_zero]
        have : 4 * u / 2 % 2 = 0 := by omega
        rw [this]; rfl
      | succ i =>
        have h4 : 4 * u = (4 * u₁) ^^^ (4 * u₂) := by
          have hsh : ∀ x, 4 * x = x <<< 2 := fun x => by rw [Nat.shiftLeft_eq]; omega
          rw [hsh u, hsh u₁, hsh u₂]
          apply Nat.eq_of_testBit_eq; intro k
          simp [u, Nat.testBit_shiftLeft, Nat.testBit_xor]
          cases decide (k ≥ 2) <;> rfl
        rw [h4, iter_linGenStep_xor, Nat.testBit_xor]
        have heq := code_inj _ _ (2 * m - 3) hgeq i (by omega)
        rw [heq]; cases (IntegerForm.iter linGenStep (i + 1) (4 * u₂)).testBit 1 <;> rfl
    rw [Nat.testBit_succ, Nat.testBit_zero] at hb1
    have hmod : IntegerForm.iter linGenStep n (4 * u) / 2 % 2 = 0 := by
      by_cases h1 : IntegerForm.iter linGenStep n (4 * u) / 2 % 2 = 1
      · simp [h1] at hb1
      · omega
    omega

/-! #### Elementary mortality proof for `p(x) = 1 + x + x^4` -/

/-- Evaluate `F(x, y) = x^2 y^3 + x^3 y^2 + (x + 1) y + x` at a polynomial `y ∈ F_2[x]`. -/
def evalF (y : Nat) : Nat :=
  (pmul y (pmul y y) <<< 2) ^^^ (pmul y y <<< 3) ^^^ pmul 3 y ^^^ 2

/-- Truncated formal power-series root `tau M ∈ F_2[x]` satisfying `evalF (tau M) ≡ 0 (mod x^M)`. -/
def tau : Nat → Nat
  | 0 => 0
  | M + 1 =>
    let t := tau M
    (2 ^^^ (t <<< 1) ^^^ (pmul t (pmul t t) <<< 2) ^^^ (pmul t t <<< 3)) % 2 ^ (M + 1)

theorem tau_succ (M : Nat) :
    tau (M + 1) =
      (2 ^^^ (tau M <<< 1) ^^^ (pmul (tau M) (pmul (tau M) (tau M)) <<< 2) ^^^
        (pmul (tau M) (tau M) <<< 3)) % 2 ^ (M + 1) := rfl

theorem xor_mod_two_pow (a b M : Nat) :
    (a ^^^ b) % 2 ^ M = ((a % 2 ^ M) ^^^ (b % 2 ^ M)) % 2 ^ M := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hk : k < M <;> simp [hk]

theorem shiftLeft_mod_two_pow (a s M : Nat) :
    (a <<< s) % 2 ^ M = ((a % 2 ^ M) <<< s) % 2 ^ M := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft]
  by_cases hk : k < M <;> by_cases hs : s ≤ k
  · simp [hk, hs, Nat.testBit_mod_two_pow, show k - s < M by omega]
  · simp [hk, hs]
  · simp [hk]
  · simp [hk]

theorem shiftLeft_mod_two_pow_succ (a M : Nat) :
    (a <<< 1) % 2 ^ (M + 1) = ((a % 2 ^ M) <<< 1) % 2 ^ (M + 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft]
  by_cases hk : k < M + 1 <;> by_cases h1 : 1 ≤ k
  · simp [hk, h1, Nat.testBit_mod_two_pow, show k - 1 < M by omega]
  · simp [hk, h1]
  · simp [hk]
  · simp [hk]

theorem evalF_mod_congr {y₁ y₂ M : Nat} (h : y₁ % 2 ^ M = y₂ % 2 ^ M) :
    evalF y₁ % 2 ^ M = evalF y₂ % 2 ^ M := by
  unfold evalF
  have h2 : pmul y₁ y₁ % 2 ^ M = pmul y₂ y₂ % 2 ^ M := by
    rw [pmul_mod_two_pow, h, ← pmul_mod_two_pow]
  have h3 : pmul y₁ (pmul y₁ y₁) % 2 ^ M = pmul y₂ (pmul y₂ y₂) % 2 ^ M := by
    rw [pmul_mod_two_pow, h, h2, ← pmul_mod_two_pow]
  have h3y : pmul 3 y₁ % 2 ^ M = pmul 3 y₂ % 2 ^ M := by
    rw [pmul_mod_two_pow, h, ← pmul_mod_two_pow]
  rw [xor_mod_two_pow, xor_mod_two_pow (a := (pmul y₁ (pmul y₁ y₁) <<< 2) ^^^ (pmul y₁ y₁ <<< 3)),
    xor_mod_two_pow (a := pmul y₁ (pmul y₁ y₁) <<< 2),
    shiftLeft_mod_two_pow (pmul y₁ (pmul y₁ y₁)), shiftLeft_mod_two_pow (pmul y₁ y₁),
    h3, h2, h3y,
    ← shiftLeft_mod_two_pow (pmul y₂ (pmul y₂ y₂)), ← shiftLeft_mod_two_pow (pmul y₂ y₂),
    ← xor_mod_two_pow (a := pmul y₂ (pmul y₂ y₂) <<< 2),
    ← xor_mod_two_pow (a := (pmul y₂ (pmul y₂ y₂) <<< 2) ^^^ (pmul y₂ y₂ <<< 3)),
    ← xor_mod_two_pow]

theorem shiftLeft_xor (a b s : Nat) : (a ^^^ b) <<< s = (a <<< s) ^^^ (b <<< s) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft]
  cases decide (k ≥ s) <;> simp

theorem shiftLeft_shiftLeft (a s t : Nat) : (a <<< s) <<< t = a <<< (s + t) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]

theorem tau_lt : ∀ M, tau M < 2 ^ M
  | 0 => by simp [tau]
  | M + 1 => by
    rw [tau_succ]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem tau_even : ∀ M, tau M % 2 = 0
  | 0 => rfl
  | M + 1 => by
    rw [tau_succ]
    have hdiv : 2 ∣ 2 ^ (M + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    rw [Nat.mod_mod_of_dvd _ hdiv]
    have hbit : (2 ^^^ (tau M <<< 1) ^^^ (pmul (tau M) (pmul (tau M) (tau M)) <<< 2) ^^^
        (pmul (tau M) (tau M) <<< 3)).testBit 0 = false := by
      simp
    rw [Nat.testBit_zero] at hbit
    by_cases h : (2 ^^^ (tau M <<< 1) ^^^ (pmul (tau M) (pmul (tau M) (tau M)) <<< 2) ^^^
        (pmul (tau M) (tau M) <<< 3)) % 2 = 1
    · simp [h] at hbit
    · omega

theorem tau_stable_and_root : ∀ M,
    tau (M + 1) % 2 ^ M = tau M % 2 ^ M ∧ evalF (tau M) % 2 ^ M = 0 := by
  intro M
  induction M with
  | zero => simp [tau, Nat.mod_one]
  | succ M ih =>
    have hstab : tau (M + 1) % 2 ^ M = tau M % 2 ^ M := ih.1
    have hroot : evalF (tau (M + 1)) % 2 ^ (M + 1) = 0 := by
      have hbody : ∀ t, evalF t = t ^^^ (2 ^^^ (t <<< 1) ^^^ (pmul t (pmul t t) <<< 2) ^^^ (pmul t t <<< 3)) := by
        intro t; unfold evalF; rw [pmul_three]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_xor]
        generalize (pmul t (pmul t t) <<< 2).testBit k = a
        generalize (pmul t t <<< 3).testBit k = b
        generalize t.testBit k = c
        generalize (t <<< 1).testBit k = d
        generalize (2 : Nat).testBit k = e
        cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
      rw [hbody (tau (M + 1))]
      have h1 : (tau (M + 1) <<< 1) % 2 ^ (M + 1) = (tau M <<< 1) % 2 ^ (M + 1) := by
        rw [shiftLeft_mod_two_pow_succ, hstab, ← shiftLeft_mod_two_pow_succ]
      have h2_mul : pmul (tau (M + 1)) (tau (M + 1)) % 2 ^ M = pmul (tau M) (tau M) % 2 ^ M := by
        rw [pmul_mod_two_pow, hstab, ← pmul_mod_two_pow]
      have h3_mul : pmul (tau (M + 1)) (pmul (tau (M + 1)) (tau (M + 1))) % 2 ^ M =
          pmul (tau M) (pmul (tau M) (tau M)) % 2 ^ M := by
        rw [pmul_mod_two_pow, hstab, h2_mul, ← pmul_mod_two_pow]
      have hsh_ge1 : ∀ a b s, 1 ≤ s → a % 2 ^ M = b % 2 ^ M →
          (a <<< s) % 2 ^ (M + 1) = (b <<< s) % 2 ^ (M + 1) := by
        intro a b s hs hab
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
          Nat.testBit_shiftLeft]
        by_cases hk : k < M + 1 <;> by_cases hsk : s ≤ k
        · simp only [hk, hsk, decide_true, Bool.true_and]
          have := congrArg (fun x => x.testBit (k - s)) hab
          simp only [Nat.testBit_mod_two_pow, show k - s < M by omega, decide_true,
            Bool.true_and] at this
          exact this
        · simp [hk, hsk]
        · simp [hk]
        · simp [hk]
      have h2 : (pmul (tau (M + 1)) (tau (M + 1)) <<< 3) % 2 ^ (M + 1) =
          (pmul (tau M) (tau M) <<< 3) % 2 ^ (M + 1) := hsh_ge1 _ _ 3 (by omega) h2_mul
      have h3 : (pmul (tau (M + 1)) (pmul (tau (M + 1)) (tau (M + 1))) <<< 2) % 2 ^ (M + 1) =
          (pmul (tau M) (pmul (tau M) (tau M)) <<< 2) % 2 ^ (M + 1) := hsh_ge1 _ _ 2 (by omega) h3_mul
      have hrhs : (2 ^^^ (tau (M + 1) <<< 1) ^^^
          (pmul (tau (M + 1)) (pmul (tau (M + 1)) (tau (M + 1))) <<< 2) ^^^
          (pmul (tau (M + 1)) (tau (M + 1)) <<< 3)) % 2 ^ (M + 1) = tau (M + 1) % 2 ^ (M + 1) := by
        rw [xor_mod_two_pow, xor_mod_two_pow (a := 2 ^^^ (tau (M + 1) <<< 1)),
          xor_mod_two_pow (a := 2), h1, h3, h2,
          ← xor_mod_two_pow (a := 2), ← xor_mod_two_pow (a := 2 ^^^ (tau M <<< 1)),
          ← xor_mod_two_pow, ← tau_succ, Nat.mod_eq_of_lt (tau_lt (M + 1))]
      rw [xor_mod_two_pow, hrhs, Nat.xor_self, Nat.zero_mod]
    refine ⟨?_, hroot⟩
    rw [tau_succ (M + 1)]
    have hdiv : 2 ^ (M + 1) ∣ 2 ^ (M + 2) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ 2
    rw [Nat.mod_mod_of_dvd _ hdiv]
    let rhs := 2 ^^^ (tau (M + 1) <<< 1) ^^^ (pmul (tau (M + 1)) (pmul (tau (M + 1)) (tau (M + 1))) <<< 2) ^^^
      (pmul (tau (M + 1)) (tau (M + 1)) <<< 3)
    have hbody : evalF (tau (M + 1)) = tau (M + 1) ^^^ rhs := by
      dsimp only [rhs]; unfold evalF; rw [pmul_three]
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_xor]
      generalize (pmul (tau (M + 1)) (pmul (tau (M + 1)) (tau (M + 1))) <<< 2).testBit k = a
      generalize (pmul (tau (M + 1)) (tau (M + 1)) <<< 3).testBit k = b
      generalize (tau (M + 1)).testBit k = c
      generalize (tau (M + 1) <<< 1).testBit k = d
      generalize (2 : Nat).testBit k = e
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl
    rw [hbody] at hroot
    change rhs % 2 ^ (M + 1) = tau (M + 1) % 2 ^ (M + 1)
    apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun x => x.testBit k) hroot
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.zero_testBit] at hk ⊢
    by_cases hlt : k < M + 1
    · simp only [hlt, decide_true, Bool.true_and] at hk ⊢
      cases h1 : (tau (M + 1)).testBit k <;> cases h2 : rhs.testBit k <;> simp [h1, h2] at hk ⊢
    · simp [hlt]

theorem evalF_tau (M : Nat) : evalF (tau M) % 2 ^ M = 0 := (tau_stable_and_root M).2

theorem eq_zero_of_all_mod_two_pow {a : Nat} (h : ∀ M, a % 2 ^ M = 0) : a = 0 := by
  have ha : a < 2 ^ (a + 1) := by
    have := Nat.lt_two_pow_self (n := a)
    rw [Nat.pow_succ]; omega
  have := h (a + 1)
  rwa [Nat.mod_eq_of_lt ha] at this

theorem lin_vanish_tau {A B : Nat} (h : ∀ M, (pmul A (tau M) ^^^ B) % 2 ^ M = 0) :
    A = 0 ∧ B = 0 := by
  have hFhom : Fhom B A = 0 := by
    apply eq_zero_of_all_mod_two_pow
    intro M
    have hAB : pmul A (tau M) % 2 ^ M = B % 2 ^ M := by
      apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun x => x.testBit k) (h M)
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.zero_testBit] at hk ⊢
      by_cases hlt : k < M
      · simp only [hlt, decide_true, Bool.true_and] at hk ⊢
        cases h1 : (pmul A (tau M)).testBit k <;> cases h2 : B.testBit k <;> simp [h1, h2] at hk ⊢
      · simp [hlt]
    -- Multiply evalF (tau M) by A^3: pmul A^3 (evalF (tau M)) = Fhom (pmul A (tau M)) A!
    have hscale : pmul (pmul A (pmul A A)) (evalF (tau M)) = Fhom (pmul A (tau M)) A := by
      unfold evalF Fhom
      simp only [pmul_xor_right, pmul_shiftLeft_right]
      have t1 : pmul (pmul A (pmul A A)) (pmul (tau M) (pmul (tau M) (tau M))) =
          pmul (pmul A (tau M)) (pmul (pmul A (tau M)) (pmul A (tau M))) :=
        (pmul_triple_scale A (tau M) (tau M) (tau M)).symm
      have t2 : pmul (pmul A (pmul A A)) (pmul (tau M) (tau M)) =
          pmul (pmul (pmul A (tau M)) (pmul A (tau M))) A := by
        rw [pmul_assoc (pmul A (tau M)) (pmul A (tau M)) A]
        have := pmul_triple_scale A (tau M) (tau M) 1
        rw [pmul_one_right, pmul_one_right] at this
        exact this.symm
      have t3 : pmul (pmul A (pmul A A)) (pmul 3 (tau M)) =
          pmul 3 (pmul (pmul A (tau M)) (pmul A A)) := by
        rw [← pmul_assoc _ 3 _, pmul_comm (pmul A (pmul A A)) 3, pmul_assoc 3 _ _]
        congr 1
        have := pmul_triple_scale A (tau M) 1 1
        rw [pmul_one_right, pmul_one_right, pmul_one_right] at this
        exact this.symm
      have t4 : pmul (pmul A (pmul A A)) 2 = pmul A (pmul A A) <<< 1 := by
        rw [show (2 : Nat) = 1 <<< 1 by rfl, pmul_shiftLeft_right, pmul_one_right]
      rw [t1, t2, t3, t4]
    have h0 : Fhom (pmul A (tau M)) A % 2 ^ M = 0 := by
      rw [← hscale, pmul_mod_two_pow, evalF_tau M, pmul_zero_right, Nat.zero_mod]
    have hcongr : Fhom (pmul A (tau M)) A % 2 ^ M = Fhom B A % 2 ^ M := by
      unfold Fhom
      have hsq : pmul (pmul A (tau M)) (pmul A (tau M)) % 2 ^ M = pmul B B % 2 ^ M := by
        rw [pmul_mod_two_pow, hAB, ← pmul_mod_two_pow]
      have hcu : pmul (pmul A (tau M)) (pmul (pmul A (tau M)) (pmul A (tau M))) % 2 ^ M =
          pmul B (pmul B B) % 2 ^ M := by
        rw [pmul_mod_two_pow, hAB, hsq, ← pmul_mod_two_pow]
      have ht2 : pmul (pmul (pmul A (tau M)) (pmul A (tau M))) A % 2 ^ M =
          pmul (pmul B B) A % 2 ^ M := by
        rw [pmul_mod_two_pow, hsq, ← pmul_mod_two_pow]
      have ht3 : pmul 3 (pmul (pmul A (tau M)) (pmul A A)) % 2 ^ M =
          pmul 3 (pmul B (pmul A A)) % 2 ^ M := by
        rw [pmul_mod_two_pow, pmul_mod_two_pow (pmul A (tau M)), hAB, ← pmul_mod_two_pow B,
          ← pmul_mod_two_pow]
      rw [xor_mod_two_pow,
        xor_mod_two_pow (a := (pmul (pmul A (tau M)) (pmul (pmul A (tau M)) (pmul A (tau M))) <<< 2) ^^^ _),
        xor_mod_two_pow (a := pmul (pmul A (tau M)) (pmul (pmul A (tau M)) (pmul A (tau M))) <<< 2),
        shiftLeft_mod_two_pow (pmul (pmul A (tau M)) _), shiftLeft_mod_two_pow (pmul (pmul (pmul A (tau M)) _) A),
        hcu, ht2, ht3,
        ← shiftLeft_mod_two_pow (pmul B (pmul B B)), ← shiftLeft_mod_two_pow (pmul (pmul B B) A),
        ← xor_mod_two_pow (a := pmul B (pmul B B) <<< 2),
        ← xor_mod_two_pow (a := (pmul B (pmul B B) <<< 2) ^^^ (pmul (pmul B B) A <<< 3)),
        ← xor_mod_two_pow]
    rw [← hcongr, h0]
  have hA : A = 0 := Fhom_eq_zero A B hFhom
  refine ⟨hA, eq_zero_of_all_mod_two_pow fun M => ?_⟩
  have hM := h M
  rw [hA, pmul_zero_left, Nat.zero_xor] at hM
  exact hM

/-- Algebraic resultant identity reducing quadratic vanishing at `tau` to `lin_vanish_tau` and `Fhom`. -/
theorem quad_resultant_id (R0 R1 R2 y : Nat) :
    let A := (pmul R1 R1 <<< 2) ^^^ pmul R2 ((R0 <<< 2) ^^^ (R1 <<< 3) ^^^ pmul 3 R2)
    let B := (pmul R1 R0 <<< 2) ^^^ pmul R2 ((R0 <<< 3) ^^^ (R2 <<< 1))
    let Q := pmul (R2 <<< 2) y ^^^ (R1 <<< 2) ^^^ (R2 <<< 3)
    let G := pmul R2 (pmul y y) ^^^ pmul R1 y ^^^ R0
    pmul (pmul R2 R2) (evalF y) = pmul Q G ^^^ pmul A y ^^^ B := by
  dsimp only
  unfold evalF
  -- Verify by expanding both sides using ring axioms of `pmul`/`^^^`/`<<<`
  simp only [pmul_xor_left, pmul_xor_right, pmul_shiftLeft_left, pmul_shiftLeft_right,
    pmul_assoc]
  -- Cancel matching terms via XOR self-cancellation!
  -- Normalize every product by rewriting commutativity into canonical order
  have h2 : pmul R2 (pmul R2 2) = pmul R2 R2 <<< 1 := by
    rw [show (2 : Nat) = 1 <<< 1 by rfl, pmul_shiftLeft_right, pmul_shiftLeft_right,
      pmul_one_right]
  have h3 : pmul R2 (pmul R2 (pmul 3 y)) = pmul R2 (pmul 3 (pmul R2 y)) := by
    congr 1; rw [← pmul_assoc R2 3 y, pmul_comm R2 3, pmul_assoc 3 R2 y]
  have hr1 : pmul R2 (pmul y (pmul R1 y)) = pmul R1 (pmul R2 (pmul y y)) := by
    rw [← pmul_assoc y R1 y, pmul_comm y R1, pmul_assoc R1 y y, ← pmul_assoc R2 R1 _,
      pmul_comm R2 R1, pmul_assoc R1 R2 _]
  have hr2 : pmul R2 (pmul y R0) = pmul R2 (pmul R0 y) := by rw [pmul_comm y R0]
  have hr3 : pmul R1 (pmul R2 (pmul y y)) = pmul R2 (pmul R1 (pmul y y)) := by
    rw [← pmul_assoc R1 R2 _, pmul_comm R1 R2, pmul_assoc R2 R1 _]
  have hr6 : pmul R2 (pmul R2 (pmul y (pmul y y))) = pmul R2 (pmul y (pmul R2 (pmul y y))) := by
    congr 1; rw [← pmul_assoc R2 y _, pmul_comm R2 y, pmul_assoc y R2 _]
  rw [h2, h3, hr1, hr2, hr3, hr6]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_xor]
  generalize (pmul R2 (pmul y (pmul R2 (pmul y y))) <<< 2).testBit k = t1
  generalize (pmul R2 (pmul R2 (pmul y y)) <<< 3).testBit k = t2
  generalize (pmul R2 (pmul 3 (pmul R2 y))).testBit k = t3
  generalize (pmul R2 R2 <<< 1).testBit k = t4
  generalize (pmul R2 (pmul R1 (pmul y y)) <<< 2).testBit k = t5
  generalize (pmul R2 (pmul R0 y) <<< 2).testBit k = t6
  generalize (pmul R1 (pmul R1 y) <<< 2).testBit k = t7
  generalize (pmul R1 R0 <<< 2).testBit k = t8
  generalize (pmul R2 (pmul R1 y) <<< 3).testBit k = t9
  generalize (pmul R2 R0 <<< 3).testBit k = t10
  cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> cases t5 <;>
    cases t6 <;> cases t7 <;> cases t8 <;> cases t9 <;> cases t10 <;> rfl

/-- Miracle resultant identity: `Fhom (R1 + x R2) R2 = (R1 + x R2) * A + R2 * B`. -/
theorem miracle_resultant_id (R0 R1 R2 : Nat) :
    let A := (pmul R1 R1 <<< 2) ^^^ pmul R2 ((R0 <<< 2) ^^^ (R1 <<< 3) ^^^ pmul 3 R2)
    let B := (pmul R1 R0 <<< 2) ^^^ pmul R2 ((R0 <<< 3) ^^^ (R2 <<< 1))
    Fhom (R1 ^^^ (R2 <<< 1)) R2 = pmul (R1 ^^^ (R2 <<< 1)) A ^^^ pmul R2 B := by
  dsimp only
  unfold Fhom
  simp only [pmul_xor_left, pmul_xor_right, pmul_shiftLeft_left, pmul_shiftLeft_right, pmul_assoc]
  -- Normalize shift compositions and commutativity
  have hs : ∀ a s t, (a <<< s) <<< t = a <<< (s + t) := fun a s t => by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add, Nat.mul_assoc]
  have h12 : pmul R1 (pmul R2 R1) = pmul R1 (pmul R1 R2) := by rw [pmul_comm R2 R1]
  have h21 : pmul R2 (pmul R1 R1) = pmul R1 (pmul R1 R2) := by
    rw [← pmul_assoc R2 R1 R1, pmul_comm R2 R1, pmul_assoc R1 R2 R1, pmul_comm R2 R1]
  have h212 : pmul R2 (pmul R1 R2) = pmul R1 (pmul R2 R2) := by
    rw [← pmul_assoc R2 R1 R2, pmul_comm R2 R1, pmul_assoc R1 R2 R2]
  have h221 : pmul R2 (pmul R2 R1) = pmul R1 (pmul R2 R2) := by
    rw [pmul_comm R2 R1, ← pmul_assoc R2 R1 R2, pmul_comm R2 R1, pmul_assoc R1 R2 R2]
  have h122 : pmul R1 (pmul R2 (pmul 3 R2)) = pmul 3 (pmul R1 (pmul R2 R2)) := by
    rw [← pmul_assoc R2 3 R2, pmul_comm R2 3, pmul_assoc 3 R2 R2, ← pmul_assoc R1 3 _,
      pmul_comm R1 3, pmul_assoc 3 R1 _]
  have h223 : pmul R2 (pmul R2 (pmul 3 R2)) = pmul 3 (pmul R2 (pmul R2 R2)) := by
    rw [← pmul_assoc R2 3 R2, pmul_comm R2 3, pmul_assoc 3 R2 R2, ← pmul_assoc R2 3 _,
      pmul_comm R2 3, pmul_assoc 3 R2 _]
  have h120 : pmul R1 (pmul R2 R0) = pmul R2 (pmul R1 R0) := by
    rw [← pmul_assoc R1 R2 R0, pmul_comm R1 R2, pmul_assoc R2 R1 R0]
  have h3_exp : ∀ x, pmul 3 x = x ^^^ (x <<< 1) := pmul_three
  simp only [shiftLeft_xor, shiftLeft_shiftLeft, h12, h21, h212, h221, h122, h223, h120]
  rw [h3_exp (pmul R2 (pmul R2 R2))]
  simp only [shiftLeft_xor, shiftLeft_shiftLeft]
  have ha4a : (1 : Nat) + 1 + 2 = 4 := rfl
  have ha4d : (1 : Nat) + 2 = 3 := rfl
  have ha4e : (1 : Nat) + 1 = 2 := rfl
  have ha4f : (1 : Nat) + 1 + 1 + 2 = 5 := rfl
  simp only [ha4f, ha4a, ha4d, ha4e]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_xor]
  generalize (pmul R1 (pmul R1 R1) <<< 2).testBit k = a1
  generalize (pmul R1 (pmul R1 R2) <<< 3).testBit k = a2
  generalize (pmul R1 (pmul R2 R2) <<< 4).testBit k = a3
  generalize (pmul R2 (pmul R2 R2) <<< 5).testBit k = a4
  generalize (pmul 3 (pmul R1 (pmul R2 R2))).testBit k = a5
  generalize (pmul R2 (pmul R2 R2) <<< 1).testBit k = a6
  generalize (pmul R2 (pmul R2 R2) <<< 2).testBit k = a7
  generalize (pmul R2 (pmul R1 R0) <<< 2).testBit k = a8
  generalize (pmul R2 (pmul R2 R0) <<< 3).testBit k = a9
  cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;>
    cases a6 <;> cases a7 <;> cases a8 <;> cases a9 <;> rfl

/-- Any quadratic polynomial in `y` over `F_2[x]` vanishing at `tau M mod 2 ^ M` for all `M`
is identically zero. -/
theorem quad_vanish_tau {R0 R1 R2 : Nat}
    (h : ∀ M, (pmul R2 (pmul (tau M) (tau M)) ^^^ pmul R1 (tau M) ^^^ R0) % 2 ^ M = 0) :
    R0 = 0 ∧ R1 = 0 ∧ R2 = 0 := by
  let A := (pmul R1 R1 <<< 2) ^^^ pmul R2 ((R0 <<< 2) ^^^ (R1 <<< 3) ^^^ pmul 3 R2)
  let B := (pmul R1 R0 <<< 2) ^^^ pmul R2 ((R0 <<< 3) ^^^ (R2 <<< 1))
  have hAB_mod : ∀ M, (pmul A (tau M) ^^^ B) % 2 ^ M = 0 := by
    intro M
    have hid := quad_resultant_id R0 R1 R2 (tau M)
    dsimp only at hid
    have hL : pmul (pmul R2 R2) (evalF (tau M)) % 2 ^ M = 0 := by
      rw [pmul_mod_two_pow, evalF_tau M, pmul_zero_right, Nat.zero_mod]
    have hQG : pmul (pmul (R2 <<< 2) (tau M) ^^^ (R1 <<< 2) ^^^ (R2 <<< 3))
        (pmul R2 (pmul (tau M) (tau M)) ^^^ pmul R1 (tau M) ^^^ R0) % 2 ^ M = 0 := by
      rw [pmul_mod_two_pow, h M, pmul_zero_right, Nat.zero_mod]
    rw [hid] at hL
    have hL' : ((pmul (pmul (R2 <<< 2) (tau M) ^^^ (R1 <<< 2) ^^^ (R2 <<< 3))
        (pmul R2 (pmul (tau M) (tau M)) ^^^ pmul R1 (tau M) ^^^ R0)) ^^^
        (pmul A (tau M) ^^^ B)) % 2 ^ M = 0 := by
      rw [← Nat.xor_assoc]; exact hL
    rw [xor_mod_two_pow, hQG, Nat.zero_xor, Nat.mod_mod] at hL'
    exact hL'
  obtain ⟨hA, hB⟩ := lin_vanish_tau hAB_mod
  have hF0 : Fhom (R1 ^^^ (R2 <<< 1)) R2 = 0 := by
    have hmir := miracle_resultant_id R0 R1 R2
    dsimp only at hmir
    change Fhom (R1 ^^^ (R2 <<< 1)) R2 = pmul (R1 ^^^ (R2 <<< 1)) A ^^^ pmul R2 B at hmir
    rw [hmir, hA, hB, pmul_zero_right, pmul_zero_right, Nat.xor_zero]
  have hR2 : R2 = 0 := Fhom_eq_zero R2 (R1 ^^^ (R2 <<< 1)) hF0
  have hlin : ∀ M, (pmul R1 (tau M) ^^^ R0) % 2 ^ M = 0 := by
    intro M
    have hM := h M
    rw [hR2, pmul_zero_left, Nat.zero_xor] at hM
    exact hM
  obtain ⟨hR1, hR0⟩ := lin_vanish_tau hlin
  exact ⟨hR0, hR1, hR2⟩

/-- Evaluate a univariate `F_2[x]` polynomial `w` at `y ∈ F_2[x]`. -/
def evalPoly (w y : Nat) : Nat :=
  if w = 0 then 0
  else (if w % 2 = 1 then 1 else 0) ^^^ pmul y (evalPoly (w / 2) y)
termination_by w

theorem evalPoly_zero (y : Nat) : evalPoly 0 y = 0 := by unfold evalPoly; rfl

theorem evalPoly_step {w : Nat} (hw : w ≠ 0) (y : Nat) :
    evalPoly w y = (if w % 2 = 1 then 1 else 0) ^^^ pmul y (evalPoly (w / 2) y) := by
  conv => lhs; unfold evalPoly
  simp [hw]

theorem evalPoly_xor (a b y : Nat) : evalPoly (a ^^^ b) y = evalPoly a y ^^^ evalPoly b y := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp [evalPoly_zero]
    · by_cases hb : b = 0
      · subst hb; simp [evalPoly_zero]
      · by_cases hab : a ^^^ b = 0
        · have heq : a = b := by
            apply Nat.eq_of_testBit_eq; intro k
            have := congrArg (fun x => x.testBit k) hab
            rw [Nat.testBit_xor, Nat.zero_testBit] at this
            cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> simp [h1, h2] at this ⊢
          subst heq; simp [hab, evalPoly_zero]
        · rw [evalPoly_step hab, evalPoly_step ha, evalPoly_step hb]
          have hdiv : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_xor, ← Nat.testBit_succ, ← Nat.testBit_succ, ← Nat.testBit_succ,
              Nat.testBit_xor]
          have hbit : (if (a ^^^ b) % 2 = 1 then (1 : Nat) else 0) =
              (if a % 2 = 1 then 1 else 0) ^^^ (if b % 2 = 1 then 1 else 0) := by
            have hb0 : ((a ^^^ b).testBit 0) = xor (a.testBit 0) (b.testBit 0) := Nat.testBit_xor a b 0
            rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at hb0
            by_cases h1 : a % 2 = 1 <;> by_cases h2 : b % 2 = 1 <;>
              simp [h1, h2] at hb0 ⊢
          rw [hdiv, ih (a / 2) (by omega) (b / 2), pmul_xor_right, hbit]
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_xor]
          generalize (if a % 2 = 1 then (1 : Nat) else 0).testBit k = x1
          generalize (if b % 2 = 1 then (1 : Nat) else 0).testBit k = x2
          generalize (pmul y (evalPoly (a / 2) y)).testBit k = y1
          generalize (pmul y (evalPoly (b / 2) y)).testBit k = y2
          cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> rfl

theorem evalPoly_shiftLeft_one (a y : Nat) : evalPoly (a <<< 1) y = pmul y (evalPoly a y) := by
  by_cases ha : a = 0
  · subst ha; simp [evalPoly_zero, pmul_zero_right]
  · have hne : a <<< 1 ≠ 0 := by rw [Nat.shiftLeft_eq]; omega
    rw [evalPoly_step hne, Nat.shiftLeft_eq]
    have h1 : (a * 2 ^ 1) % 2 = 0 := by omega
    have h2 : (a * 2 ^ 1) / 2 = a := by omega
    simp [h1, h2]

theorem evalPoly_pmul (a b y : Nat) : evalPoly (pmul a b) y = pmul (evalPoly a y) (evalPoly b y) := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a = 0
    · subst ha; simp [pmul_zero_left, evalPoly_zero]
    · rw [pmul_step ha, evalPoly_xor, evalPoly_shiftLeft_one, ih (a / 2) (by omega),
        evalPoly_step ha, pmul_xor_left, pmul_assoc]
      by_cases hm : a % 2 = 1 <;> simp [hm, evalPoly_zero, pmul_one_left, pmul_zero_left]

theorem evalPoly_19 (y : Nat) : evalPoly 19 y = 1 ^^^ y ^^^ pmul (pmul y y) (pmul y y) := by
  have h19 : (19 : Nat) = 1 ^^^ (1 <<< 1) ^^^ (((1 <<< 1) <<< 1) <<< 1 <<< 1) := by decide
  rw [h19, evalPoly_xor, evalPoly_xor]
  have h1 : evalPoly 1 y = 1 := by
    rw [evalPoly_step (by omega), show (1 : Nat) % 2 = 1 by decide, show (1 : Nat) / 2 = 0 by decide,
      evalPoly_zero, pmul_zero_right, Nat.xor_zero]
    rfl
  simp only [evalPoly_shiftLeft_one, h1, pmul_one_right, pmul_assoc]

/-- Key relation: `x^2 p(y) + p(x) y^2 = (x + y) F(x, y)`. -/
theorem p_cross_eq_F (y : Nat) :
    (evalPoly 19 y <<< 2) ^^^ pmul 19 (pmul y y) = pmul (2 ^^^ y) (evalF y) := by
  rw [evalPoly_19, pmul_19]
  unfold evalF
  have h2l : ∀ a, pmul 2 a = a <<< 1 := fun a => by
    rw [show (2 : Nat) = 1 <<< 1 by rfl, pmul_shiftLeft_left, pmul_one_left]
  have h2r : ∀ a, pmul a 2 = a <<< 1 := fun a => by rw [pmul_comm, h2l]
  simp only [pmul_xor_left, pmul_xor_right, pmul_shiftLeft_right, pmul_assoc,
    h2l, h2r, pmul_three, shiftLeft_xor, shiftLeft_shiftLeft]
  have h4 : pmul y (pmul y (pmul y y)) = pmul (pmul y y) (pmul y y) := by rw [pmul_assoc]
  have h12 : (1 : Nat) <<< 2 = (2 : Nat) <<< 1 := by decide
  rw [h4, h12]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_xor]
  generalize ((2 : Nat) <<< 1).testBit k = c1
  generalize (y <<< 2).testBit k = c2
  generalize (pmul (pmul y y) (pmul y y) <<< 2).testBit k = c3
  generalize (pmul y y).testBit k = c4
  generalize (pmul y y <<< 1).testBit k = c5
  generalize (pmul y y <<< 4).testBit k = c6
  generalize (pmul y (pmul y y) <<< 3).testBit k = c7
  generalize (y <<< 1).testBit k = c9
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> cases c5 <;>
    cases c6 <;> cases c7 <;> cases c9 <;> rfl

/-- Cancellation of an odd factor `a` modulo `2 ^ M` in `F_2[x]`. -/
theorem pmul_odd_mod_zero {a b M : Nat} (ha : a % 2 = 1) (h : pmul a b % 2 ^ M = 0) :
    b % 2 ^ M = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hk : k < M
  · simp only [hk, decide_true, Bool.true_and]
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hk0 := congrArg (fun x => x.testBit k) h
      simp only [Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and, Nat.zero_testBit,
        testBit_pmul] at hk0
      rw [xorSum_succ_shift k] at hk0
      have hrest : xorSum k (fun i => a.testBit (i + 1) && b.testBit (k - (i + 1))) = false := by
        rw [xorSum_congr k _ (fun _ => false) (fun i hi => by
          rw [ih (k - (i + 1)) (by omega) (by omega)]; simp), xorSum_false]
      rw [hrest, Bool.xor_false, Nat.sub_zero, Nat.testBit_zero, ha] at hk0
      simpa using hk0
  · simp [hk]

theorem iter_succ_shift (f : Nat → Nat) : ∀ n x,
    IntegerForm.iter f (n + 1) x = IntegerForm.iter f n (f x)
  | 0, _ => rfl
  | n + 1, x => by
    show f (IntegerForm.iter f (n + 1) x) = f (IntegerForm.iter f n (f x))
    rw [iter_succ_shift f n x]

/-- Along any infinite surviving orbit of `linGenStep`, `w_0(x) + w_0(tau (2*N)) ≡ 0 (mod x^(2*N))`. -/
theorem survive_implies_eval_tau {w₀ : Nat}
    (hsurv : ∀ n, IntegerForm.iter linGenStep n w₀ % 4 < 2) :
    ∀ N, (w₀ ^^^ evalPoly w₀ (tau (2 * N))) % 2 ^ (2 * N) = 0 := by
  have hall : ∀ N w, (∀ n, IntegerForm.iter linGenStep n w % 4 < 2) →
      (w ^^^ evalPoly w (tau (2 * N))) % 2 ^ (2 * N) = 0 := by
    intro N
    induction N with
    | zero => intro w _; simp [Nat.mod_one]
    | succ N ih =>
      intro w hw
      let M := 2 * (N + 1)
      let y := tau M
      let w1 := linGenStep w
      have hw1 : ∀ n, IntegerForm.iter linGenStep n w1 % 4 < 2 := fun n => by
        rw [← iter_succ_shift]; exact hw (n + 1)
      have hih : (w1 ^^^ evalPoly w1 (tau (2 * N))) % 2 ^ (2 * N) = 0 := ih w1 hw1
      -- Stability: y % 2^(2*N) = tau (2*N) % 2^(2*N)
      have hstab : y % 2 ^ (2 * N) = tau (2 * N) % 2 ^ (2 * N) := by
        have s1 := (tau_stable_and_root (2 * N + 1)).1
        have s2 := (tau_stable_and_root (2 * N)).1
        have hdiv : 2 ^ (2 * N) ∣ 2 ^ (2 * N + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ 2
        have s1' : tau (2 * N + 2) % 2 ^ (2 * N) = tau (2 * N + 1) % 2 ^ (2 * N) := by
          rw [← Nat.mod_mod_of_dvd (tau (2 * N + 2)) hdiv, s1, Nat.mod_mod_of_dvd _ hdiv]
        exact s1'.trans s2
      have heval_congr : ∀ a b₁ b₂ K, b₁ % 2 ^ K = b₂ % 2 ^ K →
          evalPoly a b₁ % 2 ^ K = evalPoly a b₂ % 2 ^ K := by
        intro a b₁ b₂ K hb
        induction a using Nat.strongRecOn with
        | ind a iha =>
          by_cases ha : a = 0
          · subst ha; simp [evalPoly_zero]
          · rw [evalPoly_step ha b₁, evalPoly_step ha b₂, xor_mod_two_pow,
              xor_mod_two_pow (a := if a % 2 = 1 then 1 else 0),
              pmul_mod_two_pow b₁, hb, iha (a / 2) (by omega), ← pmul_mod_two_pow b₂]
      have hih_y : (w1 ^^^ evalPoly w1 y) % 2 ^ (2 * N) = 0 := by
        rw [xor_mod_two_pow, heval_congr w1 y (tau (2 * N)) (2 * N) hstab, ← xor_mod_two_pow]
        exact hih
      -- Decompose w = r ^^^ ((w >>> 2) <<< 2) with r = w % 2 in {0, 1}!
      have hr : w = (w % 2) ^^^ ((w >>> 2) <<< 2) := by
        have hw0 := hw 0
        show w = (w % 2) ^^^ ((w >>> 2) <<< 2)
        have hlt4 : w % 4 < 2 := hw0
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
        rcases k with _ | _ | k
        · simp [Nat.testBit_zero]
        · have hb1 : w.testBit 1 = false := by
            rw [Nat.testBit_succ, Nat.testBit_zero]
            have : w / 2 % 2 = 0 := by omega
            rw [this]; rfl
          have hr1 : (w % 2).testBit 1 = false := Nat.testBit_lt_two_pow (by omega)
          simp [hb1, hr1]
        · have hrk : (w % 2).testBit (k + 2) = false := Nat.testBit_lt_two_pow (by
            have hp : 2 ≤ 2 ^ (k + 2) := by
              have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ k + 2 by omega)
              exact this
            omega)
          simp [hrk, Nat.testBit_shiftRight, show 2 + k = k + 2 by omega]
      -- Multiply w by 19 and evalPoly w y by pY = evalPoly 19 y:
      let pY := evalPoly 19 y
      have hwx : pmul 19 w = pmul 19 (w % 2) ^^^ (w1 <<< 2) := by
        conv => lhs; rw [hr]
        rw [pmul_xor_right, pmul_shiftLeft_right]; rfl
      have hwy : pmul pY (evalPoly w y) = pmul pY (w % 2) ^^^ pmul (pmul y y) (evalPoly w1 y) := by
        have h1 : evalPoly w y = (w % 2) ^^^ pmul (pmul y y) (evalPoly (w >>> 2) y) := by
          conv => lhs; rw [hr]
          rw [evalPoly_xor]
          have hrm : evalPoly (w % 2) y = w % 2 := by
            by_cases hm : w % 2 = 0
            · rw [hm, evalPoly_zero]
            · have hm1 : w % 2 = 1 := by omega
              rw [hm1, evalPoly_step (by omega), show (1 : Nat) % 2 = 1 by decide,
                show (1 : Nat) / 2 = 0 by decide, evalPoly_zero, pmul_zero_right, Nat.xor_zero]
              rfl
          have hsh2 : evalPoly ((w >>> 2) <<< 2) y = pmul (pmul y y) (evalPoly (w >>> 2) y) := by
            rw [show (w >>> 2) <<< 2 = ((w >>> 2) <<< 1) <<< 1 by
              rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega,
              evalPoly_shiftLeft_one, evalPoly_shiftLeft_one, ← pmul_assoc]
          rw [hrm, hsh2]
        rw [h1, pmul_xor_right]
        congr 1
        have hw1e : evalPoly w1 y = pmul pY (evalPoly (w >>> 2) y) := evalPoly_pmul 19 (w >>> 2) y
        rw [hw1e, ← pmul_assoc pY (pmul y y), pmul_comm pY (pmul y y), pmul_assoc (pmul y y) pY]
      -- Cross-multiply: pmul 19 (pmul pY (w ^^^ evalPoly w y)) = pmul pY (w1 <<< 2) ^^^ pmul 19 (pmul (y*y) (evalPoly w1 y))
      have hcross : pmul (pmul 19 pY) (w ^^^ evalPoly w y) =
          pmul pY (w1 <<< 2) ^^^ pmul 19 (pmul (pmul y y) (evalPoly w1 y)) := by
        rw [pmul_xor_right, pmul_comm 19 pY, pmul_assoc pY 19 w, hwx, pmul_xor_right,
          pmul_comm pY 19, pmul_assoc 19 pY (evalPoly w y), hwy, pmul_xor_right,
          ← pmul_assoc pY 19 (w % 2), pmul_comm pY 19, pmul_assoc 19 pY (w % 2)]
        apply Nat.eq_of_testBit_eq; intro k
        simp only [Nat.testBit_xor]
        generalize (pmul 19 (pmul pY (w % 2))).testBit k = a
        generalize (pmul pY (w1 <<< 2)).testBit k = b
        generalize (pmul 19 (pmul (pmul y y) (evalPoly w1 y))).testBit k = c
        cases a <;> cases b <;> cases c <;> rfl
      -- Replace pmul 19 (pmul y y) by (pY <<< 2) modulo 2^M using p_cross_eq_F + evalF_tau!
      have hmod_p : pmul 19 (pmul y y) % 2 ^ M = (pY <<< 2) % 2 ^ M := by
        have hF0 : ((pY <<< 2) ^^^ pmul 19 (pmul y y)) % 2 ^ M = 0 := by
          rw [p_cross_eq_F y, pmul_mod_two_pow, evalF_tau M, pmul_zero_right, Nat.zero_mod]
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun x => x.testBit k) hF0
        simp only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.zero_testBit] at hk ⊢
        by_cases hlt : k < M
        · simp only [hlt, decide_true, Bool.true_and] at hk ⊢
          cases h1 : (pY <<< 2).testBit k <;> cases h2 : (pmul 19 (pmul y y)).testBit k <;>
            simp [h1, h2] at hk ⊢
        · simp [hlt]
      have hprod0 : pmul (pmul 19 pY) (w ^^^ evalPoly w y) % 2 ^ M = 0 := by
        rw [hcross, ← pmul_assoc 19 (pmul y y) (evalPoly w1 y), xor_mod_two_pow,
          pmul_mod_two_pow (pmul 19 (pmul y y)), hmod_p, ← pmul_mod_two_pow (pY <<< 2),
          pmul_shiftLeft_left, pmul_shiftLeft_right, ← xor_mod_two_pow, ← shiftLeft_xor,
          ← pmul_xor_right, ← pmul_shiftLeft_right]
        have hsh0 : ((w1 ^^^ evalPoly w1 y) <<< 2) % 2 ^ M = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_mod_two_pow, Nat.zero_testBit, Nat.testBit_shiftLeft]
          by_cases hk : k < M <;> by_cases h2 : 2 ≤ k
          · simp only [hk, h2, decide_true, Bool.true_and]
            have := congrArg (fun x => x.testBit (k - 2)) hih_y
            simp only [Nat.testBit_mod_two_pow, show k - 2 < 2 * N by omega, decide_true,
              Bool.true_and, Nat.zero_testBit] at this
            exact this
          · simp [hk, h2]
          · simp [hk]
          · simp [hk]
        rw [pmul_mod_two_pow, hsh0, pmul_zero_right, Nat.zero_mod]
      -- Cancel the odd factor `pmul 19 pY`!
      have hpY_odd : pY % 2 = 1 := by
        show (evalPoly 19 y) % 2 = 1
        rw [evalPoly_19]
        have hy0 : y.testBit 0 = false := by rw [Nat.testBit_zero, tau_even M]; rfl
        have hy2 : (pmul y y).testBit 0 = false := by
          rw [testBit_pmul]; simp only [xorSum, Nat.sub_zero, hy0, Bool.false_and, Bool.false_xor]
        have hy4 : (pmul (pmul y y) (pmul y y)).testBit 0 = false := by
          rw [testBit_pmul]; simp only [xorSum, Nat.sub_zero, hy2, Bool.false_and, Bool.false_xor]
        have hbit : (1 ^^^ y ^^^ pmul (pmul y y) (pmul y y)).testBit 0 = true := by
          rw [Nat.testBit_xor, Nat.testBit_xor, hy0, hy4]; rfl
        rw [Nat.testBit_zero] at hbit
        by_cases h : (1 ^^^ y ^^^ pmul (pmul y y) (pmul y y)) % 2 = 1
        · exact h
        · simp [h] at hbit
      have hodd : pmul 19 pY % 2 = 1 := by
        have hpY0 : pY.testBit 0 = true := by rw [Nat.testBit_zero, hpY_odd]; rfl
        have hbit : (pmul 19 pY).testBit 0 = true := by
          rw [testBit_pmul]; simp only [xorSum, Nat.sub_zero, hpY0, Bool.and_true, Bool.false_xor]; rfl
        rw [Nat.testBit_zero] at hbit
        by_cases h : pmul 19 pY % 2 = 1
        · exact h
        · simp [h] at hbit
      exact pmul_odd_mod_zero hodd hprod0
  intro N
  exact hall N w₀ hsurv

/-- Bivariate multiplication by `F(x, y) = x^2 y^3 + x^3 y^2 + (x + 1) y + x` on coefficient
sequences `Q : Nat → Nat` (where `Q j` is the `F_2[x]` coefficient of `y^j`). -/
def mulF (Q : Nat → Nat) (j : Nat) : Nat :=
  (if 3 ≤ j then Q (j - 3) <<< 2 else 0) ^^^
  (if 2 ≤ j then Q (j - 2) <<< 3 else 0) ^^^
  (if 1 ≤ j then pmul 3 (Q (j - 1)) else 0) ^^^
  (Q j <<< 1)

/-- Evaluate `∑_{j ≤ D} P j * y^j` in `F_2[x]`. -/
def ypow (y : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => pmul y (ypow y k)

def evalBiv (P : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, y => evalBiv P n y ^^^ pmul (P n) (ypow y n)

theorem evalBiv_xor (P₁ P₂ : Nat → Nat) : ∀ n y,
    evalBiv (fun j => P₁ j ^^^ P₂ j) n y = evalBiv P₁ n y ^^^ evalBiv P₂ n y
  | 0, _ => by simp [evalBiv]
  | n + 1, y => by
    show evalBiv (fun j => P₁ j ^^^ P₂ j) n y ^^^ pmul (P₁ n ^^^ P₂ n) (ypow y n) = _
    rw [evalBiv_xor P₁ P₂ n y, pmul_xor_left]
    show (evalBiv P₁ n y ^^^ evalBiv P₂ n y) ^^^ (pmul (P₁ n) (ypow y n) ^^^ pmul (P₂ n) (ypow y n)) =
      (evalBiv P₁ n y ^^^ pmul (P₁ n) (ypow y n)) ^^^ (evalBiv P₂ n y ^^^ pmul (P₂ n) (ypow y n))
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_xor]
    generalize (evalBiv P₁ n y).testBit k = a
    generalize (evalBiv P₂ n y).testBit k = b
    generalize (pmul (P₁ n) (ypow y n)).testBit k = c
    generalize (pmul (P₂ n) (ypow y n)).testBit k = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem evalBiv_shiftLeft (P : Nat → Nat) (s : Nat) : ∀ n y,
    evalBiv (fun j => P j <<< s) n y = evalBiv P n y <<< s
  | 0, _ => by simp [evalBiv]
  | n + 1, y => by
    show evalBiv (fun j => P j <<< s) n y ^^^ pmul (P n <<< s) (ypow y n) =
      (evalBiv P n y ^^^ pmul (P n) (ypow y n)) <<< s
    rw [evalBiv_shiftLeft P s n y, pmul_shiftLeft_left]
    apply Nat.eq_of_testBit_eq; intro k
    simp [Nat.testBit_xor, Nat.testBit_shiftLeft]
    cases decide (k ≥ s) <;> rfl

theorem ypow_add (y : Nat) : ∀ k s, ypow y (k + s) = pmul (ypow y k) (ypow y s)
  | 0, s => by simp [ypow, pmul_one_left]
  | k + 1, s => by
    rw [show k + 1 + s = (k + s) + 1 by omega]
    show pmul y (ypow y (k + s)) = pmul (pmul y (ypow y k)) (ypow y s)
    rw [ypow_add y k s, pmul_assoc]

theorem evalBiv_mulF (Q : Nat → Nat) (D y : Nat) (hQ : ∀ j, D ≤ j → Q j = 0) :
    evalBiv (mulF Q) (D + 3) y = pmul (evalBiv Q D y) (evalF y) := by
  have hshift : ∀ (shift : Nat) (_ : shift ≤ 3) (c : Nat) (g : Nat → Nat),
      (∀ j, D ≤ j → g j = 0) →
      evalBiv (fun j => if shift ≤ j then pmul c (g (j - shift)) else 0) (D + 3) y =
        pmul (evalBiv g D y) (pmul c (ypow y shift)) := by
    intro shift hs c g hg
    have aux : ∀ k, k ≤ D →
        evalBiv (fun j => if shift ≤ j then pmul c (g (j - shift)) else 0) (k + shift) y =
          pmul (evalBiv g k y) (pmul c (ypow y shift)) := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.zero_add, evalBiv, pmul_zero_left]
        have hz : ∀ m, m ≤ shift →
            evalBiv (fun j => if shift ≤ j then pmul c (g (j - shift)) else 0) m y = 0 := by
          intro m hm
          induction m with
          | zero => rfl
          | succ m ihm =>
            show evalBiv _ m y ^^^ pmul (if shift ≤ m then pmul c (g (m - shift)) else 0) (ypow y m) = 0
            rw [ihm (by omega), ite_eq_right (by omega)]
            simp [pmul_zero_left]
        exact hz shift (Nat.le_refl _)
      | succ k ihk =>
        rw [show k + 1 + shift = (k + shift) + 1 by omega]
        show evalBiv _ (k + shift) y ^^^
            pmul (if shift ≤ k + shift then pmul c (g (k + shift - shift)) else 0) (ypow y (k + shift)) =
          pmul (evalBiv g k y ^^^ pmul (g k) (ypow y k)) (pmul c (ypow y shift))
        rw [ihk (by omega), ite_eq_left (by omega), show k + shift - shift = k by omega, pmul_xor_left]
        congr 1
        rw [ypow_add y k shift, pmul_assoc c (g k) _, ← pmul_assoc (g k) (ypow y k) _,
          ← pmul_assoc c (pmul (g k) (ypow y k)) _, pmul_comm c (pmul (g k) (ypow y k)),
          pmul_assoc (pmul (g k) (ypow y k)) c (ypow y shift)]
    have hpad : ∀ m, D + shift ≤ m →
        evalBiv (fun j => if shift ≤ j then pmul c (g (j - shift)) else 0) m y =
          evalBiv (fun j => if shift ≤ j then pmul c (g (j - shift)) else 0) (D + shift) y := by
      intro m hm
      induction m with
      | zero =>
        have h0 : D + shift = 0 := by omega
        rw [h0]
      | succ m ihm =>
        rcases Nat.lt_or_ge m (D + shift) with hlt | hge
        · rw [show m + 1 = D + shift by omega]
        · show evalBiv _ m y ^^^ pmul (if shift ≤ m then pmul c (g (m - shift)) else 0) (ypow y m) = _
          rw [ihm hge]
          by_cases hsm : shift ≤ m
          · rw [ite_eq_left hsm, hg (m - shift) (by omega), pmul_zero_right, pmul_zero_left, Nat.xor_zero]
          · rw [ite_eq_right hsm, pmul_zero_left, Nat.xor_zero]
    rw [hpad (D + 3) (by omega), aux D (Nat.le_refl D)]
  -- Decompose mulF Q into 4 terms!
  have hmul : mulF Q = fun j =>
      ((if 3 ≤ j then pmul 4 (Q (j - 3)) else 0) ^^^
       (if 2 ≤ j then pmul 8 (Q (j - 2)) else 0)) ^^^
      ((if 1 ≤ j then pmul 3 (Q (j - 1)) else 0) ^^^
       (if 0 ≤ j then pmul 2 (Q (j - 0)) else 0)) := by
    funext j; unfold mulF
    have h4 : ∀ a, a <<< 2 = pmul 4 a := fun a => by
      rw [show (4 : Nat) = 1 <<< 2 by rfl, pmul_shiftLeft_left, pmul_one_left]
    have h8 : ∀ a, a <<< 3 = pmul 8 a := fun a => by
      rw [show (8 : Nat) = 1 <<< 3 by rfl, pmul_shiftLeft_left, pmul_one_left]
    have h2 : ∀ a, a <<< 1 = pmul 2 a := fun a => by
      rw [show (2 : Nat) = 1 <<< 1 by rfl, pmul_shiftLeft_left, pmul_one_left]
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, h4, h8, h2]
    apply Nat.eq_of_testBit_eq; intro k
    simp only [Nat.testBit_xor]
    generalize (if 3 ≤ j then pmul 4 (Q (j - 3)) else 0).testBit k = a
    generalize (if 2 ≤ j then pmul 8 (Q (j - 2)) else 0).testBit k = b
    generalize (if 1 ≤ j then pmul 3 (Q (j - 1)) else 0).testBit k = c
    generalize (pmul 2 (Q j)).testBit k = d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  rw [hmul, evalBiv_xor, evalBiv_xor, evalBiv_xor,
    hshift 3 (by omega) 4 Q hQ, hshift 2 (by omega) 8 Q hQ,
    hshift 1 (by omega) 3 Q hQ, hshift 0 (by omega) 2 Q hQ]
  rw [← pmul_xor_right, ← pmul_xor_right, ← pmul_xor_right]
  congr 1
  unfold evalF
  have h4 : ∀ a, pmul 4 a = a <<< 2 := fun a => by
    rw [show (4 : Nat) = 1 <<< 2 by rfl, pmul_shiftLeft_left, pmul_one_left]
  have h8 : ∀ a, pmul 8 a = a <<< 3 := fun a => by
    rw [show (8 : Nat) = 1 <<< 3 by rfl, pmul_shiftLeft_left, pmul_one_left]
  have hy3 : ypow y 3 = pmul y (pmul y y) := by simp [ypow, pmul_one_right]
  have hy2 : ypow y 2 = pmul y y := by simp [ypow, pmul_one_right]
  have hy1 : ypow y 1 = y := by simp [ypow, pmul_one_right]
  have hy0 : ypow y 0 = 1 := rfl
  rw [hy3, hy2, hy1, hy0, h4, h8, pmul_one_right]
  exact (Nat.xor_assoc _ _ _).symm

/-- Pseudo-division of a bivariate polynomial `P` (degree `< D` in `y`) by `F(x, y)`. -/
theorem div_by_F : ∀ D (P : Nat → Nat), (∀ j, D ≤ j → P j = 0) →
    ∃ Q : Nat → Nat, (∀ j, D ≤ j → Q j = 0) ∧
    ∃ R0 R1 R2 : Nat, ∀ j,
      (P j <<< (2 * D)) = mulF Q j ^^^ (if j = 0 then R0 else if j = 1 then R1 else if j = 2 then R2 else 0)
  | 0, P, hP => ⟨fun _ => 0, fun _ _ => rfl, 0, 0, 0, fun j => by
      rw [hP j (Nat.zero_le j)]; unfold mulF; simp [pmul_zero_right]⟩
  | D + 1, P, hP => by
    by_cases hsmall : D < 3
    · refine ⟨fun _ => 0, fun _ _ => rfl, P 0 <<< (2 * (D + 1)), P 1 <<< (2 * (D + 1)),
        P 2 <<< (2 * (D + 1)), fun j => ?_⟩
      unfold mulF; simp only [Nat.zero_shiftLeft, pmul_zero_right, ite_self, Nat.xor_zero,
        Nat.zero_xor]
      rcases j with _ | _ | _ | j
      · rfl
      · rfl
      · rfl
      · rw [hP (j + 3) (by omega)]; simp
    · let c := P D
      let qTop : Nat → Nat := fun j => if j = D - 3 then c else 0
      let P' : Nat → Nat := fun j => (P j <<< 2) ^^^ mulF qTop j
      have hP' : ∀ j, D ≤ j → P' j = 0 := by
        intro j hj
        dsimp only [P', qTop]
        unfold mulF
        rcases Nat.lt_or_ge D j with hgt | heq
        · rw [hP j (by omega)]
          simp [show j - 3 ≠ D - 3 by omega, show j - 2 ≠ D - 3 by omega,
            show j - 1 ≠ D - 3 by omega, show j ≠ D - 3 by omega, pmul_zero_right]
        · obtain rfl : D = j := by omega
          simp [show 3 ≤ D by omega, show D - 2 ≠ D - 3 by omega,
            show D - 1 ≠ D - 3 by omega, show D ≠ D - 3 by omega, c, pmul_zero_right]
      obtain ⟨Q', hQ', R0, R1, R2, hdiv⟩ := div_by_F D P' hP'
      let Q : Nat → Nat := fun j => Q' j ^^^ (qTop j <<< (2 * D))
      refine ⟨Q, fun j hj => ?_, R0, R1, R2, fun j => ?_⟩
      · dsimp only [Q, qTop]
        rw [hQ' j (by omega), ite_eq_right (by omega), Nat.zero_shiftLeft, Nat.xor_zero]
      · have hmul_lin : mulF Q j = mulF Q' j ^^^ (mulF qTop j <<< (2 * D)) := by
          dsimp only [Q]; unfold mulF
          have hsh_ite : ∀ (p : Prop) [Decidable p] (a s : Nat),
              (if p then a else 0) <<< s = if p then a <<< s else 0 := fun p _ a s => by
            by_cases hp : p <;> simp [hp]
          have hs_comm : ∀ a s t, (a <<< s) <<< t = (a <<< t) <<< s := fun a s t => by
            rw [shiftLeft_shiftLeft, shiftLeft_shiftLeft, Nat.add_comm]
          simp only [shiftLeft_xor, pmul_xor_right, pmul_shiftLeft_right, hsh_ite]
          rw [hs_comm (qTop (j - 3)) (2 * D) 2, hs_comm (qTop (j - 2)) (2 * D) 3,
            hs_comm (qTop j) (2 * D) 1]
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_xor]
          have hite_xor : ∀ (p : Prop) [Decidable p] (a b : Nat),
              (if p then a ^^^ b else 0) = (if p then a else 0) ^^^ (if p then b else 0) :=
            fun p _ a b => by by_cases hp : p <;> simp [hp]
          simp only [hite_xor, Nat.testBit_xor]
          generalize (if 3 ≤ j then Q' (j - 3) <<< 2 else 0).testBit k = a1
          generalize (if 3 ≤ j then qTop (j - 3) <<< 2 <<< (2 * D) else 0).testBit k = b1
          generalize (if 2 ≤ j then Q' (j - 2) <<< 3 else 0).testBit k = a2
          generalize (if 2 ≤ j then qTop (j - 2) <<< 3 <<< (2 * D) else 0).testBit k = b2
          generalize (if 1 ≤ j then pmul 3 (Q' (j - 1)) else 0).testBit k = a3
          generalize (if 1 ≤ j then pmul 3 (qTop (j - 1)) <<< (2 * D) else 0).testBit k = b3
          generalize (Q' j <<< 1).testBit k = a4
          generalize (qTop j <<< 1 <<< (2 * D)).testBit k = b4
          cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
            cases a3 <;> cases b3 <;> cases a4 <;> cases b4 <;> rfl
        have hstep := hdiv j
        dsimp only [P'] at hstep
        have hsh_xor : ((P j <<< 2) ^^^ mulF qTop j) <<< (2 * D) =
            (P j <<< (2 * (D + 1))) ^^^ (mulF qTop j <<< (2 * D)) := by
          apply Nat.eq_of_testBit_eq; intro k
          simp only [Nat.testBit_shiftLeft, Nat.testBit_xor]
          by_cases hk : 2 * D ≤ k
          · simp only [ge_iff_le, hk, decide_true, Bool.true_and]
            by_cases hk2 : 2 ≤ k - 2 * D
            · simp [hk2, show 2 * (D + 1) ≤ k by omega, show k - 2 * D - 2 = k - 2 * (D + 1) by omega]
            · simp [hk2, show ¬(2 * (D + 1) ≤ k) by omega]
          · simp [hk, show ¬(2 * (D + 1) ≤ k) by omega]
        rw [hsh_xor] at hstep
        rw [hmul_lin]
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun x => x.testBit k) hstep
        simp only [Nat.testBit_xor] at hk ⊢
        generalize (P j <<< (2 * (D + 1))).testBit k = x at hk ⊢
        generalize (mulF qTop j <<< (2 * D)).testBit k = y' at hk ⊢
        generalize (mulF Q' j).testBit k = z' at hk ⊢
        generalize (if j = 0 then R0 else if j = 1 then R1 else if j = 2 then R2 else 0).testBit k = r at hk ⊢
        cases x <;> cases y' <;> cases z' <;> cases r <;> first | rfl | exact Bool.noConfusion hk

/-- Stripping one factor of `x` from `mulF Q` using `F(0, y) = y`. -/
theorem mulF_even_strip {Q : Nat → Nat} (h : ∀ j, mulF Q j % 2 = 0) :
    (∀ j, Q j % 2 = 0) ∧ ∀ j, mulF (fun i => Q i >>> 1) j = mulF Q j >>> 1 := by
  have hQeven : ∀ j, Q j % 2 = 0 := by
    intro j
    have hj := h (j + 1)
    have hbit : (mulF Q (j + 1)).testBit 0 = false := by rw [Nat.testBit_zero, hj]; rfl
    unfold mulF at hbit
    have h1 : 1 ≤ j + 1 := by omega
    rw [ite_eq_left h1, Nat.add_sub_cancel, pmul_three, Nat.testBit_xor, Nat.testBit_xor,
      Nat.testBit_xor] at hbit
    have h3 : (if 3 ≤ j + 1 then Q (j + 1 - 3) <<< 2 else 0).testBit 0 = false := by
      by_cases hc : 3 ≤ j + 1 <;> simp [hc]
    have h2 : (if 2 ≤ j + 1 then Q (j + 1 - 2) <<< 3 else 0).testBit 0 = false := by
      by_cases hc : 2 ≤ j + 1 <;> simp [hc]
    have h0 : (Q (j + 1) <<< 1).testBit 0 = false := by simp
    have h1' : (Q j ^^^ (Q j <<< 1)).testBit 0 = (Q j).testBit 0 := by
      rw [Nat.testBit_xor]; simp
    rw [h3, h2, h0, h1', Bool.false_xor, Bool.false_xor, Bool.xor_false, Nat.testBit_zero] at hbit
    by_cases hm : Q j % 2 = 1
    · simp [hm] at hbit
    · omega
  refine ⟨hQeven, fun j => ?_⟩
  apply Nat.eq_of_testBit_eq; intro k
  unfold mulF
  rw [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
  have hbit_even : ∀ a s, a % 2 = 0 →
      (a >>> 1 <<< s).testBit k = (a <<< s).testBit (1 + k) := by
    intro a s ha
    simp only [Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hs : s ≤ k
    · simp [hs, show s ≤ 1 + k by omega, show 1 + (k - s) = 1 + k - s by omega]
    · by_cases hs1 : s ≤ 1 + k
      · have h0 : 1 + k - s = 0 := by omega
        have ha0 : a.testBit 0 = false := by rw [Nat.testBit_zero, ha]; rfl
        simp [hs, hs1, h0, ha0]
      · simp [hs, hs1]
  have h3 : (if 3 ≤ j then Q (j - 3) >>> 1 <<< 2 else 0).testBit k =
      (if 3 ≤ j then Q (j - 3) <<< 2 else 0).testBit (1 + k) := by
    by_cases hc : 3 ≤ j
    · simp only [hc, ↓reduceIte]; exact hbit_even _ 2 (hQeven _)
    · simp [hc]
  have h2 : (if 2 ≤ j then Q (j - 2) >>> 1 <<< 3 else 0).testBit k =
      (if 2 ≤ j then Q (j - 2) <<< 3 else 0).testBit (1 + k) := by
    by_cases hc : 2 ≤ j
    · simp only [hc, ↓reduceIte]; exact hbit_even _ 3 (hQeven _)
    · simp [hc]
  have h1 : (if 1 ≤ j then pmul 3 (Q (j - 1) >>> 1) else 0).testBit k =
      (if 1 ≤ j then pmul 3 (Q (j - 1)) else 0).testBit (1 + k) := by
    by_cases hc : 1 ≤ j
    · simp only [hc, ↓reduceIte, pmul_three, Nat.testBit_xor, Nat.testBit_shiftRight]
      rw [hbit_even _ 1 (hQeven _)]
    · simp [hc]
  have h0 : (Q j >>> 1 <<< 1).testBit k = (Q j <<< 1).testBit (1 + k) := hbit_even _ 1 (hQeven _)
  rw [h3, h2, h1, h0]

theorem mulF_strip_shift : ∀ s (P Q : Nat → Nat),
    (∀ j, P j <<< s = mulF Q j) →
    ∃ Q₀ : Nat → Nat, (∀ j, Q j = 0 → Q₀ j = 0) ∧ ∀ j, P j = mulF Q₀ j
  | 0, P, Q, h => ⟨Q, fun _ h0 => h0, fun j => by simpa using h j⟩
  | s + 1, P, Q, h => by
    have heven : ∀ j, mulF Q j % 2 = 0 := fun j => by
      rw [← h j, Nat.shiftLeft_eq, Nat.pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_mod_left _ 2
    have hstrip := (mulF_even_strip heven).2
    have hstep : ∀ j, P j <<< s = mulF (fun i => Q i >>> 1) j := fun j => by
      rw [hstrip j, ← h j]
      apply Nat.eq_of_testBit_eq; intro k
      simp [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      by_cases hs : s ≤ k
      · simp [hs, show s + 1 ≤ 1 + k by omega, show 1 + k - (s + 1) = k - s by omega]
      · simp [hs, show ¬(s + 1 ≤ 1 + k) by omega]
    obtain ⟨Q₀, hQ0, hPQ⟩ := mulF_strip_shift s P (fun i => Q i >>> 1) hstep
    exact ⟨Q₀, fun j hj => hQ0 j (by rw [hj]; rfl), hPQ⟩

/-- Maximum of `Nat.log2 (Q j)` over `j < n` when some `Q j ≠ 0`. -/
theorem exists_max_log2 {Q : Nat → Nat} :
    ∀ n, (∃ j, j < n ∧ Q j ≠ 0) →
      ∃ j₀, j₀ < n ∧ Q j₀ ≠ 0 ∧ ∀ j, j < n → Q j ≠ 0 → Nat.log2 (Q j) ≤ Nat.log2 (Q j₀)
  | 0, ⟨_, hj, _⟩ => by omega
  | n + 1, ⟨j, hj, hne⟩ => by
    by_cases hex : ∃ i, i < n ∧ Q i ≠ 0
    · obtain ⟨j₀, hj₀, hne₀, hmax⟩ := exists_max_log2 n hex
      by_cases hQn : Q n = 0
      · refine ⟨j₀, by omega, hne₀, fun i hi hni => ?_⟩
        rcases Nat.lt_or_ge i n with hlt | hge
        · exact hmax i hlt hni
        · obtain rfl : i = n := by omega
          exact absurd hQn hni
      · by_cases hcmp : Nat.log2 (Q j₀) ≤ Nat.log2 (Q n)
        · refine ⟨n, by omega, hQn, fun i hi hni => ?_⟩
          rcases Nat.lt_or_ge i n with hlt | hge
          · exact Nat.le_trans (hmax i hlt hni) hcmp
          · obtain rfl : i = n := by omega
            exact Nat.le_refl _
        · refine ⟨j₀, by omega, hne₀, fun i hi hni => ?_⟩
          rcases Nat.lt_or_ge i n with hlt | hge
          · exact hmax i hlt hni
          · obtain rfl : i = n := by omega
            omega
    · refine ⟨n, by omega, ?_, fun i hi hni => ?_⟩
      · rcases Nat.lt_or_ge j n with hlt | hge
        · exact absurd ⟨j, hlt, hne⟩ hex
        · obtain rfl : j = n := by omega
          exact hne
      · rcases Nat.lt_or_ge i n with hlt | hge
        · exact absurd ⟨i, hlt, hni⟩ hex
        · obtain rfl : i = n := by omega
          exact Nat.le_refl _

/-- **Mortality of the generic linear map `p(x) = 1 + x + x^4`:** no `w₀ ≥ 4` survives
`w ↦ pmul 19 (w >>> 2)` inside `{0, 1} mod 4` forever. -/
theorem linGen_mortal {w₀ : Nat} (hw : 4 ≤ w₀) :
    ¬ ∀ n, IntegerForm.iter linGenStep n w₀ % 4 < 2 := by
  intro hsurv
  let D := Nat.log2 w₀ + 1
  -- Bivariate representation of `w₀(x) + w₀(y)`:
  let P : Nat → Nat := fun j =>
    if j = 0 then w₀ ^^^ (w₀ % 2) else if w₀.testBit j then 1 else 0
  have hP_fin : ∀ j, D ≤ j → P j = 0 := by
    intro j hj
    dsimp only [P]
    have hne : j ≠ 0 := by omega
    have hlt : w₀ < 2 ^ j := by
      have h1 : w₀ < 2 ^ D := Nat.lt_log2_self
      have h2 : 2 ^ D ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj
      omega
    simp [hne, Nat.testBit_lt_two_pow hlt]
  have hP_eval : ∀ y, evalBiv P D y = w₀ ^^^ evalPoly w₀ y := by
    intro y
    -- Show `evalBiv (fun j => if w₀.testBit j then 1 else 0) D y = evalPoly w₀ y`
    have hbits : ∀ k w, w < 2 ^ k →
        evalBiv (fun j => if w.testBit j then 1 else 0) k y = evalPoly w y := by
      intro k
      induction k with
      | zero =>
        intro w hw0
        obtain rfl : w = 0 := by omega
        simp [evalBiv, evalPoly_zero]
      | succ k ih =>
        intro w hwk
        by_cases hw0 : w = 0
        · subst hw0
          rw [evalPoly_zero]
          have hz : ∀ m, evalBiv (fun j => if (0 : Nat).testBit j then 1 else 0) m y = 0 := by
            intro m; induction m with
            | zero => rfl
            | succ m ihm =>
              show evalBiv _ m y ^^^ pmul (if (0 : Nat).testBit m then 1 else 0) (ypow y m) = 0
              rw [ihm]; simp [pmul_zero_left]
          exact hz (k + 1)
        · -- Split j = 0 from j = i + 1!
          have hsplit : ∀ m (f : Nat → Nat),
              evalBiv f (m + 1) y = f 0 ^^^ pmul y (evalBiv (fun i => f (i + 1)) m y) := by
            intro m f
            induction m with
            | zero =>
              simp [evalBiv, ypow, pmul_one_right, pmul_zero_right]
            | succ m ihm =>
              show evalBiv f (m + 1) y ^^^ pmul (f (m + 1)) (ypow y (m + 1)) =
                f 0 ^^^ pmul y (evalBiv (fun i => f (i + 1)) m y ^^^ pmul (f (m + 1)) (ypow y m))
              rw [ihm, pmul_xor_right, Nat.xor_assoc]
              congr 1; congr 1
              show pmul (f (m + 1)) (pmul y (ypow y m)) = pmul y (pmul (f (m + 1)) (ypow y m))
              rw [← pmul_assoc, pmul_comm (f (m + 1)) y, pmul_assoc]
          rw [hsplit k _, evalPoly_step hw0 y]
          have h0 : (if w.testBit 0 then (1 : Nat) else 0) = (if w % 2 = 1 then 1 else 0) := by
            rw [Nat.testBit_zero]
            by_cases hm : w % 2 = 1 <;> simp [hm]
          have hdiv : w / 2 < 2 ^ k := by rw [Nat.pow_succ] at hwk; omega
          have hshift : (fun i => if w.testBit (i + 1) then (1 : Nat) else 0) =
              (fun i => if (w / 2).testBit i then 1 else 0) :=
            funext fun i => by rw [Nat.testBit_succ]
          rw [h0, hshift, ih (w / 2) hdiv]
    have hsplitP : evalBiv P D y = w₀ ^^^ evalBiv (fun j => if w₀.testBit j then 1 else 0) D y := by
      have hD_pos : 1 ≤ D := by omega
      obtain ⟨D', hD'⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      rw [hD']
      have hsplit : ∀ m (f : Nat → Nat),
          evalBiv f (m + 1) y = f 0 ^^^ pmul y (evalBiv (fun i => f (i + 1)) m y) := by
        intro m f
        induction m with
        | zero => simp [evalBiv, ypow, pmul_one_right, pmul_zero_right]
        | succ m ihm =>
          show evalBiv f (m + 1) y ^^^ pmul (f (m + 1)) (ypow y (m + 1)) =
            f 0 ^^^ pmul y (evalBiv (fun i => f (i + 1)) m y ^^^ pmul (f (m + 1)) (ypow y m))
          rw [ihm, pmul_xor_right, Nat.xor_assoc]
          congr 1; congr 1
          show pmul (f (m + 1)) (pmul y (ypow y m)) = pmul y (pmul (f (m + 1)) (ypow y m))
          rw [← pmul_assoc, pmul_comm (f (m + 1)) y, pmul_assoc]
      rw [hsplit D' P, hsplit D' (fun j => if w₀.testBit j then 1 else 0)]
      have hP0 : P 0 = w₀ ^^^ (if w₀.testBit 0 then 1 else 0) := by
        dsimp only [P]
        rw [ite_eq_left rfl, Nat.testBit_zero]
        by_cases hm : w₀ % 2 = 1
        · simp [hm]
        · have hm0 : w₀ % 2 = 0 := by omega
          simp [hm0]
      have hPsucc : (fun i => P (i + 1)) = (fun i => if w₀.testBit (i + 1) then 1 else 0) :=
        funext fun i => by dsimp only [P]; simp
      rw [hP0, hPsucc, Nat.xor_assoc]
    rw [hsplitP, hbits D w₀ Nat.lt_log2_self]
  obtain ⟨Q, hQ_fin, R0, R1, R2, hdiv⟩ := div_by_F D P hP_fin
  -- Evaluate at y = tau M to prove R0 = R1 = R2 = 0!
  have hR_mod : ∀ M, (pmul R2 (pmul (tau M) (tau M)) ^^^ pmul R1 (tau M) ^^^ R0) % 2 ^ M = 0 := by
    intro M
    let N := M
    have h2N : (w₀ ^^^ evalPoly w₀ (tau (2 * N))) % 2 ^ (2 * N) = 0 :=
      survive_implies_eval_tau hsurv N
    have hstab : tau (2 * N) % 2 ^ M = tau M % 2 ^ M := by
      have aux : ∀ k, tau (M + k) % 2 ^ M = tau M % 2 ^ M := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          have hst := (tau_stable_and_root (M + k)).1
          have hdiv' : 2 ^ M ∣ 2 ^ (M + k) := Nat.pow_dvd_pow 2 (by omega)
          rw [show M + (k + 1) = (M + k) + 1 by omega, ← Nat.mod_mod_of_dvd (tau (M + k + 1)) hdiv',
            hst, Nat.mod_mod_of_dvd _ hdiv', ih]
      have e := aux M
      rwa [show M + M = 2 * N by omega] at e
    have hM_eval : (w₀ ^^^ evalPoly w₀ (tau M)) % 2 ^ M = 0 := by
      have hdiv' : 2 ^ M ∣ 2 ^ (2 * N) := Nat.pow_dvd_pow 2 (by omega)
      have h1 : (w₀ ^^^ evalPoly w₀ (tau (2 * N))) % 2 ^ M = 0 := by
        rw [← Nat.mod_mod_of_dvd _ hdiv', h2N, Nat.zero_mod]
      have heval_congr : ∀ a b₁ b₂ K, b₁ % 2 ^ K = b₂ % 2 ^ K →
          evalPoly a b₁ % 2 ^ K = evalPoly a b₂ % 2 ^ K := by
        intro a b₁ b₂ K hb
        induction a using Nat.strongRecOn with
        | ind a iha =>
          by_cases ha : a = 0
          · subst ha; simp [evalPoly_zero]
          · rw [evalPoly_step ha b₁, evalPoly_step ha b₂, xor_mod_two_pow,
              xor_mod_two_pow (a := if a % 2 = 1 then 1 else 0),
              pmul_mod_two_pow b₁, hb, iha (a / 2) (by omega), ← pmul_mod_two_pow b₂]
      rw [xor_mod_two_pow, ← heval_congr w₀ (tau (2 * N)) (tau M) M hstab, ← xor_mod_two_pow]
      exact h1
    -- Evaluate both sides of `hdiv` via `evalBiv · (D + 3) (tau M)`!
    let Rfun : Nat → Nat := fun j => if j = 0 then R0 else if j = 1 then R1 else if j = 2 then R2 else 0
    have hev_lhs : evalBiv (fun j => P j <<< (2 * D)) (D + 3) (tau M) =
        (w₀ ^^^ evalPoly w₀ (tau M)) <<< (2 * D) := by
      rw [evalBiv_shiftLeft]
      have hpad : ∀ k, evalBiv P (D + k) (tau M) = evalBiv P D (tau M) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          show evalBiv P (D + k) (tau M) ^^^ pmul (P (D + k)) (ypow (tau M) (D + k)) = _
          rw [ih, hP_fin (D + k) (by omega), pmul_zero_left, Nat.xor_zero]
      rw [hpad 3, hP_eval]
    have hev_R : evalBiv Rfun (D + 3) (tau M) =
        pmul R2 (pmul (tau M) (tau M)) ^^^ pmul R1 (tau M) ^^^ R0 := by
      have hpadR : ∀ k, evalBiv Rfun (3 + k) (tau M) = evalBiv Rfun 3 (tau M) := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
          show evalBiv Rfun (3 + k) (tau M) ^^^ pmul (Rfun (3 + k)) (ypow (tau M) (3 + k)) = _
          rw [ih]; dsimp only [Rfun]
          simp [show 3 + k ≠ 1 by omega, show 3 + k ≠ 2 by omega, pmul_zero_left]
      rw [show D + 3 = 3 + D by omega, hpadR D]
      show ((0 ^^^ pmul R0 1) ^^^ pmul R1 (pmul (tau M) 1)) ^^^ pmul R2 (pmul (tau M) (pmul (tau M) 1)) = _
      simp only [Nat.zero_xor, pmul_one_right]
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_xor]
      generalize R0.testBit k = a; generalize (pmul R1 (tau M)).testBit k = b
      generalize (pmul R2 (pmul (tau M) (tau M))).testBit k = c
      cases a <;> cases b <;> cases c <;> rfl
    have hev_eq : (w₀ ^^^ evalPoly w₀ (tau M)) <<< (2 * D) =
        pmul (evalBiv Q D (tau M)) (evalF (tau M)) ^^^
        (pmul R2 (pmul (tau M) (tau M)) ^^^ pmul R1 (tau M) ^^^ R0) := by
      rw [← hev_lhs, ← evalBiv_mulF Q D (tau M) hQ_fin, ← hev_R, ← evalBiv_xor]
      have hfun : (fun j => P j <<< (2 * D)) = (fun j => mulF Q j ^^^ Rfun j) := funext hdiv
      rw [hfun]
    have hL0 : ((w₀ ^^^ evalPoly w₀ (tau M)) <<< (2 * D)) % 2 ^ M = 0 := by
      rw [shiftLeft_mod_two_pow, hM_eval, Nat.zero_shiftLeft, Nat.zero_mod]
    have hQF0 : pmul (evalBiv Q D (tau M)) (evalF (tau M)) % 2 ^ M = 0 := by
      rw [pmul_mod_two_pow, evalF_tau M, pmul_zero_right, Nat.zero_mod]
    rw [hev_eq, xor_mod_two_pow, hQF0, Nat.zero_xor, Nat.mod_mod] at hL0
    exact hL0
  obtain ⟨hR0, hR1, hR2⟩ := quad_vanish_tau hR_mod
  have hdiv0 : ∀ j, P j <<< (2 * D) = mulF Q j := fun j => by
    have := hdiv j
    rw [hR0, hR1, hR2] at this
    simpa using this
  -- Strip `<<< (2 * D)` using `mulF_strip_shift`!
  obtain ⟨Q₀, hQ0_zero, hPQ0⟩ := mulF_strip_shift (2 * D) P Q hdiv0
  have hQ0_fin : ∀ j, D ≤ j → Q₀ j = 0 := fun j hj => hQ0_zero j (hQ_fin j hj)
  -- Leading-x cross-term contradiction: Q₀ must be identically 0!
  have hQ0_all : ∀ j, Q₀ j = 0 := by
    refine Classical.byContradiction fun hne => ?_
    have hex : ∃ j, j < D ∧ Q₀ j ≠ 0 := by
      refine Classical.byContradiction fun hno => hne fun j => ?_
      by_cases hj : j < D
      · exact Classical.byContradiction fun h => hno ⟨j, hj, h⟩
      · exact hQ0_fin j (by omega)
    obtain ⟨j₀, hj₀, hne₀, hmax⟩ := exists_max_log2 D hex
    let d := Nat.log2 (Q₀ j₀)
    have hbit_lt : ∀ j k, d < k → (Q₀ j).testBit k = false := by
      intro j k hk
      by_cases hj : j < D
      · by_cases h0 : Q₀ j = 0
        · rw [h0, Nat.zero_testBit]
        · have hle : Nat.log2 (Q₀ j) ≤ d := hmax j hj h0
          apply Nat.testBit_lt_two_pow
          have h1 : Q₀ j < 2 ^ (Nat.log2 (Q₀ j) + 1) := Nat.lt_log2_self
          have h2 : 2 ^ (Nat.log2 (Q₀ j) + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
      · rw [hQ0_fin j (by omega), Nat.zero_testBit]
    -- At y-index `j₀ + 2` and x-bit `d + 3`: `mulF Q₀ (j₀ + 2)` has bit `d + 3` equal to `true`!
    have hmul_true : (mulF Q₀ (j₀ + 2)).testBit (d + 3) = true := by
      unfold mulF
      rw [ite_eq_left (by omega : 2 ≤ j₀ + 2), ite_eq_left (by omega : 1 ≤ j₀ + 2),
        show j₀ + 2 - 2 = j₀ by omega, show j₀ + 2 - 1 = j₀ + 1 by omega,
        pmul_three, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
      have ht3 : (if 3 ≤ j₀ + 2 then Q₀ (j₀ + 2 - 3) <<< 2 else 0).testBit (d + 3) = false := by
        by_cases hc : 3 ≤ j₀ + 2
        · simp only [hc, ↓reduceIte, Nat.testBit_shiftLeft, show d + 3 ≥ 2 by omega, decide_true,
            Bool.true_and, show d + 3 - 2 = d + 1 by omega]
          exact hbit_lt _ (d + 1) (by omega)
        · simp [hc]
      have ht2 : (Q₀ j₀ <<< 3).testBit (d + 3) = true := by
        simp only [Nat.testBit_shiftLeft, show d + 3 ≥ 3 by omega, decide_true, Bool.true_and,
          show d + 3 - 3 = d by omega]
        exact Nat.testBit_log2 hne₀
      have ht1 : (Q₀ (j₀ + 1) ^^^ (Q₀ (j₀ + 1) <<< 1)).testBit (d + 3) = false := by
        simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, show d + 3 ≥ 1 by omega, decide_true,
          Bool.true_and, show d + 3 - 1 = d + 2 by omega]
        rw [hbit_lt _ (d + 3) (by omega), hbit_lt _ (d + 2) (by omega)]; rfl
      have ht0 : (Q₀ (j₀ + 2) <<< 1).testBit (d + 3) = false := by
        simp only [Nat.testBit_shiftLeft, show d + 3 ≥ 1 by omega, decide_true, Bool.true_and,
          show d + 3 - 1 = d + 2 by omega]
        exact hbit_lt _ (d + 2) (by omega)
      rw [ht3, ht2, ht1, ht0]; rfl
    -- Yet `P (j₀ + 2) ≤ 1`, so bit `d + 3 ≥ 3` of `P (j₀ + 2)` is `false`!
    have hP_false : (P (j₀ + 2)).testBit (d + 3) = false := by
      dsimp only [P]
      simp only [show j₀ + 2 ≠ 0 by omega, ↓reduceIte]
      have hlt : (if w₀.testBit (j₀ + 2) then (1 : Nat) else 0) < 2 ^ (d + 3) := by
        have hp : 2 ≤ 2 ^ (d + 3) := by
          have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 1 ≤ d + 3 by omega)
          exact this
        cases w₀.testBit (j₀ + 2) <;> simp <;> omega
      exact Nat.testBit_lt_two_pow hlt
    rw [← hPQ0 (j₀ + 2), hP_false] at hmul_true
    exact Bool.noConfusion hmul_true
  -- Since `Q₀ = 0`, `P = 0`, contradicting `w₀ ≥ 4` (which has bit `Nat.log2 w₀ ≥ 2` equal to `true`)!
  have hlog2 : 2 ≤ Nat.log2 w₀ := (Nat.le_log2 (by omega)).mpr (by omega)
  have hPlog : P (Nat.log2 w₀) = 0 := by
    rw [hPQ0 (Nat.log2 w₀)]; unfold mulF; simp [hQ0_all, pmul_zero_right]
  dsimp only [P] at hPlog
  rw [ite_eq_right (by omega), Nat.testBit_log2 (by omega)] at hPlog
  simp at hPlog

end Rule30CABarriers
end Ruliology.CellularAutomata
