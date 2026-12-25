module

public import Ruliology.CellularAutomata.Rule30UniversalRadixAutomaticity
public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30Problem3Bounds
public import Ruliology.CellularAutomata.Rule30SuperluminalWaves
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30LeftAntiPeriod
public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30WhiteSpacing
public import Ruliology.CellularAutomata.Rule30SettledBarrierEffective
public import Ruliology.CellularAutomata.Rule30FrontLaw
public import Ruliology.CellularAutomata.Rule30CrossingSequences
public import Ruliology.CellularAutomata.Rule30PeriodTwoLadder

@[expose] public section

/-!
# Rule 30 curves at logarithmic depth

Row `n` of the single seed spans the sites `-n, …, n`. With `ℓ = bitLen n`, read the cell `ℓ` sites
in from one edge of row `n`: `eastCurve n = R ℓ n`, the cell at site `n - ℓ`, and
`westCurve n = D ℓ n`, the cell at site `ℓ - n`. Every fixed diagonal is computed in constant or
logarithmic time. A depth that grows with the bit length is not.

* `eastCurve_encodes_center`: `eastCurve (2 ^ (ℓ - 1) + ℓ) = center ℓ` for `ℓ ≥ 4`.
* `bounded_depth_of_automatic`, `unbounded_depth_not_automatic`: for a depth `g` with `g ℓ ≤ ℓ`, the
  cell `g (bitLen n)` sites in from the right edge of row `n` is automatic in some base only if `g`
  is bounded. So `eastCurve` is automatic in no base (`not_isRadixAutomatic_eastCurve`).
* `eastCurve_every_scale`: let a machine of `Rule30Problem3` compute `eastCurve` within `T` steps.
  For every `L` and `m ≥ 2` some `k` with `m ≤ k < 2 * m` has
  `(L + 1) * (m - 2 * geomSum (q + 1) L) ≤ T (foolingInput k)`, where `foolingInput k` has bit
  length `2 * k`. With `L + 1` about `log_(q + 1) (m / 4)` this is of order `ℓ log ℓ` on some input
  of every bit length range `[2 m, 4 m)`.
* `eastCurve_not_linear`: no such machine runs within `C * bitLen n + C` steps.
* `not_isRadixAutomatic_westCurve`: `westCurve` is not `2`-automatic.

The proofs pump zero digits between the low digits and the high part of an input
(`finite_radix_kernel_pumps_zeros`). In the east, diagonal `j` enters the light cone at tick
`(j + 1) / 2` (`Rule30RightPeriods.R_first_black`), below its period `2 ^ ((2 * j + 1) / 3)`, so two
pumped inputs that read the same give two depths with the same first black tick. For the time bound
the inputs `k + 2 ^ (2 * k - 1)` form a dyadic fooling set at each cut between `m` and `2 * m`, and
`Rule30CrossingSequences.fooling_set_crossing_lower_bound` applies. In the west, a period `2 ^ e`
of one diagonal passes to the pumped depths and meets `Rule30LeftAntiPeriod.D_pair_period_bound`.

The time bound is for the moving site `n - bitLen n`. Nothing here bounds the time to compute the
centre column itself.
-/

namespace Ruliology.CellularAutomata.Rule30LogDepthCurves

open Ruliology.CellularAutomata.Rule30Diagonals Ruliology.CellularAutomata.Rule30RightPeriods
open Ruliology.CellularAutomata.Rule30UniversalRadixAutomaticity (IsRadixAutomatic HasFiniteRadixKernel)
open Ruliology.CellularAutomata.Rule30Problem3Bounds (bitLen lt_two_pow_bitLen
  two_pow_le_of_lt_bitLen bitLen_pos two_pow_bitLen_pred_le bitLen_add_two_pow bitLen_add_two_pow_mul
  bitLen_mono bitLen_pow_le bitLen_four_mul exists_mul_add_lt_two_pow two_mul_le_two_pow)
open Ruliology.CellularAutomata.Rule30SuperluminalWaves (fact fact_pos dvd_fact)
open Ruliology.CellularAutomata.Rule30Jen (cell)

/-! ### Pumping zero digits -/

section Pump

variable {b : Nat} (hb : 2 ≤ b) {m : Nat} (G : Fin (m + 1) → Nat → Bool)
  (tr : Fin (m + 1) → Fin b → Fin (m + 1))

/-- The kernel state after reading the `a` lowest base-`b` digits of `t`. -/
private def readDigits : Fin (m + 1) → Nat → Nat → Fin (m + 1)
  | s, _, 0 => s
  | s, t, a + 1 => readDigits (tr s ⟨t % b, Nat.mod_lt t (by omega)⟩) (t / b) a

/-- The kernel state after reading `z` zero digits. -/
private def readZeros : Fin (m + 1) → Nat → Fin (m + 1)
  | s, 0 => s
  | s, z + 1 => readZeros (tr s ⟨0, by omega⟩) z

variable {G tr}

private theorem kernel_read_low_digits (law : ∀ s (d : Fin b) n, G s (b * n + d.val) = G (tr s d) n) :
    ∀ (a : Nat) (s : Fin (m + 1)) (t u : Nat), t < b ^ a →
      G s (t + b ^ a * u) = G (readDigits hb tr s t a) u
  | 0, s, t, u, h => by
    have : t = 0 := by simp at h; omega
    subst this; simp [readDigits]
  | a + 1, s, t, u, h => by
    have hb0 : 0 < b := by omega
    have e : t + b ^ (a + 1) * u = b * (t / b + b ^ a * u) + t % b := by
      rw [Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm b (b ^ a)]
      have := Nat.div_add_mod t b; omega
    rw [e]
    have := law s ⟨t % b, Nat.mod_lt t hb0⟩ (t / b + b ^ a * u)
    simp only at this
    rw [this, kernel_read_low_digits law a _ (t / b) u (by
      rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h))]
    rfl

private theorem readZeros_add : ∀ (a c : Nat) (s : Fin (m + 1)),
    readZeros hb tr s (a + c) = readZeros hb tr (readZeros hb tr s a) c
  | 0, c, s => by simp [readZeros]
  | a + 1, c, s => by
    rw [show a + 1 + c = (a + c) + 1 by omega, readZeros, readZeros, readZeros_add a c]

private theorem readDigits_zero_eq_readZeros : ∀ (z : Nat) (s : Fin (m + 1)),
    readDigits hb tr s 0 z = readZeros hb tr s z
  | 0, s => rfl
  | z + 1, s => by
    simp only [readDigits, readZeros, Nat.zero_mod, Nat.zero_div]
    exact readDigits_zero_eq_readZeros z _

/-- From `m + 1` zeros on, `fact (m + 1)` more zeros change nothing. -/
private theorem readZeros_add_fact (s : Fin (m + 1)) :
    ∀ z, m + 1 ≤ z → readZeros hb tr s (z + fact (m + 1)) = readZeros hb tr s z := by
  have hcoll : ∃ i j, i < j ∧ j < m + 2 ∧ readZeros hb tr s i = readZeros hb tr s j := by
    refine Classical.byContradiction fun h => ?_
    have := Rule30LeftUnbounded.pigeonhole (m + 1) (m + 2) (fun i => (readZeros hb tr s i).val)
      (fun i _ => (readZeros hb tr s i).isLt) (fun i j hi hj hf => by
        rcases Nat.lt_trichotomy i j with h1 | h1 | h1
        · exact absurd ⟨i, j, h1, hj, Fin.ext hf⟩ h
        · exact h1
        · exact absurd ⟨j, i, h1, hi, (Fin.ext hf).symm⟩ h)
    omega
  obtain ⟨i, j, hij, hj, he⟩ := hcoll
  have step : ∀ z, i ≤ z → readZeros hb tr s (z + (j - i)) = readZeros hb tr s z := by
    intro z hz
    obtain ⟨c, rfl⟩ : ∃ c, z = i + c := ⟨z - i, by omega⟩
    rw [show i + c + (j - i) = j + c by omega, readZeros_add, readZeros_add, he]
  have mul : ∀ c z, i ≤ z → readZeros hb tr s (z + c * (j - i)) = readZeros hb tr s z := by
    intro c
    induction c with
    | zero => intro z _; simp
    | succ c ih =>
      intro z hz
      rw [show z + (c + 1) * (j - i) = (z + c * (j - i)) + (j - i) by
        rw [Nat.succ_mul]; omega, step _ (by omega), ih z hz]
  intro z hz
  obtain ⟨c, hc⟩ := dvd_fact (p := j - i) (n := m + 1) (by omega) (by omega)
  rw [hc, Nat.mul_comm, mul c z (by omega)]

end Pump

/-- If `f` has a finite base-`b` kernel, there are `N` and `P > 0` such that a run of at least `N`
zero digits between the low digits `t < b ^ a` and a high part `u` can be lengthened by any
multiple of `P`. -/
theorem finite_radix_kernel_pumps_zeros {b : Nat} (hb : 2 ≤ b) {f : Nat → Bool}
    (hf : HasFiniteRadixKernel b hb f) :
    ∃ N P, 0 < P ∧ ∀ a t z c u, t < b ^ a → N ≤ z →
      f (t + b ^ (a + z + c * P) * u) = f (t + b ^ (a + z) * u) := by
  obtain ⟨m, init, G, tr, hinit, law⟩ := hf
  refine ⟨m + 1, fact (m + 1), fact_pos _, fun a t z c u ht hz => ?_⟩
  have key : ∀ w, f (t + b ^ (a + w) * u) =
      G (readZeros hb tr (readDigits hb tr init t a) w) u := by
    intro w
    rw [← hinit, Nat.pow_add, Nat.mul_assoc, kernel_read_low_digits hb law a _ t _ ht]
    have := kernel_read_low_digits hb law w (readDigits hb tr init t a) 0 u (Nat.pow_pos (by omega))
    rw [Nat.zero_add] at this
    rw [this, readDigits_zero_eq_readZeros]
  have hc : ∀ c, readZeros hb tr (readDigits hb tr init t a) (z + c * fact (m + 1)) =
      readZeros hb tr (readDigits hb tr init t a) z := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show z + (c + 1) * fact (m + 1) = (z + c * fact (m + 1)) + fact (m + 1) by
        rw [Nat.succ_mul]; omega, readZeros_add_fact hb _ _ (by omega), ih]
  rw [show a + z + c * fact (m + 1) = a + (z + c * fact (m + 1)) by omega, key, key, hc]

/-! ### The eastern curve -/

/-- The cell `bitLen n` sites in from the right edge of row `n`. -/
def eastCurve (n : Nat) : Bool := R (bitLen n) n

theorem eastCurve_add_two_pow {k t : Nat} (hk : 3 ≤ k) (ht : t < 2 ^ k) :
    eastCurve (t + 2 ^ k) = R (k + 1) t := by
  unfold eastCurve
  rw [bitLen_add_two_pow ht]
  exact (per_upper (k + 1) (by omega)).pow_mono (by omega) t

/-- The eastern curve passes through the centre column and the cells to its right:
`eastCurve (2 ^ (ℓ - 1) + ℓ + x) = cell (ℓ + x) x`. -/
theorem eastCurve_cell {l x : Nat} (hl : 4 ≤ l) (hx : l + x < 2 ^ (l - 1)) :
    eastCurve (2 ^ (l - 1) + (l + x)) = cell (l + x) x := by
  have := eastCurve_add_two_pow (k := l - 1) (t := l + x) (by omega) hx
  rw [Nat.add_comm, this, show l - 1 + 1 = l by omega]
  unfold R; exact cell_congr (by omega)

/-- The eastern curve encodes the centre column: `eastCurve (2 ^ (ℓ - 1) + ℓ) = center ℓ`. -/
theorem eastCurve_encodes_center {l : Nat} (hl : 4 ≤ l) :
    eastCurve (2 ^ (l - 1) + l) = Rule30Prize.center l := by
  have := eastCurve_cell (x := 0) hl (by have := two_mul_le_two_pow (l - 1) (by omega); omega)
  simpa [Rule30Prize.center] using this

/-! ### Any depth -/

/-- The cell `g (bitLen n)` sites in from the right edge of row `n`. -/
def eastCurveAt (g : Nat → Nat) (n : Nat) : Bool := R (g (bitLen n)) n

/-- On an input `t + 2 ^ E * x` with `2 ^ E` above the period of the diagonal read, the curve reads
the low part `t`. -/
private theorem eastCurveAt_add_two_pow_mul {g : Nat → Nat} (cap : ∀ l, g l ≤ l) {t E x : Nat}
    (lo : t < 2 ^ E) (pos : 1 ≤ x) (room : 2 * bitLen x + 1 ≤ E) :
    eastCurveAt g (t + 2 ^ E * x) = R (g (E + bitLen x)) t := by
  unfold eastCurveAt
  rw [bitLen_add_two_pow_mul lo pos]
  by_cases big : 2 ≤ g (E + bitLen x)
  · have := cap (E + bitLen x)
    have hp := ((per_upper (g (E + bitLen x)) big).pow_mono (b := E) (by omega)).mul x
    rw [Nat.mul_comm]; exact hp t
  rcases (show g (E + bitLen x) = 0 ∨ g (E + bitLen x) = 1 by omega) with hz | ho
  · rw [hz, R_zero, R_zero]
  · rw [ho, show E = E - 1 + 1 by omega, Nat.mul_comm (2 ^ (E - 1 + 1))]
    exact ((per_one (E - 1)).mul x) t

/-- Automaticity in any base bounds the depth: if `g ℓ ≤ ℓ` and the cell `g (bitLen n)` sites in
from the right edge of row `n` is `b`-automatic, then `g` is bounded. The depth need not be
monotone. -/
theorem bounded_depth_of_automatic {b : Nat} (hb : 2 ≤ b) {g : Nat → Nat}
    (cap : ∀ l, g l ≤ l) (automatic : IsRadixAutomatic b hb (eastCurveAt g)) :
    ∃ C, ∀ l, g l ≤ C := by
  obtain ⟨N, P, hP, shift⟩ := finite_radix_kernel_pumps_zeros hb
    ((Rule30UniversalRadixAutomaticity.finite_radix_kernel_characterization_for_all_bases
      b hb (eastCurveAt g)).1.1 automatic)
  let B := bitLen b
  let C := (1 + N + 2 * P) * B + 1
  obtain ⟨W, large⟩ := exists_mul_add_lt_two_pow (3 * B + 1) (3 * C + 5)
  let first := fun l => (g l + 1) / 2
  have repeatEarlier (l : Nat) (size : 2 ^ W ≤ l) : ∃ l' < l, first l' = first l := by
    have pos : 1 ≤ l := Nat.le_trans (Nat.one_le_two_pow) size
    let w := bitLen l - 1
    have floor : 2 ^ w ≤ l := two_pow_bitLen_pred_le pos
    have ceiling : l < 2 ^ (w + 1) := by
      rw [show w + 1 = bitLen l by have := bitLen_pos pos; omega]
      exact lt_two_pow_bitLen l
    have ge : W ≤ w := by
      apply Nat.le_of_not_lt
      intro h
      exact Nat.not_lt_of_ge
        (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show w + 1 ≤ W by omega)) size) ceiling
    let a := w + 1
    let x := b ^ (a + N)
    let y := b ^ (a + N + 2 * P)
    have hx : 1 ≤ x := Nat.pow_pos (by omega)
    have hy : 1 ≤ y := Nat.pow_pos (by omega)
    have hxy : 4 * x ≤ y := by
      change 4 * b ^ (a + N) ≤ b ^ (a + N + 2 * P)
      rw [Nat.pow_add b (a + N) (2 * P), Nat.mul_comm 4]
      apply Nat.mul_le_mul_left
      have h1 : 2 ^ 2 ≤ 2 ^ (2 * P) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (2 * P) ≤ b ^ (2 * P) := Nat.pow_le_pow_left hb _
      exact Nat.le_trans h1 h2
    have growth : bitLen x + 2 ≤ bitLen y :=
      Nat.le_trans (Nat.le_of_eq (bitLen_four_mul hx).symm) (bitLen_mono hxy)
    have ysmall : bitLen y ≤ w * B + C := by
      have le := bitLen_pow_le b (a + N + 2 * P)
      rw [show a + N + 2 * P = w + (1 + N + 2 * P) by dsimp [a]; omega, Nat.add_mul] at le
      simpa [y, a, B, C, Nat.add_assoc] using le
    have plenty : 3 * bitLen y + w + 5 ≤ l := by
      have h := Nat.lt_of_lt_of_le (large w ge) floor
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at h
      have h' := Nat.mul_le_mul_left 3 ysmall
      rw [Nat.mul_add, Nat.mul_left_comm 3 w] at h'
      have e : 3 * B * w = w * (3 * B) := Nat.mul_comm _ _
      rw [← Nat.mul_assoc, e] at h
      omega
    let E := l - bitLen y
    have Ey : E + bitLen y = l := by dsimp [E]; omega
    have xsm : E + bitLen x < l := by omega
    let l' := E + bitLen x
    refine ⟨l', xsm, first_black_eq_of_agree ?_⟩
    intro t ht
    have top : t ≤ l := by
      have h1 := cap l'
      have h2 := cap l
      dsimp [first, l'] at *
      omega
    have ht2 : t < 2 ^ (w + 1) := Nat.lt_of_le_of_lt top ceiling
    have htE : t < 2 ^ E := Nat.lt_of_lt_of_le ht2
      (Nat.pow_le_pow_right (by decide) (by dsimp [E]; omega))
    have hta : t < b ^ a := Nat.lt_of_lt_of_le ht2 (Nat.pow_le_pow_left hb _)
    have left := eastCurveAt_add_two_pow_mul cap htE hx (by dsimp [E]; omega)
    have right := eastCurveAt_add_two_pow_mul cap htE hy (by dsimp [E]; omega)
    have h := shift a t N 2 (2 ^ E) hta (Nat.le_refl _)
    rw [Nat.mul_comm (b ^ (a + N + 2 * P)), Nat.mul_comm (b ^ (a + N)), right, left, Ey] at h
    exact h.symm
  have bound : ∀ l, first l ≤ 2 ^ W := by
    intro l
    induction l using Nat.strongRecOn with
    | ind l ih =>
      by_cases size : 2 ^ W ≤ l
      · obtain ⟨l', lt, eq⟩ := repeatEarlier l size
        exact eq ▸ ih l' lt
      · have h := cap l
        dsimp [first]
        omega
  refine ⟨2 * 2 ^ W, fun l => ?_⟩
  have h := bound l
  dsimp [first] at h
  omega

/-- An unbounded depth `g ℓ ≤ ℓ` gives a curve automatic in no base. -/
theorem unbounded_depth_not_automatic {b : Nat} (hb : 2 ≤ b) {g : Nat → Nat}
    (cap : ∀ l, g l ≤ l) (unbounded : ∀ C, ∃ l, C < g l) :
    ¬ IsRadixAutomatic b hb (eastCurveAt g) := by
  intro h
  obtain ⟨C, H⟩ := bounded_depth_of_automatic hb cap h
  obtain ⟨l, lt⟩ := unbounded C
  exact (Nat.not_lt_of_ge (H l)) lt

/-- The eastern curve is automatic in no base. -/
theorem not_isRadixAutomatic_eastCurve {b : Nat} (hb : 2 ≤ b) :
    ¬ IsRadixAutomatic b hb eastCurve :=
  unbounded_depth_not_automatic (g := id) hb (fun _ => Nat.le_refl _)
    (fun C => ⟨C + 1, Nat.lt_succ_self C⟩)

/-! ### Every scale, in the prize's model -/

section EveryScale

open Ruliology.CellularAutomata.Rule30Problem3 (Machine Computes Machine.init)
open Ruliology.CellularAutomata.Rule30CrossingSequences (crossingSeq geomSum IsDyadicFoolingSet
  fooling_set_crossing_lower_bound sum_crossings_le_steps sumNat NoDup noDup_filter
  succ_mul_long_le_sumNat)
open Ruliology.CellularAutomata.Rule30PeriodTwoLadder (sumBelow sumBelow_const sumBelow_comm
  sumBelow_le_sumBelow exists_le_of_mul_le_sumBelow)

/-- The inputs of the fooling family: `foolingInput k = k + 2 ^ (2 * k - 1)`, of bit length
`2 * k`. -/
def foolingInput (k : Nat) : Nat := k + 2 ^ (2 * k - 1)

private theorem eastCurve_add_two_pow_odd {k j : Nat} (hj : 2 ≤ j) (hk : k < 2 ^ (2 * j - 1)) :
    eastCurve (k + 2 ^ (2 * j - 1)) = R (2 * j) k := by
  rw [eastCurve_add_two_pow (by omega) hk, show 2 * j - 1 + 1 = 2 * j by omega]

/-- Each input of the family reads the first black tick of its diagonal. -/
theorem eastCurve_foolingInput {k : Nat} (hk : 2 ≤ k) : eastCurve (foolingInput k) = true := by
  unfold foolingInput
  rw [eastCurve_add_two_pow_odd hk
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega)))]
  have := R_half (j := 2 * k) (by omega)
  rwa [show (2 * k + 1) / 2 = k by omega] at this

/-- The pairs `(k, 2 ^ (2 * k - 2 - c))` for `k = m, …, m + i - 1`: the inputs of the family split
at the cut `c`. -/
private def foolingPairs (m c : Nat) : Nat → List (Nat × Nat)
  | 0 => []
  | i + 1 => (m + i, 2 ^ (2 * (m + i) - 2 - c)) :: foolingPairs m c i

private theorem mem_foolingPairs {m c : Nat} : ∀ {i : Nat} {p : Nat × Nat}, p ∈ foolingPairs m c i →
    ∃ j, j < i ∧ p = (m + j, 2 ^ (2 * (m + j) - 2 - c))
  | 0, p, h => by simp [foolingPairs] at h
  | i + 1, p, h => by
    simp only [foolingPairs, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨i, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_foolingPairs h; exact ⟨j, by omega, rfl⟩

private theorem noDup_foolingPairs (m c : Nat) : ∀ i, NoDup (foolingPairs m c i)
  | 0 => trivial
  | i + 1 => ⟨fun h => by
      obtain ⟨j, hj, e⟩ := mem_foolingPairs h
      have := congrArg Prod.fst e; simp at this; omega, noDup_foolingPairs m c i⟩

private theorem length_foolingPairs (m c : Nat) : ∀ i, (foolingPairs m c i).length = i
  | 0 => rfl
  | i + 1 => by simp [foolingPairs, length_foolingPairs m c i]

private theorem foolingPair_value {m c j : Nat} (hc : c + 2 ≤ 2 * (m + j)) :
    (m + j) + 2 ^ (c + 1) * 2 ^ (2 * (m + j) - 2 - c) = foolingInput (m + j) := by
  unfold foolingInput; rw [← Nat.pow_add]; congr 2; omega

/-- At every cut `c` with `2 * m ≤ 2 ^ (c + 1)` and `c + 2 ≤ 2 * m`, every sublist of the pairs is a
dyadic fooling set for `eastCurve`. -/
private theorem isDyadicFoolingSet_foolingPairs {m c : Nat} (hm : 2 ≤ m) (hlo : 2 * m ≤ 2 ^ (c + 1))
    (hhi : c + 2 ≤ 2 * m) (q : (Nat × Nat) → Bool) :
    IsDyadicFoolingSet eastCurve c ((foolingPairs m c m).filter q) := by
  refine ⟨noDup_filter q (noDup_foolingPairs m c m), fun p hp => ?_, fun p1 p2 hp1 hp2 hne _ => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_foolingPairs (List.mem_filter.1 hp).1
    exact ⟨by omega, Nat.one_le_two_pow⟩
  · obtain ⟨j1, hj1, rfl⟩ := mem_foolingPairs (List.mem_filter.1 hp1).1
    obtain ⟨j2, hj2, rfl⟩ := mem_foolingPairs (List.mem_filter.1 hp2).1
    simp only
    rw [foolingPair_value (by omega), foolingPair_value (by omega), eastCurve_foolingInput (by omega),
      eastCurve_foolingInput (by omega)]
    have hne' : j1 ≠ j2 := fun h => hne (by rw [h])
    have e1 : m + j1 + 2 ^ (c + 1) * 2 ^ (2 * (m + j2) - 2 - c) =
        (m + j1) + 2 ^ (2 * (m + j2) - 1) := by
      rw [← Nat.pow_add]; congr 2; omega
    have e2 : m + j2 + 2 ^ (c + 1) * 2 ^ (2 * (m + j1) - 2 - c) =
        (m + j2) + 2 ^ (2 * (m + j1) - 1) := by
      rw [← Nat.pow_add]; congr 2; omega
    rw [e1, e2]
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · left
      rw [eastCurve_add_two_pow_odd (by omega) (Nat.lt_of_lt_of_le (show m + j1 < 2 * m by omega)
        (Nat.le_trans hlo (Nat.pow_le_pow_right (by decide) (by omega)))), R_lt (by omega)]
      decide
    · right
      rw [eastCurve_add_two_pow_odd (by omega) (Nat.lt_of_lt_of_le (show m + j2 < 2 * m by omega)
        (Nat.le_trans hlo (Nat.pow_le_pow_right (by decide) (by omega)))), R_lt (by omega)]
      decide

private theorem sumNat_foolingPairs {m c : Nat} (g : Nat × Nat → Nat) : ∀ i,
    sumNat ((foolingPairs m c i).map g) = sumBelow (fun j => g (m + j, 2 ^ (2 * (m + j) - 2 - c))) i
  | 0 => rfl
  | i + 1 => by
    simp only [foolingPairs, List.map_cons, sumNat, sumBelow]
    rw [sumNat_foolingPairs g i]; omega

/-- The cuts `c₀, …, c₀ + i - 1`. -/
private def consecutiveCuts (c0 : Nat) : Nat → List Int
  | 0 => []
  | i + 1 => ((c0 + i : Nat) : Int) :: consecutiveCuts c0 i

private theorem mem_consecutiveCuts {c0 : Nat} : ∀ {i : Nat} {x : Int}, x ∈ consecutiveCuts c0 i →
    x < ((c0 + i : Nat) : Int)
  | 0, x, h => by simp [consecutiveCuts] at h
  | i + 1, x, h => by
    simp only [consecutiveCuts, List.mem_cons] at h
    rcases h with rfl | h
    · omega
    · have := mem_consecutiveCuts h; omega

private theorem noDup_consecutiveCuts (c0 : Nat) : ∀ i, NoDup (consecutiveCuts c0 i)
  | 0 => trivial
  | i + 1 => ⟨fun h => by have := mem_consecutiveCuts h; omega, noDup_consecutiveCuts c0 i⟩

private theorem sumNat_consecutiveCuts (c0 : Nat) (g : Int → Nat) : ∀ i,
    sumNat ((consecutiveCuts c0 i).map g) = sumBelow (fun i' => g ((c0 + i' : Nat) : Int)) i
  | 0 => rfl
  | i + 1 => by
    simp only [consecutiveCuts, List.map_cons, sumNat, sumBelow]
    rw [sumNat_consecutiveCuts c0 g i]; omega

/-- Every machine of `Rule30Problem3` computing `eastCurve` within `T` steps takes at least
`(L + 1) * (m - 2 * geomSum (q + 1) L)` steps on one of the `m` inputs `foolingInput k`,
`m ≤ k < 2 * m`, whose bit lengths lie in `[2 * m, 4 * m)`. -/
theorem eastCurve_every_scale {M : Machine} {T : Nat → Nat} (hc : Computes M eastCurve T) (L : Nat)
    {m : Nat} (hm : 2 ≤ m) :
    ∃ k, m ≤ k ∧ k < 2 * m ∧ (L + 1) * (m - 2 * geomSum (M.q + 1) L) ≤ T (foolingInput k) := by
  let cs : Nat → Nat → Nat := fun c n => (crossingSeq (c : Int) (T n) (M.init n)).length
  -- each cut `c = m - 1 + i` bounds the sum over the family
  have percut : ∀ i, i < m → (L + 1) * (m - 2 * geomSum (M.q + 1) L) ≤
      sumBelow (fun j => cs (m - 1 + i) (foolingInput (m + j))) m := by
    intro i hi
    have hlo : 2 * m ≤ 2 ^ (m - 1 + i + 1) :=
      Nat.le_trans (two_mul_le_two_pow m (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hhi : m - 1 + i + 2 ≤ 2 * m := by omega
    let g : Nat × Nat → Nat := fun p =>
      (crossingSeq ((m - 1 + i : Nat) : Int) (T (p.1 + 2 ^ (m - 1 + i + 1) * p.2))
        (M.init (p.1 + 2 ^ (m - 1 + i + 1) * p.2))).length
    have hshort := fooling_set_crossing_lower_bound hc (m - 1 + i)
      ((foolingPairs m (m - 1 + i) m).filter fun p => decide (g p ≤ L)) L
      (isDyadicFoolingSet_foolingPairs hm hlo hhi _)
      (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2)
    have hlong := succ_mul_long_le_sumNat g L (foolingPairs m (m - 1 + i) m)
    rw [length_foolingPairs, sumNat_foolingPairs] at hlong
    have heq : sumBelow (fun j => g (m + j, 2 ^ (2 * (m + j) - 2 - (m - 1 + i)))) m =
        sumBelow (fun j => cs (m - 1 + i) (foolingInput (m + j))) m := by
      congr 1; funext j
      show (crossingSeq _ (T _) (M.init _)).length = (crossingSeq _ (T _) (M.init _)).length
      rw [foolingPair_value (by omega)]
    rw [heq] at hlong
    have : (L + 1) * (m - 2 * geomSum (M.q + 1) L) ≤
        (L + 1) * (m - ((foolingPairs m (m - 1 + i) m).filter fun p => decide (g p ≤ L)).length) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  -- on each input the crossings at the `m` cuts cost at most its time
  have perinput : ∀ j, sumBelow (fun i => cs (m - 1 + i) (foolingInput (m + j))) m ≤
      T (foolingInput (m + j)) := by
    intro j
    have := (sum_crossings_le_steps (consecutiveCuts (m - 1) m) (noDup_consecutiveCuts (m - 1) m)
      (T (foolingInput (m + j))) (M.init (foolingInput (m + j))))
    rw [sumNat_consecutiveCuts] at this
    exact Nat.le_trans this.1 this.2
  have total : m * ((L + 1) * (m - 2 * geomSum (M.q + 1) L)) ≤
      sumBelow (fun j => T (foolingInput (m + j))) m := by
    calc m * ((L + 1) * (m - 2 * geomSum (M.q + 1) L))
        = sumBelow (fun _ => (L + 1) * (m - 2 * geomSum (M.q + 1) L)) m := (sumBelow_const _ m).symm
      _ ≤ sumBelow (fun i => sumBelow (fun j => cs (m - 1 + i) (foolingInput (m + j))) m) m :=
          sumBelow_le_sumBelow m percut
      _ = sumBelow (fun j => sumBelow (fun i => cs (m - 1 + i) (foolingInput (m + j))) m) m :=
          sumBelow_comm (fun i j => cs (m - 1 + i) (foolingInput (m + j))) m m
      _ ≤ sumBelow (fun j => T (foolingInput (m + j))) m :=
          sumBelow_le_sumBelow m (fun j _ => perinput j)
  obtain ⟨j, hj, hT⟩ := exists_le_of_mul_le_sumBelow total (by omega)
  exact ⟨m + j, by omega, by omega, hT⟩

theorem bitLen_foolingInput {k : Nat} (hk : 1 ≤ k) : bitLen (foolingInput k) = 2 * k := by
  unfold foolingInput
  rw [bitLen_add_two_pow
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega)))]
  omega

/-- No machine of `Rule30Problem3` computes `eastCurve` within `C * bitLen n + C` steps. -/
theorem eastCurve_not_linear {M : Machine} {T : Nat → Nat} (hc : Computes M eastCurve T) (C : Nat) :
    ¬ ∀ n, T n ≤ C * bitLen n + C := by
  intro hT
  generalize hG : geomSum (M.q + 1) (8 * C + 8) = G
  obtain ⟨k, hk1, hk2, hk⟩ := eastCurve_every_scale hc (8 * C + 8) (m := 4 * G + C + 2) (by omega)
  rw [hG] at hk
  have hup := hT (foolingInput k)
  rw [bitLen_foolingInput (by omega)] at hup
  generalize hX : 4 * G + C + 2 - 2 * G = X at hk
  have q1 : C * (2 * k) ≤ C * (8 * X) := Nat.mul_le_mul_left _ (by omega)
  have q2 : C * (8 * X) = 8 * (C * X) := Nat.mul_left_comm C 8 X
  have q3 : (8 * C + 8 + 1) * X = 8 * (C * X) + 9 * X := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  omega

end EveryScale

/-! ### The western curve -/

open Ruliology.CellularAutomata.Rule30LeftReset (EvPer whiteCount D_evper_pow_whiteCount)
open Ruliology.CellularAutomata.Rule30FrontLaw (frontBound D_periodic_from_frontBound
  D_period_from_frontBound)
open Ruliology.CellularAutomata.Rule30AgedLeftDiagonals (period_mul)

/-- The cell `bitLen n` sites in from the left edge of row `n`. -/
def westCurve (n : Nat) : Bool := D (bitLen n) n

theorem westCurve_add_two_pow {k t : Nat} (ht : t < 2 ^ k) :
    westCurve (t + 2 ^ k) = D (k + 1) (2 ^ k + t) := by
  unfold westCurve; rw [bitLen_add_two_pow ht, Nat.add_comm t]

/-- If `g` has period `L` beyond `x`, `h` has period `L'` beyond `y`, and they agree on a window of
length `L + L'`, then `h` has period `L` beyond `y`. -/
theorem period_transfer_of_window {g h : Nat → Bool} {x y L L' : Nat} (hL' : 0 < L')
    (hg : ∀ u, g (x + u + L) = g (x + u)) (hh : ∀ u, h (y + u + L') = h (y + u))
    (heq : ∀ u, u < L + L' → g (x + u) = h (y + u)) : ∀ u, h (y + u + L) = h (y + u) := by
  have hm : ∀ m v, h (y + v + L' * m) = h (y + v) := by
    intro m
    induction m with
    | zero => intro v; simp
    | succ m ih =>
      intro v
      rw [show y + v + L' * (m + 1) = y + (v + L' * m) + L' by rw [Nat.mul_succ]; omega, hh,
        show y + (v + L' * m) = y + v + L' * m by omega, ih]
  intro u
  have hu := Nat.mod_add_div u L'
  have hlt := Nat.mod_lt u hL'
  rw [show y + u + L = y + (u % L' + L) + L' * (u / L') by omega,
    show y + u = y + u % L' + L' * (u / L') by omega, hm, hm,
    ← heq _ (by omega), ← heq _ (by omega), show x + (u % L' + L) = x + u % L' + L by omega, hg]

/-- The western diagonals settle early: `frontBound (k + 1) ≤ 2 ^ k` from `k = 12`. -/
theorem frontBound_succ_le_two_pow {k : Nat} (hk : 12 ≤ k) : frontBound (k + 1) ≤ 2 ^ k := by
  have h := Rule30SettledBarrierEffective.frontBound_le_count (m := k + 1) (c := (k + 5) / 6)
    (fun i hi => by have := Rule30WhiteSpacing.whiteCount_bound i; omega)
  generalize hc : (k + 5) / 6 = c at h
  have hb := two_mul_le_two_pow (k - c) (by omega)
  have hsplit : 2 ^ k = 2 ^ c * 2 ^ (k - c) := by rw [← Nat.pow_add]; congr 1; omega
  have hX := Nat.one_le_two_pow (n := c)
  have h1 : (k + 2) * 2 ^ c ≤ 2 ^ k := by
    rw [hsplit, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have h2 : (k + 2) * 2 ^ c = (k + 1) * 2 ^ c + 2 ^ c := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega

/-- One pumping step: a period `2 ^ e` of the western diagonal `k + 1` passes to diagonal
`k + 1 + P`. -/
private theorem westCurve_period_step {N P : Nat} (hP : 0 < P) (hpump : ∀ a t z c u, t < 2 ^ a → N ≤ z →
      westCurve (t + 2 ^ (a + z + c * P) * u) = westCurve (t + 2 ^ (a + z) * u)) {k e : Nat}
    (hk : 6 * (N + P + 8) ≤ k) (he : e + N + 1 ≤ k)
    (hper : ∀ s, frontBound (k + 1) ≤ s → D (k + 1) (s + 2 ^ e) = D (k + 1) s) :
    ∀ s, frontBound (k + 1 + P) ≤ s → D (k + 1 + P) (s + 2 ^ e) = D (k + 1 + P) s := by
  have f1 := frontBound_succ_le_two_pow (k := k) (by omega)
  have f2 := frontBound_succ_le_two_pow (k := k + P) (by omega)
  rw [show k + P + 1 = k + 1 + P by omega] at f2
  have wc := Rule30WhiteSpacing.whiteCount_bound (k + 1 + P)
  have hL1 : 2 ^ e ≤ 2 ^ (k - N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hL2 : 2 ^ whiteCount (k + 1 + P) ≤ 2 ^ (k - N - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hW : 2 ^ (k - N) = 2 * 2 ^ (k - N - 1) := by
    obtain ⟨r, hr⟩ : ∃ r, k - N = r + 1 := ⟨k - N - 1, by omega⟩
    rw [hr, show r + 1 - 1 = r by omega, Nat.pow_succ]; omega
  obtain ⟨T0, hT0⟩ := D_evper_pow_whiteCount (k + 1 + P)
  have base := D_period_from_frontBound hT0
  have tr := period_transfer_of_window (g := D (k + 1)) (h := D (k + 1 + P)) (x := 2 ^ k)
    (y := 2 ^ (k + P)) (L := 2 ^ e) (L' := 2 ^ whiteCount (k + 1 + P)) (Nat.two_pow_pos _)
    (fun u => hper _ (by omega))
    (fun u => base _ (by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ k + P by omega); omega))
    (fun u hu => by
      have hu' : u < 2 ^ (k - N) := by omega
      have h := hpump (k - N) u N 1 1 hu' (Nat.le_refl _)
      rw [show k - N + N = k by omega, Nat.one_mul, Nat.mul_one, Nat.mul_one,
        westCurve_add_two_pow (Nat.lt_of_lt_of_le hu' (Nat.pow_le_pow_right (by decide) (by omega))),
        westCurve_add_two_pow (Nat.lt_of_lt_of_le hu' (Nat.pow_le_pow_right (by decide) (by omega))),
        show k + P + 1 = k + 1 + P by omega] at h
      exact h.symm)
  intro s hs
  have hj := D_periodic_from_frontBound (k + 1 + P)
  have hy : 2 ^ (k + P) ≤ s + 2 ^ (k + 1 + P) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k + P ≤ k + 1 + P by omega); omega
  rw [← hj (s + 2 ^ e) (Nat.le_trans hs (Nat.le_add_right _ _)),
    show s + 2 ^ e + 2 ^ (k + 1 + P) = s + 2 ^ (k + 1 + P) + 2 ^ e by omega]
  have := tr (s + 2 ^ (k + 1 + P) - 2 ^ (k + P))
  rw [show 2 ^ (k + P) + (s + 2 ^ (k + 1 + P) - 2 ^ (k + P)) = s + 2 ^ (k + 1 + P) by omega] at this
  rw [this, hj s hs]

private theorem westCurve_period_iterate {N P : Nat} (hP : 0 < P)
    (hpump : ∀ a t z c u, t < 2 ^ a → N ≤ z →
      westCurve (t + 2 ^ (a + z + c * P) * u) = westCurve (t + 2 ^ (a + z) * u)) {k e : Nat}
    (hk : 6 * (N + P + 8) ≤ k) (he : e + N + 1 ≤ k)
    (hper : ∀ s, frontBound (k + 1) ≤ s → D (k + 1) (s + 2 ^ e) = D (k + 1) s) :
    ∀ i s, frontBound (k + 1 + i * P) ≤ s →
      D (k + 1 + i * P) (s + 2 ^ e) = D (k + 1 + i * P) s := by
  intro i
  induction i with
  | zero => simpa using hper
  | succ i ih =>
    have := westCurve_period_step hP hpump (k := k + i * P) (e := e) (by omega)
      (by have := Nat.zero_le (i * P); omega)
      (by rw [show k + i * P + 1 = k + 1 + i * P by omega]; exact ih)
    rw [show k + i * P + 1 + P = k + 1 + (i + 1) * P by rw [Nat.succ_mul]; omega] at this
    exact this

/-- The western curve is not `2`-automatic. -/
theorem not_isRadixAutomatic_westCurve : ¬ IsRadixAutomatic 2 (Nat.le_refl 2) westCurve := by
  intro hf
  obtain ⟨N, P, hP, hpump⟩ := finite_radix_kernel_pumps_zeros (Nat.le_refl 2)
    (((Rule30UniversalRadixAutomaticity.finite_radix_kernel_characterization_for_all_bases 2
      (Nat.le_refl 2) westCurve).1).1 hf)
  generalize hk : 6 * (N + P + 8) = k
  have w1 := Rule30WhiteSpacing.whiteCount_bound (k + 1)
  have w2 := Rule30WhiteSpacing.whiteCount_bound (k + 2)
  let e := max (whiteCount (k + 1)) (whiteCount (k + 2))
  have he : e ≤ (k + 7) / 6 := by simp only [e]; omega
  have up : ∀ j, whiteCount j ≤ e → ∀ s, frontBound j ≤ s → D j (s + 2 ^ e) = D j s := by
    intro j hj s hs
    obtain ⟨T0, hT0⟩ := D_evper_pow_whiteCount j
    have := period_mul (D_period_from_frontBound hT0) (2 ^ (e - whiteCount j)) s hs
    rwa [← Nat.pow_add, show e - whiteCount j + whiteCount j = e by omega] at this
  have i1 := westCurve_period_iterate hP hpump (k := k) (e := e) (by omega) (by omega)
    (up (k + 1) (Nat.le_max_left _ _))
  have i2 := westCurve_period_iterate hP hpump (k := k + 1) (e := e) (by omega) (by omega)
    (up (k + 1 + 1) (Nat.le_max_right _ _))
  have bound := Rule30LeftAntiPeriod.D_pair_period_bound (m := k + 1 + 2 ^ (2 * 2 ^ e) * P)
    (Nat.two_pow_pos e) ⟨_, i1 (2 ^ (2 * 2 ^ e))⟩
    ⟨_, by rw [show k + 1 + 2 ^ (2 * 2 ^ e) * P + 1 = k + 1 + 1 + 2 ^ (2 * 2 ^ e) * P by omega]
           exact i2 (2 ^ (2 * 2 ^ e))⟩
  have := Nat.le_mul_of_pos_right (2 ^ (2 * 2 ^ e)) hP
  omega

end Ruliology.CellularAutomata.Rule30LogDepthCurves
