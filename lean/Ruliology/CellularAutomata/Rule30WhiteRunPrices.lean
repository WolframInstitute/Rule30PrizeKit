module

public import Ruliology.CellularAutomata.Rule30BulkDensityPrices

/-!
# What long white runs cost in the black density of Rule 30

As in `Rule30BulkDensityPrices`, `B = pooled x p S K N` counts the black cells of a `K × N` rectangle
and `Z(w) = countWord W w x p S K N` the places where the word `w` begins, for any initial row `x`.
Every bound is an explicit inequality for finite `K` and `N`.

* `white_run_law`: `2 Z(0^m) ≤ (n + 1) (Z(1^m) + Z(0^(m + 2 n)))` up to boundary terms, for all `m` and
  all `n ≥ 1`. The row before `0^m` has `0^(m + 2)`, or `1^m` with a black cell among the next two. The
  number of these black words is convex in `m`. No finite table is used.
* `five_white_price`: `K N ≤ 2 B + Z(0^5)`. Both coefficients are best possible, by `altZ`, which has no
  two adjacent white cells and density one half, and by the white row.
* `black_five_price` and `black_seven_price`: `5 Z(1^5) ≤ B` and `7 Z(1^7) ≤ B`.
* `white_run_price`: `14 K N ≤ (r + 29) B + 7 r Z(0^(2 r + 1))` for all `r ≥ 2`, from the four above. So
  without `2 r + 1` adjacent white cells the limiting density is at least `14 / (r + 29)`
  (`bulk_lower_no_long_white_run`). From `r = 3` on this is more than the `3 / (r + 4)` of
  `Rule30BulkLowerDensity.bulk_lower_no_white_run`.
* `paired_columns_floor`: west of two adjacent columns of a common period `P ≥ 3`, the left one black at
  least once, the limiting density is at least `14 / (P + 28)`. From `P = 4` on this is more than the
  `3 / (P + 3)` of `Rule30BulkLowerDensity.paired_columns_bulk_lower`.

For up to nine white cells `Rule30BulkDensityPrices.bulk_lower_no_nine_whites` has the better `13/28`.

The three bounds with tables use `Rule30BulkLowerDensity.patch_sum_bound`, on 256, 1024 and 2048 patches
of two rows. None of them bounds the density of a single column.
-/

public section

namespace Ruliology.CellularAutomata.Rule30WhiteRunPrices

set_option autoImplicit false

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30ZeroBoundaryBarriers (evol_succ)
open Rule30StripCertificates (stripStep)
open Rule30PeriodTwoLadder (sumBelow sumBelow_congr sumBelow_append sumBelow_add_distrib
  sumBelow_const sumBelow_le_sumBelow)
open Rule30BulkStationaryDensity (pooled)
open Rule30PairedColumnRuns (PerAll)
open Rule30BulkLowerDensity
  (NoWhiteRunOn patch_sum_bound patchSum_const patchSum_black patchSum_add patchSum_scale edgeIndex
   paired_columns_no_white_run)
open Rule30BulkDensityPrices
  (countWord NoWordOn patchSum_word countWord_eq_zero_of_noWordOn encRowAt_eq_iff)

/-! ### The row before a white run -/

/-- The cells `i, …, i + m - 1` are white. -/
private def white : Nat → (Int → Bool) → Int → Bool
  | 0, _, _ => true
  | m + 1, row, i => !row i && white m row (i + 1)

/-- The cells `i, …, i + m - 1` are black, and one of the next two is. -/
private def black : Nat → (Int → Bool) → Int → Bool
  | 0, row, i => row i || row (i + 1)
  | m + 1, row, i => row i && black m row (i + 1)

private theorem white_iff (m : Nat) (row : Int → Bool) (i : Int) :
    white m row i = true ↔ ∀ k < m, row (i + k) = false := by
  induction m generalizing i with
  | zero => simp [white]
  | succ m ih =>
    rw [white, Bool.and_eq_true, ih, Bool.not_eq_true']
    refine ⟨fun h k hk => ?_, fun h => ⟨by simpa using h 0 (by omega), fun k hk => ?_⟩⟩
    · cases k with
      | zero => simpa using h.1
      | succ k => rw [← h.2 k (by omega)]; congr 1; omega
    · rw [← h (k + 1) (by omega)]; congr 1; omega

private theorem black_cells (m : Nat) (row : Int → Bool) (i : Int) (h : black m row i = true) :
    ∀ k < m, row (i + k) = true := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [black, Bool.and_eq_true] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ k => rw [← ih _ h.2 k (by omega)]; congr 1; omega

private theorem black_head (m : Nat) (row : Int → Bool) (i : Int) (h : black m row i = true) :
    (row i || row (i + 1)) = true := by
  cases m with
  | zero => exact h
  | succ m => rw [black, Bool.and_eq_true] at h; rw [h.1]; rfl

private theorem black_mono (m : Nat) (row : Int → Bool) (i : Int) (h : black (m + 1) row i = true) :
    black m row i = true := by
  induction m generalizing i with
  | zero => rw [black, Bool.and_eq_true] at h; rw [black, h.1]; rfl
  | succ m ih =>
    rw [black, Bool.and_eq_true] at h
    rw [black, h.1, ih _ h.2]; rfl

/-- The row before `m` white cells: `m + 2` white cells, or `black m`. -/
private theorem white_next (m : Nat) (x : Int → Bool) (t : Nat) (i : Int) :
    (white m (evol x (t + 1)) (i + 1)).toNat =
      (white (m + 2) (evol x t) i).toNat + (black m (evol x t) i).toNat := by
  induction m generalizing i with
  | zero => simp only [white, black]; cases evol x t i <;> cases evol x t (i + 1) <;> rfl
  | succ m ih =>
    have next := ih (i + 1)
    have head := black_head m (evol x t) (i + 1)
    have step := evol_succ x t (i + 1)
    rw [show i + 1 - 1 = i by omega] at step
    rw [show m + 1 + 2 = m + 2 + 1 by omega, white, white, black, step]
    simp only [white] at next ⊢
    revert next head
    cases evol x t i <;> cases evol x t (i + 1) <;> cases evol x t (i + 1 + 1) <;>
      cases white m (evol x (t + 1)) (i + 1 + 1) <;> cases black m (evol x t) (i + 1) <;>
      cases white m (evol x t) (i + 1 + 1 + 1) <;> decide

/-- `black m` is convex in `m`, up to a shift by two cells. -/
private theorem black_convex (m : Nat) (row : Int → Bool) (i : Int) :
    (black (m + 2) row i).toNat + (black (m + 2) row (i + 2)).toNat ≤
      (black m row (i + 2)).toNat + (black (m + 4) row i).toNat := by
  have mono := fun h => black_mono m row (i + 2) (black_mono (m + 1) row (i + 2) h)
  have two (k : Nat) : black (k + 2) row i = (row i && (row (i + 1) && black k row (i + 2))) := by
    rw [black, black, show i + 1 + 1 = i + 2 by omega]
  rw [two, show m + 4 = m + 2 + 2 by omega, two]
  revert mono
  cases row i <;> cases row (i + 1) <;> cases black m row (i + 2) <;>
    cases black (m + 2) row (i + 2) <;> decide

/-! ### Totals over a rectangle -/

private def total (f : Nat → Int → Bool) (p : Int) (S K N : Nat) : Nat :=
  sumBelow (fun n => sumBelow (fun i => (f (S + n) (p + i)).toNat) K) N

private theorem total_add_le {f f' g g' : Nat → Int → Bool}
    (h : ∀ t i, (f t i).toNat + (f' t i).toNat ≤ (g t i).toNat + (g' t i).toNat)
    (p : Int) (S K N : Nat) :
    total f p S K N + total f' p S K N ≤ total g p S K N + total g' p S K N := by
  simp only [total, ← sumBelow_add_distrib]
  exact sumBelow_le_sumBelow N fun n _ => sumBelow_le_sumBelow K fun i _ => h _ _

private theorem sum_le {g : Nat → Nat} {c : Nat} (hg : ∀ k, g k ≤ c) (n : Nat) :
    sumBelow g n ≤ n * c :=
  Nat.le_trans (sumBelow_le_sumBelow n fun k _ => hg k) (Nat.le_of_eq (sumBelow_const c n))

private theorem sum_shift {g : Nat → Nat} {c : Nat} (hg : ∀ k, g k ≤ c) (d n : Nat) :
    sumBelow (fun k => g (k + d)) n ≤ sumBelow g n + d * c ∧
      sumBelow g n ≤ sumBelow (fun k => g (k + d)) n + d * c := by
  have front := sumBelow_append g d n
  have back := sumBelow_append g n d
  have h1 := sum_le hg d
  have h2 := sum_le (g := fun k => g (n + k)) (fun k => hg _) d
  rw [Nat.add_comm d n] at front
  rw [sumBelow_congr n fun k _ => congrArg g (Nat.add_comm d k)] at front
  omega

private theorem total_shift (f : Nat → Int → Bool) (e d : Nat) (p : Int) (S K N : Nat) :
    total (fun t i => f (t + e) (i + d)) p S K N ≤ total f p S K N + e * K + d * N ∧
      total f p S K N ≤ total (fun t i => f (t + e) (i + d)) p S K N + e * K + d * N := by
  let row (t : Nat) := sumBelow (fun i => (f t (p + i)).toNat) K
  have cell (t : Nat) (i : Int) : (f t i).toNat ≤ 1 := Bool.toNat_le _
  have east (t : Nat) := sum_shift (g := fun i => (f t (p + i)).toNat) (fun i => cell t _) d K
  have rowLe (t : Nat) : row t ≤ K := by simpa using sum_le (fun i => cell t (p + i)) K
  have time : sumBelow (fun n => row (S + (n + e))) N ≤ sumBelow (fun n => row (S + n)) N + e * K ∧
      sumBelow (fun n => row (S + n)) N ≤ sumBelow (fun n => row (S + (n + e))) N + e * K :=
    sum_shift (g := fun n => row (S + n)) (fun n => rowLe _) e N
  have shape : total (fun t i => f (t + e) (i + d)) p S K N =
      sumBelow (fun n => sumBelow (fun i => (f (S + (n + e)) (p + ((i + d : Nat) : Int))).toNat) K) N :=
    sumBelow_congr N fun n _ => sumBelow_congr K fun i _ => by
      rw [show S + (n + e) = S + n + e by omega, show p + ((i + d : Nat) : Int) = p + i + d by omega]
  have le1 := sumBelow_le_sumBelow N fun n _ => (east (S + (n + e))).1
  have le2 := sumBelow_le_sumBelow N fun n _ => (east (S + (n + e))).2
  rw [sumBelow_add_distrib, sumBelow_const, Nat.mul_one, Nat.mul_comm N d] at le1 le2
  rw [shape, show total f p S K N = sumBelow (fun n => row (S + n)) N from rfl]
  change _ ≤ sumBelow (fun n => row (S + (n + e))) N + _ at le1
  change sumBelow (fun n => row (S + (n + e))) N ≤ _ at le2
  omega

private theorem countWord_white (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    countWord m 0 x p S K N = total (fun t => white m (evol x t)) p S K N := by
  refine sumBelow_congr N fun n _ => sumBelow_congr K fun i _ => ?_
  have h := encRowAt_eq_iff (Nat.two_pow_pos m) x (S + n) (p + i)
  simp only [Nat.zero_testBit, ← white_iff] at h
  change _ = (white m (evol x (S + n)) (p + i)).toNat
  cases hw : white m (evol x (S + n)) (p + i) with
  | false => exact ite_eq_right fun e => by rw [h.mp e] at hw; cases hw
  | true => exact ite_eq_left (h.mpr hw)

private theorem black_le_countWord (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    total (fun t => black m (evol x t)) p S K N ≤ countWord m (2 ^ m - 1) x p S K N := by
  refine sumBelow_le_sumBelow N fun n _ => sumBelow_le_sumBelow K fun i _ => ?_
  change (black m (evol x (S + n)) (p + i)).toNat ≤ _
  cases h : black m (evol x (S + n)) (p + i) with
  | false => exact Nat.zero_le _
  | true =>
    have pos := Nat.two_pow_pos m
    rw [ite_eq_left ((encRowAt_eq_iff (by omega) x (S + n) (p + i)).mpr fun k hk => ?_)]
    · exact Nat.le_refl 1
    · rw [black_cells m _ _ h k hk, Nat.testBit_two_pow_sub_one]; simp [hk]

/-! ### The law for white runs of every length -/

private theorem black_total_convex (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * total (fun t => black (m + 2) (evol x t)) p S K N ≤
      total (fun t => black m (evol x t)) p S K N +
        total (fun t => black (m + 4) (evol x t)) p S K N + 4 * N := by
  have h := total_add_le (fun t i => black_convex m (evol x t) i) p S K N
  have h1 := total_shift (fun t => black (m + 2) (evol x t)) 0 2 p S K N
  have h2 := total_shift (fun t => black m (evol x t)) 0 2 p S K N
  simp only [Nat.add_zero, show ((2 : Nat) : Int) = 2 from rfl] at h1 h2
  omega

private theorem white_total_step (m : Nat) (x : Int → Bool) (p : Int) (S K N : Nat) :
    countWord m 0 x p S K N ≤ countWord (m + 2) 0 x p S K N +
        total (fun t => black m (evol x t)) p S K N + (K + N) ∧
      total (fun t => black m (evol x t)) p S K N ≤ countWord m 0 x p S K N + (K + N) := by
  have h := total_shift (fun t => white m (evol x t)) 1 1 p S K N
  have e : total (fun t i => white m (evol x (t + 1)) (i + (1 : Nat))) p S K N =
      total (fun t => white (m + 2) (evol x t)) p S K N +
        total (fun t => black m (evol x t)) p S K N := by
    simp only [total, ← sumBelow_add_distrib]
    exact sumBelow_congr N fun n _ => sumBelow_congr K fun i _ => white_next m x (S + n) (p + i)
  rw [countWord_white, countWord_white]
  omega

/-- A sequence `z` that drops by at most `f`, for a convex `f`: the sum of the drops is at most that
of the chord. -/
private theorem convex_chain (z f : Nat → Int) (A e : Int) (he : 0 ≤ e)
    (hz : ∀ i, z i ≤ z (i + 1) + f i + A)
    (hf : ∀ i, 2 * f (i + 1) ≤ f i + f (i + 2) + 4 * e) (n : Nat) :
    2 * z 0 ≤ 2 * z (n + 1) + ((n : Int) + 2) * f 0 + (n : Int) * f (n + 1) +
      2 * ((n : Int) + 1) * A + ((n : Int) + 1) ^ 3 * e := by
  have chord : ∀ n : Nat, ((n : Int) + 1) * f n ≤
      f 0 + (n : Int) * f (n + 1) + 2 * (n : Int) * ((n : Int) + 1) * e := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := Int.mul_le_mul_of_nonneg_left (hf n) (show (0 : Int) ≤ (n : Int) + 1 by omega)
      rw [Int.natCast_succ]
      grind
  induction n with
  | zero => have h := hz 0; simp only [Nat.zero_add] at h ⊢; grind
  | succ n ih =>
    have h1 := hz (n + 1)
    have h2 := chord (n + 1)
    have h3 : 0 ≤ (n : Int) * (n : Int) * e := Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) he
    have h4 : 0 ≤ (n : Int) * e := Int.mul_nonneg (by omega) he
    rw [Int.natCast_succ] at h2 ⊢
    grind

/-- White runs of length `m` cost black runs of length `m`, or white runs that are longer by `2 n`. -/
theorem white_run_law (m n : Nat) (hn : 1 ≤ n) (x : Int → Bool) (p : Int) (S K N : Nat) :
    2 * countWord m 0 x p S K N ≤
      (n + 1) * (countWord m (2 ^ m - 1) x p S K N + countWord (m + 2 * n) 0 x p S K N) +
        3 * n * K + (n ^ 3 + 3 * n) * N := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let f (i : Nat) := total (fun t => black (m + 2 * i) (evol x t)) p S K N
  have h := convex_chain (fun i => (countWord (m + 2 * i) 0 x p S K N : Int)) (fun i => (f i : Int))
    ((K : Int) + N) N (by omega)
    (fun i => by
      have := (white_total_step (m + 2 * i) x p S K N).1
      simp only [f, show m + 2 * (i + 1) = m + 2 * i + 2 by omega]; omega)
    (fun i => by
      have := black_total_convex (m + 2 * i) x p S K N
      simp only [f, show m + 2 * (i + 1) = m + 2 * i + 2 by omega,
        show m + 2 * (i + 2) = m + 2 * i + 4 by omega]; omega) k
  have first : (f 0 : Int) ≤ (countWord m (2 ^ m - 1) x p S K N : Int) :=
    Int.ofNat_le.mpr (black_le_countWord m x p S K N)
  have last := (white_total_step (m + 2 * (k + 1)) x p S K N).2
  have last' : (f (k + 1) : Int) ≤ (countWord (m + 2 * (k + 1)) 0 x p S K N : Int) + (K + N) := by
    simp only [f]; omega
  have h1 := Int.mul_le_mul_of_nonneg_left first (show (0 : Int) ≤ (k : Int) + 2 by omega)
  have h2 := Int.mul_le_mul_of_nonneg_left last' (show (0 : Int) ≤ (k : Int) by omega)
  have hK : (0 : Int) ≤ K := by omega
  have hN : (0 : Int) ≤ N := by omega
  simp only [Nat.mul_zero, Nat.add_zero] at h
  apply Int.ofNat_le.mp
  push_cast at h ⊢
  grind

/-! ### Three small tables -/

/-- Entry `i` of a table whose entries are hexadecimal digits, 64 to a number. -/
private def digit (table : Nat → Nat) (i : Nat) : Nat := (table (i / 64) >>> (4 * (i % 64))) % 16

private def whiteRows : Nat → Nat := fun _ =>
  0x2222222222212200222222222222220022222222222122002222210022222200

private def whiteEdges : Nat → Nat
  | 0 => 0x6666444454662222666633334444000066664343444400006466222244440000
  | _ => 0x66004400660022006600330044000066004400540022006400220044000000

private theorem whiteTable : ∀ r : Fin (2 ^ (5 + 1)), true = true → ∀ a z : Bool, true = true →
    digit whiteRows (stripStep (5 + 1) a z r.val) ≤ 2 ∧
    digit whiteEdges (edgeIndex 5 (r.val / 2) (stripStep (5 + 1) a z r.val / 2)) ≤ 6 ∧
    2 + digit whiteRows r.val +
        digit whiteEdges (edgeIndex 5 (r.val % 2 ^ 5) (stripStep (5 + 1) a z r.val % 2 ^ 5)) ≤
      (2 * 2 * (r.val % 2) + (if r.val % 2 ^ 5 = 0 then 2 else 0)) +
        digit whiteRows (stripStep (5 + 1) a z r.val) +
        digit whiteEdges (edgeIndex 5 (r.val / 2) (stripStep (5 + 1) a z r.val / 2)) := by
  decide +kernel

/-- `K N ≤ 2 B + Z(0^5)` up to boundary terms. Both coefficients are best possible: `altZ` has
`B = K N / 2` and no two adjacent white cells, and the white row has `B = 0`. -/
theorem five_white_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    K * N ≤ 2 * pooled x p S K N + countWord 5 0 x p S K N + K + 3 * N := by
  have h := patch_sum_bound 5 2 6 (fun _ _ => 2)
    (fun r _ => 2 * 2 * (r % 2) + (if r % 2 ^ 5 = 0 then 2 else 0))
    (fun _ => true) (digit whiteRows) (fun r s => digit whiteEdges (edgeIndex 5 r s))
    whiteTable x p S K N (fun _ _ _ _ => rfl)
  rw [patchSum_const, patchSum_add, patchSum_scale, patchSum_black,
    patchSum_word 5 5 0 2 (by decide)] at h
  omega

private def blackRows5 : Nat → Nat
  | 0 => 0x223223221124434221321103220523312141110432130041125312152342234
  | 1 => 0x111000110023000021200001113210001200310111220111111101110022
  | 2 => 0x212624320226545322421106521525532522244531330234525525452332245
  | _ => 0x22242235002234210032311133113245353444431211232422221122111244

private def blackEdges5 : Nat → Nat
  | 0 => 0x204003010101021002110000201020311103130000302000023003001000001
  | 1 => 0x1022103000100021000010211043002410102030000100100012000204330021
  | 2 => 0x113001000100021000000000124002300210050010200020011102000120101
  | 3 => 0x1000000130040000100120023001410120030020230310041101011110011
  | 4 => 0x2500110000002400320000000000110042002100000011003400100000002100
  | 5 => 0x100022001200000000003400220000000000010020004300110023001100
  | 6 => 0x66006300310065002100100024002400530060001300020023002000330023
  | _ => 0x1002200440052005400010045002500240030001300420052003200110011

private theorem blackTable5 : ∀ r : Fin (2 ^ (7 + 1)), true = true → ∀ a z : Bool, true = true →
    digit blackRows5 (stripStep (7 + 1) a z r.val) ≤ 6 ∧
    digit blackEdges5 (edgeIndex 7 (r.val / 2) (stripStep (7 + 1) a z r.val / 2)) ≤ 6 ∧
    (if r.val % 2 ^ 5 = 31 then 5 else 0) + digit blackRows5 r.val +
        digit blackEdges5 (edgeIndex 7 (r.val % 2 ^ 7) (stripStep (7 + 1) a z r.val % 2 ^ 7)) ≤
      r.val % 2 + digit blackRows5 (stripStep (7 + 1) a z r.val) +
        digit blackEdges5 (edgeIndex 7 (r.val / 2) (stripStep (7 + 1) a z r.val / 2)) := by
  decide +kernel

/-- Black runs of five cells: `5 Z(1^5) ≤ B` up to boundary terms. -/
theorem black_five_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    5 * countWord 5 31 x p S K N ≤ pooled x p S K N + 6 * K + 6 * N := by
  have h := patch_sum_bound 7 6 6
    (fun r _ => if r % 2 ^ 5 = 31 then 5 else 0) (fun r _ => r % 2)
    (fun _ => true) (digit blackRows5) (fun r s => digit blackEdges5 (edgeIndex 7 r s))
    blackTable5 x p S K N (fun _ _ _ _ => rfl)
  rwa [patchSum_word 7 5 31 5 (by decide), patchSum_black] at h

private def blackRows7 : Nat → Nat
  | 0 => 0x2245221220001313314533222212314520353322110054114324645653223346
  | 1 => 0x2523722060304224002322128615502341075242310022132428210434283102
  | 2 => 0x3525660020220011013333236632100120004301002200300000220000125533
  | 3 => 0x11111034122211311333230011000012101252340113220014420022691115
  | 4 => 0x4436625350221327313433228521317274776437220095336534648653223368
  | 5 => 0x253262318a126524332333238137507852064245200022132428323466396316
  | 6 => 0x4565555650112111103333337635102243344444012303431111320033225544
  | _ => 0x44332175414412312433233222003110103235221113335311424466583237

private def blackEdges7 : Nat → Nat
  | 0 => 0x300033200000100000000000120010200122131021301430000002000000002
  | 1 => 0x34003102120000000000001120000310135002001100201001000004220323
  | 2 => 0x1032115000040431000100003111000100204150010200033030707100310102
  | 3 => 0x405104006060011121500100024000400021020000100101207203043420212
  | 4 => 0x3002101010102204000001114002100012000031120000004207011500012
  | 5 => 0x130604a4a0011000120210023030610110000000020101005000012410010
  | 6 => 0x3050103100105050222110001020110100200091050612110011649400020005
  | 7 => 0x2000000001131004200100054013410111140000001000143204132640004
  | 8 => 0x4400130012003400510000001300100055004000010053002500220000000400
  | 9 => 0x2000000003001200010000004200240021006000000010006600100011002100
  | 10 => 0x2300100010003300010000000100000000000000030013003300610022000000
  | 11 => 0x2200000001001100550000002200110030000000020000004400420043005600
  | 12 => 0x35006400110045005000100044003400120011001200000037007000500023
  | 13 => 0x2006400390067000400100035000600020000000000200006003000410031
  | 14 => 0x30003100120033000000000020001200550061000600550055008300140027
  | _ => 0x2003300220042005600030076003500110051000000000066005200640035

private theorem blackTable7 : ∀ r : Fin (2 ^ (8 + 1)), true = true → ∀ a z : Bool, true = true →
    digit blackRows7 (stripStep (8 + 1) a z r.val) ≤ 10 ∧
    digit blackEdges7 (edgeIndex 8 (r.val / 2) (stripStep (8 + 1) a z r.val / 2)) ≤ 10 ∧
    (if r.val % 2 ^ 7 = 127 then 7 else 0) + digit blackRows7 r.val +
        digit blackEdges7 (edgeIndex 8 (r.val % 2 ^ 8) (stripStep (8 + 1) a z r.val % 2 ^ 8)) ≤
      r.val % 2 + digit blackRows7 (stripStep (8 + 1) a z r.val) +
        digit blackEdges7 (edgeIndex 8 (r.val / 2) (stripStep (8 + 1) a z r.val / 2)) := by
  decide +kernel

/-- Black runs of seven cells: `7 Z(1^7) ≤ B` up to boundary terms. -/
theorem black_seven_price (x : Int → Bool) (p : Int) (S K N : Nat) :
    7 * countWord 7 127 x p S K N ≤ pooled x p S K N + 10 * K + 10 * N := by
  have h := patch_sum_bound 8 10 10
    (fun r _ => if r % 2 ^ 7 = 127 then 7 else 0) (fun r _ => r % 2)
    (fun _ => true) (digit blackRows7) (fun r s => digit blackEdges7 (edgeIndex 8 r s))
    blackTable7 x p S K N (fun _ _ _ _ => rfl)
  rwa [patchSum_word 8 7 127 7 (by decide), patchSum_black] at h

/-! ### One price for every length -/

/-- White runs of `2 r + 1` cells, for every `r ≥ 2`: `14 K N ≤ (r + 29) B + 7 r Z(0^(2 r + 1))` up to
boundary terms. -/
theorem white_run_price (r : Nat) (hr : 2 ≤ r) (x : Int → Bool) (p : Int) (S K N : Nat) :
    14 * (K * N) ≤ (r + 29) * pooled x p S K N + 7 * r * countWord (2 * r + 1) 0 x p S K N +
      31 * r * K + (7 * r ^ 3 + 31 * r) * N := by
  have base := five_white_price x p S K N
  have five := black_five_price x p S K N
  have seven := black_seven_price x p S K N
  have step := white_run_law 5 1 (Nat.le_refl 1) x p S K N
  simp only [show 2 ^ 5 - 1 = 31 from rfl, show 5 + 2 * 1 = 7 from rfl] at step
  have cases3 : r = 2 ∨ r = 3 ∨ ∃ n, r = n + 4 := by
    rcases Nat.lt_or_ge r 4 with h | h
    · omega
    · exact Or.inr (Or.inr ⟨r - 4, by omega⟩)
  rcases cases3 with rfl | rfl | ⟨n, rfl⟩
  · simp only [show 2 * 2 + 1 = 5 from rfl]; omega
  · simp only [show 2 * 3 + 1 = 7 from rfl]; omega
  · have law := white_run_law 7 (n + 1) (by omega) x p S K N
    simp only [show 2 ^ 7 - 1 = 127 from rfl, show 7 + 2 * (n + 1) = 2 * (n + 4) + 1 by omega] at law
    have long := Nat.mul_le_mul_left (n + 2) seven
    generalize countWord (2 * (n + 4) + 1) 0 x p S K N = z at *
    generalize pooled x p S K N = b at *
    have h14 : 14 * (K * N) ≤ 31 * b + 14 * countWord 7 0 x p S K N + 53 * K + 88 * N := by omega
    grind

/-- Without `2 r + 1` adjacent white cells, for `r ≥ 2`, the limiting black density is at least
`14 / (r + 29)`. -/
theorem bulk_lower_no_long_white_run (r : Nat) (hr : 2 ≤ r) (x : Int → Bool) (p : Int) (S K N : Nat)
    (hno : NoWhiteRunOn x p S (K + 2 * r) N (2 * r + 1)) :
    14 * (K * N) ≤ (r + 29) * pooled x p S K N + 31 * r * K + (7 * r ^ 3 + 31 * r) * N := by
  have none : NoWordOn (2 * r + 1) 0 x p S K N := by
    intro n hn i hi h0
    obtain ⟨j, hj, black⟩ := hno (S + n) (p + i) (by omega) (by omega) (by omega) (by omega)
    rw [(encRowAt_eq_iff (Nat.two_pow_pos _) x _ _).mp h0 j hj, Nat.zero_testBit] at black
    cases black
  have h := white_run_price r hr x p S K N
  rwa [countWord_eq_zero_of_noWordOn none, Nat.mul_zero, Nat.add_zero] at h

/-- West of two adjacent columns of a common period `P ≥ 3`, the left one black at least once, the
limiting black density is at least `14 / (P + 28)`. -/
theorem paired_columns_floor (x : Int → Bool) (P : Nat) (hP : 3 ≤ P) (c : Int)
    (h0 : PerAll x c P) (h1 : PerAll x (c + 1) P) (hnz : ∃ t, evol x t c = true)
    (p : Int) (S K N : Nat) (hR : p + (K : Int) + 2 * P - 2 ≤ c) :
    14 * (K * N) ≤ (P + 28) * pooled x p S K N + 31 * (P - 1) * K +
      (7 * (P - 1) ^ 3 + 31 * (P - 1)) * N := by
  obtain ⟨r, rfl⟩ : ∃ r, P = r + 1 := ⟨P - 1, by omega⟩
  have h := bulk_lower_no_long_white_run r (by omega) x p S K N fun t i _ _ _ hi => by
    obtain ⟨j, hj, black⟩ :=
      paired_columns_no_white_run x (r + 1) (by omega) c h0 h1 hnz t i (by omega)
    exact ⟨j, by omega, black⟩
  rwa [Nat.add_sub_cancel, show r + 1 + 28 = r + 29 by omega]

end Ruliology.CellularAutomata.Rule30WhiteRunPrices
