module

public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# A black cell beside a white gap shows every word of three letters in its column

Rule 30 on the line, any configuration (finite or infinite), any tick `s`, any site `j`.

* `gap_every_three`: if site `j` is black and the 496 sites directly left of it are white at tick
  `s`, then column `j` contains all eight words of three letters between the ticks `s` and `s + 496`.
* `gap_bound`: if a column misses a word of three letters from some tick on, then at each later black
  tick of the column one of the 496 sites on its left is black. Every onset, every configuration.
* `every_three_left`: in a row with a leftmost black cell at `m`, every column `j ≤ m` contains
  all eight words.
* `no_center`: a sequence of colours with a black cell that misses one word of three letters,
  whatever its period and also without a period, is not the center column of a row whose left half
  is white.

Ticks needed: `110` 2, `101` 6, `100` 9, `001` 12, `010` 14, `011` 28 (a direct run of all right
halves shows that these six are exact); `000` 406 and `111` 496 (bounds from strips of 15 cells).

Method: the tree of all center columns that have not yet read the word. The left half is known
exactly (a natural), since it starts white and is driven by the column. The first `K` cells right
of the column are a set of strips (a bit mask); the cell right of the strip is free at every tick, so
every right half is covered. `limage` is a light bit-parallel image of a strip set, next to
`Rule30FastImage.fimage`. The kernel checks the trees (`decide +kernel`).

Limits. Each word is read at least once, not again and again. With other left halves the
statement fails: beside a periodic left half some right halves make the center alternate
from tick 0 (`Rule30EtherWallWitness`). For Rules 90 and 150 it fails also beside the white left half.

Nearest known work. `Rule30FreeRightWords` counts the center words beside a fixed left half.
`Rule30MarkedGaps`, `Rule30PeriodicRestartFamilies` and `Rule30PeriodicRestartFailure` drive a white
left half with a periodic word and use the black ticks only; there the general case is open. Here the
right half is used too, and no period is assumed. `Rule30MarkedGaps.accepting_phase_of_late_gaps` and
`every_three` together already bound the white left gaps beside an eventually periodic center that misses
a word of three letters; `gap_bound` gives the number 496, for every configuration.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ThreeWords


open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30StripCertificates (stripStep stripStep_lt testBit_stripStep fullSet)
open Rule30FastImage (testBit_fullSet bm testBit_bm)

/-! ## The left half as a natural -/

/-- Bit `i` of `L` is the cell `-(i + 1)`. -/
def LEnc (y : Int → Bool) (L : Nat) : Prop := ∀ i : Nat, L.testBit i = y (-(i : Int) - 1)

/-- One tick of the left half beside a column whose cell is `c`. -/
def leftStep (c : Bool) (L : Nat) : Nat := (L >>> 1) ^^^ (L ||| ((L <<< 1) ||| c.toNat))

/-- One tick of rule 30. -/
def tick (y : Int → Bool) (p : Int) : Bool := rule (y (p - 1)) (y p) (y (p + 1))

theorem leftStep_enc {y : Int → Bool} {L : Nat} (h : LEnc y L) : LEnc (tick y) (leftStep (y 0) L) := by
  intro i
  unfold leftStep tick rule
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Rule30StripCertificates.testBit_toNat, h (1 + i), h i]
  have e1 : (-((1 + i : Nat) : Int) - 1) = -(i : Int) - 1 - 1 := by omega
  rw [e1]
  cases i with
  | zero => simp
  | succ j =>
    have e2 : j + 1 - 1 = j := by omega
    have e3 : (-((j + 1 : Nat) : Int) - 1 + 1) = -(j : Int) - 1 := by omega
    rw [e2, h j, e3]
    simp

/-! ## The strip right of the column -/

def REnc (K : Nat) (y : Int → Bool) (r : Nat) : Prop :=
  r < 2 ^ K ∧ ∀ k : Nat, k < K → r.testBit k = y ((k : Int) + 1)

theorem stripStep_enc {K : Nat} {y : Int → Bool} {r : Nat} (h : REnc K y r) :
    REnc K (tick y) (stripStep K (y 0) (y ((K : Int) + 1)) r) := by
  refine ⟨stripStep_lt _ _ _ _, fun k hk => ?_⟩
  rw [testBit_stripStep K _ _ r h.1 k hk]
  unfold tick
  congr 1
  · by_cases h0 : k = 0
    · subst h0; simp
    · rw [ite_eq_right h0, h.2 (k - 1) (by omega)]
      congr 1; omega
  · exact h.2 k hk
  · by_cases h1 : k + 1 = K
    · rw [ite_eq_left h1]; congr 1; omega
    · rw [ite_eq_right h1, h.2 (k + 1) (by omega)]; congr 1

theorem exists_strip (y : Int → Bool) : ∀ K : Nat, ∃ r, REnc K y r
  | 0 => ⟨0, by simp, fun k hk => absurd hk (by omega)⟩
  | K + 1 => by
    obtain ⟨r, hr, hb⟩ := exists_strip y K
    refine ⟨r ||| ((y ((K : Int) + 1)).toNat <<< K), ?_, fun k hk => ?_⟩
    · apply Nat.or_lt_two_pow
      · exact Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega))
      · rw [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_comm (2 ^ K) 2]
        have : (y ((K : Int) + 1)).toNat ≤ 1 := by cases y ((K : Int) + 1) <;> simp
        have hp := Nat.two_pow_pos K
        calc (y ((K : Int) + 1)).toNat * 2 ^ K ≤ 1 * 2 ^ K := Nat.mul_le_mul_right _ this
          _ < 2 * 2 ^ K := by omega
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft, Rule30StripCertificates.testBit_toNat]
      by_cases hk' : k < K
      · rw [hb k hk']; simp [show ¬ (k ≥ K) by omega]
      · have : k = K := by omega
        subst this
        rw [Nat.testBit_lt_two_pow hr]; simp

/-! ## A light strip image

The kit's `fimage` is sound but keeps too many large intermediate numbers for the many images needed
here. The same sweep on two tables of `2 ^ K` bits: `Lo` and `Hi` are the strips whose old cell
`k + 1` is white or black. -/

/-- The indices below `2 ^ K` whose bit `k` is white. -/
def off (K k : Nat) : Nat := fullSet K ^^^ bm k K

/-- Where the left neighbour of cell `k` is black, among the indices of `off K k`. -/
def leftOn (K : Nat) (a : Bool) (k : Nat) : Nat :=
  match k with
  | 0 => if a then off K 0 else 0
  | j + 1 => off K (j + 1) &&& bm j K

def lsweep (K : Nat) (a : Bool) : Nat → Nat → Nat → Nat
  | 0, Lo, Hi => Lo ||| Hi
  | k + 1, Lo, Hi =>
    let A := Lo &&& off K k
    let B := Hi &&& off K k
    let C := ((Lo ||| Hi) >>> 2 ^ k) &&& off K k
    let X := (A ^^^ B) &&& leftOn K a k
    let Y := C &&& leftOn K a k
    lsweep K a k ((A ^^^ X) ||| ((B ^^^ X) <<< 2 ^ k)) (Y ||| ((C ^^^ Y) <<< 2 ^ k))

/-- All successors of the strips in `S`, for both values of the cell right of the strip. -/
def limage (K : Nat) (a : Bool) (S : Nat) : Nat := lsweep K a K S S

theorem testBit_off {K k x : Nat} (hx : x < 2 ^ K) : (off K k).testBit x = !x.testBit k := by
  unfold off; rw [Nat.testBit_xor, testBit_fullSet, testBit_bm]; simp [hx]

theorem testBit_leftOn {K k x : Nat} {a : Bool} (hx : x < 2 ^ K) (hk : x.testBit k = false) :
    (leftOn K a k).testBit x = if k = 0 then a else x.testBit (k - 1) := by
  unfold leftOn
  cases k with
  | zero => cases a <;> simp [testBit_off hx, hk]
  | succ j => simp [Nat.testBit_and, testBit_off hx, hk, testBit_bm, hx]

/-- Bits of an index once the cells `k, …, K - 1` hold the new strip. -/
def LSpec (K k r s x : Nat) : Prop :=
  ∀ i, x.testBit i = if i < k then r.testBit i else if i < K then s.testBit i else false

theorem lspec_lt {K k r s x : Nat} (hk : k ≤ K) (h : LSpec K k r s x) : x < 2 ^ K := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [h i]; simp [show ¬ i < k by omega, show ¬ i < K by omega]

theorem lsweep_mem (K : Nat) (a z : Bool) (r : Nat) (hr : r < 2 ^ K) :
    ∀ k, k ≤ K → ∀ Lo Hi x, LSpec K k r (stripStep K a z r) x →
      (if (if k = K then z else r.testBit k) = true then Hi else Lo).testBit x = true →
      (lsweep K a k Lo Hi).testBit (stripStep K a z r) = true
  | 0, _, Lo, Hi, x, hx, h => by
    have e : x = stripStep K a z r := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [hx i]
      by_cases hi : i < K
      · simp [hi]
      · simp only [Nat.not_lt_zero, ite_false, hi]
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (stripStep_lt K a z r)
          (Nat.pow_le_pow_right (by omega) (by omega)))).symm
    unfold lsweep
    rw [Nat.testBit_or, ← e]
    generalize (if 0 = K then z else r.testBit 0) = b at h
    cases b <;> simp_all
  | k + 1, hk, Lo, Hi, x, hx, h => by
    have hkK : k < K := by omega
    have hxlt := lspec_lt hk hx
    have hv : x.testBit k = r.testBit k := by rw [hx k]; simp
    have hs := testBit_stripStep K a z r hr k hkK
    have hflip : ∀ i, (x ^^^ 2 ^ k).testBit i = (x.testBit i ^^ decide (i = k)) := by
      intro i; simp [Nat.testBit_xor, Nat.testBit_two_pow, eq_comm]
    have hflt : x ^^^ 2 ^ k < 2 ^ K := by
      apply Nat.xor_lt_two_pow hxlt
      exact Nat.pow_lt_pow_right (by omega) hkK
    -- the bit left of cell `k` is still the old one
    have hleft : (if k = 0 then a else x.testBit (k - 1)) = (if k = 0 then a else r.testBit (k - 1)) := by
      by_cases h0 : k = 0
      · simp [h0]
      · simp only [h0, ite_false]; rw [hx (k - 1)]; simp [show k - 1 < k + 1 by omega]
    have hleft' : (if k = 0 then a else (x ^^^ 2 ^ k).testBit (k - 1)) =
        (if k = 0 then a else r.testBit (k - 1)) := by
      rw [← hleft]
      by_cases h0 : k = 0
      · simp [h0]
      · simp only [h0, ite_false]; rw [hflip]; simp [show k - 1 ≠ k by omega]
    generalize hl : (if k = 0 then a else r.testBit (k - 1)) = l at hs hleft hleft'
    -- old cell `k + 1`
    have hu : (if k + 1 = K then z else r.testBit (k + 1)) = (if k + 1 = K then z else r.testBit (k + 1)) := rfl
    generalize hu' : (if k + 1 = K then z else r.testBit (k + 1)) = u at h hs
    have hkne : (k = K) = False := by simp; omega
    unfold lsweep
    simp only
    -- the new index
    have key : ∀ x', (∀ i, x'.testBit i = if i = k then (stripStep K a z r).testBit k else x.testBit i) →
        LSpec K k r (stripStep K a z r) x' := by
      intro x' hx' i
      rw [hx' i]
      by_cases h1 : i = k
      · subst h1; simp [hkK]
      · simp only [h1, ite_false]; rw [hx i]
        by_cases h2 : i < k
        · simp [h2, show i < k + 1 by omega]
        · simp [h2, show ¬ i < k + 1 by omega]
    have keep : ((stripStep K a z r).testBit k = x.testBit k) → LSpec K k r (stripStep K a z r) x := by
      intro he; apply key; intro i
      by_cases h1 : i = k
      · subst h1; simp [he]
      · simp [h1]
    have flip : ((stripStep K a z r).testBit k = !x.testBit k) →
        LSpec K k r (stripStep K a z r) (x ^^^ 2 ^ k) := by
      intro he; apply key; intro i
      rw [hflip]
      by_cases h1 : i = k
      · subst h1; simp [he]
      · simp [h1]
    cases hvv : r.testBit k with
    | false =>
      rw [hvv] at hv hs
      have hL : (leftOn K a k).testBit x = l := by rw [testBit_leftOn hxlt hv, hleft]
      have hO : (off K k).testBit x = true := by rw [testBit_off hxlt, hv]; rfl
      have hw : (stripStep K a z r).testBit k = xor l u := by rw [hs]; simp [rule]
      cases hww : xor l u with
      | false =>
        apply lsweep_mem K a z r hr k (by omega) _ _ x (keep (by rw [hw, hww, hv]))
        simp only [hkne, ite_false, hvv, Bool.false_eq_true]
        simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, hL, hO]
        cases l <;> cases u <;> simp_all
      | true =>
        apply lsweep_mem K a z r hr k (by omega) _ _ (x ^^^ 2 ^ k) (flip (by rw [hw, hww, hv]; rfl))
        simp only [hkne, ite_false, hvv, Bool.false_eq_true]
        rw [Nat.testBit_or, Rule30FastImage.shl_mem k hv, Bool.or_true]
        simp only [Nat.testBit_xor, Nat.testBit_and, hL, hO]
        cases l <;> cases u <;> simp_all
    | true =>
      rw [hvv] at hv hs
      have hvf : (x ^^^ 2 ^ k).testBit k = false := by rw [hflip]; simp [hv]
      have hL : (leftOn K a k).testBit (x ^^^ 2 ^ k) = l := by rw [testBit_leftOn hflt hvf, hleft']
      have hO : (off K k).testBit (x ^^^ 2 ^ k) = true := by rw [testBit_off hflt, hvf]; rfl
      have hw : (stripStep K a z r).testBit k = !l := by rw [hs]; simp [rule]
      have hor : (Lo ||| Hi).testBit x = true := by
        rw [Nat.testBit_or]; cases u <;> simp_all
      have hC : (((Lo ||| Hi) >>> 2 ^ k) &&& off K k).testBit (x ^^^ 2 ^ k) = true := by
        rw [Nat.testBit_and, hO, Rule30FastImage.shr_mem k hv hor]; rfl
      cases hll : l with
      | true =>
        apply lsweep_mem K a z r hr k (by omega) _ _ (x ^^^ 2 ^ k) (flip (by rw [hw, hll, hv]))
        simp only [hkne, ite_false, hvv, ite_true]
        rw [Nat.testBit_or, Nat.testBit_and, hC, hL, hll]; rfl
      | false =>
        apply lsweep_mem K a z r hr k (by omega) _ _ x (keep (by rw [hw, hll, hv]; rfl))
        simp only [hkne, ite_false, hvv, ite_true]
        have e : x = (x ^^^ 2 ^ k) ^^^ 2 ^ k := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [Nat.testBit_or]
        have : (((((Lo ||| Hi) >>> 2 ^ k) &&& off K k) ^^^ ((((Lo ||| Hi) >>> 2 ^ k) &&& off K k) &&&
            leftOn K a k)) <<< 2 ^ k).testBit x = true := by
          rw [e]
          apply Rule30FastImage.shl_mem k hvf
          rw [Nat.testBit_xor, Nat.testBit_and _ (leftOn K a k), hC, hL, hll]; rfl
        rw [this, Bool.or_true]

theorem limage_mem {K : Nat} {a : Bool} {S r : Nat} (hr : r < 2 ^ K) (hS : S.testBit r = true)
    (z : Bool) : (limage K a S).testBit (stripStep K a z r) = true := by
  unfold limage
  refine lsweep_mem K a z r hr K (Nat.le_refl K) S S r (fun i => ?_) ?_
  · by_cases hi : i < K
    · simp [hi]
    · simp only [hi, ite_false]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [ite_self]; exact hS

/-! ## The history of the column -/

/-- The letters `c 0, …, c t` in binary, first letter highest, with a leading one. -/
def hist (c : Nat → Bool) : Nat → Nat
  | 0 => 2 + (c 0).toNat
  | t + 1 => 2 * hist c t + (c (t + 1)).toNat

theorem hist_lt (c : Nat → Bool) : ∀ t, hist c t < 2 ^ (t + 2)
  | 0 => by unfold hist; cases c 0 <;> simp
  | t + 1 => by
    have := hist_lt c t
    have e : 2 ^ (t + 1 + 2) = 2 * 2 ^ (t + 2) := by rw [Nat.pow_succ]; omega
    unfold hist
    have h1 : (c (t + 1)).toNat ≤ 1 := by cases c (t + 1) <;> simp
    omega

theorem testBit_two_mul_add (h i : Nat) (b : Bool) :
    (2 * h + b.toNat).testBit i = if i = 0 then b else h.testBit (i - 1) := by
  cases i with
  | zero => cases b <;> simp [Nat.testBit_zero] <;> omega
  | succ i =>
    rw [Nat.testBit_succ]
    have : (2 * h + b.toNat) / 2 = h := by cases b <;> simp <;> omega
    rw [this]; simp

theorem testBit_hist (c : Nat → Bool) : ∀ t i, i ≤ t → (hist c t).testBit i = c (t - i)
  | 0, i, hi => by
    have : i = 0 := by omega
    subst this
    unfold hist; cases c 0 <;> decide
  | t + 1, i, hi => by
    unfold hist
    rw [testBit_two_mul_add]
    by_cases h0 : i = 0
    · subst h0; simp
    · rw [ite_eq_right h0, testBit_hist c t (i - 1) (by omega)]
      congr 1; omega

/-- Stop when the last `k` letters are the binary digits of `v`. -/
def stop (k v h : Nat) : Bool := h % 2 ^ k == v && Nat.ble (2 ^ k) h

theorem stop_spec {c : Nat → Bool} {k v t : Nat} (h : stop k v (hist c t) = true) :
    k ≤ t + 1 ∧ ∀ i, i < k → c (t - i) = v.testBit i := by
  unfold stop at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : hist c t % 2 ^ k = v := by simpa using h1
  have h2' : 2 ^ k ≤ hist c t := Nat.le_of_ble_eq_true h2
  have hk : k < t + 2 := by
    apply (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1
    exact Nat.lt_of_le_of_lt h2' (hist_lt c t)
  refine ⟨by omega, fun i hi => ?_⟩
  rw [← h1', Nat.testBit_mod_two_pow, testBit_hist c t i (by omega)]
  simp [hi]

/-! ## The checker -/

/-- The part of a tree with `lo ≤ h < hi`, where `h` is the history at tick `s`: all other
histories of that tick are left out. -/
def cut (s lo hi h : Nat) : Bool := h >>> (s + 1) == 1 && (Nat.blt h lo || Nat.ble hi h)

/-- The tree of columns that have not yet read the word `(k, v)`. `n` is the number of ticks left.
Histories with `out h` are left to another tree. -/
def closes (K k v : Nat) (out : Nat → Bool) : Nat → Nat → Bool → Nat → Nat → Bool
  | 0, _, _, S, h => stop k v h || out h || S == 0
  | n + 1, L, c, S, h =>
    stop k v h || out h || S == 0 ||
      match c with
      | true => closes K k v out n (leftStep true L) (!L.testBit 0) (limage K true S)
          (2 * h + (!L.testBit 0).toNat)
      | false =>
        closes K k v out n (leftStep false L) (L.testBit 0) (limage K false (S &&& off K 0))
          (2 * h + (L.testBit 0).toNat) &&
        closes K k v out n (leftStep false L) (!L.testBit 0) (limage K false (S &&& bm 0 K))
          (2 * h + (!L.testBit 0).toNat)

theorem tick_zero (y : Int → Bool) {L r K : Nat} (hK : 0 < K) (hL : LEnc y L) (hr : REnc K y r) :
    tick y 0 = xor (L.testBit 0) (y 0 || r.testBit 0) := by
  rw [hL 0, hr.2 0 hK]; rfl

theorem closes_sound {K k v : Nat} {out : Nat → Bool} (hK : 0 < K) (x : Int → Bool)
    (hout : ∀ t, out (hist (fun t => evol x t 0) t) = false) :
    ∀ n s L S r, LEnc (evol x s) L → REnc K (evol x s) r → S.testBit r = true →
      closes K k v out n L (evol x s 0) S (hist (fun t => evol x t 0) s) = true →
      ∃ t, s ≤ t ∧ t ≤ s + n ∧ stop k v (hist (fun t => evol x t 0) t) = true := by
  intro n
  induction n with
  | zero =>
    intro s L S r hL hr hS h
    unfold closes at h
    rw [hout s, Bool.or_false, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨s, by omega, by omega, h⟩
    · have : S = 0 := by simpa using h
      subst this; simp at hS
  | succ n ih =>
    intro s L S r hL hr hS h
    unfold closes at h
    rw [hout s, Bool.or_false, Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact ⟨s, by omega, by omega, h⟩
    · have : S = 0 := by simpa using h
      subst this; simp at hS
    · have e : evol x (s + 1) = tick (evol x s) := rfl
      have hL' := leftStep_enc hL
      have hr' := stripStep_enc hr
      have h0 := tick_zero (evol x s) hK hL hr
      have hh : hist (fun t => evol x t 0) (s + 1) =
          2 * hist (fun t => evol x t 0) s + (evol x (s + 1) 0).toNat := rfl
      rw [← e] at hL' hr' h0
      have finish : ∀ S', S'.testBit (stripStep K (evol x s 0) (evol x s ((K : Int) + 1)) r) = true →
          closes K k v out n (leftStep (evol x s 0) L) (evol x (s + 1) 0) S'
            (2 * hist (fun t => evol x t 0) s + (evol x (s + 1) 0).toNat) = true →
          ∃ t, s ≤ t ∧ t ≤ s + (n + 1) ∧ stop k v (hist (fun t => evol x t 0) t) = true := by
        intro S' hS' hc
        rw [← hh] at hc
        obtain ⟨t, h1, h2, h3⟩ := ih (s + 1) _ S' _ hL' hr' hS' hc
        exact ⟨t, by omega, by omega, h3⟩
      cases hc : evol x s 0 with
      | true =>
        rw [hc] at h h0 finish
        have h0' : evol x (s + 1) 0 = !L.testBit 0 := by rw [h0]; simp
        apply finish _ (limage_mem hr.1 hS _)
        rw [h0']; exact h
      | false =>
        rw [hc] at h h0 finish
        have h' := (Bool.and_eq_true _ _).mp h
        have hbm : (bm 0 K).testBit r = r.testBit 0 := by rw [testBit_bm]; simp [hr.1]
        cases hb : r.testBit 0 with
        | false =>
          have h0' : evol x (s + 1) 0 = L.testBit 0 := by rw [h0, hb]; simp
          have hS' : (S &&& off K 0).testBit r = true := by
            rw [Nat.testBit_and, testBit_off hr.1, hS, hb]; rfl
          apply finish _ (limage_mem hr.1 hS' _)
          rw [h0']; exact h'.1
        | true =>
          have h0' : evol x (s + 1) 0 = !L.testBit 0 := by rw [h0, hb]; simp
          have hS' : (S &&& bm 0 K).testBit r = true := by
            rw [Nat.testBit_and, hbm, hS, hb]; rfl
          apply finish _ (limage_mem hr.1 hS' _)
          rw [h0']; exact h'.2

theorem le_hist (c : Nat → Bool) : ∀ t, 2 ^ (t + 1) ≤ hist c t
  | 0 => by unfold hist; simp
  | t + 1 => by
    have := le_hist c t
    unfold hist
    rw [Nat.pow_succ]; omega

/-- A row of the class falls in the part of the tree that holds its history at tick `s`. -/
theorem cut_false {c : Nat → Bool} {s lo hi : Nat} (h1 : lo ≤ hist c s) (h2 : hist c s < hi) (t : Nat) :
    cut s lo hi (hist c t) = false := by
  unfold cut
  by_cases hts : t = s
  · subst hts
    have e1 : Nat.blt (hist c t) lo = false := by
      cases h : Nat.blt (hist c t) lo with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true h; omega
    have e2 : Nat.ble hi (hist c t) = false := by
      cases h : Nat.ble hi (hist c t) with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true h; omega
    rw [e1, e2]; simp
  · have : hist c t >>> (s + 1) ≠ 1 := by
      intro h
      rw [Nat.shiftRight_eq_div_pow] at h
      have hp := Nat.two_pow_pos (s + 1)
      have a1 : 2 ^ (s + 1) ≤ hist c t := by
        apply Nat.le_of_not_lt; intro hlt
        rw [Nat.div_eq_of_lt hlt] at h; omega
      have a2 : hist c t < 2 ^ (s + 2) := by
        apply Nat.lt_of_not_le; intro hge
        have : 2 ≤ hist c t / 2 ^ (s + 1) := by
          rw [Nat.le_div_iff_mul_le hp]; rw [Nat.pow_succ] at hge; omega
        omega
      have b1 := le_hist c t
      have b2 := hist_lt c t
      have c1 : s + 1 < t + 2 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (Nat.lt_of_le_of_lt a1 b2)
      have c2 : t + 1 < s + 2 := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).1 (Nat.lt_of_le_of_lt b1 a2)
      omega
    simp [this]

/-- The word `(k, v)` is read in the column, and its last letter comes by tick `n`. -/
def Reads (x : Int → Bool) (k v n : Nat) : Prop :=
  ∃ t, t + k ≤ n + 1 ∧ ∀ i, i < k → evol x (t + i) 0 = v.testBit (k - 1 - i)

theorem reads_of_out {K k v n : Nat} {out : Nat → Bool} (hK : 0 < K)
    (hc : closes K k v out n 0 true (fullSet K) 3 = true)
    {x : Int → Bool} (hx : ∀ p : Int, p < 0 → x p = false) (h0 : x 0 = true)
    (hout : ∀ t, out (hist (fun t => evol x t 0) t) = false) : Reads x k v n := by
  obtain ⟨r, hr⟩ := exists_strip x K
  have hL : LEnc (evol x 0) 0 := by
    intro i
    show Nat.testBit 0 i = x _
    rw [hx _ (by omega)]; simp
  have hS : (fullSet K).testBit r = true := by rw [testBit_fullSet]; simp [hr.1]
  have hh : hist (fun t => evol x t 0) 0 = 3 := by
    show 2 + (x 0).toNat = 3
    rw [h0]; rfl
  have hc' : closes K k v out n 0 (evol x 0 0) (fullSet K) (hist (fun t => evol x t 0) 0) = true := by
    rw [hh, show evol x 0 0 = true from h0]; exact hc
  obtain ⟨t, _, h2, h3⟩ := closes_sound hK x hout n 0 0 _ r hL hr hS hc'
  obtain ⟨h4, h5⟩ := stop_spec h3
  refine ⟨t + 1 - k, by omega, fun i hi => ?_⟩
  have := h5 (k - 1 - i) (by omega)
  rw [← this]
  show evol x _ 0 = evol x _ 0
  congr 1; omega

/-- One accepted tree. -/
theorem reads {K k v n : Nat} (hK : 0 < K) (hc : closes K k v (fun _ => false) n 0 true (fullSet K) 3 = true)
    {x : Int → Bool} (hx : ∀ p : Int, p < 0 → x p = false) (h0 : x 0 = true) : Reads x k v n :=
  reads_of_out hK hc hx h0 fun _ => rfl

/-- One tree in two parts. -/
theorem reads_two {K k v n s a : Nat} (hK : 0 < K)
    (h1 : closes K k v (cut s 0 a) n 0 true (fullSet K) 3 = true)
    (h2 : closes K k v (cut s a (2 ^ (s + 2))) n 0 true (fullSet K) 3 = true)
    {x : Int → Bool} (hx : ∀ p : Int, p < 0 → x p = false) (h0 : x 0 = true) : Reads x k v n := by
  by_cases h : hist (fun t => evol x t 0) s < a
  · exact reads_of_out hK h1 hx h0 (cut_false (by omega) h)
  · exact reads_of_out hK h2 hx h0 (cut_false (by omega) (hist_lt _ _))

/-- One tree in three parts. -/
theorem reads_three {K k v n s a b : Nat} (hK : 0 < K)
    (h1 : closes K k v (cut s 0 a) n 0 true (fullSet K) 3 = true)
    (h2 : closes K k v (cut s a b) n 0 true (fullSet K) 3 = true)
    (h3 : closes K k v (cut s b (2 ^ (s + 2))) n 0 true (fullSet K) 3 = true)
    {x : Int → Bool} (hx : ∀ p : Int, p < 0 → x p = false) (h0 : x 0 = true) : Reads x k v n := by
  by_cases h : hist (fun t => evol x t 0) s < a
  · exact reads_of_out hK h1 hx h0 (cut_false (by omega) h)
  · by_cases h' : hist (fun t => evol x t 0) s < b
    · exact reads_of_out hK h2 hx h0 (cut_false (by omega) h')
    · exact reads_of_out hK h3 hx h0 (cut_false (by omega) (hist_lt _ _))

/-! ## The eight trees -/

theorem c110 : closes 5 3 6 (fun _ => false) 2 0 true (fullSet 5) 3 = true := by decide +kernel
theorem c101 : closes 5 3 5 (fun _ => false) 6 0 true (fullSet 5) 3 = true := by decide +kernel
theorem c100 : closes 6 3 4 (fun _ => false) 9 0 true (fullSet 6) 3 = true := by decide +kernel
theorem c001 : closes 6 3 1 (fun _ => false) 12 0 true (fullSet 6) 3 = true := by decide +kernel
theorem c010 : closes 6 3 2 (fun _ => false) 14 0 true (fullSet 6) 3 = true := by decide +kernel
theorem c011 : closes 7 3 3 (fun _ => false) 28 0 true (fullSet 7) 3 = true := by decide +kernel

set_option Elab.async false

theorem c111 : closes 15 3 7 (fun _ => false) 496 0 true (fullSet 15) 3 = true := by decide +kernel
theorem c000a : closes 15 3 0 (cut 90 0 4438454482474528602220501309) 406 0 true (fullSet 15) 3 = true := by
  decide +kernel
theorem c000b : closes 15 3 0 (cut 90 4438454482474528602220501309 4438454482474528602226252284) 406 0
    true (fullSet 15) 3 = true := by decide +kernel
theorem c000c : closes 15 3 0 (cut 90 4438454482474528602226252284 (2 ^ 92)) 406 0 true (fullSet 15) 3 = true := by
  decide +kernel

/-! ## The theorems -/

/-- **Every word of three letters.** If the row is white at every site `< 0` and black at site `0`,
the center column contains every word of three letters by tick 496. The right half is arbitrary,
finite or infinite. -/
theorem every_three (x : Int → Bool) (hx : ∀ p : Int, p < 0 → x p = false) (h0 : x 0 = true)
    (a b c : Bool) : ∃ t, t + 2 ≤ 496 ∧ evol x t 0 = a ∧ evol x (t + 1) 0 = b ∧ evol x (t + 2) 0 = c := by
  have use : ∀ v n, n ≤ 496 → Reads x 3 v n → v.testBit 2 = a → v.testBit 1 = b → v.testBit 0 = c →
      ∃ t, t + 2 ≤ 496 ∧ evol x t 0 = a ∧ evol x (t + 1) 0 = b ∧ evol x (t + 2) 0 = c := by
    intro v n hn ⟨t, ht, hr⟩ ha hb hc
    exact ⟨t, by omega, by rw [← ha]; exact hr 0 (by omega), by rw [← hb]; exact hr 1 (by omega),
      by rw [← hc]; exact hr 2 (by omega)⟩
  cases a <;> cases b <;> cases c
  · exact use 0 406 (by omega) (reads_three (by omega) c000a c000b c000c hx h0) (by decide) (by decide) (by decide)
  · exact use 1 12 (by omega) (reads (by omega) c001 hx h0) (by decide) (by decide) (by decide)
  · exact use 2 14 (by omega) (reads (by omega) c010 hx h0) (by decide) (by decide) (by decide)
  · exact use 3 28 (by omega) (reads (by omega) c011 hx h0) (by decide) (by decide) (by decide)
  · exact use 4 9 (by omega) (reads (by omega) c100 hx h0) (by decide) (by decide) (by decide)
  · exact use 5 6 (by omega) (reads (by omega) c101 hx h0) (by decide) (by decide) (by decide)
  · exact use 6 2 (by omega) (reads (by omega) c110 hx h0) (by decide) (by decide) (by decide)
  · exact use 7 496 (by omega) (reads (by omega) c111 hx h0) (by decide) (by decide) (by decide)

theorem evol_shift (x : Int → Bool) (s : Nat) (j : Int) : ∀ t p,
    evol (fun q => evol x s (q + j)) t p = evol x (s + t) (p + j)
  | 0, p => rfl
  | t + 1, p => by
    show rule (evol _ t (p - 1)) (evol _ t p) (evol _ t (p + 1)) = rule _ _ _
    rw [evol_shift x s j t, evol_shift x s j t, evol_shift x s j t,
      show p - 1 + j = p + j - 1 by omega, show p + 1 + j = p + j + 1 by omega]
    rfl

/-- The same at any site `j` and tick `s`: when `j` is black and everything left of it is white. -/
theorem every_three_at (x : Int → Bool) (s : Nat) (j : Int) (hx : ∀ p : Int, p < j → evol x s p = false)
    (h0 : evol x s j = true) (a b c : Bool) :
    ∃ t, s ≤ t ∧ t + 2 ≤ s + 496 ∧ evol x t j = a ∧ evol x (t + 1) j = b ∧ evol x (t + 2) j = c := by
  obtain ⟨t, ht, h1, h2, h3⟩ := every_three (fun q => evol x s (q + j))
    (fun p hp => hx _ (by omega)) (by show evol x s (0 + j) = true; rw [Int.zero_add]; exact h0) a b c
  rw [evol_shift, Int.zero_add] at h1 h2 h3
  exact ⟨s + t, by omega, by omega, h1, by rw [Nat.add_assoc]; exact h2, by rw [Nat.add_assoc]; exact h3⟩

/-- The edge moves one site left per tick. -/
theorem edge (x : Int → Bool) (m : Int) (hm : x m = true) (hx : ∀ p : Int, p < m → x p = false) :
    ∀ t : Nat, evol x t (m - t) = true ∧ ∀ p : Int, p < m - t → evol x t p = false
  | 0 => ⟨by simpa [evol] using hm, fun p hp => hx p (by simpa using hp)⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := edge x m hm hx t
    have e : (m - ((t + 1 : Nat) : Int)) + 1 = m - t := by omega
    constructor
    · show rule _ _ _ = true
      rw [h2 _ (by omega), h2 _ (by omega), e, h1]; rfl
    · intro p hp
      show rule _ _ _ = false
      rw [h2 _ (by omega), h2 _ (by omega), h2 _ (by omega)]; rfl

/-- **Every column at or left of the leftmost black cell contains every word of three letters.** -/
theorem every_three_left (x : Int → Bool) (m : Int) (hm : x m = true) (hx : ∀ p : Int, p < m → x p = false)
    (j : Int) (hj : j ≤ m) (a b c : Bool) :
    ∃ t, evol x t j = a ∧ evol x (t + 1) j = b ∧ evol x (t + 2) j = c := by
  obtain ⟨h1, h2⟩ := edge x m hm hx (m - j).toNat
  have e : m - (((m - j).toNat : Nat) : Int) = j := by omega
  rw [e] at h1 h2
  obtain ⟨t, _, _, h⟩ := every_three_at x _ j h2 h1 a b c
  exact ⟨t, h⟩

/-- **No word that misses three letters, whatever its period.** Let `w` be any sequence of colours,
periodic or not, with a black cell and without some word `a b c` of three letters. Then no row with
a white left half has `w` as its center column. -/
theorem no_center (w : Nat → Bool) (hb : ∃ t, w t = true) (a b c : Bool)
    (miss : ∀ t, ¬ (w t = a ∧ w (t + 1) = b ∧ w (t + 2) = c))
    (x : Int → Bool) (hx : ∀ p : Int, p < 0 → x p = false) : ¬ ∀ t, evol x t 0 = w t := by
  intro h
  -- the first black tick
  have first : ∃ s, evol x s 0 = true ∧ ∀ t, t < s → evol x t 0 = false := by
    obtain ⟨t, ht⟩ := hb
    rw [← h t] at ht
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases hs : ∃ u, u < t ∧ evol x u 0 = true
      · obtain ⟨u, hu, hu'⟩ := hs; exact ih u hu hu'
      · refine ⟨t, ht, fun u hu => ?_⟩
        cases hc : evol x u 0 with
        | false => rfl
        | true => exact absurd ⟨u, hu, hc⟩ hs
  obtain ⟨s, hs, hw⟩ := first
  have white : ∀ t, t ≤ s → ∀ p : Int, p < 0 → evol x t p = false := by
    intro t
    induction t with
    | zero => intro _ p hp; exact hx p hp
    | succ t ih =>
      intro ht p hp
      have i1 := ih (by omega) (p - 1) (by omega)
      have i2 := ih (by omega) p hp
      have i3 : evol x t (p + 1) = false := by
        by_cases hq : p + 1 < 0
        · exact ih (by omega) (p + 1) hq
        · rw [show p + 1 = 0 by omega]; exact hw t (by omega)
      show rule _ _ _ = false
      rw [i1, i2, i3]; rfl
  obtain ⟨t, _, _, h1, h2, h3⟩ := every_three_at x s 0 (white s (Nat.le_refl s)) hs a b c
  exact miss t ⟨by rw [← h]; exact h1, by rw [← h]; exact h2, by rw [← h]; exact h3⟩

/-! ## Every tick of every configuration: a finite white gap is enough -/

/-- Rows that agree at every site `≥ -n` agree at every site `≥ t - n` after `t` ticks. -/
theorem agree_east {x y : Int → Bool} {n : Int} (h : ∀ p : Int, -n ≤ p → x p = y p) :
    ∀ (t : Nat) (p : Int), t - n ≤ p → evol x t p = evol y t p
  | 0, p, hp => h p (by omega)
  | t + 1, p, hp => by
    show rule _ _ _ = rule _ _ _
    rw [agree_east h t (p - 1) (by omega), agree_east h t p (by omega), agree_east h t (p + 1) (by omega)]

/-- One tree, for a black cell with `n` white cells on its left: the word `(k, v)` is read within
`n` ticks. No assumption on the sites further left or on the right half. -/
theorem gap_reads {k v n : Nat}
    (H : ∀ y : Int → Bool, (∀ p : Int, p < 0 → y p = false) → y 0 = true → Reads y k v n)
    (x : Int → Bool) (s : Nat) (j : Int) (h0 : evol x s j = true)
    (hx : ∀ p : Int, j - n ≤ p → p < j → evol x s p = false) :
    ∃ t, s ≤ t ∧ t + k ≤ s + n + 1 ∧ ∀ i, i < k → evol x (t + i) j = v.testBit (k - 1 - i) := by
  let y : Int → Bool := fun p => if p < -(n : Int) then false else evol x s (p + j)
  have hy : ∀ p : Int, p < 0 → y p = false := by
    intro p hp
    show (if p < -(n : Int) then false else evol x s (p + j)) = false
    by_cases h : p < -(n : Int)
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact hx _ (by omega) (by omega)
  have hy0 : y 0 = true := by
    show (if (0 : Int) < -(n : Int) then false else evol x s (0 + j)) = true
    rw [ite_eq_right (by omega), Int.zero_add]; exact h0
  obtain ⟨t, ht, hr⟩ := H y hy hy0
  refine ⟨s + t, by omega, by omega, fun i hi => ?_⟩
  have e := agree_east (x := fun q => evol x s (q + j)) (y := y) (n := n) (fun p hp => by
    show evol x s (p + j) = (if p < -(n : Int) then false else evol x s (p + j))
    rw [ite_eq_right (by omega)]) (t + i) 0 (by omega)
  rw [evol_shift, Int.zero_add] at e
  rw [Nat.add_assoc, e]; exact hr i hi

/-- **Every configuration, every tick, every site.** A black cell with 496 white cells directly on
its left is followed, in its own column and within 496 ticks, by every word of three letters. -/
theorem gap_every_three (x : Int → Bool) (s : Nat) (j : Int) (h0 : evol x s j = true)
    (hx : ∀ p : Int, j - 496 ≤ p → p < j → evol x s p = false) (a b c : Bool) :
    ∃ t, s ≤ t ∧ t + 2 ≤ s + 496 ∧ evol x t j = a ∧ evol x (t + 1) j = b ∧ evol x (t + 2) j = c := by
  have use : ∀ v n, n ≤ 496 → (∀ y : Int → Bool, (∀ p : Int, p < 0 → y p = false) → y 0 = true → Reads y 3 v n) →
      v.testBit 2 = a → v.testBit 1 = b → v.testBit 0 = c →
      ∃ t, s ≤ t ∧ t + 2 ≤ s + 496 ∧ evol x t j = a ∧ evol x (t + 1) j = b ∧ evol x (t + 2) j = c := by
    intro v n hn H ha hb hc
    obtain ⟨t, h1, h2, hr⟩ := gap_reads H x s j h0 (fun p h3 h4 => hx p (by omega) h4)
    exact ⟨t, h1, by omega, by rw [← ha]; exact hr 0 (by omega), by rw [← hb]; exact hr 1 (by omega),
      by rw [← hc]; exact hr 2 (by omega)⟩
  cases a <;> cases b <;> cases c
  · exact use 0 406 (by omega) (fun y h h' => reads_three (by omega) c000a c000b c000c h h') (by decide) (by decide) (by decide)
  · exact use 1 12 (by omega) (fun y h h' => reads (by omega) c001 h h') (by decide) (by decide) (by decide)
  · exact use 2 14 (by omega) (fun y h h' => reads (by omega) c010 h h') (by decide) (by decide) (by decide)
  · exact use 3 28 (by omega) (fun y h h' => reads (by omega) c011 h h') (by decide) (by decide) (by decide)
  · exact use 4 9 (by omega) (fun y h h' => reads (by omega) c100 h h') (by decide) (by decide) (by decide)
  · exact use 5 6 (by omega) (fun y h h' => reads (by omega) c101 h h') (by decide) (by decide) (by decide)
  · exact use 6 2 (by omega) (fun y h h' => reads (by omega) c110 h h') (by decide) (by decide) (by decide)
  · exact use 7 496 (by omega) (fun y h h' => reads (by omega) c111 h h') (by decide) (by decide) (by decide)

/-- **Any onset.** If a column misses some word of three letters from tick `T` on, then at each later
black tick of this column one of the 496 sites on its left is black. Any configuration, so in
particular every row whose column `j` is periodic from tick `T` on with at most seven different
factors of length three, for example with a period of at most seven. -/
theorem gap_bound (x : Int → Bool) (T : Nat) (j : Int) (a b c : Bool)
    (miss : ∀ t, T ≤ t → ¬ (evol x t j = a ∧ evol x (t + 1) j = b ∧ evol x (t + 2) j = c))
    (s : Nat) (hs : T ≤ s) (h0 : evol x s j = true) :
    ∃ p : Int, j - 496 ≤ p ∧ p < j ∧ evol x s p = true := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨t, h1, _, h2⟩ := gap_every_three x s j h0 (fun p h3 h4 => by
    cases hc : evol x s p with
    | false => rfl
    | true => exact absurd ⟨p, h3, h4, hc⟩ hne) a b c
  exact miss t (by omega) h2

end Ruliology.CellularAutomata.Rule30ThreeWords
