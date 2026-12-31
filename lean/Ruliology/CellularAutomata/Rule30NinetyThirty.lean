module

public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30NinetyWest

/-!
# Rule 90 left of 0, Rule 30 from 0 on: the center never repeats

A two-rule machine: the cells left of `0` follow Rule 90, the cells `0, …, 12` follow Rule 30, and nothing is assumed about the cells from `13` on. The left
half is Rule 90, so this says nothing about Rule 30 itself, and nothing here decides Problem 1.

* `never_periodic`: from every start with finitely many, and at least one, black cells left of `0` the center is not eventually periodic. The center cell and
  the right half of the start are arbitrary.
* `ninetyThirty_never_periodic`: Rule 90 left of `0` and Rule 30 from `0` on. From every first row with finitely many black cells left of `0`, except the
  white row, the center is not eventually periodic. `one_block_not_periodic` is the case of one block of black cells, for example one cell at any distance.
* `not_periodic_of_pair`: with Rule 30 at the cells `0` and `1` only and finitely many black cells left of `0`, two consecutive black ticks of the center, at any
  time, are enough.

**Prior work.** `Rule30NinetyWest` has the case of a white left half (`ninetyThirty_not_periodic`, used here). For a start with black cells on the left it
gives the shape of a repeating center (`repeat_shape`) and leaves open whether one exists. With Rule 30 up to cell `12` none exists; with Rule 30 at fewer cells
this stays open. `Rule30PairEcho` and `Rule30LeftBand` have Rule 30 also at cells left of `0` and start from a white left half.

**Method.**
1. Let the center repeat a word `w`. The left half of the start is what Rule 90 makes in some ticks of a white row beside some column (`exists_half`). Let `F`
   be this column, continued by the center. Near the tick `2^(k+1)` the left neighbor of the center is an echo of `w` plus a copy of `F` (`Rep.near`). Beside
   a white center a black cell `1` stays black, and this forces `F` to be black only where `w` is (`Rep.dominated`).
2. Call the color of cell `1` just before a black tick the label of this tick. All labels change from `k` to `k+1`, and the copy of `F` changes them at its
   black ticks. So beside the same word there are strips of the cells `1, …, 12`, of any length, with the labels `d`, `!d`, `d xor F` and `!(d xor F)`, and
   `F` has a first black tick `b` (`strips_of_repeat`). Cell `13` is free in a strip.
3. These four strips do not exist (`no_strips`). Start a few black ticks after `b` and go backwards in time with the sets of rows that fit all later ticks,
   one set for each strip. A set of rows is a number with `4096` bits, and one step backwards is a few shifts of it (`level`). The letters are the numbers of
   white ticks between black ticks, minus `1`. A letter `≥ 3` has no past. Two letters `0` have only letters `0` before them; `w` is periodic, so then all its
   letters are `0`. Without two adjacent letters `0` there is no letter `0`. Eleven letters `1` have only letters `1` before them. This leaves the words with
   only `0`, with only `1`, and with `1`, `2` and at most ten letters `1` in a row, and for each of them one set is empty after a bounded number of letters.

The seven searches (`chkLong` to `chkTen`) are evaluated by the kernel in about a minute, no table is stored.

**Limits.** The left start must be finite: every sequence is the center of some infinite left half, which one finds column by column. With Rule 90 on the
whole line the statement is false: from the black cells `-1` and `1` the center stays white. With strips of `11` cells the sets of rows do not become empty (a
computer search, not part of this file), so this method needs Rule 30 up to cell `12`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NinetyThirty

open Rule30Jen (EventuallyPeriodic)
open Rule30StripCertificates (fullSet)
open Rule30FastImage (bm testBit_bm testBit_fullSet)
open Rule30NinetyWest

variable {x : Nat → Int → Bool} {M T P k0 k1 : Nat} {w : Int → Bool}

/-! ### The word of a repeating center -/

/-- A run whose center repeats the word `w` from tick `T` on, with finitely many black cells left of `0`; `k0`, `k1` are the levels from which the word is
invariant under the shifts `Hh k1 k`. -/
structure Rep (x : Nat → Int → Bool) (M T P : Nat) (w : Int → Bool) (k1 k0 : Nat) : Prop where
  m : Hybrid x
  white : ∀ p : Int, p < -(M:Int) → x 0 p = false
  hP : 0 < P
  per : ∀ a, w (a+P) = w a
  col : ∀ t : Nat, T ≤ t → x t 0 = w t
  hk : T + P + M + 2 ≤ k1
  single : ∀ t, w t = true → w (t+1) = false
  inv : ∀ k, k0 ≤ k → ∀ t, w (t + Hh k1 k) = w t

theorem Rep.data (r : Rep x M T P w k1 k0) : Data P w (Rr w k1) (Hh k1) := Rule30NinetyWest.data r.m r.white r.hP r.per r.col r.hk

/-- every eventually periodic center gives such a word -/
theorem exists_rep (m : Hybrid x) (white : ∀ p : Int, p < -(M:Int) → x 0 p = false) (h : EventuallyPeriodic fun t => x t 0) :
    ∃ T P w k1 k0, Rep x M T P w k1 k0 := by
  obtain ⟨T, P, hP, hc⟩ := h
  obtain ⟨w, per, h⟩ := exists_word hP hc
  obtain ⟨k0, pk⟩ := packing (Rule30NinetyWest.data m white hP per h (k1 := T + P + M + 2) (Nat.le_refl _))
  exact ⟨T, P, w, T + P + M + 2, k0, m, white, hP, per, h, Nat.le_refl _, (pk k0 (Nat.le_refl _)).1, fun k hk => (pk k hk).2⟩

/-! ### The left half beside a given center, and its past -/

/-- the left half beside a given center `v`, white at the start -/
def half (v : Int → Bool) : Nat → Int → Bool
  | 0, p => p == 0 && v 0
  | t+1, p => if p < 0 then xor (half v t (p-1)) (half v t (p+1)) else p == 0 && v ((t+1 : Nat) : Int)

theorem half_west (v : Int → Bool) (t : Nat) (p : Int) (h : p < 0) : half v (t+1) p = xor (half v t (p-1)) (half v t (p+1)) := by simp only [half, h, ite_true]

theorem half_zero (v : Int → Bool) (t : Nat) : half v t 0 = v t := by cases t <;> simp [half]

/-- `jump` and `outside` of `Rule30NinetyWest`, for `half` -/
theorem half_jump (v : Int → Bool) (k t i : Nat) :
    half v (t+2^k) (-((i+2^k : Nat) : Int)) = xor (half v t (-(i:Int))) (half v t (-((i+2*2^k : Nat) : Int))) := by
  induction k generalizing t i with
  | zero =>
    rw [Nat.pow_zero, half_west v t (-((i+1 : Nat) : Int)) (by omega), Bool.xor_comm,
      show -((i+1 : Nat) : Int) + 1 = -(i:Int) by omega, show -((i+1 : Nat) : Int) - 1 = -((i+2*1 : Nat) : Int) by omega]
  | succ k ih =>
    have a := ih (t+2^k) (i+2^k)
    have b := ih t i
    have c := ih t (i+2*2^k)
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    rw [show t+2^(k+1) = t+2^k+2^k by omega, show i+2^(k+1) = i+2^k+2^k by omega, a, b,
      show i+2^k+2*2^k = i+2*2^k+2^k by omega, c, show i+2*2^k+2*2^k = i+2*2^(k+1) by omega]
    cases half v t (-(i:Int)) <;> cases half v t (-((i+2*2^k : Nat) : Int)) <;> cases half v t (-((i+2*2^(k+1) : Nat) : Int)) <;> rfl

theorem half_outside (v : Int → Bool) (t i : Nat) (h : t < i) : half v t (-(i:Int)) = false := by
  induction t generalizing i with
  | zero => simp only [half, Bool.and_eq_false_iff, beq_eq_false_iff_ne]; left; omega
  | succ t ih =>
    rw [half_west v t _ (by omega), show -(i:Int)-1 = -((i+1 : Nat):Int) by omega, show -(i:Int)+1 = -((i-1 : Nat):Int) by omega,
      ih _ (by omega), ih _ (by omega)]; rfl

theorem half_congr {v v' : Int → Bool} (t : Nat) (h : ∀ n : Nat, n < t → v n = v' n) (p : Int) (hp : p < 0) : half v t p = half v' t p := by
  induction t generalizing p with
  | zero => simp only [half]; rw [beq_eq_false_iff_ne.2 (by omega : p ≠ 0)]; rfl
  | succ t ih =>
    have ih' := ih fun n hn => h n (by omega)
    rw [half_west v t p hp, half_west v' t p hp, ih' (p-1) (by omega)]
    by_cases c : p + 1 = 0
    · rw [c, half_zero, half_zero, h t (by omega)]
    · rw [ih' (p+1) (by omega)]

/-- `F` is the center, continued to the `M` ticks before the start: the left half of the start is what Rule 90 makes beside `F` in `M` ticks from a white left
half. -/
structure Past (x : Nat → Int → Bool) (M : Nat) (F : Int → Bool) : Prop where
  now : ∀ t : Nat, F t = x t 0
  start : ∀ p : Int, p < 0 → x 0 p = half (fun n => F (n - M)) M p

/-- every left half with finitely many black cells has such a past -/
theorem exists_half (M : Nat) (l : Int → Bool) (h : ∀ p : Int, p < -(M:Int) → l p = false) : ∃ v : Int → Bool, ∀ p : Int, p < 0 → l p = half v M p := by
  induction M generalizing l with
  | zero => exact ⟨fun _ => false, fun p hp => by rw [h p (by omega)]; simp [half]⟩
  | succ M ih =>
    -- the row one tick earlier, from the far left on
    let g : Nat → Bool := fun i => Nat.rec (motive := fun _ => Bool × Bool) (false, false) (fun i q => (q.2, xor (l (-((M+1 : Nat):Int) + i)) q.1)) i |>.1
    have g2 : ∀ i : Nat, g (i+2) = xor (l (-((M+1 : Nat):Int) + i)) (g i) := fun i => rfl
    let e : Int → Bool := fun q => if q < -((M:Int)+2) then false else g (q + M + 2).toNat
    have far : ∀ q : Int, q < -(M:Int) → e q = false := fun q hq => by
      show (if _ then _ else _) = false
      split
      · rfl
      · have : (q + M + 2).toNat = 0 ∨ (q + M + 2).toNat = 1 := by omega
        rcases this with c | c <;> rw [c] <;> rfl
    have step : ∀ p : Int, l p = xor (e (p-1)) (e (p+1)) := fun p => by
      by_cases c : p < -((M:Int)+1)
      · rw [h p (by omega), far _ (by omega), far _ (by omega)]; rfl
      · have e1 : e (p+1) = g ((p + M + 1).toNat + 2) := by
          show (if p + 1 < -((M:Int)+2) then false else g (p + 1 + M + 2).toNat) = _
          rw [ite_eq_right (by omega), show (p + 1 + M + 2).toNat = (p + M + 1).toNat + 2 by omega]
        have e2 : e (p-1) = g (p + M + 1).toNat := by
          show (if p - 1 < -((M:Int)+2) then false else g (p - 1 + M + 2).toNat) = _
          rw [ite_eq_right (by omega), show (p - 1 + M + 2).toNat = (p + M + 1).toNat by omega]
        rw [e1, e2, g2, show -((M+1 : Nat):Int) + ((p + M + 1).toNat : Int) = p by omega]
        cases l p <;> cases g (p + M + 1).toNat <;> rfl
    obtain ⟨v, hv⟩ := ih e far
    refine ⟨fun n => if n = M then e 0 else v n, fun p hp => ?_⟩
    have same : ∀ q : Int, q < 0 → half (fun n => if n = M then e 0 else v n) M q = half v M q := fun q hq =>
      half_congr M (fun n hn => ite_eq_right (by omega)) q hq
    rw [half_west _ _ _ hp, same _ (by omega), step p, hv (p-1) (by omega)]
    by_cases c : p + 1 = 0
    · rw [c, half_zero]; congr 1; exact (ite_eq_left rfl).symm
    · rw [same _ (by omega), hv (p+1) (by omega)]

theorem exists_past (white : ∀ p : Int, p < -(M:Int) → x 0 p = false) : ∃ F, Past x M F := by
  obtain ⟨v, hv⟩ := exists_half M (x 0) white; exact
    ⟨fun j => if j < 0 then v (j + M) else x j.toNat 0, fun t => ite_eq_right (by omega), fun p hp => by
      rw [hv p hp]; refine half_congr M (fun n hn => ?_) p hp
      show v n = if (n:Int) - M < 0 then v ((n:Int) - M + M) else _
      rw [ite_eq_left (by omega)]; congr 1; omega⟩

theorem Past.white {F : Int → Bool} (q : Past x M F) (p : Int) (hp : p < -(M:Int)) : x 0 p = false := by
  rw [q.start p (by omega)]
  have := half_outside (fun n => F (n - M)) M (-p).toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega), Int.neg_neg] at this; exact this

theorem Past.row {F : Int → Bool} (q : Past x M F) (m : Hybrid x) (t : Nat) (p : Int) (hp : p ≤ 0) : x t p = half (fun n => F (n - M)) (M+t) p := by
  have mid : ∀ t : Nat, x t 0 = half (fun n => F (n - M)) (M+t) 0 := fun t => by
    rw [half_zero, ← q.now]; show F _ = F _; congr 1; omega
  induction t generalizing p with
  | zero =>
    by_cases c : p = 0
    · rw [c]; exact mid 0
    · exact q.start p (by omega)
  | succ t ih =>
    by_cases c : p = 0
    · rw [c]; exact mid (t+1)
    · rw [m.west t p (by omega), ih _ (by omega), ih _ (by omega), ← Nat.add_assoc, half_west _ _ p (by omega)]

variable {F : Int → Bool}

/-! ### Domination -/

/-- the tick at which the copy that arrives after level `k` reads tick `j`, which may lie before the start -/
def tau (k1 k : Nat) (j : Int) : Nat := (Hh k1 k - 1 + j).toNat

theorem Rep.big (r : Rep x M T P w k1 k0) (k : Nat) : T + P + M + 2 + k < 2^(k+k1) ∧ Hh k1 k = 2*((2^(k+k1) : Nat) : Int) := by
  have := @Nat.lt_two_pow_self (k+k1); have := r.hk
  refine ⟨by omega, ?_⟩
  unfold Hh; rw [Int.natCast_pow, Int.pow_succ]; show (2:Int)^(k+k1) * 2 = 2 * 2^(k+k1); omega

theorem Rep.cast (r : Rep x M T P w k1 k0) (k : Nat) {j : Int} (lo : -(M:Int) ≤ j) : ((tau k1 k j : Nat) : Int) = j - 1 + Hh k1 k := by
  have := r.big k; unfold tau; omega

/-- the left neighbor at these ticks -/
theorem Rep.near (r : Rep x M T P w k1 k0) (q : Past x M F) {k : Nat} {j : Int} (hk : k0 ≤ k) (lo : -(M:Int) ≤ j) (hi : j ≤ k) :
    x (tau k1 k j) (-1) = xor (L w (k+k1) (j - 1)) (F j) := by
  have a := r.big k
  have e := r.cast k lo
  obtain ⟨n, hn⟩ : ∃ n : Nat, (n:Int) = M + j := ⟨(M+j).toNat, by omega⟩
  rw [rest r.m (k+k1) _ (by omega), echo_word r.col (by omega), e, L_shift (r.inv k hk)]
  have u := half_jump (fun n => F (n - M)) (k+k1) n 0
  rw [Nat.zero_add, half_outside _ n (0+2*2^(k+k1)) (by omega), Bool.xor_false] at u
  rw [q.row r.m _ _ (by omega), show M + (tau k1 k j + 1 - 2^(k+k1)) = n + 2^(k+k1) by omega, u]
  congr 1
  show half _ n 0 = _
  rw [half_zero]; show F _ = F _; congr 1; omega

theorem Rep.center (r : Rep x M T P w k1 k0) {k : Nat} (hk : k0 ≤ k) {j : Int} (lo : -(M:Int) ≤ j) : x (tau k1 k j) 0 = w (j - 1) := by
  have := r.big k; have := r.cast k lo; rw [r.col _ (by omega), r.cast k lo, r.inv k hk]

theorem Rep.tau_succ (r : Rep x M T P w k1 k0) (k : Nat) {j : Int} (lo : -(M:Int) ≤ j) : tau k1 k (j+1) = tau k1 k j + 1 := by
  have := r.big k; unfold tau; omega

theorem Rep.center' (r : Rep x M T P w k1 k0) {k : Nat} (hk : k0 ≤ k) {j : Int} (lo : -(M:Int) ≤ j) : x (tau k1 k j + 1) 0 = w j := by
  rw [← r.tau_succ k lo, r.center hk (by omega)]; congr 1; omega

/-- the right neighbor beside a white center -/
theorem Rep.beside (r : Rep x M T P w k1 k0) (q : Past x M F) {k : Nat} {j : Int} (hk : k0 ≤ k) (lo : -(M:Int) ≤ j) (hi : j ≤ k) (b : w (j - 1) = false) :
    x (tau k1 k j) 1 = xor (Rr w k1 k (j - 1)) (F j) := by
  have z := r.m.zero (tau k1 k j)
  rw [r.near q hk lo hi, r.center hk lo, r.center' hk lo, b] at z
  unfold Rr; rw [show j - 1 + 1 = j by omega, z]
  cases L w (k+k1) (j - 1) <;> cases F j <;> cases x (tau k1 k j) 1 <;> rfl

theorem Rep.rr_quiet (r : Rep x M T P w k1 k0) {k : Nat} (hk : k0 ≤ k) {a : Int} (h0 : w a = false) (h1 : w (a+1) = false) : Rr w k1 k a = false :=
  quiet r.data (r.inv k hk) h0 h1

theorem Rep.rr_succ (r : Rep x M T P w k1 k0) {k : Nat} (hk : k0 ≤ k) (a : Int) : Rr w k1 (k+1) a = xor (Rr w k1 k a) (w (a+1)) := by
  rw [r.data.step]; congr 1; rw [← r.inv k hk (a + 1 - Hh k1 k)]; congr 1; omega

/-- **Domination.** Every black tick of the center, also before the start, is a black tick of the repeating word. -/
theorem Rep.dominated (r : Rep x M T P w k1 k0) (q : Past x M F) {j : Int} (lo : -(M:Int) ≤ j) (b : F j = true) : w j = true := by
  cases wj : w j with
  | true => rfl
  | false =>
  exfalso
  cases c : w (j - 1) with
  | true =>
    have hk : k0 ≤ k0 + j.toNat := by omega
    have z := r.m.zero (tau k1 (k0+j.toNat) j)
    rw [r.near q hk lo (by omega), r.center hk lo, r.center' hk lo, c, wj, b,
      at_black r.m r.white r.hP r.per r.col (by have := r.hk; omega) c, show j - 1 + 1 = j by omega, wj] at z
    simp at z
  | false =>
    -- the right neighbor is black and stays black as long as the word is white
    have stay : ∀ i : Nat, (∀ i' : Nat, i' < i → w (j + i') = false) → ∀ k : Nat, k0 ≤ k → j + i ≤ k → x (tau k1 k (j+i)) 1 = true := by
      intro i; induction i with
      | zero =>
        intro _ k hk hi
        rw [show j + ((0:Nat):Int) = j by omega, r.beside q hk lo (by omega) c, r.rr_quiet hk c (by rw [show j - 1 + 1 = j by omega]; exact wj), b]; rfl
      | succ i ih =>
        intro h k hk hi
        have o := r.m.one (tau k1 k (j+i))
        have e : w (j + i - 1) = false := by
          cases i with
          | zero => rw [← c]; congr 1; omega
          | succ i => have := h i (by omega); rw [← this]; congr 1; omega
        rw [r.center hk (by omega), e, ih (fun i' hi => h i' (by omega)) k hk (by omega)] at o
        rw [show j + ((i+1 : Nat):Int) = j + i + 1 by omega, r.tau_succ k (by omega)]
        exact o
    by_cases ex : ∃ n : Nat, w (j + n) = true
    · obtain ⟨n, hn, before⟩ := first _ ex
      have e : w (j + n - 1) = false := by
        cases n with
        | zero => simp at hn; rw [wj] at hn; cases hn
        | succ n => have := before n (by omega); rw [← this]; congr 1; omega
      have hk : k0 ≤ k0 + (j+n).toNat := by omega
      have s1 := stay n before (k0 + (j+n).toNat) hk (by omega)
      have s2 := stay n before (k0 + (j+n).toNat + 1) (by omega) (by omega)
      rw [r.beside q hk (by omega) (by omega) e] at s1
      rw [r.beside q (by omega) (by omega) (by omega) e, r.rr_succ hk, show j + n - 1 + 1 = j + n by omega, hn] at s2
      revert s1 s2; cases Rr w k1 (k0 + (j+n).toNat) (j + n - 1) <;> cases F (j+n) <;> simp
    · have none : ∀ n : Nat, w (j + n) = false := fun n => by
        cases e : w (j + n) with
        | false => rfl
        | true => exact (ex ⟨n, e⟩).elim
      have hk : k0 ≤ k0 + (j+((T+M+1 : Nat):Int)).toNat := by omega
      have s := stay (T+M+1) (fun i _ => none i) _ hk (by omega)
      have e1 : w (j + ((T+M+1 : Nat):Int) - 1) = false := by have := none (T+M); rw [← this]; congr 1; omega
      have late : F (j + ((T+M+1 : Nat):Int)) = false := by
        have h := q.now (j + ((T+M+1 : Nat):Int)).toNat
        rw [Int.toNat_of_nonneg (by omega)] at h
        rw [h, r.col _ (by omega), Int.toNat_of_nonneg (by omega)]; exact none _
      rw [r.beside q hk (by omega) (by omega) e1, r.rr_quiet hk e1 (by rw [Int.sub_add_cancel]; exact none _), late] at s
      cases s

/-- **One pair is enough.** Finitely many black cells left of `0`, any center cell, any right half: if the center is black at two consecutive ticks at any time,
it is not eventually periodic. -/
theorem not_periodic_of_pair (m : Hybrid x) (white : ∀ p : Int, p < -(M:Int) → x 0 p = false) {t : Nat} (b : x t 0 = true) (b' : x (t+1) 0 = true) :
    ¬ EventuallyPeriodic fun t => x t 0 := by
  intro h
  obtain ⟨F, q⟩ := exists_past white
  obtain ⟨T, P, w, k1, k0, r⟩ := exists_rep m white h
  have h2 := r.dominated q (j := ((t+1 : Nat) : Int)) (by omega) (by rw [q.now]; exact b')
  rw [Int.natCast_succ, r.single _ (r.dominated q (by omega) (by rw [q.now]; exact b))] at h2; cases h2

/-! ### Rule 30 at more cells: strips beside the word -/

/-- a word of period `P` without two consecutive black ticks -/
structure Word (w : Int → Bool) (P : Nat) : Prop where
  hP : 0 < P
  per : ∀ a, w (a+P) = w a
  single : ∀ a, w a = true → w (a+1) = false

/-- `y j p` is the color of cell `p ∈ {1, …, K}` (cell `K+1` is free) at tick `j`, `-J ≤ j ≤ J`, beside the center `w`. They follow Rule 30; at a white tick
cell `1` is black exactly if the next tick is black with label `l`. -/
structure Strip (K : Nat) (w l : Int → Bool) (J : Nat) (y : Int → Nat → Bool) : Prop where
  first : ∀ j : Int, -(J:Int) ≤ j → j < J → y (j+1) 1 = xor (w j) (y j 1 || y j 2)
  rest : ∀ (j : Int) (p : Nat), -(J:Int) ≤ j → j < J → 1 ≤ p → p < K → y (j+1) (p+1) = xor (y j p) (y j (p+1) || y j (p+2))
  label : ∀ j : Int, -(J:Int) ≤ j → j < J → w j = false → y j 1 = (w (j+1) && l (j+1))

/-- For every `J` there are labels `d` of the black ticks with strips for the labels `d`, `!d`, `d xor F` and `!(d xor F)` on `-J, …, J`. -/
def Strips (K : Nat) (w F : Int → Bool) : Prop :=
  ∀ J : Nat, ∃ d : Int → Bool, ∀ s : Bool, (∃ y, Strip K w (fun j => xor s (d j)) J y) ∧ ∃ y, Strip K w (fun j => xor s (xor (d j) (F j))) J y

/-- beside a white column the left half stays white -/
theorem half_white (v : Int → Bool) (J : Nat) (h0 : ∀ n : Nat, n < J → v n = false) : ∀ i : Nat, i ≤ J → ∀ p : Int, p < 0 → half v i p = false := by
  intro i; induction i with
  | zero => intro _ p hp; simp only [half]; rw [beq_eq_false_iff_ne.2 (by omega : p ≠ 0)]; rfl
  | succ i ih =>
    intro hi p hp
    rw [half_west _ _ _ hp, ih (by omega) (p-1) (by omega)]
    by_cases c : p + 1 = 0
    · rw [c, half_zero, h0 i (by omega)]; rfl
    · rw [ih (by omega) (p+1) (by omega)]; rfl

/-- the past may start earlier -/
theorem half_delay (v v' : Int → Bool) (J : Nat) (h0 : ∀ n : Nat, n < J → v' n = false) (h1 : ∀ n : Nat, v' ((J+n : Nat) : Int) = v n) (t : Nat) (p : Int)
    (hp : p ≤ 0) : half v' (J+t) p = half v t p := by
  induction t generalizing p with
  | zero =>
    by_cases c : p = 0
    · rw [c, half_zero, half_zero]; exact h1 0
    · rw [Nat.add_zero, half_white v' J h0 J (Nat.le_refl _) p (by omega)]; simp only [half]; rw [beq_eq_false_iff_ne.2 c]; rfl
  | succ t ih =>
    by_cases c : p = 0
    · rw [c, half_zero, half_zero]; exact h1 (t+1)
    · rw [← Nat.add_assoc, half_west _ _ p (by omega), half_west _ _ p (by omega), ih _ (by omega), ih _ (by omega)]

theorem Past.longer (q : Past x M F) (h : ∀ j : Int, j < -(M:Int) → F j = false) (J : Nat) : Past x (M+J) F where
  now := q.now
  start p hp := by
    rw [q.start p hp, Nat.add_comm M J]
    refine (half_delay (fun n => F (n - M)) (fun n => F (n - ((J+M : Nat):Int))) J (fun n hn => h _ (by omega)) (fun n => ?_) M p (by omega)).symm
    show F _ = F _; congr 1; omega

theorem Rep.longer (r : Rep x M T P w k1 k0) (J : Nat) : ∃ k0', Rep x (M+J) T P w (T + P + (M+J) + 2) k0' := by
  have white : ∀ p : Int, p < -((M+J : Nat):Int) → x 0 p = false := fun p hp => r.white p (by omega)
  obtain ⟨k, pk⟩ := packing (Rule30NinetyWest.data r.m white r.hP r.per r.col (Nat.le_refl _))
  exact ⟨k, r.m, white, r.hP, r.per, r.col, Nat.le_refl _, r.single, fun k' h => (pk k' h).2⟩

theorem Rep.rr_even (r : Rep x M T P w k1 k0) (n : Nat) (s : Bool) :
    ∃ k, k0 + n ≤ k ∧ ∀ j, w j = true → Rr w k1 k (j-1) = xor s (Rr w k1 k0 (j-1)) := by
  have flip : ∀ j, w j = true → ∀ i : Nat, Rr w k1 (k0+i+1) (j-1) = !Rr w k1 (k0+i) (j-1) := fun j b i => by
    rw [r.rr_succ (by omega), show j - 1 + 1 = j by omega, b, Bool.xor_true]
  have even : ∀ j, w j = true → ∀ i : Nat, Rr w k1 (k0+2*i) (j-1) = Rr w k1 k0 (j-1) := fun j b i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [show k0+2*(i+1) = k0+(2*i+1)+1 by omega, flip j b, show k0+(2*i+1) = k0+2*i+1 by omega, flip j b, ih, Bool.not_not]
  cases s with
  | false => exact ⟨k0+2*n, by omega, fun j b => by rw [even j b, Bool.false_xor]⟩
  | true => exact ⟨k0+2*n+1, by omega, fun j b => by rw [flip j b, even j b, Bool.true_xor]⟩

/-- the rows after level `k`, read `Q` ticks later, are a strip -/
theorem Rep.strip (r : Rep x M T P w k1 k0) (q : Past x M F) {K : Nat}
    (rule : ∀ (t p : Nat), 1 ≤ p → p < K → x (t+1) ((p+1 : Nat) : Int) = xor (x t p) (x t ((p+1 : Nat) : Int) || x t ((p+2 : Nat) : Int)))
    {J Q k : Nat} (hJ : J ≤ M) (hk : k0 ≤ k) (hQ : J + Q + 1 ≤ k) (shift : ∀ a : Int, w (a+Q) = w a) {l : Int → Bool}
    (hl : ∀ j, w j = true → -(J:Int) < j → xor (Rr w k1 k (j+Q-1)) (F (j+Q)) = l j) :
    Strip K w l J fun j p => x (tau k1 k (j+1+Q)) p where
  first j lo hi := by
    show x (tau k1 k (j+1+1+Q)) ((1:Nat):Int) = _
    rw [show j+1+1+(Q:Int) = j+1+Q+1 by omega, r.tau_succ k (by omega)]
    have := r.m.one (tau k1 k (j+1+Q))
    rw [r.center hk (by omega), show j+1+(Q:Int)-1 = j+Q by omega, shift] at this; exact this
  rest j p lo hi h1 h2 := by
    show x (tau k1 k (j+1+1+Q)) ((p+1 : Nat):Int) = _
    rw [show j+1+1+(Q:Int) = j+1+Q+1 by omega, r.tau_succ k (by omega)]; exact rule _ p h1 h2
  label j lo hi b := by
    show x (tau k1 k (j+1+Q)) ((1:Nat):Int) = _
    have b' : w (j+1+Q-1) = false := by rw [show j+1+(Q:Int)-1 = j+Q by omega, shift]; exact b
    have e := r.beside q hk (by omega) (by omega) b'
    refine Eq.trans e ?_
    cases c : w (j+1) with
    | true => rw [Bool.true_and]; exact hl (j+1) c (by omega)
    | false =>
      have f : F (j+1+Q) = false := by
        cases f : F (j+1+Q) with
        | false => rfl
        | true => have := r.dominated q (by omega) f; rw [shift, c] at this; cases this
      rw [f, r.rr_quiet hk b' (by rw [Int.sub_add_cancel, shift]; exact c)]; rfl

/-- **Reduction to strips.** Rule 90 left of `0`, Rule 30 at the cells `0, …, K`, anything further right. A repeating center gives four strips of `K` cells
beside its word `w`; `F` is a set of black ticks with a first tick `b`. -/
theorem strips_of_repeat {K : Nat} (m : Hybrid x)
    (rule : ∀ (t p : Nat), 1 ≤ p → p < K → x (t+1) ((p+1 : Nat) : Int) = xor (x t p) (x t ((p+1 : Nat) : Int) || x t ((p+2 : Nat) : Int)))
    (white : ∀ p : Int, p < -(M:Int) → x 0 p = false) (black : ∃ p : Int, p < 0 ∧ x 0 p = true) (h : EventuallyPeriodic fun t => x t 0) :
    ∃ (P : Nat) (w F : Int → Bool) (b : Int), Word w P ∧ w b = true ∧ F b = true ∧ (∀ j, j < b → F j = false) ∧ Strips K w F := by
  obtain ⟨T, P, w, k1, k0, r⟩ := exists_rep m white h
  obtain ⟨F0, q0⟩ := exists_past white
  obtain ⟨F, hF⟩ : ∃ F : Int → Bool, F = fun j => if j < -(M:Int) then false else F0 j := ⟨_, rfl⟩
  have F1 : ∀ j : Int, j < -(M:Int) → F j = false := fun j hj => by rw [hF]; exact ite_eq_left hj
  have F2 : ∀ j : Int, -(M:Int) ≤ j → F j = F0 j := fun j hj => by rw [hF]; exact ite_eq_right (by omega)
  have q : Past x M F := ⟨fun t => by rw [F2 _ (by omega)]; exact q0.now t, fun p hp => by
    rw [q0.start p hp]; exact half_congr (v := fun n => F0 (n - M)) (v' := fun n => F (n - M)) M (fun n _ => (F2 _ (by omega)).symm) p hp⟩
  have dom : ∀ j, F j = true → w j = true := fun j hj => by
    by_cases c : j < -(M:Int)
    · rw [F1 j c] at hj; cases hj
    · exact r.dominated q (by omega) hj
  -- if the column is white, the left half of the start is white
  obtain ⟨i, hi, before⟩ := first (fun i : Nat => F (-(M:Int) + i)) (Classical.byContradiction fun c => by
    obtain ⟨p, hp, b⟩ := black
    rw [q.start p hp, half_white (fun n => F (n - M)) M (fun n _ => ?_) M (Nat.le_refl _) p hp] at b
    · cases b
    · cases e : F ((n:Int) - M) with
      | false => rfl
      | true => exact (c ⟨n, by show F _ = true; rw [← e]; congr 1; omega⟩).elim)
  refine ⟨P, w, F, -(M:Int) + i, ⟨r.hP, r.per, r.single⟩, dom _ hi, hi, fun j hj => ?_, fun J => ?_⟩
  · by_cases c : j < -(M:Int)
    · exact F1 j c
    · have := before (j+M).toNat (by omega)
      rw [show -(M:Int) + ((j+M).toNat : Int) = j by omega] at this; exact this
  · obtain ⟨k0', r'⟩ := r.longer J
    have q' := q.longer F1 J
    refine ⟨fun j => Rr w (T+P+(M+J)+2) k0' (j-1), fun s => ⟨?_, ?_⟩⟩
    · -- late ticks: `F = w`
      obtain ⟨Q, hQ⟩ : ∃ Q : Nat, Q = P*(J+T+1) := ⟨_, rfl⟩
      have big : J+T+1 ≤ Q := by rw [hQ]; exact Nat.le_mul_of_pos_left _ r.hP
      have cast : (Q:Int) = P * ((J+T+1 : Nat):Int) := by rw [hQ, Int.natCast_mul]
      have shift : ∀ a : Int, w (a+Q) = w a := fun a => by rw [cast]; exact per_mul r.per a _
      obtain ⟨k, hk, e⟩ := r'.rr_even (J+Q+1) (!s)
      refine ⟨_, r'.strip q' (k := k) (Q := Q) rule (by omega) (by omega) (by omega) shift fun j b lo => ?_⟩
      have b' : w (j+Q) = true := by rw [shift]; exact b
      have late : F (j+Q) = true := by
        have n := q.now (j+Q).toNat
        rw [Int.toNat_of_nonneg (by omega)] at n
        rw [n, r.col _ (by omega), Int.toNat_of_nonneg (by omega)]; exact b'
      have per : Rr w (T+P+(M+J)+2) k0' (j+Q-1) = Rr w (T+P+(M+J)+2) k0' (j-1) := by
        unfold Rr
        have := L_per r.per (k := k0'+(T+P+(M+J)+2)) (a := j-1) ((J+T+1 : Nat):Int)
        rw [← cast, show j-1+(Q:Int) = j+Q-1 by omega] at this
        rw [this, show j+(Q:Int)-1+1 = j-1+1+Q by omega, shift]
      show _ = xor s (Rr w (T+P+(M+J)+2) k0' (j-1))
      rw [e _ b', late, per]; cases s <;> cases Rr w (T+P+(M+J)+2) k0' (j-1) <;> rfl
    · -- the window itself
      obtain ⟨k, hk, e⟩ := r'.rr_even (J+1) s
      refine ⟨_, r'.strip q' (k := k) (Q := 0) rule (by omega) (by omega) (by omega) (fun a => by congr 1; omega) fun j b lo => ?_⟩
      rw [show j + ((0:Nat):Int) = j by omega, e j b, Bool.xor_assoc]

/-! ### Sets of rows as numbers, one step backwards in time -/

/-- `f S`, with `S` evaluated first: the kernel then compares numbers, not terms -/
noncomputable def strict {α : Type} (S : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) S
/-- the same, but `true` if `S` is the empty set -/
noncomputable def live (S : Nat) (f : Nat → Bool) : Bool := Nat.rec true (fun n _ => f (Nat.succ n)) S

/-- the rows with cell `k` white -/
def off (K k : Nat) : Nat := fullSet K ^^^ bm k K
/-- the rows with cell `k` white and a black left neighbor (`a` is the center) -/
def left (K : Nat) (a : Bool) : Nat → Nat
  | 0 => bif a then off K 0 else 0
  | k+1 => off K (k+1) &&& bm k K
/-- for the cells `k, …, k+n-1`: the two sets above and `2^k` -/
def cells (K : Nat) (a : Bool) : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n+1, k => (off K k, left K a k, 2^k) :: cells K a n (k+1)

/-- Cell `k` of a step backwards. `A`, `B`: the rows whose cells `< k` are old and whose cells `≥ k` are new, for old cell `k` white, black. -/
noncomputable def level (t : Nat × Nat × Nat) (A B : Nat) (f : Nat → Nat → Nat) : Nat :=
  (fun a0 b0 => (fun a1 b1 => (fun x q => strict (Nat.lor (Nat.xor a0 x) q) fun a => strict (Nat.lor (Nat.xor a1 x) q) (f a))
     (Nat.land (Nat.xor a0 a1) t.2.1) (Nat.shiftLeft (Nat.xor b1 (Nat.land (Nat.xor b0 b1) t.2.1)) t.2.2))
    (Nat.land (Nat.shiftRight A t.2.2) t.1) (Nat.land (Nat.shiftRight B t.2.2) t.1)) (Nat.land A t.1) (Nat.land B t.1)
/-- one step backwards, cell by cell from the left: the rows whose successor lies in `A = B` -/
noncomputable def sweep (T : List (Nat × Nat × Nat)) : Nat → Nat → Nat := List.rec (fun A B => Nat.lor A B) (fun t _ ih A B => level t A B ih) T

/-- the tables for a white and a black center, the rows with cell `1` white, black -/
structure Env where
  W : List (Nat × Nat × Nat)
  B : List (Nat × Nat × Nat)
  n0 : Nat
  n1 : Nat
  U : Nat
def env (K : Nat) : Env := ⟨cells K false K 0, cells K true K 0, off K 0, bm 0 K, fullSet K⟩
/-- `f E` with all tables of `E` evaluated first -/
noncomputable def forceL (T : List (Nat × Nat × Nat)) : (List (Nat × Nat × Nat) → Bool) → Bool :=
  List.rec (fun f => f []) (fun t _ ih f => strict t.1 fun o => strict t.2.1 fun l => strict t.2.2 fun s => ih fun T => f ((o, l, s) :: T)) T
noncomputable def force (E : Env) (f : Env → Bool) : Bool :=
  forceL E.W fun W => forceL E.B fun B => strict E.n0 fun a => strict E.n1 fun b => strict E.U fun U => f ⟨W, B, a, b, U⟩

/-- the rows of `S` with cell `1` of color `b` -/
def need (E : Env) (b : Bool) (S : Nat) : Nat := Nat.land S (bif b then E.n1 else E.n0)
/-- four sets, one white tick back; cell `1` must have the colors `a`, `b`, `c`, `d` -/
noncomputable def quadW (E : Env) (a b c d : Bool) (A B C D : Nat) (f : Nat → Nat → Nat → Nat → Bool) : Bool :=
  live (need E a (sweep E.W A A)) fun A => live (need E b (sweep E.W B B)) fun B =>
    live (need E c (sweep E.W C C)) fun C => live (need E d (sweep E.W D D)) fun D => f A B C D
/-- four sets, one black tick back; `n+1` white ticks were read, `n = 12` stands for `12` or more: then the row is white -/
noncomputable def quadB (E : Env) (n : Nat) (A B C D : Nat) (f : Nat → Nat → Nat → Nat → Bool) : Bool :=
  (fun u => live (sweep E.B (Nat.land A u) (Nat.land A u)) fun A => live (sweep E.B (Nat.land B u) (Nat.land B u)) fun B =>
    live (sweep E.B (Nat.land C u) (Nat.land C u)) fun C => live (sweep E.B (Nat.land D u) (Nat.land D u)) fun D => f A B C D)
      (bif Nat.beq n 12 then 1 else E.U)
/-- all letters `n, …, n + N`; a letter is the number of white ticks before a black one, minus `1` -/
noncomputable def gaps (E : Env) (k : Nat → Nat → Nat → Nat → Nat → Bool) (N : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec k (fun _ ih n A B C D => k n A B C D && quadW E false false false false A B C D (ih (n+1))) N
/-- One letter back from a black tick with the labels `a`, `!a`, `c`, `!c`. The automaton `δ` in state `q` allows the letters, `f` is asked before them. -/
noncomputable def back (E : Env) (N : Nat) (δ : Nat → Nat → Option Nat) (q : Nat) (a c : Bool) (A B C D : Nat)
    (f : Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  quadW E a (!a) c (!c) A B C D (gaps E (fun n A B C D => (δ q n).all fun q' => quadB E n A B C D (f q')) N 0)
/-- labels `a`, `!a`, `a xor c`, `!(a xor c)` at every black tick: no past with `fuel` letters -/
noncomputable def past (E : Env) (N : Nat) (δ : Nat → Nat → Option Nat) (c : Bool) (fuel : Nat) : Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) (fun _ ih q A B C D => back E N δ q false c A B C D ih && back E N δ q true (!c) A B C D ih) fuel
/-- `m` letters after `b` with arbitrary labels, then the labels at `b`, then the labels before `b` -/
noncomputable def cross (E : Env) (N : Nat) (δ : Nat → Nat → Option Nat) (fuel m : Nat) : Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun A B C D =>
      (back E N δ 0 false false A B C D (past E N δ true fuel) && back E N δ 0 true true A B C D (past E N δ true fuel)) &&
        (back E N δ 0 false true A B C D (past E N δ false fuel) && back E N δ 0 true false A B C D (past E N δ false fuel)))
    (fun _ ih A B C D =>
      (back E N δ 0 false false A B C D (fun _ => ih) && back E N δ 0 true true A B C D (fun _ => ih)) &&
        (back E N δ 0 false true A B C D (fun _ => ih) && back E N δ 0 true false A B C D (fun _ => ih))) m
/-- `m+1` letters after `b`; exchanging a strip with its opposite makes the last labels black -/
noncomputable def root (E : Env) (N : Nat) (δ : Nat → Nat → Option Nat) (fuel m : Nat) : Bool :=
  back E N δ 0 true true E.U E.U E.U E.U fun _ => cross E N δ fuel m

/-- first letter at least `3`, then anything -/
def dLong (q n : Nat) : Option Nat := bif Nat.beq q 0 && Nat.blt n 3 then none else some 1
/-- letters at least `lo`: `m` letters `n0`, then another letter, then anything -/
def dRun (lo n0 m q n : Nat) : Option Nat :=
  bif Nat.blt n lo then none else bif Nat.blt q m then (bif Nat.beq n n0 then some (q+1) else none)
    else bif Nat.beq q m && Nat.beq n n0 then none else some (m+1)
/-- first letter `0`, no two adjacent letters `0` -/
def dTwo (q n : Nat) : Option Nat := bif Nat.beq n 0 then (bif Nat.beq q 1 then none else some 1) else bif Nat.beq q 0 then none else some 2
/-- letters `1`, `2`, at most ten letters `1` in a row -/
def dTen (q n : Nat) : Option Nat := bif Nat.beq n 0 then none else bif Nat.beq n 1 then (bif Nat.beq q 10 then none else some (q+1)) else some 0
/-- only the letter `n0` -/
def dOnly (n0 _q n : Nat) : Option Nat := bif Nat.beq n n0 then some 0 else none

/-! ### Soundness of a step backwards -/

theorem strict_eq {α : Type} (S : Nat) (f : Nat → α) : strict S f = f S := by cases S <;> rfl
theorem live_elim {S r : Nat} {f : Nat → Bool} (h : live S f = true) (m : S.testBit r = true) : f S = true := by
  cases S with
  | zero => rw [Nat.zero_testBit] at m; cases m
  | succ n => exact h
theorem forceL_eq (T : List (Nat × Nat × Nat)) (f : List (Nat × Nat × Nat) → Bool) : forceL T f = f T := by
  induction T generalizing f with
  | nil => rfl
  | cons t T ih =>
    show strict t.1 (fun o => strict t.2.1 fun l => strict t.2.2 fun s => forceL T fun T => f ((o, l, s) :: T)) = f (t :: T)
    rw [strict_eq, strict_eq, strict_eq]; exact ih _
theorem force_eq (E : Env) (f : Env → Bool) : force E f = f E := by
  unfold force; rw [forceL_eq, forceL_eq, strict_eq, strict_eq, strict_eq]

/-- the row with the colors `b 0, …, b (n-1)` as a number -/
def code (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => 2^n * (b n).toNat + code b n

theorem code_lt (b : Nat → Bool) : ∀ n, code b n < 2^n
  | 0 => Nat.two_pow_pos 0
  | n+1 => by have := code_lt b n; rw [code, Nat.pow_succ]; cases b n <;> simp <;> omega

theorem code_congr {b b' : Nat → Bool} : ∀ n, (∀ i, i < n → b i = b' i) → code b n = code b' n
  | 0, _ => rfl
  | n+1, h => by rw [code, code, h n (by omega), code_congr n fun i hi => h i (by omega)]

theorem code_bit (b : Nat → Bool) : ∀ n i, i < n → (code b n).testBit i = b i
  | n+1, i, h => by
    rw [code, Nat.testBit_two_pow_mul_add _ (code_lt b n)]
    by_cases c : i < n
    · rw [ite_eq_left c]; exact code_bit b n i c
    · rw [ite_eq_right c, show i - n = 0 by omega, show i = n by omega]; cases b n <;> rfl

theorem code_upd (b : Nat → Bool) {k : Nat} : ∀ n, k < n →
    code (fun i => if i = k then true else b i) n = 2^k + code (fun i => if i = k then false else b i) n
  | n+1, h => by
    rw [code, code]
    by_cases e : k = n
    · subst e
      rw [code_congr (b := fun i => if i = k then true else b i) (b' := b) k fun i hi => ite_eq_right (by omega),
        code_congr (b := fun i => if i = k then false else b i) (b' := b) k fun i hi => ite_eq_right (by omega)]
      simp
    · rw [code_upd b n (by omega)]; simp only [show n ≠ k by omega, ite_false]; omega

theorem off_bit {K k r : Nat} (h : r < 2^K) (h0 : r.testBit k = false) : (off K k).testBit r = true := by
  unfold off; rw [Nat.testBit_xor, testBit_fullSet, testBit_bm]; simp [h, h0]

theorem left_bit {K k r : Nat} (h : r < 2^K) (h0 : r.testBit k = false) (a : Bool) : (left K a k).testBit r = if k = 0 then a else r.testBit (k-1) := by
  cases k with
  | zero => cases a <;> simp [left, off_bit h h0]
  | succ k => simp [left, Nat.testBit_and, off_bit h h0, testBit_bm, h]

theorem land_bit (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem lor_bit (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem lxor_bit (a b i : Nat) : (Nat.xor a b).testBit i = xor (a.testBit i) (b.testBit i) := Nat.testBit_xor a b i
theorem shr_bit (a s i : Nat) : (Nat.shiftRight a s).testBit i = a.testBit (s+i) := Nat.testBit_shiftRight a
theorem shl_bit (a s i : Nat) : (Nat.shiftLeft a s).testBit (s+i) = a.testBit i := by show (a <<< s).testBit _ = _; simp

set_option linter.unusedSimpArgs false in
/-- `r`: a row with cell `k` white, `s + r` the same row with cell `k` black, `L` the left neighbor, `u`, `u'` the old cells `k`, `k+1` -/
theorem level_sound {A B o l s r i : Nat} {L : Bool} (ho : o.testBit r = true) (hl : l.testBit r = L) (u u' : Bool) {f : Nat → Nat → Nat}
    (h : (bif u then B else A).testBit (bif xor L (u || u') then s + r else r) = true)
    (hf : ∀ A' B', (bif u' then B' else A').testBit (bif u then s + r else r) = true → (f A' B').testBit i = true) :
    (level (o, l, s) A B f).testBit i = true := by
  unfold level; simp only [strict_eq]; apply hf
  cases u <;> cases u' <;> cases L <;> simp_all [land_bit, lor_bit, lxor_bit, shr_bit, shl_bit]

theorem sweep_sound {K : Nat} {a : Bool} {x y : Nat → Bool} (hy : ∀ k, k < K → y k = xor (if k = 0 then a else x (k-1)) (x k || x (k+1))) :
    ∀ n k A B, k + n = K → (bif x k then B else A).testBit (code (fun i => if i < k then x i else y i) K) = true →
      (sweep (cells K a n k) A B).testBit (code x K) = true
  | 0, k, A, B, e, h => by
    rw [code_congr (b' := x) K fun i hi => ite_eq_left (by omega)] at h
    show (Nat.lor A B).testBit _ = true
    rw [lor_bit]; cases c : x k <;> rw [c] at h <;> simp_all
  | n+1, k, A, B, e, h => by
    obtain ⟨z, hz⟩ : ∃ z : Nat → Bool, z = fun i => if i = k then false else if i < k then x i else y i := ⟨_, rfl⟩
    have two : ∀ v : Bool, ∀ g : Nat → Bool, (∀ i, g i = if i < k then x i else if i = k then v else y i) →
        code g K = bif v then 2^k + code z K else code z K := by
      intro v g hg
      rw [hz]; cases v
      · exact code_congr K fun i _ => by rw [hg]; by_cases c : i = k <;> simp [c]
      · rw [Bool.cond_true, ← code_upd _ K (by omega)]; exact code_congr K fun i _ => by rw [hg]; by_cases c : i = k <;> simp [c]
    have zk : (code z K).testBit k = false := by rw [code_bit _ K k (by omega), hz]; simp
    refine level_sound (off_bit (code_lt _ K) zk) (L := if k = 0 then a else x (k-1)) ?_ (x k) (x (k+1)) ?_
      fun A' B' h' => sweep_sound hy n (k+1) A' B' (by omega) ?_
    · rw [left_bit (code_lt _ K) zk]
      by_cases c : k = 0
      · simp [c]
      · rw [ite_eq_right c, ite_eq_right c, code_bit _ K _ (by omega), hz]; simp [show k - 1 ≠ k by omega, show k - 1 < k by omega]
    · rw [← hy k (by omega), ← two (y k) (fun i => if i < k then x i else y i) (fun i => by by_cases c : i = k <;> simp [c])]; exact h
    · rw [two (x k) (fun i => if i < k+1 then x i else y i) (fun i => by
        by_cases c : i = k
        · simp [c]
        · by_cases c' : i < k
          · simp [c', show i < k+1 by omega]
          · simp [c, c', show ¬ i < k+1 by omega])]
      exact h'

/-! ### Strips as rows of twelve cells -/

/-- the row of the cells `1, …, 12` at tick `j` -/
def rho (y : Int → Nat → Bool) (j : Int) : Nat := code (fun i => y j (i+1)) 12

theorem Strip.back (s : Strip 12 w l J y) {j : Int} (lo : -(J:Int) ≤ j) (hi : j < J) {S : Nat} (h : S.testBit (rho y (j+1)) = true) :
    (sweep (bif w j then (env 12).B else (env 12).W) S S).testBit (rho y j) = true := by
  have e : (bif w j then (env 12).B else (env 12).W) = cells 12 (w j) 12 0 := by cases w j <;> rfl
  rw [e]
  refine sweep_sound (x := fun i => y j (i+1)) (y := fun i => y (j+1) (i+1)) (a := w j) (fun k hk => ?_) 12 0 S S rfl ?_
  · cases k with
    | zero => exact s.first j lo hi
    | succ k => exact s.rest j (k+1) lo hi (by omega) hk
  · rw [Bool.cond_self]; exact h

theorem need_sound {y : Int → Nat → Bool} {j : Int} {b : Bool} (hb : y j 1 = b) {S : Nat} (h : S.testBit (rho y j) = true) :
    (need (env 12) b S).testBit (rho y j) = true := by
  have e : (rho y j).testBit 0 = b := (code_bit _ 12 0 (by decide)).trans hb
  unfold need; rw [land_bit, h]
  cases b
  · exact off_bit (code_lt _ 12) e
  · show (bm 0 12).testBit _ = true
    rw [testBit_bm, e, Bool.and_true]; exact decide_eq_true (code_lt _ 12)

theorem full_bit (K : Nat) (b : Nat → Bool) : (env K).U.testBit (code b K) = true := by
  show (fullSet K).testBit _ = true; rw [testBit_fullSet]; exact decide_eq_true (code_lt b K)

theorem code_white : code (fun _ => false) 12 = 0 := rfl

attribute [local irreducible] sweep cells env need code

/-- Four strips beside `w` with labels `d`, `!d`, `e`, `!e`. -/
structure Four (w d e : Int → Bool) (J : Nat) (y₁ y₂ y₃ y₄ : Int → Nat → Bool) : Prop where
  s₁ : Strip 12 w d J y₁
  s₂ : Strip 12 w (fun j => !d j) J y₂
  s₃ : Strip 12 w e J y₃
  s₄ : Strip 12 w (fun j => !e j) J y₄

/-- The rows of the four strips at tick `j` lie in the sets `A`, `B`, `C`, `D`. -/
def In (y₁ y₂ y₃ y₄ : Int → Nat → Bool) (j : Int) (A B C D : Nat) : Prop :=
  A.testBit (rho y₁ j) = true ∧ B.testBit (rho y₂ j) = true ∧ C.testBit (rho y₃ j) = true ∧ D.testBit (rho y₄ j) = true

theorem quadW_sound (s : Four w d e J y₁ y₂ y₃ y₄) {j : Int} (lo : -(J:Int) ≤ j) (hi : j < J) (hw : w j = false) {a b c c' : Bool}
    (h₁ : y₁ j 1 = a) (h₂ : y₂ j 1 = b) (h₃ : y₃ j 1 = c) (h₄ : y₄ j 1 = c') {f : Nat → Nat → Nat → Nat → Bool}
    (m : In y₁ y₂ y₃ y₄ (j+1) A B C D) (h : quadW (env 12) a b c c' A B C D f = true) :
    ∃ A' B' C' D', In y₁ y₂ y₃ y₄ j A' B' C' D' ∧ f A' B' C' D' = true := by
  have b₁ := need_sound h₁ (s.s₁.back lo hi m.1); have b₂ := need_sound h₂ (s.s₂.back lo hi m.2.1)
  have b₃ := need_sound h₃ (s.s₃.back lo hi m.2.2.1); have b₄ := need_sound h₄ (s.s₄.back lo hi m.2.2.2)
  rw [hw, Bool.cond_false] at b₁ b₂ b₃ b₄
  unfold quadW at h
  exact ⟨_, _, _, _, ⟨b₁, b₂, b₃, b₄⟩, have h := live_elim h b₁; have h := live_elim h b₂; have h := live_elim h b₃; live_elim h b₄⟩

theorem quadB_sound (s : Four w d e J y₁ y₂ y₃ y₄) {j : Int} (lo : -(J:Int) ≤ j) (hi : j < J) (hw : w j = true) {n : Nat}
    (long : n = 12 → rho y₁ (j+1) = 0 ∧ rho y₂ (j+1) = 0 ∧ rho y₃ (j+1) = 0 ∧ rho y₄ (j+1) = 0) {f : Nat → Nat → Nat → Nat → Bool}
    (m : In y₁ y₂ y₃ y₄ (j+1) A B C D) (h : quadB (env 12) n A B C D f = true) :
    ∃ A' B' C' D', In y₁ y₂ y₃ y₄ j A' B' C' D' ∧ f A' B' C' D' = true := by
  have u : ∀ y : Int → Nat → Bool, (n = 12 → rho y (j+1) = 0) → ∀ S : Nat, S.testBit (rho y (j+1)) = true →
      (Nat.land S (bif Nat.beq n 12 then 1 else (env 12).U)).testBit (rho y (j+1)) = true := fun y hy S hS => by
    rw [land_bit, hS]
    by_cases c : n = 12
    · rw [hy c, c]; rfl
    · rw [show Nat.beq n 12 = false by cases e : Nat.beq n 12 with | false => rfl | true => exact (c (Nat.eq_of_beq_eq_true e)).elim]
      exact full_bit 12 _
  have b₁ := s.s₁.back lo hi (u y₁ (fun c => (long c).1) _ m.1); have b₂ := s.s₂.back lo hi (u y₂ (fun c => (long c).2.1) _ m.2.1)
  have b₃ := s.s₃.back lo hi (u y₃ (fun c => (long c).2.2.1) _ m.2.2.1); have b₄ := s.s₄.back lo hi (u y₄ (fun c => (long c).2.2.2) _ m.2.2.2)
  rw [hw, Bool.cond_true] at b₁ b₂ b₃ b₄
  unfold quadB at h
  exact ⟨_, _, _, _, ⟨b₁, b₂, b₃, b₄⟩, have h := live_elim h b₁; have h := live_elim h b₂; have h := live_elim h b₃; live_elim h b₄⟩

/-- `j` is black, the tick `j - n - 2` is black and the `n + 1` ticks between are white. -/
def Letter (w : Int → Bool) (j : Int) (n : Nat) : Prop := w (j - n - 2) = true ∧ ∀ i : Nat, i ≤ n → w (j - 1 - i) = false

/-- cell `1` is white at a white tick before a white tick -/
theorem Strip.quiet (s : Strip K w l J y) {j : Int} (lo : -(J:Int) ≤ j) (hi : j < J) (h0 : w j = false) (h1 : w (j+1) = false) : y j 1 = false := by
  rw [s.label j lo hi h0, h1]; rfl

/-- twelve ticks into a white run, seen from its right end, the row is white -/
theorem Strip.white (s : Strip 12 w l J y) {j : Int} {n : Nat} (L : Letter w j n) (lo : -(J:Int) ≤ j - n - 2) (hi : j < J) :
    ∀ t : Int, j - n - 1 ≤ t → t ≤ j - 13 → rho y t = 0 := by
  have cell : ∀ c : Nat, c < 12 → ∀ t : Int, j - n - 1 ≤ t → t ≤ j - 2 - c → y t (c+1) = false := by
    intro c
    induction c using Nat.strongRecOn with
    | ind c ih =>
      intro hc t h1 h2
      have wt : ∀ t : Int, j - n - 1 ≤ t → t ≤ j - 1 → w t = false := fun t a b => by
        have := L.2 (j - 1 - t).toNat (by omega); rwa [show j - 1 - ((j-1-t).toNat : Int) = t by omega] at this
      match c, ih, hc, h2 with
      | 0, _, _, h2 => exact s.quiet (by omega) (by omega) (wt t h1 (by omega)) (wt (t+1) (by omega) (by omega))
      | 1, ih, _, h2 =>
        have e := s.first t (by omega) (by omega)
        rw [ih 0 (by omega) (by omega) (t+1) (by omega) (by omega), ih 0 (by omega) (by omega) t h1 (by omega), wt t h1 (by omega)] at e
        simpa using e.symm
      | c+2, ih, hc, h2 =>
        have e := s.rest t (c+1) (by omega) (by omega) (by omega) (by omega)
        rw [ih (c+1) (by omega) (by omega) (t+1) (by omega) (by omega), ih c (by omega) (by omega) t h1 (by omega),
          ih (c+1) (by omega) (by omega) t h1 (by omega)] at e
        simpa using e.symm
  intro t h1 h2
  exact (code_congr (b' := fun _ => false) 12 fun i hi' => cell i hi' t h1 (by omega)).trans code_white

/-! ### Letters of a periodic word -/

theorem Letter.unique {w : Int → Bool} {j : Int} {m n : Nat} (a : Letter w j m) (b : Letter w j n) : m = n := by
  rcases Nat.lt_trichotomy m n with c | c | c
  · have := b.2 (m+1) (by omega); rw [show j - 1 - ((m+1 : Nat) : Int) = j - m - 2 by omega, a.1] at this; cases this
  · exact c
  · have := a.2 (n+1) (by omega); rw [show j - 1 - ((n+1 : Nat) : Int) = j - n - 2 by omega, b.1] at this; cases this

/-- the letter left of the black tick `j`, and the black tick before -/
noncomputable def lt (w : Int → Bool) (j : Int) : Nat := Classical.epsilon (Letter w j)
noncomputable def prv (w : Int → Bool) (j : Int) : Int := j - lt w j - 2

theorem Word.letter (h : Word w P) {j : Int} (b : w j = true) : Letter w j (lt w j) ∧ lt w j ≤ P := by
  have hP := h.hP
  have at' : w (j - 1 - ((P-1 : Nat) : Int)) = true := by rw [← h.per, show j - 1 - ((P-1 : Nat):Int) + P = j by omega]; exact b
  obtain ⟨i, hi, before⟩ := first (fun i : Nat => w (j - 1 - i)) ⟨P-1, at'⟩
  have i1 : 1 ≤ i := by
    cases i with
    | zero =>
      have := h.single _ hi; rw [show j - 1 - ((0:Nat):Int) + 1 = j by omega, b] at this; cases this
    | succ i => omega
  have L : Letter w j (i-1) := ⟨by rw [show j - ((i-1 : Nat):Int) - 2 = j - 1 - i by omega]; exact hi, fun i' hi' => before i' (by omega)⟩
  have e : Letter w j (lt w j) := Classical.epsilon_spec (p := Letter w j) ⟨_, L⟩
  refine ⟨e, ?_⟩
  rw [e.unique L]
  by_cases c : i ≤ P-1
  · omega
  · have := before (P-1) (by omega); rw [at'] at this; cases this

theorem Word.lt_per (h : Word w P) (j : Int) : lt w (j+P) = lt w j :=
  congrArg Classical.epsilon (funext fun n => propext (by
    unfold Letter
    rw [show j + P - n - 2 = j - n - 2 + P by omega, h.per]
    exact and_congr_right fun _ => forall_congr' fun i => by rw [show j + P - 1 - i = j - 1 - i + P by omega, h.per]))

theorem Word.next (h : Word w P) {b : Int} (hb : w b = true) : ∃ j, w j = true ∧ prv w j = b ∧ b < j := by
  have hP := h.hP
  obtain ⟨i, hi, before⟩ := first (fun i : Nat => w (b + 1 + i)) ⟨P-1, by
    show w (b + 1 + ((P-1 : Nat):Int)) = true; rw [show b + 1 + ((P-1 : Nat):Int) = b + P by omega, h.per]; exact hb⟩
  have i1 : 1 ≤ i := by
    cases i with
    | zero => have := h.single _ hb; rw [show b + 1 = b + 1 + ((0:Nat):Int) by omega, hi] at this; cases this
    | succ i => omega
  have L : Letter w (b+1+i) (i-1) := ⟨by rw [show b + 1 + i - ((i-1 : Nat):Int) - 2 = b by omega]; exact hb, fun i' hi' => by
    have := before (i-1-i') (by omega); rwa [show b + 1 + ((i-1-i' : Nat):Int) = b + 1 + i - 1 - i' by omega] at this⟩
  refine ⟨b+1+i, hi, ?_, by omega⟩
  unfold prv; rw [(h.letter hi).1.unique L]; omega

theorem Word.prv_black (h : Word w P) {j : Int} (b : w j = true) : w (prv w j) = true := (h.letter b).1.1

/-- the first `m` letters left of `j` are `n0` -/
def Run (w : Int → Bool) (n0 : Nat) : Nat → Int → Prop
  | 0, _ => True
  | m+1, j => lt w j = n0 ∧ Run w n0 m (prv w j)

theorem Word.run_per (h : Word w P) (n0 : Nat) : ∀ m j, Run w n0 m j → Run w n0 m (j+P)
  | 0, _, _ => trivial
  | m+1, j, r => ⟨(h.lt_per j).trans r.1, by
      have := Word.run_per h n0 m _ r.2; unfold prv at this ⊢; rwa [h.lt_per, show j + P - lt w j - 2 = j - lt w j - 2 + P by omega]⟩

/-- If a run of `m` letters `n0` is always followed by another one, one such run makes all letters `n0`. -/
theorem Word.pure (h : Word w P) {n0 m : Nat} (hr : ∀ j, w j = true → Run w n0 m j → Run w n0 (m+1) j) {j : Int} (hj : w j = true) (r : Run w n0 m j) :
    ∀ i, w i = true → lt w i = n0 := by
  have down : ∀ k : Nat, ∀ j, w j = true → Run w n0 m j → ∀ i, w i = true → i ≤ j → j - i ≤ k → lt w i = n0 := by
    intro k; induction k with
    | zero => intro j hj r i _ h1 h2; rw [show i = j by omega]; exact (hr j hj r).1
    | succ k ih =>
      intro j hj r i hi h1 h2
      by_cases c : i = j
      · rw [c]; exact (hr j hj r).1
      · have L := (h.letter hj).1
        refine ih (prv w j) (h.prv_black hj) (hr j hj r).2 i hi ?_ (by unfold prv; omega)
        apply Int.not_lt.1; intro c'
        have := L.2 (j-1-i).toNat (by unfold prv at c'; omega)
        rw [show j - 1 - ((j-1-i).toNat : Int) = i by omega, hi] at this; cases this
  have up : ∀ s : Nat, w (j + P * s) = true ∧ Run w n0 m (j + P * s) := by
    intro s; induction s with
    | zero => rw [show j + (P:Int) * ((0:Nat):Int) = j by simp]; exact ⟨hj, r⟩
    | succ s ih =>
      rw [show j + (P:Int) * ((s+1 : Nat):Int) = j + P * s + P by rw [Int.natCast_succ, Int.mul_add, Int.mul_one, Int.add_assoc]]
      exact ⟨(h.per _).trans ih.1, h.run_per _ _ _ ih.2⟩
  intro i hi
  have le : (i-j).toNat ≤ P * (i-j).toNat := Nat.le_mul_of_pos_left _ h.hP
  have cast : (P:Int) * (((i-j).toNat : Nat):Int) = ((P * (i-j).toNat : Nat) : Int) := (Int.natCast_mul _ _).symm
  exact down (j + (P:Int) * ((i-j).toNat : Nat) - i).toNat _ (up (i-j).toNat).1 (up (i-j).toNat).2 i hi (by omega) (by omega)

/-! ### Soundness of the search -/

section Search
variable {w d e : Int → Bool} {J P N : Nat} {y₁ y₂ y₃ y₄ : Int → Nat → Bool} {δ : Nat → Nat → Option Nat} {I : Nat → Int → Prop} {A B C D : Nat}

theorem gaps_sound (s : Four w d e J y₁ y₂ y₃ y₄) {j : Int} {l : Nat} (L : Letter w j l) (lo : -(J:Int) ≤ j - l - 2) (hi : j < J)
    {k : Nat → Nat → Nat → Nat → Nat → Bool} : ∀ N n A B C D, n ≤ l → l ≤ n + N ∨ n + N = 12 → In y₁ y₂ y₃ y₄ (j-1-n) A B C D →
      gaps (env 12) k N n A B C D = true → ∃ A' B' C' D' m, In y₁ y₂ y₃ y₄ (j-1-(m:Nat)) A' B' C' D' ∧ k m A' B' C' D' = true ∧ (m = l ∨ m = 12 ∧ 12 ≤ l)
  | 0, n, _, _, _, _, hn, hb, m, g => ⟨_, _, _, _, n, m, g, by omega⟩
  | N+1, n, A, B, C, D, hn, hb, m, g => by
    have g : (k n A B C D && quadW (env 12) false false false false A B C D (gaps (env 12) k N (n+1))) = true := g
    rw [Bool.and_eq_true] at g
    by_cases c : n = l
    · exact ⟨_, _, _, _, n, m, g.1, Or.inl c⟩
    · have t : w (j - 1 - ((n+1 : Nat):Int)) = false := L.2 (n+1) (by omega)
      have back : j - 1 - ((n+1 : Nat):Int) + 1 = j - 1 - n := by omega
      have t' : w (j - 1 - ((n+1 : Nat):Int) + 1) = false := by rw [back]; exact L.2 n (by omega)
      have a : -(J:Int) ≤ j - 1 - ((n+1 : Nat):Int) := by omega
      have b : j - 1 - ((n+1 : Nat):Int) < J := by omega
      obtain ⟨A', B', C', D', m', g'⟩ := quadW_sound s a b t (s.s₁.quiet a b t t') (s.s₂.quiet a b t t') (s.s₃.quiet a b t t') (s.s₄.quiet a b t t')
        (by rw [back]; exact m) g.2
      exact gaps_sound s L lo hi N (n+1) A' B' C' D' (by omega) (by omega) m' g'

/-- `I` is an invariant of the automaton `δ` that reads the letters of `w` from the right; `12` also stands for every longer letter. -/
structure Reads (w : Int → Bool) (N : Nat) (δ : Nat → Nat → Option Nat) (I : Nat → Int → Prop) : Prop where
  le : ∀ j, w j = true → lt w j ≤ N ∨ N = 12
  next : ∀ q j, w j = true → I q j → ∀ n, n = lt w j ∨ n = 12 ∧ 12 ≤ lt w j → ∃ q', δ q n = some q' ∧ I q' (prv w j)

/-- From a black tick to the black tick before. -/
theorem back_sound (h : Word w P) (R : Reads w N δ I) (s : Four w d e J y₁ y₂ y₃ y₄) {j : Int} (hj : w j = true) (lo : -(J:Int) ≤ prv w j) (hi : j < J)
    {q : Nat} (i : I q j) {f : Nat → Nat → Nat → Nat → Nat → Bool} (m : In y₁ y₂ y₃ y₄ j A B C D)
    (g : back (env 12) N δ q (d j) (e j) A B C D f = true) :
    ∃ q' A' B' C' D', In y₁ y₂ y₃ y₄ (prv w j) A' B' C' D' ∧ I q' (prv w j) ∧ f q' A' B' C' D' = true := by
  have L := (h.letter hj).1
  have p : prv w j = j - lt w j - 2 := rfl
  have hN := R.le j hj
  have white : w (j-1) = false := by have := L.2 0 (Nat.zero_le _); rwa [show j - 1 - ((0:Nat):Int) = j - 1 by omega] at this
  have one : ∀ {l : Int → Bool} {y : Int → Nat → Bool}, Strip 12 w l J y → y (j-1) 1 = l j := fun s => by
    rw [s.label (j-1) (by omega) (by omega) white, Int.sub_add_cancel, hj, Bool.true_and]
  obtain ⟨A₁, B₁, C₁, D₁, m₁, g₁⟩ := quadW_sound s (j := j-1) (by omega) (by omega) white (one s.s₁) (one s.s₂) (one s.s₃) (one s.s₄)
    (by rw [Int.sub_add_cancel]; exact m) g
  obtain ⟨A₂, B₂, C₂, D₂, n, m₂, g₂, hn⟩ := gaps_sound s L (by omega) hi N 0 A₁ B₁ C₁ D₁ (Nat.zero_le _) (by omega)
    (by rw [show j - 1 - ((0:Nat):Int) = j - 1 by omega]; exact m₁) g₁
  obtain ⟨q', e', i'⟩ := R.next q j hj i n hn
  rw [e', Option.all_some] at g₂
  have zero : ∀ t : Int, j - lt w j - 1 ≤ t → t ≤ j - 13 → rho y₁ t = 0 ∧ rho y₂ t = 0 ∧ rho y₃ t = 0 ∧ rho y₄ t = 0 := fun t a b =>
    ⟨s.s₁.white L (by omega) hi t a b, s.s₂.white L (by omega) hi t a b, s.s₃.white L (by omega) hi t a b, s.s₄.white L (by omega) hi t a b⟩
  have m₃ : In y₁ y₂ y₃ y₄ (prv w j + 1) A₂ B₂ C₂ D₂ := by
    by_cases c : n = lt w j
    · rw [show prv w j + 1 = j - 1 - n by omega]; exact m₂
    · have z := zero (prv w j + 1) (by omega) (by omega); have z' := zero (j - 1 - n) (by omega) (by omega)
      unfold In at m₂ ⊢; rw [z.1, z.2.1, z.2.2.1, z.2.2.2]; rwa [z'.1, z'.2.1, z'.2.2.1, z'.2.2.2] at m₂
  obtain ⟨A₃, B₃, C₃, D₃, m₄, g₄⟩ := quadB_sound s lo (by omega) (h.prv_black hj) (fun c => zero _ (by omega) (by omega)) m₃ g₂
  exact ⟨q', _, _, _, _, m₄, i', g₄⟩

theorem past_sound (h : Word w P) (R : Reads w N δ I) (s : Four w d e J y₁ y₂ y₃ y₄) {c : Bool} :
    ∀ fuel q j A B C D, past (env 12) N δ c fuel q A B C D = true → w j = true → (∀ i, i ≤ j → w i = true → e i = xor (d i) c) → I q j →
      ((fuel * (P+2) : Nat) : Int) ≤ j + J → j < J → In y₁ y₂ y₃ y₄ j A B C D → False
  | 0, _, _, _, _, _, _, g, _, _, _, _, _, _ => by cases g
  | fuel+1, q, j, A, B, C, D, g, hj, he, i, lo, hi, m => by
    have g : (back (env 12) N δ q false c A B C D (past (env 12) N δ c fuel) && back (env 12) N δ q true (!c) A B C D (past (env 12) N δ c fuel)) = true := g
    rw [Bool.and_eq_true] at g; rw [Nat.succ_mul] at lo
    have b := (h.letter hj).2; have p : prv w j = j - lt w j - 2 := rfl
    obtain ⟨q', A', B', C', D', m', i', g'⟩ := back_sound h R s hj (by omega) hi i (f := past (env 12) N δ c fuel) m (by
      rw [he j (Int.le_refl _) hj]; cases d j
      · rw [Bool.false_xor]; exact g.1
      · rw [Bool.true_xor]; exact g.2)
    exact past_sound h R s fuel q' _ A' B' C' D' g' (h.prv_black hj) (fun k hk => he k (by omega)) i' (by omega) (by omega) m'

/-- `b` is the black tick `m` letters before `j` -/
def Before (w : Int → Bool) (b : Int) : Nat → Int → Prop
  | 0, j => j = b
  | m+1, j => Before w b m (prv w j)

theorem cross_sound (h : Word w P) (R : Reads w N δ I) (s : Four w d e J y₁ y₂ y₃ y₄) (I0 : ∀ j, w j = true → I 0 j) {c : Bool} {b : Int}
    (hb : e b = !xor (d b) c) (he : ∀ i, i < b → w i = true → e i = xor (d i) c) {fuel : Nat} :
    ∀ m j A B C D, cross (env 12) N δ fuel m A B C D = true → w j = true → Before w b m j →
      (((fuel + m + 1) * (P+2) : Nat) : Int) ≤ j + J → j < J → In y₁ y₂ y₃ y₄ j A B C D → False
  | 0, j, A, B, C, D, g, hj, hB, lo, hi, m => by
    have g : ((back (env 12) N δ 0 false false A B C D (past (env 12) N δ true fuel) && back (env 12) N δ 0 true true A B C D (past (env 12) N δ true fuel)) &&
      (back (env 12) N δ 0 false true A B C D (past (env 12) N δ false fuel) &&
        back (env 12) N δ 0 true false A B C D (past (env 12) N δ false fuel))) = true := g
    simp only [Bool.and_eq_true] at g; rw [Nat.add_zero, Nat.succ_mul] at lo
    have hB : j = b := hB
    rw [← hB] at hb he
    have bd := (h.letter hj).2; have p : prv w j = j - lt w j - 2 := rfl
    obtain ⟨q', A', B', C', D', m', i', g'⟩ := back_sound h R s hj (by omega) hi (I0 j hj) (f := past (env 12) N δ c fuel) m (by
      rw [hb]; cases c <;> cases d j
      · exact g.2.1
      · exact g.2.2
      · exact g.1.1
      · exact g.1.2)
    exact past_sound h R s fuel q' _ A' B' C' D' g' (h.prv_black hj) (fun k hk => he k (by omega)) i' (by omega) (by omega) m'
  | n+1, j, A, B, C, D, g, hj, hB, lo, hi, m => by
    obtain ⟨f, hf⟩ : ∃ f : Nat → Nat → Nat → Nat → Nat → Bool, f = fun _ => cross (env 12) N δ fuel n := ⟨_, rfl⟩
    have g : ((back (env 12) N δ 0 false false A B C D f && back (env 12) N δ 0 true true A B C D f) &&
      (back (env 12) N δ 0 false true A B C D f && back (env 12) N δ 0 true false A B C D f)) = true := by rw [hf]; exact g
    simp only [Bool.and_eq_true] at g; rw [show fuel + (n+1) + 1 = (fuel + n + 1) + 1 by omega, Nat.succ_mul] at lo
    have bd := (h.letter hj).2; have p : prv w j = j - lt w j - 2 := rfl
    obtain ⟨_, A', B', C', D', m', _, g'⟩ := back_sound h R s hj (by omega) hi (I0 j hj) (f := f) m (by
      cases d j <;> cases e j
      · exact g.1.1
      · exact g.2.1
      · exact g.2.2
      · exact g.1.2)
    rw [hf] at g'; exact cross_sound h R s I0 hb he n _ A' B' C' D' g' (h.prv_black hj) hB (by omega) (by omega) m'

end Search

/-! ### The checks -/

theorem chkLong : force (env 12) (fun E => past E 12 dLong false 6 0 E.U E.U E.U E.U) = true := by decide +kernel
theorem chkTwo : force (env 12) (fun E => past E 2 (dRun 0 0 2) false 4 0 E.U E.U E.U E.U) = true := by decide +kernel
theorem chkNoTwo : force (env 12) (fun E => past E 2 dTwo false 20 0 E.U E.U E.U E.U) = true := by decide +kernel
theorem chkRun : force (env 12) (fun E => past E 2 (dRun 1 1 11) false 20 0 E.U E.U E.U E.U) = true := by decide +kernel
theorem chkPure0 : force (env 12) (fun E => root E 0 (dOnly 0) 20 3) = true := by decide +kernel
theorem chkPure1 : force (env 12) (fun E => root E 1 (dOnly 1) 20 1) = true := by decide +kernel
theorem chkTen : force (env 12) (fun E => root E 2 dTen 20 3) = true := by decide +kernel

/-! ### No crossing -/

theorem Word.exists_before (h : Word w P) {b : Int} (hb : w b = true) : ∀ m, ∃ j, w j = true ∧ Before w b m j ∧ b ≤ j
  | 0 => ⟨b, hb, rfl, Int.le_refl _⟩
  | m+1 => by
    obtain ⟨i, hi, B, le⟩ := Word.exists_before h hb m
    obtain ⟨j, hj, e, l⟩ := h.next hi
    exact ⟨j, hj, by show Before w b m (prv w j); rw [e]; exact B, by omega⟩

section
variable {w F : Int → Bool} {P N fuel m : Nat} {δ : Nat → Nat → Option Nat} {I : Nat → Int → Prop}

theorem full (y : Int → Nat → Bool) (j : Int) : (env 12).U.testBit (rho y j) = true := full_bit 12 _

theorem no_past (h : Word w P) (R : Reads w N δ I) (H : Strips 12 w F) (chk : force (env 12) (fun E => past E N δ false fuel 0 E.U E.U E.U E.U) = true)
    {j : Int} (hj : w j = true) (i : I 0 j) : False := by
  obtain ⟨d, hd⟩ := H (j.natAbs + fuel * (P+2) + 1)
  obtain ⟨y, sy⟩ := (hd false).1; obtain ⟨z, sz⟩ := (hd true).1
  have e : (fun j => xor true (d j)) = fun j => !(xor false (d j)) := funext fun j => by cases d j <;> rfl
  rw [e] at sz
  exact past_sound h R (Four.mk sy sz sy sz) fuel 0 j _ _ _ _ ((force_eq _ _).symm.trans chk) hj (fun i _ _ => (Bool.xor_false _).symm) i
    (by omega) (by omega) ⟨full _ _, full _ _, full _ _, full _ _⟩

theorem no_root (h : Word w P) (R : Reads w N δ I) (H : Strips 12 w F) {b : Int} (hb : w b = true) (Fb : F b = true) (F0 : ∀ j, j < b → F j = false)
    (chk : force (env 12) (fun E => root E N δ fuel m) = true) (I0 : ∀ j, w j = true → I 0 j) : False := by
  obtain ⟨j, hj, B, le⟩ := h.exists_before hb (m+1)
  obtain ⟨d, hd⟩ := H (j.natAbs + (fuel + m + 1 + 1) * (P+2) + 1)
  rw [Nat.succ_mul] at hd
  obtain ⟨s, hs⟩ : ∃ s, s = !(d j) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = !(xor (d j) (F j)) := ⟨_, rfl⟩
  have neg : ∀ (v : Bool) (f : Int → Bool), (fun j => xor (!v) (f j)) = fun j => !(xor v (f j)) :=
    fun v f => funext fun j => by cases v <;> cases f j <;> rfl
  obtain ⟨y₁, s₁⟩ := (hd s).1; obtain ⟨y₂, s₂⟩ := (hd (!s)).1; obtain ⟨y₃, s₃⟩ := (hd t).2; obtain ⟨y₄, s₄⟩ := (hd (!t)).2
  rw [neg] at s₂; rw [neg t fun j => xor (d j) (F j)] at s₄
  have S := Four.mk s₁ s₂ s₃ s₄
  have bd := (h.letter hj).2; have p : prv w j = j - lt w j - 2 := rfl
  obtain ⟨_, A, B', C, D, m', _, g⟩ := back_sound h R S hj (by omega) (by omega) (I0 j hj) (f := fun _ => cross (env 12) N δ fuel m)
    ⟨full _ _, full _ _, full _ _, full _ _⟩ (by
      show back _ _ _ _ (xor s (d j)) (xor t (xor (d j) (F j))) _ _ _ _ _ = true
      rw [show xor s (d j) = true by rw [hs]; cases d j <;> rfl, show xor t (xor (d j) (F j)) = true by rw [ht]; cases d j <;> cases F j <;> rfl]
      exact (force_eq (env 12) (fun E => root E N δ fuel m)).symm.trans chk)
  refine cross_sound h R S I0 (c := xor s t) (b := b) ?_ ?_ m _ A B' C D g (h.prv_black hj) B (by omega) (by omega) m'
  · show xor t (xor (d b) (F b)) = !xor (xor s (d b)) (xor s t); rw [Fb]; cases s <;> cases t <;> cases d b <;> rfl
  · intro i hi _; show xor t (xor (d i) (F i)) = xor (xor s (d i)) (xor s t); rw [F0 i hi]; cases s <;> cases t <;> cases d i <;> rfl

theorem beq_t {a b : Nat} (h : a = b) : Nat.beq a b = true := by rw [h]; exact Nat.beq_refl b
theorem beq_f {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by cases e : Nat.beq a b with | false => rfl | true => exact (h (Nat.eq_of_beq_eq_true e)).elim
theorem blt_t {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq_true_of_le h
theorem blt_f {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  cases e : Nat.blt a b with | false => rfl | true => exact absurd (Nat.le_of_ble_eq_true e) (by omega)

theorem Run.snoc : ∀ q j, Run w 1 q j → lt w (j - 3*(q:Nat)) = 1 → Run w 1 (q+1) j
  | 0, j, _, h => ⟨by simpa using h, trivial⟩
  | q+1, j, r, h => ⟨r.1, Run.snoc q _ r.2 (by
      have := r.1; unfold prv; rw [this, show j - ((1:Nat):Int) - 2 - 3*(q:Int) = j - 3*((q+1 : Nat):Int) by omega]; exact h)⟩

/-- After `m` letters `n0` comes another one, if the check for this pattern succeeds. -/
theorem run_next (h : Word w P) (H : Strips 12 w F) {lo n0 : Nat} (small : ∀ j, w j = true → lo ≤ lt w j ∧ lt w j ≤ 2)
    (chk : force (env 12) (fun E => past E 2 (dRun lo n0 m) false fuel 0 E.U E.U E.U E.U) = true) : ∀ j, w j = true → Run w n0 m j → Run w n0 (m+1) j := by
  intro j hj r
  apply Classical.byContradiction; intro c
  refine no_past h (I := fun q j => q = m+1 ∨ q ≤ m ∧ Run w n0 (m-q) j ∧ ¬ Run w n0 (m-q+1) j) ⟨fun j hj => Or.inl (small j hj).2, ?_⟩ H chk hj
    (Or.inr ⟨Nat.zero_le _, r, c⟩)
  intro q j hj i n hn
  have sm := small j hj
  have en : n = lt w j := by omega
  unfold dRun; rw [blt_f (show lo ≤ n by omega)]
  rcases i with i | ⟨i, r, c⟩
  · rw [blt_f (show m ≤ q by omega), beq_f (show q ≠ m by omega)]; exact ⟨m+1, rfl, Or.inl rfl⟩
  · by_cases e : q = m
    · have ne : n ≠ n0 := fun k => c (by rw [e, Nat.sub_self]; exact ⟨en.symm.trans k, trivial⟩)
      rw [blt_f (show m ≤ q by omega), beq_t e, beq_f ne]; exact ⟨m+1, rfl, Or.inl rfl⟩
    · obtain ⟨k, hk⟩ : ∃ k, m - q = k+1 := ⟨m-q-1, by omega⟩
      rw [hk] at r c
      rw [blt_t (show q < m by omega), beq_t (en.trans r.1)]
      exact ⟨q+1, rfl, Or.inr ⟨by omega, by rw [show m - (q+1) = k by omega]; exact r.2, by rw [show m - (q+1) = k by omega]; exact fun k => c ⟨r.1, k⟩⟩⟩

end

/-- **The strips do not exist.** -/
theorem no_strips {w F : Int → Bool} {b : Int} (h : Word w P) (hb : w b = true) (Fb : F b = true) (F0 : ∀ j, j < b → F j = false)
    (H : Strips 12 w F) : False := by
  have le2 : ∀ j, w j = true → lt w j ≤ 2 := fun j hj => by
    apply Classical.byContradiction; intro c
    refine no_past h (I := fun q j => q = 1 ∨ q = 0 ∧ 3 ≤ lt w j) ⟨fun _ _ => Or.inr rfl, ?_⟩ H chkLong hj (Or.inr ⟨rfl, by omega⟩)
    intro q j hj i n hn
    refine ⟨1, ?_, Or.inl rfl⟩
    unfold dLong
    rcases i with i | ⟨_, i⟩
    · rw [i]; rfl
    · rw [blt_f (show 3 ≤ n by omega), Bool.and_false]; rfl
  have only : ∀ n0, n0 ≤ 2 → (∀ j, w j = true → lt w j = n0) → Reads w n0 (dOnly n0) fun q _ => q = 0 := fun n0 _ all =>
    ⟨fun j hj => Or.inl (by rw [all j hj]; exact Nat.le_refl _), fun q j hj _ n hn =>
      ⟨0, by have := all j hj; unfold dOnly; rw [beq_t (show n = n0 by omega)]; rfl, rfl⟩⟩
  by_cases c0 : ∃ j, w j = true ∧ Run w 0 2 j
  · obtain ⟨j, hj, r⟩ := c0
    exact no_root h (only 0 (by decide) (h.pure (run_next h H (fun j hj => ⟨Nat.zero_le _, le2 j hj⟩) chkTwo) hj r)) H hb Fb F0 chkPure0 fun _ _ => rfl
  have ge1 : ∀ j, w j = true → 1 ≤ lt w j := fun j hj => by
    apply Classical.byContradiction; intro c
    have two : ∀ j, w j = true → lt w j = 0 → lt w (prv w j) ≠ 0 := fun j hj z z' => c0 ⟨j, hj, z, z', trivial⟩
    refine no_past h (I := fun q j => q = 0 ∧ lt w j = 0 ∨ q = 1 ∧ lt w j ≠ 0 ∨ q = 2) ⟨fun j hj => Or.inl (le2 j hj), ?_⟩ H chkNoTwo hj
      (Or.inl ⟨rfl, by omega⟩)
    intro q j hj i n hn
    have en : n = lt w j := by have := le2 j hj; omega
    unfold dTwo
    by_cases z : lt w j = 0
    · rw [beq_t (en.trans z)]
      have q1 : q ≠ 1 := by rcases i with i | i | i <;> omega
      rw [beq_f q1]; exact ⟨1, rfl, Or.inr (Or.inl ⟨rfl, two j hj z⟩)⟩
    · rw [beq_f (by omega : n ≠ 0)]
      have q0 : q ≠ 0 := by rcases i with i | i | i <;> omega
      rw [beq_f q0]; exact ⟨2, rfl, Or.inr (Or.inr rfl)⟩
  by_cases c1 : ∃ j, w j = true ∧ Run w 1 11 j
  · obtain ⟨j, hj, r⟩ := c1
    exact no_root h (only 1 (by decide) (h.pure (run_next h H (fun j hj => ⟨ge1 j hj, le2 j hj⟩) chkRun) hj r)) H hb Fb F0 chkPure1 fun _ _ => rfl
  refine no_root h (I := fun q j => q ≤ 10 ∧ w (j + 3*(q:Nat)) = true ∧ Run w 1 q (j + 3*(q:Nat))) ⟨fun j hj => Or.inl (le2 j hj), ?_⟩ H hb Fb F0 chkTen
    fun j hj => ⟨by omega, by simpa using hj, trivial⟩
  intro q j hj ⟨i, wi, r⟩ n hn
  have l1 := ge1 j hj; have l2 := le2 j hj
  have en : n = lt w j := by omega
  unfold dTen; rw [beq_f (by omega : n ≠ 0)]
  by_cases z : lt w j = 1
  · have r' : Run w 1 (q+1) (j + 3*(q:Nat)) := Run.snoc q _ r (by rw [show j + 3*(q:Int) - 3*(q:Int) = j by omega]; exact z)
    have q10 : q ≠ 10 := fun e => c1 ⟨_, wi, by rw [e] at r'; rw [e]; exact r'⟩
    have back : prv w j + 3*((q+1 : Nat):Int) = j + 3*(q:Int) := by unfold prv; omega
    rw [beq_t (en.trans z), beq_f q10]; exact ⟨q+1, rfl, by omega, by rw [back]; exact wi, by rw [back]; exact r'⟩
  · rw [beq_f (by omega : n ≠ 1)]; exact ⟨0, rfl, by omega, by simpa using h.prv_black hj, trivial⟩

/-! ### The theorems -/

/-- **The center never repeats.** Rule 90 left of `0`, Rule 30 at the cells `0, …, 12`, anything from cell `13` on (`Hybrid` says it for the cells up to `1`,
`rule` for the cells `2, …, 12`). From every start with finitely many, and at least one, black cells left of `0` the center is not eventually periodic. -/
theorem never_periodic (m : Hybrid x) (rule : ∀ (t : Nat) (p : Int), 2 ≤ p → p ≤ 12 → x (t+1) p = xor (x t (p-1)) (x t p || x t (p+1)))
    (white : ∀ p : Int, p < -(M:Int) → x 0 p = false) (black : ∃ p : Int, p < 0 ∧ x 0 p = true) : ¬ EventuallyPeriodic fun t => x t 0 := fun h =>
  let ⟨_, _, _, _, hw, hb, Fb, F0, H⟩ := strips_of_repeat (K := 12) m (fun t p h1 h2 => by
    have := rule t ((p+1 : Nat) : Int) (by omega) (by omega)
    rwa [show ((p+1 : Nat):Int) - 1 = p by omega, show ((p+1 : Nat):Int) + 1 = ((p+2 : Nat):Int) by omega] at this) white black h
  no_strips hw hb Fb F0 H

/-- **Rule 90 left of `0`, Rule 30 from `0` on.** From every first row with finitely many black cells left of `0`, except the white row, the center is not
eventually periodic. -/
theorem ninetyThirty_never_periodic {s : Int → Bool} (left : ∀ p : Int, p < -(M:Int) → s p = false) (black : ∃ p, s p = true) :
    ¬ EventuallyPeriodic fun t => ninetyThirty s t 0 := by
  by_cases c : ∃ p : Int, p < 0 ∧ s p = true
  · refine never_periodic (run_hybrid _ _) (fun t p h _ => ?_) left c
    show ninetyThirty s (t+1) p = _
    unfold ninetyThirty; rw [run, ite_eq_right (by omega), ite_eq_right (by omega)]
  · refine ninetyThirty_not_periodic (fun p hp => ?_) black
    cases e : s p with
    | false => rfl
    | true => exact (c ⟨p, hp, e⟩).elim

/-- **One block of black cells, anywhere left of or at `0`**, black exactly at the `n+1` cells `-(e+n), …, -e`. For `n = 0` this is one black cell at any
distance. -/
theorem one_block_not_periodic (e n : Nat) : ¬ EventuallyPeriodic fun t => ninetyThirty (fun p => decide (-((e+n : Nat):Int) ≤ p ∧ p ≤ -(e:Int))) t 0 :=
  ninetyThirty_never_periodic (M := e+n) (fun p hp => decide_eq_false (by omega)) ⟨-(e:Int), decide_eq_true (by omega)⟩

end Ruliology.CellularAutomata.Rule30NinetyThirty
