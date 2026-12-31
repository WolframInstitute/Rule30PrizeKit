module

public import Ruliology.CellularAutomata.Rule30PairEcho

/-!
# Few black pairs force a short period

The machine `Full` of `Rule30PairEcho`: Rule 90 left of `-1`, Rule 30 at every cell from `-1` on, a white left half and any right half. It is not Rule 30, and
nothing here decides Problem 1.

* `few_pairs`: if the center has period `P` from some tick on, with at most `K` black pairs (two consecutive black ticks) in a period, at any places, and `P` is larger
  than `Bound K`, the center is white at every tick. `Bound K` depends on `K` alone. It is a tower of powers.
* `exponent_bounded`: the largest power of two in the period is at most `2^(V K)`, whatever the odd part is.
* `no_island`: in the word of a repeating center no active stretch stands alone between two long quiet ones.

**Method.** By `Rule30PairEcho.level` the left neighbor of the center hears the pairs only at the delays `2^i`, `i < v`, where `2^v` is the largest power of two in the period.
Some group of pairs is far from all others (`isolate`). Its echo at `2^i` is disturbed for at most `12 K` values of `i` (`bad_few`), so for large `v` some echo stands alone, and
`Rule30PairEcho.quiet_burst_quiet` forbids that. This bounds `v`. Then a period has at most `K (v+1)` pairs and echoes, and in a long period some group of them stands alone again.

**Limits.** The bound is far too large for any computation. For this machine, periods with more pairs stay open, for example `3 * 2^a`; `Rule30DensePairs` excludes a pair in every seven ticks.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FewPairs

open Rule30PairEcho
open Rule30NinetyWest (per_mul)

/-! ### A group of points that stands alone -/

/-- the width that `m` extensions can reach, from width `w` on, if each one bridges a gap of at most `g` -/
def Reach (g : Nat → Nat) : Nat → Nat → Nat
  | 0, w => w
  | m+1, w => Reach g m (w + g w)

theorem reach_mono {g : Nat → Nat} (mono : ∀ a b, a ≤ b → g a ≤ g b) (m : Nat) : ∀ {a b : Nat}, a ≤ b → Reach g m a ≤ Reach g m b := by
  induction m with
  | zero => exact fun h => h
  | succ m ih => exact fun {a b} h => ih (Nat.add_le_add h (mono a b h))

theorem le_reach (g : Nat → Nat) (m : Nat) : ∀ w, w ≤ Reach g m w := by
  induction m with
  | zero => exact fun w => Nat.le_refl w
  | succ m ih => exact fun w => Nat.le_trans (Nat.le_add_right w (g w)) (ih _)

/-- a multiple of `P` that is smaller than `P` is zero -/
theorem small_dvd {P : Nat} {z : Int} (h : (P:Int) ∣ z) (a : -P < z) (b : z < P) : z = 0 := by
  obtain ⟨k, rfl⟩ := h
  rcases Int.lt_trichotomy k 0 with c | c | c
  · have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show (0:Int) ≤ P by omega)
    rw [Int.mul_neg, Int.mul_one] at this; omega
  · rw [c, Int.mul_zero]
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (show (0:Int) ≤ P by omega)
    rw [Int.mul_one] at this; omega

theorem isolate_step {g : Nat → Nat} (mono : ∀ a b, a ≤ b → g a ≤ g b) {A : Int → Prop} {P : Nat} (m : Nat) :
    ∀ (L : List Int) (a b : Int) (w : Nat), L.length ≤ m → A a → A b → b = a + w → Reach g m w + g (Reach g m w) < P →
      (∀ t, A t → (∃ s, a ≤ s ∧ s ≤ b ∧ (P:Int) ∣ t - s) ∨ ∃ r ∈ L, (P:Int) ∣ t - r) →
      ∃ (a : Int) (u : Nat), A a ∧ u ≤ Reach g m w ∧ ∀ t, A t → a - g u ≤ t → t ≤ a + u + g u → a ≤ t ∧ t ≤ a + u := by
  induction m with
  | zero =>
    intro L a b w hL ha hb e big cov
    have hL : L = [] := List.length_eq_zero_iff.1 (by omega)
    subst hL; subst e
    simp only [Reach] at big ⊢
    refine ⟨a, w, ha, Nat.le_refl _, fun t ht h1 h2 => ?_⟩
    rcases cov t ht with ⟨s, s1, s2, dv⟩ | ⟨r, hr, _⟩
    · have := small_dvd dv (by omega) (by omega); omega
    · cases hr
  | succ m ih =>
    intro L a b w hL ha hb e big cov
    simp only [Reach] at big ⊢
    have le1 := le_reach g m (w + g w)
    have gle := mono w (Reach g m (w + g w)) (by omega)
    by_cases h : ∀ t, A t → a - g w ≤ t → t ≤ a + w + g w → a ≤ t ∧ t ≤ a + w
    · exact ⟨a, w, ha, by omega, h⟩
    obtain ⟨y, h⟩ := Classical.not_forall.1 h
    obtain ⟨hy, h⟩ := Classical.not_imp.1 h
    obtain ⟨y1, h⟩ := Classical.not_imp.1 h
    obtain ⟨y2, h⟩ := Classical.not_imp.1 h
    -- the class of `y` is new, so it is in the list
    obtain ⟨r, hr, dr⟩ : ∃ r ∈ L, (P:Int) ∣ y - r := by
      rcases cov y hy with ⟨s, s1, s2, dv⟩ | c
      · have := small_dvd dv (by omega) (by omega); omega
      · exact c
    have shorter : (L.erase r).length ≤ m := by rw [List.length_erase_of_mem hr]; omega
    -- the new ends
    obtain ⟨a', b', w', ha', hb', e', le', a1, b1, y3, y4⟩ : ∃ (a' b' : Int) (w' : Nat), A a' ∧ A b' ∧ b' = a' + w' ∧ w' ≤ w + g w ∧
        a' ≤ a ∧ b ≤ b' ∧ a' ≤ y ∧ y ≤ b' := by
      by_cases c : y < a
      · exact ⟨y, b, (b-y).toNat, hy, hb, by omega, by omega, by omega, by omega, by omega, by omega⟩
      · exact ⟨a, y, (y-a).toNat, ha, hy, by omega, by omega, by omega, by omega, by omega, by omega⟩
    have rm := reach_mono mono m le'
    have gm := mono _ _ rm
    obtain ⟨z, u, hz, hu, iso⟩ := ih (L.erase r) a' b' w' shorter ha' hb' e' (by omega) fun t ht => by
      rcases cov t ht with ⟨s, s1, s2, dv⟩ | ⟨q, hq, dv⟩
      · exact Or.inl ⟨s, by omega, by omega, dv⟩
      · by_cases c : q = r
        · subst c
          refine Or.inl ⟨y, y3, y4, ?_⟩
          have := Int.dvd_sub dv dr
          rwa [show t - q - (y - q) = t - y by omega] at this
        · exact Or.inr ⟨q, (List.mem_erase_of_ne c).2 hq, dv⟩
    exact ⟨z, u, hz, by omega, iso⟩

/-- **A group that stands alone.** Points in at most `n` classes modulo `P`, with `P` large: some group of width `u` has no other point within `g u`. -/
theorem isolate {g : Nat → Nat} (mono : ∀ a b, a ≤ b → g a ≤ g b) {A : Int → Prop} {P n : Nat} {L : List Int} (hL : L.length ≤ n)
    (cov : ∀ t, A t → ∃ r ∈ L, (P:Int) ∣ t - r) (big : Reach g n 0 + g (Reach g n 0) < P) {a : Int} (ha : A a) :
    ∃ (a : Int) (u : Nat), A a ∧ u ≤ Reach g n 0 ∧ ∀ t, A t → a - g u ≤ t → t ≤ a + u + g u → a ≤ t ∧ t ≤ a + u :=
  isolate_step mono n L a a 0 hL ha ha (by omega) big fun t ht => Or.inr (cov t ht)

/-! ### Counting the disturbed echoes -/

theorem two_lt {i j : Nat} (h : i < j) : (2:Int) * 2^i ≤ 2^j := by
  have : 2^(i+1) ≤ 2^j := Nat.pow_le_pow_right (by decide) h
  rw [Nat.pow_succ] at this
  have : ((2^i*2 : Nat):Int) ≤ ((2^j : Nat):Int) := Int.ofNat_le.2 this
  rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow] at this
  have e : ((2:Nat):Int) = 2 := rfl
  rw [e] at this; omega

theorem two_pos (i : Nat) : (0:Int) < 2^i := Int.pow_pos (by decide)

/-- if every `r` in `R` has at most `c` numbers `i` with `B r i`, all of them together have at most `c` times the length of `R` -/
theorem collect {α : Type} {c : Nat} {B : α → Nat → Prop} (R : List α) (h : ∀ r ∈ R, ∃ l : List Nat, l.length ≤ c ∧ ∀ i, B r i → i ∈ l) :
    ∃ l : List Nat, l.length ≤ c * R.length ∧ ∀ r ∈ R, ∀ i, B r i → i ∈ l := by
  induction R with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons r R ih =>
    obtain ⟨l1, n1, h1⟩ := h r (by simp)
    obtain ⟨l2, n2, h2⟩ := ih fun q hq => h q (by simp [hq])
    refine ⟨l1 ++ l2, by rw [List.length_append, List.length_cons, Nat.mul_succ]; omega, fun q hq i b => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact List.mem_append.2 (Or.inl (h1 i b))
    · exact List.mem_append.2 (Or.inr (h2 q hq i b))

/-- the echo `2^i` meets, up to `s`, a point at distance `d`, or another echo `2^j` of that point -/
def Bad (s : Nat) (d : Int) (i : Nat) : Prop :=
  (d - s ≤ 2^i ∧ 2^i ≤ d + s) ∨ ∃ j, j ≠ i ∧ d - s ≤ 2^i - 2^j ∧ (2:Int)^i - 2^j ≤ d + s

/-- the larger power in a difference close to `D` has at most three possible exponents -/
theorem three_exponents {D : Int} {s h : Nat} (h1 : (2:Int)^h ≤ D) (h2 : D < 2*2^h) (hs : 4*s + 4 < D) {i j : Nat} (a : D - s ≤ (2:Int)^i - 2^j)
    (b : (2:Int)^i - 2^j ≤ D + s) : i ∈ [h, h+1, h+2] := by
  have pj := two_pos j
  have ph := two_pos h
  have ge : h ≤ i := by
    rcases Nat.lt_or_ge i h with c | c
    · have := two_lt c; omega
    · exact c
  have le : i < h+3 := by
    rcases Nat.lt_or_ge i (h+3) with c | c
    · exact c
    · have e1 := two_lt (show h < h+1 by omega)
      have e2 := two_lt (show h+1 < h+2 by omega)
      have e3 := two_lt (show h+2 < h+3 by omega)
      have ji : j < i := by
        rcases Nat.lt_or_ge j i with c | c
        · exact c
        · rcases Nat.lt_or_eq_of_le c with c | rfl
          · have := two_lt c; have := two_pos i; omega
          · omega
      have := two_lt ji
      rcases Nat.lt_or_eq_of_le c with c | rfl
      · have := two_lt c; omega
      · omega
  simp; omega

theorem bad_few {s m : Nat} (hm : 4*((s:Int)+1) ≤ 2^m) {d : Int} (far : 4*(s:Int) + 4 < d ∨ d < -(4*s + 4)) :
    ∃ l : List Nat, l.length ≤ 3 ∧ ∀ i, m ≤ i ∧ Bad s d i → i ∈ l := by
  obtain ⟨D, hD⟩ : ∃ D : Nat, (D:Int) = if 0 < d then d else -d := ⟨d.natAbs, by split <;> omega⟩
  have D0 : D ≠ 0 := by split at hD <;> omega
  have h1 : (2:Int)^D.log2 ≤ D := by exact_mod_cast Nat.log2_self_le D0
  have h2 : (D:Int) < 2*2^D.log2 := by
    have : D < 2^(D.log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at this
    have : (D:Int) < ((2^D.log2*2 : Nat):Int) := Int.ofNat_lt.2 this
    rw [Int.natCast_mul, Int.natCast_pow] at this
    have e : ((2:Nat):Int) = 2 := rfl
    rw [e] at this; omega
  generalize D.log2 = h at h1 h2
  rcases far with far | far
  · -- the point lies ahead: `i` is the larger exponent
    rw [ite_eq_left (by omega)] at hD
    refine ⟨[h, h+1, h+2], by simp, fun i hi => ?_⟩
    rcases hi.2 with ⟨a, b⟩ | ⟨j, _, a, b⟩
    · -- a single power: compare with the difference to a very small one
      have ph := two_pos h
      have ge : h ≤ i := by
        rcases Nat.lt_or_ge i h with c | c
        · have := two_lt c; omega
        · exact c
      have le : i < h+3 := by
        rcases Nat.lt_or_ge i (h+3) with c | c
        · exact c
        · have e1 := two_lt (show h < h+1 by omega)
          have e2 := two_lt (show h+1 < h+2 by omega)
          have := two_lt (show h+2 < i by omega)
          omega
      simp; omega
    · exact three_exponents (s := s) (j := j) h1 h2 (by omega) (by omega) (by omega)
  · -- the point lies behind: the other echo has the larger exponent, and it leaves one value for `i`
    rw [ite_eq_right (by omega)] at hD
    obtain ⟨l, n, hl⟩ := collect (c := 1) (B := fun j i => m ≤ i ∧ d - s ≤ (2:Int)^i - 2^j ∧ (2:Int)^i - 2^j ≤ d + s) [h, h+1, h+2] fun j _ => by
      by_cases c : ∃ i, m ≤ i ∧ d - s ≤ (2:Int)^i - 2^j ∧ (2:Int)^i - 2^j ≤ d + s
      · obtain ⟨i0, g0, a0, b0⟩ := c
        refine ⟨[i0], by simp, fun i ⟨g, a, b⟩ => ?_⟩
        have m0 : (2:Int)^m ≤ 2^i0 := by exact_mod_cast Nat.pow_le_pow_right (by decide) g0
        have m1 : (2:Int)^m ≤ 2^i := by exact_mod_cast Nat.pow_le_pow_right (by decide) g
        rcases Nat.lt_trichotomy i i0 with c | c | c
        · have := two_lt c; omega
        · simp [c]
        · have := two_lt c; omega
      · exact ⟨[], by simp, fun i hi => (c ⟨i, hi⟩).elim⟩
    refine ⟨l, by simpa using n, fun i hi => ?_⟩
    rcases hi.2 with ⟨a, b⟩ | ⟨j, _, a, b⟩
    · have := two_pos i; omega
    · exact hl j (three_exponents (s := s) (i := j) (j := i) h1 h2 (by omega) (by omega) (by omega)) i ⟨hi.1, a, b⟩

/-- some number from `m` on is not in a short list -/
theorem exists_good (l : List Nat) (m v : Nat) (h : m + l.length < v) : ∃ i, m ≤ i ∧ i < v ∧ i ∉ l := by
  refine Classical.byContradiction fun no => ?_
  have sub : ∀ i ∈ List.range' m (v-m), i ∈ l := fun i hi => by
    rw [List.mem_range'_1] at hi
    exact Classical.byContradiction fun c => no ⟨i, by omega, by omega, c⟩
  have := (List.nodup_range' (s := m) (n := v-m)).length_le_of_subset sub
  rw [List.length_range'] at this; omega

/-! ### No burst alone -/

section
variable {x : Nat → Int → Bool} {c : Int → Bool} {T P v o : Nat}

/-- where no pair begins and the left neighbor is white, the center is white -/
theorem white_of_silent (d : Word P c v) {t : Int} (h : two c t = false) (l : S (two c) v t = false) : c t = false := by
  cases b : c t with
  | false => rfl
  | true =>
    have := d.black v t (Nat.le_refl _) b
    rw [l] at this
    unfold two at h; rw [b] at h; revert this h; cases c (t+1) <;> simp

/-- **No burst alone.** In the word of a repeating center of `Full` no active stretch of at most `w+1` cells stands between two long quiet ones. -/
theorem no_island (m : Full x) (white : ∀ p, p < 0 → x 0 p = false) (hP : 0 < P) (per : ∀ a, c (a+P) = c a)
    (h : ∀ t : Int, (T:Int) ≤ t → col x 0 t = c t) (hv : P = 2^v*o) (odd : o % 2 = 1) {a : Int} {w : Nat}
    (out : ∀ t, a - Enough (w+1) ≤ t → t ≤ a + w + Enough (w+1) → ¬ (a ≤ t ∧ t ≤ a + w) → c t = false ∧ S (two c) v t = false)
    (act : ∃ t, a ≤ t ∧ t ≤ a + w ∧ (c t = true ∨ S (two c) v t = true)) : False := by
  obtain ⟨E, hE⟩ : ∃ E, E = Enough (w+1) := ⟨_, rfl⟩
  rw [← hE] at out
  obtain ⟨d, d0, lv⟩ := level P per hv odd
  obtain ⟨M, hM⟩ : ∃ M, M = T + P + 2*E + w + 5 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = v + M*(d+d) := ⟨v + M*(d+d) - 1, by
    have := Nat.le_mul_of_pos_right M (show 0 < d+d by omega); omega⟩
  have kM : M ≤ k + 1 := by have := Nat.le_mul_of_pos_right M (show 0 < d+d by omega); omega
  have kp : ((k:Nat):Int) < 2^k := by have := @Nat.lt_two_pow_self k; rw [← Int.ofNat_lt, Int.natCast_pow] at this; exact this
  have k2 : (2:Int)^(k+1) = 2*2^k := by rw [Int.pow_succ]; omega
  obtain ⟨t1, q, h1, h2, et⟩ := window2 hP (2^k + T + E) a
  obtain ⟨s, hs⟩ : ∃ s : Nat, (s:Int) = t1 - E := ⟨(t1-E).toNat, Int.toNat_of_nonneg (by omega)⟩
  -- the run and the word agree in this window
  have cen : ∀ i : Nat, i < 2*E + w + 1 → x (s+i) 0 = c (a - E + i) := fun i hi => by
    rw [← col_nat (x := x), h _ (by omega), show ((s+i : Nat):Int) = a - E + i + P*q by omega, per_mul per]
  have lef : ∀ i : Nat, i < 2*E + w + 1 → x (s+i) (-1) = S (two c) v (a - E + i) := fun i hi => by
    rw [← col_nat (x := x), left_word m.three white h (k := k) (by omega) (by omega), hk, lv v (Nat.le_refl _),
      show ((s+i : Nat):Int) = a - E + i + P*q by omega, S_per per]
  have q1 : Quiet x s E := fun i hi => by
    rw [cen i (by omega), lef i (by omega)]; exact out _ (by omega) (by omega) (by omega)
  have q2 : Quiet x (s + E + (w+1)) E := fun i hi => by
    rw [show s + E + (w+1) + i = s + (E + (w+1) + i) by omega, cen _ (by omega), lef _ (by omega)]
    exact out _ (by omega) (by omega) (by omega)
  rw [hE] at q1 q2
  have mid := quiet_burst_quiet (fun t p hp => m.east t p (by omega)) q1 q2
  rw [← hE] at mid
  obtain ⟨t, t1', t2', ht⟩ := act
  have := mid (t - a).toNat (by omega)
  rw [show s + E + (t-a).toNat = s + (E + (t-a).toNat) by omega, cen _ (by omega), lef _ (by omega),
    show a - E + ((E + (t-a).toNat : Nat):Int) = t by omega] at this
  rcases ht with ht | ht
  · rw [this.1] at ht; cases ht
  · rw [this.2] at ht; cases ht

/-! ### The power of two in the period is bounded -/

theorem enough_mono {a b : Nat} (h : a ≤ b) : Enough a ≤ Enough b := Nat.pow_le_pow_right (by decide) (by omega)

/-- the distance that a group of pairs of width `w` needs from all other pairs -/
def gap (w : Nat) : Nat := 4*(Enough (w+1) + w + 1)

theorem gap_mono (a b : Nat) (h : a ≤ b) : gap a ≤ gap b := by
  have := enough_mono (show a+1 ≤ b+1 by omega); unfold gap; omega

/-- a bound for the exponent of two in the period of a center with at most `K` pairs in a period -/
def V (K : Nat) : Nat := gap (Reach gap K 0) + 12*K

theorem mul_range {P : Nat} {k : Int} (h1 : -(3*(P:Int)) < P*k) (h2 : (P:Int)*k < 2*P) : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 := by
  rcases Int.lt_or_le k (-2) with c | c
  · have := Int.mul_le_mul_of_nonneg_left (show k ≤ -3 by omega) (show (0:Int) ≤ P by omega)
    rw [Int.mul_neg] at this; omega
  · rcases Int.lt_or_le 1 k with c' | c'
    · have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) (show (0:Int) ≤ P by omega); omega
    · omega

theorem exponent_bounded (m : Full x) (white : ∀ p, p < 0 → x 0 p = false) (hP : 0 < P) (d : Word P c v)
    (h : ∀ t : Int, (T:Int) ≤ t → col x 0 t = c t) (hv : P = 2^v*o) (odd : o % 2 = 1) {K : Nat} {L : List Int} (hL : L.length ≤ K)
    (cov : ∀ t, two c t = true → ∃ r ∈ L, (P:Int) ∣ t - r) {e : Int} (he : two c e = true) : v ≤ V K := by
  refine Classical.byContradiction fun no => ?_
  obtain ⟨W, hW⟩ : ∃ W, W = Reach gap K 0 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = gap W := ⟨_, rfl⟩
  have nv : n + 12*K < v := by unfold V at no; rw [← hW, ← hn] at no; omega
  have vP : 2^v ≤ P := by rw [hv]; exact Nat.le_mul_of_pos_right _ (by omega)
  have Wn : W ≤ n := by rw [hn]; unfold gap; omega
  have n2 : n < 2^n := Nat.lt_two_pow_self
  have nv2 : 2^(n+1) ≤ 2^v := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at nv2
  obtain ⟨a, u, ha, hu, iso⟩ := isolate (A := fun t => two c t = true) gap_mono hL cov (by rw [← hW, ← hn]; omega) he
  rw [← hW] at hu
  have gu : gap u ≤ n := by rw [hn]; exact gap_mono _ _ hu
  obtain ⟨r, hr⟩ : ∃ r, r = Enough (u+1) := ⟨_, rfl⟩
  have gs : gap u = 4*((r+u)+1) := by unfold gap; rw [← hr]
  have n2' : ((2^n : Nat):Int) = 2^n := Int.natCast_pow 2 n
  have big : 4*(((r+u : Nat):Int)+1) ≤ 2^n := by omega
  -- the disturbed echoes are in a short list
  obtain ⟨l, hl, bad⟩ := collect (c := 12) (B := fun (q : Int) (i : Nat) => ∃ z : Int, (P:Int) ∣ z - (q - a) ∧ -(P + (r+u : Nat) : Int) ≤ z ∧ z ≤ P + (r+u : Nat) ∧
      (4*((r+u : Nat):Int) + 4 < z ∨ z < -(4*((r+u : Nat):Int) + 4)) ∧ n ≤ i ∧ Bad (r+u) z i) L fun q _ => by
    obtain ⟨l, hl, all⟩ := collect (c := 3) (B := fun (z : Int) (i : Nat) => (4*((r+u : Nat):Int) + 4 < z ∨ z < -(4*((r+u : Nat):Int) + 4)) ∧ n ≤ i ∧ Bad (r+u) z i)
        [(q-a) % P - 2*P, (q-a) % P - P, (q-a) % P, (q-a) % P + P] fun z _ => by
      by_cases far : 4*((r+u : Nat):Int) + 4 < z ∨ z < -(4*((r+u : Nat):Int) + 4)
      · obtain ⟨l, hl, h⟩ := bad_few big far
        exact ⟨l, hl, fun i hi => h i hi.2⟩
      · exact ⟨[], by simp, fun i hi => (far hi.1).elim⟩
    refine ⟨l, by simpa using hl, fun i ⟨z, dv, z1, z2, rest⟩ => all z ?_ i rest⟩
    have m0 := Int.emod_nonneg (q-a) (show (P:Int) ≠ 0 by omega)
    have m1 := Int.emod_lt_of_pos (q-a) (show (0:Int) < P by omega)
    have dv2 : (P:Int) ∣ z - (q-a) % P := by
      have := Int.dvd_add dv (show (P:Int) ∣ q - a - (q-a) % P from ⟨(q-a) / P, by have := Int.mul_ediv_add_emod (q-a) P; omega⟩)
      rwa [show z - (q-a) + (q - a - (q-a) % P) = z - (q-a) % P by omega] at this
    obtain ⟨k, hk⟩ := dv2
    have := mul_range (P := P) (k := k) (by omega) (by omega)
    rcases this with rfl | rfl | rfl | rfl <;> simp only [List.mem_cons] <;> omega
  obtain ⟨i, i1, i2, good⟩ := exists_good l n v (by have := Nat.mul_le_mul_left 12 hL; omega)
  have in2 : (2:Int)^n ≤ 2^i := by exact_mod_cast Nat.pow_le_pow_right (by decide) i1
  have le_P : ∀ j, j < v → (2:Int)^j ≤ P := fun j hj => by
    have : 2^j ≤ P := Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) vP
    exact_mod_cast this
  -- near the echo `2^i` there is no pair, and no other echo
  have clean : ∀ t y : Int, a + 2^i - r ≤ t → t ≤ a + 2^i + u + r → two c y = true → (y = t ∨ ∃ j, j < v ∧ j ≠ i ∧ y = t - 2^j) → False := by
    intro t y t1 t2 hy kind
    have pi := le_P i i2
    by_cases near : a - gap u ≤ y ∧ y ≤ a + u + gap u
    · have := iso y hy near.1 near.2
      rcases kind with rfl | ⟨j, _, ji, rfl⟩
      · omega
      · have pj := two_pos j
        rcases Nat.lt_or_gt_of_ne ji with c | c
        · have := two_lt c; omega
        · have := two_lt c; omega
    · obtain ⟨q, hq, dv⟩ := cov y hy
      refine good (bad q hq i ⟨y - a, by rwa [show y - a - (q - a) = y - q by omega], ?_, ?_, by omega, i1, ?_⟩)
      · rcases kind with rfl | ⟨j, jv, ji, rfl⟩
        · omega
        · have := le_P j jv; omega
      · rcases kind with rfl | ⟨j, jv, ji, rfl⟩
        · omega
        · have := two_pos j; omega
      · rcases kind with rfl | ⟨j, jv, ji, rfl⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨j, ji, by omega, by omega⟩
  refine no_island m white hP d.per h hv odd (a := a + 2^i) (w := u) (fun t t1 t2 t3 => ?_) ⟨a + 2^i, by omega, by omega, Or.inr ?_⟩
  · rw [← hr] at t1 t2
    have l0 : S (two c) v t = false := S_false fun j hj => by
      cases b : two c (t - 2^j) with
      | false => rfl
      | true =>
        by_cases ji : j = i
        · subst ji
          have := iso _ b (by omega) (by omega); omega
        · exact (clean t _ t1 t2 b (Or.inr ⟨j, hj, ji, rfl⟩)).elim
    refine ⟨white_of_silent d ?_ l0, l0⟩
    cases b : two c t with
    | false => rfl
    | true => exact (clean t t t1 t2 b (Or.inl rfl)).elim
  · refine S_one (i := i) (by rw [show a + 2^i - 2^i = a by omega]; exact ha) i2 fun j hj ji => ?_
    cases b : two c (a + 2^i - 2^j) with
    | false => rfl
    | true => exact (clean (a + 2^i) _ (by omega) (by omega) b (Or.inr ⟨j, hj, ji, rfl⟩)).elim

/-! ### The period is bounded -/

/-- a bound for the period of a center with at most `K` pairs in a period (a tower of powers) -/
def Bound (K : Nat) : Nat :=
  Reach (fun w => Enough (w+1)) (K*(V K+1)) 0 + Enough (Reach (fun w => Enough (w+1)) (K*(V K+1)) 0 + 1)

/-- all places of `L`, and `L` moved by the delays `2^j`, `j < v` -/
def echoes (L : List Int) : Nat → List Int
  | 0 => L
  | v+1 => echoes L v ++ L.map (· + 2^v)

theorem echoes_length (L : List Int) (v : Nat) : (echoes L v).length = L.length*(v+1) := by
  induction v with
  | zero => simp [echoes]
  | succ v ih => rw [echoes, List.length_append, ih, List.length_map, Nat.mul_succ L.length (v+1)]

theorem mem_echoes {L : List Int} {r : Int} (h : r ∈ L) (v : Nat) : r ∈ echoes L v ∧ ∀ j, j < v → r + 2^j ∈ echoes L v := by
  induction v with
  | zero => exact ⟨h, fun j hj => by omega⟩
  | succ v ih =>
    refine ⟨List.mem_append.2 (Or.inl ih.1), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · exact List.mem_append.2 (Or.inl (ih.2 j c))
    · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨r, h, rfl⟩))

theorem odd_part (P : Nat) : 0 < P → ∃ v o, P = 2^v*o ∧ o % 2 = 1 := by
  induction P using Nat.strongRecOn with
  | ind P ih =>
    intro hP
    by_cases e : P % 2 = 1
    · exact ⟨0, P, by simp, e⟩
    · obtain ⟨v, o, h, odd⟩ := ih (P/2) (by omega) (by omega)
      exact ⟨v+1, o, by rw [Nat.pow_succ, Nat.mul_right_comm, ← h]; omega, odd⟩

/-- **Few pairs force a short period.** Rule 90 left of `-1`, Rule 30 at every cell from `-1` on, white left half, any right half. Let the center have period `P` from
tick `T` on, with at most `K` black pairs in a period, at any places. If `P` is larger than `Bound K`, which depends on `K` alone, the center is white at every tick. -/
theorem few_pairs (m : Full x) (white : ∀ p, p < 0 → x 0 p = false) {K : Nat} (hc : ∀ t, T ≤ t → x (t+P) 0 = x t 0)
    (few : ((List.range P).filter fun i => x (T+i) 0 && x (T+i+1) 0).length ≤ K) (large : Bound K < P) (t : Nat) : x t 0 = false := by
  have hP : 0 < P := by omega
  obtain ⟨c, per, h⟩ := word_exists hP hc
  have d := word m.three white hP per h
  obtain ⟨v, o, hv, odd⟩ := odd_part P hP
  have d := settle d hv odd
  -- the classes of the pairs
  obtain ⟨L, hL, cov⟩ : ∃ L : List Int, L.length ≤ K ∧ ∀ t, two c t = true → ∃ r ∈ L, (P:Int) ∣ t - r := by
    refine ⟨((List.range P).filter fun i => x (T+i) 0 && x (T+i+1) 0).map fun i => ((T+i : Nat):Int), by simpa using few, fun t ht => ?_⟩
    obtain ⟨t1, q, h1, h2, e⟩ := window2 hP T t
    have b : two c t1 = true := by rw [e, two_per per]; exact ht
    have e1 : ((T + (t1-T).toNat : Nat):Int) = t1 := by omega
    refine ⟨t1, List.mem_map.2 ⟨(t1-T).toNat, List.mem_filter.2 ⟨List.mem_range.2 (by omega), ?_⟩, e1⟩, ⟨-q, by rw [e, Int.mul_neg]; omega⟩⟩
    have b1 := two_black b; have b2 := two_next b
    rw [← h t1 h1, ← e1, col_nat] at b1
    rw [← h (t1+1) (by omega), ← e1, show ((T + (t1-T).toNat : Nat):Int) + 1 = ((T + (t1-T).toNat + 1 : Nat):Int) by omega, col_nat] at b2
    rw [b1, b2]; rfl
  refine not_dying m.three white (T := T) (fun s hs => ?_) t
  rw [h s hs]
  cases bs : c s with
  | false => rfl
  | true =>
  exfalso
  obtain ⟨e, he, _⟩ := last_pair d bs
  have vb := exponent_bounded m white hP d h hv odd hL cov he
  have len : (echoes L v).length ≤ K*(V K+1) := by
    rw [echoes_length]; exact Nat.mul_le_mul hL (by omega)
  obtain ⟨a, u, ha, _, iso⟩ := isolate (g := fun w => Enough (w+1)) (A := fun t => c t = true ∨ S (two c) v t = true) (fun a b h => enough_mono (by omega)) len
    (fun t ht => by
      cases l : S (two c) v t with
      | true =>
        obtain ⟨j, hj, b⟩ := S_true l
        obtain ⟨r, hr, dv⟩ := cov _ b
        exact ⟨r + 2^j, (mem_echoes hr v).2 j hj, by rwa [show t - (r + 2^j) = t - 2^j - r by omega]⟩
      | false =>
        have ct : c t = true := by rcases ht with b | b; exact b; rw [l] at b; cases b
        have b : two c t = true := by
          cases b : two c t with
          | true => rfl
          | false => rw [white_of_silent d b l] at ct; cases ct
        obtain ⟨r, hr, dv⟩ := cov _ b
        exact ⟨r, (mem_echoes hr v).1, dv⟩) large (a := s) (Or.inl bs)
  refine no_island m white hP per h hv odd (a := a) (w := u) (fun t t1 t2 t3 => ?_) ⟨a, by omega, by omega, ha⟩
  cases b1 : c t with
  | true => exact (t3 (iso t (Or.inl b1) t1 t2)).elim
  | false =>
    cases b2 : S (two c) v t with
    | true => exact (t3 (iso t (Or.inr b2) t1 t2)).elim
    | false => exact ⟨rfl, rfl⟩

/-- period `3 * 2^a` for all large `a`: a center that is not white has more than five pairs in a period -/
example (m : Full x) (white : ∀ p, p < 0 → x 0 p = false) (hc : ∀ t, T ≤ t → x (t + 3*2^(Bound 5)) 0 = x t 0) (black : x 7 0 = true) :
    5 < ((List.range (3*2^(Bound 5))).filter fun i => x (T+i) 0 && x (T+i+1) 0).length := by
  refine Classical.byContradiction fun no => ?_
  have := few_pairs (K := 5) m white hc (by omega) (by have := @Nat.lt_two_pow_self (Bound 5); omega) 7
  rw [black] at this; cases this

end

end Ruliology.CellularAutomata.Rule30FewPairs
