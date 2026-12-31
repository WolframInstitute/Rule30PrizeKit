module

public import Ruliology.CellularAutomata.Rule30FewPairs
public import Ruliology.CellularAutomata.Rule30Certificates.DensePairs

/-!
# A repeating center has stretches without a black pair, at every period

The machine `Three` of `Rule30PairEcho`: Rule 90 left of `-1`, Rule 30 at `-1`, `0`, `1`, anything beyond, a white left half and any right half. It is not Rule 30, and
nothing here decides Problem 1.

* `thin_window`: if the center has period `2^v * o`, `o` odd, then after every late tick one of the twelve windows at distance `2^v` contains seven ticks in a row in which
  no black pair begins.
* `dense_never_repeats`: a center with a pair beginning in every seven ticks never repeats, whatever the period.

**Method.** At every level `v + j` the left neighbor of the center is the same xor of pairs, up to the pairs at the delays `2^v, ..., 2^(v+j-1)`. So the words of the center in
windows at distance `2^v` restrict each other, and the rules do not contain `v`: twelve windows of ten ticks give one finite set of clauses for all periods. It has no
solution (`Rule30Certificates.DensePairs`, replayed in the kernel by `Rule30MovingStrip.replayPackedN`).

**Limits.** For gaps of nine ticks these rules alone have solutions (three windows, odd part `3`), so the method needs more rules there. Nothing is said about centers whose
pairs are rare but not few. Such centers exist: `Rule30ThreeRepeats` has one of period `3 * 2^9 = 1536`.
It has longer stretches without a pair, as `thin_window` demands.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DensePairs

open Rule30PairEcho Rule30MovingStrip Rule30Certificates.DensePairs
open Rule30NinetyWest (per_mul)

section

/-! ### One more rule: a single black tick after a black right neighbor -/

/-- At every level `k ≥ k1`: if cell `1` is black beside a white center, and the center is black for one tick only, then cell `1` is white afterwards. -/
def Turn (c : Int → Bool) (k1 : Nat) : Prop := ∀ k a, k1 ≤ k → c a = false → c (a+1) = true → c (a+1+1) = false →
  xor (S (two c) k a) (c (a+1)) = true → xor (S (two c) k (a+1+1)) (c (a+1+1+1)) = false

variable {x : Nat → Int → Bool} {c : Int → Bool} {P T v : Nat}

theorem two_steps (m : Three x) {t : Int} (h : 0 ≤ t) (w : col x 0 t = false) (b : col x 1 t = true) (b' : col x 0 (t+1) = true) :
    col x 1 (t+1+1) = false := by
  have o := one' m h w b
  rw [col_eq (by omega)] at o b'; rw [col_succ (by omega), m.one, o, b']; rfl

theorem turn (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (hP : 0 < P) (per : ∀ a, c (a+P) = c a)
    (h : ∀ t : Int, (T:Int) ≤ t → col x 0 t = c t) : Turn c (T+P+4) := by
  intro k a hk w b w' r
  obtain ⟨k, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  obtain ⟨t', q, h1, h2, e⟩ := window (T := T+1) hP (k := k) (by omega) (a+1)
  obtain ⟨t, rfl⟩ : ∃ t, t' = t+1 := ⟨t'-1, by omega⟩
  have pos : (0:Int) < 2^k := Int.pow_pos (by decide)
  have e0 : t = a + P*q := by omega
  have e1 : a + P*q + 1 = a + 1 + P*q := by omega
  have e2 : a + 1 + P*q + 1 = a + 1 + 1 + P*q := by omega
  have e3 : a + 1 + 1 + P*q + 1 = a + 1 + 1 + 1 + P*q := by omega
  have z := zero' m (t := t) (by omega)
  have z' := zero' m (t := t+1+1) (by omega)
  have o := two_steps m (t := t) (by omega) (by rw [h t (by omega), e0, per_mul per]; exact w)
  rw [left_word (k := k) m white h (by omega) (by omega), h t (by omega), h (t+1) (by omega), e0, S_per per, e1, per_mul per, per_mul per, w] at z
  rw [left_word (k := k) m white h (by omega) (by omega), h _ (by omega), h _ (by omega), e0, e1, e2, S_per per, e3, per_mul per, per_mul per, w'] at z'
  rw [h (t+1) (by omega), e0, e1, per_mul per, e2] at o
  revert z z' o r
  rw [b]
  cases S (two c) (k+1) a <;> cases S (two c) (k+1) (a+1+1) <;> cases c (a+1+1+1) <;> cases col x 1 (a + P*q) <;>
    cases col x 1 (a + 1 + 1 + P*q) <;> simp

theorem Turn.settle {k1 o : Nat} (w : Turn c k1) (per : ∀ a, c (a+P) = c a) (hP : P = 2^v*o) (odd : o % 2 = 1) : Turn c v := by
  obtain ⟨d, d0, h⟩ := level P per hP odd
  intro k a hk b b' b'' r
  have big : k1 ≤ k + k1*(d+d) := by
    have := Nat.le_mul_of_pos_right k1 (show 0 < d+d by omega); omega
  rw [← h k hk k1] at r ⊢; exact w _ a big b b' b'' r

/-! ### Twelve windows

The word of the center near `a - k * 2^v`, `k < 12`, tick `t < 12` of the window. Kind `0`: the center; `1`: a pair begins; `j+2`: cell `1` at level `v+j`, read off
beside a white center. -/

def spot (v : Nat) (a : Int) (k t : Nat) : Int := a - k*2^v + t

def cell (c : Int → Bool) (v : Nat) (a : Int) : Nat → Nat → Nat → Bool
  | 0, k, t => c (spot v a k t)
  | 1, k, t => two c (spot v a k t)
  | j+2, k, t => xor (S (two c) (v+j) (spot v a k t)) (c (spot v a k t + 1))

def val (c : Int → Bool) (v : Nat) (a : Int) (n : Nat) : Bool := cell c v a (n%7) (n/7%12) (n/84)

theorem val_var (a : Int) {j k : Nat} (hj : j < 7) (hk : k < 12) (t : Nat) : val c v a (var j k t) = cell c v a j k t := by
  unfold val var
  rw [show (7*(12*t+k)+j)%7 = j by omega, show (7*(12*t+k)+j)/7%12 = k by omega, show (7*(12*t+k)+j)/84 = t by omega]

theorem lit_yes (a : Int) {j k : Nat} (hj : j < 7) (hk : k < 12) (t : Nat) : Lit (val c v a) (yes j k t) ↔ cell c v a j k t = true := by
  unfold yes; rw [lit_mk, val_var a hj hk]
theorem lit_no (a : Int) {j k : Nat} (hj : j < 7) (hk : k < 12) (t : Nat) : Lit (val c v a) (no j k t) ↔ cell c v a j k t = false := by
  unfold no; rw [lit_mk, val_var a hj hk]

/-- every window has a pair beginning among any seven ticks inside it -/
def Dense (c : Int → Bool) (v : Nat) (a : Int) : Prop := ∀ k, k < 12 → ∀ i, i < 4 → ∃ j, j < 7 ∧ two c (spot v a k (i+j)) = true

theorem spot_succ (v : Nat) (a : Int) (k t : Nat) : spot v a k (t+1) = spot v a k t + 1 := by unfold spot; omega

theorem spot_back (v : Nat) (a : Int) (k j t : Nat) : spot v a k t - 2^(v+j) = spot v a (k+2^j) t := by
  unfold spot
  rw [show ((k+2^j : Nat):Int) = k + 2^j by rw [Int.natCast_add, Int.natCast_pow]; rfl, Int.add_mul, Int.pow_add, Int.mul_comm ((2:Int)^j)]
  omega

theorem next_level (v : Nat) (a : Int) (j k t : Nat) : cell c v a (j+3) k t = xor (cell c v a (j+2) k t) (cell c v a 1 (k+2^j) t) := by
  show xor (S (two c) (v+j+1) (spot v a k t)) _ = xor (xor (S (two c) (v+j) (spot v a k t)) _) (two c _)
  rw [S, spot_back]
  cases S (two c) (v+j) (spot v a k t) <;> cases c (spot v a k t + 1) <;> cases two c (spot v a (k+2^j) t) <;> rfl

theorem rules_hold (d : Word P c v) (tn : Turn c v) {a : Int} (ds : Dense c v a) {kind j k t : Nat} (hk : k < 12) (hj : j < 5)
    (ht : kind = 3 → t < 4) (far : 3 < kind → kind < 9 → k + 2^j < 12 ∧ j < 4) : ∃ l ∈ rules kind j k t, Lit (val c v a) l := by
  have two_def : ∀ k t, cell c v a 1 k t = (cell c v a 0 k t && cell c v a 0 k (t+1)) := fun k t => by
    show two c _ = _; unfold two; rw [← spot_succ]; rfl
  match kind, ht, far with
  | 0, _, _ | 1, _, _ | 2, _, _ =>
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, lit_yes a (show 0 < 7 by omega) hk, lit_no a (show 0 < 7 by omega) hk,
      lit_yes a (show 1 < 7 by omega) hk, lit_no a (show 1 < 7 by omega) hk, two_def]
    cases cell c v a 0 k t <;> cases cell c v a 0 k (t+1) <;> simp
  | 3, ht, _ =>
    obtain ⟨i, hi, b⟩ := ds k hk t (ht rfl)
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, lit_yes a (show 1 < 7 by omega) hk]
    have b : cell c v a 1 k (t+i) = true := b
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  | 4, _, far =>
    have far := far (by omega) (by omega)
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, lit_no a (show 0 < 7 by omega) hk, lit_no a (show 1 < 7 by omega) far.1]
    cases b : cell c v a 0 k t with
    | false => exact Or.inl rfl
    | true => right; have := avoid d (k := v+j) (by omega) b; rw [spot_back] at this; exact this
  | 5, _, far | 6, _, far | 7, _, far | 8, _, far =>
    have far := far (by omega) (by omega)
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, lit_no a (show j+3 < 7 by omega) hk, lit_no a (show j+2 < 7 by omega) hk,
      lit_yes a (show j+3 < 7 by omega) hk, lit_yes a (show j+2 < 7 by omega) hk, lit_no a (show 1 < 7 by omega) far.1, lit_yes a (show 1 < 7 by omega) far.1, next_level]
    cases cell c v a (j+2) k t <;> cases cell c v a 1 (k+2^j) t <;> simp
  | 9, _, _ =>
    have r := d.mono (v+j) (spot v a k t) (by omega)
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, lit_no a (show j+2 < 7 by omega) hk, lit_yes a (show j+2 < 7 by omega) hk,
      lit_yes a (show 0 < 7 by omega) hk, cell]
    rw [← spot_succ, ← spot_succ] at r
    rw [← spot_succ, ← spot_succ]
    revert r
    cases c (spot v a k t) <;> cases c (spot v a k (t+1)) <;> cases xor (S (two c) (v+j) (spot v a k t)) _ <;> cases xor (S (two c) (v+j) (spot v a k (t+1))) _ <;> simp
  | n+10, _, _ =>
    have r := tn (v+j) (spot v a k t) (by omega)
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, lit_no a (show j+2 < 7 by omega) hk, lit_no a (show 0 < 7 by omega) hk,
      lit_yes a (show 0 < 7 by omega) hk, cell]
    rw [← spot_succ, ← spot_succ, ← spot_succ] at r
    rw [← spot_succ, ← spot_succ]
    revert r
    cases c (spot v a k t) <;> cases c (spot v a k (t+1)) <;> cases c (spot v a k (t+1+1)) <;> cases S (two c) (v+j) (spot v a k t) <;>
      cases xor (S (two c) (v+j) (spot v a k (t+1+1))) _ <;> simp

theorem clause_holds (d : Word P c v) (tn : Turn c v) {a : Int} (ds : Dense c v a) (n : Nat) : Models (val c v a) (clause n) := by
  unfold clause
  simp only []
  split
  · next h => exact rules_hold d tn ds h.1 h.2.2.1 (fun e => by omega) (fun h1 h2 => by omega)
  · exact rules_hold d tn ds (k := 0) (j := 0) (by omega) (by omega) (by omega) (by omega)

/-- **Twelve windows at distance `2^v`: in one of them no pair begins for seven ticks.** -/
theorem not_dense (d : Word P c v) (tn : Turn c v) (a : Int) : ¬ Dense c v a := fun ds => by
  have len : (used.map clause).length = 1818 := by rw [List.length_map]; decide +kernel
  have k0 : Known known (val c v a) 1818 := len ▸ initial_known rules_ok fun l hl => by
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hl; exact clause_holds d tn ds n
  have k1 : Known known (val c v a) 2068 := replayPackedN_sound _ _ _ k0 replay0
  have k2 : Known known (val c v a) 2318 := replayPackedN_sound _ _ _ k1 replay1
  have k3 : Known known (val c v a) 2568 := replayPackedN_sound _ _ _ k2 replay2
  have k4 : Known known (val c v a) 2818 := replayPackedN_sound _ _ _ k3 replay3
  have k5 : Known known (val c v a) 3068 := replayPackedN_sound _ _ _ k4 replay4
  have k6 : Known known (val c v a) 3318 := replayPackedN_sound _ _ _ k5 replay5
  have k7 : Known known (val c v a) 3568 := replayPackedN_sound _ _ _ k6 replay6
  have k8 : Known known (val c v a) 3818 := replayPackedN_sound _ _ _ k7 replay7
  have k9 : Known known (val c v a) 4042 := replayPackedN_sound _ _ _ k8 replay8
  exact unsat_of_known_nil empty_ok k9

/-- **Stretches without a pair come again and again.** Rule 90 left of `-1`, Rule 30 at `-1`, `0`, `1`, anything beyond, white left half, any right half. If the center
has period `2^v * o`, `o` odd, from tick `T` on, then after every tick `s ≥ T`, in one of the twelve windows `s + k * 2^v`, `k < 12`, there are seven ticks in a row in
which no black pair begins. Nothing is assumed about `v`, `o` or the number of pairs. -/
theorem thin_window (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) {o : Nat} (odd : o % 2 = 1) (hc : ∀ t, T ≤ t → x (t + 2^v*o) 0 = x t 0)
    {s : Nat} (hs : T ≤ s) : ∃ k, k < 12 ∧ ∃ i, i < 4 ∧ ∀ j, j < 7 → ¬ (x (s+k*2^v+i+j) 0 = true ∧ x (s+k*2^v+i+j+1) 0 = true) := by
  have hP : 0 < 2^v*o := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  obtain ⟨c, per, h⟩ := word_exists hP hc
  have d := settle (word m white hP per h) rfl odd
  have tn := (turn m white hP per h).settle per rfl odd
  refine Classical.byContradiction fun no => not_dense d tn (s + 11*2^v) fun k hk i hi => ?_
  refine Classical.byContradiction fun no' => no ⟨11-k, by omega, i, hi, fun j hj b => no' ⟨j, hj, ?_⟩⟩
  have e : spot v (s + 11*2^v) k (i+j) = ((s+(11-k)*2^v+i+j : Nat):Int) := by
    unfold spot
    have : ((11-k)*2^v + k*2^v : Nat) = 11*2^v := by rw [← Nat.add_mul]; congr 1; omega
    have : ((11-k)*2^v : Nat) + ((k:Int)*2^v) = 11*2^v := by exact_mod_cast this
    omega
  have p : (T:Int) ≤ ((s+(11-k)*2^v+i+j : Nat):Int) := by have := Nat.zero_le ((11-k)*2^v); omega
  unfold two
  rw [e, ← h _ p, ← h _ (by omega), col_nat, show ((s+(11-k)*2^v+i+j : Nat):Int) + 1 = ((s+(11-k)*2^v+i+j+1 : Nat):Int) by omega, col_nat, b.1, b.2]; rfl

/-- A center with a pair beginning in every seven ticks, from some tick on, never repeats. -/
theorem dense_never_repeats (m : Three x) (white : ∀ p, p < 0 → x 0 p = false) (hP : 0 < P) (dense : ∀ s, T ≤ s → ∃ j, j < 7 ∧ x (s+j) 0 = true ∧ x (s+j+1) 0 = true) :
    ¬ ∀ t, T ≤ t → x (t+P) 0 = x t 0 := fun hc => by
  obtain ⟨v, o, hv, odd⟩ := Rule30FewPairs.odd_part P hP
  subst hv
  obtain ⟨k, _, i, _, h⟩ := thin_window m white odd hc (Nat.le_refl T)
  obtain ⟨j, hj, b⟩ := dense (T+k*2^v+i) (by omega)
  exact h j hj b

end

end Ruliology.CellularAutomata.Rule30DensePairs
