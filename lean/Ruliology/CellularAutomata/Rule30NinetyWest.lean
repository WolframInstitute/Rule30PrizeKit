module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 90 on a white left half, Rule 30 at cells 0 and 1: the center never repeats

A two-rule machine (`Hybrid`): the cells left of `0` follow Rule 90, the cells `0` and `1` follow Rule 30, and nothing at all is assumed about the cells from
`2` on. It is not Rule 30, and nothing here decides Problem 1.

* `white_or_not_periodic`: let the left half be white at the start. For every right half, the center is white at every tick or not eventually periodic.
* `ninetyThirty_not_periodic`: with Rule 90 left of `0` and Rule 30 from `0` on, the center is not eventually periodic from any first row that is white left
  of `0` and not white everywhere. The row may be infinite.
* `repeat_shape`: with finitely many black cells left of `0`, a center that is periodic from tick `T` on has a power of two as a period and no two consecutive
  black ticks from `T` on. Whether such a center exists is not decided here;
  `Rule30NinetyThirty` excludes it with Rule 30 up to cell `12`.
* `cell_one_needed`: with Rule 90 at cell `1` in place of Rule 30 the first statement is false.

`Rule30HybridNinety` treats the mirrored arrangement, Rule 30 at every cell `≤ 0` and Rule 90 at every cell `≥ 1`. There an arbitrary right half can make the
center periodic. Here it can not.

**Method (echo packing).** The left neighbor of the center is the xor of the center at the delays `1, 3, 7, …` (`left_echo`). Suppose the center repeats a
word. Between two powers of two the left neighbor then repeats too, and at each power of two one more shifted copy of the word is added.
1. At a black center the right neighbor has no influence, so a new copy never puts a black cell there (`Data.avoid`).
2. Beside a white center a black cell `1` stays black (`Data.mono`). So on a white run cell `1` is first white and then black, before and after the new copy,
   and a white run holds at most one black run of the copy (`nxt_inj`). There are as many white runs as black runs, so each holds exactly one (`nxt_surj`).
3. Consecutive copies in a white run are a small step apart, at most the length of the black run (`small_step`). The steps of one period add up to `E` with
   `2 E ≤ P` (`total`), and `E` doubles modulo `P` from each power to the next. So `E = 0` from some power on. Then every black run has one cell and the word
   is invariant under the shift by that power of two (`packing`).
4. If the left half starts white, the newest copy reads the first ticks black, black, white of the center. These do not fit (`black_not_periodic`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NinetyWest

open Rule30Jen (EventuallyPeriodic nodup_map_of_inj)

/-! ### Tools: first index, periodic functions, sums -/

theorem first (p : Nat → Bool) (h : ∃ n, p n = true) : ∃ n, p n = true ∧ ∀ i, i < n → p i = false := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases c : ∃ i, i < n ∧ p i = true
    · obtain ⟨i, hi, pi⟩ := c; exact ih i hi pi
    · exact ⟨n, hn, fun i hi => by
        cases e : p i with
        | false => rfl
        | true => exact (c ⟨i, hi, e⟩).elim⟩

open Classical in
/-- the first index at which `p` holds (`0` if there is none) -/
noncomputable def fst (p : Nat → Bool) : Nat := if h : ∃ n, p n = true then Classical.choose (first p h) else 0

theorem fst_spec {p : Nat → Bool} (h : ∃ n, p n = true) : p (fst p) = true ∧ ∀ i, i < fst p → p i = false := by
  unfold fst; rw [dite_eq_left h]; exact Classical.choose_spec (first p h)

theorem fst_unique {p : Nat → Bool} {n : Nat} (h : p n = true) (b : ∀ i, i < n → p i = false) : fst p = n := by
  obtain ⟨a1, a2⟩ := fst_spec ⟨n, h⟩
  rcases Nat.lt_trichotomy (fst p) n with l | l | l
  · rw [b _ l] at a1; cases a1
  · exact l
  · rw [a2 _ l] at h; cases h

theorem per_mul {α : Type} {f : Int → α} {P : Nat} (per : ∀ a, f (a+P) = f a) (a q : Int) : f (a + P*q) = f a := by
  have nat : ∀ n : Nat, ∀ a, f (a + P*(n:Int)) = f a := by
    intro n; induction n with
    | zero => intro a; congr 1; simp
    | succ n ih => intro a; rw [show a + (P:Int)*((n+1:Nat):Int) = a + P*(n:Int) + P by rw [Int.natCast_succ, Int.mul_add]; omega, per, ih]
  rcases Int.le_total 0 q with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h; exact nat n a
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -q by omega)
    have := nat n (a + P*q)
    rw [← this]; congr 1; rw [← hn, Int.mul_neg]; omega

theorem reach {P : Nat} (hP : 0 < P) (s t : Int) : ∃ n : Nat, ∃ q : Int, s + n = t + P*q := by
  refine ⟨((t-s) % P).toNat, -((t-s) / P), ?_⟩
  have h1 := Int.emod_nonneg (t-s) (show (P:Int) ≠ 0 by omega)
  have h2 := Int.mul_ediv_add_emod (t-s) P
  rw [Int.mul_neg]; omega

/-- sum of `f 0, …, f (n-1)` -/
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n

theorem sum_add (f g : Nat → Nat) (n : Nat) : sum (fun t => f t + g t) n = sum f n + sum g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; omega

theorem sum_congr {f g : Nat → Nat} (h : ∀ t, f t = g t) (n : Nat) : sum f n = sum g n := by rw [funext h]

theorem sum_le_one {f : Nat → Nat} (h : ∀ t, f t ≤ 1) (n : Nat) : sum f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => have := h n; simp only [sum]; omega

theorem sum_succ {F : Int → Nat} {P : Nat} (per : ∀ a, F (a+P) = F a) : sum (fun t => F (t+1)) P = sum (fun t => F t) P := by
  have key : ∀ n, sum (fun t => F (t+1)) n + F 0 = sum (fun t => F t) n + F n := by
    intro n; induction n with
    | zero => simp [sum]
    | succ n ih => simp only [sum, Int.natCast_succ]; omega
  have h1 := key P; have h2 := per 0
  rw [Int.zero_add] at h2; omega

theorem sum_shift {F : Int → Nat} {P : Nat} (hP : 0 < P) (per : ∀ a, F (a+P) = F a) (c : Int) :
    sum (fun t => F (t+c)) P = sum (fun t => F t) P := by
  have nat : ∀ n : Nat, sum (fun t => F (t+(n:Int))) P = sum (fun t => F t) P := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [← ih, ← sum_succ (F := fun a => F (a+n)) (fun a => by rw [show a + (P:Int) + n = a + n + P by omega, per])]
      exact sum_congr (fun t => by congr 1; omega) P
  obtain ⟨n, q, h⟩ := reach hP 0 c
  rw [← nat n]; refine sum_congr (fun t => ?_) P
  rw [show (t:Int) + n = t + c + P*q by omega, per_mul per]

/-! ### Echo packing

`w` is a repeating word, `R k` the right neighbor as read at white cells at level `k`, and `H k` the shift of the copy that arrives between the
levels `k` and `k+1`. -/

structure Data (P : Nat) (w : Int → Bool) (R : Nat → Int → Bool) (H : Nat → Int) : Prop where
  pos : 0 < P
  per : ∀ a, w (a+P) = w a
  dbl : ∀ k, H (k+1) = 2 * H k
  step : ∀ k t, R (k+1) t = xor (R k t) (w (t + 1 - H k))
  avoid : ∀ k t, w t = true → w (t + 1 - H k) = false
  mono : ∀ k t, w t = false → w (t+1) = false → R k t = true → R k (t+1) = true

variable {P : Nat} {w : Int → Bool} {R : Nat → Int → Bool} {H : Nat → Int}

theorem exists_white (d : Data P w R H) (s : Int) : ∃ n : Nat, (!w (s+n)) = true := by
  refine Classical.byContradiction fun h => ?_
  have h : ∀ n : Nat, w (s+n) = true := fun n => by
    cases e : w (s+n) with
    | true => rfl
    | false => exact (h ⟨n, by rw [e]; rfl⟩).elim
  have all : ∀ t, w t = true := fun t => by
    obtain ⟨n, q, e⟩ := reach d.pos s t; rw [← per_mul d.per t q, ← e]; exact h n
  have := d.avoid 0 0 (all 0); rw [all] at this; cases this

/-- length of the black run from `s` on -/
noncomputable def len (w : Int → Bool) (s : Int) : Nat := fst fun n => !w (s+n)

theorem len_white (d : Data P w R H) (s) : w (s + len w s) = false := by
  have := (fst_spec (exists_white d s)).1; simp only [Bool.not_eq_true'] at this; exact this
theorem len_black (d : Data P w R H) (s) {i : Nat} (h : i < len w s) : w (s + i) = true := by
  have := (fst_spec (exists_white d s)).2 i h; simp only [Bool.not_eq_false'] at this; exact this

theorem len_zero {s : Int} (h : w s = false) : len w s = 0 := fst_unique (by simp [h]) (fun _ h => by omega)
theorem len_succ (d : Data P w R H) {s : Int} (h : w s = true) : len w s = len w (s+1) + 1 := by
  refine fst_unique ?_ fun i hi => ?_
  · have := len_white d (s+1); rw [show s + 1 + (len w (s+1) : Int) = s + ((len w (s+1) + 1 : Nat) : Int) by omega] at this
    simp only [this, Bool.not_false]
  · cases i with
    | zero => simp [h]
    | succ i => have := len_black d (s+1) (i := i) (by omega)
                rw [show s + 1 + (i : Int) = s + ((i+1 : Nat) : Int) by omega] at this
                simp only [this, Bool.not_true]

theorem len_per (d : Data P w R H) (s) : len w (s+P) = len w s := by
  unfold len; congr 1; funext n; rw [show s + P + (n:Int) = s + n + P by omega, d.per]

/-- `s` is the first cell of a black run -/
def Start (w : Int → Bool) (s : Int) : Prop := w s = true ∧ w (s-1) = false

theorem start_per (d : Data P w R H) {s : Int} (h : Start w s) (q : Int) : Start w (s + P*q) :=
  ⟨by rw [per_mul d.per]; exact h.1, by rw [show s + P*q - 1 = s - 1 + P*q by omega, per_mul d.per]; exact h.2⟩

theorem len_pos (d : Data P w R H) {s : Int} (h : Start w s) : 0 < len w s := by have := len_succ d h.1; omega

theorem exists_black (d : Data P w R H) {s : Int} (h : Start w s) (a : Int) : ∃ n : Nat, w (a+n) = true := by
  obtain ⟨n, q, e⟩ := reach d.pos a s; exact ⟨n, by rw [e, per_mul d.per]; exact h.1⟩

/-- first cell of the copy of run `s` pasted by the shift `H k` -/
def cp (H : Nat → Int) (k : Nat) (s : Int) : Int := s + H k - 1
/-- distance from there to the next black cell -/
noncomputable def gap (w : Int → Bool) (H : Nat → Int) (k : Nat) (s : Int) : Nat := fst fun n => w (cp H k s + n)
/-- first cell of the black run after the copy -/
noncomputable def nxt (w : Int → Bool) (H : Nat → Int) (k : Nat) (s : Int) : Int := cp H k s + gap w H k s

theorem gap_black (d : Data P w R H) (k) {s : Int} (h : Start w s) : w (cp H k s + gap w H k s) = true := (fst_spec (exists_black d h _)).1
theorem gap_white (d : Data P w R H) (k) {s : Int} (h : Start w s) {i : Nat} (hi : i < gap w H k s) : w (cp H k s + i) = false :=
  (fst_spec (exists_black d h _)).2 i hi

theorem copy_white (d : Data P w R H) (k) {s : Int} {i : Nat} (h : i < len w s) : w (cp H k s + i) = false := by
  cases c : w (cp H k s + i) with
  | false => rfl
  | true =>
    have := d.avoid k _ c
    rw [show cp H k s + i + 1 - H k = s + i by unfold cp; omega, len_black d _ h] at this; cases this

theorem len_le_gap (d : Data P w R H) (k) {s : Int} (h : Start w s) : len w s ≤ gap w H k s := by
  refine Nat.le_of_not_lt fun l => ?_
  have := copy_white d k l; rw [gap_black d k h] at this; cases this

theorem nxt_start (d : Data P w R H) (k) {s : Int} (h : Start w s) : Start w (nxt w H k s) := by
  refine ⟨gap_black d k h, ?_⟩
  have p := len_pos d h; have l := len_le_gap d k h
  have := gap_white d k h (i := gap w H k s - 1) (by omega)
  rw [← this]; congr 1; unfold nxt; omega

theorem nxt_per (d : Data P w R H) (k) (s q : Int) : nxt w H k (s + P*q) = nxt w H k s + P*q := by
  have e : gap w H k (s + P*q) = gap w H k s := by
    unfold gap; congr 1; funext n
    rw [show cp H k (s + P*q) + (n:Int) = cp H k s + n + P*q by unfold cp; omega, per_mul d.per]
  unfold nxt; rw [e]; unfold cp; omega

/-- two patterns on the white runs that differ by one copy -/
structure Pair (w : Int → Bool) (H : Nat → Int) (k : Nat) (M M' : Int → Bool) : Prop where
  tog : ∀ t, M' t = xor (M t) (w (t + 1 - H k))
  m : ∀ t, w t = false → w (t+1) = false → M t = true → M (t+1) = true
  m' : ∀ t, w t = false → w (t+1) = false → M' t = true → M' (t+1) = true

theorem pair (d : Data P w R H) (k) : Pair w H k (R k) (R (k+1)) := ⟨d.step k, d.mono k, d.mono (k+1)⟩

theorem Pair.symm {k} {M M' : Int → Bool} (p : Pair w H k M M') : Pair w H k M' M :=
  ⟨fun t => by rw [p.tog t]; cases M t <;> cases w (t + 1 - H k) <;> rfl, p.m', p.m⟩

/-- on a white stretch `true` stays -/
theorem run_mono {M : Int → Bool} (m : ∀ t, w t = false → w (t+1) = false → M t = true → M (t+1) = true) {a : Int} {n : Nat}
    (white : ∀ i : Nat, i < n → w (a+i) = false) {i : Nat} : ∀ {j : Nat}, i ≤ j → j < n → M (a+i) = true → M (a+j) = true := by
  intro j; induction j with
  | zero => intro ij _ h; rw [show i = 0 by omega] at h; exact h
  | succ j ih =>
    intro ij hj h
    rcases Nat.lt_or_ge j i with l | l
    · rw [show i = j+1 by omega] at h; exact h
    · have e : a + ((j+1 : Nat) : Int) = a + j + 1 := by omega
      rw [e]; exact m _ (white j (by omega)) (by rw [← e]; exact white (j+1) hj) (ih l (by omega) h)

/-- `q` cells before `v` are white with `M` true, and no more -/
def IsQ (w M : Int → Bool) (v : Int) (q : Nat) : Prop :=
  (∀ i : Nat, 1 ≤ i → i ≤ q → w (v-i) = false ∧ M (v-i) = true) ∧ ¬ (w (v-(q+1)) = false ∧ M (v-(q+1)) = true)

theorem IsQ.unique {M : Int → Bool} {v : Int} {q r : Nat} (a : IsQ w M v q) (b : IsQ w M v r) : q = r := by
  rcases Nat.lt_trichotomy q r with h | h | h
  · exact (a.2 (by have := b.1 (q+1) (by omega) (by omega); rwa [Int.natCast_succ] at this)).elim
  · exact h
  · exact (b.2 (by have := a.1 (r+1) (by omega) (by omega); rwa [Int.natCast_succ] at this)).elim

/-- the part where `M` is true starts at one of the two ends of the copy -/
theorem ends (d : Data P w R H) {k} {M M' : Int → Bool} (p : Pair w H k M M') {s : Int} (h : Start w s) :
    IsQ w M (nxt w H k s) (gap w H k s) ∨ IsQ w M (nxt w H k s) (gap w H k s - len w s) := by
  have wh : ∀ i : Nat, i < gap w H k s → w (cp H k s + i) = false := fun i hi => gap_white d k h hi
  have lp := len_pos d h; have lg := len_le_gap d k h
  have tog : ∀ i : Nat, M' (cp H k s + i) = xor (M (cp H k s + i)) (w (s+i)) := fun i => by
    rw [p.tog, show cp H k s + i + 1 - H k = s + i by unfold cp; omega]
  have back : ∀ i : Nat, i ≤ gap w H k s → nxt w H k s - i = cp H k s + ((gap w H k s - i : Nat) : Int) := fun i hi => by unfold nxt; omega
  have s0 : w (s + ((0:Nat):Int)) = true := by simpa using h.1
  cases h0 : M (cp H k s + ((0:Nat):Int)) with
  | true =>
    left; refine ⟨fun i h1 h2 => ?_, fun g => ?_⟩
    · rw [back i h2]; exact ⟨wh _ (by omega), run_mono p.m wh (Nat.zero_le _) (by omega) h0⟩
    · rw [show nxt w H k s - ((gap w H k s : Int) + 1) = cp H k s - 1 by unfold nxt; omega] at g
      have t1 : M' (cp H k s - 1) = true := by
        rw [p.tog, g.2, show cp H k s - 1 + 1 - H k = s - 1 by unfold cp; omega, h.2]; rfl
      have t2 := p.m' _ g.1 (by have := wh 0 (by omega); rw [← this]; congr 1; omega) t1
      rw [show cp H k s - 1 + 1 = cp H k s + ((0:Nat):Int) by omega, tog, h0, s0] at t2; cases t2
  | false =>
    right
    have h1 : M' (cp H k s + ((0:Nat):Int)) = true := by rw [tog, h0, s0]; rfl
    have all : ∀ j, j < gap w H k s → M' (cp H k s + (j:Int)) = true := fun j hj => run_mono p.m' wh (Nat.zero_le _) hj h1
    refine ⟨fun i h1 h2 => ?_, fun g => ?_⟩
    · rw [back i (by omega)]; refine ⟨wh _ (by omega), ?_⟩
      have l0 : M (cp H k s + (len w s : Int)) = true := by
        have := all (len w s) (by omega); rw [tog, len_white d s, Bool.xor_false] at this; exact this
      exact run_mono p.m wh (by omega) (by omega) l0
    · rw [show nxt w H k s - (((gap w H k s - len w s : Nat) : Int) + 1) = cp H k s + ((len w s - 1 : Nat) : Int) by unfold nxt; omega] at g
      have := all (len w s - 1) (by omega); rw [tog, g.2, len_black d _ (by omega)] at this; cases this

/-- two copies never share a white run -/
theorem nxt_inj (d : Data P w R H) (k) {a b : Int} (ha : Start w a) (hb : Start w b) (e : nxt w H k a = nxt w H k b) : a = b := by
  have key : ∀ a b : Int, Start w a → Start w b → nxt w H k a = nxt w H k b → a < b → False := by
    intro a b ha hb e lt
    obtain ⟨δ, hδ⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a - 1 by omega)
    have wh : ∀ i : Nat, i < gap w H k a → w (cp H k a + i) = false := fun i hi => gap_white d k ha hi
    have g2 := len_pos d hb; have g3 := len_le_gap d k hb
    have hg : gap w H k a = gap w H k b + (δ+1) := by unfold nxt cp at e; omega
    have b1 : w (a+δ) = false := by have := hb.2; rw [← this]; congr 1; omega
    have b2 : w (a + ((δ+1 : Nat) : Int)) = true := by have := hb.1; rw [← this]; congr 1; omega
    have run : ∀ {M M' : Int → Bool}, Pair w H k M M' → M (cp H k a + ((0:Nat):Int)) = true → False := by
      intro M M' p h0
      have tog : ∀ i : Nat, M' (cp H k a + i) = xor (M (cp H k a + i)) (w (a+i)) := fun i => by
        rw [p.tog, show cp H k a + i + 1 - H k = a + i by unfold cp; omega]
      have a1 : M (cp H k a + (δ:Int)) = true := run_mono p.m wh (Nat.zero_le _) (by omega) h0
      have a2 : M (cp H k a + ((δ+1 : Nat) : Int)) = true := run_mono p.m wh (Nat.zero_le _) (by omega) h0
      have a3 : M' (cp H k a + (δ:Int)) = true := by rw [tog, a1, b1]; rfl
      have a4 : M' (cp H k a + ((δ+1 : Nat) : Int)) = true := run_mono p.m' wh (Nat.le_succ δ) (by omega) a3
      rw [tog, a2, b2] at a4; cases a4
    have p := pair d k
    cases h0 : R k (cp H k a + ((0:Nat):Int)) with
    | true => exact run p h0
    | false => exact run p.symm (by
        rw [p.tog, h0, show cp H k a + ((0:Nat):Int) + 1 - H k = a by unfold cp; omega, ha.1]; rfl)
  rcases Int.lt_trichotomy a b with h | h | h
  · exact (key a b ha hb e h).elim
  · exact h
  · exact (key b a hb ha e.symm h).elim

/-- copies of consecutive levels in one white run: the step is a small number of cells forward -/
theorem small_step (d : Data P w R H) (k) {a b : Int} (ha : Start w a) (hb : Start w b) (e : nxt w H k a = nxt w H (k+1) b) :
    ∃ e : Nat, e ≤ len w b ∧ a = b + H k + e ∧ (e = 0 → len w b = 1) := by
  have q1 := ends d (pair d k).symm ha
  have q2 := ends d (pair d (k+1)) hb
  rw [← e] at q2
  have l1 := len_pos d ha; have l2 := len_pos d hb; have g1 := len_le_gap d k ha; have g2 := len_le_gap d (k+1) hb
  have base : a + gap w H k a = b + H k + gap w H (k+1) b := by unfold nxt cp at e; rw [d.dbl] at e; omega
  have av : ∀ i j : Nat, i < len w a → j < len w b → a + i + 1 = b + H k + j → False := by
    intro i j hi hj h
    have := d.avoid k _ (len_black d a hi)
    rw [h, show b + H k + j - H k = b + j by omega, len_black d _ hj] at this; cases this
  rcases q1 with q1 | q1 <;> rcases q2 with q2 | q2 <;> have q := q1.unique q2
  · refine ⟨0, by omega, by omega, fun _ => ?_⟩
    refine Classical.byContradiction fun h => av 0 1 (by omega) (by omega) (by omega)
  · exact ⟨len w b, Nat.le_refl _, by omega, fun h => by omega⟩
  · exact (av (len w a - 1) 0 (by omega) (by omega) (by omega)).elim
  · by_cases h : len w a = 1
    · exact ⟨len w b - 1, by omega, by omega, fun h => by omega⟩
    · exact (av (len w a - 2) (len w b - 1) (by omega) (by omega) (by omega)).elim

/-! ### Counting on one period -/

instance (w : Int → Bool) (s : Int) : Decidable (Start w s) := by unfold Start; infer_instance

/-- the first cells of the black runs in `0, …, P-1` -/
def starts (w : Int → Bool) (P : Nat) : List Int := ((List.range P).map Int.ofNat).filter fun s => decide (Start w s)

theorem mem_starts {s : Int} : s ∈ starts w P ↔ (0 ≤ s ∧ s < P) ∧ Start w s := by
  unfold starts
  simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  refine and_congr ⟨?_, fun h => ⟨s.toNat, by omega, Int.toNat_of_nonneg h.1⟩⟩ Iff.rfl
  rintro ⟨n, h, rfl⟩; exact ⟨Int.natCast_nonneg n, Int.ofNat_lt.2 h⟩

theorem nodup_starts : (starts w P).Nodup :=
  List.Pairwise.filter _ (nodup_map_of_inj _ List.nodup_range fun _ _ _ _ h => Int.ofNat.inj h)

/-- a one-to-one map of a list into itself reorders it -/
theorem perm_map {l : List Int} {f : Int → Int} (nd : l.Nodup) (into : ∀ a, a ∈ l → f a ∈ l)
    (inj : ∀ a, a ∈ l → ∀ b, b ∈ l → f a = f b → a = b) : (l.map f).Perm l := by
  have nm := nodup_map_of_inj f nd inj
  have sub : ∀ x, x ∈ l.map f → x ∈ l := fun x hx => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact into a ha
  refine (List.perm_ext_iff_of_nodup nm nd).2 fun x => ⟨sub x, fun hx => Classical.byContradiction fun c => ?_⟩
  have := (List.nodup_cons.2 ⟨c, nm⟩).length_le_of_subset (l₂ := l) fun y hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact sub y hy
  simp only [List.length_cons, List.length_map] at this; omega

theorem sum_starts (F : Int → Nat) (n : Nat) :
    ((((List.range n).map Int.ofNat).filter fun s => decide (Start w s)).map F).sum = sum (fun t => if Start w t then F t else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.filter_append, List.map_append, List.sum_append_nat, ih, sum]
    congr 1
    by_cases h : Start w (n:Int)
    · rw [ite_eq_left h]; simp [h]
    · rw [ite_eq_right h]; simp [h]

/-- at most half of the cells are black: a copy of them fits in the white cells -/
theorem sum_len (d : Data P w R H) : 2 * ((starts w P).map (len w)).sum ≤ P := by
  let b : Int → Nat := fun a => if w a = true then 1 else 0
  let s : Int → Nat := fun a => if Start w a then len w a else 0
  have pb : ∀ a, b (a+P) = b a := fun a => by simp only [b, d.per]
  have pl := len_per d
  have ps : ∀ a, s (a+P) = s a := fun a => by
    have : Start w (a+P) ↔ Start w a := by unfold Start; rw [d.per, show a + (P:Int) - 1 = a - 1 + P by omega, d.per]
    simp only [s, pl]; by_cases h : Start w a
    · rw [ite_eq_left h, ite_eq_left (this.2 h)]
    · rw [ite_eq_right h, ite_eq_right fun c => h (this.1 c)]
  have pt : ∀ t : Nat, len w t + s (t+1) = b t + len w (t+1) := fun t => by
    have e : (t:Int) + 1 - 1 = t := by omega
    cases h : w t with
    | true =>
      have : ¬ Start w ((t:Int)+1) := fun c => by have := c.2; rw [e, h] at this; cases this
      simp only [s, b, ite_eq_right this, h, ite_true]; have := len_succ d h; omega
    | false =>
      simp only [b, h, len_zero h]
      cases h1 : w ((t:Int)+1) with
      | true => simp only [s, ite_eq_left (show Start w ((t:Int)+1) from ⟨h1, by rw [e]; exact h⟩)]; simp
      | false => have : ¬ Start w ((t:Int)+1) := fun c => by rw [c.1] at h1; cases h1
                 simp only [s, ite_eq_right this, len_zero h1]; simp
  have all := sum_congr pt P
  rw [sum_add, sum_add, sum_succ (F := s) ps, sum_succ (F := len w) pl] at all
  have half : sum (fun t => b t) P + sum (fun t => b (t + (1 - H 0))) P ≤ P := by
    rw [← sum_add]; refine sum_le_one (fun t => ?_) P
    have := d.avoid 0 t
    rw [show (t:Int) + 1 - H 0 = t + (1 - H 0) by omega] at this
    cases h : w t with
    | true => simp only [b, h, this h]; simp
    | false => simp only [b, h, Bool.false_eq_true, ite_false, Nat.zero_add]; split <;> omega
  rw [sum_shift d.pos pb] at half
  have := sum_starts (w := w) (len w) P
  unfold starts; rw [this]
  have : sum (fun t => if Start w t then len w t else 0) P = sum (fun t => s t) P := rfl
  omega

theorem emod_eq {a b q : Int} (ha : 0 ≤ a ∧ a < P) (hb : 0 ≤ b ∧ b < P) (h : a = b + P*q) : a = b := by
  have h1 := Int.emod_eq_of_lt ha.1 ha.2
  have h2 := Int.emod_eq_of_lt hb.1 hb.2
  rw [h, Int.add_mul_emod_self_left, h2] at h1; omega

theorem mod_start (d : Data P w R H) {s : Int} (h : Start w s) : s % P ∈ starts w P := by
  have p := d.pos
  refine mem_starts.2 ⟨⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩
  rw [Int.emod_def, show s - P * (s / P) = s + P * (-(s/P)) by rw [Int.mul_neg]; omega]
  exact start_per d h _

/-- every black run comes after the copy of some run -/
theorem nxt_surj (d : Data P w R H) (k) {v : Int} (hv : Start w v) : ∃ a, Start w a ∧ nxt w H k a = v := by
  have eq : ∀ s : Int, s = s % P + P * (s / P) := fun s => by have := Int.mul_ediv_add_emod s P; omega
  have pm := perm_map (l := starts w P) (f := fun s => nxt w H k s % P) nodup_starts
    (fun a ha => mod_start d (nxt_start d k (mem_starts.1 ha).2)) (fun a ha b hb h => by
      have ha := mem_starts.1 ha; have hb := mem_starts.1 hb
      have e : nxt w H k a = nxt w H k (b + P * (nxt w H k a / P - nxt w H k b / P)) := by
        rw [nxt_per d, Int.mul_sub]; have := eq (nxt w H k a); have := eq (nxt w H k b); omega
      exact emod_eq ha.1 hb.1 (nxt_inj d k ha.2 (start_per d hb.2 _) e))
  obtain ⟨a, ha, e⟩ := List.mem_map.1 (pm.mem_iff.2 (mod_start d hv))
  refine ⟨a + P * (v / P - nxt w H k a / P), start_per d (mem_starts.1 ha).2 _, ?_⟩
  rw [nxt_per d, Int.mul_sub]; have := eq (nxt w H k a); have := eq v; omega

theorem sum_mod {f g : Int → Int} (h : ∀ b, ∃ q, f b = g b + P*q) (l : List Int) : ∃ Q, (l.map f).sum = (l.map g).sum + P*Q := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih => obtain ⟨Q, hQ⟩ := ih; obtain ⟨q, hq⟩ := h a
                   exact ⟨q+Q, by rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hQ, hq, Int.mul_add]; omega⟩

theorem perm_sum {l m : List Int} (p : l.Perm m) : l.sum = m.sum := by
  induction p with
  | nil => rfl
  | cons a _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap a b l => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sum_step (e : Int → Nat) (h : Int) (l : List Int) :
    (l.map fun b => b + h + e b).sum = l.sum + l.length * h + ((l.map e).sum : Nat) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Int.natCast_add, Int.natCast_succ, Int.add_mul]; omega

/-- the total step at one level -/
theorem total (d : Data P w R H) (k) : ∃ E : Nat, 2*E ≤ P ∧ (∃ Q : Int, (E:Int) = P*Q - (starts w P).length * H k) ∧
    (E = 0 → ∀ s, Start w s → len w s = 1 ∧ w (s + H k) = true) := by
  have pick : ∀ b, ∃ e : Nat, Start w b → Start w (b + H k + e) ∧ nxt w H k (b + H k + e) = nxt w H (k+1) b ∧ e ≤ len w b ∧
      (e = 0 → len w b = 1) := fun b => by
    by_cases hb : Start w b
    · obtain ⟨a, ha, h⟩ := nxt_surj d k (nxt_start d (k+1) hb)
      obtain ⟨e, h1, h2, h3⟩ := small_step d k ha hb h
      exact ⟨e, fun _ => ⟨h2 ▸ ha, h2 ▸ h, h1, h3⟩⟩
    · exact ⟨0, fun h => (hb h).elim⟩
  obtain ⟨e, he⟩ := Classical.axiomOfChoice pick
  have eq : ∀ s : Int, s = s % P + P * (s / P) := fun s => by have := Int.mul_ediv_add_emod s P; omega
  have pm := perm_map (l := starts w P) (f := fun b => (b + H k + e b) % P) nodup_starts
    (fun b hb => mod_start d (he b (mem_starts.1 hb).2).1) (fun a ha b hb h => by
      have ha := mem_starts.1 ha; have hb := mem_starts.1 hb
      let q := (a + H k + e a) / P - (b + H k + e b) / P
      have e1 : a + H k + e a = b + H k + e b + P*q := by
        simp only [q, Int.mul_sub]; have := eq (a + H k + e a); have := eq (b + H k + e b); omega
      have e2 : nxt w H (k+1) a = nxt w H (k+1) (b + P*q) := by
        rw [nxt_per d, ← (he a ha.2).2.1, ← (he b hb.2).2.1, e1, nxt_per d]
      exact emod_eq ha.1 hb.1 (nxt_inj d (k+1) ha.2 (start_per d hb.2 _) e2))
  refine ⟨((starts w P).map e).sum, ?_, ?_, fun z s hs => ?_⟩
  · have a := sum_len d
    have : ∀ l : List Int, (∀ b, b ∈ l → e b ≤ len w b) → (l.map e).sum ≤ (l.map (len w)).sum := by
      intro l; induction l with
      | nil => intro _; exact Nat.le_refl _
      | cons b l ih => intro h; have h1 := h b List.mem_cons_self; have h2 := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
                       simp only [List.map_cons, List.sum_cons]; omega
    have := this (starts w P) fun b hb => (he b (mem_starts.1 hb).2).2.2.1
    omega
  · obtain ⟨Q, hQ⟩ := sum_mod (P := P) (f := fun b => b + H k + e b) (g := fun b => (b + H k + e b) % P)
      (fun b => ⟨(b + H k + e b) / P, eq _⟩) (starts w P)
    rw [sum_step, perm_sum pm] at hQ
    exact ⟨Q, by omega⟩
  · have zero : ∀ l : List Int, (l.map e).sum = 0 → ∀ b, b ∈ l → e b = 0 := by
      intro l; induction l with
      | nil => intro _ b hb; cases hb
      | cons c l ih => intro h b hb; simp only [List.map_cons, List.sum_cons] at h
                       rcases List.mem_cons.1 hb with rfl | hb
                       · omega
                       · exact ih (by omega) b hb
    have m := mod_start d hs
    have h0 := zero _ z _ m
    obtain ⟨h1, _, _, h4⟩ := he _ (mem_starts.1 m).2
    rw [h0] at h1
    have r : s = s % P + P * (s / P) := eq s
    constructor
    · rw [r, per_mul (len_per d)]; exact h4 h0
    · rw [r, show s % P + P * (s / P) + H k = s % P + H k + P * (s / P) by omega, per_mul d.per]; have := h1.1; simpa using this

/-- **Echo packing.** From some level on every black run has one cell, and the black cells are invariant under the shift. -/
theorem packing (d : Data P w R H) : ∃ k0, ∀ k, k0 ≤ k → (∀ t, w t = true → w (t+1) = false) ∧ ∀ t, w (t + H k) = w t := by
  obtain ⟨E, hE⟩ := Classical.axiomOfChoice (total d)
  have p := d.pos
  have next : ∀ k, E (k+1) = 2 * E k ∨ E (k+1) = 0 := fun k => by
    obtain ⟨Q, h1⟩ := (hE k).2.1; obtain ⟨Q', h2⟩ := (hE (k+1)).2.1
    have b1 := (hE k).1; have b2 := (hE (k+1)).1
    rw [d.dbl, Int.mul_left_comm] at h2
    have e : (E (k+1) : Int) = 2 * E k + P * (Q' - 2*Q) := by rw [Int.mul_sub, Int.mul_left_comm]; omega
    rcases (by omega : Q' - 2*Q = 0 ∨ 1 ≤ Q' - 2*Q ∨ Q' - 2*Q = -1 ∨ Q' - 2*Q ≤ -2) with h | h | h | h
    · rw [h] at e; left; omega
    · have := Int.mul_le_mul_of_nonneg_left h (show (0:Int) ≤ P by omega); omega
    · rw [h] at e; right; omega
    · have := Int.mul_le_mul_of_nonneg_left h (show (0:Int) ≤ P by omega); omega
  have ex : ∃ k, E k = 0 := by
    refine Classical.byContradiction fun c => ?_
    have c : ∀ k, E k ≠ 0 := fun k h => c ⟨k, h⟩
    have grow : ∀ k, 2^k ≤ E k := by
      intro k; induction k with
      | zero => have := c 0; simp; omega
      | succ k ih => have := c (k+1); have := next k; rw [Nat.pow_succ]; omega
    have := grow P; have := (hE P).1; have := @Nat.lt_two_pow_self P; omega
  obtain ⟨k0, hk0⟩ := ex
  refine ⟨k0, fun k hk => ?_⟩
  have z : ∀ n, E (k0+n) = 0 := fun n => by
    induction n with
    | zero => exact hk0
    | succ n ih => have := next (k0+n); rw [Nat.add_assoc] at this; omega
  have a := (hE k).2.2 (by have := z (k-k0); rwa [show k0 + (k-k0) = k by omega] at this)
  -- a black cell after a black cell would make its run longer than one
  have single : ∀ t, w t = true → w (t+1) = false := by
    intro t ht
    have ex : ∃ n : Nat, (!w (t-n)) = true := by
      obtain ⟨n, hn⟩ := exists_white d t; obtain ⟨m, q, hm⟩ := reach p 0 (-n)
      exact ⟨m, by rw [← hn, show t - (m:Int) = t + n + P*(-q) by rw [Int.mul_neg]; omega, per_mul d.per]⟩
    obtain ⟨n, h0, h1⟩ := first _ ex
    cases n with
    | zero => simp [ht] at h0
    | succ n =>
      have b : ∀ i : Nat, i ≤ n → w (t-i) = true := fun i hi => by have := h1 i (by omega); simpa using this
      have s : Start w (t-n) := ⟨b n (Nat.le_refl n), by
        simp only [Bool.not_eq_true'] at h0; rw [← h0]; congr 1; omega⟩
      have := len_white d (t-n); rw [(a _ s).1] at this
      cases n with
      | zero => rw [← this]; congr 1; omega
      | succ n => rw [show t - ((n+1 : Nat) : Int) + ((1:Nat) : Int) = t - n by omega, b n (by omega)] at this; cases this
  have start : ∀ t, w t = true → Start w t := fun t ht => ⟨ht, by
    cases c : w (t-1) with
    | false => rfl
    | true => have := single _ c; rw [show t - 1 + 1 = t by omega, ht] at this; cases this⟩
  have fwd : ∀ t, w t = true → w (t + H k) = true := fun t ht => (a t (start t ht)).2
  refine ⟨single, fun t => ?_⟩
  cases ht : w t with
  | true => exact fwd t ht
  | false =>
    cases c : w (t + H k) with
    | false => rfl
    | true =>
      have it : ∀ n : Nat, w (t + H k * ((n+1 : Nat) : Int)) = true := fun n => by
        induction n with
        | zero => rw [show t + H k * ((0+1 : Nat) : Int) = t + H k by simp]; exact c
        | succ n ih => have := fwd _ ih; rw [← this]; congr 1; rw [Int.natCast_succ (n+1), Int.mul_add]; omega
      have := it (P-1)
      rw [show P - 1 + 1 = P by omega, Int.mul_comm, per_mul d.per, ht] at this; cases this

/-! ### The machine -/

/-- Rule 90 at the cells left of `0`, Rule 30 at the cells `0` and `1`. Nothing is assumed about the cells from `2` on. -/
structure Hybrid (x : Nat → Int → Bool) : Prop where
  west : ∀ t p, p < 0 → x (t+1) p = xor (x t (p-1)) (x t (p+1))
  zero : ∀ t, x (t+1) 0 = xor (x t (-1)) (x t 0 || x t 1)
  one : ∀ t, x (t+1) 1 = xor (x t 0) (x t 1 || x t 2)

variable {x : Nat → Int → Bool} {M : Nat}

theorem jump (west : ∀ t p, p < 0 → x (t+1) p = xor (x t (p-1)) (x t (p+1))) (k t i : Nat) :
    x (t+2^k) (-((i+2^k : Nat) : Int)) = xor (x t (-(i:Int))) (x t (-((i+2*2^k : Nat) : Int))) := by
  induction k generalizing t i with
  | zero =>
    rw [Nat.pow_zero, west t (-((i+1 : Nat) : Int)) (by omega), Bool.xor_comm,
      show -((i+1 : Nat) : Int) + 1 = -(i:Int) by omega, show -((i+1 : Nat) : Int) - 1 = -((i+2*1 : Nat) : Int) by omega]
  | succ k ih =>
    have a := ih (t+2^k) (i+2^k)
    have b := ih t i
    have c := ih t (i+2*2^k)
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    rw [show t+2^(k+1) = t+2^k+2^k by omega, show i+2^(k+1) = i+2^k+2^k by omega, a, b,
      show i+2^k+2*2^k = i+2*2^k+2^k by omega, c, show i+2*2^k+2*2^k = i+2*2^(k+1) by omega]
    cases x t (-(i:Int)) <;> cases x t (-((i+2*2^k : Nat) : Int)) <;> cases x t (-((i+2*2^(k+1) : Nat) : Int)) <;> rfl

theorem outside (west : ∀ t p, p < 0 → x (t+1) p = xor (x t (p-1)) (x t (p+1)))
    (white : ∀ p : Int, p < -(M:Int) → x 0 p = false) (t i : Nat) (h : t + M < i) : x t (-(i:Int)) = false := by
  induction t generalizing i with
  | zero => exact white _ (by omega)
  | succ t ih =>
    rw [west t _ (by omega), show -(i:Int)-1 = -((i+1 : Nat):Int) by omega, show -(i:Int)+1 = -((i-1 : Nat):Int) by omega,
      ih _ (by omega), ih _ (by omega)]; rfl

/-- xor of `f (t+1-2^i)` for `1 ≤ i ≤ k` -/
def echo (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | k+1, t => xor (echo f k t) (f (t+1-2^(k+1)))

theorem rest (west : ∀ t p, p < 0 → x (t+1) p = xor (x t (p-1)) (x t (p+1))) (k t : Nat) (h : 2^k ≤ t+1) :
    x t (-1) = xor (echo (fun s => x s 0) k t) (x (t+1-2^k) (-((2^k : Nat) : Int))) := by
  induction k with
  | zero => simp [echo]
  | succ k ih =>
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    have j := jump west k (t+1-2^(k+1)) 0
    rw [show t+1-2^(k+1)+2^k = t+1-2^k by omega, show 0+2*2^k = 2^(k+1) by omega, Nat.zero_add] at j
    rw [ih (by omega), j, echo, Bool.xor_assoc]; simp

/-- The left neighbor of the center is the xor of the center at the delays `1, 3, 7, …`. Only the cells left of `0` have to follow Rule 90. -/
theorem left_echo (west : ∀ t p, p < 0 → x (t+1) p = xor (x t (p-1)) (x t (p+1)))
    (white : ∀ p : Int, p < -(M:Int) → x 0 p = false) {k t : Nat} (lo : 2^k ≤ t+1) (hi : t+1+M < 2^(k+1)) : x t (-1) = echo (fun s => x s 0) k t := by
  rw [rest west k t lo, outside west white _ _ (by rw [Nat.pow_succ] at hi; omega), Bool.xor_false]

/-- the echo read from the repeating word -/
def L (w : Int → Bool) : Nat → Int → Bool
  | 0, _ => false
  | k+1, a => xor (L w k a) (w (a + 1 - 2^(k+1)))

theorem L_shift {h : Int} (inv : ∀ a, w (a + h) = w a) (k a) : L w k (a + h) = L w k a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [L, L, ih, show a + h + 1 - 2^(k+1) = a + 1 - 2^(k+1) + h by omega, inv]

theorem L_white (z : ∀ a, w a = false) (k a) : L w k a = false := by
  induction k with
  | zero => rfl
  | succ k ih => rw [L, ih, z]; rfl

theorem exists_word {T : Nat} (hP : 0 < P) (hc : ∀ t, T ≤ t → x (t+P) 0 = x t 0) :
    ∃ w : Int → Bool, (∀ a, w (a+P) = w a) ∧ ∀ t : Nat, T ≤ t → x t 0 = w t := by
  have per : ∀ n t, T ≤ t → x (t + P*n) 0 = x t 0 := by
    intro n; induction n with
    | zero => intro t _; rfl
    | succ n ih => intro t ht; rw [Nat.mul_succ, ← Nat.add_assoc, hc _ (by omega), ih t ht]
  refine ⟨fun a => x (T + ((a-T) % P).toNat) 0, fun a => ?_, fun t ht => ?_⟩
  · show x (T + ((a+P-T) % P).toNat) 0 = x (T + ((a-T) % P).toNat) 0
    rw [show a + (P:Int) - T = a - T + P by omega, Int.add_emod_right]
  · show x t 0 = x (T + (((t:Int)-T) % P).toNat) 0
    have h1 := Int.emod_nonneg ((t:Int)-T) (show (P:Int) ≠ 0 by omega)
    have h2 := Nat.mod_add_div (t-T) P
    have h3 : (((t:Int)-T) % P).toNat = (t-T) % P := by rw [← Int.ofNat_sub ht, ← Int.natCast_emod]; rfl
    have := per ((t-T)/P) (T + (t-T)%P) (by omega)
    rw [h3, ← this]; congr 1; omega

variable {T K : Nat}

theorem echo_word (h : ∀ t : Nat, T ≤ t → x t 0 = w t) {k t : Nat} (lo : 2^k + T ≤ t + 1) : echo (fun s => x s 0) k t = L w k t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have p : 2^(k+1) = 2*2^k := by rw [Nat.pow_succ]; omega
    rw [echo, L, ih (by omega), h _ (by omega)]; congr 2
    rw [Int.ofNat_sub (by omega), Int.natCast_pow]; rfl

theorem pick (hP : 0 < P) (hK : T + P + M + 2 ≤ K) (a : Int) :
    ∃ t : Nat, ∃ q : Int, 2^K + T ≤ t + 1 ∧ t + 2 + M < 2^(K+1) ∧ (t:Int) = a + P*q := by
  have := @Nat.lt_two_pow_self K
  have p : 2^(K+1) = 2*2^K := by rw [Nat.pow_succ]; omega
  have h1 := Int.emod_nonneg (a - ((2^K + T : Nat) : Int)) (show (P:Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos (a - ((2^K + T : Nat) : Int)) (show (0:Int) < P by omega)
  have h3 := Int.mul_ediv_add_emod (a - ((2^K + T : Nat) : Int)) P
  refine ⟨2^K + T + ((a - ((2^K + T : Nat) : Int)) % P).toNat, -((a - ((2^K + T : Nat) : Int)) / P), by omega, by omega, ?_⟩
  rw [Int.mul_neg, Int.natCast_add, Int.toNat_of_nonneg h1]; omega

theorem L_per (per : ∀ a, w (a+P) = w a) (k : Nat) (a q : Int) : L w k (a + P*q) = L w k a := L_shift (fun a => per_mul per a q) k a

theorem at_black (m : Hybrid x) (white : ∀ p : Int, p < -(M:Int) → x 0 p = false) (hP : 0 < P) (per : ∀ a, w (a+P) = w a)
    (h : ∀ t : Nat, T ≤ t → x t 0 = w t) (hK : T + P + M + 2 ≤ K) {a : Int} (b : w a = true) : L w K a = !w (a+1) := by
  obtain ⟨t, q, h1, h2, e⟩ := pick hP hK a
  have p : 0 < 2^K := Nat.pow_pos (by decide)
  have z := m.zero t
  rw [left_echo m.west white (k := K) (by omega) (by omega), echo_word h h1, h t (by omega), h (t+1) (by omega), Int.natCast_succ, e, L_per per,
    show a + P*q + 1 = a + 1 + P*q by omega, per_mul per, per_mul per, b] at z
  rw [z]; cases L w K a <;> rfl

theorem at_white (m : Hybrid x) (white : ∀ p : Int, p < -(M:Int) → x 0 p = false)
    (h : ∀ t : Nat, T ≤ t → x t 0 = w t) {t : Nat} (h1 : 2^K + T ≤ t + 1) (h2 : t + 1 + M < 2^(K+1)) (b : w t = false) :
    x t 1 = xor (L w K t) (w (t+1)) := by
  have p : 0 < 2^K := Nat.pow_pos (by decide)
  have z := m.zero t
  rw [left_echo m.west white (k := K) (by omega) h2, echo_word h h1, h t (by omega), b, h (t+1) (by omega), Int.natCast_succ] at z
  rw [z]; cases L w K t <;> cases x t 1 <;> rfl

/-- the right neighbor of the center, read at the white cells of the word -/
def Rr (w : Int → Bool) (k1 k : Nat) (a : Int) : Bool := xor (L w (k + k1) a) (w (a+1))
def Hh (k1 k : Nat) : Int := 2^(k + k1 + 1)

theorem data (m : Hybrid x) (white : ∀ p : Int, p < -(M:Int) → x 0 p = false) (hP : 0 < P) (per : ∀ a, w (a+P) = w a)
    (h : ∀ t : Nat, T ≤ t → x t 0 = w t) {k1 : Nat} (hk : T + P + M + 2 ≤ k1) : Data P w (Rr w k1) (Hh k1) where
  pos := hP
  per := per
  dbl k := by unfold Hh; rw [show k + 1 + k1 + 1 = k + k1 + 1 + 1 by omega, Int.pow_succ]; omega
  step k a := by
    unfold Rr Hh; rw [show k + 1 + k1 = k + k1 + 1 by omega, L]
    cases L w (k + k1) a <;> cases w (a+1) <;> cases w (a + 1 - 2^(k+k1+1)) <;> rfl
  avoid k a b := by
    have h1 := at_black m white hP per h (K := k + k1) (by omega) b
    have h2 := at_black m white hP per h (K := k + k1 + 1) (by omega) b
    rw [L, h1] at h2; unfold Hh
    revert h2; cases w (a+1) <;> cases w (a + 1 - 2^(k+k1+1)) <;> simp
  mono k a b b' r := by
    obtain ⟨t, q, h1, h2, e⟩ := pick (K := k + k1) (T := T) (M := M) hP (by omega) a
    have p : 0 < 2^(k+k1) := Nat.pow_pos (by decide)
    have bt : w t = false := by rw [e, per_mul per]; exact b
    have bt' : w ((t+1 : Nat) : Int) = false := by rw [Int.natCast_succ, e, show a + P*q + 1 = a + 1 + P*q by omega, per_mul per]; exact b'
    have e1 := at_white m white h h1 (by omega) bt
    have e2 := at_white m white h (K := k + k1) (t := t+1) (by omega) (by omega) bt'
    have o := m.one t
    rw [e1, h t (by omega), bt, e2] at o
    have p1 : L w (k+k1) t = L w (k+k1) a := by rw [e, L_per per]
    have p2 : w ((t:Int)+1) = w (a+1) := by rw [e, show a + P*q + 1 = a + 1 + P*q by omega, per_mul per]
    have p3 : L w (k+k1) ((t+1 : Nat) : Int) = L w (k+k1) (a+1) := by rw [Int.natCast_succ, e, show a + P*q + 1 = a + 1 + P*q by omega, L_per per]
    have p4 : w (((t+1 : Nat) : Int)+1) = w (a+1+1) := by rw [Int.natCast_succ, e, show a + P*q + 1 + 1 = a + 1 + 1 + P*q by omega, per_mul per]
    rw [p1, p2, p3, p4] at o
    unfold Rr at r ⊢; rw [o, r]; rfl

/-- **Any start with finitely many black cells left of `0`.** If the center is periodic from tick `T` on, then a power of two is a period, and no two
consecutive ticks are black. -/
theorem repeat_shape (m : Hybrid x) (white : ∀ p : Int, p < -(M:Int) → x 0 p = false) {T P : Nat} (hP : 0 < P)
    (hc : ∀ t, T ≤ t → x (t+P) 0 = x t 0) :
    ∃ K, ∀ t, T ≤ t → x (t + 2^K) 0 = x t 0 ∧ (x t 0 = true → x (t+1) 0 = false) := by
  obtain ⟨w, per, h⟩ := exists_word hP hc
  have d := data m white hP per h (k1 := T + P + M + 2) (Nat.le_refl _)
  obtain ⟨k0, pk⟩ := packing d
  obtain ⟨single, inv⟩ := pk k0 (Nat.le_refl _)
  refine ⟨k0 + (T + P + M + 2) + 1, fun t ht => ⟨?_, fun b => ?_⟩⟩
  · rw [h _ (Nat.le_trans ht (Nat.le_add_right _ _)), h t ht, ← inv t, Int.natCast_add, Int.natCast_pow]; rfl
  · rw [h _ (by omega), Int.natCast_succ]; exact single t (by rw [← h t ht]; exact b)

/-- away from black cells the right neighbor is white, once the word is invariant under the shift -/
theorem quiet {k1 k : Nat} (d : Data P w (Rr w k1) (Hh k1)) (inv : ∀ a, w (a + Hh k1 k) = w a) {a : Int}
    (h0 : w a = false) (h1 : w (a+1) = false) : Rr w k1 k a = false := by
  by_cases z : ∀ b, w b = false
  · unfold Rr; rw [L_white z, z]; rfl
  · have ex : ∃ n : Nat, w (a + n) = true := by
      refine Classical.byContradiction fun c => z fun b => ?_
      obtain ⟨n, q, hn⟩ := reach d.pos a b
      cases e : w b with
      | false => rfl
      | true => exact (c ⟨n, by rw [hn, per_mul d.per]; exact e⟩).elim
    obtain ⟨n, f, wh⟩ := first _ ex
    cases n with
    | zero => simp [h0] at f
    | succ n =>
      have inv' : ∀ b, w (b - Hh k1 k) = w b := fun b => by rw [← inv (b - Hh k1 k)]; congr 1; omega
      cases r : Rr w k1 k a with
      | false => rfl
      | true =>
        have r0 : Rr w k1 k (a + ((0:Nat):Int)) = true := by simpa using r
        have e1 := run_mono (d.mono k) wh (Nat.zero_le n) (by omega) r0
        have r' : Rr w k1 (k+1) (a + ((0:Nat):Int)) = true := by rw [d.step, inv', r0]; simp [h1]
        have e2 := run_mono (d.mono (k+1)) wh (Nat.zero_le n) (by omega) r'
        rw [d.step, inv', e1, show a + (n:Int) + 1 = a + ((n+1 : Nat) : Int) by omega, f] at e2; cases e2

/-- the center starts black, black, white -/
theorem start (m : Hybrid x) (white : ∀ p, p < 0 → x 0 p = false) (black : x 0 0 = true) : x 1 0 = true ∧ x 2 0 = false := by
  have h0 := white (-1) (by omega)
  have h1 : x 1 0 = true := by rw [m.zero 0, h0, black]; rfl
  refine ⟨h1, ?_⟩
  rw [m.zero 1, h1, m.west 0 (-1) (by omega), white (-1-1) (by omega), show (-1:Int)+1 = 0 by omega, black]; rfl

/-- **White left half, black center.** The center is not eventually periodic, whatever the start on the right and the rule from cell `2` on. -/
theorem black_not_periodic (m : Hybrid x) (white : ∀ p, p < 0 → x 0 p = false) (black : x 0 0 = true) :
    ¬ EventuallyPeriodic fun t => x t 0 := by
  rintro ⟨T, P, hP, hc⟩
  obtain ⟨w, per, h⟩ := exists_word hP hc
  have white' : ∀ p : Int, p < -((0:Nat):Int) → x 0 p = false := fun p hp => white p (by omega)
  obtain ⟨k1, hk1⟩ : ∃ k1, k1 = T + P + 0 + 2 := ⟨_, rfl⟩
  have d := data m white' hP per h (k1 := k1) (by omega)
  obtain ⟨k0, pk⟩ := packing d
  obtain ⟨c1, c2⟩ := start m white black
  have big : ∀ k, T + P + 2 < 2^(k+k1) ∧ 2^(k+k1+1) = 2*2^(k+k1) ∧ 2^(k+k1+1+1) = 4*2^(k+k1) := fun k => by
    have := @Nat.lt_two_pow_self (k+k1); rw [Nat.pow_succ, Nat.pow_succ]; omega
  -- the tick `2^(k+k1+1) - 1 + j` as a cell of the word
  have cast : ∀ k j : Nat, ((2^(k+k1+1) - 1 + j : Nat) : Int) = (j:Int) - 1 + Hh k1 k := fun k j => by
    have := (big k).1; have := (big k).2.1
    unfold Hh; rw [Int.natCast_add, Int.ofNat_sub (by omega), Int.natCast_pow]
    show (2:Int)^(k+k1+1) - 1 + j = j - 1 + 2^(k+k1+1); omega
  -- the last copy at this tick reads the start of the center
  have near : ∀ k j : Nat, j ≤ 2 → x (2^(k+k1+1) - 1 + j) (-1) = xor (L w (k+k1) ((j:Int) - 1 + Hh k1 k)) (x j 0) := by
    intro k j hj
    have a := big k
    rw [left_echo m.west white' (k := k+k1+1) (by omega) (by omega), echo, echo_word h (by omega), cast]
    congr 2; omega
  have col : ∀ k, k0 ≤ k → ∀ j : Nat, x (2^(k+k1+1) - 1 + j) 0 = w ((j:Int) - 1) := by
    intro k hk j; have := big k
    rw [h _ (by omega), cast, (pk k hk).2]
  have col' : ∀ k, k0 ≤ k → ∀ j : Nat, x (2^(k+k1+1) - 1 + j + 1) 0 = w j := by
    intro k hk j; have := col k hk (j+1); rw [← Nat.add_assoc] at this; rw [this]; congr 1; omega
  -- black cells: the copy must be white there
  have blk : ∀ j : Nat, j ≤ 2 → w ((j:Int) - 1) = true → x j 0 = false := by
    intro j hj b
    have inv := (pk k0 (Nat.le_refl _)).2
    have z := m.zero (2^(k0+k1+1) - 1 + j)
    rw [near k0 j hj, col k0 (Nat.le_refl _), col' k0 (Nat.le_refl _), b, at_black m white' hP per h (by omega) (by rw [inv]; exact b),
      show (j:Int) - 1 + Hh k1 k0 + 1 = j + Hh k1 k0 by omega, inv] at z
    revert z; cases w (j:Int) <;> cases x j 0 <;> simp
  -- white cells: the right neighbor
  have wht : ∀ k, k0 ≤ k → ∀ j : Nat, j ≤ 2 → w ((j:Int) - 1) = false →
      x (2^(k+k1+1) - 1 + j) 1 = xor (Rr w k1 k ((j:Int) - 1 + Hh k1 k)) (x j 0) := by
    intro k hk j hj b
    have z := m.zero (2^(k+k1+1) - 1 + j)
    rw [near k j hj, col k hk, col' k hk, b] at z
    unfold Rr; rw [show (j:Int) - 1 + Hh k1 k + 1 = j + Hh k1 k by omega, (pk k hk).2, z]
    cases L w (k+k1) ((j:Int) - 1 + Hh k1 k) <;> cases x j 0 <;> cases x (2^(k+k1+1) - 1 + j) 1 <;> rfl
  -- a value that is the same at two consecutive levels is impossible before a black cell
  have flat : ∀ j : Nat, ∀ v : Bool, (∀ k, k0 ≤ k → Rr w k1 k ((j:Int) - 1 + Hh k1 k) = v) → w j = false := by
    intro j v hv
    have inv := (pk k0 (Nat.le_refl _)).2
    have a := hv k0 (Nat.le_refl _)
    have b := hv (k0+1) (by omega)
    have sh : ∀ a, Rr w k1 (k0+1) (a + Hh k1 k0) = Rr w k1 (k0+1) a := fun a => by
      unfold Rr; rw [L_shift inv, show a + Hh k1 k0 + 1 = a + 1 + Hh k1 k0 by omega, inv]
    rw [d.dbl, show (j:Int) - 1 + 2 * Hh k1 k0 = j - 1 + Hh k1 k0 + Hh k1 k0 by omega, sh, d.step, a,
      show (j:Int) - 1 + Hh k1 k0 + 1 - Hh k1 k0 = j by omega] at b
    revert b; cases v <;> cases w (j:Int) <;> simp
  have qt : ∀ k, k0 ≤ k → ∀ j : Nat, w ((j:Int) - 1) = false → w j = false → Rr w k1 k ((j:Int) - 1 + Hh k1 k) = false := by
    intro k hk j a b
    refine quiet d (pk k hk).2 (by rw [(pk k hk).2]; exact a) ?_
    rw [show (j:Int) - 1 + Hh k1 k + 1 = j + Hh k1 k by omega, (pk k hk).2]; exact b
  have W0 : w (((0:Nat):Int) - 1) = false := by
    cases c : w (((0:Nat):Int) - 1) with
    | false => rfl
    | true => have := blk 0 (by omega) c; rw [black] at this; cases this
  have W1 : w ((0:Nat):Int) = false := by
    cases c : w ((0:Nat):Int) with
    | false => rfl
    | true => have := blk 1 (by omega) (by rw [← c]; rfl); rw [c1] at this; cases this
  have W1' : w (((1:Nat):Int) - 1) = false := W1
  have r0 : ∀ k, k0 ≤ k → x (2^(k+k1+1) - 1 + 0) 1 = true := fun k hk => by
    rw [wht k hk 0 (by omega) W0, qt k hk 0 W0 W1, black]; rfl
  have r1 : ∀ k, k0 ≤ k → x (2^(k+k1+1) - 1 + 1) 1 = true := fun k hk => by
    have := m.one (2^(k+k1+1) - 1 + 0); rw [r0 k hk, col k hk, W0] at this; exact this
  have W2 := flat 1 false fun k hk => by
    have := wht k hk 1 (by omega) W1'; rw [r1 k hk, c1] at this
    revert this; cases Rr w k1 k (((1:Nat):Int) - 1 + Hh k1 k) <;> simp
  have W2' : w (((2:Nat):Int) - 1) = false := W2
  have r2 : ∀ k, k0 ≤ k → x (2^(k+k1+1) - 1 + 2) 1 = true := fun k hk => by
    have := m.one (2^(k+k1+1) - 1 + 1); rw [r1 k hk, col k hk, W1'] at this; exact this
  have R2 : ∀ k, k0 ≤ k → Rr w k1 k (((2:Nat):Int) - 1 + Hh k1 k) = true := fun k hk => by
    have := wht k hk 2 (by omega) W2'; rw [r2 k hk, c2] at this
    revert this; cases Rr w k1 k (((2:Nat):Int) - 1 + Hh k1 k) <;> simp
  have := qt k0 (Nat.le_refl _) 2 W2' (flat 2 true R2)
  rw [R2 k0 (Nat.le_refl _)] at this; cases this

/-- **White left half, any right half.** The center is white at every tick, or it is not eventually periodic. -/
theorem white_or_not_periodic (m : Hybrid x) (white : ∀ p, p < 0 → x 0 p = false) :
    (∀ t, x t 0 = false) ∨ ¬ EventuallyPeriodic fun t => x t 0 := by
  by_cases z : ∃ t, x t 0 = true
  · right
    obtain ⟨n, b, a⟩ := first _ z
    -- the left half stays white up to the first black center
    have w : ∀ t, t ≤ n → ∀ p, p < 0 → x t p = false := by
      intro t; induction t with
      | zero => exact fun _ => white
      | succ t ih =>
        intro ht p hp
        rw [m.west t p hp, ih (by omega) (p-1) (by omega)]
        by_cases e : p + 1 = 0
        · rw [e, a t (by omega)]; rfl
        · rw [ih (by omega) (p+1) (by omega)]; rfl
    have m' : Hybrid fun t p => x (t+n) p :=
      ⟨fun t p hp => by show x (t+1+n) p = _; rw [Nat.add_right_comm]; exact m.west _ p hp,
        fun t => by show x (t+1+n) 0 = _; rw [Nat.add_right_comm]; exact m.zero _,
        fun t => by show x (t+1+n) 1 = _; rw [Nat.add_right_comm]; exact m.one _⟩
    have key := black_not_periodic m' (fun p hp => by show x (0+n) p = false; rw [Nat.zero_add]; exact w n (Nat.le_refl _) p hp)
      (by show x (0+n) 0 = true; rw [Nat.zero_add]; exact b)
    rintro ⟨T, P, hP, hc⟩
    exact key ⟨T, P, hP, fun t ht => by
      show x (t+P+n) 0 = x (t+n) 0; rw [Nat.add_right_comm]; exact hc (t+n) (by omega)⟩
  · left; intro t
    cases e : x t 0 with
    | false => rfl
    | true => exact (z ⟨t, e⟩).elim

/-! ### Concrete machines -/

/-- Rule 90 left of `0`, Rule 30 at `0` and `1`, any rule `g t p` from cell `2` on, any first row `s`. -/
def run (g : Nat → Int → Bool → Bool → Bool → Bool) (s : Int → Bool) : Nat → Int → Bool
  | 0, p => s p
  | t+1, p => if p < 0 then xor (run g s t (p-1)) (run g s t (p+1))
      else if p ≤ 1 then xor (run g s t (p-1)) (run g s t p || run g s t (p+1))
      else g t p (run g s t (p-1)) (run g s t p) (run g s t (p+1))

theorem run_hybrid (g s) : Hybrid (run g s) where
  west t p h := by simp only [run, h, ite_true]
  zero t := by simp [run]
  one t := by simp [run]

/-- Rule 90 left of `0`, Rule 30 from `0` on. -/
def ninetyThirty (s : Int → Bool) : Nat → Int → Bool := run (fun _ _ a b c => xor a (b || c)) s

/-- **Rule 90 on the left, Rule 30 on the right.** From every first row that is white left of `0` and not white everywhere, finite or infinite, the center
is not eventually periodic. -/
theorem ninetyThirty_not_periodic {s : Int → Bool} (white : ∀ p, p < 0 → s p = false) (black : ∃ p, s p = true) :
    ¬ EventuallyPeriodic fun t => ninetyThirty s t 0 := by
  rcases white_or_not_periodic (run_hybrid (fun _ _ a b c => xor a (b || c)) s) white with z | h
  · exfalso
    have right : ∀ t (p : Int), 0 ≤ p → ninetyThirty s (t+1) p = xor (ninetyThirty s t (p-1)) (ninetyThirty s t p || ninetyThirty s t (p+1)) := by
      intro t p hp; unfold ninetyThirty; rw [run, ite_eq_right (by omega)]; split <;> rfl
    have west : ∀ t (p : Int), p < 0 → ninetyThirty s t p = false := by
      intro t; induction t with
      | zero => exact white
      | succ t ih =>
        intro p hp
        have e := (run_hybrid (fun _ _ a b c => xor a (b || c)) s).west t p hp
        show run _ s (t+1) p = false
        rw [e]; have h1 := ih (p-1) (by omega)
        have h2 : ninetyThirty s t (p+1) = false := by
          by_cases c : p + 1 = 0
          · rw [c]; exact z t
          · exact ih (p+1) (by omega)
        unfold ninetyThirty at h1 h2; rw [h1, h2]; rfl
    have all : ∀ n : Nat, ∀ t, ninetyThirty s t n = false ∧ ninetyThirty s t ((n:Int)-1) = false := by
      intro n; induction n with
      | zero => exact fun t => ⟨z t, west t _ (by omega)⟩
      | succ n ih =>
        intro t
        have e := right t n (by omega)
        rw [(ih (t+1)).1, (ih t).2, (ih t).1] at e
        refine ⟨?_, by rw [show ((n+1 : Nat) : Int) - 1 = n by omega]; exact (ih t).1⟩
        rw [Int.natCast_succ]; revert e; cases ninetyThirty s t ((n:Int)+1) <;> simp
    obtain ⟨p, hp⟩ := black
    by_cases c : p < 0
    · rw [white p c] at hp; cases hp
    · have := (all p.toNat 0).1
      rw [Int.toNat_of_nonneg (by omega)] at this
      have e : ninetyThirty s 0 p = s p := rfl
      rw [e, hp] at this; cases this
  · exact h

/-- The first ticks of the center from one black cell. Rule 30 has `true` at tick 4. -/
example : (List.range 12).map (fun t => ninetyThirty (fun p => p == 0) t 0) =
    [true, true, false, true, false, false, false, true, false, false, false, false] := by decide +kernel

/-! ### The rule of cell 1 is needed -/

/-- Rule 90 left of `0` beside the center `black, black, white, white, …`. -/
def besideTwo : Nat → Int → Bool
  | 0, p => p == 0
  | t+1, p => if p < 0 then xor (besideTwo t (p-1)) (besideTwo t (p+1)) else p == 0 && t == 0

/-- **Cell `1` must not follow Rule 90.** With Rule 90 at cell `1` in place of Rule 30, and the same white left half and black center, some right half makes
the center white from tick 2 on. -/
theorem cell_one_needed : ∃ x : Nat → Int → Bool, (∀ t p, p < 0 → x (t+1) p = xor (x t (p-1)) (x t (p+1))) ∧
    (∀ t, x (t+1) 0 = xor (x t (-1)) (x t 0 || x t 1)) ∧ (∀ t, x (t+1) 1 = xor (x t 0) (x t 2)) ∧
    (∀ p, p < 0 → x 0 p = false) ∧ x 0 0 = true ∧ ∀ t, 2 ≤ t → x t 0 = false := by
  let r : Nat → Bool := fun t => xor (besideTwo t (-1)) (besideTwo (t+1) 0)
  let x : Nat → Int → Bool := fun t p => if p ≤ 0 then besideTwo t p else if p = 1 then r t else xor (r (t+1)) (besideTwo t 0)
  have le : ∀ t p, p ≤ 0 → x t p = besideTwo t p := fun t p h => ite_eq_left h
  have x1 : ∀ t, x t 1 = r t := fun t => rfl
  have x2 : ∀ t, x t 2 = xor (r (t+1)) (besideTwo t 0) := fun t => rfl
  refine ⟨x, fun t p h => ?_, fun t => ?_, fun t => ?_, fun p h => ?_, rfl, fun t h => ?_⟩
  · rw [le _ _ (by omega), le _ _ (by omega), le _ _ (by omega), besideTwo, ite_eq_left h]
  · rw [le _ _ (by omega), le _ _ (by omega), le _ _ (by omega), x1]
    match t with
    | 0 => decide
    | 1 => decide
    | t+2 =>
      have a : besideTwo (t+2) 0 = false := by simp [besideTwo]
      show besideTwo (t+2+1) 0 = xor (besideTwo (t+2) (-1)) (besideTwo (t+2) 0 || xor (besideTwo (t+2) (-1)) (besideTwo (t+2+1) 0))
      rw [a]; cases besideTwo (t+2) (-1) <;> cases besideTwo (t+2+1) 0 <;> rfl
  · rw [x1, x2, le _ _ (by omega)]; cases r (t+1) <;> cases besideTwo t 0 <;> rfl
  · rw [le _ _ (by omega)]; simp only [besideTwo]; exact beq_eq_false_iff_ne.2 (by omega)
  · rw [le _ _ (by omega)]
    match t with
    | t+2 => simp [besideTwo]

end Ruliology.CellularAutomata.Rule30NinetyWest
