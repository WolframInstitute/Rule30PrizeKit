module

public import Ruliology.CellularAutomata.Rule30CheckerboardFronts
public import Ruliology.CellularAutomata.Rule30CheckerboardPerturbationCones
public import Ruliology.CellularAutomata.Rule30TwoColumnNotRegular
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-!
# When the past of a change of the checkerboard locks

Change finitely many cells of the checkerboard, at least one. The row has exactly one past under
rule 30 (`Rule30CheckerboardLock`), and in every known case that past enters the lock. Whether it
always does is open. This module gives two tests for it and what a yes would imply.

* `enters_iff_outruns`: the past enters the lock exactly when at some tick `t` back it reaches more
  than `2 t + 4` cells to the left of the row's front.
* `growth_of_deadline`, `deadline_of_growth`: every change of at most `k` cells has locked by `T`
  ticks back, exactly when every front that has been unlocked for `T` ticks or more has more than `k`
  cells off the checkerboard among its first `k (3 T + 2) + 2`. The same `T` serves both.
* `exists_deadline`: if every change of at most `k` cells enters the lock, one `T` serves them all.
* `all_enter_iff`: so every finite change enters the lock if and only if, for every `k`, a front that
  has been unlocked for long enough has more than `k` cells off the checkerboard in a bounded window.
  Nothing is assumed there about the cells to the right.
* `deadline_two`, `not_deadline_two`: for two cells the least `T` is 19. So a front that has been
  unlocked for 19 ticks has at least three cells off the checkerboard among its first 120, and at tick
  `t` a front that starts unlocked at `p` has three among the first `2 t + 124` from `p` (`three_off`).
* `no_return`: if every finite change enters the lock, then no row but the checkerboard itself that
  is the checkerboard on both sides, in equal or in opposite phase, ever returns to a translate of
  itself.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CheckerboardLockEntry

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30CheckerboardLock Rule30CheckerboardPerturbationCones Rule30CheckerboardFronts
open Rule30TwoColumnNotRegular (evol_clean_right)
open Rule30ZeroBoundaryBarriers (evol_local)

/-- The past of `y` is locked by `T` ticks back. -/
def EntersBy (T : Nat) (y : Int → Bool) : Prop :=
  ∃ (t : Nat) (z : Int → Bool) (L : Int), t ≤ T ∧ evol z t = y ∧ Lock z L

/-- The past of `y` enters the lock. -/
def Enters (y : Int → Bool) : Prop := ∃ T, EntersBy T y

/-- Every change of at least one and at most `k` cells of the checkerboard has locked by `T` ticks
back. -/
def Deadline (k T : Nat) : Prop :=
  ∀ ps : List Int, ps ≠ [] → ps.length ≤ k → EntersBy T (flipList ps)

/-- From tick `T` on, a row that started without a lock has more than `k` cells off the checkerboard
among the first `W` from its front: no `k` cells account for all of them. -/
def Growth (k T W : Nat) : Prop :=
  ∀ x : Int → Bool, (∀ L, ¬ Lock x L) → ∀ t, T ≤ t → ∀ p, FrontAt (evol x t) p →
    ∀ ps : List Int, ps.length ≤ k → ∃ i, p ≤ i ∧ i < p + W ∧ i ∉ ps ∧ evol x t i ≠ cb i

/-! ### Finite changes as lists -/

private theorem flipList_eq {ps : List Int} {i : Int} : flipList ps i = cb i ↔ i ∉ ps := by
  unfold flipList
  split <;> simp [*]

private theorem finPert_flipList (ps : List Int) : FinPert (flipList ps) := by
  have bound : ∃ R : Nat, ∀ i, i ∈ ps → -(R : Int) ≤ i ∧ i ≤ R := by
    induction ps with
    | nil => exact ⟨0, by simp⟩
    | cons a ps ih =>
      obtain ⟨R, h⟩ := ih
      refine ⟨R + a.natAbs, fun i hi => ?_⟩
      obtain rfl | m := List.mem_cons.mp hi
      · omega
      · have := h i m; omega
  obtain ⟨R, h⟩ := bound
  exact ⟨-R, R, fun i hi => flipList_eq.mpr fun m => by have := h i m; omega⟩

private theorem exists_flipList {y : Int → Bool} (fin : FinPert y) : ∃ ps, y = flipList ps := by
  obtain ⟨A, B, h⟩ := fin
  refine ⟨((List.range (B - A + 1).toNat).map fun n : Nat => A + n).filter fun i => y i != cb i, ?_⟩
  funext i
  by_cases m : y i = cb i
  · rw [m, flipList_eq.mpr]
    simp [m]
  · have inside : A ≤ i ∧ i ≤ B := by
      refine Classical.byContradiction fun n => m (h i (by omega))
    rw [flipList, ite_eq_left]
    · revert m; cases y i <;> cases cb i <;> simp
    · simp only [List.mem_filter, List.mem_map, List.mem_range, bne_iff_ne]
      exact ⟨⟨(i - A).toNat, by omega, by omega⟩, m⟩

private theorem past {y : Int → Bool} (fin : FinPert y) (T : Nat) : ∃ x, evol x T = y := by
  obtain ⟨_, R, h⟩ := fin
  exact ⟨_, evol_iterPred y R (fun i hi => h i (Or.inr hi)) T⟩

/-- Two ways back to one past: `s + t` ticks at once, or `t` ticks and then `s`. -/
private theorem past_unique {y : Int → Bool} (fin : FinPert y) {s t : Nat} {x z : Int → Bool}
    (hx : evol x (s + t) = y) (hz : evol z t = y) : evol x s = z := by
  obtain ⟨_, R, h⟩ := fin
  exact evol_unique_of_cb_right t _ _ R (by rw [← evol_add, hx, hz])
    fun i hi => by rw [← evol_add, hx]; exact h i (Or.inr hi)

private theorem front_of_change {y : Int → Bool} (fin : FinPert y) (ne : y ≠ cb) :
    ∃ p, FrontAt y p := by
  obtain ⟨A, _, h⟩ := fin
  refine Classical.byContradiction fun n => ne (funext fun i => ?_)
  refine Classical.byContradiction fun off => n ?_
  obtain ⟨p, -, f⟩ := front_exists (fun j hj => h j (Or.inl hj)) off
  exact ⟨p, f⟩

private theorem flipList_ne {ps : List Int} (ne : ps ≠ []) : flipList ps ≠ cb := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil ps ne
  exact fun e => flipList_eq.mp (congrFun e a) ha

/-! ### How far the past reaches -/

private theorem clean_before (x : Int → Bool) : ∀ (t : Nat) (p : Int),
    (∀ i, i < p → evol x t i = cb i) → ∀ i, i < p - 4 * t → x i = cb i
  | 0, p, h, i, hi => h i (by omega)
  | t + 1, p, h, i, hi =>
    clean_before x t (p - 4) (pre_clean_left _ _ p ((preAll_evol x t).pre _) h) i (by omega)

/-- A finite change of the checkerboard with its front at `p` enters the lock in its past exactly
when that past, at some tick `t` back, is off the checkerboard more than `2 t + 4` cells to the left
of `p`. -/
theorem enters_iff_outruns {y : Int → Bool} {p : Int} (fin : FinPert y) (f : FrontAt y p) :
    Enters y ↔ ∃ (t : Nat) (z : Int → Bool) (i : Int),
      evol z t = y ∧ i < p - (2 * t + 4) ∧ z i ≠ cb i := by
  constructor
  · rintro ⟨_, t, z, L, -, e, l⟩
    generalize hs : (L - p).toNat + t + 3 = s
    obtain ⟨x, h⟩ := past fin (s + t)
    refine ⟨s + t, x, L - 4 * s, h, by omega, ?_⟩
    rw [(front_exact x s L (past_unique fin h e ▸ l)).2]
    cases cb (L - 4 * s) <;> decide
  · rintro ⟨t, z, i, e, far, off⟩
    obtain ⟨q, le, g⟩ :=
      front_exists (clean_before z t p fun i hi => by rw [e]; exact f.2.1 i hi) off
    refine ⟨t, t, z, q, Nat.le_refl _, e, Classical.byContradiction fun un => ?_⟩
    obtain ⟨n, lt, h, -⟩ := unlocked_front z g un t
    have := front_unique (e ▸ h) f
    omega

/-! ### One deadline for both directions -/

/-- If a front that has been unlocked for `T` ticks always has more than `k` cells off the
checkerboard in some fixed window, then every change of at most `k` cells has locked by `T` ticks
back. -/
theorem deadline_of_growth {k T W : Nat} (h : Growth k T W) : Deadline k T := by
  intro ps ne len
  obtain ⟨x, e⟩ := past (finPert_flipList ps) T
  obtain ⟨p, f⟩ := front_of_change (finPert_flipList ps) (flipList_ne ne)
  refine Classical.byContradiction fun n => ?_
  obtain ⟨i, -, -, out, off⟩ := h x (fun L l => n ⟨T, x, L, Nat.le_refl _, e, l⟩) T (Nat.le_refl _)
    p (e ▸ f) ps len
  exact off (by rw [e]; exact flipList_eq.mpr out)

/-- If every change of at most `k` cells has locked by `T` ticks back, then a front that has been
unlocked for `T` ticks or more has more than `k` cells off the checkerboard among its first
`k (3 T + 2) + 2`. Each cell costs at most one screening cone, and the time stays the same. -/
theorem growth_of_deadline {k T : Nat} (h : Deadline k T) : Growth k T (k * (3 * T + 2) + 2) := by
  induction k with
  | zero =>
    intro x _ t _ p f ps len
    obtain ⟨i, l, r, off⟩ := front_off f
    exact ⟨i, l, by omega, by simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp len)], off⟩
  | succ k ih =>
    intro x un t late p f ps len
    have ih := ih (fun qs ne len => h qs ne (by omega)) x un t late p f
    rw [Nat.succ_mul]
    generalize k * (3 * T + 2) = m at ih ⊢
    refine Classical.byContradiction fun none => ?_
    have all : ∀ i, p ≤ i → i < p + m + 3 * T + 4 → evol x t i ≠ cb i → i ∈ ps := fun i l r off =>
      Classical.byContradiction fun out => none ⟨i, l, by omega, out, off⟩
    -- all of `ps` is off the checkerboard in the first window, and nothing else is off in the second
    have here : ∀ i, i ∈ ps → p ≤ i ∧ i < p + m + 2 ∧ evol x t i ≠ cb i := by
      have full : (ps.filter fun i => decide (p ≤ i ∧ i < p + m + 2 ∧ evol x t i ≠ cb i)).length =
          ps.length := by
        refine Classical.byContradiction fun short => ?_
        obtain ⟨i, l, r, out, off⟩ := ih _ (Nat.le_of_lt_succ
          (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_ne (List.length_filter_le _ ps) short) len))
        exact out (List.mem_filter.mpr ⟨all i l (by omega) off, by simp [off]; omega⟩)
      intro i hi
      simpa using List.length_filter_eq_length_iff.mp full i hi
    obtain ⟨i, l, r, -, off⟩ := ih [] (by simp)
    obtain ⟨s, z, L, le, e, lock⟩ := h ps (List.ne_nil_of_mem (all i l (by omega) off)) len
    have right : ∀ i, p + m + 1 < i → evol z s i = cb i := fun i hi => by
      rw [e, flipList_eq]; intro m; have := here i m; omega
    have place := lock_pos_le_of_cb_right s z _ L right lock
    have back : evol (evol x (t - s)) s = evol x t := by rw [← evol_add, show t - s + s = t by omega]
    refine un _ (lock_run x (t - s) L (evol_lock_of_screened_cluster s _ z (p + m + 1) L (by omega)
      (fun i hi => ?_) (fun i hi hi' => ?_) (fun i hi _ => right i hi) lock))
    · rw [back, e]
      by_cases mem : i ∈ ps
      · have := (here i mem).2.2
        rw [flipList, ite_eq_left mem]
        revert this; cases evol x t i <;> cases cb i <;> simp
      · rw [flipList_eq.mpr mem]
        by_cases lt : i < p
        · exact f.2.1 i lt
        · exact Classical.byContradiction fun off => mem (all i (by omega) (by omega) off)
    · rw [back]
      refine Classical.byContradiction fun off => ?_
      have := here i (all i (by omega) (by omega) off)
      omega

/-! ### One deadline for all changes of at most `k` cells -/

private theorem entersBy_shift {T : Nat} {y : Int → Bool} {d : Int} (ev : d % 2 = 0)
    (h : EntersBy T y) : EntersBy T (shiftCfg d y) := by
  obtain ⟨t, z, L, le, e, l⟩ := h
  exact ⟨t, shiftCfg d z, L - d, le, by funext i; rw [evol_shift, e]; rfl, lock_shift ev l⟩

private theorem entersBy_mono {S T : Nat} {y : Int → Bool} (le : S ≤ T) (h : EntersBy S y) :
    EntersBy T y := by
  obtain ⟨t, z, L, lt, h⟩ := h
  exact ⟨t, z, L, Nat.le_trans lt le, h⟩

/-- Rows that agree outside `W` cells are finitely many, so one time serves all that enter. -/
private theorem bounded : ∀ (W : Nat) (b : Int → Bool), ∃ M, ∀ y : Int → Bool,
    (∀ i, i < 0 ∨ (W : Int) ≤ i → y i = b i) → Enters y → EntersBy M y
  | 0, b => by
    by_cases h : Enters b
    · obtain ⟨M, m⟩ := h
      refine ⟨M, fun y e _ => ?_⟩
      rwa [show y = b from funext fun i => e i (by omega)]
    · refine ⟨0, fun y e r => absurd ?_ h⟩
      rwa [show y = b from funext fun i => e i (by omega)] at r
  | W + 1, b => by
    obtain ⟨M, m⟩ := bounded W fun i => if i = W then false else b i
    obtain ⟨N, n⟩ := bounded W fun i => if i = W then true else b i
    refine ⟨max M N, fun y e r => ?_⟩
    have fits : ∀ v, y W = v → ∀ i, i < 0 ∨ (W : Int) ≤ i → y i = if i = W then v else b i := by
      intro v hv i hi
      by_cases at_W : i = W
      · rw [ite_eq_left at_W, at_W, hv]
      · rw [ite_eq_right at_W, e i (by omega)]
    cases v : y W
    · exact entersBy_mono (Nat.le_max_left _ _) (m y (fits _ v) r)
    · exact entersBy_mono (Nat.le_max_right _ _) (n y (fits _ v) r)

/-- If every change of at most `k` cells enters the lock, one deadline serves them all. -/
theorem exists_deadline {k : Nat}
    (h : ∀ ps : List Int, ps ≠ [] → ps.length ≤ k → Enters (flipList ps)) : ∃ T, Deadline k T := by
  induction k with
  | zero => exact ⟨0, fun ps ne len => absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp len)) ne⟩
  | succ k ih =>
    obtain ⟨T, d⟩ := ih fun ps ne len => h ps ne (by omega)
    have g := growth_of_deadline d
    generalize k * (3 * T + 2) + 2 = W at g
    obtain ⟨M, m⟩ := bounded W cb
    refine ⟨max T M, fun ps ne len => ?_⟩
    obtain ⟨x, e⟩ := past (finPert_flipList ps) (max T M)
    obtain ⟨p, f⟩ := front_of_change (finPert_flipList ps) (flipList_ne ne)
    refine Classical.byContradiction fun n => n ?_
    -- more than `k` of the changed cells lie in one window, so all of them do
    have near : ∀ a, a ∈ ps → p ≤ a ∧ a < p + W := by
      intro a ha
      refine Classical.byContradiction fun far => ?_
      obtain ⟨i, l, r, out, off⟩ := g x (fun L l => n ⟨_, x, L, Nat.le_refl _, e, l⟩) _
        (Nat.le_max_left _ _) p (e ▸ f) (ps.erase a) (by rw [List.length_erase_of_mem ha]; omega)
      rw [e] at off
      have mem : i ∈ ps := Classical.byContradiction fun m => off (flipList_eq.mpr m)
      have other : i ≠ a := fun e => far (e ▸ ⟨l, r⟩)
      exact out ((List.mem_erase_of_ne other).mpr mem)
    have ev := f.1
    obtain ⟨R, r⟩ := h ps ne len
    have := entersBy_shift (d := -p) (by omega) (m (shiftCfg p (flipList ps)) (fun i hi => by
      rw [shiftCfg, flipList_eq.mpr (fun m => by have := near _ m; omega), Int.add_comm,
        cb_even_add p ev]) ⟨R, entersBy_shift ev r⟩)
    rw [show shiftCfg (-p) (shiftCfg p (flipList ps)) = flipList ps from
      funext fun i => congrArg (flipList ps) (show i + -p + p = i by omega)] at this
    exact entersBy_mono (Nat.le_max_right _ _) this

/-- The open question, run forward. Every finite change of the checkerboard enters the lock if and
only if for every `k` there are a time and a window such that a front that has been unlocked for that
time has more than `k` cells off the checkerboard in that window, whatever stands to the right. -/
theorem all_enter_iff : (∀ y, FinPert y → y ≠ cb → Enters y) ↔ ∀ k, ∃ T W, Growth k T W := by
  constructor
  · intro h k
    obtain ⟨T, d⟩ := exists_deadline (k := k) fun ps ne _ =>
      h _ (finPert_flipList ps) (flipList_ne ne)
    exact ⟨T, _, growth_of_deadline d⟩
  · intro h y fin ne
    obtain ⟨ps, rfl⟩ := exists_flipList fin
    obtain ⟨T, W, g⟩ := h ps.length
    refine ⟨T, deadline_of_growth g ps ?_ (Nat.le_refl _)⟩
    rintro rfl
    exact ne (funext fun i => flipList_eq.mpr (by simp))

/-! ### Two cells, nineteen ticks -/

/-- Every change of one or two cells has locked by 19 ticks back. -/
theorem deadline_two : Deadline 2 19 := by
  have one : ∀ a : Int, EntersBy 19 (flip1 a) := by
    intro a
    have e := evol_iterPred (flip1 a) a (fun i hi => by simp [flip1, show i ≠ a by omega]) 11
    by_cases ev : a % 2 = 0
    · exact ⟨11, _, _, by omega, e, single_cell_even_lock a ev 11 (by omega) _ e⟩
    · exact ⟨11, _, _, by omega, e, single_cell_odd_lock a (by omega) 11 (by omega) _ e⟩
  have two : ∀ a b : Int, a < b → EntersBy 19 (flip2 a b) := by
    intro a b lt
    obtain ⟨z, L, e, l⟩ := two_cell_perturbation_enters_lock a b lt
    exact ⟨19, z, L, Nat.le_refl _, e, l⟩
  intro ps ne len
  match ps, ne, len with
  | [a], _, _ =>
    rw [show flipList [a] = flip1 a by funext i; simp [flipList, flip1]]
    exact one a
  | [a, b], _, _ =>
    obtain lt | rfl | lt := Int.lt_trichotomy a b
    · rw [show flipList [a, b] = flip2 a b by funext i; simp [flipList, flip2]]
      exact two a b lt
    · rw [show flipList [a, a] = flip1 a by funext i; simp [flipList, flip1]]
      exact one a
    · rw [show flipList [a, b] = flip2 b a by funext i; simp [flipList, flip2, or_comm]]
      exact two b a lt

/-- Nineteen is the least deadline for two cells: the cells 1 and 13 have not locked 18 ticks
back. -/
theorem not_deadline_two : ¬ Deadline 2 18 := by
  intro h
  obtain ⟨t, z, L, le, e, l⟩ := h [1, 13] (by simp) (by simp)
  rw [show flipList [1, 13] = flip2 1 13 by funext i; simp [flipList, flip2]] at e
  have fin : FinPert (flip2 1 13) := ⟨1, 13, fun i hi => by
    simp [flip2, show ¬ (i = 1 ∨ i = 13) by omega]⟩
  obtain ⟨x, h⟩ := past fin 18
  have back := past_unique fin (s := 18 - t) (by rwa [show 18 - t + t = 18 by omega]) e
  exact two_cell_not_locked_at_18 x h ⟨_, lock_run x (18 - t) L (back ▸ l)⟩

/-- Growth without following the front. If `T` and `W` serve `k`, a front that starts unlocked at `p`
has, at every tick `t` from `T` on, more than `k` cells off the checkerboard among the first
`2 t + 4 + W` from `p`. -/
theorem growth_in_place {k T W : Nat} (h : Growth k T W) {x : Int → Bool} {p : Int}
    (f : FrontAt x p) (un : ¬ Lock x p) {t : Nat} (late : T ≤ t) (ps : List Int)
    (len : ps.length ≤ k) :
    ∃ i, p ≤ i ∧ i < p + 2 * t + 4 + W ∧ i ∉ ps ∧ evol x t i ≠ cb i := by
  obtain ⟨n, le, g, -⟩ := unlocked_front x f un t
  obtain ⟨i, l, r, out, off⟩ :=
    h x (fun L l => un (front_unique f (front_of_lock l) ▸ l)) t late _ g ps len
  exact ⟨i, by omega, by omega, out, off⟩

/-- From tick 19 on, a front that starts unlocked at `p` has at least three cells off the
checkerboard among the first `2 t + 124` from `p`. -/
theorem three_off {x : Int → Bool} {p : Int} (f : FrontAt x p) (un : ¬ Lock x p) {t : Nat}
    (late : 19 ≤ t) : ∃ a b c : Int, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ i, i ∈ [a, b, c] → p ≤ i ∧ i < p + 2 * t + 124 ∧ evol x t i ≠ cb i := by
  have next := growth_in_place (growth_of_deadline deadline_two) f un late
  obtain ⟨a, la, ra, -, oa⟩ := next [] (by simp)
  obtain ⟨b, lb, rb, nb, ob⟩ := next [a] (by simp)
  obtain ⟨c, lc, rc, nc, oc⟩ := next [a, b] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at nb nc
  refine ⟨a, b, c, fun e => nb e.symm, fun e => nc.1 e.symm, fun e => nc.2 e.symm, ?_⟩
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  obtain rfl | rfl | rfl := hi
  · exact ⟨la, by omega, oa⟩
  · exact ⟨lb, by omega, ob⟩
  · exact ⟨lc, by omega, oc⟩

/-! ### Rows that return -/

/-- A finite change of the checkerboard whose past enters the lock never returns to a translate of
itself: the lock asks for four cells a tick, and the right end makes one. That a locked row falls
behind its right end is also `Rule30TwoColumnNotRegular.lock_lags`. -/
theorem not_translate_of_enters {y : Int → Bool} (fin : FinPert y) (ne : y ≠ cb) (h : Enters y)
    {t : Nat} (pos : 0 < t) (d : Int) : ¬ ∀ i, evol y t (i + d) = y i := by
  intro g
  obtain ⟨_, s, z, L, -, e, l⟩ := h
  obtain ⟨A, B, out⟩ := fin
  have right : ∀ i, B < i → y i = cb i := fun i hi => out i (Or.inr hi)
  have ev : d % 2 = 0 := by
    have a := g (B + t + d.natAbs + 1)
    rw [evol_clean_right y B right t _ (by omega), right _ (by omega)] at a
    unfold cb at a
    have := decide_eq_decide.mp a
    omega
  have moved : evol z t = shiftCfg (-d) z := by
    have y_moved : evol y t = shiftCfg (-d) y := funext fun i => by
      rw [shiftCfg, ← g, show i + -d + d = i by omega]
    have later : evol (evol z t) s = evol y t := by rw [← evol_add, Nat.add_comm, evol_add, e]
    refine evol_unique_of_cb_right s _ _ (B + t) ?_ fun i hi => by
      rw [later, evol_clean_right y B right t i hi]
    rw [later, y_moved]
    funext i
    rw [evol_shift, e]; rfl
  have four : d = 4 * t := by
    have late : Lock (evol z t) (L - -d) := by rw [moved]; exact lock_shift (by omega) l
    have := front_unique (front_of_lock (lock_run z t _ late)) (front_of_lock l)
    omega
  have back : ∀ n : Nat, ∀ i, B - 3 * n < i → y i = cb i := by
    intro n
    induction n with
    | zero => intro i hi; exact right i (by omega)
    | succ n ih =>
      intro i hi
      rw [← g i, evol_clean_right y _ ih t _ (by omega), Int.add_comm, cb_even_add d ev]
  exact ne (funext fun i => back ((B - i).toNat + 1) i (by omega))

/-- If every finite change of the checkerboard enters the lock, then no row `y ≠ cb` that is the
checkerboard far to the left, and far to the right in equal or in opposite phase, ever returns to a
translate of itself. -/
theorem no_return (entry : ∀ y, FinPert y → y ≠ cb → Enters y) {y : Int → Bool} {a b : Int}
    (left : ∀ i, i < a → y i = cb i)
    (right : (∀ i, b < i → y i = cb i) ∨ ∀ i, b < i → y i = !cb i) (ne : y ≠ cb)
    {t : Nat} (pos : 0 < t) (d : Int) : ¬ ∀ i, evol y t (i + d) = y i := by
  intro g
  obtain same | opposite := right
  · have fin : FinPert y := ⟨a, b, fun i hi => hi.elim (left i) (same i)⟩
    exact not_translate_of_enters fin ne (entry y fin ne) pos d g
  -- two copies an odd distance apart are a finite change, and it returns when `y` does
  obtain ⟨D, odd, pos', far⟩ : ∃ D : Int, D % 2 = 1 ∧ 0 < D ∧ b + 2 * t + 2 * d.natAbs + 2 < a + D :=
    ⟨2 * ((b - a).toNat + t + d.natAbs + 2) + 1, by omega, by omega, by omega⟩
  have flip : ∀ i, cb (i - D) = !cb i := fun i => by
    rw [show i - D = (-D - 1) + (i + 1) by omega, cb_even_add _ (by omega), cb_add_one]
  generalize hw : (fun i => if i < a + D then y i else y (i - D)) = w
  have near : ∀ i, i < a + D → w i = y i := fun i hi => by simp [← hw, hi]
  have beyond : ∀ i, b < i → w i = shiftCfg (-D) y i := by
    intro i hi
    rw [shiftCfg, show i + -D = i - D by omega]
    by_cases lt : i < a + D
    · rw [near i lt, opposite i hi, left (i - D) (by omega), flip]
    · simp [← hw, lt]
  have fin : FinPert w := ⟨a, b + D, fun i hi => by
    obtain lt | gt := hi
    · rw [near i (by omega), left i lt]
    · rw [beyond i (by omega), shiftCfg, show i + -D = i - D by omega, opposite _ (by omega), flip,
        Bool.not_not]⟩
  have wne : w ≠ cb := fun e => by
    have := congrFun e (b + 1)
    rw [near _ (by omega), opposite _ (by omega)] at this
    revert this; cases cb (b + 1) <;> decide
  refine not_translate_of_enters fin wne (entry w fin wne) pos d fun i => ?_
  by_cases lt : i ≤ b + t + d.natAbs
  · rw [evol_local (x := y) (a := i + d - t) (b := i + d + t) (fun j _ _ => near j (by omega)) t _
      (by omega) (by omega), g, near i (by omega)]
  · rw [evol_local (x := shiftCfg (-D) y) (a := i + d - t) (b := i + d + t)
      (fun j _ _ => beyond j (by omega)) t _ (by omega) (by omega), evol_shift,
      show i + d + -D = i + -D + d by omega, g, beyond i (by omega)]
    rfl

end Ruliology.CellularAutomata.Rule30CheckerboardLockEntry
