module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

/-!
# Checkerboard windows at the black-density endpoint

During a black run, the western triangle reads the even checkerboard and the
eastern nine-black shield supplies two more sites every nine ticks. On any
finite observation interval this costs at most `west + 9 * pairs` exceptional
dates per black run, in addition to the white dates themselves.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30CheckerboardDensity

open Rule30Realization (evol)
open Rule30CenterRuns (ev)

/-- The checkerboard phase black at column `i`, on the interval
`[i - west, i + 2 * pairs]` at time `t`. -/
def CheckerAt (x : Int → Bool) (i : Int) (west pairs t : Nat) : Prop :=
  (∀ k ≤ west, evol x t (i - (k : Int)) = ev k) ∧
  (∀ k ≤ 2 * pairs, evol x t (i + (k : Int)) = ev k)

/-- The initial `9 * pairs` black ticks prepare the east and the final
`west + 1` black ticks determine the west at their first date. -/
theorem checker_of_black_block (x : Int → Bool) (i : Int) (west pairs a : Nat)
    (black : ∀ j ≤ 9 * pairs + west, evol x (a + j) i = true) :
    CheckerAt x i west pairs (a + 9 * pairs) := by
  constructor
  · intro k hk
    exact Rule30CenterRuns.black_triangle_evol x i a (9 * pairs + west + 1)
      (fun j hj => black j (by omega)) k _ (by omega) (by omega)
  · intro k hk
    by_cases hz : k = 0
    · subst k
      simpa [ev] using black (9 * pairs) (by omega)
    let j := (k + 1) / 2
    have pair := Rule30FiniteBlackRuns.black_shield x i pairs a
      (fun v hv => black v (by omega)) j (by dsimp [j]; omega) (by dsimp [j]; omega)
    by_cases even : k % 2 = 0
    · have eq : i + (k : Int) = i + 2 * (j : Int) := by dsimp [j]; omega
      simpa [ev, even, eq] using pair.2
    · have eq : i + (k : Int) = i + 2 * (j : Int) - 1 := by dsimp [j]; omega
      simpa [ev, even, eq] using pair.1

/-- Count dates satisfying `p` on the half-open interval `[a, a+n)`. -/
noncomputable def tally (p : Nat → Prop) (a n : Nat) : Nat := by
  classical exact ((List.range' a n).filter (fun t => decide (p t))).length

private theorem tally_split (p : Nat → Prop) (a n m : Nat) :
    tally p a (n + m) = tally p a n + tally p (a + n) m := by
  classical
  unfold tally
  rw [← List.range'_append_1, List.filter_append, List.length_append]

private theorem tally_zero (p : Nat → Prop) (a : Nat) : tally p a 0 = 0 := by
  simp [tally]

open scoped Classical in
private theorem tally_step (p : Nat → Prop) (a n : Nat) :
    tally p a (n+1) = tally p a n + (if p (a+n) then 1 else 0) := by
  classical
  rw [tally_split]
  by_cases h : p (a+n) <;> simp [tally, List.range', h]

private theorem tally_le (p q : Nat → Prop) (a n : Nat)
    (h : ∀ t, a ≤ t → t < a+n → p t → q t) : tally p a n ≤ tally q a n := by
  classical
  induction n with
  | zero => simp [tally_zero]
  | succ n ih =>
    rw [tally_step, tally_step]
    have prev := ih (fun t ht he => h t ht (by omega))
    have last := h (a+n) (by omega) (by omega)
    by_cases hp : p (a+n) <;> by_cases hq : q (a+n) <;> simp [hp,hq] <;> first | omega | exact (hq (last hp)).elim

private theorem tally_or_le (p q : Nat → Prop) (a n : Nat) :
    tally (fun t => p t ∨ q t) a n ≤ tally p a n + tally q a n := by
  classical
  induction n with
  | zero => simp [tally_zero]
  | succ n ih =>
    simp only [tally_step]
    by_cases hp : p (a+n) <;> by_cases hq : q (a+n) <;> simp [hp,hq] <;> omega

private theorem tally_partition (p : Nat → Prop) (a n : Nat) :
    tally p a n + tally (fun t => ¬p t) a n = n := by
  classical
  induction n with
  | zero => simp [tally_zero]
  | succ n ih =>
    simp only [tally_step]
    by_cases hp : p (a+n) <;> simp [hp] <;> omega

private theorem tally_shift (p : Nat → Prop) (a n k : Nat) :
    tally (fun t => p (t+k)) a n = tally p (a+k) n := by
  classical
  induction n with
  | zero => simp [tally_zero]
  | succ n ih => simp only [tally_step, ih, show a+n+k = a+k+n by omega]

/-- Moving qualifying dates `k` steps forward within the interval is injective. -/
private theorem tally_move (p q : Nat → Prop) (a n k : Nat)
    (h : ∀ t, a ≤ t → t < a+n → p t → t+k < a+n ∧ q (t+k)) :
    tally p a n ≤ tally q a n := by
  let bounded := fun t => t < a+n ∧ q t
  have move := tally_le p (fun t => bounded (t+k)) a n h
  rw [tally_shift] at move
  have tail : tally bounded (a+n) k = 0 := by
    classical
    unfold tally
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    have := (List.mem_range'_1.mp ht).1
    simp [bounded, Nat.not_lt_of_ge this]
  have append := tally_split bounded a n k
  have prepend := tally_split bounded a k n
  rw [Nat.add_comm k n] at prepend
  have final := tally_le bounded q a n (fun _ _ _ hb => hb.2)
  omega

/-- The last black date of a black run in the interval ending just before `stop`.
A run reaching the right endpoint is counted. -/
def BlackEnd (c : Nat → Bool) (stop t : Nat) : Prop :=
  t < stop ∧ c t = true ∧ (t+1 = stop ∨ c (t+1) = false)

private def Block (c : Nat → Bool) (stop d t : Nat) : Prop :=
  t+d < stop ∧ ∀ j ≤ d, c (t+j) = true

private theorem block_loss (c : Nat → Bool) (a n d : Nat) :
    tally (Block c (a+n) d) a n ≤ tally (Block c (a+n) (d+1)) a n +
      tally (BlackEnd c (a+n)) a n := by
  let lost := fun t => Block c (a+n) d t ∧ ¬Block c (a+n) (d+1) t
  have cover := tally_le (Block c (a+n) d) (fun t => Block c (a+n) (d+1) t ∨ lost t)
    a n (fun t _ _ h => by by_cases next : Block c (a+n) (d+1) t <;> simp [lost, next, h])
  have union := tally_or_le (Block c (a+n) (d+1)) lost a n
  have move := tally_move lost (BlackEnd c (a+n)) a n d (by
    intro t _ _ h
    obtain ⟨⟨he, black⟩, fail⟩ := h
    refine ⟨he, he, black d (by omega), ?_⟩
    by_cases edge : t+d+1 = a+n
    · exact Or.inl edge
    right
    cases hv : c (t+d+1) with
    | false => rfl
    | true =>
      exfalso
      apply fail
      refine ⟨by omega, fun j hj => ?_⟩
      by_cases last : j = d+1
      · simpa [last, Nat.add_assoc] using hv
      · exact black j (by omega))
  omega

private theorem black_le_blocks (c : Nat → Bool) (a n d : Nat) :
    tally (fun t => c t = true) a n ≤ tally (Block c (a+n) d) a n +
      d * tally (BlackEnd c (a+n)) a n := by
  induction d with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero]
    exact tally_le _ _ a n (fun t _ ht h => ⟨by omega, by simpa using h⟩)
  | succ d ih =>
    have step := block_loss c a n d
    rw [Nat.succ_mul]
    omega

/-- Each white date costs one exceptional date. Each maximal black run meeting
the interval costs at most `9 * pairs + west` further dates for the whole window. -/
theorem checker_window_run_bound (x : Int → Bool) (i : Int) (west pairs a n : Nat) :
    tally (fun t => ¬CheckerAt x i west pairs t) a n ≤
      tally (fun t => evol x t i = false) a n +
      (9 * pairs + west) * tally (BlackEnd (fun t => evol x t i) (a+n)) a n := by
  let c := fun t => evol x t i
  let d := 9 * pairs + west
  have cost := black_le_blocks c a n d
  have move := tally_move (Block c (a+n) d) (CheckerAt x i west pairs) a n (9*pairs) (by
    intro t _ _ h
    exact ⟨by dsimp [d] at h; have := h.1; omega, checker_of_black_block x i west pairs t h.2⟩)
  have spatial := tally_partition (CheckerAt x i west pairs) a n
  have time := tally_partition (fun t => c t = true) a n
  have eq : (fun t => ¬c t = true) = (fun t => evol x t i = false) := by
    funext t
    simp [c]
  rw [eq] at time
  change _ ≤ _ + d * tally (BlackEnd c (a+n)) a n
  omega

private theorem tally_same {p q : Nat → Prop} {a n : Nat}
    (h : ∀ t, a ≤ t → t < a+n → (p t ↔ q t)) : tally p a n = tally q a n :=
  Nat.le_antisymm (tally_le _ _ _ _ (fun t h₁ h₂ => (h t h₁ h₂).mp))
    (tally_le _ _ _ _ (fun t h₁ h₂ => (h t h₁ h₂).mpr))

private theorem tally_parts (p q : Nat → Prop) (a n : Nat) :
    tally (fun t => p t ∧ q t) a n + tally (fun t => p t ∧ ¬q t) a n = tally p a n := by
  classical
  induction n with
  | zero => simp [tally_zero]
  | succ n ih =>
    simp only [tally_step]
    by_cases hp : p (a+n) <;> by_cases hq : q (a+n) <;> simp [hp,hq] <;> omega

/-- Count black runs by downward transitions plus the final bit. -/
private theorem ends_by_down (f : Nat → Bool) (a n : Nat) :
    tally (BlackEnd f (a+(n+1))) a (n+1) =
      tally (fun t => f t = true ∧ f (t+1) = false) a n + (f (a+n)).toNat := by
  rw [tally_step]
  have same : tally (BlackEnd f (a+(n+1))) a n =
      tally (fun t => f t = true ∧ f (t+1) = false) a n := by
    apply tally_same
    intro t _ ht
    simp [BlackEnd, show t < a+(n+1) by omega, show t+1 ≠ a+(n+1) by omega]
  rw [same]
  cases h : f (a+n) <;> simp [BlackEnd, Nat.add_assoc, h]

/-- Equivalently, count upward transitions plus the initial bit. -/
private theorem ends_by_up (f : Nat → Bool) (a n : Nat) :
    tally (BlackEnd f (a+(n+1))) a (n+1) =
      tally (fun t => f t = false ∧ f (t+1) = true) a n + (f a).toNat := by
  rw [ends_by_down]
  induction n with
  | zero => simp [tally_zero]
  | succ n ih =>
    simp only [tally_step]
    cases h₀ : f (a+n) <;> cases h₁ : f (a+n+1) <;>
      simp [h₀, h₁, Bool.toNat] at * <;> omega

/-- If every drop of `f` requires a marked next tick, each black run can
be charged to a mark except the one reaching the right endpoint. -/
private theorem runs_le_next (f : Nat → Bool) (mark : Nat → Prop)
    (h : ∀ t, f t = true → f (t+1) = false → mark (t+1)) (a n : Nat) :
    tally (BlackEnd f (a+n)) a n ≤ tally mark a n + 1 := by
  cases n with
  | zero => simp [tally_zero]
  | succ n =>
    rw [ends_by_down]
    have drops := tally_le (fun t => f t = true ∧ f (t+1) = false) (fun t => mark (t+1))
      a n (fun t _ _ p => h t p.1 p.2)
    rw [tally_shift] at drops
    have parts := tally_split mark a 1 n
    rw [Nat.add_comm 1 n] at parts
    cases f (a+n) <;> simp [Bool.toNat] <;> omega

private theorem runs_le_prev (f : Nat → Bool) (mark : Nat → Prop)
    (h : ∀ t, f t = false → f (t+1) = true → mark t) (a n : Nat) :
    tally (BlackEnd f (a+n)) a n ≤ tally mark a n + 1 := by
  cases n with
  | zero => simp [tally_zero]
  | succ n =>
    rw [ends_by_up]
    have rises := tally_le (fun t => f t = false ∧ f (t+1) = true) mark
      a n (fun t _ _ p => h t p.1 p.2)
    have parts := tally_split mark a n 1
    cases f a <;> simp [Bool.toNat] <;> omega

theorem checker_window_white_bound (x : Int → Bool) (i : Int) (west pairs a n : Nat) :
    tally (fun t => ¬CheckerAt x i west pairs t) a n ≤
      (9 * pairs + west + 1) * tally (fun t => evol x t i = false) a n + (9 * pairs + west) := by
  let c := fun t => evol x t i
  have runs := runs_le_next c (fun t => c t = false) (fun _ _ h => h) a n
  have bound := checker_window_run_bound x i west pairs a n
  have scale := Nat.mul_le_mul_left (9 * pairs + west) runs
  simp only [Nat.mul_add, Nat.mul_one] at scale
  rw [Nat.add_one_mul]
  dsimp [c] at scale
  omega

/-! ## The white-density endpoint -/

/-- The window `[i-r, i+1+r]` is all white (`phase = false`) or is the
checkerboard with a white center and black right neighbor (`phase = true`). -/
def WhitePattern (x : Int → Bool) (i : Int) (r t : Nat) (phase : Bool) : Prop :=
  ∀ k ≤ r, evol x t (i - (k : Int)) = (phase && !ev k) ∧
    evol x t (i + 1 + (k : Int)) = (phase && ev k)

private theorem update (x : Int → Bool) (t : Nat) (i : Int) :
    evol x (t+1) i =
      Rule30Jen.rule (evol x t (i-1)) (evol x t i) (evol x t (i+1)) := rfl

/-- Two adjacent columns that are both white now and one tick later
force their two outside neighbors white now. -/
private theorem zero_pair (x : Int → Bool) (i : Int) (t : Nat)
    (hl : evol x t i = false) (hr : evol x t (i+1) = false)
    (hl' : evol x (t+1) i = false) (hr' : evol x (t+1) (i+1) = false) :
    evol x t (i-1) = false ∧ evol x t (i+2) = false := by
  rw [update, hl, hr] at hl'
  rw [update, show i+1-1=i by omega, show i+1+1=i+2 by omega, hl, hr] at hr'
  simpa [Rule30Jen.rule] using And.intro hl' hr'

theorem vacuum_of_zero_pair_run (x : Int → Bool) (r : Nat) (i : Int) (t : Nat)
    (run : ∀ j ≤ r, evol x (t+j) i = false ∧ evol x (t+j) (i+1) = false) :
    WhitePattern x i r t false := by
  induction r generalizing i with
  | zero =>
    intro k hk
    have := run 0 (by omega)
    simp_all
  | succ r ih =>
    have outer (j : Nat) (hj : j ≤ r) := zero_pair x i (t+j)
      (run j (by omega)).1 (run j (by omega)).2
      ((run (j+1) (by omega)).1) ((run (j+1) (by omega)).2)
    have left := ih (i-1) (fun j hj => ⟨(outer j hj).1, by
      simpa using (run j (by omega)).1⟩)
    have right := ih (i+1) (fun j hj => ⟨(run j (by omega)).2, by
      simpa [show i+1+1=i+2 by omega] using (outer j hj).2⟩)
    intro k hk
    cases k with
    | zero => simpa using run 0 (by omega)
    | succ k =>
      have hl := (left k (by omega)).1
      have hr := (right k (by omega)).2
      simpa [show i - ((k : Int)+1) = i-1-k by omega,
        show i+1+((k : Int)+1) = i+1+1+k by omega] using And.intro hl hr

private theorem white_checker_of_right (x : Int → Bool) (i : Int) (r t : Nat)
    (h : CheckerAt x (i+1) (r+1) ((r+1)/2) t) :
    WhitePattern x i r t true := by
  intro k hk
  have left := h.1 (k+1) (by omega)
  have right := h.2 k (by omega)
  simpa [show i+1-((k : Int)+1) = i-k by omega, Rule30CenterRuns.ev_succ]
    using And.intro left right

/-- While `i` is white, the right neighbor can only increase. -/
private theorem neighbor_stays_black (x : Int → Bool) (i : Int) (t : Nat)
    (hc : evol x t i = false) (hr : evol x t (i+1) = true) :
    evol x (t+1) (i+1) = true := by
  rw [update, show i+1-1=i by omega, hc, hr]
  rfl

private theorem exceptions_on_runs (f : Nat → Bool) (good : Nat → Prop) (a n d lag : Nat)
    (hlag : lag ≤ d) (force : ∀ t, (∀ j ≤ d, f (t+j) = true) → good (t+lag)) :
    tally (fun t => f t = true ∧ ¬good t) a n ≤ d * tally (BlackEnd f (a+n)) a n := by
  have b := black_le_blocks f a n d
  have mv := tally_move (Block f (a+n) d) (fun t => f t = true ∧ good t) a n lag (by
    intro t _ _ h
    exact ⟨by have := h.1; omega, h.2 lag hlag, force t h.2⟩)
  have parts := tally_parts (fun t => f t = true) good a n
  omega

/-- Exceptional dates for the two possible white-centered patterns. The
constant is linear in radius and uniform over all evolutions and intervals. -/
theorem white_window_black_bound (x : Int → Bool) (i : Int) (r a n : Nat) :
    tally (fun t => ¬∃ phase, WhitePattern x i r t phase) a n ≤
      tally (fun t => evol x t i = true) a n +
      (r + (9 * ((r+1)/2) + (r+1))) * (tally (fun t => evol x t i = true) a n + 1) := by
  let c := fun t => evol x t i
  let e := fun t => evol x t (i+1)
  let zero := fun t => !c t && !e t
  let stripe := fun t => !c t && e t
  let good := fun t => ∃ phase, WhitePattern x i r t phase
  let mark := fun t => c t = true
  let past := 9 * ((r+1)/2)
  let d := past + (r+1)
  have zr := runs_le_prev zero mark (by
    intro t h₀ h₁
    apply Classical.byContradiction
    intro hc
    have cw : c t = false := by simpa [mark] using hc
    have eb : e t = true := by simpa [zero,cw] using h₀
    have next : e (t+1) = true := neighbor_stays_black x i t cw eb
    simp [zero,next] at h₁) a n
  have sr := runs_le_next stripe mark (by
    intro t h₀ h₁
    have p : c t = false ∧ e t = true := by simpa [stripe] using h₀
    have next : e (t+1) = true := neighbor_stays_black x i t p.1 p.2
    simpa [stripe, next, mark] using h₁) a n
  have ze := exceptions_on_runs zero good a n r 0 (by omega) (by
    intro t h
    exact ⟨false, vacuum_of_zero_pair_run x r i t (fun j hj => by
      simpa [zero,c,e] using h j hj)⟩)
  have se := exceptions_on_runs stripe good a n d past (by dsimp [d]; omega) (by
    intro t h
    apply Exists.intro true
    apply white_checker_of_right
    apply checker_of_black_block
    intro j hj
    have v := h j hj
    have p : c (t+j) = false ∧ e (t+j) = true := by simpa [stripe] using v
    exact p.2)
  let failZ := fun t => zero t = true ∧ ¬good t
  let failS := fun t => stripe t = true ∧ ¬good t
  have cover := tally_le (fun t => ¬good t) (fun t => mark t ∨ (failZ t ∨ failS t))
    a n (by
      intro t _ _ ht
      cases hc : c t <;> cases he : e t <;> simp [mark,failZ,failS,zero,stripe,hc,he,ht])
  have u₁ := tally_or_le mark (fun t => failZ t ∨ failS t) a n
  have u₂ := tally_or_le failZ failS a n
  have m₁ := Nat.mul_le_mul_left r zr
  have m₂ := Nat.mul_le_mul_left d sr
  change tally (fun t => ¬good t) a n ≤ tally mark a n + (r+d) * (tally mark a n + 1)
  change tally failZ a n ≤ _ at ze
  change tally failS a n ≤ _ at se
  rw [Nat.add_mul]
  omega

/-- The right neighbor selects the phase even at radius zero. -/
theorem white_phase_iff (x : Int → Bool) (i : Int) (r t : Nat) :
    (∃ phase, WhitePattern x i r t phase) ↔ WhitePattern x i r t (evol x t (i+1)) := by
  constructor
  · rintro ⟨phase,h⟩
    have eq : evol x t (i+1) = phase := by simpa [ev] using (h 0 (by omega)).2
    rwa [eq]
  · exact fun h => ⟨_,h⟩

/-- Frequency zero along one specified sequence of half-open time intervals.
For growing lengths this is the usual vanishing proportion, in integer form. -/
def SparseAlong (a length : Nat → Nat) (p : Nat → Prop) : Prop :=
  ∀ k, ∃ J, ∀ j ≥ J, k * tally p (a j) (length j) ≤ length j

def Growing (length : Nat → Nat) : Prop :=
  ∀ m, ∃ J, ∀ j ≥ J, m ≤ length j

private theorem sparse_mono {a length : Nat → Nat} {p q : Nat → Prop}
    (h : ∀ t, p t → q t) (s : SparseAlong a length q) : SparseAlong a length p := by
  intro k
  obtain ⟨J,hJ⟩ := s k
  exact ⟨J, fun j hj => Nat.le_trans
    (Nat.mul_le_mul_left k (tally_le _ _ _ _ (fun t _ _ => h t))) (hJ j hj)⟩

private theorem sparse_of_bound {a length : Nat → Nat} {p q : Nat → Prop} (K : Nat)
    (bound : ∀ t n, tally q t n ≤ K * tally p t n + K)
    (grow : Growing length) (s : SparseAlong a length p) : SparseAlong a length q := by
  intro k
  obtain ⟨J,hJ⟩ := s (2*(k*K))
  obtain ⟨H,hH⟩ := grow (2*(k*K))
  refine ⟨max J H, fun j hj => ?_⟩
  have data := hJ j (Nat.le_trans (Nat.le_max_left ..) hj)
  have size := hH j (Nat.le_trans (Nat.le_max_right ..) hj)
  have lim := Nat.mul_le_mul_left k (bound (a j) (length j))
  rw [Nat.mul_add, ← Nat.mul_assoc] at lim
  rw [Nat.mul_assoc 2] at data
  omega

/-- At the density-one endpoint, the whole observed window approaches the
black-centered checkerboard on the same intervals. The converse reads its center. -/
theorem sparse_white_iff_checker (x : Int → Bool) (i : Int) (west pairs : Nat)
    (a length : Nat → Nat) (grow : Growing length) :
    SparseAlong a length (fun t => evol x t i = false) ↔
      SparseAlong a length (fun t => ¬CheckerAt x i west pairs t) := by
  constructor
  · apply sparse_of_bound (9*pairs+west+1) _ grow
    intro t n
    exact Nat.le_trans (checker_window_white_bound x i west pairs t n)
      (Nat.add_le_add_left (by omega) _)
  · apply sparse_mono
    intro t ht pat
    have h := (pat.1 0 (by omega))
    simp [ev,ht] at h

/-- At the density-zero endpoint, the whole window follows the vacuum or the
white-centered checkerboard, selected by its right neighbor. -/
theorem sparse_black_iff_white_patterns (x : Int → Bool) (i : Int) (r : Nat)
    (a length : Nat → Nat) (grow : Growing length) :
    SparseAlong a length (fun t => evol x t i = true) ↔
      SparseAlong a length (fun t => ¬WhitePattern x i r t (evol x t (i+1))) := by
  constructor
  · apply sparse_of_bound (r+(9*((r+1)/2)+(r+1))+1) _ grow
    intro t n
    rw [tally_same (q := fun s => ¬∃ phase, WhitePattern x i r s phase)
      (fun s _ _ => not_congr (white_phase_iff x i r s).symm)]
    have h := white_window_black_bound x i r t n
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [Nat.add_one_mul]
    omega
  · apply sparse_mono
    intro t ht pat
    have h := (pat 0 (by omega)).1
    simp [ev,ht] at h

/-- Connect the interval counter on the single seed to the official prefix counts. -/
theorem singleton_counts (n : Nat) :
    tally (fun t => evol Rule30Realization.seed t 0 = true) 0 n = Rule30Prize.blackCount n ∧
    tally (fun t => evol Rule30Realization.seed t 0 = false) 0 n = Rule30CenterRuns.whiteCount n := by
  classical
  simp [tally, Rule30Realization.evol_seed, ← List.range_eq_range',
    Rule30CenterRuns.whiteCount, Rule30Prize.blackCount, Rule30Prize.center]
  rfl

/-- A drop of the right neighbor requires a black tick at the center.
On any interval rises exceed drops by at most one. -/
theorem right_switch_bound (x : Int → Bool) (i : Int) (a n : Nat) :
    tally (fun t => evol x t (i+1) ≠ evol x (t+1) (i+1)) a n ≤
      2 * tally (fun t => evol x t i = true) a n + 1 := by
  let e := fun t => evol x t (i+1)
  let down := fun t => e t = true ∧ e (t+1) = false
  let up := fun t => e t = false ∧ e (t+1) = true
  have drops := tally_le down (fun t => evol x t i = true) a n (by
    rintro t _ _ ⟨hb,hw⟩
    cases hv : evol x t i with
    | true => rfl
    | false =>
      have stay : e (t+1) = true := neighbor_stays_black x i t hv hb
      simp [stay] at hw)
  have both := (ends_by_down e a n).symm.trans (ends_by_up e a n)
  have cover := tally_le (fun t => e t ≠ e (t+1)) (fun t => down t ∨ up t) a n (by
    intro t _ _ h
    cases ht : e t <;> cases hn : e (t+1) <;> simp [down,up,ht,hn] at *)
  have union := tally_or_le down up a n
  change tally down a n + (e (a+n)).toNat = tally up a n + (e a).toNat at both
  change tally (fun t => e t ≠ e (t+1)) a n ≤ _
  have last : (e (a+n)).toNat ≤ 1 := by cases e (a+n) <;> decide
  omega

private theorem black_checker_even (x : Int → Bool) (i j : Int) (k t : Nat)
    (site : j = i + 2*(k : Int) ∨ j = i - 2*(k : Int))
    (h : CheckerAt x i (2*k) k t) : evol x t j = true := by
  have even : ev (2*k) = true := by simp [ev]
  rcases site with pos | neg
  · simpa [pos,even] using h.2 (2*k) (by omega)
  · simpa [neg,even] using h.1 (2*k) (by omega)

private theorem white_patterns_even (x : Int → Bool) (i j : Int) (k t : Nat)
    (site : j = i + 2*(k : Int) ∨ j = i - 2*(k : Int))
    (phase : Bool) (h : WhitePattern x i (2*k) t phase) : evol x t j = false := by
  rcases site with pos | neg
  · cases k with
    | zero => simpa [pos,ev] using (h 0 (by omega)).1
    | succ k =>
      have odd : ev (2*k+1) = false := by simp [ev]
      have addr : i+1+((2*k+1 : Nat):Int) = j := by omega
      have right := (h (2*k+1) (by omega)).2
      rw [addr, odd] at right
      simpa using right
  · simpa [neg,ev] using (h (2*k) (by omega)).1

/-- At every even spatial translate, the count of either color is bounded by
a linear-in-distance multiple of its count at the original column, uniformly
over time intervals, temporal length, and initial configuration. -/
theorem even_site_color_bound (x : Int → Bool) (i j : Int) (k a n : Nat) (color : Bool)
    (site : j = i + 2*(k : Int) ∨ j = i - 2*(k : Int)) :
    tally (fun t => evol x t j = color) a n ≤
      (13*k+2) * tally (fun t => evol x t i = color) a n + (13*k+1) := by
  cases color with
  | false =>
    have sub := tally_le (fun t => evol x t j = false) (fun t => ¬CheckerAt x i (2*k) k t)
      a n (fun t _ _ hw h => by rw [black_checker_even x i j k t site h] at hw; contradiction)
    have h := checker_window_white_bound x i (2*k) k a n
    have mul := Nat.mul_le_mul_right (tally (fun t => evol x t i = false) a n)
      (show 9*k+2*k+1 ≤ 13*k+2 by omega)
    omega
  | true =>
    have sub := tally_le (fun t => evol x t j = true)
      (fun t => ¬∃ phase, WhitePattern x i (2*k) t phase) a n (by
        rintro t _ _ hb ⟨phase,h⟩
        rw [white_patterns_even x i j k t site phase h] at hb
        contradiction)
    have h := white_window_black_bound x i (2*k) a n
    rw [show 2*k+(9*((2*k+1)/2)+(2*k+1)) = 13*k+1 by omega, Nat.mul_add, Nat.mul_one] at h
    rw [show 13*k+2 = (13*k+1)+1 by omega, Nat.add_one_mul]
    omega

/-- Along the same sequence of growing intervals, either color has density
zero at one site iff it has density zero at any chosen even translate. -/
theorem sparse_even_translate_iff (x : Int → Bool) (i : Int) (k : Nat) (color : Bool)
    (a length : Nat → Nat) (grow : Growing length) :
    SparseAlong a length (fun t => evol x t i = color) ↔
      SparseAlong a length (fun t => evol x t (i+2*(k:Int)) = color) := by
  have transfer (u v : Int) (site : v = u + 2*(k:Int) ∨ v = u - 2*(k:Int)) :=
    sparse_of_bound (a := a) (length := length) (13*k+2)
      (fun t n => Nat.le_trans (even_site_color_bound x u v k t n color site)
        (Nat.add_le_add_left (show 13*k+1 ≤ 13*k+2 by omega) _)) grow
  exact ⟨transfer _ _ (Or.inl rfl), transfer _ _ (Or.inr (by omega))⟩


/-! ## Two-site count comparisons

For each direction and color, a potential on a finite row bounds the
excess at the destination over a multiple of the source count. The local
inequalities quantify over both exterior cells. Arbitrary time intervals
follow by telescoping the potential difference.
-/

open scoped Classical in
private theorem telescope_counts (src dst : Nat → Prop) (potential : Nat → Nat)
    (coef span a n : Nat)
    (cap : ∀ t, potential t ≤ span)
    (step : ∀ t, (if dst t then 1 else 0) + potential (t+1) ≤
      coef * (if src t then 1 else 0) + potential t) :
    tally dst a n ≤ coef * tally src a n + span := by
  have cumulative : ∀ m, tally dst a m + potential (a+m) ≤
      coef * tally src a m + potential a := by
    intro m
    induction m with
    | zero => simp [tally_zero]
    | succ m ih =>
      rw [tally_step, tally_step, Nat.mul_add, Nat.add_succ]
      have h := step (a+m)
      change _ + potential (a+m+1) ≤ _
      omega
  have h := cumulative n
  have bound := cap a
  omega

private theorem classicalColorDecidable (a b : Bool) :
    instDecidableEqBool a b = Classical.propDecidable (a = b) := Subsingleton.elim _ _

private def potential_west_white (a b c : Bool) : Nat :=
  (#[1, 0, 0, 0, 2, 2, 1, 1] : Array Nat).getD
    (a.toNat + 2 * b.toNat + 4 * c.toNat) 0

private theorem potential_west_white_bounded : ∀ a b c : Bool, potential_west_white a b c ≤ 2 := by
  decide +kernel

private theorem potential_west_white_step : ∀ l a b c r : Bool,
    (if a = false then 1 else 0) + potential_west_white
        (Rule30Jen.rule l a b)
        (Rule30Jen.rule a b c)
        (Rule30Jen.rule b c r) ≤
      2 * (if c = false then 1 else 0) + potential_west_white a b c := by
  decide +kernel

theorem west_white_count (x : Int → Bool) (i : Int) (a n : Nat) :
    tally (fun t => evol x t (i-2) = false) a n ≤
      2 * tally (fun t => evol x t i = false) a n + 2 := by
  apply telescope_counts _ _ (fun t => potential_west_white (evol x t (i-2)) (evol x t (i-1)) (evol x t i))
  · intro t
    apply potential_west_white_bounded
  · intro t
    have h0 := update x t (i-2)
    have h1 := update x t (i-1)
    have h2 := update x t i
    simp only [show (i-2)+1=(i-1) by omega, show (i-2)-1=(i-3) by omega,
      show (i-1)+1=i by omega, show (i-1)-1=(i-2) by omega,
      ] at h0 h1 h2
    rw [h0, h1, h2]
    rw [← classicalColorDecidable (evol x t (i - 2)) false,
      ← classicalColorDecidable (evol x t i) false]
    exact potential_west_white_step (evol x t (i-3)) (evol x t (i-2)) (evol x t (i-1)) (evol x t i) (evol x t (i+1))

private def potential_west_black (a b c d : Bool) : Nat :=
  (#[3, 3, 0, 1, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0] : Array Nat).getD
    (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat) 0

private theorem potential_west_black_bounded : ∀ a b c d : Bool, potential_west_black a b c d ≤ 3 := by
  decide +kernel

private theorem potential_west_black_step : ∀ l a b c d r : Bool,
    (if a = true then 1 else 0) + potential_west_black
        (Rule30Jen.rule l a b)
        (Rule30Jen.rule a b c)
        (Rule30Jen.rule b c d)
        (Rule30Jen.rule c d r) ≤
      4 * (if c = true then 1 else 0) + potential_west_black a b c d := by
  decide +kernel

theorem west_black_count (x : Int → Bool) (i : Int) (a n : Nat) :
    tally (fun t => evol x t (i-2) = true) a n ≤
      4 * tally (fun t => evol x t i = true) a n + 3 := by
  apply telescope_counts _ _ (fun t => potential_west_black (evol x t (i-2)) (evol x t (i-1)) (evol x t i) (evol x t (i+1)))
  · intro t
    apply potential_west_black_bounded
  · intro t
    have h0 := update x t (i-2)
    have h1 := update x t (i-1)
    have h2 := update x t i
    have h3 := update x t (i+1)
    simp only [show (i-2)+1=(i-1) by omega, show (i-2)-1=(i-3) by omega,
      show (i-1)+1=i by omega, show (i-1)-1=(i-2) by omega,
      show (i+1)+1=(i+2) by omega, show (i+1)-1=i by omega,
      ] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
    rw [← classicalColorDecidable (evol x t (i - 2)) true,
      ← classicalColorDecidable (evol x t i) true]
    exact potential_west_black_step (evol x t (i-3)) (evol x t (i-2)) (evol x t (i-1)) (evol x t i) (evol x t (i+1)) (evol x t (i+2))

private def potential_east_white (a b c d e f : Bool) : Nat :=
  (#[0, 2, 1, 1, 0, 0, 1, 3, 0, 3, 0, 7, 0, 0, 0, 5,
    1, 5, 0, 1, 0, 0, 0, 5, 0, 6, 2, 4, 0, 0, 0, 2,
    0, 2, 0, 1, 0, 0, 0, 6, 0, 3, 0, 4, 0, 0, 0, 2,
    1, 5, 0, 1, 0, 0, 0, 5, 0, 6, 2, 4, 0, 0, 0, 2] : Array Nat).getD
    (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat + 32 * f.toNat) 0

private theorem potential_east_white_bounded : ∀ a b c d e f : Bool, potential_east_white a b c d e f ≤ 7 := by
  decide +kernel

private theorem potential_east_white_step : ∀ l a b c d e f r : Bool,
    (if c = false then 1 else 0) + potential_east_white
        (Rule30Jen.rule l a b)
        (Rule30Jen.rule a b c)
        (Rule30Jen.rule b c d)
        (Rule30Jen.rule c d e)
        (Rule30Jen.rule d e f)
        (Rule30Jen.rule e f r) ≤
      6 * (if a = false then 1 else 0) + potential_east_white a b c d e f := by
  decide +kernel

theorem east_white_count (x : Int → Bool) (i : Int) (a n : Nat) :
    tally (fun t => evol x t (i+2) = false) a n ≤
      6 * tally (fun t => evol x t i = false) a n + 7 := by
  apply telescope_counts _ _ (fun t => potential_east_white (evol x t i) (evol x t (i+1)) (evol x t (i+2)) (evol x t (i+3)) (evol x t (i+4)) (evol x t (i+5)))
  · intro t
    apply potential_east_white_bounded
  · intro t
    have h0 := update x t i
    have h1 := update x t (i+1)
    have h2 := update x t (i+2)
    have h3 := update x t (i+3)
    have h4 := update x t (i+4)
    have h5 := update x t (i+5)
    simp only [show (i+1)+1=(i+2) by omega, show (i+1)-1=i by omega,
      show (i+2)+1=(i+3) by omega, show (i+2)-1=(i+1) by omega,
      show (i+3)+1=(i+4) by omega, show (i+3)-1=(i+2) by omega,
      show (i+4)+1=(i+5) by omega, show (i+4)-1=(i+3) by omega,
      show (i+5)+1=(i+6) by omega, show (i+5)-1=(i+4) by omega,
      ] at h0 h1 h2 h3 h4 h5
    rw [h0, h1, h2, h3, h4, h5]
    rw [← classicalColorDecidable (evol x t (i + 2)) false,
      ← classicalColorDecidable (evol x t i) false]
    exact potential_east_white_step (evol x t (i-1)) (evol x t i) (evol x t (i+1)) (evol x t (i+2)) (evol x t (i+3)) (evol x t (i+4)) (evol x t (i+5)) (evol x t (i+6))

private def potential_east_black (a b c d e f g : Bool) : Nat :=
  (#[4, 0, 1, 0, 6, 1, 1, 0, 2, 0, 0, 0, 6, 0, 3, 1,
    6, 0, 2, 0, 4, 1, 5, 0, 2, 0, 0, 0, 2, 0, 4, 0,
    4, 0, 3, 0, 3, 0, 1, 1, 2, 0, 0, 0, 2, 0, 4, 0,
    4, 0, 4, 0, 6, 0, 3, 1, 6, 0, 0, 0, 2, 1, 2, 0,
    4, 0, 1, 0, 5, 0, 1, 0, 2, 0, 0, 0, 4, 1, 5, 0,
    4, 0, 2, 0, 4, 0, 3, 0, 4, 0, 0, 0, 2, 0, 2, 0,
    4, 0, 3, 0, 3, 0, 1, 1, 2, 0, 0, 0, 2, 0, 4, 0,
    2, 0, 4, 0, 6, 0, 3, 1, 6, 0, 0, 0, 2, 1, 2, 0] : Array Nat).getD
    (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat + 32 * f.toNat + 64 * g.toNat) 0

private theorem potential_east_black_bounded : ∀ a b c d e f g : Bool, potential_east_black a b c d e f g ≤ 6 := by
  decide +kernel

private theorem potential_east_black_step : ∀ l a b c d e f g r : Bool,
    (if c = true then 1 else 0) + potential_east_black
        (Rule30Jen.rule l a b)
        (Rule30Jen.rule a b c)
        (Rule30Jen.rule b c d)
        (Rule30Jen.rule c d e)
        (Rule30Jen.rule d e f)
        (Rule30Jen.rule e f g)
        (Rule30Jen.rule f g r) ≤
      6 * (if a = true then 1 else 0) + potential_east_black a b c d e f g := by
  decide +kernel

theorem east_black_count (x : Int → Bool) (i : Int) (a n : Nat) :
    tally (fun t => evol x t (i+2) = true) a n ≤
      6 * tally (fun t => evol x t i = true) a n + 6 := by
  apply telescope_counts _ _ (fun t => potential_east_black (evol x t i) (evol x t (i+1)) (evol x t (i+2)) (evol x t (i+3)) (evol x t (i+4)) (evol x t (i+5)) (evol x t (i+6)))
  · intro t
    apply potential_east_black_bounded
  · intro t
    have h0 := update x t i
    have h1 := update x t (i+1)
    have h2 := update x t (i+2)
    have h3 := update x t (i+3)
    have h4 := update x t (i+4)
    have h5 := update x t (i+5)
    have h6 := update x t (i+6)
    simp only [show (i+1)+1=(i+2) by omega, show (i+1)-1=i by omega,
      show (i+2)+1=(i+3) by omega, show (i+2)-1=(i+1) by omega,
      show (i+3)+1=(i+4) by omega, show (i+3)-1=(i+2) by omega,
      show (i+4)+1=(i+5) by omega, show (i+4)-1=(i+3) by omega,
      show (i+5)+1=(i+6) by omega, show (i+5)-1=(i+4) by omega,
      show (i+6)+1=(i+7) by omega, show (i+6)-1=(i+5) by omega,
      ] at h0 h1 h2 h3 h4 h5 h6
    rw [h0, h1, h2, h3, h4, h5, h6]
    rw [← classicalColorDecidable (evol x t (i + 2)) true,
      ← classicalColorDecidable (evol x t i) true]
    exact potential_east_black_step (evol x t (i-1)) (evol x t i) (evol x t (i+1)) (evol x t (i+2)) (evol x t (i+3)) (evol x t (i+4)) (evol x t (i+5)) (evol x t (i+6)) (evol x t (i+7))


/-! ## Odd neighbors of a nearly black column -/

private theorem adjacent_west_step (l c r : Bool) :
    l.toNat + (Rule30Jen.rule l c r).toNat ≤
      2 * (if c = false then 1 else 0) + c.toNat := by
  cases l <;> cases c <;> cases r <;> decide

/-- A black west neighbor either coincides with a white center or forces a
white center at the next tick. -/
theorem adjacent_west_black_count (x : Int → Bool) (i : Int) (a n : Nat) :
    tally (fun t => evol x t (i-1) = true) a n ≤
      2 * tally (fun t => evol x t i = false) a n + 1 := by
  apply telescope_counts _ _ (fun t => (evol x t i).toNat)
  · intro t
    cases evol x t i <;> decide
  · intro t
    rw [update, ← classicalColorDecidable (evol x t (i-1)) true,
      ← classicalColorDecidable (evol x t i) false]
    have h := adjacent_west_step (evol x t (i-1)) (evol x t i) (evol x t (i+1))
    cases hleft : evol x t (i-1) <;> simpa [hleft, Bool.toNat] using h

private def adjacentEastPotential (a b c d e f : Bool) : Nat :=
  (#[0, 1, 1, 1, 0, 0, 1, 3, 0, 2, 0, 5, 0, 0, 0, 4,
     0, 3, 0, 1, 0, 0, 0, 4, 0, 4, 1, 3, 0, 0, 0, 2,
     0, 1, 0, 1, 0, 0, 0, 5, 0, 2, 0, 3, 0, 0, 0, 2,
     0, 3, 0, 1, 0, 0, 0, 4, 0, 4, 1, 3, 0, 0, 0, 2] : Array Nat).getD
    (a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat + 32*f.toNat) 0

private theorem adjacentEastPotential_bound :
    ∀ a b c d e f : Bool, adjacentEastPotential a b c d e f ≤ 5 := by
  decide +kernel

private theorem adjacentEastPotential_step :
    ∀ l a b c d e f r : Bool,
      (if b = true then 1 else 0) +
        adjacentEastPotential (Rule30Jen.rule l a b) (Rule30Jen.rule a b c)
          (Rule30Jen.rule b c d) (Rule30Jen.rule c d e) (Rule30Jen.rule d e f)
          (Rule30Jen.rule e f r) ≤
        5 * (if a = false then 1 else 0) + adjacentEastPotential a b c d e f := by
  decide +kernel

/-- Black ticks at the east neighbor cost at most five per white center tick,
with a uniform additive constant of five. -/
theorem adjacent_east_black_count (x : Int → Bool) (i : Int) (a n : Nat) :
    tally (fun t => evol x t (i+1) = true) a n ≤
      5 * tally (fun t => evol x t i = false) a n + 5 := by
  apply telescope_counts _ _ (fun t => adjacentEastPotential (evol x t i)
    (evol x t (i+1)) (evol x t (i+2)) (evol x t (i+3)) (evol x t (i+4)) (evol x t (i+5)))
  · intro t
    apply adjacentEastPotential_bound
  · intro t
    have h0 := update x t i
    have h1 := update x t (i+1)
    have h2 := update x t (i+2)
    have h3 := update x t (i+3)
    have h4 := update x t (i+4)
    have h5 := update x t (i+5)
    simp only [show i+1-1=i by omega, show i+1+1=i+2 by omega,
      show i+2-1=i+1 by omega, show i+2+1=i+3 by omega,
      show i+3-1=i+2 by omega, show i+3+1=i+4 by omega,
      show i+4-1=i+3 by omega, show i+4+1=i+5 by omega,
      show i+5-1=i+4 by omega, show i+5+1=i+6 by omega] at h1 h2 h3 h4 h5
    rw [h0, h1, h2, h3, h4, h5, ← classicalColorDecidable (evol x t (i+1)) true,
      ← classicalColorDecidable (evol x t i) false]
    exact adjacentEastPotential_step (evol x t (i-1)) (evol x t i) (evol x t (i+1))
      (evol x t (i+2)) (evol x t (i+3)) (evol x t (i+4)) (evol x t (i+5)) (evol x t (i+6))

end Ruliology.CellularAutomata.Rule30CheckerboardDensity
