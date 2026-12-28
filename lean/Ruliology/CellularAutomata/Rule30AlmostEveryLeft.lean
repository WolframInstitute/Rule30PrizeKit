module

public import Ruliology.CellularAutomata.Rule30MaskedForkRate
public import Ruliology.CellularAutomata.Rule30JointCapacity

/-!
# Almost every left half of Rule 30 excludes a periodic center column

Rows are arbitrary functions `Int → Bool`, finite or infinite. `leftCells x 0 0 n` lists the cells
`-1, …, -n` of the row `x`. The right half of a row is never restricted, so a statement about all
rows whose left word lies in a list is a statement about left halves beside every right half.

The left word of length `n` can be computed from `n + 1` center readings and `n` readings of
(center or right neighbor). `Rule30MaskedForkRate.masked_word_count` leaves at most `2 ^ (n + 1)`
masked words beside a center word of length `2 n`, and `Rule30JointCapacity.width_three` bounds the
sum of the squared counts by a multiple of `(29 / 10) ^ n`, below the `4 ^ n` pairs of left words.
Hence, for left halves chosen by fair coin tosses:

* `few_words_null`: any class of center columns with fewer than about `2 ^ (n / 2)` words of length
  `n` is excluded beside almost every left half, whatever the right half;
* `almost_every_left_half`: in particular almost every left half excludes an eventually periodic center;
* `almost_every_pair`: beside almost every pair of left halves, no right halves let the two center
  columns agree for ever, not even after a shift in time.

`Null` is stated with finite lists of words; that it means measure zero is not formalized. A null
class does miss left halves: `avoid` finds one beside every finite left word (`every_left_pattern`).

Limits. One particular left half may always be an exception. The left halves with finitely many black
cells are countably many and together weigh nothing, so nothing here applies to the single black cell. The statement for every pair,
`Rule30TraceEdge.EdgeObservable`, stays open. The rule matters: under rule 90 every left half has a
right half that keeps the center white (`rule90_mirror`).

Related: `Rule30LeftRichness` uses the same reconstruction of the left word for the single black cell;
`Rule30FreeRightWords` counts center words beside a fixed left half.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AlmostEveryLeft

open Rule30Jen Rule30Realization Rule30JointCapacity
open Rule30StripCertificates (fullSet)
open Rule30MaskedForkRate (segment words State masked_word_count observations_mem)

/-! ## Recovering the left word -/

/-- The `n` cells just left of column `p` at time `t`, nearest first. -/
def leftCells (x : Int → Bool) (t : Nat) : Int → Nat → List Bool
  | _, 0 => []
  | p, n + 1 => evol x t (p - 1) :: leftCells x t (p - 1) n

/-- The left word, computed from the readings of a column and the readings of (column or its right neighbor). -/
def unroll : Nat → List Bool → List Bool → List Bool
  | 0, _, _ => []
  | k + 1, c, o =>
    let l := List.zipWith xor c.tail o
    l.headD false :: unroll k l (List.zipWith (· || ·) l c)

private theorem zip_readings (h : Bool → Bool → Bool) (f g : Nat → Bool) (t a b : Nat) :
    List.zipWith h (readings f t a) (readings g t b) = readings (fun u => h (f u) (g u)) t (min a b) := by
  induction a generalizing t b with
  | zero => simp [readings]
  | succ a ih =>
    cases b with
    | zero => simp [readings]
    | succ b => rw [Nat.succ_min_succ]; simp [readings, ih]

private theorem readings_shift (f : Nat → Bool) (t n : Nat) :
    readings f (t + 1) n = readings (fun u => f (u + 1)) t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [readings, ih]

private theorem readings_congr {f g : Nat → Bool} {s t n : Nat} (h : ∀ i, i < n → f (s + i) = g (t + i)) :
    readings f s n = readings g t n := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    simp only [readings]
    rw [show f s = g t from h 0 (by omega), ih (s := s + 1) (t := t + 1)]
    intro i hi
    have := h (i + 1) (by omega)
    rwa [show s + (i + 1) = s + 1 + i by omega, show t + (i + 1) = t + 1 + i by omega] at this

private theorem left_cell (x : Int → Bool) (t : Nat) (p : Int) :
    xor (evol x (t + 1) p) (evol x t p || evol x t (p + 1)) = evol x t (p - 1) := by
  change xor (rule _ _ _) _ = _
  cases evol x t (p - 1) <;> cases evol x t p <;> cases evol x t (p + 1) <;> rfl

theorem unroll_eq (x : Int → Bool) (t k : Nat) (p : Int) (m : Nat) (hm : k ≤ m) :
    unroll k (readings (fun u => evol x u p) t (k + 1))
      (readings (fun u => evol x u p || evol x u (p + 1)) t m) = leftCells x t p k := by
  induction k generalizing p m with
  | zero => rfl
  | succ k ih =>
    have e : List.zipWith xor (readings (fun u => evol x u p) t (k + 1 + 1)).tail
        (readings (fun u => evol x u p || evol x u (p + 1)) t m) =
        readings (fun u => evol x u (p - 1)) t (k + 1) := by
      change List.zipWith xor (readings (fun u => evol x u p) (t + 1) (k + 1)) _ = _
      rw [readings_shift, zip_readings, Nat.min_eq_left hm]
      exact readings_congr fun i _ => left_cell x (t + i) p
    simp only [unroll, leftCells, e]
    congr 1
    rw [zip_readings]
    have q := ih (p - 1) (min (k + 1) (k + 1 + 1)) (by omega)
    rw [show p - 1 + 1 = p by omega] at q
    exact q

/-! ## Lists of words -/

private theorem readings_length (f : Nat → Bool) (t n : Nat) : (readings f t n).length = n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp [readings, ih]

private theorem readings_add (f : Nat → Bool) (t a b : Nat) :
    readings f t (a + b) = readings f t a ++ readings f (t + a) b := by
  induction a generalizing t with
  | zero => simp [readings]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp [readings, ih, show t + 1 + a = t + (a + 1) by omega]

private theorem mem_all (w : List Bool) : w ∈ centerWords w.length := by
  induction w with
  | nil => simp [centerWords]
  | cons b w ih => cases b <;> simp [centerWords, ih]

private theorem all_length (n : Nat) : (centerWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [centerWords, ih, Nat.pow_succ]; omega

private theorem readings_all (f : Nat → Bool) (t n : Nat) : readings f t n ∈ centerWords n := by
  have h := mem_all (readings f t n)
  rwa [readings_length] at h

private theorem flat_le {α β : Type} (l : List α) (f : α → List β) (c : Nat)
    (h : ∀ a, a ∈ l → (f a).length ≤ c) : (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- The readings outside a window of `n` ticks that starts at some time at most `s`. -/
structure Pad where
  (c₁ c₂ o₁ o₂ : List Bool)

def padsAt (s T : Nat) : List Pad :=
  (centerWords T).flatMap fun a => (centerWords (s - T + 1)).flatMap fun b =>
    (centerWords T).flatMap fun c => (centerWords (s - T)).map fun d => ⟨a, b, c, d⟩

def pads (s : Nat) : List Pad := (List.range (s + 1)).flatMap (padsAt s)

theorem pads_length (s : Nat) : (pads s).length ≤ (s + 1) * 2 ^ (2 * s + 1) := by
  have h := flat_le (List.range (s + 1)) (padsAt s) (2 ^ (2 * s + 1)) (by
    intro T hT
    have hT := List.mem_range.mp hT
    have h1 := flat_le (centerWords T) (fun a => (centerWords (s - T + 1)).flatMap fun b =>
      (centerWords T).flatMap fun c => (centerWords (s - T)).map fun d => (⟨a, b, c, d⟩ : Pad))
      (2 ^ (s - T + 1) * (2 ^ T * 2 ^ (s - T))) (by
        intro a _
        have h2 := flat_le (centerWords (s - T + 1)) (fun b =>
          (centerWords T).flatMap fun c => (centerWords (s - T)).map fun d => (⟨a, b, c, d⟩ : Pad))
          (2 ^ T * 2 ^ (s - T)) (by
            intro b _
            have h3 := flat_le (centerWords T) (fun c =>
              (centerWords (s - T)).map fun d => (⟨a, b, c, d⟩ : Pad)) (2 ^ (s - T)) (by
                intro c _; simp [all_length])
            rwa [all_length] at h3)
        rwa [all_length] at h2)
    rw [all_length, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at h1
    rwa [show T + (s - T + 1 + (T + (s - T))) = 2 * s + 1 by omega] at h1)
  rwa [List.length_range] at h

/-- The left word of length `s + n` from the outside readings and the readings in the window. -/
def build (N : Nat) (d : Pad) (w o : List Bool) : List Bool :=
  unroll N (d.c₁ ++ (w ++ d.c₂)) (d.o₁ ++ (o ++ d.o₂))

/-- The readings of the center and of (center or right neighbor) fix the left word, up to a pad. -/
theorem window (x : Int → Bool) {s T : Nat} (hT : T ≤ s) (n : Nat) :
    ∃ d, d ∈ pads s ∧ leftCells x 0 0 (s + n) = build (s + n) d (readings (fun u => evol x u 0) T n)
      (readings (fun u => evol x u 0 || evol x u 1) T n) := by
  let c : Nat → Bool := fun u => evol x u 0
  let g : Nat → Bool := fun u => evol x u 0 || evol x u 1
  refine ⟨⟨readings c 0 T, readings c (T + n) (s - T + 1), readings g 0 T, readings g (T + n) (s - T)⟩,
    ?_, ?_⟩
  · refine List.mem_flatMap.mpr ⟨T, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_flatMap.mpr ⟨_, readings_all c 0 T, ?_⟩
    refine List.mem_flatMap.mpr ⟨_, readings_all c (T + n) (s - T + 1), ?_⟩
    refine List.mem_flatMap.mpr ⟨_, readings_all g 0 T, ?_⟩
    exact List.mem_map.mpr ⟨_, readings_all g (T + n) (s - T), rfl⟩
  · have h := unroll_eq x 0 (s + n) 0 (s + n) (Nat.le_refl _)
    rw [← h]
    unfold build
    have e1 : readings c 0 (s + n + 1) =
        readings c 0 T ++ (readings c T n ++ readings c (T + n) (s - T + 1)) := by
      rw [show s + n + 1 = T + (n + (s - T + 1)) by omega, readings_add, readings_add, Nat.zero_add]
    have e2 : readings g 0 (s + n) =
        readings g 0 T ++ (readings g T n ++ readings g (T + n) (s - T)) := by
      rw [show s + n = T + (n + (s - T)) by omega, readings_add, readings_add, Nat.zero_add]
    change unroll (s + n) (readings c 0 (s + n + 1)) (readings g 0 (s + n)) = _
    rw [e1, e2]

private theorem readings_segment (f : Nat → Bool) (t n : Nat) : readings f t n = segment f t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [readings, segment, ih]

/-! ## Lists that cover the left halves -/

/-- The masked words that `Rule30MaskedForkRate` allows beside the center word `w`. -/
abbrev masked (w : List Bool) : List (List Bool) := words w State.free

/-- The masked words that `Rule30JointCapacity` allows at width three. -/
abbrev strip (w : List Bool) : List (List Bool) := traceCover (observe 3) (· == 0) (fullSet 3) w

def cover (s n : Nat) (F : List (List Bool)) : List (List Bool) :=
  (pads s).flatMap fun d => F.flatMap fun w => (masked w).map fun o => build (s + n) d w o

def coverPairs (s n : Nat) : List (List Bool × List Bool) :=
  (pads s).flatMap fun d => (pads s).flatMap fun e => (centerWords n).flatMap fun w =>
    (strip w).flatMap fun o => (strip w).map fun q => (build (s + n) d w o, build (s + n) e w q)

theorem mem_cover {x : Int → Bool} {s T n : Nat} {F : List (List Bool)} (hT : T ≤ s)
    (h : readings (fun u => evol x u 0) T n ∈ F) : leftCells x 0 0 (s + n) ∈ cover s n F := by
  obtain ⟨d, hd, e⟩ := window x hT n
  have o := observations_mem x T n State.free trivial
  rw [← readings_segment, ← readings_segment] at o
  rw [e]
  exact List.mem_flatMap.mpr ⟨d, hd, List.mem_flatMap.mpr ⟨_, h, List.mem_map.mpr ⟨_, o, rfl⟩⟩⟩

theorem mem_coverPairs {x y : Int → Bool} {s T U n : Nat} (hT : T ≤ s) (hU : U ≤ s)
    (h : ∀ t, evol x (T + t) 0 = evol y (U + t) 0) :
    (leftCells x 0 0 (s + n), leftCells y 0 0 (s + n)) ∈ coverPairs s n := by
  obtain ⟨d, hd, e⟩ := window x hT n
  obtain ⟨d', hd', e'⟩ := window y hU n
  have o := covers_actual_at_width 3 (by decide) maskSound_three x T n
  have o' := covers_actual_at_width 3 (by decide) maskSound_three y U n
  have same : readings (fun u => evol y u 0) U n = readings (fun u => evol x u 0) T n :=
    readings_congr fun i _ => (h i).symm
  rw [same] at o' e'
  rw [e, e']
  exact List.mem_flatMap.mpr ⟨d, hd, List.mem_flatMap.mpr ⟨d', hd', List.mem_flatMap.mpr
    ⟨_, readings_all _ _ _, List.mem_flatMap.mpr ⟨_, o, List.mem_map.mpr ⟨_, o', rfl⟩⟩⟩⟩⟩

theorem cover_length (s n M : Nat) (F : List (List Bool)) (h : ∀ w, w ∈ F → (masked w).length ≤ M) :
    (cover s n F).length ≤ (s + 1) * 2 ^ (2 * s + 1) * (F.length * M) := by
  refine Nat.le_trans (flat_le (pads s) _ (F.length * M) fun d _ => ?_)
    (Nat.mul_le_mul_right _ (pads_length s))
  exact flat_le F _ M fun w hw => by simpa using h w hw

theorem coverPairs_length (s n : Nat) :
    (coverPairs s n).length ≤ ((s + 1) * 2 ^ (2 * s + 1)) ^ 2 * count 3 n := by
  have inner : ((centerWords n).flatMap fun w => (strip w).flatMap fun o =>
      (strip w).map fun q => (o, q)).length = count 3 n := by
    simp only [List.length_flatMap, List.length_map, List.map_const', List.sum_replicate_nat]
    rw [count_formula]
    simp only [size, Nat.pow_two]
  have step : ∀ d e : Pad, ((centerWords n).flatMap fun w => (strip w).flatMap fun o =>
      (strip w).map fun q => (build (s + n) d w o, build (s + n) e w q)).length = count 3 n := by
    intro d e
    rw [← inner]
    simp only [List.length_flatMap, List.length_map]
  have h := flat_le (pads s) (fun d => (pads s).flatMap fun e => (centerWords n).flatMap fun w =>
    (strip w).flatMap fun o => (strip w).map fun q => (build (s + n) d w o, build (s + n) e w q))
    ((pads s).length * count 3 n) (fun d _ => flat_le _ _ _ fun e _ => Nat.le_of_eq (step d e))
  refine Nat.le_trans h ?_
  rw [← Nat.mul_assoc, Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (pads_length s) (pads_length s))

/-! ## Almost every left half -/

/-- `Null A`: for every `m`, the left halves of all rows in `A` are covered by finite lists of words of
total weight at most `2 ^ (-m)`, a word of length `N` weighing `2 ^ (-N)` (list `s` weighs at most
`2 ^ (-(s + 1 + m))`). So a left half chosen by fair coin tosses has probability zero of belonging to a
row in `A`, whatever right half is put beside it. -/
def Null (A : (Int → Bool) → Prop) : Prop :=
  ∀ m, ∃ (N : Nat → Nat) (W : Nat → List (List Bool)),
    (∀ s, (W s).length * 2 ^ (s + 1 + m) ≤ 2 ^ N s) ∧ ∀ x, A x → ∃ s, leftCells x 0 0 (N s) ∈ W s

/-- The same for pairs of left halves; a pair of words of length `N` weighs `4 ^ (-N)`. -/
def NullPairs (A : (Int → Bool) → (Int → Bool) → Prop) : Prop :=
  ∀ m, ∃ (N : Nat → Nat) (W : Nat → List (List Bool × List Bool)),
    (∀ s, (W s).length * 2 ^ (s + 1 + m) ≤ 4 ^ N s) ∧
      ∀ x y, A x y → ∃ s, (leftCells x 0 0 (N s), leftCells y 0 0 (N s)) ∈ W s

/-- Any class of center columns with few words: `F s n` may contain fewer than about `2 ^ (n / 2)`
words of length `n`. For almost every left half, no right half makes the center, from some time on,
show only words of `F`. -/
theorem few_words_null (F : Nat → Nat → List (List Bool))
    (few : ∀ s K, ∃ n, K * (F s (2 * n)).length ≤ 2 ^ n) :
    Null fun x => ∃ T, ∀ s, T ≤ s → ∀ n, readings (fun u => evol x u 0) T n ∈ F s n := by
  intro m
  have each : ∀ s, ∃ q : Nat × List (List Bool), q.2.length * 2 ^ (s + 1 + m) ≤ 2 ^ q.1 ∧
      ∀ x : Int → Bool, (∃ T, T ≤ s ∧ ∀ n, readings (fun u => evol x u 0) T n ∈ F s n) →
        leftCells x 0 0 q.1 ∈ q.2 := by
    intro s
    obtain ⟨n, hn⟩ := few s ((s + 1) * 2 ^ (2 * s + 1) * 2 ^ (s + 1 + m) * 2)
    let G := (F s (2 * n)).filter fun w => w.length == 2 * n
    refine ⟨(s + 2 * n, cover s (2 * n) G), ?_, ?_⟩
    · have h := cover_length s (2 * n) (2 ^ (n + 1)) G fun w hw =>
        masked_word_count n w (by simpa using (List.mem_filter.mp hw).2)
      have h1 : G.length ≤ (F s (2 * n)).length := List.length_filter_le _ _
      have h2 := Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1))
      have h3 := Nat.mul_le_mul_right (2 ^ (s + 1 + m)) h2
      have h4 := Nat.mul_le_mul_right (2 ^ n) hn
      calc _ ≤ _ := h3
        _ = (s + 1) * 2 ^ (2 * s + 1) * 2 ^ (s + 1 + m) * 2 * (F s (2 * n)).length * 2 ^ n := by
          rw [Nat.pow_succ 2 n]; ac_rfl
        _ ≤ 2 ^ n * 2 ^ n := h4
        _ = 2 ^ (n + n) := (Nat.pow_add ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by simp only []; omega)
    · rintro x ⟨T, hT, h⟩
      exact mem_cover hT (List.mem_filter.mpr ⟨h _, by simp [readings_length]⟩)
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice each
  exact ⟨fun s => (q s).1, fun s => (q s).2, fun s => (hq s).1, fun x ⟨T, h⟩ =>
    ⟨T, (hq T).2 x ⟨T, Nat.le_refl _, h T (Nat.le_refl _)⟩⟩⟩

private theorem beats (K a b r : Nat) (h : 2 * a ^ r ≤ b ^ r) : K * a ^ (r * K) ≤ b ^ (r * K) := by
  rw [Nat.pow_mul, Nat.pow_mul]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := K)))) ?_
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left h K

def periodicWords (s n : Nat) : List (List Bool) :=
  (List.range (s + 1)).flatMap fun P => (centerWords P).map fun p => readings (fun i => p.getD (i % P) false) 0 n

theorem periodicWords_length (s n : Nat) : (periodicWords s n).length ≤ (s + 1) * 2 ^ s := by
  have h := flat_le (List.range (s + 1))
    (fun P => (centerWords P).map fun p => readings (fun i => p.getD (i % P) false) 0 n) (2 ^ s) (by
      intro P hP
      have := List.mem_range.mp hP
      simpa [all_length] using Nat.pow_le_pow_right (n := 2) (by omega) (show P ≤ s by omega))
  simpa [periodicWords] using h

private theorem readings_getD (f : Nat → Bool) (t n i : Nat) (h : i < n) : (readings f t n).getD i false = f (t + i) := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readings]
    | succ i =>
      have := ih (t + 1) i (by omega)
      simp only [readings, List.getD_cons_succ, this]
      congr 1; omega

private theorem periodic_mod {f : Nat → Bool} {T P : Nat} (per : ∀ t, T ≤ t → f (t + P) = f t) (i : Nat) :
    f (T + i) = f (T + i % P) := by
  have h : ∀ q r, f (T + r + P * q) = f (T + r) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega), ih]
  have := h (i / P) (i % P)
  rwa [show T + i % P + P * (i / P) = T + i by have := Nat.mod_add_div i P; omega] at this

/-- **Almost every left half of rule 30 excludes periodicity.** For almost every left half, whatever right half,
finite or infinite, is put beside it, the center column is not eventually periodic, for any period and
any starting time. -/
theorem almost_every_left_half :
    Null fun x => EventuallyPeriodic fun t => evol x t 0 := by
  have h := few_words_null periodicWords fun s K => ⟨K * ((s + 1) * 2 ^ s),
    Nat.le_trans (Nat.mul_le_mul_left K (periodicWords_length s _)) (Nat.le_of_lt Nat.lt_two_pow_self)⟩
  intro m
  obtain ⟨N, W, small, mem⟩ := h m
  refine ⟨N, W, small, fun x ⟨T, P, hP, per⟩ => mem x ⟨T + P, fun s hs n => ?_⟩⟩
  have per' : ∀ t, T + P ≤ t → evol x (t + P) 0 = evol x t 0 := fun t ht => per t (by omega)
  refine List.mem_flatMap.mpr ⟨P, List.mem_range.mpr (by omega), List.mem_map.mpr
    ⟨readings (fun u => evol x u 0) (T + P) P, readings_all _ _ _, ?_⟩⟩
  refine readings_congr fun i _ => ?_
  rw [readings_getD _ _ _ _ (Nat.mod_lt _ hP), Nat.zero_add]
  exact (periodic_mod (f := fun u => evol x u 0) per' i).symm

/-- **Almost every two left halves are told apart.** For almost every pair of left halves, whatever right halves
are put beside them, the two center columns never agree for ever, not even after a shift in time. -/
theorem almost_every_pair :
    NullPairs fun x y => ∃ T U, ∀ t, evol x (T + t) 0 = evol y (U + t) 0 := by
  intro m
  let K : Nat → Nat := fun s => ((s + 1) * 2 ^ (2 * s + 1)) ^ 2 * 2 ^ (s + 1 + m) * 18
  refine ⟨fun s => s + 3 * K s, fun s => coverPairs s (3 * K s), fun s => ?_, fun x y ⟨T, U, h⟩ =>
    ⟨max T U, mem_coverPairs (by omega) (by omega) h⟩⟩
  have h1 := Nat.mul_le_mul_right (2 ^ (s + 1 + m)) (coverPairs_length s (3 * K s))
  refine Nat.le_trans h1 (Nat.le_trans ?_ (Nat.pow_le_pow_right (n := 4) (by omega)
    (show 3 * K s ≤ s + 3 * K s by omega)))
  have h2 := width_three (3 * K s)
  have h3 := beats (K s) 29 40 3 (by decide)
  refine Nat.le_of_mul_le_mul_left (c := 10 ^ (3 * K s)) ?_ (Nat.pow_pos (by decide))
  rw [← Nat.mul_pow]
  refine Nat.le_trans ?_ h3
  generalize 3 * K s = n at *
  have h4 : 10 ^ n * count 3 n ≤ 18 * 29 ^ n := by
    rw [Nat.mul_right_comm] at h2; omega
  have h5 := Nat.mul_le_mul_left (((s + 1) * 2 ^ (2 * s + 1)) ^ 2 * 2 ^ (s + 1 + m)) h4
  calc 10 ^ n * (((s + 1) * 2 ^ (2 * s + 1)) ^ 2 * count 3 n * 2 ^ (s + 1 + m))
      = ((s + 1) * 2 ^ (2 * s + 1)) ^ 2 * 2 ^ (s + 1 + m) * (10 ^ n * count 3 n) := by ac_rfl
    _ ≤ _ := h5
    _ = K s * 29 ^ n := by simp only [K]; ac_rfl

/-! ## The exceptions really are exceptions

A null class misses some left half, even one that starts with a prescribed finite word. The proof picks
the cells one by one and keeps the weight of the remaining lists below half the weight of the word. -/

/-- The weight that the word `w` leaves below the word `v`. -/
def share (w v : List Bool) : Rat :=
  if v <+: w then (1 / 2) ^ w.length else if w <+: v then (1 / 2) ^ v.length else 0

private theorem half_pos (n : Nat) : (0 : Rat) < (1 / 2) ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide
  | succ n ih => rw [Rat.pow_succ]; grind

private theorem half_add (a b : Nat) : ((1 : Rat) / 2) ^ (a + b) = (1 / 2) ^ a * (1 / 2) ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih, Rat.mul_assoc]

private theorem share_nonneg (w v : List Bool) : 0 ≤ share w v := by
  have := half_pos w.length
  have := half_pos v.length
  unfold share
  split
  · grind
  · split <;> grind

private theorem prefix_snoc {v w : List Bool} (h : v <+: w) (hne : v ≠ w) :
    ∃ b, v ++ [b] <+: w ∧ ¬ v ++ [!b] <+: w := by
  obtain ⟨r, rfl⟩ := h
  cases r with
  | nil => simp at hne
  | cons b r => exact ⟨b, by simp, by simp⟩

private theorem share_split (w v : List Bool) : share w (v ++ [false]) + share w (v ++ [true]) = share w v := by
  by_cases h : v <+: w
  · by_cases e : v = w
    · subst e
      have n : ∀ b : Bool, ¬ v ++ [b] <+: v := fun b h => by
        have := h.length_le; simp only [List.length_append, List.length_singleton] at this; omega
      have p : ∀ b : Bool, v <+: v ++ [b] := fun b => List.prefix_append _ _
      simp only [share, n, p, ite_true, ite_false, List.prefix_refl, List.length_append,
        List.length_singleton, Rat.pow_succ]
      grind
    · obtain ⟨b, h1, h2⟩ := prefix_snoc h e
      have n : ∀ c : Bool, ¬ w <+: v ++ [c] ∨ v ++ [c] <+: w := by
        intro c
        by_cases q : w <+: v ++ [c]
        · right
          have l1 := q.length_le
          have l2 := h1.length_le
          have : w = v ++ [c] := q.eq_of_length (by simp only [List.length_append, List.length_singleton] at *; omega)
          rw [this]; exact List.prefix_refl _
        · exact .inl q
      have z : ¬ w <+: v ++ [!b] := by
        rcases n (!b) with q | q
        · exact q
        · exact absurd q h2
      cases b <;> simp_all [share, Rat.add_zero, Rat.zero_add]
  · have n : ∀ b : Bool, ¬ v ++ [b] <+: w := fun b q => h ((List.prefix_append v [b]).trans q)
    by_cases k : w <+: v
    · have p : ∀ b : Bool, w <+: v ++ [b] := fun b => k.trans (List.prefix_append _ _)
      simp only [share, n, p, h, k, ite_true, ite_false, List.length_append, List.length_singleton, Rat.pow_succ]
      grind
    · have p : ∀ b : Bool, ¬ w <+: v ++ [b] := by
        intro b q
        rcases List.prefix_concat_iff.mp q with q | q
        · exact n b (q ▸ List.prefix_refl _)
        · exact k q
      simp [share, n, p, h, k, Rat.add_zero]

def load (W : List (List Bool)) (v : List Bool) : Rat := (W.map fun w => share w v).sum

def loads (W : Nat → List (List Bool)) (v : List Bool) : Nat → Rat
  | 0 => 0
  | S + 1 => loads W v S + load (W S) v

private theorem load_split (W : List (List Bool)) (v : List Bool) :
    load W (v ++ [false]) + load W (v ++ [true]) = load W v := by
  induction W with
  | nil => simp [load, Rat.add_zero]
  | cons w W ih =>
    have := share_split w v
    simp only [load, List.map_cons, List.sum_cons] at *
    grind

private theorem load_nonneg (W : List (List Bool)) (v : List Bool) : 0 ≤ load W v := by
  induction W with
  | nil => simp [load]
  | cons w W ih =>
    have := share_nonneg w v
    simp only [load, List.map_cons, List.sum_cons] at *
    grind

private theorem loads_split (W : Nat → List (List Bool)) (v : List Bool) (S : Nat) :
    loads W (v ++ [false]) S + loads W (v ++ [true]) S = loads W v S := by
  induction S with
  | zero => simp [loads, Rat.add_zero]
  | succ S ih => have := load_split (W S) v; simp only [loads]; grind

private theorem loads_mono (W : Nat → List (List Bool)) (v : List Bool) {S R : Nat} (h : S ≤ R) :
    loads W v S ≤ loads W v R := by
  induction h with
  | refl => grind
  | step _ ih => have := load_nonneg (W ‹_›) v; simp only [loads]; grind

/-- The lists leave at least half of the word `v` free. -/
def Free (W : Nat → List (List Bool)) (v : List Bool) : Prop :=
  ∀ S, loads W v S ≤ (1 / 2) ^ (v.length + 1)

private theorem free_step {W : Nat → List (List Bool)} {v : List Bool} (h : Free W v) :
    ∃ b, Free W (v ++ [b]) := by
  refine Classical.byContradiction fun no => ?_
  have pick : ∀ b, ∃ S, ¬ loads W (v ++ [b]) S ≤ (1 / 2) ^ ((v ++ [b]).length + 1) := fun b =>
    Classical.not_forall.mp fun q => no ⟨b, q⟩
  obtain ⟨S, hS⟩ := pick false
  obtain ⟨R, hR⟩ := pick true
  have a := loads_mono W (v ++ [false]) (Nat.le_max_left S R)
  have b := loads_mono W (v ++ [true]) (Nat.le_max_right S R)
  have c := loads_split W v (max S R)
  have d := h (max S R)
  simp only [List.length_append, List.length_singleton, Rat.pow_succ] at *
  grind

private theorem free_not_mem {W : Nat → List (List Bool)} {v : List Bool} (h : Free W v) (s : Nat) : v ∉ W s := by
  intro hv
  have a : share v v ≤ load (W s) v := by
    generalize W s = L at hv
    induction L with
    | nil => simp at hv
    | cons w L ih =>
      have p := load_nonneg L v
      have q := share_nonneg w v
      rcases List.mem_cons.mp hv with rfl | hv
      · simp only [load, List.map_cons, List.sum_cons] at *; grind
      · have := ih hv
        simp only [load, List.map_cons, List.sum_cons] at *; grind
  have b := h (s + 1)
  have c : 0 ≤ loads W v s := loads_mono W v (Nat.zero_le s)
  have d := half_pos v.length
  have e : share v v = (1 / 2) ^ v.length := by simp [share]
  simp only [loads, Rat.pow_succ] at *
  grind

/-- The first `n` cells of a left half `l`, nearest first. -/
def firstCells (l : Nat → Bool) (n : Nat) : List Bool := (List.range n).map l

theorem leftCells_eq (x : Int → Bool) (l : Nat → Bool) (h : ∀ n : Nat, x (-(n + 1)) = l n) (n : Nat) :
    leftCells x 0 0 n = firstCells l n := by
  have g : ∀ n i : Nat, leftCells x 0 (-(i : Int)) n = (List.range n).map fun k => l (i + k) := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      have e : -(i : Int) - 1 = -((i + 1 : Nat) : Int) := by omega
      rw [leftCells, e, ih (i + 1), List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · change x (-((i + 1 : Nat) : Int)) = l i
        rw [show -((i + 1 : Nat) : Int) = -((i : Int) + 1) by omega, h i]
      · apply List.map_congr_left; intro k _; simp only [Function.comp]; congr 1; omega
  have := g n 0
  simpa [firstCells] using this

private theorem scale {a e N : Nat} (h : a * 2 ^ e ≤ 2 ^ N) : (a : Rat) * (1 / 2) ^ N ≤ (1 / 2) ^ e := by
  have unit : ∀ d : Nat, ((2 ^ d : Nat) : Rat) * (1 / 2) ^ d = 1 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul]; grind
  have c := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr h)
    (Rat.le_of_lt (Rat.mul_pos (half_pos N) (half_pos e)))
  rw [Rat.natCast_mul] at c
  have l : (a : Rat) * ((2 ^ e : Nat) : Rat) * ((1 / 2) ^ N * (1 / 2) ^ e) = a * (1 / 2) ^ N := by
    rw [show (a : Rat) * ((2 ^ e : Nat) : Rat) * ((1 / 2) ^ N * (1 / 2) ^ e) =
      a * (1 / 2) ^ N * (((2 ^ e : Nat) : Rat) * (1 / 2) ^ e) by grind, unit e, Rat.mul_one]
  have r : ((2 ^ N : Nat) : Rat) * ((1 / 2) ^ N * (1 / 2) ^ e) = (1 / 2) ^ e := by
    rw [← Rat.mul_assoc, unit N, Rat.one_mul]
  rwa [l, r] at c

/-- Lists that satisfy the bound of a null class leave room beside the word `u`. -/
private theorem free_start {N : Nat → Nat} {W : Nat → List (List Bool)} {u : List Bool}
    (len : ∀ s w, w ∈ W s → w.length = N s) (long : ∀ s w, w ∈ W s → u.length ≤ N s)
    (small : ∀ s, (W s).length * 2 ^ (s + 1 + (u.length + 1)) ≤ 2 ^ N s) : Free W u := by
  have one : ∀ s, load (W s) u ≤ (1 / 2) ^ (s + 1 + (u.length + 1)) := by
    intro s
    refine Rat.le_trans ?_ (scale (small s))
    have a := len s
    have b := long s
    generalize W s = L at a b
    induction L with
    | nil => simp [load]
    | cons w L ih =>
      have i := ih (fun w hw => a w (by simp [hw])) (fun w hw => b w (by simp [hw]))
      have e := a w (by simp)
      have g := b w (by simp)
      have q : share w u ≤ (1 / 2) ^ N s := by
        have p := half_pos (N s)
        unfold share
        split
        · rw [e]; exact Rat.le_refl
        · split
          · rename_i h1 h2
            have : w = u := h2.eq_of_length_le (by omega)
            exact absurd (this ▸ List.prefix_refl _) h1
          · grind
      have z : ((w :: L).length : Rat) = (L.length : Rat) + 1 := by simp
      rw [z]
      simp only [load, List.map_cons, List.sum_cons] at *
      grind
  have all : ∀ S, loads W u S ≤ (1 / 2) ^ (u.length + 1) * (1 - (1 / 2) ^ S) := by
    intro S
    induction S with
    | zero => simp only [loads, Rat.pow_zero]; grind
    | succ S ih =>
      have o := one S
      rw [half_add, Rat.pow_succ] at o
      simp only [loads]
      rw [Rat.pow_succ (1 / 2) S]
      grind
  intro S
  refine Rat.le_trans (all S) ?_
  have := Rat.mul_pos (half_pos (u.length + 1)) (half_pos S)
  grind

private theorem limit {W : Nat → List (List Bool)} {u : List Bool} (h : Free W u) :
    ∃ l : Nat → Bool, firstCells l u.length = u ∧ ∀ n, u.length ≤ n → Free W (firstCells l n) := by
  obtain ⟨next, hnext⟩ := Classical.axiomOfChoice (fun v : {v // Free W v} => free_step v.2)
  let seq : Nat → {v // Free W v} := fun n =>
    Nat.rec ⟨u, h⟩ (fun _ v => ⟨v.1 ++ [next v], hnext v⟩) n
  have len : ∀ n, (seq n).1.length = u.length + n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => change ((seq n).1 ++ [_]).length = _; simp [ih]; omega
  have mono : ∀ n d, (seq n).1 <+: (seq (n + d)).1 := by
    intro n d
    induction d with
    | zero => exact List.prefix_refl _
    | succ d ih => exact ih.trans (List.prefix_append _ _)
  let l : Nat → Bool := fun i => (seq (i + 1)).1.getD i false
  have val : ∀ n i, i < u.length + n → (seq n).1.getD i false = l i := by
    intro n i hi
    have get : ∀ {v w : List Bool}, v <+: w → i < v.length → v.getD i false = w.getD i false := by
      rintro v _ ⟨r, rfl⟩ hv
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hv]
    have a := get (mono n (i + 1)) (by have := len n; omega)
    have b := get (mono (i + 1) n) (by have := len (i + 1); omega)
    rw [a, Nat.add_comm n (i + 1), ← b]
  have word : ∀ n, firstCells l (u.length + n) = (seq n).1 := by
    intro n
    apply List.ext_getElem
    · simp [firstCells, len]
    · intro i h1 h2
      have := val n i (by rw [len] at h2; exact h2)
      simp only [firstCells, List.getElem_map, List.getElem_range]
      rw [← this]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  refine ⟨l, word 0, fun n hn => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [word d]
  exact (seq d).2

/-- **A null class can be avoided beside every finite left word.** -/
theorem avoid {A : (Int → Bool) → Prop} (hA : Null A) (u : List Bool) :
    ∃ l : Nat → Bool, firstCells l u.length = u ∧
      ∀ x : Int → Bool, (∀ n : Nat, x (-(n + 1)) = l n) → ¬ A x := by
  obtain ⟨N, W, small, mem⟩ := hA (u.length + 1)
  -- only the words of the right length matter
  let V : Nat → List (List Bool) := fun s => (W s).filter fun w => w.length == N s
  have small' : ∀ s, (V s).length * 2 ^ (s + 1 + (u.length + 1)) ≤ 2 ^ N s := fun s =>
    Nat.le_trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _)) (small s)
  have long : ∀ s w, w ∈ V s → u.length ≤ N s := by
    intro s w hw
    have p : 1 ≤ (V s).length := List.length_pos_of_mem hw
    have q := Nat.le_trans (Nat.mul_le_mul_right (2 ^ (s + 1 + (u.length + 1))) p) (small' s)
    rw [Nat.one_mul] at q
    have := (Nat.pow_le_pow_iff_right (by decide)).mp q
    omega
  obtain ⟨l, start, free⟩ := limit (free_start (N := N) (W := V) (u := u)
    (fun s w hw => by simpa using (List.mem_filter.mp hw).2) long small')
  refine ⟨l, start, fun x hx ax => ?_⟩
  obtain ⟨s, hs⟩ := mem x ax
  rw [leftCells_eq x l hx] at hs
  have hv : firstCells l (N s) ∈ V s := List.mem_filter.mpr ⟨hs, by simp [firstCells]⟩
  exact free_not_mem (free _ (long s _ hv)) s hv

/-- **Every finite left pattern can be continued to the left so that no right half makes the center
column eventually periodic.** -/
theorem every_left_pattern (u : List Bool) :
    ∃ l : Nat → Bool, firstCells l u.length = u ∧
      ∀ x : Int → Bool, (∀ n : Nat, x (-(n + 1)) = l n) →
        ¬ EventuallyPeriodic fun t => evol x t 0 :=
  avoid almost_every_left_half u

/-- The class of all rows is not null. -/
theorem all_rows_not_null : ¬ Null fun _ => True := by
  intro h
  obtain ⟨l, _, hl⟩ := avoid h []
  exact hl (fun p => l (-p - 1).toNat) (fun n => congrArg l (by omega)) trivial

/-! ## Contrast: rule 90 -/

/-- Rule 90: the new cell is the exclusive or of the two neighbors. -/
def evol90 (x : Int → Bool) : Nat → Int → Bool
  | 0, p => x p
  | t + 1, p => xor (evol90 x t (p - 1)) (evol90 x t (p + 1))

/-- For rule 90 EVERY left half has a right half (its mirror image) that keeps the center white for ever. -/
theorem rule90_mirror (l : Nat → Bool) :
    ∃ x : Int → Bool, (∀ n : Nat, x (-(n + 1)) = l n) ∧ ∀ t, evol90 x t 0 = false := by
  let x : Int → Bool := fun p => if p = 0 then false else l (p.natAbs - 1)
  have sym : ∀ t p, evol90 x t (-p) = evol90 x t p := by
    intro t
    induction t with
    | zero => intro p; simp only [evol90, x, Int.natAbs_neg, Int.neg_eq_zero]
    | succ t ih =>
      intro p
      simp only [evol90]
      rw [show -p - 1 = -(p + 1) by omega, show -p + 1 = -(p - 1) by omega, ih, ih, Bool.xor_comm]
  refine ⟨x, fun n => ?_, fun t => ?_⟩
  · have a : -((n : Int) + 1) ≠ 0 := by omega
    have b : (-((n : Int) + 1)).natAbs - 1 = n := by omega
    simp only [x, a, b, ite_false]
  · cases t with
    | zero => rfl
    | succ t =>
      have := sym t 1
      simp only [evol90]
      rw [show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega, this, Bool.xor_self]

end Ruliology.CellularAutomata.Rule30AlmostEveryLeft
