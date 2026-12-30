module

public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-!
# Forcing Rule 30 from the west against every eastern completion

For any cut -d and any allowance g(t) tending to infinity,
synchronized_program supplies dates before the target sequence is known.
One west chosen for that sequence works for every possible east.
All completions agree at every (t,p) satisfying 9(p+d) ≤ t or
9(p+d)+g(t)+20 ≤ 2t. At date T(i) the row on [-i,i] is the requested
patch. The construction uses the nine-black lemma of Rule30FiniteBlackRuns,
the Rule 30 inverse in the left argument, and a second guard beyond the
requested patch. The latter keeps agreement advancing while the west is
rewritten for the next request.

synchronized_universal interleaves a universal orbit with prescribed data.
All spatial and temporal words recur at shared dates, and the two colour
frequencies at each site have lower limit zero at common prefix lengths.
seed_shadow takes the prescribed data from the single-cell history.

For a given orbit, rich_iff, payloads_iff and remote_iff characterize
recurrent row universality by finite observations on the west alone.
The seed instances are conditional. No prize problem is resolved.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WestControl

open Rule30Jen (rule EventuallyPeriodic)
open Rule30Realization (evol)
open Rule30ZeroBoundaryBarriers (evol_succ evol_restart evol_local)

abbrev Row := Int → Bool

/-- The phase with a black cell at the endpoint b. -/
def stripe (b p : Int) : Bool := decide ((b - p) % 2 = 0)

def Guard (x : Row) (a b : Int) : Prop :=
  ∀ p, a ≤ p → p ≤ b → x p = stripe b p

def SameWest (x y : Row) (b : Int) : Prop := ∀ p, p ≤ b → x p = y p

theorem stripe_shift (b p : Int) : stripe (b+2) p = stripe b p := by
  simp only [stripe, decide_eq_decide]
  omega

theorem stripe_black (b : Int) : stripe b b = true := by simp [stripe]

theorem stripe_update (b p : Int) (c : Bool) (hp0 : p ≤ b) (hc : p < b → c = stripe b (p+1)) :
    rule (stripe b (p-1)) (stripe b p) c = stripe b p := by
  by_cases h : (b - p) % 2 = 0
  · have h' : (b - (p - 1)) % 2 ≠ 0 := by omega
    simp [rule, stripe, h, h']
  · by_cases hp : p < b
    · have hl : (b - (p - 1)) % 2 = 0 := by omega
      have hr : (b - (p + 1)) % 2 = 0 := by omega
      simp [rule, stripe, h, hl, hr, hc hp]
    · omega

/-- The rightmost black cell masks the entire unknown east. -/
theorem hold {x : Row} {a b : Int} (g : Guard x a b) (t : Nat) :
    Guard (evol x t) (a+t) b := by
  induction t with
  | zero => simpa [Guard, evol] using g
  | succ t ih =>
    intro p hp hb
    rw [evol_succ, ih (p-1) (by omega) (by omega), ih p (by omega) hb]
    exact stripe_update b p _ hb (fun h => ih (p+1) (by omega) (by omega))

theorem mask_step {x y : Row} {b : Int} (h : SameWest x y b)
    (hb : x b = true) : SameWest (evol x 1) (evol y 1) b := by
  intro p hp
  simp only [evol, rule, ← h (p-1) (by omega), ← h p hp]
  by_cases he : p = b
  · subst p
    simp [hb]
  · rw [h (p+1) (by omega)]

theorem keep {x y : Row} {a b : Int} (g : Guard x a b)
    (h : SameWest x y b) (t : Nat) (ht : a+t ≤ b+1) :
    SameWest (evol x t) (evol y t) b := by
  induction t with
  | zero => exact h
  | succ t ih =>
    have hb := (hold g t b (by omega) (by omega)).trans (stripe_black b)
    intro p hp
    have hh := mask_step (ih (by omega)) hb p hp
    simpa only [evol_restart] using hh

theorem gain {x : Row} {a b : Int} (g : Guard x a b) (len : a+8 ≤ b) :
    Guard (evol x 9) (a+9) (b+2) := by
  have h := Rule30FiniteBlackRuns.nine_black x 0 b (fun s hs => by
    rw [Nat.zero_add]
    exact (hold g s b (by omega) (by omega)).trans (stripe_black b))
  intro p hp hb
  by_cases h0 : p ≤ b
  · rw [stripe_shift]
    exact hold g 9 p (by omega) h0
  rcases (show p = b+1 ∨ p = b+2 by omega) with rfl | rfl
  · rw [h.1]
    have hn : (b+2 - (b+1)) % 2 ≠ 0 := by omega
    exact (decide_eq_false hn).symm
  · rw [h.2, stripe_black]

/-- One block of nine ticks expands agreement by two. -/
theorem gain_agree {x y : Row} {a b : Int} (g : Guard x a b)
    (len : a+8 ≤ b) (h : SameWest x y b) :
    SameWest (evol x 9) (evol y 9) (b+2) := by
  have gy : Guard y a b := fun p hp hb => (h p hb).symm.trans (g p hp hb)
  intro p hp
  by_cases h0 : p ≤ b
  · exact keep g h 9 (by omega) p h0
  · exact (gain g len p (by omega) hp).trans (gain gy len p (by omega) hp).symm

/-- At any time t ≥ 9k+2, a guard of length t−2k protects the west through b+2k. -/
theorem transport {x y : Row} {a b : Int} (g : Guard x a b)
    (h : SameWest x y b) (k t : Nat) (ht : 9*k+2 ≤ t)
    (hw : a+t ≤ b+2*k+1) : SameWest (evol x t) (evol y t) (b+2*k) := by
  induction k generalizing x y a b t with
  | zero =>
    rw [show b+2*((0:Nat):Int) = b by omega]
    exact keep g h t (by omega)
  | succ k ih =>
    have len : a+8 ≤ b := by omega
    have hh := ih (gain g len) (gain_agree g len h) (t-9) (by omega) (by omega)
    intro p hp
    have hv := hh p (by omega)
    rw [evol_restart, evol_restart, show 9+(t-9) = t by omega] at hv
    exact hv

/-! ## Solving for the data west of a prescribed right tail -/

/-- Reconstruct one earlier row to the left of b. The first two entries are
at b+1 and b. The two later inputs of each OR have already been read. -/
def scan (R y : Row) (b : Int) : Nat → Bool
  | 0 => R (b+1)
  | 1 => R b
  | n+2 => xor (y (b-n)) (scan R y b (n+1) || scan R y b n)

def parent (R y : Row) (b : Int) : Row :=
  fun p => if b ≤ p then R p else scan R y b (b+1-p).toNat

theorem parent_pos (R y : Row) (b : Int) (n : Nat) :
    parent R y b (b+1-n) = scan R y b n := by
  match n with
  | 0 => simp [parent, scan]
  | 1 => simp [parent, scan]
  | n+2 =>
    unfold parent
    rw [ite_eq_right (by omega), show (b+1 - (b+1-((n+2:Nat):Int))).toNat = n+2 by omega]

theorem parent_step (R y : Row) (b p : Int) (hp : p ≤ b) :
    evol (parent R y b) 1 p = y p := by
  let n := (b-p).toNat
  have hn : p = b - n := by dsimp [n]; omega
  rw [evol_succ]
  simp only [evol, rule]
  rw [show p-1 = b+1-((n+2:Nat):Int) by omega, parent_pos,
    show p+1 = b+1-n by omega, parent_pos,
    show p = b+1-((n+1:Nat):Int) by omega, parent_pos, scan]
  rw [Rule30Realization.xor_xor_cancel]
  congr 1
  omega

theorem east_fixed {x r : Row} {a : Int} (h : ∀ p, a < p → x p = r p)
    (t : Nat) (p : Int) (hp : a + t < p) : evol x t p = evol r t p :=
  evol_local (a := p-t) (b := p+t) (fun q hq _ => h q (by omega)) t p (by omega) (by omega)

/-- The leftmost variable of every output supplies one free input bit. -/
theorem prescribe (t : Nat) (b : Int) (R y : Row) :
    ∃ x : Row, (∀ p, b-t < p → x p = R p) ∧ SameWest (evol x t) y b := by
  induction t generalizing b y with
  | zero =>
    exact ⟨fun p => if p ≤ b then y p else R p,
      fun p hp => ite_eq_right (by omega), fun p hp => ite_eq_left hp⟩
  | succ t ih =>
    let z := parent (evol R t) y b
    obtain ⟨x, hx, hz⟩ := ih (b-1) z
    refine ⟨x, fun p hp => hx p (by omega), ?_⟩
    have he : evol x t = z := by
      funext p
      by_cases h : p ≤ b-1
      · exact hz p h
      · rw [east_fixed hx t p (by omega)]
        dsimp [z, parent]
        rw [ite_eq_left (by omega)]
    intro p hp
    rw [← evol_restart x t 1 p]
    change evol (evol x t) 1 p = _
    rw [he]
    exact parent_step _ _ _ _ hp

/-- A whole prescribed output half-line is attainable with one choice of the
west that works against *every* choice strictly east of b. -/
theorem force_half (b : Int) (k t : Nat) (ht : 9*k+2 ≤ t) (target : Row) :
    ∃ x : Row, Guard x (b+2*k-t+1) b ∧
      ∀ y : Row, SameWest y x b → SameWest (evol y t) target (b+2*k) := by
  obtain ⟨x, hx, hx'⟩ := prescribe t (b+2*k) (stripe b) target
  have g : Guard x (b+2*k-t+1) b := fun p hp _ => hx p (by omega)
  refine ⟨x, g, ?_⟩
  intro y he p hp
  exact ((transport g (x := x) (y := y) (fun q hq => (he q hq).symm)
    k t ht (by omega)) p hp).symm.trans (hx' p hp)

/-- The finite form. Only the cells from l−t to b need to be set. Both
infinite tails are allowed to vary, independently and arbitrarily. -/
theorem force_patch_guard (l b : Int) (k t : Nat) (ht : 9*k+2 ≤ t) (target : Row) :
    ∃ x : Row, Guard x (b+2*k-t+1) b ∧ ∀ y : Row, (∀ p, l-t ≤ p → p ≤ b → y p = x p) →
      ∀ p, l ≤ p → p ≤ b+2*k → evol y t p = target p := by
  obtain ⟨x, g, h⟩ := force_half b k t ht target
  refine ⟨x, g, ?_⟩
  intro y hy p hl hr
  let z : Row := fun q => if q < l-t then x q else y q
  have hz : SameWest z x b := by
    intro q hq
    dsimp [z]
    split
    · rfl
    · exact hy q (by omega) hq
  have he : evol y t p = evol z t p :=
    evol_local (a := l-t) (b := p+t) (fun q hq _ => (ite_eq_right (by omega : ¬ q < l-t)).symm)
      t p (by omega) (by omega)
  exact he.trans (h z hz p hr)

theorem force_patch (l b : Int) (k t : Nat) (ht : 9*k+2 ≤ t) (target : Row) :
    ∃ x : Row, ∀ y : Row, (∀ p, l-t ≤ p → p ≤ b → y p = x p) →
      ∀ p, l ≤ p → p ≤ b+2*k → evol y t p = target p := by
  obtain ⟨x, _, h⟩ := force_patch_guard l b k t ht target
  exact ⟨x, h⟩

/-! ## Countably many requests with the same west

Each request is about a family of possible rows, so that the time witnessing a
request is common to the family. A request must pass to smaller families.
-/

abbrev Family := Row → Prop
abbrev Request := Family → Prop

def Cylinder (a b : Int) (x : Row) : Family :=
  fun y => ∀ p, a ≤ p → p ≤ b → y p = x p

structure Forcible (P : Request) : Prop where
  mono : ∀ {A B : Family}, (∀ y, A y → B y) → P B → P A
  hit : ∀ b : Int, ∃ a : Int, a ≤ b ∧ ∃ x : Row, P (Cylinder a b x)

theorem join {P Q : Request} (hP : Forcible P) (hQ : Forcible Q) :
    Forcible (fun A => P A ∧ Q A) := by
  refine ⟨fun h h' => ⟨hP.mono h h'.1, hQ.mono h h'.2⟩, ?_⟩
  intro b
  obtain ⟨a, ha, x, hx⟩ := hP.hit b
  obtain ⟨c, hc, z, hz⟩ := hQ.hit (a-1)
  refine ⟨c, by omega, fun p => if a ≤ p then x p else z p, ?_, ?_⟩
  · apply hP.mono _ hx
    intro y hy p h1 h2
    exact (hy p (by omega) h2).trans (ite_eq_left h1)
  · apply hQ.mono _ hz
    intro y hy p h1 h2
    exact (hy p h1 (by omega)).trans (ite_eq_right (by omega))

theorem finite_requests {α : Type} (P : α → Request) (h : ∀ u, Forcible (P u))
    (L : List α) : Forcible (fun A => ∀ u ∈ L, P u A) := by
  induction L with
  | nil =>
    exact ⟨fun _ _ u hu => by simp at hu, fun b =>
      ⟨b, by omega, fun _ => false, fun u hu => by simp at hu⟩⟩
  | cons u L ih =>
    have hj := join (h u) ih
    have he : (fun A => ∀ v ∈ u::L, P v A) = (fun A => P u A ∧ ∀ v ∈ L, P v A) := by
      funext A
      simp
    rw [he]
    exact hj

/-- Fulfil a countable schedule by assigning disjoint finite intervals,
each strictly west of the previous one. -/
theorem schedule (P : Nat → Request) (hP : ∀ n, Forcible (P n)) (b : Int) :
    ∃ x : Row, ∀ n, P n (fun y => SameWest y x b) := by
  classical
  let left (n : Nat) (d : Int) := Classical.choose ((hP n).hit d)
  have H (n : Nat) (d : Int) :
      left n d ≤ d ∧ ∃ x : Row, P n (Cylinder (left n d) d x) :=
    Classical.choose_spec ((hP n).hit d)
  let edge : Nat → Int := Nat.rec b (fun n d => left n d - 1)
  have step (n : Nat) : edge (n+1) = left n (edge n) - 1 := rfl
  have decrease (i j : Nat) (h : i ≤ j) : edge j ≤ edge i := by
    induction j with
    | zero => have : i = 0 := by omega
              subst i
              exact Int.le_refl _
    | succ j ih =>
      by_cases heq : i = j+1
      · subst i
        exact Int.le_refl _
      have hj := ih (by omega)
      have := (H j (edge j)).1
      rw [step]
      omega
  let w (n : Nat) := Classical.choose (H n (edge n)).2
  let owns (i : Nat) (p : Int) := edge (i+1) < p ∧ p ≤ edge i
  have unique {p : Int} {i j : Nat} (hi : owns i p) (hj : owns j p) : i = j := by
    unfold owns at *
    by_cases h : i < j
    · have := decrease (i+1) j h
      omega
    by_cases h' : j < i
    · have := decrease (j+1) i h'
      omega
    omega
  let _ : ∀ p : Int, Decidable (∃ i : Nat, owns i p) := fun _ => Classical.propDecidable _
  let x : Row := fun (p : Int) =>
    if g : ∃ i : Nat, owns i p then w (Classical.choose g) p else false
  refine ⟨x, fun n => ?_⟩
  have hw : P n (Cylinder (left n (edge n)) (edge n) (w n)) :=
    Classical.choose_spec (H n (edge n)).2
  apply (hP n).mono _ hw
  intro y hy p h1 h2
  have hn : owns n p := ⟨by rw [step]; omega, h2⟩
  have g : ∃ i, owns i p := ⟨n, hn⟩
  have hn0 : edge n ≤ b := decrease 0 n (Nat.zero_le _)
  rw [hy p (by omega)]
  dsimp only [x]
  rw [dite_eq_left g, unique (Classical.choose_spec g) hn]

/-- A target may grow to the west as fast as desired as a function of
its appointment time. It needs only a fixed eastern endpoint. -/
def Visit (r : Int) (l : Nat → Int) (z : Row) (N : Nat) : Request :=
  fun A => ∃ t : Nat, N ≤ t ∧ ∀ y, A y → ∀ p, l t ≤ p → p ≤ r → evol y t p = z p

theorem visit (r : Int) (l : Nat → Int) (z : Row) (N : Nat) :
    Forcible (Visit r l z N) := by
  constructor
  · rintro A B h ⟨t, ht, he⟩
    exact ⟨t, ht, fun y hy => he y (h y hy)⟩
  · intro b
    let k := (r-b).toNat
    let t := 9*k+2+N
    have hr : r ≤ b+2*(k:Int) := by dsimp [k]; omega
    obtain ⟨x,h⟩ := force_patch (l t) b k t (by dsimp [t]; omega) z
    refine ⟨min b (l t - t), by omega, x, t, by dsimp [t]; omega, ?_⟩
    intro y hy p hp hq
    exact h y (fun q h1 h2 => hy q (by omega) h2) p hp (by omega)

/-! ## Every finite patch and both extremes of the time average -/

def RowsOften (A : Family) : Prop :=
  ∀ (r N : Nat) (z : Row), ∃ t : Nat, N ≤ t ∧
    ∀ y, A y → ∀ p : Int, -(r:Int) ≤ p → p ≤ r → evol y t p = z p

def WordsOften (A : Family) : Prop :=
  ∀ (p : Int) (m N : Nat) (w : Nat → Bool), ∃ t : Nat, N ≤ t ∧
    ∀ y, A y → ∀ i, i < m → evol y (t+i) p = w i

/-- A run starting at t lasts at least a prescribed multiple of t+1. -/
def LongRuns (A : Family) : Prop :=
  ∀ (p : Int) (c : Bool) (K N : Nat), ∃ t : Nat, N ≤ t ∧
    ∀ y, A y → ∀ i, i < K*(t+1) → evol y (t+i) p = c

def ReadRow (n : Nat) (w : List Bool) : Row :=
  fun p => w.getD (p+n).toNat false

theorem code_row (z : Row) (n : Nat) :
    ∃ w ∈ Rule30Jen.allLists (2*n+1),
      ∀ p : Int, -(n:Int) ≤ p → p ≤ n → ReadRow n w p = z p := by
  let w := (List.range (2*n+1)).map (fun i : Nat => z ((i:Int)-n))
  have hmem := Rule30Jen.mem_allLists w
  have hw : w.length = 2*n+1 := by simp [w]
  rw [hw] at hmem
  refine ⟨w, hmem, ?_⟩
  intro p h1 h2
  have hi : (p+n).toNat < 2*n+1 := by omega
  simp [ReadRow, w, List.getD_eq_getElem?_getD, List.getElem?_range hi,
    Int.toNat_of_nonneg (by omega : 0 ≤ p+(n:Int))]

def Dwell (n : Nat) (r : Int) :=
  Visit r (fun t => -(n:Int) - (n*(t+1) : Nat)) (stripe r) n

def Batch (n : Nat) : Request := fun A =>
  (∀ w ∈ Rule30Jen.allLists (2*n+1), Visit n (fun _ => -(n:Int)) (ReadRow n w) n A) ∧
    Dwell n (2*n) A ∧ Dwell n (2*n+1) A

theorem batch (n : Nat) : Forcible (Batch n) :=
  join (finite_requests _ (fun w => visit n (fun _ => -(n:Int)) (ReadRow n w) n)
    (Rule30Jen.allLists (2*n+1))) (join (visit _ _ _ _) (visit _ _ _ _))

theorem rows_of_batches {A : Family} (h : ∀ n, Batch n A) : RowsOften A := by
  intro r N z
  let n := max r N
  obtain ⟨w, hw, hz⟩ := code_row z n
  obtain ⟨t, ht, he⟩ := (h n).1 w hw
  refine ⟨t, by omega, ?_⟩
  intro y hy p h1 h2
  exact (he y hy p (by dsimp; omega) (by omega)).trans (hz p (by omega) (by omega))

theorem runs_of_batches {A : Family} (h : ∀ n, Batch n A) : LongRuns A := by
  intro p c K N
  let n := K+N+p.natAbs
  have hn : K ≤ n := by dsimp [n]; omega
  have hp : -(n:Int) ≤ p ∧ p ≤ n := by dsimp [n]; omega
  have hr : ∃ r, p ≤ r ∧ stripe r p = c ∧ Dwell n r A := by
    by_cases hd : stripe (2*n) p = c
    · exact ⟨2*n, by omega, hd, (h n).2.1⟩
    · refine ⟨2*n+1, by omega, ?_, (h n).2.2⟩
      cases c <;> simp [stripe] at hd ⊢ <;> omega
  obtain ⟨r, hpr, he, t, ht, hz⟩ := hr
  refine ⟨t, by dsimp [n] at ht; omega, ?_⟩
  intro y hy i hi
  have hi' := Nat.mul_le_mul_right (t+1) hn
  have g : Guard (evol y t) (-(n:Int) - (n*(t+1) : Nat)) r := hz y hy
  rw [← evol_restart y t i p]
  exact (hold g i p (by omega) hpr).trans he

theorem words_of_rows {A : Family} (h : RowsOften A) : WordsOften A := by
  intro p m N w
  let r := m+p.natAbs
  let x := Rule30Realization.conf (fun _ => false) w
  let z : Row := fun q => x (q-p)
  obtain ⟨t, ht, hz⟩ := h r N z
  refine ⟨t, ht, ?_⟩
  intro y hy i hi
  have H := evol_local (a := -(r:Int)) (b := r) (x := z) (x' := evol y t)
    (hz y hy) i p (by dsimp [r]; omega) (by dsimp [r]; omega)
  have S := Rule30ZeroBoundaryBarriers.evol_shift_all (x := x) (x' := z) (d := p)
    (fun q => by dsimp [z]; rw [show q+p-p=q by omega]) i 0
  rw [Int.zero_add] at S
  rw [← evol_restart y t i p]
  exact H.trans (S.trans ((Rule30Realization.realize (fun _ => false) w).2 i))

/-- The west is chosen once, before the entire complementary half-line.
Times of observation are shared by all completions. -/
theorem universal_west (b : Int) :
    ∃ x : Row, RowsOften (fun y => SameWest y x b) ∧
      WordsOften (fun y => SameWest y x b) ∧ LongRuns (fun y => SameWest y x b) := by
  obtain ⟨x, h⟩ := schedule Batch batch b
  have hr := rows_of_batches h
  exact ⟨x, hr, words_of_rows hr, runs_of_batches h⟩

theorem no_period {A : Family} (h : WordsOften A) {y : Row} (hy : A y) (p : Int) :
    ¬ EventuallyPeriodic (fun t => evol y t p) := by
  rintro ⟨N, P, hp, hper⟩
  obtain ⟨t, ht, he⟩ := h p (P+1) N (fun i => decide (i = 0))
  have h1 := he y hy 0 (by omega)
  have h2 := he y hy P (by omega)
  have hP : P ≠ 0 := by omega
  simp at h1
  simp [hP, hper t ht, h1] at h2

/-- Number of observations of a specified colour before time n. -/
def count (y : Row) (p : Int) (c : Bool) (n : Nat) :=
  ((List.range n).filter (fun t => evol y t p == c)).length

theorem count_run (y : Row) (p : Int) (c : Bool) (t L : Nat)
    (h : ∀ i, i < L → evol y (t+i) p = (!c)) :
    count y p c (t+L) ≤ t := by
  induction L with
  | zero =>
    simpa [count] using List.length_filter_le (fun s => evol y s p == c) (List.range t)
  | succ L ih =>
    have he := h L (by omega)
    have hi := ih (fun i h1 => h i (by omega))
    rw [show t + (L+1) = (t+L)+1 by omega]
    unfold count
    rw [List.range_succ, List.filter_append]
    cases c <;> simp [he] <;> exact hi

/-- Every colour's frequency is below 1/K at common, arbitrarily late
prefix lengths (K positive). This is equivalent to the two extremes. -/
def Extremes (A : Family) : Prop :=
  ∀ (p : Int) (c : Bool) (K N : Nat), ∃ n : Nat, N < n ∧
    ∀ y, A y → K * count y p c n < n

theorem extremes_of_runs {A : Family} (h : LongRuns A) : Extremes A := by
  intro p c K N
  obtain ⟨t, ht, he⟩ := h p (!c) (K+1) N
  have hs : (K+1)*(t+1) = K*t+K+t+1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  refine ⟨t+(K+1)*(t+1), by omega, ?_⟩
  intro y hy
  have hc := count_run y p c t ((K+1)*(t+1)) (he y hy)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left K hc) (by omega)

/-- Any cut b, one west, all eastern completions and every column.
Every temporal word recurs at common times, every spatial patch recurs
at common times, and each colour has lower density zero at common scales. -/
theorem universal_extremes (b : Int) :
    ∃ x : Row, RowsOften (fun y => SameWest y x b) ∧
      WordsOften (fun y => SameWest y x b) ∧ Extremes (fun y => SameWest y x b) ∧
      ∀ y : Row, SameWest y x b → ∀ p, ¬ EventuallyPeriodic (fun t => evol y t p) := by
  obtain ⟨x, hr, hw, hl⟩ := universal_west b
  exact ⟨x, hr, hw, extremes_of_runs hl, fun _ hy p => no_period hw hy p⟩

/-! ## Testing only one side of an orbit -/

/-- Full vocabulary ending at one fixed cut. A single appearance of each
word suffices and the dates are unrestricted. -/
def Rich (x : Row) (b : Int) : Prop :=
  ∀ (a : Int) (z : Row), ∃ s, Cylinder a b z (evol x s)

/-- A single occurrence at a western cut buys arbitrary lateness for the
observed target, because the transport time itself can be chosen large. -/
theorem rich_iff (x : Row) (b : Int) :
    Rich x b ↔ RowsOften (fun y => y = x) := by
  constructor
  · intro h r N z
    obtain ⟨a, _, u, t, ht, he⟩ :=
      (visit r (fun _ => -(r:Int)) z N).hit b
    obtain ⟨s, hs⟩ := h a u
    refine ⟨s+t, by omega, ?_⟩
    intro y hy p hp hq
    change y = x at hy
    subst y
    rw [← evol_restart x s t p]
    exact he (evol x s) hs p hp hq
  · intro h a z
    obtain ⟨s, _, he⟩ := h (a.natAbs + b.natAbs) 0 z
    exact ⟨s, fun p hp hq => he x rfl p (by omega) (by omega)⟩

/-- A sufficient condition on the actual single-seed rows. This does not
prove that the hypothesis holds. -/
theorem seed_criterion (b : Int)
    (h : ∀ (a : Int) (z : Row), ∃ s, ∀ p, a ≤ p → p ≤ b → Rule30Jen.cell s p = z p) :
    Rule30Prize.Problem1 := by
  have hr : Rich Rule30Realization.seed b := by
    intro a z
    obtain ⟨s, hs⟩ := h a z
    refine ⟨s, ?_⟩
    intro p hp hq
    rw [Rule30Realization.evol_seed]
    exact hs p hp hq
  have hw := words_of_rows ((rich_iff _ b).mp hr)
  have hn := no_period hw (y := Rule30Realization.seed) rfl 0
  change ¬ EventuallyPeriodic (fun t => Rule30Jen.cell t 0)
  simpa only [Rule30Realization.evol_seed] using hn

/-! ## A sparse family of tests on the actual seed

With k = floor(r/2) + 1 the tested window ends at -1 or -2.
Only the 2r+1 bits immediately to the left of the guard vary.
-/

def depth (r : Nat) : Nat := r/2 + 1
def cut (r : Nat) : Int := (r:Int) - 2*(depth r : Int)
def delay (r : Nat) : Nat := 9*depth r + 2

theorem cut_pair (r : Nat) : cut r = -1 ∨ cut r = -2 := by
  unfold cut depth
  omega

/-- At radius r, the window [-r-delay,cut] consists of 2r+1 free
cells and a guard of 7*depth+2 cells ending at the cut. -/
def Payloads (x : Row) (r : Nat) : Prop :=
  ∀ z : Row, Guard z ((r:Int)-delay r+1) (cut r) →
    ∃ s, Cylinder (-(r:Int)-delay r) (cut r) z (evol x s)

theorem payloads_force (x : Row) (r : Nat) (h : Payloads x r) (v : Row) :
    ∃ s, ∀ p, -(r:Int) ≤ p → p ≤ r → evol x (s + delay r) p = v p := by
  have he : cut r + 2*(depth r : Int) = r := by unfold cut; omega
  obtain ⟨z, g, hz⟩ := force_patch_guard (-(r:Int)) (cut r) (depth r) (delay r)
    (Nat.le_refl _) v
  rw [he] at g hz
  obtain ⟨s, hs⟩ := h z g
  refine ⟨s, ?_⟩
  intro p hp hq
  rw [← evol_restart x s (delay r)]
  exact hz _ hs p hp hq

/-- Testing at an unbounded set of radii is equivalent to recurrent
spatial universality. There is no recurrence assumption on the tests. -/
theorem payloads_iff (x : Row) :
    (∀ R : Nat, ∃ r, R ≤ r ∧ Payloads x r) ↔ RowsOften (fun y => y = x) := by
  constructor
  · intro h n N z
    obtain ⟨r, hr, ha⟩ := h (n+N)
    obtain ⟨s, hs⟩ := payloads_force x r ha z
    refine ⟨s+delay r, by unfold delay depth; omega, ?_⟩
    intro y hy p hp hq
    change y = x at hy
    subst y
    exact hs p (by omega) (by omega)
  · intro h r
    refine ⟨r, Nat.le_refl _, ?_⟩
    intro z _
    exact ((rich_iff x (cut r)).mpr h) _ z

theorem seed_payloads (h : ∀ R : Nat, ∃ r, R ≤ r ∧ Payloads Rule30Realization.seed r) :
    Rule30Prize.Problem1 := by
  have hr := (payloads_iff _).mp h
  have hn := no_period (words_of_rows hr) (y := Rule30Realization.seed) rfl 0
  change ¬ EventuallyPeriodic (fun t => Rule30Jen.cell t 0)
  simpa only [Rule30Realization.evol_seed] using hn

/-- Repeated binary thinning, using arbitrarily large indices. -/
def Often (S : Nat → Prop) := ∀ N, ∃ j, N ≤ j ∧ S j

theorem refine_bit {S : Nat → Prop} (h : Often S) (f : Nat → Bool) :
    ∃ c, Often (fun j => S j ∧ f j = c) := by
  by_cases h0 : Often (fun j => S j ∧ f j = false)
  · exact ⟨false, h0⟩
  · refine ⟨true, ?_⟩
    intro n
    apply Classical.byContradiction
    intro hn
    apply h0
    intro m
    obtain ⟨i, hi, hs⟩ := h (max m n)
    refine ⟨i, by omega, hs, ?_⟩
    cases he : f i with
    | false => rfl
    | true => exact False.elim (hn ⟨i, by omega, hs, he⟩)

theorem west_limit (b : Int) (v : Nat → Row) :
    ∃ x : Row, ∀ (a : Int) (N : Nat), ∃ n, N ≤ n ∧ Cylinder a b x (v n) := by
  classical
  let S := {s : Nat → Prop // Often s}
  let next (i : Nat) (s : S) := refine_bit s.property (fun j => v j (b-i))
  let family : Nat → S := Nat.rec ⟨fun _ => True, fun n => ⟨n, by omega, trivial⟩⟩
    (fun i s => ⟨_, Classical.choose_spec (next i s)⟩)
  let x : Row := fun p => Classical.choose (next (b-p).toNat (family (b-p).toNat))
  have hits (i j : Nat) (hj : (family i).val j) :
      ∀ p, b-i < p → p ≤ b → v j p = x p := by
    induction i with
    | zero => intro p hp hq; omega
    | succ i ih =>
      change (family i).val j ∧ v j (b-i) = Classical.choose (next i (family i)) at hj
      intro p hp hq
      by_cases h : b-i < p
      · exact ih hj.1 p h hq
      · have e : p = b-i := by omega
        subst p
        dsimp only [x]
        rw [show (b - (b - (i:Int))).toNat = i by omega]
        exact hj.2
  refine ⟨x, ?_⟩
  intro a N
  obtain ⟨n, hn, hf⟩ := (family ((b-a).toNat+1)).property N
  exact ⟨n, hn, fun p hp hq => hits ((b-a).toNat+1) n hf p (by omega) hq⟩

/-! ## Programming a moving boundary

A phase starts with agreement up to 'edge'. The cells through 'free' are
available for the next request. Those strictly between 'free' and 'edge',
including 'edge', carry data chosen earlier. A finite guard at the right
end insulates all of this from the unspecified part of the row.
-/

structure Phase where
  edge : Int
  free : Int
  blocks : Nat
  data : Row

def Phase.ticks (P : Phase) : Nat := 9 * P.blocks + 2
def Phase.base (P : Phase) : Int := P.edge - 7 * P.blocks - 1
def Phase.matchesRow (P : Phase) (y : Row) : Prop :=
  ∀ p, P.free < p → p ≤ P.edge → y p = P.data p
def Phase.ready (P : Phase) (y : Row) : Prop :=
  P.matchesRow y ∧ Guard y P.base P.edge

/-- The first inequality pays for agreement against the unknown east.
The second leaves enough unassigned inputs to encode the entire next west. -/
def Phase.feeds (P Q : Phase) : Prop :=
  Q.edge ≤ P.edge + 2 * P.blocks ∧ Q.edge ≤ P.free + P.ticks ∧
  ∀ p, P.base ≤ p → P.free < p → p ≤ P.edge → P.data p = stripe P.edge p

theorem phase_step {P Q : Phase} (h : P.feeds Q) (z : Row) :
    ∃ v : Row, P.matchesRow v ∧ ∀ y, SameWest y v P.edge →
      P.ready y ∧ SameWest (evol y P.ticks) z Q.edge := by
  obtain ⟨h1,h2,h3⟩ := h
  let tail : Row := fun p => if P.free < p then P.data p else stripe P.edge p
  obtain ⟨v, hv, hz⟩ := prescribe P.ticks Q.edge tail z
  have hm : P.matchesRow v := fun p hp _ => (hv p (by omega)).trans (ite_eq_left hp)
  have ht : Q.edge - P.ticks < P.base := by
    unfold Phase.ticks Phase.base
    omega
  have g : Guard v P.base P.edge := by
    intro p hp hq
    rw [hv p (by omega)]
    dsimp only [tail]
    split
    · exact h3 p hp (by assumption) hq
    · rfl
  refine ⟨v, hm, ?_⟩
  intro y hy
  have gy : Guard y P.base P.edge := fun p hp hq => (hy p hq).trans (g p hp hq)
  refine ⟨⟨fun p hp hq => (hy p hq).trans (hm p hp hq), gy⟩, ?_⟩
  intro p hp
  exact (transport gy hy P.blocks P.ticks (Nat.le_refl _)
    (by unfold Phase.base Phase.ticks; omega) p (by omega)).trans (hz p hp)

abbrev Plan := Nat → Phase

def elapsed (W : Plan) : Nat → Nat
  | 0 => 0
  | i+1 => elapsed W i + (W i).ticks

theorem elapsed_succ (W : Plan) (i : Nat) :
    elapsed W (i+1) = elapsed W i + (W i).ticks := rfl

theorem finite_program (W : Plan) (f : ∀ i, (W i).feeds (W (i+1)))
    (n : Nat) (z : Row) (hz : (W n).matchesRow z) :
    ∃ x : Row, ∀ y, SameWest y x (W 0).edge →
      (∀ i, i < n → (W i).ready (evol y (elapsed W i))) ∧
      SameWest (evol y (elapsed W n)) z (W n).edge := by
  induction n generalizing z with
  | zero => exact ⟨z, fun _ h => ⟨fun i hi => by omega, h⟩⟩
  | succ n ih =>
    obtain ⟨v, hv, H⟩ := phase_step (f n) z
    obtain ⟨x, hx⟩ := ih v hv
    refine ⟨x, ?_⟩
    intro y hy
    obtain ⟨past, at_n⟩ := hx y hy
    obtain ⟨here, next⟩ := H _ at_n
    constructor
    · intro i hi
      by_cases h : i < n
      · exact past i h
      · have : i = n := by omega
        exact this.symm ▸ here
    · intro p hp
      rw [elapsed_succ, ← evol_restart y (elapsed W n) (W n).ticks]
      exact next p hp

theorem common_program (W : Plan) (f : ∀ i, (W i).feeds (W (i+1))) :
    ∃ x : Row, ∀ y, SameWest y x (W 0).edge → ∀ i, (W i).ready (evol y (elapsed W i)) := by
  classical
  let F (n : Nat) := finite_program W f n (W n).data (fun _ _ _ => rfl)
  let v (n : Nat) := Classical.choose (F n)
  obtain ⟨x, hx⟩ := west_limit (W 0).edge v
  refine ⟨x, ?_⟩
  intro y hy i
  let a := min (W i).free (W i).base - elapsed W i
  obtain ⟨n, hn, hw⟩ := hx a (i+1)
  let z : Row := fun q => if q ≤ (W 0).edge then v n q else y q
  have hz : SameWest z (v n) (W 0).edge := fun _ h => ite_eq_left h
  have ha (q : Int) (hq : a ≤ q) : y q = z q := by
    dsimp only [z]
    split
    · rename_i he
      exact (hy q he).trans (hw q hq he).symm
    · rfl
  have H := ((Classical.choose_spec (F n)) z hz).1 i (by omega)
  have agree (p : Int) (hp : min (W i).free (W i).base ≤ p) :
      evol y (elapsed W i) p = evol z (elapsed W i) p :=
    evol_local (a := a) (b := p + elapsed W i) (fun q h _ => ha q h)
      (elapsed W i) p (by dsimp [a]; omega) (by omega)
  exact ⟨fun p hp hq => (agree p (by omega)).trans (H.1 p hp hq),
    fun p hp hq => (agree p (by omega)).trans (H.2 p hp hq)⟩
/-- During a guard interval, agreement advances by two every nine ticks
after the first two ticks, including the original cut at every tick. -/
theorem during {x y : Row} {a b : Int} {k s : Nat} (h : SameWest x y b)
    (g : Guard x a b) (hw : a+7*k+1 = b) (hs : s ≤ 9*k+2)
    (p : Int) (hp : 9*(p-b) ≤ (s:Int) ∨ 9*(p-b) ≤ 2*(s:Int)-16) :
    evol x s p = evol y s p := by
  induction k generalizing x y a b s with
  | zero => exact keep g h s (by omega) p (by omega)
  | succ k ih =>
    by_cases he : s < 9
    · exact keep g h s (by omega) p (by omega)
    · have hw' : a+8 ≤ b := by omega
      have hi := ih (s := s-9) (gain_agree g hw' h) (gain g hw')
        (by omega) (by omega) (by omega)
      rw [evol_restart, evol_restart, show 9+(s-9) = s by omega] at hi
      exact hi

theorem elapsed_cover (W : Plan) (t : Nat) :
    ∃ i, elapsed W i ≤ t ∧ t < elapsed W (i+1) := by
  induction t with
  | zero => exact ⟨0, Nat.le_refl _, by rw [elapsed_succ]; unfold Phase.ticks; omega⟩
  | succ t ih =>
    obtain ⟨i, h1, h2⟩ := ih
    by_cases h : t+1 < elapsed W (i+1)
    · exact ⟨i, by omega, h⟩
    · exact ⟨i+1, by omega, by rw [elapsed_succ W (i+1)]; unfold Phase.ticks; omega⟩

theorem step_agree {W : Plan} {x y : Row} {i : Nat}
    (f : (W i).feeds (W (i+1))) (h : (W i).ready (evol x (elapsed W i)))
    (ih : SameWest (evol x (elapsed W i)) (evol y (elapsed W i)) (W i).edge) :
    SameWest (evol x (elapsed W (i+1))) (evol y (elapsed W (i+1))) (W (i+1)).edge := by
  intro p hp
  rw [elapsed_succ, ← evol_restart x (elapsed W i) (W i).ticks,
    ← evol_restart y (elapsed W i) (W i).ticks]
  exact transport h.2 ih (W i).blocks (W i).ticks (Nat.le_refl _)
    (by unfold Phase.base Phase.ticks; omega) p (Int.le_trans hp f.1)

/-- Every tick is protected. The second inequality can approach the line of
speed 2/9 with an arbitrarily slowly growing allowance f. -/
def Synchronized (d : Nat) (f : Nat → Nat) (A : Family) : Prop :=
  ∀ y, A y → ∀ z, A z → ∀ (t : Nat) (p : Int),
    (9*(p+d) ≤ (t:Int) ∨ 9*(p+d)+f t+20 ≤ 2*(t:Int)) → evol y t p = evol z t p

def OnTime (W : Plan) (d : Nat) (g : Nat → Nat) : Prop :=
  ∀ n t : Nat, elapsed W n ≤ t →
    (elapsed W n : Int) ≤ 9*((W n).edge+d) ∧
    2*(elapsed W n : Int) ≤ 9*((W n).edge+d)+g t+4

theorem sync_of_ready {x : Row} {W : Plan} {d : Nat} {g : Nat → Nat}
    (f : ∀ i, (W i).feeds (W (i+1))) (hg : OnTime W d g)
    (h : ∀ y, SameWest y x (W 0).edge → ∀ i, (W i).ready (evol y (elapsed W i))) :
    Synchronized d g (fun y => SameWest y x (W 0).edge) := by
  intro y hy z hz t p hp
  have atStart (i : Nat) :
      SameWest (evol y (elapsed W i)) (evol z (elapsed W i)) (W i).edge := by
    induction i with
    | zero => exact fun q hq => (hy q hq).trans (hz q hq).symm
    | succ i ih => exact step_agree (f i) (h y hy i) ih
  obtain ⟨i, hlo, hhi⟩ := elapsed_cover W t
  let s := t-elapsed W i
  have he : t = elapsed W i + s := by dsimp [s]; omega
  have hs : s ≤ 9 * (W i).blocks + 2 := by
    rw [elapsed_succ] at hhi
    unfold Phase.ticks at hhi
    omega
  obtain ⟨a,b⟩ := hg i t hlo
  rw [he, ← evol_restart y (elapsed W i) s, ← evol_restart z (elapsed W i) s]
  exact during (s := s) (k := (W i).blocks) (atStart i) (h y hy i).2
    (by unfold Phase.base; omega) hs p (by omega)

/-! ## Two phases per request

Write a patch in one phase. At its right leave an alternating interval.
During the next phase this interval protects the row while the west is
rewritten up to the right-moving boundary. The only losses relative to
a speed of 2/9 come from the patch widths and integer rounding.
-/

structure Station where
  date : Nat
  pos : Nat

/-- A bound on the cumulative loss after i requests, in units of 1/9 site. -/
def loss (d : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => loss d i + 200*(d+i+1)

def size (d : Nat) (N : Nat → Nat) (i : Nat) (s : Station) : Nat :=
  (i+1)*(s.date+1) + s.pos + d + i + 1 + N (i+1) + loss d (i+1)

def firstK (d i M : Nat) : Nat := 7*M + d + i + 1
def secondK (s : Station) (M : Nat) : Nat := 2*M + 2*(s.pos/14)

def advance (d i M : Nat) (s : Station) : Station :=
  ⟨s.date + (9*firstK d i M+2) + (9*secondK s M+2), 9*secondK s M + 1 - i⟩

def station (d : Nat) (N : Nat → Nat) : Nat → Station
  | 0 => ⟨0, 0⟩
  | i+1 => advance d i (size d N i (station d N i)) (station d N i)

theorem station_succ (d : Nat) (N : Nat → Nat) (i : Nat) :
    station d N (i+1) = advance d i (size d N i (station d N i)) (station d N i) := rfl

/-- The first phase ends with the requested patch. -/
def send (d i M : Nat) (s : Station) : Phase :=
  ⟨(s.pos:Int)-d, (s.pos:Int)-d, firstK d i M, fun _ => false⟩

/-- The second phase carries the patch, plus an alternating guard on its right. -/
def carry (d i M : Nat) (s : Station) (z : Row) : Phase :=
  let R : Int := (s.pos:Int)-d + 2*firstK d i M
  ⟨R, -(d:Int)-i-1, secondK s M, fun p => if p ≤ i then z p else stripe R p⟩

def plan (d : Nat) (N : Nat → Nat) (Z : Nat → Row) : Plan := fun n =>
  let i := n / 2
  let s := station d N i
  let M := size d N i s
  if n % 2 = 0 then send d i M s else carry d i M s (Z i)

variable (d : Nat) (N : Nat → Nat) (Z : Nat → Row)

theorem plan_even (i : Nat) :
    plan d N Z (2*i) = send d i (size d N i (station d N i)) (station d N i) := by
  simp only [plan, show 2*i/2 = i by omega, show 2*i%2 = 0 by omega, ite_true]

theorem plan_odd (i : Nat) :
    plan d N Z (2*i+1) = carry d i (size d N i (station d N i)) (station d N i) (Z i) := by
  simp only [plan, show (2*i+1)/2 = i by omega, ite_eq_right (show (2*i+1)%2 ≠ 0 by omega)]

theorem parity_split (n : Nat) : ∃ i, n = 2*i ∨ n = 2*i+1 := by
  exact ⟨n/2, by omega⟩

theorem feeds_first (i M : Nat) (s : Station) (z : Row) :
    (send d i M s).feeds (carry d i M s z) := by
  simp only [Phase.feeds, send, carry, Phase.ticks, Phase.base]
  exact ⟨Int.le_refl _, by omega, fun _ _ hp hq => by omega⟩

theorem feeds_second (i M L : Nat) (s : Station) (z : Row) (hm : i ≤ M) :
    (carry d i M s z).feeds (send d (i+1) L (advance d i M s)) := by
  simp only [Phase.feeds, send, carry, advance, Phase.ticks, Phase.base, firstK, secondK]
  refine ⟨by omega, by omega, ?_⟩
  intro p hp _ _
  exact ite_eq_right (by omega)

theorem feeds_plan (n : Nat) : (plan d N Z n).feeds (plan d N Z (n+1)) := by
  obtain ⟨i, rfl | rfl⟩ := parity_split n
  · rw [plan_even, plan_odd]
    exact feeds_first _ _ _ _ _
  · rw [plan_odd, show 2*i+1+1 = 2*(i+1) by omega, plan_even, station_succ d N i]
    exact feeds_second _ _ _ _ _ _ (by unfold size; omega)

theorem elapsed_even (i : Nat) :
    elapsed (plan d N Z) (2*i) = (station d N i).date := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega, elapsed_succ, elapsed_succ, ih,
        plan_even, plan_odd, station_succ d N i]
    rfl

theorem elapsed_odd (i : Nat) :
    elapsed (plan d N Z) (2*i+1) = (station d N i).date +
      (9*firstK d i (size d N i (station d N i))+2) := by
  rw [elapsed_succ, elapsed_even, plan_even]
  rfl

def Timely (d i : Nat) (s : Station) : Prop :=
  loss d i ≤ s.date ∧ i ≤ s.date ∧ i ≤ s.pos ∧ s.pos % 2 = i % 2 ∧
    2*s.date ≤ 9*s.pos + loss d i

theorem timely_step (i M : Nat) (s : Station) (h : Timely d i s)
    (hm : i+1 ≤ M) (hl : loss d (i+1) ≤ M) :
    Timely d (i+1) (advance d i M s) := by
  have hinc : loss d (i+1) = loss d i + 200*(d+i+1) := rfl
  unfold Timely at h ⊢
  simp only [advance, firstK, secondK]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem timely (i : Nat) : Timely d i (station d N i) := by
  induction i with
  | zero => exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, Nat.le_refl _⟩
  | succ i ih =>
    rw [station_succ]
    exact timely_step d i _ _ ih (by unfold size; omega) (by unfold size; omega)

theorem waited (i : Nat) (hi : 0 < i) : N i ≤ (station d N i).date := by
  cases i with
  | zero => omega
  | succ i =>
    rw [station_succ]
    simp only [advance, firstK, size]
    omega

theorem on_time {g : Nat → Nat} (hs : ∀ i t, N i ≤ t → loss d i ≤ g t) :
    OnTime (plan d N Z) d g := by
  have hl (i t : Nat) (ht : (station d N i).date ≤ t) : loss d i ≤ g t := by
    cases i with
    | zero => exact Nat.zero_le _
    | succ i => exact hs _ t (Nat.le_trans (waited d N _ (by omega)) ht)
  intro n t ht
  obtain ⟨i, rfl | rfl⟩ := parity_split n
  · rw [elapsed_even] at ht
    rw [elapsed_even, plan_even]
    obtain ⟨h1, _, _, _, h2⟩ := timely d N i
    have := hl i t ht
    simp only [send]
    omega
  · rw [elapsed_odd] at ht
    rw [elapsed_odd, plan_odd]
    obtain ⟨h1, _, _, _, h2⟩ := timely d N i
    have := hl i t (by omega)
    simp only [carry, firstK]
    omega

/-- The observation clock depends only on the allowed lag and the initial
cut. It works for every requested sequence. -/
def appointment (d : Nat) (N : Nat → Nat) (i : Nat) :=
  (station d N i).date + (9*firstK d i (size d N i (station d N i))+2)

theorem appointment_ge (i : Nat) : i ≤ appointment d N i := by
  have := (timely d N i).2.1
  unfold appointment
  omega

theorem appointment_strict (i : Nat) : appointment d N i < appointment d N (i+1) := by
  unfold appointment
  rw [station_succ d N i]
  simp only [advance]
  omega

theorem read_patch {y : Row}
    (h : ∀ n, (plan d N Z n).ready (evol y (elapsed (plan d N Z) n))) (i : Nat)
    (p : Int) (hp : -(i:Int) ≤ p) (hq : p ≤ i) :
    evol y (appointment d N i) p = Z i p := by
  have H := (h (2*i+1)).1
  rw [plan_odd, elapsed_odd] at H
  exact (H p (by simp only [carry]; omega)
    (by simp only [carry, firstK]; omega)).trans (ite_eq_left hq)

/-- At common dates all columns in each finite interval hold a chosen
checkerboard for an arbitrarily large multiple of the elapsed time. -/
def Plateaus (A : Family) : Prop :=
  ∀ (r K N : Nat) (b : Int), ∃ u, N ≤ u ∧ ∀ y, A y → ∀ q, q < K*(u+1) →
    ∀ p : Int, -(r:Int) ≤ p → p ≤ r → evol y (u+q) p = stripe b p

theorem plateaus_of_ready {A : Family}
    (h : ∀ y, A y → ∀ n, (plan d N Z n).ready (evol y (elapsed (plan d N Z) n))) :
    Plateaus A := by
  intro r K m b
  let a := r + K + m + d
  obtain ⟨i, ha, hi⟩ : ∃ i : Nat, a ≤ i ∧ ((i:Int) - d - b) % 2 = 0 := by
    by_cases he : ((a:Int)-d-b)%2 = 0
    · exact ⟨a, Nat.le_refl _, he⟩
    · exact ⟨a+1, by omega, by omega⟩
  let s := station d N i
  have H : Timely d i s := timely d N i
  obtain ⟨_, hd, he, hp, _⟩ := H
  dsimp only [a] at ha
  refine ⟨s.date, by omega, ?_⟩
  intro y hy q hq p h1 h2
  have hmul := Nat.mul_le_mul_right (s.date+1) (show K ≤ i+1 by omega)
  have g := (h y hy (2*i)).2
  rw [plan_even, elapsed_even] at g
  change Guard (evol y s.date) ((s.pos:Int)-d-7*(firstK d i (size d N i s) : Int)-1)
    ((s.pos:Int)-d) at g
  rw [← evol_restart y s.date q]
  have hs := hold g q p (by unfold firstK size; omega) (by omega)
  refine hs.trans ?_
  simp only [stripe, decide_eq_decide]
  omega

theorem runs_of_plateaus {A : Family} (h : Plateaus A) : LongRuns A := by
  intro p c K m
  obtain ⟨b, hb⟩ : ∃ b, stripe b p = c := by
    cases c with
    | true => exact ⟨p, stripe_black p⟩
    | false =>
      have h0 : (p+1-p)%2 ≠ 0 := by omega
      exact ⟨p+1, decide_eq_false h0⟩
  obtain ⟨u, hu, he⟩ := h p.natAbs K m b
  exact ⟨u, hu, fun y hy q hq => (he y hy q hq p (by omega) (by omega)).trans hb⟩

def Diverges (g : Nat → Nat) : Prop := ∀ m, ∃ n, ∀ t, n ≤ t → m ≤ g t

def Broadcast (A : Family) (T : Nat → Nat) (Z : Nat → Row) : Prop :=
  ∀ y, A y → ∀ i : Nat, ∀ p : Int, -(i:Int) ≤ p → p ≤ i → evol y (T i) p = Z i p

/-- The dates are chosen before the data, the west is chosen before the
east, and all completions agree throughout the expanding region. -/
theorem synchronized_program (d : Nat) (g : Nat → Nat) (hg : Diverges g) :
    ∃ T : Nat → Nat, (∀ i, i ≤ T i ∧ T i < T (i+1)) ∧ ∀ Z : Nat → Row, ∃ x : Row,
      Synchronized d g (fun y => SameWest y x (-(d:Int))) ∧
      Plateaus (fun y => SameWest y x (-(d:Int))) ∧
      Broadcast (fun y => SameWest y x (-(d:Int))) T Z := by
  classical
  let N (i : Nat) := Classical.choose (hg (loss d i))
  have hn (i t : Nat) (ht : N i ≤ t) : loss d i ≤ g t :=
    Classical.choose_spec (hg (loss d i)) t ht
  refine ⟨appointment d N, fun i => ⟨appointment_ge d N i, appointment_strict d N i⟩, ?_⟩
  intro Z
  obtain ⟨x, H⟩ := common_program (plan d N Z) (feeds_plan d N Z)
  have h0 : (plan d N Z 0).edge = -(d:Int) := by
    change (0:Int)-d = -(d:Int)
    omega
  have HS := sync_of_ready (feeds_plan d N Z) (on_time d N Z hn) H
  rw [h0] at H HS
  exact ⟨x, HS, plateaus_of_ready d N Z H, fun y hy => read_patch d N Z (H y hy)⟩

/-- Interleave a second stream with a universal one. Sampling at the even
appointments recovers the requested data. Odd appointments witness every
finite spatial pattern. -/
theorem synchronized_universal (d : Nat) (g : Nat → Nat) (hg : Diverges g) :
    ∃ T : Nat → Nat, (∀ i, i ≤ T i ∧ T i < T (i+1)) ∧ ∀ Z : Nat → Row, ∃ x : Row,
      Synchronized d g (fun y => SameWest y x (-(d:Int))) ∧
      Broadcast (fun y => SameWest y x (-(d:Int))) (fun i => T (2*i)) Z ∧
      RowsOften (fun y => SameWest y x (-(d:Int))) ∧
      WordsOften (fun y => SameWest y x (-(d:Int))) ∧
      Extremes (fun y => SameWest y x (-(d:Int))) ∧
      ∀ y, SameWest y x (-(d:Int)) → ∀ p, ¬ EventuallyPeriodic (fun t => evol y t p) := by
  obtain ⟨T, hT, H⟩ := synchronized_program d g hg
  obtain ⟨z, hz, _⟩ := universal_west 0
  refine ⟨T, hT, ?_⟩
  intro Z
  let mix := fun n : Nat => if n%2 = 0 then Z (n/2) else evol z (n/2)
  obtain ⟨x, hs, hl, he⟩ := H mix
  have hb : Broadcast (fun y => SameWest y x (-(d:Int))) (fun i => T (2*i)) Z := by
    intro y hy i p hp hq
    have h := he y hy (2*i) p (by omega) (by omega)
    simpa only [mix, show 2*i/2 = i by omega, show 2*i%2 = 0 by omega, ite_true] using h
  have hr : RowsOften (fun y => SameWest y x (-(d:Int))) := by
    intro r m v
    obtain ⟨i, hi, hv⟩ := hz r (max m r) v
    have := (hT (2*i+1)).1
    refine ⟨T (2*i+1), by omega, ?_⟩
    intro y hy p hp hq
    have h := he y hy (2*i+1) p (by omega) (by omega)
    simp only [mix, show (2*i+1)/2 = i by omega, ite_eq_right (show (2*i+1)%2 ≠ 0 by omega)] at h
    exact h.trans (hv z (fun _ _ => rfl) p hp hq)
  have hw := words_of_rows hr
  exact ⟨x, hs, hb, hr, hw, extremes_of_runs (runs_of_plateaus hl),
    fun _ h p => no_period hw h p⟩

/-- Even exact copies of the complete expanding seed pattern on a shared
subsequence coexist with extreme oscillations and recurrent universality. -/
theorem seed_shadow (d : Nat) (g : Nat → Nat) (hg : Diverges g) :
    ∃ (T : Nat → Nat) (x : Row), (∀ i, i ≤ T i ∧ T i < T (i+1)) ∧
      Synchronized d g (fun y => SameWest y x (-(d:Int))) ∧
      WordsOften (fun y => SameWest y x (-(d:Int))) ∧
      Extremes (fun y => SameWest y x (-(d:Int))) ∧
      ∀ y, SameWest y x (-(d:Int)) → ∀ i : Nat, ∀ p : Int, -(i:Int) ≤ p → p ≤ i →
        evol y (T (2*i)) p = Rule30Jen.cell i p := by
  obtain ⟨T, hT, H⟩ := synchronized_universal d g hg
  obtain ⟨x, hs, he, _, hw, hl, _⟩ := H Rule30Jen.cell
  exact ⟨T, x, hT, hs, hw, hl, he⟩

/-! ## Tests escaping to the west

No fixed site needs to be inspected at all sufficiently large scales.
The window is [-10k-2,-2k]. It contains k+1 data cells followed by
7k+2 alternating cells. The forced output occupies [-k,0].
-/

def Remote (x : Row) (k : Nat) : Prop :=
  ∀ z : Row, Guard z (-9*(k:Int)-1) (-2*(k:Int)) →
    ∃ s, Cylinder (-10*(k:Int)-2) (-2*(k:Int)) z (evol x s)

theorem remote_force (x : Row) (k : Nat) (h : Remote x k) (v : Row) :
    ∃ s, ∀ p, -(k:Int) ≤ p → p ≤ 0 → evol x (s + (9*k+2)) p = v p := by
  obtain ⟨z, g, hz⟩ := force_patch_guard (-(k:Int)) (-2*(k:Int)) k (9*k+2)
    (Nat.le_refl _) v
  obtain ⟨s, hs⟩ := h z (fun p hp hq => g p (by omega) hq)
  refine ⟨s, ?_⟩
  intro p hp hq
  rw [← evol_restart x s (9*k+2)]
  exact hz _ (fun q h1 h2 => hs q (by omega) h2) p hp (by omega)

theorem remote_iff (x : Row) :
    (∀ K : Nat, ∃ k, K ≤ k ∧ Remote x k) ↔ RowsOften (fun y => y = x) := by
  constructor
  · intro h
    apply (rich_iff x 0).mp
    intro a z
    obtain ⟨k, hk, hw⟩ := h a.natAbs
    obtain ⟨s, hs⟩ := remote_force x k hw z
    exact ⟨s + (9*k+2), fun p hp hq => hs p (by omega) hq⟩
  · intro h k
    refine ⟨k, Nat.le_refl _, ?_⟩
    intro z _
    exact ((rich_iff x (-2*(k:Int))).mpr h) _ z

/-- An explicit sufficient condition stated only in terms of the genuine
single-cell history. No unbounded coverage is asserted. -/
theorem seed_remote
    (h : ∀ K : Nat, ∃ k : Nat, K ≤ k ∧
      ∀ z : Row, Guard z (-9*(k:Int)-1) (-2*(k:Int)) →
        ∃ s, ∀ p, -10*(k:Int)-2 ≤ p → p ≤ -2*(k:Int) → Rule30Jen.cell s p = z p) :
    Rule30Prize.Problem1 := by
  have hr : ∀ K : Nat, ∃ k, K ≤ k ∧ Remote Rule30Realization.seed k := by
    intro K
    obtain ⟨k, hk, H⟩ := h K
    refine ⟨k, hk, ?_⟩
    intro z g
    obtain ⟨s, hs⟩ := H z g
    refine ⟨s, ?_⟩
    intro p hp hq
    rw [Rule30Realization.evol_seed]
    exact hs p hp hq
  exact seed_payloads ((payloads_iff _).mpr ((remote_iff _).mp hr))

end Ruliology.CellularAutomata.Rule30WestControl
