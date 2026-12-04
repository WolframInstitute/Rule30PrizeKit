module

public import Ruliology.CellularAutomata.Rule30DrivenLeft

/-!
# Chiral vacuum-operator duality, driven-west return barrier, and 1-step transducer

Foundational operator laws for the driven western and eastern half-lines of Rule 30:

1. **Driven-west reconstruction, return barrier, and spatial repulsion (`west`, `Width`):**
   For a finite-width left half `Width x W` driven by a boundary stream `c`, width grows by
   exactly one cell per tick (`width_growth`). Matching `k` ticks of the boundary and depth-1
   head reconstructs the western triangle (`window_reconstruction`), giving the exact aligned
   return barrier `k < W + t + τ` for any periodic driver `c` and aligned lag `P ∣ τ`
   (`return_barrier`), head aperiodicity (`west_head_aperiodic`), black-run width floor
   `2 * ((R - 1) / 2) ≤ W + T` (`black_run_triangle`, `black_run_width`), and spatial-period
   repulsion against every nonzero eventually periodic tape (`spatial_period_repulsion`).

2. **Invertible eastern temporal response and prefix isometry (`response`, `inverse`):**
   On the initially white East half-line driven by `c : Nat → Bool`, every eastern column is
   an iterated delayed response `spatialColumn c j = delayN j (responseN j c)`
   (`every_east_column`). The operator `response` is a two-sided bijection on one-sided streams
   with explicit inverse `inverse b t = b t ^^ (delay b t || delay (delay (response b)) t)`
   (`inverse_law`, `response_inverse`), is a chronological prefix isometry (`prefix_isometry`),
   and swaps `singlePulse` and `constantBlack` (`response_pulse`, `response_black`).

3. **Chiral vacuum-operator duality (`east_operator`, `west_operator`, `singleton_fixed_point`):**
   In contrast to the bijective eastern operator `R = response`, the western vacuum operator
   `Ltilde c t = westVac c (t + 1) 1` is strictly non-injective (`west_noninjective`:
   `clockOne ≠ clockTwo ∧ Ltilde clockOne = Ltilde clockTwo`), yet `Ltilde c` is aperiodic for
   every nonzero eventually periodic `c` (`west_vacuum_aperiodic`). The single-seed center
   satisfies the exact chiral fixed-point equation
   `singletonCenter (t + 1) = xor (sh1 (Ltilde singletonCenter) t) (singletonCenter t || sh1 (R singletonCenter) t)`
   (`singleton_fixed_point`).

4. **Invertible 1-step Mealy-transducer representation (`run`, `runInv`, `F`):**
   Every one-step driven-west update `F c z` is the tail of the invertible carry-propagating
   transducer `run c false z` (`run_inverse`, `inverse_run`, `transducer_bridge`, `actual_west_step`),
   with exact branching equations `a0`, `a1`, `b0`, `b1`.

These are partial structural results; Rule 30 Prize Problem 1 remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ChiralVacuumDuality

open Rule30Jen (rule cell EventuallyPeriodic)
open Rule30DrivenLeft (L L_col0 L_succ L_zero L_left)

/-! ## Part 1: Driven-west reconstruction, return barrier, and spatial repulsion -/


def westSeed (x : Nat → Bool) (p : Int) : Bool := x (-p).toNat

/-- Increasing depth is spatial west. Depth zero is the driven boundary. -/
def west (c x : Nat → Bool) (t m : Nat) : Bool :=
  L c (westSeed x) t (-(m : Int))

def Width (x : Nat → Bool) (W : Nat) : Prop :=
  0 < W ∧ x W = true ∧ ∀ m, W < m → x m = false

theorem boundary (c x : Nat → Bool) (t : Nat) : west c x t 0 = c t :=
  L_col0 t

theorem initial (c x : Nat → Bool) {m : Nat} (h : 0 < m) :
    west c x 0 m = x m := by
  unfold west
  rw [L_zero (by omega)]
  simp [westSeed]

theorem step (c x : Nat → Bool) (t m : Nat) :
    west c x (t+1) (m+1) =
      rule (west c x t (m+2)) (west c x t (m+1)) (west c x t m) := by
  unfold west
  rw [L_succ (by omega), show -(↑(m+1) : Int)-1 = -((m+2 : Nat) : Int) by omega,
    show -(↑(m+1) : Int)+1 = -(m : Int) by omega]

theorem rewind_one (c x : Nat → Bool) (t m : Nat) :
    west c x t (m+2) =
      xor (west c x (t+1) (m+1)) (west c x t (m+1) || west c x t m) := by
  have h := L_left (c := c) (s := westSeed x) t (p := -((m+1 : Nat) : Int)) (by omega)
  simpa only [west, show -(↑(m+1) : Int)-1 = -((m+2 : Nat) : Int) by omega,
    show -(↑(m+1) : Int)+1 = -(m : Int) by omega] using h

private theorem westSeed_width {x : Nat → Bool} {W : Nat} (h : Width x W) :
    (∀ p : Int, p < -(W : Int) → westSeed x p = false) ∧ westSeed x (-(W : Int)) = true := by
  refine ⟨fun p hp => h.2.2 (-p).toNat (by omega), ?_⟩
  simpa [westSeed] using h.2.1

theorem width_growth (c : Nat → Bool) {x : Nat → Bool} {W : Nat}
    (h : Width x W) (t : Nat) : Width (west c x t) (W+t) := by
  obtain ⟨outside, tip⟩ := westSeed_width h
  obtain ⟨vacuum, black⟩ := Rule30DrivenLeft.edge (c := c) outside tip h.1 t
  exact ⟨Nat.lt_of_lt_of_le h.1 (by omega), black, fun m hm => vacuum _ (by omega)⟩

/-- Each additional western site costs exactly one sample of the shared
center and west-head histories. The cell at depth k is available at j=0. -/
theorem window_reconstruction (c c' x x' : Nat → Bool) (T T' k : Nat)
    (equalCenter : ∀ j, j < k → c (T+j) = c' (T'+j))
    (equalHead : ∀ j, j < k → west c x (T+j) 1 = west c' x' (T'+j) 1) :
    ∀ m j, (j < k ∧ m = 0) ∨ (0 < m ∧ j+m ≤ k) →
        west c x (T+j) m = west c' x' (T'+j) m := by
  have both (d : Nat) :
      (∀ j, j+d<k → west c x (T+j) d = west c' x' (T'+j) d) ∧
      (∀ j, j+d<k → west c x (T+j) (d+1) = west c' x' (T'+j) (d+1)) := by
    induction d with
    | zero => exact ⟨fun j h => by rw [boundary,boundary,equalCenter j (by omega)], equalHead⟩
    | succ d ih =>
      refine ⟨fun j h => ih.2 j (by omega), ?_⟩
      intro j hj
      rw [rewind_one,rewind_one, Nat.add_assoc T j 1,Nat.add_assoc T' j 1,
        ih.2 (j+1) (by omega),ih.2 j (by omega),ih.1 j (by omega)]
  intro m j hm
  rcases hm with ⟨before,rfl⟩ | ⟨pos,within⟩
  · exact (both 0).1 j (by omega)
  · have h := (both (m-1)).2 j (by omega)
    rwa [show m-1+1=m by omega] at h

theorem period_multiple {c : Nat → Bool} {T P : Nat}
    (h : ∀ t≥T, c (t+P) = c t) (t n : Nat) (ht : T ≤ t) :
    c (t+n*P) = c t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

theorem return_barrier {c x : Nat → Bool} {W T P : Nat} (width : Width x W)
    (periodic : ∀ t≥T, c (t+P) = c t) (t τ k : Nat) (late : T ≤ t)
    (lag : 0 < τ) (aligned : P ∣ τ)
    (agreeHead : ∀ j<k, west c x (t+j) 1 = west c x (t+τ+j) 1) :
    k < W+t+τ := by
  by_cases short : k < W+t+τ
  · exact short
  · have matchC (j : Nat) (_ : j<k) : c (t+j) = c (t+τ+j) := by
      obtain ⟨q, lagEq⟩ := aligned
      have eq : t+τ+j = (t+j)+q*P := by rw [lagEq,Nat.mul_comm P]; omega
      rw [eq,period_multiple periodic _ _ (by omega)]
    have eq := window_reconstruction c c x x t (t+τ) k matchC agreeHead (W+t+τ) 0
      (Or.inr ⟨by have := width.1; omega, by omega⟩)
    have earlier := (width_growth c width t).2.2 (W+t+τ) (by omega)
    have later := (width_growth c width (t+τ)).2.1
    rw [Nat.add_zero,Nat.add_zero,earlier, Nat.add_assoc W t τ, later] at eq
    cases eq

theorem west_head_aperiodic {c x : Nat → Bool} {W : Nat} (width : Width x W)
    (drive : EventuallyPeriodic c) : ¬ EventuallyPeriodic (fun t => west c x t 1) := by
  obtain ⟨outside,tip⟩ := westSeed_width width
  exact Rule30DrivenLeft.col_neg_one_not_periodic outside tip width.1 drive

private def alternatingDepth (m : Nat) : Bool := decide ((m+1)%2=1)

private theorem depth_flip (d : Nat) : alternatingDepth (d+1) = !alternatingDepth d := by
  unfold alternatingDepth
  by_cases h : (d+1)%2=1
  · simp [h, show (d+1+1)%2≠1 by omega]
  · simp [h, show (d+1+1)%2=1 by omega]

theorem black_run_triangle {c x eastHead : Nat → Bool}
    (lock : ∀ t, c (t+1) = rule (west c x t 1) (c t) (eastHead t))
    (T R : Nat) (run : ∀ j<R, c (T+j) = true) :
    ∀ m j, m+j<R → west c x (T+j) m = decide ((m+1)%2=1) := by
  have two (d : Nat) :
      (∀ j, d+j<R → west c x (T+j) d = alternatingDepth d) ∧
      (∀ j, d+1+j<R → west c x (T+j) (d+1) = alternatingDepth (d+1)) := by
    induction d with
    | zero =>
      refine ⟨fun j hj => by rw [boundary, run j (by omega)]; rfl, ?_⟩
      intro j hj
      have e := lock (T+j)
      rw [run j (by omega), Nat.add_assoc, run (j+1) (by omega)] at e
      cases b : west c x (T+j) 1
      · rfl
      · simp [b,rule] at e
    | succ d ih =>
      refine ⟨ih.2, ?_⟩
      intro j hj
      rw [rewind_one, Nat.add_assoc, ih.2 (j+1) (by omega), ih.2 j (by omega),
        ih.1 j (by omega), depth_flip (d+1), depth_flip d]
      cases alternatingDepth d <;> rfl
  exact fun m => (two m).1

theorem black_run_width {c x eastHead : Nat → Bool} {W : Nat} (width : Width x W)
    (lock : ∀ t, c (t+1) = rule (west c x t 1) (c t) (eastHead t))
    (T R : Nat) (positive : 2 ≤ R) (run : ∀ j<R, c (T+j) = true) :
    2*((R-1)/2) ≤ W+T := by
  let m := 2*((R-1)/2)
  have h := black_run_triangle lock T R run m 0 (by dsimp [m]; omega)
  have black : west c x T m = true := by
    simpa only [Nat.add_zero, show (m+1)%2=1 by dsimp [m]; omega, decide_true] using h
  exact Classical.byContradiction (fun no => by
    rw [(width_growth c width T).2.2 m (by omega)] at black
    cases black)

theorem spatial_period_repulsion {c x y : Nat → Bool} {W D S : Nat} (width : Width x W)
    (pos : 0 < S) (periodic : ∀ j≥D, y (j+S) = y j)
    (nonzero : ∃ j≥D, y j = true) (t : Nat) :
    ∃ m, W+t < m ∧ m < max D (W+t+1)+S ∧ west c x t m ≠ y m := by
  obtain ⟨j,hj,black⟩ := nonzero
  let B := max D (W+t+1)
  have db : D ≤ B := Nat.le_max_left .. 
  have wb : W+t+1 ≤ B := Nat.le_max_right ..
  let z := j+B*S
  have p : B ≤ z := by
    have := Nat.le_mul_of_pos_right B pos
    dsimp [z]
    omega
  have atZ : y z = true := (period_multiple periodic j B hj).trans black
  let m := B+(z-B)%S
  have mD : D ≤ m := by dsimp [m]; omega
  have mB : m < B+S := by
    have := Nat.mod_lt (z-B) pos
    dsimp [m]
    omega
  have split : z = m+((z-B)/S)*S := by
    dsimp [m]
    have h := Nat.mod_add_div (z-B) S
    rw [Nat.mul_comm S] at h
    omega
  have blackM : y m = true := by
    have h := period_multiple periodic m ((z-B)/S) mD
    rwa [← split, atZ, eq_comm] at h
  have outside : W+t < m := by dsimp [m]; omega
  exact ⟨m,outside,mB,by rw [(width_growth c width t).2.2 m outside, blackM]; decide⟩

theorem restart (c x : Nat → Bool) (T : Nat) :
    ∀ t m, west c x (T+t) m =
      west (fun j => c (T+j)) (west c x T) t m := by
  intro t
  induction t with
  | zero =>
    intro m
    cases m with
    | zero => simp [boundary]
    | succ m => exact (initial _ _ (by omega)).symm
  | succ t ih =>
    intro m
    cases m with
    | zero => simp [boundary]
    | succ m =>
      rw [← Nat.add_assoc, step, step, ih, ih, ih]

/-! ## Part 2: Invertible eastern temporal response and prefix isometry -/

abbrev Tape := Nat → Bool

def eastStep (c : Bool) (x : Tape) (i : Nat) : Bool :=
  rule (if i = 0 then c else x (i - 1)) (x i) (x (i + 1))

def drive (c x : Tape) : Nat → Tape
  | 0 => x
  | t + 1 => eastStep (c t) (drive c x t)

def Prefix (n : Nat) (x y : Tape) : Prop := ∀ t, t < n → x t = y t

def blank : Tape := fun _=>false

def delay (x : Tape) : Tape
  | 0 => false
  | t+1 => x t

def response (c : Tape) : Tape := fun t=>drive c blank (t+1) 0

def spatialColumn (c : Tape) : Nat→Tape
  | 0=>c
  | j+1=>fun t=>drive c blank t j

private def skip (n : Nat) (x : Tape) : Tape := fun j=>x (n+j)

private theorem offset_step (n : Nat) (c : Bool) (x : Tape) :
    skip n (eastStep c x)=eastStep (if n=0 then c else x (n-1)) (skip n x) := by
  funext i
  cases n with
  | zero => simp [skip,eastStep]
  | succ n =>
    by_cases p : i=0
    · subst i
      simp [skip,eastStep]
    · simp [skip,eastStep,p,Nat.add_assoc]
      rw [show n+(1+i)-1=n+(1+(i-1)) by omega]

private theorem offset_drive (c : Tape) (n t : Nat) :
    skip n (drive c blank t)=drive (spatialColumn c n) blank t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [drive,drive,offset_step,ih]
    cases n <;> rfl

theorem adjacent_column (c : Tape) (j : Nat) :
    spatialColumn c (j+1)=delay (response (spatialColumn c j)) := by
  funext t
  cases t with
  | zero => rfl
  | succ t =>
    have h := congrFun (offset_drive c j (t+1)) 0
    simpa [delay,response,spatialColumn,skip] using h

private theorem blank_tick : eastStep false blank=blank := by
  funext i
  cases i <;> rfl

private theorem delayed_driven (c : Tape) (t : Nat) :
    drive (delay c) blank (t+1)=drive c blank t := by
  induction t with
  | zero => exact blank_tick
  | succ t ih =>
    change eastStep (delay c (t+1)) (drive (delay c) blank (t+1))=
      eastStep (c t) (drive c blank t)
    rw [ih]
    rfl

theorem response_delay (c : Tape) : response (delay c)=delay (response c) := by
  funext t
  cases t with
  | zero => rfl
  | succ t => exact congrFun (delayed_driven c (t+1)) 0

def delayN (d : Nat) (x : Tape) : Tape :=
  match d with
  | 0=>x
  | d+1=>delay (delayN d x)

def responseN (d : Nat) (x : Tape) : Tape :=
  match d with
  | 0=>x
  | d+1=>response (responseN d x)

private theorem response_delayN (c : Tape) (d : Nat) :
    response (delayN d c)=delayN d (response c) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [delayN,delayN,response_delay,ih]

theorem every_east_column (c : Tape) (j : Nat) :
    spatialColumn c j=delayN j (responseN j c) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [adjacent_column,ih,response_delayN,delayN,responseN]

def inverse (b : Tape) : Tape := fun t=>b t ^^ (delay b t || delay (delay (response b)) t)

theorem inverse_law (c : Tape) : inverse (response c)=c := by
  funext t
  have here : response c t=(c t ^^ (spatialColumn c 1 t || spatialColumn c 2 t)) := rfl
  have first : spatialColumn c 1=delay (response c) := adjacent_column c 0
  have second : spatialColumn c 2=delay (delay (response (response c))) := by
    rw [adjacent_column c 1,first,response_delay]
  rw [first,second] at here
  unfold inverse
  rw [here]
  generalize c t=a
  generalize (delay (response c) t || delay (delay (response (response c))) t)=b
  cases a <;> cases b <;> rfl

private theorem same_evolution (c d : Tape) (t : Nat) (agree : Prefix t c d) :
    drive c blank t=drive d blank t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [drive,drive,agree t (by omega),ih (fun j j0=>agree j (by omega))]

theorem response_prefix (n : Nat) (c d : Tape) (agree : Prefix n c d) :
    Prefix n (response c) (response d) := by
  intro t fit
  unfold response
  rw [same_evolution c d (t+1) (fun j j0=>agree j (by omega))]

private theorem inverse_reflects (n : Nat) (b d : Tape) (same : Prefix n (inverse b) (inverse d)) :
    Prefix n b d := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro fit
    have earlier : Prefix t b d := fun j j0=>ih j j0 (by omega)
    have responseSame := response_prefix t b d earlier
    have lag : delay b t=delay d t := by
      cases t with
      | zero => rfl
      | succ t => exact earlier t (by omega)
    have lag2 : delay (delay (response b)) t=delay (delay (response d)) t := by
      cases t with
      | zero => rfl
      | succ t =>
        cases t with
        | zero => rfl
        | succ t => exact responseSame t (by omega)
    have h := same t fit
    unfold inverse at h
    rw [lag,lag2] at h
    cases i : b t <;> cases j : d t <;>
      cases q : (delay d t || delay (delay (response d)) t) <;>
        simp_all

/-- The inverse works in both directions for every one-sided stream. -/
theorem response_inverse (b : Tape) : response (inverse b)=b := by
  funext t
  apply inverse_reflects (t+1) _ _
  · rw [inverse_law]
    exact fun j _=>rfl
  · omega

/-- The response preserves and reflects every finite chronological prefix. -/
theorem prefix_isometry (n : Nat) (c d : Tape) :
    Prefix n (response c) (response d) ↔ Prefix n c d := by
  refine ⟨?_,response_prefix n c d⟩
  intro equal
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro fit
    have same := same_evolution c d t (fun j j0=>ih j j0 (by omega))
    have h := equal t fit
    unfold response at h
    rw [drive,drive,same] at h
    change (c t ^^ (drive d blank t 0 || drive d blank t 1)) =
      (d t ^^ (drive d blank t 0 || drive d blank t 1)) at h
    cases a : c t <;> cases b : d t <;>
      cases z : (drive d blank t 0 || drive d blank t 1) <;>
      simp_all

def singlePulse : Tape := fun t=>decide (t=0)
def constantBlack : Tape := fun _=>true

private theorem inverse_black : inverse constantBlack=singlePulse := by
  funext t
  cases t <;> simp [inverse,constantBlack,singlePulse,delay]

theorem response_pulse : response singlePulse=constantBlack := by
  rw [←inverse_black,response_inverse]

theorem response_black : response constantBlack=singlePulse := by
  have h : inverse singlePulse=constantBlack := by
    funext t
    cases t with
    | zero => rfl
    | succ t => cases t <;> simp [inverse,constantBlack,singlePulse,delay,response_pulse]
  rw [←h,response_inverse]

/-! ## Part 3: Chiral vacuum-operator duality and single-seed fixed point -/

abbrev R := response
abbrev sh1 := delay
def sh2 (c : Nat → Bool) := sh1 (sh1 c)

def eastVac (c : Nat → Bool) (t x : Nat) : Bool := spatialColumn c x t
def westVac (c : Nat → Bool) (t m : Nat) : Bool := west c blank t m
def Ltilde (c : Nat → Bool) (t : Nat) : Bool := westVac c (t+1) 1

theorem east_operator (c : Nat → Bool) (t : Nat) :
    R c t = xor (c t) (sh1 (R c) t || sh2 (R (R c)) t) := by
  have e : response c t = xor (c t) (spatialColumn c 1 t || spatialColumn c 2 t) := rfl
  rw [every_east_column c 1, every_east_column c 2] at e
  exact e

theorem east_inverse (c : Nat → Bool) : inverse (R c) = c :=
  inverse_law c

theorem east_inverse_right (c : Nat → Bool) : R (inverse c) = c :=
  response_inverse c

theorem east_shift (c : Nat → Bool) (t x : Nat) :
    eastVac c (t+1) (x+1) = eastVac (R c) t x := by
  change spatialColumn c (x+1) (t+1) = spatialColumn (response c) x t
  rw [every_east_column c (x+1),
    every_east_column (response c) x]
  change delayN x (responseN (x+1) c) t = _
  have compose (x : Nat) : responseN (x+1) c =
      responseN x (response c) := by
    induction x with
    | zero => rfl
    | succ x ih => exact congrArg response ih
  rw [compose]

private theorem vacuum_zero (c : Nat → Bool) {m : Nat} (positive : 0 < m) :
    westVac c 0 m = false := initial _ _ positive

private theorem blank_birth (c : Nat → Bool) {t : Nat}
    (white : ∀ m>0, westVac c t m = false) (m : Nat) (pos : 0 < m) :
    westVac c (t+1) m = if m=1 then c t else false := by
  cases m with
  | zero => omega
  | succ m =>
    unfold westVac at *
    rw [step, white (m+2) (by omega), white (m+1) (by omega)]
    cases m with
    | zero => rw [boundary]; simp [rule]
    | succ m => rw [white (m+1) (by omega)]; rfl

private theorem westVac_step (c : Nat → Bool) (t m : Nat) :
    westVac c (t+1) (m+1) =
      rule (westVac c t (m+2)) (westVac c t (m+1)) (westVac c t m) :=
  step c blank t m

private theorem westVac_boundary (c : Nat → Bool) (t : Nat) : westVac c t 0 = c t :=
  boundary c blank t

theorem west_shift (c : Nat → Bool) : ∀ t m, westVac c (t+1) (m+1) = westVac (Ltilde c) t m := by
  intro t
  induction t with
  | zero =>
    intro m
    cases m with
    | zero => exact (boundary (Ltilde c) blank 0).symm
    | succ m =>
      rw [blank_birth c (fun _ h => vacuum_zero c h) _ (by omega), vacuum_zero _ (by omega)]
      simp
  | succ t ih =>
    intro m
    cases m with
    | zero => exact (boundary (Ltilde c) blank (t+1)).symm
    | succ m =>
      rw [westVac_step c (t+1) (m+1), westVac_step (Ltilde c) t m,
        ih (m+2), ih (m+1), ih m]

private theorem west_col1 (c : Nat → Bool) (t : Nat) :
    westVac c t 1 = sh1 (Ltilde c) t := by
  cases t with
  | zero => exact vacuum_zero _ (by decide)
  | succ t => rfl

private theorem west_col2 (c : Nat → Bool) (t : Nat) :
    westVac c t 2 = sh2 (Ltilde (Ltilde c)) t := by
  cases t with
  | zero => exact vacuum_zero _ (by decide)
  | succ t =>
    rw [west_shift c t 1,west_col1]
    rfl

theorem west_operator (c : Nat → Bool) (t : Nat) :
    Ltilde c t = xor (sh2 (Ltilde (Ltilde c)) t) (sh1 (Ltilde c) t || c t) := by
  unfold Ltilde
  change west c blank (t+1) 1 = _
  rw [step,boundary]
  change rule (westVac c t 2) (westVac c t 1) (c t) = _
  rw [west_col1,west_col2]
  rfl

def clockOne (t : Nat) : Bool := decide (t=0)
def clockTwo (t : Nat) : Bool := decide (t<2)

private theorem equal_time_one (m : Nat) (hm : 0<m) :
    westVac clockOne 1 m = westVac clockTwo 1 m := by
  rw [blank_birth clockOne (fun _ h => vacuum_zero _ h) m hm,
    blank_birth clockTwo (fun _ h => vacuum_zero _ h) m hm]
  rfl

private theorem equal_time_two (m : Nat) (hm : 0<m) :
    westVac clockOne 2 m = westVac clockTwo 2 m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [westVac_step clockOne 1 m,westVac_step clockTwo 1 m,
      equal_time_one (m+2) (by omega),equal_time_one (m+1) (by omega)]
    cases m with
    | zero =>
      rw [westVac_boundary,westVac_boundary,blank_birth clockTwo (fun _ h=>vacuum_zero _ h) 1 (by decide)]
      rfl
    | succ m => rw [equal_time_one (m+1) (by omega)]

private theorem equal_later (t m : Nat) (hm : 0<m) :
    westVac clockOne (2+t) m = westVac clockTwo (2+t) m := by
  induction t generalizing m with
  | zero => exact equal_time_two m hm
  | succ t ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [← Nat.add_assoc, westVac_step clockOne (2+t) m, westVac_step clockTwo (2+t) m,
        ih (m+2) (by omega),ih (m+1) (by omega)]
      cases m with
      | zero =>
        rw [westVac_boundary,westVac_boundary]
        simp [clockOne,clockTwo, show ¬2+t<2 by omega]
      | succ m => rw [ih (m+1) (by omega)]

theorem west_noninjective : clockOne ≠ clockTwo ∧ Ltilde clockOne = Ltilde clockTwo := by
  constructor
  · intro same
    have h := congrFun same 1
    cases h
  · funext t
    cases t with
    | zero => exact equal_time_one 1 (by decide)
    | succ t =>
      have e := equal_later t 1 (by decide)
      simpa only [Ltilde, show t+1+1=2+t by omega] using e

def singletonCenter (t : Nat) : Bool := cell t 0

private theorem singleton_west : ∀ t m, westVac singletonCenter t m = cell t (-(m : Int)) := by
  intro t
  induction t with
  | zero =>
    intro m
    cases m with
    | zero => exact boundary .. 
    | succ m =>
      rw [vacuum_zero _ (by omega)]
      simp [cell]; omega
  | succ t ih =>
    intro m
    cases m with
    | zero => exact boundary ..
    | succ m =>
      rw [westVac_step,ih,ih,ih]
      change rule (cell t (-(↑(m+2) : Int))) (cell t (-(↑(m+1) : Int))) (cell t (-(m : Int))) =
        rule (cell t (-(↑(m+1) : Int)-1)) _ (cell t (-(↑(m+1) : Int)+1))
      rw [show -(↑(m+1) : Int)-1 = -(↑(m+2) : Int) by omega,
        show -(↑(m+1) : Int)+1 = -(m : Int) by omega]

private theorem singleton_east : ∀ t x, eastVac singletonCenter t x = cell t x := by
  intro t
  induction t with
  | zero =>
    intro x
    cases x with
    | zero => rfl
    | succ x =>
      change false = cell 0 (↑(x+1) : Int)
      simp [cell]; omega
  | succ t ih =>
    intro x
    cases x with
    | zero => rfl
    | succ x =>
      cases x with
      | zero =>
        change rule (singletonCenter t) (eastVac singletonCenter t 1) (eastVac singletonCenter t 2) = _
        rw [ih,ih]; rfl
      | succ x =>
        change rule (eastVac singletonCenter t (x+1)) (eastVac singletonCenter t (x+2))
          (eastVac singletonCenter t (x+3)) =
          rule (cell t ((↑(x+2) : Int)-1)) _ (cell t ((↑(x+2) : Int)+1))
        rw [ih,ih,ih,show (↑(x+2) : Int)-1=(↑(x+1) : Int) by omega,
          show (↑(x+2) : Int)+1=(↑(x+3) : Int) by omega]

theorem singleton_fixed_point (t : Nat) :
    singletonCenter (t+1) =
      xor (sh1 (Ltilde singletonCenter) t) (singletonCenter t || sh1 (R singletonCenter) t) := by
  change rule (cell t (-1)) (cell t 0) (cell t 1) = _
  have w : westVac singletonCenter t 1 = cell t (-1) := singleton_west t 1
  have e0 : eastVac singletonCenter t 1 = cell t 1 := singleton_east t 1
  rw [← w, ← e0, west_col1]
  have e := congrFun (adjacent_column singletonCenter 0) t
  change eastVac singletonCenter t 1 = sh1 (R singletonCenter) t at e
  rw [e]
  rfl

private theorem all_white_before (c : Nat → Bool) (t : Nat) (quiet : ∀ j<t, c j=false) :
    ∀ m>0, westVac c t m = false := by
  induction t with
  | zero => exact fun _ h => vacuum_zero c h
  | succ t ih =>
    intro m hm
    rw [blank_birth c (ih (fun j hj=>quiet j (by omega))) m hm, quiet t (by omega)]
    simp

private theorem first_black {c : Nat → Bool} (existsBlack : ∃ t, c t=true) :
    ∃ t, c t=true ∧ ∀ j<t, c j=false := by
  classical
  obtain ⟨t,h⟩ := existsBlack
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases earlier : ∃ j<t, c j=true
    · obtain ⟨j,hj,hb⟩ := earlier
      exact ih j hj hb
    · refine ⟨t,h,?_⟩
      intro j hj
      cases b : c j
      · rfl
      · exact False.elim (earlier ⟨j,hj,b⟩)

private theorem eventually_shift {c : Nat → Bool} (ep : EventuallyPeriodic c) (k : Nat) :
    EventuallyPeriodic (fun t => c (k+t)) := by
  obtain ⟨T,P,pos,h⟩ := ep
  exact ⟨T,P,pos, fun t ht => by simpa [Nat.add_assoc] using h (k+t) (by omega)⟩

theorem west_vacuum_aperiodic {c : Nat → Bool} (periodic : EventuallyPeriodic c)
    (nonzero : ∃ t, c t=true) : ¬ EventuallyPeriodic (Ltilde c) := by
  intro head
  obtain ⟨t,black,before⟩ := first_black nonzero
  let x := westVac c (t+1)
  have full : Width x 1 := by
    refine ⟨by decide, ?_, ?_⟩
    · rw [show x 1 = westVac c (t+1) 1 by rfl, blank_birth c (all_white_before c t before) 1 (by decide)]
      simpa using black
    · intro m hm
      rw [show x m = westVac c (t+1) m by rfl, blank_birth c (all_white_before c t before) m (by omega)]
      simp [show m≠1 by omega]
  apply west_head_aperiodic full (eventually_shift periodic (t+1))
  have same (u : Nat) : Ltilde c (t+u) = west (fun j=>c (t+1+j)) x u 1 := by
    unfold Ltilde
    rw [show t+u+1=t+1+u by omega]
    exact restart c blank (t+1) u 1
  have eq : (fun u=>Ltilde c (t+u)) = (fun u=>west (fun j=>c (t+1+j)) x u 1) := funext same
  rw [← eq]
  exact eventually_shift head t

/-! ## Part 4: Invertible 1-step Mealy-transducer representation of driven-west Rule 30 -/

abbrev Word := Nat → Bool

def tl (z : Word) : Word := fun n => z (n+1)

def cons (b : Bool) (z : Word) : Word
  | 0 => b
  | n+1 => z n

theorem cons_uncons (z : Word) : cons (z 0) (tl z) = z := by
  funext n
  cases n <;> rfl

def run (u v : Bool) (z : Word) : Nat → Bool
  | 0 => xor (z 0) (u || v)
  | n+1 => run (z 0) u (tl z) n

def runInv (u v : Bool) (y : Word) : Nat → Bool
  | 0 => xor (y 0) (u || v)
  | n+1 => runInv (xor (y 0) (u || v)) u (tl y) n

def a (z : Word) := run false false z
def b (z : Word) := run true false z
def ai (z : Word) := runInv false false z
def bi (z : Word) := runInv true false z

def σ (z : Word) : Word := cons (!z 0) (tl z)

private theorem xor_cancel (x y : Bool) : xor (xor x y) y = x := by
  cases x <;> cases y <;> rfl

theorem run_inverse (u v : Bool) (z : Word) : runInv u v (run u v z) = z := by
  funext n
  induction n generalizing u v z with
  | zero => exact xor_cancel _ _
  | succ n ih =>
    change runInv (xor (xor (z 0) (u || v)) (u || v)) u (run (z 0) u (tl z)) n = z (n+1)
    rw [xor_cancel]
    exact ih _ _ _

theorem inverse_run (u v : Bool) (y : Word) : run u v (runInv u v y) = y := by
  funext n
  induction n generalizing u v y with
  | zero => exact xor_cancel _ _
  | succ n ih =>
    exact ih (xor (y 0) (u || v)) u (tl y)

theorem flip_involutive (z : Word) : σ (σ z) = z := by
  funext n
  cases n with
  | zero => cases h : z 0 <;> simp [σ,cons,h]
  | succ n => rfl

theorem a0 (z : Word) : a (cons false z) = cons false (a z) := by
  funext n
  cases n <;> rfl
theorem a1 (z : Word) : a (cons true z) = cons true (b z) := by
  funext n
  cases n <;> rfl
theorem b0 (z : Word) : b (cons false z) = cons true (σ (a z)) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => cases h : z 0 <;> simp [σ,cons,tl,a,b,run,h]
    | succ n => rfl
theorem b1 (z : Word) : b (cons true z) = cons false (b z) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

private theorem flip_cons (q : Bool) (z : Word) : σ (cons q z) = cons (!q) z := rfl

def F (c : Bool) (z : Word) (m : Nat) : Bool :=
  xor (z (m+1)) (z m || if m=0 then c else z (m-1))

private theorem read_run (u v : Bool) (z : Word) (n : Nat) :
    run u v z (n+2) = xor (z (n+2)) (z (n+1) || z n) := by
  induction n generalizing u v z with
  | zero => rfl
  | succ n ih => exact ih (z 0) u (tl z)

theorem transducer_bridge (c : Bool) (z : Word) : F c z = tl (run c false z) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    change xor (z (n+2)) (z (n+1) || z n) = run c false z (n+2)
    exact (read_run _ _ _ _).symm

theorem transducer_false (z : Word) : F false z = tl (a z) := transducer_bridge false z
theorem transducer_true (z : Word) : F true z = tl (b z) := transducer_bridge true z


def westTail (c seed : Word) (t : Nat) : Word := fun m => west c seed t (m+1)

theorem actual_west_step (c seed : Word) (t : Nat) :
    westTail c seed (t+1) = F (c t) (westTail c seed t) := by
  funext m
  unfold westTail F
  rw [step]
  cases m with
  | zero => rw [boundary]; rfl
  | succ m => rfl


end Ruliology.CellularAutomata.Rule30ChiralVacuumDuality
