module

public import Ruliology.CellularAutomata.Rule30PureEtherEscape

/-!
# Parametric pure-ether ignition, repeat-schedule obstruction, and three-cycle wake erosion

Constructs a 156-double-step controlled `Rule30PureEtherEscape.Walk` (`ignition_walk`) that
converts `etherRow 3 0 (17 + 7 * k)` into `frame k 0 (front ++ wake)` for every remaining brick
count `k : Nat`, proves a 26-double-step brick-erosion step (`macro_walk`), shows that repeating
the same schedule fails at double-step `2` (`second_step_cannot_lift`), and verifies repaired
second and third 26-double-step brick erosions with evolving eastern wake across all `k : Nat`
(`repaired_macro`, `third_macro`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30AllWidthPureEther
open Rule30Ether Rule30EtherLockTower Rule30SidewaysLocks Rule30PureEtherEscape
open Rule30StripCertificates Rule30PeriodTwoSideways Rule30PeriodTwoCoupled
open Rule30Jen

def front := decodeW 11 0x4c8
def wake := decodeW 7 0x74
def ignition := 0xcbce1fd1bf10060176ccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
def erosion := 0xd8a9c8972a19
def run (s : Nat) (v : List Bool) : Nat → List Bool
  | 0 => v
  | n+1 => dstep (run s v n) (s.testBit (2*n)) (s.testBit (2*n+1))

def clock (n : Nat) := 2*(n%2)

theorem run_walk (s : Nat) (v : List Bool) (n : Nat) : Walk v n (run s v n) := by
  induction n with
  | zero => exact .start
  | succ n ih => exact ih.step _ _

theorem prepend_transition (k f : Nat) (hf : f=0 ∨ f=2) (v u : List Bool) (x y : Bool)
    (base : dstep (frame 0 f v) x y = frame 0 ((f+2)%4) u) :
    dstep (frame k f v) x y = frame k ((f+2)%4) u := by
  induction k with
  | zero => exact base
  | succ k ih => rw [next_brick k f hf,ih]; rfl

theorem schedule_frames (s N : Nat) (v : List Bool)
    (fits : ∀ i, i ≤ N → run s v i = frame 0 (clock i) ((run s v i).drop 6))
    (k : Nat) :
    run s (frame k 0 (v.drop 6)) N = frame k (clock N) ((run s v N).drop 6) := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [run,ih (fun i hi => fits i (by omega))]
    have hf : clock n=0 ∨ clock n=2 := by unfold clock; omega
    have time : clock (n+1) = (clock n+2)%4 := by unfold clock; omega
    rw [time]
    apply prepend_transition k _ hf
    rw [← fits n (by omega),← time]
    exact fits (n+1) (by omega)

def checkFrames (s : Nat) : Nat → Nat → List Bool → Bool
  | 0,t,w => w == frame 0 (clock t) (w.drop 6)
  | n+1,t,w => w == frame 0 (clock t) (w.drop 6) &&
      checkFrames s n (t+1) (dstep w (s.testBit (2*t)) (s.testBit (2*t+1)))

theorem checked_interval {s v} : ∀ n t, checkFrames s n t (run s v t) = true →
    ∀ i, t ≤ i → i ≤ t+n → run s v i = frame 0 (clock i) ((run s v i).drop 6) := by
  intro n
  induction n with
  | zero =>
    intro t ok i lo hi
    obtain rfl : i=t := by omega
    exact beq_iff_eq.mp ok
  | succ n ih =>
    intro t ok i lo hi
    obtain ⟨now,more⟩ := (Bool.and_eq_true _ _).mp ok
    by_cases e : i=t
    · subst i; exact beq_iff_eq.mp now
    · exact ih (t+1) more i (by omega) (by omega)

theorem checkFrames_sound {s N v} (h : checkFrames s N 0 v = true) (i : Nat) (hi : i ≤ N) :
    run s v i = frame 0 (clock i) ((run s v i).drop 6) :=
  checked_interval (v:=v) N 0 h i (Nat.zero_le i) (by omega)

theorem pure_pad (k : Nat) :
    frame k 0 ((etherRow 3 0 17).drop 6) = etherRow 3 0 (17+7*k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [frame,ih,show 17+7*(k+1)=7+(17+7*k) by omega]
    unfold brick etherRow
    rw [seg_join _ 7 (17+7*k)]
    congr 1
    apply Rule30Ether.seg_congr
    intro i _
    apply ether_congr _ rfl
    omega

theorem pad_append (k : Nat) (v u : List Bool) :
    frame k 0 (v++u) = frame k 0 v ++ u := by
  induction k with
  | zero => simp [frame,List.append_assoc]
  | succ k ih => simp [frame,ih,List.append_assoc]

theorem ignition_eq (k : Nat) :
    run ignition (etherRow 3 0 (17+7*k)) 156 = frame k 0 front := by
  rw [← pure_pad]
  have h := schedule_frames ignition 156 (etherRow 3 0 17)
    (checkFrames_sound (by decide +kernel)) k
  exact h.trans (congrArg (frame k 0) (by decide +kernel))

theorem ignition_walk (k : Nat) :
    Walk (etherRow 3 0 (17+7*k)) 156 (frame k 0 front) :=
  ignition_eq k ▸ run_walk _ _ _

theorem macro_eq (k : Nat) :
    run erosion (frame (k+1) 0 front) 26 = frame k 0 front ++ wake := by
  let v := frame 1 0 front
  have base (j : Nat) : frame j 0 (v.drop 6) = frame (j+1) 0 front := by
    induction j with
    | zero => decide
    | succ j ih => rw [frame,ih]; rfl
  rw [← base k,← pad_append]
  have h := schedule_frames erosion 26 v (checkFrames_sound (by decide +kernel)) k
  exact h.trans (congrArg (frame k 0) (by decide +kernel))

theorem macro_walk (k : Nat) :
    Walk (frame (k+1) 0 front) 26 (frame k 0 front ++ wake) :=
  macro_eq k ▸ run_walk _ _ _

theorem terminal_flip :
    ∃ w, Walk (frame 0 0 front) 17 w ∧ w.headD false ≠ decide (17%2=1) :=
  ⟨_,run_walk erosion _ _,by decide +kernel⟩

theorem first_step_lifts :
    ∀ a b : Bool, (dstep (frame 1 0 front ++ wake) a b).take 24 =
      run erosion (frame 1 0 front) 1 := by decide +kernel

theorem second_step_cannot_lift :
    ∀ a b c e : Bool, (dstep (dstep (frame 1 0 front ++ wake) a b) c e).take 24 ≠
      run erosion (frame 1 0 front) 2 := by decide +kernel

def repair := 0x400000000

theorem repaired_macro (k : Nat) :
    run repair (frame (k+1) 0 front ++ wake) 26 =
      (frame k 0 front ++ wake) ++ decodeW 7 0x4c := by
  let v := frame 1 0 front ++ wake
  have base (j : Nat) : frame j 0 (v.drop 6) = frame (j+1) 0 front ++ wake := by
    induction j with
    | zero => decide
    | succ j ih => rw [frame,ih]; simp only [frame,List.append_assoc]
  rw [← base k,← pad_append,← pad_append]
  have h := schedule_frames repair 26 v (checkFrames_sound (by decide +kernel)) k
  exact h.trans (congrArg (frame k 0) (by decide +kernel))

def wake2 := wake ++ decodeW 7 0x4c

theorem third_macro (k : Nat) :
    run 0x60041180 (frame (k+1) 0 front ++ wake2) 26 =
      (frame k 0 front ++ wake2) ++ decodeW 7 0 := by
  let v := frame 1 0 front ++ wake2
  have base (j : Nat) : frame j 0 (v.drop 6) = frame (j+1) 0 front ++ wake2 := by
    induction j with
    | zero => decide
    | succ j ih => rw [frame,ih]; simp only [frame,List.append_assoc]
  rw [← base k,← pad_append,← pad_append]
  have h := schedule_frames 0x60041180 26 v (checkFrames_sound (by decide +kernel)) k
  exact h.trans (congrArg (frame k 0) (by decide +kernel))


end Ruliology.CellularAutomata.Rule30AllWidthPureEther
