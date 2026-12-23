module

public import Ruliology.CellularAutomata.Rule30PureEtherEscape
public import Ruliology.CellularAutomata.Rule30DrivenPrefix

/-!
# Parametric brick-frame schedules, light-cone projection, and tick-one backward row inversion

Establishes parametric `k`-brick frame transport for controlled double-step schedules (`run_walk`,
`schedule_frames`, `checkFrames_sound`, `cycle_from_check`), `m + 2 * n` causal light-cone
independence of `n`-step double-step prefixes (`cone_step`, `cone_runs`), the two-step width-2
eastern obstruction (`short_walk_no_east`), exact right-to-left row inversion (`reverseRow`,
`reverse_spec`) lifting any tick-one window `etherRow 3 0 W ++ w` with `7 ≤ W` to a finitely
supported right half `R` (`tick_one_lift`, `lift_width`), and the exact equivalence between
finitely supported tick-one `W`-cell ether-prefix gate deviations before step `T` and bounded
`M`-bit suffix trajectories under `2 * T ≤ W + M + 1` (`cone_head`, `physical_cone_iff`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EtherWalkEquivalence

open Rule30Jen Rule30Ether Rule30EtherLockTower Rule30SidewaysLocks Rule30PureEtherEscape
open Rule30StripCertificates Rule30PeriodTwoSideways Rule30PeriodTwoCoupled

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Double-step strip trajectory from `v` reading two eastern input bits per step from `s`. -/
def run (s : Nat) (v : List Bool) : Nat → List Bool
  | 0 => v
  | n+1 => dstep (run s v n) (s.testBit (2*n)) (s.testBit (2*n+1))

/-- Alternating phase `0, 2, 0, 2, …` of the seven-cell ether brick under double steps. -/
def clock (n : Nat) := 2*(n%2)

theorem run_walk (s : Nat) (v : List Bool) (n : Nat) : Walk v n (run s v n) := by
  induction n with
  | zero => exact .start
  | succ n ih => exact ih.step _ _

private theorem prepend_transition (k f : Nat) (hf : f=0 ∨ f=2) (v u : List Bool) (x y : Bool)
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

/-- Boolean check that `N + 1` consecutive double steps along `s` preserve the six-cell ether prefix. -/
def checkFrames (s : Nat) : Nat → Nat → List Bool → Bool
  | 0,t,w => w == frame 0 (clock t) (w.drop 6)
  | n+1,t,w => w == frame 0 (clock t) (w.drop 6) &&
      checkFrames s n (t+1) (dstep w (s.testBit (2*t)) (s.testBit (2*t+1)))

private theorem checked_interval {s v} : ∀ n t, checkFrames s n t (run s v t) = true →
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

private theorem pure_pad (k : Nat) :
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

private theorem pad_append (k : Nat) (v u : List Bool) :
    frame k 0 (v++u) = frame k 0 v ++ u := by
  induction k with
  | zero => simp [frame,List.append_assoc]
  | succ k ih => simp [frame,ih,List.append_assoc]


theorem cycle_from_check (s : Nat) (a b : List Bool)
    (fits : checkFrames s 26 0 (frame 1 0 a) = true)
    (ends : (run s (frame 1 0 a) 26).drop 6 = b) (k : Nat) :
    run s (frame (k+1) 0 a) 26 = frame k 0 b := by
  have pad (j : Nat) : frame j 0 ((frame 1 0 a).drop 6) = frame (j+1) 0 a := by
    induction j with
    | zero => rfl
    | succ j ih => rw [frame,ih]; rfl
  rw [← pad]
  exact (schedule_frames s 26 (frame 1 0 a) (checkFrames_sound fits) k).trans
    (congrArg (frame k 0) ends)



theorem cone_step (w : List Bool) (m : Nat) (hm : m+2 ≤ w.length) (x y : Bool) :
    (dstep w x y).take m = lin3 (true :: lin3 (false :: w.take (m+2))) := by
  unfold dstep
  rw [lin3_take]
  change lin3 (true :: (lin3 (false :: (w ++ [x,y]))).take (m+1)) = _
  rw [lin3_take]
  change lin3 (true :: lin3 (false :: (w ++ [x,y]).take (m+2))) = _
  rw [List.take_append_of_le_length hm]

theorem cone_runs (s z : Nat) (v w : List Bool) (n m : Nat)
    (hv : m+2*n ≤ v.length) (hw : m+2*n ≤ w.length)
    (eq : v.take (m+2*n) = w.take (m+2*n)) :
    (run s v n).take m = (run z w n).take m := by
  have len (i r : Nat) (u : List Bool) : (run r u i).length = u.length :=
    (run_walk r u i).length_eq
  induction n generalizing m with
  | zero => simpa [run] using eq
  | succ n ih =>
    simp only [run]
    rw [cone_step _ m (by rw [len]; omega), cone_step _ m (by rw [len]; omega)]
    rw [ih (m+2) (by omega) (by omega) (by simpa only [show m+2+2*n=m+2*(n+1) by omega] using eq)]

private theorem short_walk : dstep [false,false] false true = [true,true] ∧
    dstep [true,true] false false = [false,false] := by decide

theorem short_walk_no_east (a b c d x y z v : Bool) (rest : List Bool) :
    let w := false :: false :: a :: b :: c :: d :: rest
    (dstep w x y).take 2 = [true,true] →
      (dstep (dstep w x y) z v).take 2 ≠ [false,false] := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [dstep,lin3]

/-- Two trailing right-boundary cells paired with the reconstructed row suffix to their east. -/
abbrev Edge := Bool × Bool × List Bool

/-- Flattens an `Edge` triple `(a, b, l)` into the row list `a :: b :: l`. -/
def cells (p : Edge) := p.1 :: p.2.1 :: p.2.2

/-- Right-to-left preimage sweep inverting `lin3` from an `Edge` boundary condition. -/
def reverseRow : List Bool → Edge → Edge
  | [], e => e
  | o :: os, e =>
    let p := reverseRow os e
    (o ^^ (p.1 || p.2.1), p.1, p.2.1 :: p.2.2)

private theorem reverse_join (u v : List Bool) (e : Edge) :
    reverseRow (u++v) e = reverseRow u (reverseRow v e) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append,reverseRow,ih]

theorem reverse_spec (w : List Bool) (e : Edge) :
    lin3 (cells (reverseRow w e)) = w ++ lin3 (cells e) ∧
    (cells (reverseRow w e)).length = w.length + (cells e).length := by
  induction w with
  | nil => simp [reverseRow]
  | cons a w ih =>
    generalize hp : reverseRow w e = p at ih ⊢
    obtain ⟨b,c,l⟩ := p
    simp only [reverseRow,hp]
    have first : rule (a ^^ (b || c)) b c = a := by cases a <;> cases b <;> cases c <;> decide
    change rule (a ^^ (b || c)) b c :: lin3 (b::c::l) = _ ∧
      (cells (b,c,l)).length+1 = _
    rw [first]
    constructor
    · exact congrArg (List.cons a) ih.1
    · rw [ih.2,List.length_cons]; omega

private theorem west_of_brick (e : Edge) : (reverseRow (etherRow 3 0 7) e).1 = true := by
  obtain ⟨a,b,l⟩ := e
  cases a <;> cases b <;> rfl

theorem tick_one_lift (suffix : List Bool) :
    ∃ R, Rule30ZeroBoundary.FinSupp R ∧
      winW (7+suffix.length) R 1 = etherRow 3 0 7 ++ suffix := by
  let w := etherRow 3 0 7 ++ suffix
  let e : Edge := (false,false,[])
  let p := reverseRow w e
  let r := cells p
  let R := fun i => r.getD i false
  have west : p.1 = true := by
    change (reverseRow (etherRow 3 0 7 ++ suffix) e).1 = true
    rw [reverse_join,west_of_brick]
  have len : r.length = w.length+2 := (reverse_spec w e).2
  have init (i : Nat) : drv altCol R 0 i = R i := by
    cases i with
    | zero => exact west.symm
    | succ i => rfl
  refine ⟨R,⟨r.length,fun k hk => ?_⟩,?_⟩
  · simp [R,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : r.length ≤ k)]
  · have size : w.length = 7+suffix.length := by
      change (etherRow 3 0 7 ++ suffix).length = _
      rw [List.length_append]; rfl
    rw [← size]
    change seg (fun i => drv altCol R 1 (0+i+1)) w.length = w
    calc
      _ = lin3 (seg R (w.length+2)) := by
        rw [lin3_seg]
        apply Rule30Ether.seg_congr
        intro i _
        simp only [Nat.zero_add]
        change rule (drv altCol R 0 i) (drv altCol R 0 (i+1)) (drv altCol R 0 (i+2)) = _
        simp only [init]
        rfl
      _ = lin3 r := by rw [← len]; exact congrArg lin3 (seg_getD_self r)
      _ = w := by
        have h := (reverse_spec w e).1
        rw [show lin3 (cells e) = [] from rfl,List.append_nil] at h
        exact h


private def emit (a b : Bool) := [true,true,true,!(a || b),a || b]

private theorem reverse_brick (a b : Bool) (l : List Bool) :
    reverseRow (brick 0) (a,b,l) = (true,true,emit a b ++ a :: b :: l) := by
  cases a <;> cases b <;> rfl

private def stack : Nat → List Bool → List Bool
  | 0, l => l
  | d+1, l => emit true true ++ true :: true :: stack d l

private theorem split_brick (n : Nat) :
    etherRow 3 0 (7+n) = brick 0 ++ etherRow 3 0 n := by
  unfold brick etherRow
  rw [seg_join _ 7 n]
  congr 1
  apply Rule30Ether.seg_congr
  intro i _
  apply ether_congr _ rfl
  omega

private theorem reverse_bricks (d : Nat) (a b : Bool) (l : List Bool) :
    reverseRow (etherRow 3 0 (7*(d+1))) (a,b,l) =
      (true,true,stack d (emit a b ++ a :: b :: l)) := by
  induction d with
  | zero => exact reverse_brick _ _ _
  | succ d ih =>
    rw [show 7*(d+1+1)=7+7*(d+1) by omega,split_brick,reverse_join,ih,reverse_brick]
    rfl

private theorem reverse_suffix (d : Nat) (w : List Bool) (e : Edge) :
    let p := reverseRow w e
    reverseRow (etherRow 3 0 (7*(d+1)) ++ w) e =
      (true,true,stack d (emit p.1 p.2.1 ++ cells p)) := by
  rw [reverse_join]
  exact reverse_bricks _ _ _ _

private theorem lift_bricks (d : Nat) (w : List Bool) :
    ∃ R, Rule30ZeroBoundary.FinSupp R ∧
      winW (7*(d+1)+w.length) R 1 = etherRow 3 0 (7*(d+1)) ++ w := by
  have h := tick_one_lift (etherRow 3 0 (7*d) ++ w)
  rw [List.length_append,etherRow,length_seg] at h
  rw [show 7*(d+1)=7+7*d by omega,split_brick,Nat.add_assoc,List.append_assoc]
  exact h

theorem lift_width {W : Nat} (hw : 7 ≤ W) (w : List Bool) :
    ∃ R, Rule30ZeroBoundary.FinSupp R ∧ winW (W+w.length) R 1 = etherRow 3 0 W ++ w := by
  obtain ⟨n,rfl⟩ : ∃ n, W=7+n := ⟨W-7,by omega⟩
  have h := tick_one_lift (etherRow 3 0 n ++ w)
  rw [List.length_append,etherRow,length_seg] at h
  rw [split_brick,Nat.add_assoc,List.append_assoc]
  exact h

private theorem cone_window (R : Nat → Bool) (n m : Nat) :
    (run 0 (winW (m+2*n) R 1) n).take m = winW m R (2*n+1) := by
  induction n generalizing m with
  | zero => rw [run,take_window _ _ _ _ (by omega)]
  | succ n ih =>
    rw [show m+2*(n+1)=m+2+2*n by omega,run,cone_step _ _ (by
      rw [(run_walk _ _ _).length_eq,winW,rowOf,length_seg]; omega),ih (m+2)]
    rw [show 2*(n+1)+1=2*n+1+2 by omega,← take_window (m+2) m _ R (by omega),
      winW_dstep _ _ _ (by omega),cone_step _ _ (by rw [winW,rowOf,length_seg];omega),
      take_window _ _ _ _ (by omega)]

theorem cone_head (R : Nat → Bool) (n W : Nat) (hw : 1+2*n ≤ W) :
    (run 0 (winW W R 1) n).headD false = u R n := by
  have len (w : Nat) : (winW w R 1).length = w := length_seg _ _
  have h := cone_runs 0 0 (winW W R 1) (winW (1+2*n) R 1) n 1
    (by rw [len]; omega) (by rw [len];omega)
    (by rw [take_window _ _ _ _ hw,take_window _ _ _ _ (by omega)])
  rw [cone_window] at h
  have e := congrArg (fun w : List Bool => w.headD false) h
  simp only [winW_head] at e
  change _ = Rule30Ether.drv altCol R (2*n+1) 1
  cases he : run 0 (winW W R 1) n <;> rw [he] at e <;> exact e

theorem physical_cone_iff {W M T : Nat} (hw : 7 ≤ W) (size : 2*T ≤ W+M+1) :
    (∃ R, Rule30ZeroBoundary.FinSupp R ∧ winW W R 1 = etherRow 3 0 W ∧
      ∃ s < T, u R s ≠ decide (s%2=1)) ↔
    (∃ w : List Bool, w.length = M ∧ ∃ s < T,
      (run 0 (etherRow 3 0 W ++ w) s).headD false ≠ decide (s%2=1)) := by
  constructor
  · rintro ⟨R,_,pre,s,hs,bad⟩
    let v := winW (W+M) R 1
    have len : v.length = W+M := length_seg _ _
    have take : v.take W = etherRow 3 0 W := (take_window _ _ _ _ (by omega)).trans pre
    refine ⟨v.drop W,by rw [List.length_drop,len]; omega,s,hs,?_⟩
    rw [← take,List.take_append_drop,cone_head _ _ _ (by omega)]
    exact bad
  · rintro ⟨w,len,s,hs,bad⟩
    obtain ⟨R,fin,h⟩ := lift_width hw w
    rw [len] at h
    refine ⟨R,fin,?_,s,hs,?_⟩
    · rw [← take_window (W+M) W 1 R (by omega),h]
      have length : (etherRow 3 0 W).length = W := length_seg _ _
      exact List.take_left' length
    · rwa [← h,cone_head _ _ _ (by omega)] at bad


end Ruliology.CellularAutomata.Rule30EtherWalkEquivalence
