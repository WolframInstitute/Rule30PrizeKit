module

public import Ruliology.CellularAutomata.Rule30AllWidthPureEther

/-!
# Eleven-cycle all-`k` radiating pure-ether brick erosion and backward-cone tick-one lift

Extends `Rule30AllWidthPureEther` across eleven consecutive 26-double-step controlled brick
erosions (`cycle1`..`cycle11`), giving a 442-double-step controlled `Walk` from
`etherRow 3 0 (17 + 7 * (k + 11))` to `frame k 0 (tail 77 …)` for every remaining brick count
`k : Nat` (`ignition_and_11_cycles`). Also proves two-step eastern causal blindness
(`short_walk_no_east`) and characterizes exact tick-one physical right-half realizability of
seven-cell phase-3 ether prefixes via the backward row map `reverseRow` (`reverse_spec`,
`tick_one_lift`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30RadiatingEtherEscape
open Rule30Jen Rule30Ether Rule30EtherLockTower Rule30SidewaysLocks Rule30PureEtherEscape
open Rule30StripCertificates Rule30PeriodTwoSideways Rule30PeriodTwoCoupled Rule30AllWidthPureEther

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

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

def tail (n w : Nat) := front ++ decodeW n w

theorem retained_fourth (k : Nat) :
    run 0 (frame (k+1) 0 (tail 21 0x2674)) 26 = frame k 0 (tail 28 0xdbf48fc) :=
  cycle_from_check _ _ _ (by decide +kernel) (by decide +kernel) k

theorem retained_fourth_walk (k : Nat) :
    Walk ((frame (k+1) 0 front ++ wake2) ++ decodeW 7 0) 26
      (frame k 0 (tail 28 0xdbf48fc)) := by
  have shape : front ++ wake2 ++ decodeW 7 0 = tail 21 0x2674 := by decide
  rw [← pad_append,← pad_append,shape,← retained_fourth]
  exact run_walk _ _ _

private theorem lin3_take : ∀ (l : List Bool) (m : Nat), (lin3 l).take m = lin3 (l.take (m + 2))
  | [], m => by cases m <;> rfl
  | [_], m => by cases m <;> rfl
  | [_, _], m => by cases m <;> rfl
  | _ :: _ :: _ :: _, 0 => rfl
  | a :: b :: c :: rest, m + 1 => by
    show xor a (b || c) :: (lin3 (b :: c :: rest)).take m = lin3 (a :: b :: c :: rest.take m)
    rw [lin3_take (b :: c :: rest) m]
    rfl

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

theorem short_walk : dstep [false,false] false true = [true,true] ∧
    dstep [true,true] false false = [false,false] := by decide

theorem short_walk_no_east (a b c d x y z v : Bool) (rest : List Bool) :
    let w := false :: false :: a :: b :: c :: d :: rest
    (dstep w x y).take 2 = [true,true] →
      (dstep (dstep w x y) z v).take 2 ≠ [false,false] := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [dstep,lin3]

abbrev Edge := Bool × Bool × List Bool

def cells (p : Edge) := p.1 :: p.2.1 :: p.2.2

def reverseRow : List Bool → Edge → Edge
  | [], e => e
  | o :: os, e =>
    let p := reverseRow os e
    (o ^^ (p.1 || p.2.1), p.1, p.2.1 :: p.2.2)

theorem reverse_join (u v : List Bool) (e : Edge) :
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

theorem west_of_brick (e : Edge) : (reverseRow (etherRow 3 0 7) e).1 = true := by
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

theorem cycle1 (k : Nat) :
    Walk (frame (k+1) 0 front) 26 (frame k 0 (tail 7 0x74)) := by
  rw [← cycle_from_check 0xd8a9c8972a19 front (tail 7 0x74) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem cycle2 (k : Nat) :
    Walk (frame (k+1) 0 (tail 7 0x74)) 26 (frame k 0 (tail 14 0x2674)) := by
  rw [← cycle_from_check 0x400000000 (tail 7 0x74) (tail 14 0x2674) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem cycle3 (k : Nat) :
    Walk (frame (k+1) 0 (tail 14 0x2674)) 26 (frame k 0 (tail 21 0x2674)) := by
  rw [← cycle_from_check 0x60041180 (tail 14 0x2674) (tail 21 0x2674) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem cycle4 (k : Nat) :
    Walk (frame (k+1) 0 (tail 21 0x2674)) 26 (frame k 0 (tail 28 0xb69a674)) := by
  rw [← cycle_from_check 0x33534cb089267 (tail 21 0x2674) (tail 28 0xb69a674) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem cycle5 (k : Nat) :
    Walk (frame (k+1) 0 (tail 28 0xb69a674)) 26 (frame k 0 (tail 35 0x5e210bafc)) := by
  rw [← cycle_from_check 0x1ce38135b70cf (tail 28 0xb69a674) (tail 35 0x5e210bafc) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem cycle6 (k : Nat) :
    Walk (frame (k+1) 0 (tail 35 0x5e210bafc)) 26 (frame k 0 (tail 42 0x1b66de8fd81)) := by
  rw [← cycle_from_check 0x6503391ff24c1 (tail 35 0x5e210bafc) (tail 42 0x1b66de8fd81) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem cycle7 (k : Nat) :
    Walk (frame (k+1) 0 (tail 42 0x1b66de8fd81)) 26 (frame k 0 (tail 49 0xc939d2b8bafc)) := by
  rw [← cycle_from_check 0xf60d44087a3e9 (tail 42 0x1b66de8fd81) (tail 49 0xc939d2b8bafc) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem cycle8 (k : Nat) :
    Walk (frame (k+1) 0 (tail 49 0xc939d2b8bafc)) 26 (frame k 0 (tail 56 0x6fae85c67b7581)) := by
  rw [← cycle_from_check 0xb5fac9a212bec (tail 49 0xc939d2b8bafc) (tail 56 0x6fae85c67b7581) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem cycle9 (k : Nat) :
    Walk (frame (k+1) 0 (tail 56 0x6fae85c67b7581)) 26 (frame k 0 (tail 63 0xd8b7854e4c9f03c)) := by
  rw [← cycle_from_check 0x5850ae4b67de8 (tail 56 0x6fae85c67b7581) (tail 63 0xd8b7854e4c9f03c) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem cycle10 (k : Nat) :
    Walk (frame (k+1) 0 (tail 63 0xd8b7854e4c9f03c)) 26 (frame k 0 (tail 70 0xa3c757973cb06e6b1)) := by
  rw [← cycle_from_check 0x0 (tail 63 0xd8b7854e4c9f03c) (tail 70 0xa3c757973cb06e6b1) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem cycle11 (k : Nat) :
    Walk (frame (k+1) 0 (tail 70 0xa3c757973cb06e6b1)) 26 (frame k 0 (tail 77 0x86868304516899ba8fc)) := by
  rw [← cycle_from_check 0x6cf77d1252f07 (tail 70 0xa3c757973cb06e6b1) (tail 77 0x86868304516899ba8fc) (by decide +kernel) (by decide +kernel) k]
  exact run_walk _ _ _

theorem join_walk {a b c n m} (h : Walk a n b) (h' : Walk b m c) : Walk a (n+m) c := by
  induction h' with
  | start => exact h
  | step prev x y ih => exact ih.step x y

theorem ignition_and_4_cycles (k : Nat) :
    Walk (etherRow 3 0 (17+7*(k+4))) 260 (frame k 0 (tail 28 0xb69a674)) := by
  have p0 := ignition_walk (k+4)
  have p1 := join_walk p0 (cycle1 (k+3))
  have p2 := join_walk p1 (cycle2 (k+2))
  have p3 := join_walk p2 (cycle3 (k+1))
  have p4 := join_walk p3 (cycle4 k)
  exact p4

theorem ignition_and_5_cycles (k : Nat) :
    Walk (etherRow 3 0 (17+7*(k+5))) 286 (frame k 0 (tail 35 0x5e210bafc)) := by
  have p0 := ignition_walk (k+5)
  have p1 := join_walk p0 (cycle1 (k+4))
  have p2 := join_walk p1 (cycle2 (k+3))
  have p3 := join_walk p2 (cycle3 (k+2))
  have p4 := join_walk p3 (cycle4 (k+1))
  have p5 := join_walk p4 (cycle5 k)
  exact p5

theorem ignition_and_6_cycles (k : Nat) :
    Walk (etherRow 3 0 (17+7*(k+6))) 312 (frame k 0 (tail 42 0x1b66de8fd81)) := by
  have p0 := ignition_walk (k+6)
  have p1 := join_walk p0 (cycle1 (k+5))
  have p2 := join_walk p1 (cycle2 (k+4))
  have p3 := join_walk p2 (cycle3 (k+3))
  have p4 := join_walk p3 (cycle4 (k+2))
  have p5 := join_walk p4 (cycle5 (k+1))
  have p6 := join_walk p5 (cycle6 k)
  exact p6

theorem ignition_and_11_cycles (k : Nat) :
    Walk (etherRow 3 0 (17+7*(k+11))) 442 (frame k 0 (tail 77 0x86868304516899ba8fc)) := by
  have p0 := ignition_walk (k+11)
  have p1 := join_walk p0 (cycle1 (k+10))
  have p2 := join_walk p1 (cycle2 (k+9))
  have p3 := join_walk p2 (cycle3 (k+8))
  have p4 := join_walk p3 (cycle4 (k+7))
  have p5 := join_walk p4 (cycle5 (k+6))
  have p6 := join_walk p5 (cycle6 (k+5))
  have p7 := join_walk p6 (cycle7 (k+4))
  have p8 := join_walk p7 (cycle8 (k+3))
  have p9 := join_walk p8 (cycle9 (k+2))
  have p10 := join_walk p9 (cycle10 (k+1))
  have p11 := join_walk p10 (cycle11 k)
  exact p11


end Ruliology.CellularAutomata.Rule30RadiatingEtherEscape
