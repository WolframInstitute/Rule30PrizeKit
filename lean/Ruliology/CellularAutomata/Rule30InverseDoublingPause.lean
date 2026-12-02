module

public import Ruliology.CellularAutomata.Rule30InverseSpatialPeriod
public import Ruliology.CellularAutomata.Rule30PeriodicPreimageDepth
public import Ruliology.CellularAutomata.Rule30InverseSixBlack
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Jen

/-!
Two distinct preimages without isolated black cells can share an image
only if the image is eventually white to the east. A local rank on the
two pairs of entering cells decreases at every common black output.
In particular, a spatial period doubling in a preimage creates a
synchronizing isolated black cell.
The two-step bound in Rule30InverseSixBlack is used to align two lanes
offset by half the period. If the second predecessor has no isolated
black, a four-symbol pair observer gives one exceptional eight-state
cycle. Every other mixed image gains at most one doubling in three
inverse generations. Period-four and period-thirteen witnesses show the
exception is necessary and that four generations cannot replace three.

-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30InverseDoublingPause

open Rule30Realization (evol rule_left)
open Rule30Jen (rule)
open Rule30InverseSpatialPeriod (Period)
open Rule30PeriodicPreimageDepth (shift_int)

def IsolatedBlack (x : Int → Bool) (i : Int) : Prop :=
  x (i-1) = false ∧ x i = true ∧ x (i+1) = false

private def noIsolated (a b c : Bool) : Bool := a || !b || c

private def code (a b : Bool) : Nat := a.toNat + 2*b.toNat

private def rank (a A b B : Bool) : Nat :=
  match code a A, code b B with
  | 0, 1 | 0, 2 => 1
  | 1, 0 | 2, 0 => 2
  | 1, 1 | 2, 2 => 3
  | 1, 2 | 2, 1 => 4
  | 3, 1 | 3, 2 => 5
  | _, _ => 0

private theorem local_drop :
    ∀ a b c A B C : Bool,
      (a ≠ A ∨ b ≠ B) → (b ≠ B ∨ c ≠ C) →
      noIsolated a b c = true → noIsolated A B C = true →
      rule a b c = rule A B C →
      rank b B c C ≤ rank a A b B ∧
        (rule a b c = true → rank b B c C < rank a A b B) := by
  decide +kernel

private theorem noIsolated_of_not {x : Int → Bool} {i : Int}
    (h : ¬ IsolatedBlack x i) : noIsolated (x (i-1)) (x i) (x (i+1)) = true := by
  unfold IsolatedBlack at h
  cases a : x (i-1) <;> cases b : x i <;> cases c : x (i+1) <;>
    simp_all [noIsolated]

private theorem adjacent_earlier {x z : Int → Bool} (same : evol x 1 = evol z 1)
    (j : Int) (a : x j = z j) (b : x (j+1) = z (j+1)) :
    ∀ n : Nat, x (j-(n:Int)) = z (j-(n:Int)) ∧ x (j-(n:Int)+1) = z (j-(n:Int)+1) := by
  intro n
  induction n with
  | zero => simpa using And.intro a b
  | succ n ih =>
    have w := rule_left (x (j-n-1)) (x (j-n)) (x (j-n+1))
    have v := rule_left (z (j-n-1)) (z (j-n)) (z (j-n+1))
    have out := congrFun same (j-n)
    change rule (x (j-n-1)) (x (j-n)) (x (j-n+1)) =
      rule (z (j-n-1)) (z (j-n)) (z (j-n+1)) at out
    have e : x (j-n-1) = z (j-n-1) := by rw [w, v, out, ih.1, ih.2]
    simpa only [show j-((n+1:Nat):Int)=j-(n:Int)-1 by omega,
      show j-(n:Int)-1+1=j-(n:Int) by omega] using And.intro e ih.1

private theorem drop_has_limit (f : Nat → Nat)
    (mono : ∀ i, f (i+1) ≤ f i)
    (drop : ∀ a, ∃ i, a ≤ i ∧ f (i+1) < f i) : False := by
  have above (a i : Nat) (le : a ≤ i) : f i ≤ f a := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
    induction n with
    | zero => simp
    | succ n ih => exact Nat.le_trans (mono (a+n)) (ih (Nat.le_add_right a n))
  have strict : ∀ k, ∃ i, f i + k ≤ f 0 := by
    intro k
    induction k with
    | zero => exact ⟨0,by omega⟩
    | succ k ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨i,hi,lt⟩ := drop a
      have h := above a i hi
      exact ⟨i+1,by omega⟩
  obtain ⟨i,hi⟩ := strict (f 0+1)
  omega

/-- Two preimages of an image with black cells arbitrarily far east
cannot both avoid isolated black cells unless they coincide. -/
theorem avoiding_preimages_unique {x z : Int → Bool} (same : evol x 1 = evol z 1)
    (cofinal : ∀ a : Int, ∃ i ≥ a, evol x 1 i = true)
    (quietX : ∀ i, ¬ IsolatedBlack x i) (quietZ : ∀ i, ¬ IsolatedBlack z i) : x = z := by
  funext j
  by_cases equal : x j = z j
  · exact equal
  exfalso
  have adjacent (q : Int) (east : j ≤ q) : x q ≠ z q ∨ x (q+1) ≠ z (q+1) := by
    by_cases q0 : x q = z q
    · right
      intro q1
      have left := (adjacent_earlier same q q0 q1 (q-j).toNat).1
      rw [show q-((q-j).toNat:Int)=j by omega] at left
      exact equal left
    · exact Or.inl q0
  let f := fun n : Nat => rank (x (j+n)) (z (j+n)) (x (j+n+1)) (z (j+n+1))
  have step (n : Nat) : f (n+1) ≤ f n ∧
      (evol x 1 (j+(n:Int)+1) = true → f (n+1) < f n) := by
    let m := j+(n:Int)+1
    have eq := congrFun same m
    change rule (x (m-1)) (x m) (x (m+1)) = rule (z (m-1)) (z m) (z (m+1)) at eq
    have mid : m-1+1=m := by omega
    have left := adjacent (m-1) (by dsimp [m]; omega)
    rw [mid] at left
    have h := local_drop _ _ _ _ _ _ left
      (adjacent m (by dsimp [m]; omega))
      (noIsolated_of_not (quietX m)) (noIsolated_of_not (quietZ m)) eq
    have prev : m-1=j+(n:Int) := by dsimp [m]; omega
    rw [prev] at h
    have outDef : evol x 1 (j+(n:Int)+1) = rule (x (m-1)) (x m) (x (m+1)) := rfl
    rw [outDef, prev]
    simpa only [f, m, Int.natCast_succ, ← Int.add_assoc] using h
  apply drop_has_limit f (fun n => (step n).1)
  intro a
  obtain ⟨q,qlo,black⟩ := cofinal (j+(a:Int)+1)
  let n := (q-j-1).toNat
  have site : j+(n:Int)+1=q := by dsimp [n]; omega
  exact ⟨n,by dsimp [n]; omega,(step n).2 (by rw [site]; exact black)⟩

private theorem period_black_cofinal {y : Int → Bool} {p : Nat} (pos : 0 < p)
    (per : Period y p) (black : ∃ j, y j = true) :
    ∀ a : Int, ∃ i ≥ a, y i = true := by
  obtain ⟨j,hj⟩ := black
  intro a
  let n := (a-j).toNat
  have move : (n:Int)*1 ≤ (n:Int)*(p:Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  exact ⟨j+(n:Int)*(p:Int),by dsimp [n] at *; omega,(shift_int per n j).trans hj⟩

/-- Gaining a spatial period on a mixed image produces an isolated
black cell in the preimage. This also applies when the preimage
period was not known in advance. -/
theorem isolated_black_of_period_gain {x : Int → Bool} {p : Nat} (pos : 0 < p)
    (per : Period (evol x 1) p) (black : ∃ j, evol x 1 j = true)
    (gain : ¬ Period x p) : ∃ j, IsolatedBlack x j := by
  classical
  by_cases marker : ∃ j, IsolatedBlack x j
  · exact marker
  let z := fun j => x (j+(p:Int))
  have image : evol x 1 = evol z 1 := by
    funext j
    have eq : evol z 1 j = evol x 1 (j+(p:Int)) := by
      change rule (x (j-1+p)) (x (j+p)) (x (j+1+p)) =
        rule (x (j+p-1)) (x (j+p)) (x (j+p+1))
      rw [show j-1+(p:Int)=j+p-1 by omega, show j+1+(p:Int)=j+p+1 by omega]
    rw [eq, per]
  have no (j : Int) : ¬ IsolatedBlack x j := fun h => marker ⟨j,h⟩
  have noZ (j : Int) : ¬ IsolatedBlack z j := by
    intro h
    apply no (j+(p:Int))
    simpa only [IsolatedBlack,z, show j-1+(p:Int)=j+p-1 by omega,
      show j+1+(p:Int)=j+p+1 by omega] using h
  have agree := avoiding_preimages_unique image (period_black_cofinal pos per black) no noZ
  exact (gain (fun j => (congrFun agree j).symm)).elim


private theorem preceding_black : ∀ a b c d e : Bool,
    rule a b c = false → rule b c d = true → rule c d e = false → a = true := by
  decide +kernel

/-- An isolated black in the image fixes two adjacent predecessor
bits immediately west of it, once the fourth image bit is read. -/
theorem marker_pins_predecessor {x z : Int → Bool} (same : evol x 1 = evol z 1)
    {j : Int} (marker : IsolatedBlack (evol x 1) j) :
    x (j-2) = z (j-2) ∧ x (j-3) = z (j-3) := by
  have before (u : Int → Bool) (point : IsolatedBlack (evol u 1) j) : u (j-2) = true := by
    obtain ⟨a,b,c⟩ := point
    have e1 : j-1-1=j-2 := by omega
    have e2 : j-1+1=j := by omega
    have e3 : j+1-1=j := by omega
    have e4 : j+1+1=j+2 := by omega
    change rule (u (j-1-1)) (u (j-1)) (u (j-1+1)) = false at a
    change rule (u (j-1)) (u j) (u (j+1)) = true at b
    change rule (u (j+1-1)) (u (j+1)) (u (j+1+1)) = false at c
    rw [e1,e2] at a
    rw [e3,e4] at c
    exact preceding_black _ _ _ _ _ a b c
  have a := before x marker
  have b := before z (by rwa [← same])
  have out := congrFun same (j-2)
  change rule (x (j-2-1)) (x (j-2)) (x (j-2+1)) =
    rule (z (j-2-1)) (z (j-2)) (z (j-2+1)) at out
  rw [a,b,show j-2-1=j-3 by omega] at out
  refine ⟨a.trans b.symm,?_⟩
  cases hX : x (j-3) <;> cases hZ : z (j-3) <;>
    rw [hX,hZ] at out <;> first | rfl | cases out

theorem preimage_unique_of_cofinal_markers {x z : Int → Bool} (same : evol x 1 = evol z 1)
    (markers : ∀ i : Int, ∃ j ≥ i, IsolatedBlack (evol x 1) j) : x = z := by
  funext i
  obtain ⟨j,hi,marker⟩ := markers (i+3)
  obtain ⟨a,b⟩ := marker_pins_predecessor same marker
  have pin := (adjacent_earlier same (j-3) b (by simpa only [show j-3+1=j-2 by omega] using a)
    (j-3-i).toNat).1
  rwa [show j-3-((j-3-i).toNat:Int)=i by omega] at pin

theorem marker_preserves_period {x : Int → Bool} {p : Nat} (pos : 0 < p)
    (period : Period (evol x 1) p) {i : Int} (marker : IsolatedBlack (evol x 1) i) :
    Period x p := by
  let z := fun j => x (j+(p:Int))
  have same : evol x 1 = evol z 1 := by
    funext j
    have eq : evol z 1 j = evol x 1 (j+(p:Int)) := by
      change rule (x (j-1+p)) (x (j+p)) (x (j+1+p)) =
        rule (x (j+p-1)) (x (j+p)) (x (j+p+1))
      rw [show j-1+(p:Int)=j+p-1 by omega, show j+1+(p:Int)=j+p+1 by omega]
    rw [eq, period]
  have equal := preimage_unique_of_cofinal_markers same (fun a => by
    let n := (a-i).toNat
    let j := i+(n:Int)*(p:Int)
    have move : (n:Int)*1 ≤ (n:Int)*(p:Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    refine ⟨j,by dsimp [j,n] at *; omega,?_⟩
    obtain ⟨h0,h1,h2⟩ := marker
    refine ⟨?_,(shift_int period n i).trans h1,?_⟩
    · rw [show j-1=(i-1)+(n:Int)*(p:Int) by dsimp [j]; omega,shift_int period,h0]
    · rw [show j+1=(i+1)+(n:Int)*(p:Int) by dsimp [j]; omega,shift_int period,h2])
  exact fun j => (congrFun equal j).symm


open Rule30InverseSpatialPeriod (Nonconstant)

private def pair (a b : Bool) : Fin 4 := ⟨a.toNat + 2*b.toNat,by cases a <;> cases b <;> decide⟩
private def left (a : Fin 4) : Bool := a.val.testBit 0
private def right (a : Fin 4) : Bool := a.val.testBit 1
private def flip (a : Fin 4) : Fin 4 := pair (right a) (left a)

private theorem left_pair (a b : Bool) : left (pair a b) = a := by cases a <;> cases b <;> rfl
private theorem right_pair (a b : Bool) : right (pair a b) = b := by cases a <;> cases b <;> rfl

private def wordCode (a b c d : Fin 4) : Nat := a.val + 4*b.val + 16*c.val + 64*d.val

-- SCC labels for the two-lane transition relation. The kernel checks the
-- monotonic labels on every legal edge; their construction is irrelevant
-- to the soundness proof. Each four-symbol window uses one byte here.
private def classTable : Nat :=
  0xc39278c37b9396a1947c799ac35146c3bfff7ddf9856a99898f737cb65a2b52fac98efdb7d84e7d37dbc4b7d609bb02cc3fbebd79752e3cf40f347c7c34d58c3c29177c07a8e95a0987d7d993350452a76fe98de8da7a857aaf649ca6498b459ab98eeda3b83e6d25cbb4a385f7faf2b66faead698a3e2ce6df2b6c630725969c19070ad7d98989f8a3d3a81324f4429befd7ddd8c55a58587f536c9639db32e6f7dedd9bd54e5d15bbab94c5e7e7d5961f9e9d5749ce1cd7df1b1c52d596b68c38f67c33e86889e893c3980314e432875fc98dc8ba6a45934f448c86282b2416e7decd8ae53e4d05ab7b8595d353f42c3f8e8d47359e0cc6cf059c4c3716ac3

private def label (code : Nat) : Nat := (classTable >>> (8*code)) % 256

private def nextExceptional (code : Nat) : Nat :=
  match code with
  | 5 => 129
  | 129 => 160
  | 160 => 40
  | 40 => 10
  | 10 => 66
  | 66 => 80
  | 80 => 20
  | 20 => 5
  | _ => code

private def doubleRule (a b c d e : Bool) : Bool :=
  rule (rule a b c) (rule b c d) (rule c d e)

private theorem certificate :
    ∀ a b c d e : Fin 4,
      noIsolated (left b) (left c) (left d) = true →
      noIsolated (right b) (right c) (right d) = true →
      doubleRule (left a) (left b) (left c) (left d) (left e) =
        doubleRule (right a) (right b) (right c) (right d) (right e) →
      let src := wordCode a b c d
      let dst := wordCode b c d e
      label dst ≤ label src ∧
        (label dst = label src →
          label (wordCode (flip a) (flip b) (flip c) (flip d)) = label src →
          rule (left b) (left c) (left d) ≠ rule (right b) (right c) (right d) →
          label src = 89) ∧
        (label src = 89 → label dst = 89 → dst = nextExceptional src) := by
  decide +kernel

private def traceExceptional : Nat → Nat → Nat
  | 0, c => c
  | n+1, c => nextExceptional (traceExceptional n c)

private theorem exception_closes :
    ∀ c : Fin 256, label c.val=89 → traceExceptional 8 c.val=c.val := by
  decide +kernel

private def swapCode (c : Nat) : Nat := ((c &&& 85) <<< 1) ||| ((c &&& 170) >>> 1)

private theorem flip_window : ∀ a b c d : Fin 4,
    wordCode (flip a) (flip b) (flip c) (flip d) = swapCode (wordCode a b c d) := by
  decide +kernel

private theorem exception_swaps :
    ∀ c : Fin 256, label c.val=89 → traceExceptional 4 c.val=swapCode c.val := by
  decide +kernel

/-- If the intermediate row does not keep the image period and the
second predecessor has no isolated black, the second predecessor
belongs to the eight-cell exceptional cycle. -/
theorem marker_free_gain_has_period_eight {z : Int → Bool} {p : Nat} (pos : 0 < p)
    (period : Period (evol (evol z 1) 1) p) (lifted : Period z (2*p))
    (gain : ¬ Period (evol z 1) p)
    (quiet : ∀ i, ¬ IsolatedBlack z i) : Period z 8 ∧ Period (evol (evol z 1) 1) 4 := by
  classical
  let paired (j : Int) := pair (z j) (z (j+(p:Int)))
  let window (j : Int) := wordCode (paired j) (paired (j+1)) (paired (j+2)) (paired (j+3))
  let read (j : Int) := label (window j)
  have bothBlack (j : Int) :
      doubleRule (z j) (z (j+1)) (z (j+2)) (z (j+3)) (z (j+4)) =
        evol (evol z 1) 1 (j+2) := by
    change _ = rule
      (rule (z (j+2-1-1)) (z (j+2-1)) (z (j+2-1+1)))
      (rule (z (j+2-1)) (z (j+2)) (z (j+2+1)))
      (rule (z (j+2+1-1)) (z (j+2+1)) (z (j+2+1+1)))
    rw [show j+2-1-1=j by omega,show j+2-1=j+1 by omega,show j+1+1=j+2 by omega,
      show j+2+1-1=j+2 by omega,show j+2+1=j+3 by omega,show j+3+1=j+4 by omega]
    rfl
  have edges (j : Int) : read (j+1) ≤ read j ∧
      (read (j+1) = read j →
        label (wordCode (flip (paired j)) (flip (paired (j+1)))
          (flip (paired (j+2))) (flip (paired (j+3)))) = read j →
        evol z 1 (j+2) ≠ evol z 1 (j+2+(p:Int)) → read j = 89) ∧
      (read j = 89 → read (j+1) = 89 → window (j+1) = nextExceptional (window j)) := by
    have q0 := noIsolated_of_not (quiet (j+2))
    have q1 := noIsolated_of_not (quiet (j+2+(p:Int)))
    rw [show j+2-1=j+1 by omega,show j+2+1=j+3 by omega] at q0
    rw [show j+2+(p:Int)-1=j+1+p by omega,
      show j+2+(p:Int)+1=j+3+p by omega] at q1
    have eq := period (j+2)
    let d := certificate (paired j) (paired (j+1)) (paired (j+2)) (paired (j+3)) (paired (j+4))
    have q0' : noIsolated (left (paired (j+1))) (left (paired (j+2))) (left (paired (j+3))) = true := by
      simpa only [paired,left_pair] using q0
    have q1' : noIsolated (right (paired (j+1))) (right (paired (j+2))) (right (paired (j+3))) = true := by
      simpa only [paired,right_pair] using q1
    have fit : doubleRule (left (paired j)) (left (paired (j+1))) (left (paired (j+2)))
      (left (paired (j+3))) (left (paired (j+4))) =
        doubleRule (right (paired j)) (right (paired (j+1))) (right (paired (j+2)))
          (right (paired (j+3))) (right (paired (j+4))) := by
      simp only [paired,left_pair,right_pair,bothBlack]
      rw [show j+1+(p:Int)=j+p+1 by omega,show j+2+(p:Int)=j+p+2 by omega,
        show j+3+(p:Int)=j+p+3 by omega,show j+4+(p:Int)=j+p+4 by omega,bothBlack]
      rw [show j+(p:Int)+2=j+2+p by omega]
      exact eq.symm
    have result := d q0' q1' fit
    simp only [show j+1+1=j+2 by omega,show j+1+2=j+3 by omega,
      show j+1+3=j+4 by omega,read,window] at *
    refine ⟨result.1,?_,result.2.2⟩
    intro same swapped changed
    apply result.2.1 same swapped
    simp only [paired,left_pair,right_pair]
    change rule (z (j+2-1)) (z (j+2)) (z (j+2+1)) ≠
      rule (z (j+2+p-1)) (z (j+2+p)) (z (j+2+p+1)) at changed
    rw [show j+2-1=j+1 by omega,show j+2+1=j+3 by omega,
      show j+2+(p:Int)-1=j+1+p by omega,show j+2+(p:Int)+1=j+3+p by omega] at changed
    exact changed
  have paired_shift (j : Int) : paired (j+(p:Int)) = flip (paired j) := by
    simp only [paired,flip,left_pair,right_pair]
    rw [show j+(p:Int)+(p:Int)=j+((2*p:Nat):Int) by simp; omega,lifted]
  have paired_full (j : Int) : paired (j+((2*p:Nat):Int)) = paired j := by
    simp only [paired]
    rw [lifted j,show j+((2*p:Nat):Int)+(p:Int)=(j+p)+((2*p:Nat):Int) by omega,lifted]
  have window_full (j : Int) : window (j+((2*p:Nat):Int)) = window j := by
    dsimp only [window]
    rw [paired_full,show j+((2*p:Nat):Int)+1=(j+1)+((2*p:Nat):Int) by omega,
      show j+((2*p:Nat):Int)+2=(j+2)+((2*p:Nat):Int) by omega,
      show j+((2*p:Nat):Int)+3=(j+3)+((2*p:Nat):Int) by omega,paired_full,paired_full,paired_full]
  have desc (j : Int) (n : Nat) : read (j+(n:Int)) ≤ read j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ,← Int.add_assoc]
      exact Nat.le_trans (edges (j+n)).1 ih
  have constStep (j : Int) : read (j+1) = read j := by
    have bound := desc (j+1) (2*p-1)
    rw [show j+1+((2*p-1:Nat):Int)=j+((2*p:Nat):Int) by omega] at bound
    have eq := congrArg label (window_full j)
    exact Nat.le_antisymm (edges j).1 (by simpa only [read,eq] using bound)
  have constant_to_east (j : Int) (n : Nat) : read (j+(n:Int)) = read j := by
    induction n with
    | zero => simp
    | succ n ih => rw [Int.natCast_succ,← Int.add_assoc,constStep,ih]
  have window_shift (j : Int) : window (j+(p:Int)) =
      wordCode (flip (paired j)) (flip (paired (j+1)))
        (flip (paired (j+2))) (flip (paired (j+3))) := by
    simp only [window,show j+(p:Int)+1=(j+1)+p by omega,
      show j+(p:Int)+2=(j+2)+p by omega,show j+(p:Int)+3=(j+3)+p by omega,paired_shift]
  have swapped (j : Int) :
      label (wordCode (flip (paired j)) (flip (paired (j+1)))
          (flip (paired (j+2))) (flip (paired (j+3)))) = read j := by
    have eq := constant_to_east j p
    change label (window (j+(p:Int))) = read j at eq
    rwa [window_shift] at eq
  obtain ⟨i,changeAt⟩ := Classical.not_forall.mp gain
  let j := i-2
  have atJ : read j = 89 := (edges j).2.1 (constStep j) (swapped j) (by
    rw [show j+2=i by dsimp [j]; omega]
    exact fun h => changeAt h.symm)
  have everywhere (i : Int) : read i = 89 := by
    by_cases east : j ≤ i
    · have h := constant_to_east j (i-j).toNat
      rw [show j+((i-j).toNat:Int)=i by omega,atJ] at h
      exact h
    · have h := constant_to_east i (j-i).toNat
      rw [show i+((j-i).toNat:Int)=j by omega,atJ] at h
      exact h.symm
  have walk (i : Int) (n : Nat) : window (i+(n:Int)) = traceExceptional n (window i) := by
    induction n with
    | zero => simp [traceExceptional]
    | succ n ih =>
      rw [Int.natCast_succ,← Int.add_assoc,(edges (i+n)).2.2 (everywhere _) (everywhere _),ih,traceExceptional]
  have small (i : Int) : window i < 256 := by
    change wordCode (paired i) (paired (i+1)) (paired (i+2)) (paired (i+3)) < 256
    unfold wordCode
    have := (paired i).isLt
    have := (paired (i+1)).isLt
    have := (paired (i+2)).isLt
    have := (paired (i+3)).isLt
    omega
  have firstCode (j : Int) : window j % 4 = (paired j).val := by
    dsimp [window,wordCode]
    omega
  have sameFirst {i j : Int} (eq : window i = window j) : z i = z j := by
    have sameCode := congrArg (· % 4) eq
    rw [firstCode,firstCode] at sameCode
    have bits := congrArg left (Fin.ext sameCode)
    simpa only [paired,left_pair] using bits
  refine ⟨fun i => ?_,fun i => ?_⟩
  · have eq := walk i 8
    have close := exception_closes ⟨window i,small i⟩ (everywhere i)
    rw [close] at eq
    exact sameFirst eq
  · have shift (j : Int) : z (j+4) = z (j+(p:Int)) := by
      apply sameFirst
      have eq := walk j 4
      have turn := exception_swaps ⟨window j,small j⟩ (everywhere j)
      rw [turn] at eq
      rw [window_shift,flip_window]
      exact eq
    have two_shift (s : Int) :
        evol (evol (fun j => z (j+s)) 1) 1 i = evol (evol z 1) 1 (i+s) := by
      let step := Ruliology.CellularAutomata.Rule30InverseSpatialPeriod.translated
      have eq : evol (fun j => z (j+s)) 1 = fun j => evol z 1 (j+s) := funext (step z s)
      rw [eq]
      exact step (evol z 1) s i
    have shiftedRows : (fun j => z (j+4)) = fun j => z (j+(p:Int)) := funext shift
    change evol (evol z 1) 1 (i+4) = evol (evol z 1) 1 i
    rw [← two_shift 4,shiftedRows,two_shift,period]


private theorem period_image {x : Int → Bool} {p : Nat} (per : Period x p) :
    Period (evol x 1) p := by
  intro i
  have shift : (fun j => x (j+(p:Int))) = x := funext per
  have step := Ruliology.CellularAutomata.Rule30InverseSpatialPeriod.translated x p i
  rw [shift] at step
  exact step.symm

/-- If the mixed target does not have four as a period, three
backward steps need at most one doubling. -/
theorem period_three_step {z : Int → Bool} {p : Nat}
    (pos : 0 < p) (per : Period (evol z 3) p)
    (mixed : Nonconstant (evol z 3)) (outside : ¬ Period (evol z 3) 4) :
    Period z (2*p) := by
  by_cases kept : Period (evol z 2) p
  · exact Ruliology.CellularAutomata.Rule30InverseSixBlack.period_two_step pos kept
      (Ruliology.CellularAutomata.Rule30InverseSpatialPeriod.nonconstant_before mixed)
  have middle : Period (evol z 1) (2*p) :=
    Ruliology.CellularAutomata.Rule30InverseSixBlack.period_two_step pos per mixed
  classical
  by_cases found : ∃ i, IsolatedBlack (evol z 1) i
  · obtain ⟨i,marker⟩ := found
    exact marker_preserves_period (Nat.mul_pos (by decide) pos) middle marker
  have eight := marker_free_gain_has_period_eight (z := evol z 1) pos per middle kept
    (fun i h => found ⟨i,h⟩)
  exact (outside eight.2).elim

/-- At every three inverse generations, the spatial-period bound
doubles at most once for mixed targets whose period does not divide
four. The supplied period need not be the least. -/
theorem triple_ancestor (x : Int → Bool) (k : Nat) {p : Nat}
    (pos : 0 < p) (per : Period (evol x (3*k)) p)
    (mixed : Nonconstant (evol x (3*k))) (outside : ¬ Period (evol x (3*k)) 4) :
    Period x (2^k*p) := by
  induction k generalizing p with
  | zero => simpa [evol] using per
  | succ k ih =>
    rw [show 3*(k+1)=3*k+3 by omega] at per mixed outside
    change Period (evol (evol x (3*k)) 3) p at per
    change Nonconstant (evol (evol x (3*k)) 3) at mixed
    change ¬ Period (evol (evol x (3*k)) 3) 4 at outside
    have old := period_three_step pos per mixed outside
    have mc : Nonconstant (evol x (3*k)) :=
      Ruliology.CellularAutomata.Rule30InverseSpatialPeriod.nonconstant_before
        (Ruliology.CellularAutomata.Rule30InverseSpatialPeriod.nonconstant_before
          (Ruliology.CellularAutomata.Rule30InverseSpatialPeriod.nonconstant_before mixed))
    have no : ¬ Period (evol x (3*k)) 4 := fun h =>
      outside (period_image (period_image (period_image h)))
    have finish := ih (p := 2*p) (Nat.mul_pos (by decide) pos) old mc no
    simpa [Nat.pow_succ,Nat.mul_assoc] using finish


private def packedRow (n bits : Nat) (i : Int) : Bool := bits.testBit (i%(n:Int)).toNat

private theorem packed_period (n bits : Nat) : Period (packedRow n bits) n := by
  intro i
  simp only [packedRow, Int.add_emod_right]

private theorem period_evol {x : Int → Bool} {p : Nat} (per : Period x p) (t : Nat) :
    Period (evol x t) p := by
  induction t with
  | zero => exact per
  | succ t ih => exact period_image ih

private theorem lift_residue_test {x : Int → Bool} {n p : Nat}
    (pos : 0 < n) (per : Period x n)
    (test : ∀ i : Fin n, x ((i.val:Int)+(p:Int)) = x (i.val:Int)) :
    Period x p := by
  intro j
  let r : Fin n := ⟨(j%(n:Int)).toNat,by
    have := Int.emod_lt_of_pos j (by omega : 0 < (n:Int))
    omega⟩
  have cast : (r.val:Int) = j%(n:Int) := by
    have := Int.emod_nonneg j (by omega : (n:Int) ≠ 0)
    dsimp [r]
    omega
  have cut : (r.val:Int)+(j/(n:Int))*(n:Int)=j := by
    rw [cast,Int.mul_comm]
    exact Int.emod_add_mul_ediv ..
  have shift := Ruliology.CellularAutomata.Rule30PeriodicPreimageDepth.shift_int per
  have h0 := shift (j/(n:Int)) (r.val:Int)
  have h1 := shift (j/(n:Int)) ((r.val:Int)+(p:Int))
  rw [cut] at h0
  rw [show (r.val:Int)+(p:Int)+(j/(n:Int))*(n:Int)=j+(p:Int) by omega] at h1
  exact h1.trans ((test r).trans h0.symm)

/-- The three-step doubling allowance really has an exception at
period four. The oldest row in this witness has period sixteen. -/
theorem period_four_exception :
    ∃ z, Period (evol z 3) 4 ∧ Nonconstant (evol z 3) ∧ ¬ Period z 8 := by
  let z := packedRow 16 48896
  refine ⟨z,lift_residue_test (by decide) (period_evol (packed_period 16 48896) 3) ?_,?_,?_⟩
  · exact (by decide +kernel : ∀ i : Fin 16,
      evol (packedRow 16 48896) 3 ((i.val:Int)+4) = evol (packedRow 16 48896) 3 (i.val:Int))
  · exact ⟨0,1,by decide +kernel⟩
  · intro p
    have h := p 0
    exact (by decide +kernel : packedRow 16 48896 8 ≠ packedRow 16 48896 0) h

/-- Four reverse steps can require two gains even outside the
period-four exception. This witness has target period thirteen. -/
theorem four_step_bound_is_false :
    ∃ z, Period (evol z 4) 13 ∧ ¬ Period (evol z 4) 4 ∧ ¬ Period z 26 := by
  let z := packedRow 52 2432748879123008
  refine ⟨z,lift_residue_test (by decide) (period_evol (packed_period 52 2432748879123008) 4) ?_,?_,?_⟩
  · exact (by decide +kernel : ∀ i : Fin 52,
      evol (packedRow 52 2432748879123008) 4 ((i.val:Int)+13) =
        evol (packedRow 52 2432748879123008) 4 (i.val:Int))
  · intro p
    exact (by decide +kernel :
      evol (packedRow 52 2432748879123008) 4 6 ≠ evol (packedRow 52 2432748879123008) 4 2) (p 2)
  · intro p
    exact (by decide +kernel : packedRow 52 2432748879123008 26 ≠ packedRow 52 2432748879123008 0) (p 0)

end Ruliology.CellularAutomata.Rule30InverseDoublingPause
