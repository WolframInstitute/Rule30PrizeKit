module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ParametricStripCertificates

/-!
# Sharp bulk density in stationary Rule 30 rectangles

For any initial row on the integer line, `pooled` counts the black cells in
`K` adjacent stationary columns over `N` ticks from any starting age.
Integer potentials on finite strips give explicit bounds for widths two,
three, four, and five. `physical_bound` telescopes any such potential along
the actual Rule 30 path after checking both possible values at each exterior
input.

Tiling the rectangle with five-column strips gives
`5 B ≤ 3 K N + 8 N + 2 K` for the black count `B`
(`stationary_bulk_bound`). The limiting bulk ceiling is three fifths as both
dimensions grow. The period-five row in `periodicRow` evolves by the ordinary
full-line rule (`torus_realized`). At any starting age it gives exactly three
black cells per five in rectangles of width divisible by five starting at a
nonnegative multiple of five (`stationary_torus_attains`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BulkStationaryDensity

open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30StripCertificates (stripStep)
open Ruliology.CellularAutomata.Rule30ParametricStripCertificates (EncAt encAt_step encAt_encRowAt encRowAt)

def score (v : Nat→Bool) : Nat→Nat
  | 0 => 0
  | k+1 => score v k+(v k).toNat

def pooled (x : Int→Bool) (p : Int) (S K : Nat) : Nat→Nat
  | 0 => 0
  | n+1 => pooled x p S K n+score (fun j=>evol x (S+n) (p+j)) K

/-- Equal bits have equal scores. -/
theorem score_congr (v w : Nat→Bool) (K : Nat) (same : ∀ j,j<K → v j=w j) :
    score v K=score w K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [score,score,same K (by omega),ih (fun j fit=>same j (by omega))]

private theorem unique_word {x : Int→Bool} {t : Nat} {p : Int} {W r s : Nat}
    (a : EncAt x W t p r) (b : EncAt x W t p s) : r=s := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases visible : j<W
  · rw [a.2 j visible,b.2 j visible]
  · have width := Nat.pow_le_pow_right (by decide : 1≤(2:Nat)) (show W≤j by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.1 width),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.1 width)]

/-- A checked finite strip potential telescopes along a complete
physical path, using both genuine outside parents at each tick. -/
theorem physical_bound (W K P Q D : Nat) (fit : K≤W) (h : Nat→Nat)
    (checked : ∀ r : Fin (2^W), h r.val≤D ∧
      ∀ a z : Bool, Q*score r.val.testBit K+h r.val≤P+h (stripStep W a z r.val))
    (x : Int→Bool) (p : Int) (S N : Nat) : Q*pooled x p S K N≤P*N+D := by
  let row (n : Nat) := encRowAt x (S+n) (p-1) W
  have encoding (n : Nat) : EncAt x W (S+n) (p-1) (row n) :=
    encAt_encRowAt x W (S+n) (p-1)
  have count (n : Nat) :
      score (row n).testBit K=score (fun j=>evol x (S+n) (p+j)) K := by
    apply score_congr
    intro j seen
    have bit := (encoding n).2 j (by omega)
    simpa only [show p-1+1+(j:Int)=p+j by omega] using bit
  have transition (n : Nat) :
      Q*score (row n).testBit K+h (row n)≤P+h (row (n+1)) := by
    have step := encAt_step (encoding n)
    rw [show S+n+1=S+(n+1) by omega] at step
    have link := unique_word step (encoding (n+1))
    have check := (checked ⟨row n,(encoding n).1⟩).2 (evol x (S+n) (p-1))
      (evol x (S+n) (p-1+1+W))
    change Q*score (row n).testBit K+h (row n)≤P+h
      (stripStep W (evol x (S+n) (p-1)) (evol x (S+n) (p-1+1+W)) (row n)) at check
    rwa [link] at check
  have sum (n : Nat) : Q*pooled x p S K n+h (row 0)≤P*n+h (row n) := by
    induction n with
    | zero => simp [pooled]
    | succ n ih =>
      have last := transition n
      rw [count n] at last
      simp only [pooled,Nat.mul_add,Nat.mul_succ]
      omega
  have final : h (row N)≤D := (checked ⟨row N,(encoding N).1⟩).1
  have total := sum N
  omega

private def twoPotential : Array Nat := #[
   8,8,4,4,9,9,0,0,7,7,0,0,5,5,1,1,
   6,6,0,0,5,5,0,0,5,5,2,2,9,9,3,3,
   8,8,4,4,9,9,0,0,7,7,0,0,5,5,3,3,
   6,6,4,4,9,9,0,0,5,5,2,2,5,5,3,3]

private theorem two_certificate : ∀ r : Fin 64, twoPotential[r.val]!≤9 ∧
    ∀ a z : Bool, 9*score r.val.testBit 2+twoPotential[r.val]!≤
      13+twoPotential[stripStep 6 a z r.val]! := by
  decide +kernel

theorem two_bound (x : Int→Bool) (p : Int) (S N : Nat) :
    9*pooled x p S 2 N≤13*N+9 :=
  physical_bound 6 2 13 9 9 (by decide) (fun r=>twoPotential[r]!)
    two_certificate x p S N

private def threePotential : Array Nat := #[
   1,1,0,0,0,0,0,0]

private theorem three_certificate : ∀ r : Fin 8, threePotential[r.val]!≤1 ∧
    ∀ a z : Bool, 1*score r.val.testBit 3+threePotential[r.val]!≤
      2+threePotential[stripStep 3 a z r.val]! := by
  decide +kernel

theorem three_bound (x : Int→Bool) (p : Int) (S N : Nat) :
    1*pooled x p S 3 N≤2*N+1 :=
  physical_bound 3 3 2 1 1 (by decide) (fun r=>threePotential[r]!)
    three_certificate x p S N

private def fourPotential : Array Nat := #[
   15,15,8,8,9,9,2,2,7,7,0,0,6,6,2,2,
   13,13,6,6,10,10,3,3,4,4,2,2,2,2,4,4,
   15,15,8,8,8,8,1,1,6,6,0,0,0,0,3,3,
   7,7,5,5,7,7,0,0,4,4,3,3,3,3,0,0,
   15,15,8,8,7,7,0,0,7,7,0,0,0,0,1,1,
   7,7,0,0,7,7,0,0,0,0,3,3,3,3,0,0,
   14,14,7,7,5,5,0,0,4,4,0,0,4,4,3,3,
   12,12,5,5,10,10,3,3,5,5,0,0,5,5,4,4,
   15,15,8,8,9,9,2,2,7,7,0,0,6,6,2,2,
   13,13,6,6,10,10,3,3,4,4,2,2,2,2,4,4,
   15,15,8,8,8,8,1,1,6,6,0,0,0,0,3,3,
   7,7,5,5,7,7,0,0,5,5,3,3,5,5,0,0,
   11,11,5,5,7,7,0,0,7,7,0,0,6,6,1,1,
   13,13,6,6,10,10,3,3,4,4,0,0,2,2,4,4,
   15,15,8,8,6,6,0,0,6,6,0,0,4,4,3,3,
   12,12,5,5,7,7,0,0,5,5,3,3,5,5,4,4]

private theorem four_certificate : ∀ r : Fin 256, fourPotential[r.val]!≤15 ∧
    ∀ a z : Bool, 7*score r.val.testBit 4+fourPotential[r.val]!≤
      17+fourPotential[stripStep 8 a z r.val]! := by
  decide +kernel

theorem four_bound (x : Int→Bool) (p : Int) (S N : Nat) :
    7*pooled x p S 4 N≤17*N+15 :=
  physical_bound 8 4 17 7 15 (by decide) (fun r=>fourPotential[r]!)
    four_certificate x p S N

private def fivePotential : Array Nat := #[
   2,2,1,1,1,1,0,0,1,1,0,0,0,0,0,0,
   1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private theorem five_certificate : ∀ r : Fin 32, fivePotential[r.val]!≤2 ∧
    ∀ a z : Bool, 1*score r.val.testBit 5+fivePotential[r.val]!≤
      3+fivePotential[stripStep 5 a z r.val]! := by
  decide +kernel

theorem five_bound (x : Int→Bool) (p : Int) (S N : Nat) :
    1*pooled x p S 5 N≤3*N+2 :=
  physical_bound 5 5 3 1 2 (by decide) (fun r=>fivePotential[r]!)
    five_certificate x p S N

/-- The score of a word is the sum of the scores of its two parts. -/
theorem score_append (v : Nat→Bool) (L R : Nat) :
    score v (L+R)=score v L+score (fun j=>v (L+j)) R := by
  induction R with
  | zero => rfl
  | succ R ih =>
    change score v (L+R)+(v (L+R)).toNat=score v L+
      (score (fun j=>v (L+j)) R+(v (L+R)).toNat)
    rw [ih,Nat.add_assoc]

/-- The count of a rectangle is the sum over two adjacent sets of columns. -/
theorem pooled_append (x : Int→Bool) (p : Int) (S L R N : Nat) :
    pooled x p S (L+R) N=pooled x p S L N+pooled x (p+L) S R N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [pooled]
    rw [ih,score_append]
    simp only [Int.natCast_add,Int.add_assoc]
    omega

/-- The score of a word is at most its length. -/
theorem score_upper (v : Nat→Bool) (W : Nat) : score v W≤W := by
  induction W with
  | zero => exact Nat.le_refl 0
  | succ W ih => rw [score]; cases v W <;> simp_all <;> omega

private theorem pooled_upper (x : Int→Bool) (p : Int) (S W N : Nat) :
    pooled x p S W N≤W*N := by
  induction N with
  | zero => simp [pooled]
  | succ N ih =>
    rw [pooled,Nat.mul_succ]
    exact Nat.add_le_add ih (score_upper _ W)

/-- The verified five-column potential gives a finite stationary bulk bound,
uniformly in location, starting age, and the physical Rule 30 trajectory. -/
private theorem stationary_five_column_bound (x : Int → Bool) (p : Int) (S N : Nat) :
    pooled x p S 5 N ≤ 3*N+2 := by
  have h := five_bound x p S N
  omega

theorem stationary_tiling_bound (x : Int→Bool) (p : Int) (S b r N : Nat) :
    pooled x p S (5*b+r) N≤b*(3*N+2)+r*N := by
  induction b generalizing p with
  | zero => simpa only [Nat.mul_zero,Nat.zero_add,Nat.zero_mul] using pooled_upper x p S r N
  | succ b ih =>
    rw [show 5*(b+1)+r=5+(5*b+r) by omega,pooled_append]
    change pooled x p S 5 N+pooled x (p+5) S (5*b+r) N≤(b+1)*(3*N+2)+r*N
    rw [show (b+1)*(3*N+2)=b*(3*N+2)+(3*N+2) from Nat.succ_mul ..]
    have first := stationary_five_column_bound x p S N
    have rest := ih (p+5)
    omega

theorem stationary_bulk_bound (x : Int→Bool) (p : Int) (S K N : Nat) :
    5*pooled x p S K N≤3*(K*N)+8*N+2*K := by
  let b := K/5
  let r := K%5
  have width : K=5*b+r := by dsimp [b,r]; omega
  have h := stationary_tiling_bound x p S b r N
  rw [←width] at h
  have remainder : r*N≤4*N := Nat.mul_le_mul_right N (by dsimp [r]; omega)
  have size : K*N=5*(b*N)+r*N := by rw [width,Nat.add_mul,Nat.mul_assoc]
  have limits : b*(3*N+2)=3*(b*N)+2*b := by
    rw [Nat.mul_add,←Nat.mul_assoc b 3 N,Nat.mul_comm b 3,Nat.mul_assoc,Nat.mul_comm b 2]
  rw [limits] at h
  omega

def torusWords : List Nat := [13,21,22,26,11]

/-- Pack each spatial site's five-time orbit into a word, least-significant
bit first. The checked orientation is left=`i-1`, right=`i+1` modulo five. -/
def torusCell (i t : Nat) : Bool :=
  (torusWords.getD (i%5) 0).testBit (t%5)

private theorem torus_rule : ∀ i t : Fin 5,
    torusCell i.val (t.val+1) = rule
      (torusCell ((i.val+4)%5) t.val)
      (torusCell i.val t.val)
      (torusCell ((i.val+1)%5) t.val) := by
  decide +kernel

private theorem torus_each_spatial_row_has_three_blacks :
    ∀ t : Fin 5, score (fun i=>torusCell i t.val) 5=3 := by
  decide +kernel

def periodicRow (t : Nat) (p : Int) : Bool := torusCell (p%5).toNat t

theorem torus_realized : ∀ t p, evol (periodicRow 0) t p=periodicRow t p := by
  intro t
  induction t with
  | zero => intro p; rfl
  | succ t ih =>
    intro p
    change rule (evol (periodicRow 0) t (p-1)) (evol (periodicRow 0) t p)
      (evol (periodicRow 0) t (p+1))=periodicRow (t+1) p
    rw [ih,ih,ih]
    have check := torus_rule ⟨(p%5).toNat,by omega⟩ ⟨t%5,by omega⟩
    have pleft : ((p-1)%5).toNat=((p%5).toNat+4)%5 := by omega
    have pright : ((p+1)%5).toNat=((p%5).toNat+1)%5 := by omega
    have now : ∀ i, torusCell i (t%5)=torusCell i t := by
      intro i
      simp only [torusCell,Nat.mod_mod]
    have later : torusCell (p%5).toNat (t%5+1)=torusCell (p%5).toNat (t+1) := by
      unfold torusCell
      rw [show (t%5+1)%5=(t+1)%5 by omega]
    dsimp only at check
    rw [later,now,now,now] at check
    unfold periodicRow
    rw [pleft,pright]
    exact check.symm

private theorem torus_block (S b N : Nat) :
    pooled (periodicRow 0) (5*(b:Int)) S 5 N=3*N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pooled,ih]
    have score_here : score (fun j=>evol (periodicRow 0) (S+N) (5*(b:Int)+j)) 5=3 := by
      have same (j : Nat) : evol (periodicRow 0) (S+N) (5*(b:Int)+j)=torusCell j ((S+N)%5) := by
        rw [torus_realized,periodicRow]
        have residue : ((5*(b:Int)+j)%5).toNat=j%5 := by omega
        simp only [residue,torusCell,Nat.mod_mod]
      have eqv : (fun j : Nat=>evol (periodicRow 0) (S+N) (5*(b:Int)+j))=
          (fun j=>torusCell j ((S+N)%5)) := funext same
      rw [eqv]
      exact torus_each_spatial_row_has_three_blacks ⟨(S+N)%5,by omega⟩
    rw [score_here]
    omega

/-- The full-line torus attains exactly three blacks per five cells in
every aligned stationary rectangle of width `5*K`, at every age. -/
theorem stationary_torus_attains (S b K N : Nat) :
    pooled (periodicRow 0) (5*(b:Int)) S (5*K) N=3*(K*N) := by
  induction K generalizing b with
  | zero =>
    have h := pooled_upper (periodicRow 0) (5*(b:Int)) S (5*0) N
    simp only [Nat.mul_zero,Nat.zero_mul] at h ⊢
    omega
  | succ K ih =>
    rw [show 5*(K+1)=5+5*K by omega,pooled_append]
    change pooled (periodicRow 0) (5*(b:Int)) S 5 N +
      pooled (periodicRow 0) (5*(b:Int)+5) S (5*K) N=3*((K+1)*N)
    rw [torus_block,show 5*(b:Int)+5=5*((b+1:Nat):Int) by omega,ih,
      show (K+1)*N=K*N+N from Nat.succ_mul ..]
    omega

end Ruliology.CellularAutomata.Rule30BulkStationaryDensity
