module

public import Ruliology.CellularAutomata.Rule30CenterRuns
public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
# Exact remaining run lengths and eastern white intervals for the Rule 30 center

Starting from one black cell, read the western half of the row at age `a` as an integer
`U a 0`, with the center as its least significant bit. If a black run first breaks at
offset `r`, then `3 * U a 0 + 1` is exactly 2^r times an odd integer. For a white
run with nearest eastern black cell at distance `D`, use `3 * U a 0 - (-2)^D`.

A white interval of length `L` at offset `j ≥ 0` guarantees at least `n+1` distinct
length-`n` center words if `j+n<L` for odd `j`, or `j+2*n≤L` for even `j`.
Obtaining such intervals at every scale would imply Prize Problem 1. Their existence
at every scale is an open hypothesis in this result.

Contributed by onebluecloud with research, proof development and formalization assistance
from OpenAI Codex. The exact constant-trace templates and finite triangular uniqueness
are due to David L. Condrey, *Finite Configurations Cannot Generate a Constant Trace in
Rule 30* (2026), Lemma 1 and Theorems 2 and 3, https://arxiv.org/abs/2609.09431.
The finite readout below also uses the kit's `Rule30CenterRuns` template and recurrence
lemmas. The integer formulas encode the resulting first mismatches. The factor bounds
use the kit's finite word counts and recurrence of both colors at the true center.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RunReadoutFactors

open Ruliology.CellularAutomata Rule30Jen Rule30Prize Rule30CenterRuns Rule30ZeroWallDiagonals

namespace WestData
variable (x : Nat → Int → Bool)
variable (step : ∀ t i, x (t+1) i=rule (x t (i-1)) (x t i) (x t (i+1)))
def west (a k : Nat) := x a (-(k:Int))

/-- The first black strictly east of the center has coordinate l+1. -/
def East (a l : Nat) : Prop :=
  (∀ i : Nat, 1≤i → i≤l → x a i=false) ∧ x a ((l+1:Nat):Int)=true

private theorem at_one {a l : Nat} (e : East x a l) : x a 1=decide (l=0) := by
  cases l with
  | zero => exact e.2
  | succ l => exact e.1 1 (by omega) (by omega)

include step in
private theorem advance_east {a l : Nat} (e : East x a l) (w : x a 0=false) :
    East x (a+1) (l-1) := by
  have white (i : Nat) (h : i≤l) : x a (i:Int) = false := by
    by_cases z : i=0
    · subst i; exact w
    · exact e.1 i (by omega) h
  have next (i : Nat) (h : 1≤i) : x (a+1) (i:Int) =
      rule (x a ((i-1:Nat):Int)) (x a (i:Int)) (x a ((i+1:Nat):Int)) := by
    rw [step]
    congr 2 <;> omega
  constructor
  · intro i pos hi
    rw [next i pos,white _ (by omega),white _ (by omega),white _ (by omega)]
    rfl
  · cases l with
    | zero =>
      change x (a+1) 1=true
      rw [step]
      change rule (x a 0) (x a 1) (x a 2)=true
      change x a 0=false at w
      have b := at_one x e
      rw [w,b]; rfl
    | succ l =>
      have q : l+1-1+1=l+1 := by omega
      rw [q,next _ (by omega),white _ (by omega),white _ (by omega),e.2]
      rfl

include step in
theorem west_next (a k : Nat) : west x (a+1) (k+1) =
    rule (west x a (k+2)) (west x a (k+1)) (west x a k) := by
  unfold west
  rw [step]
  congr 2 <;> omega

private theorem recover (x y z v : Bool) (h : x=xor v (y || z)) : rule x y z=v := by
  unfold rule
  cases y <;> cases z <;> cases v <;> simp_all

include step in
theorem white_suff (a l L : Nat) (e : East x a l) :
    (∀ k<L, west x a k=preRow k l) → ∀ t<L, x (a+t) 0=false := by
    induction L generalizing a l with
    | zero => intro _ _ h; omega
    | succ L ih =>
      intro p t ht
      have first : x a 0=false := p 0 (by omega)
      cases t with
      | zero => exact first
      | succ t =>
        have p' (k : Nat) (hk : k<L) : west x (a+1) k=preRow k (l-1) := by
          cases k with
          | zero =>
            change x (a+1) 0=false
            rw [step]
            change rule (west x a 1) (west x a 0) (x a 1) = false
            rw [p _ (by omega),p _ (by omega),at_one x e]
            cases l with
            | zero => rfl
            | succ l =>
              have z : preRow 1 (l+1)=false := decide_eq_false (by omega)
              rw [z]; rfl
          | succ k =>
            rw [west_next x step,p _ (by omega),p _ (by omega),p _ (by omega)]
            exact recover _ _ _ _ (preRow_step k l)
        have v := ih (a+1) (l-1) (advance_east x step e first) p' t (by omega)
        rwa [show a+1+t=a+(t+1) by omega] at v

end WestData

abbrev west := WestData.west cell

theorem black_iff (a L : Nat) :
    (∀ t<L, center (a+t)=true) ↔ ∀ k<L, west a k=ev k := by
  constructor
  · intro h k hk
    exact black_triangle a L h k a (by omega) (by omega)
  · induction L generalizing a with
    | zero => intro _ _ h; omega
    | succ L ih =>
      intro p t ht
      cases t with
      | zero => exact p 0 (by omega)
      | succ t =>
        have p' (k : Nat) (hk : k<L) : west (a+1) k=ev k := by
          cases k with
          | zero =>
            change rule (west a 1) (west a 0) (cell a 1) = true
            rw [p 1 (by omega),p 0 (by omega)]
            rfl
          | succ k =>
            have next : west (a+1) (k+1) = rule (west a (k+2)) (west a (k+1)) (west a k) :=
              WestData.west_next cell (fun _ _ => rfl) a k
            rw [next,p _ (by omega),p _ (by omega),p _ (by omega)]
            simp only [ev_succ]
            cases ev k <;> rfl
        have v := ih (a+1) p' t (by omega)
        rwa [show a+1+t=a+(t+1) by omega] at v

theorem white_iff (a l L : Nat) (e : WestData.East cell a l) :
    (∀ t<L, center (a+t)=false) ↔ ∀ k<L, west a k=preRow k l := by
  constructor
  · intro h k hk
    have s := pre_triangle a l L h (col_one a l L h e.1 e.2) k a (by omega) (by omega)
    simpa only [show a+l-a=l by omega,west,WestData.west] using s
  · exact WestData.white_suff cell (fun _ _ => rfl) a l L e

def bit (b : Bool) : Int := if b then 1 else 0

def digits (f : Nat → Bool) (k : Nat) : Nat → Int
  | 0 => 0
  | n+1 => bit (f k) + 2*digits f (k+1) n

/-- Western row bits from depth `k` on, with the lowest bit nearest the center. -/
def U (a k : Nat) := digits (west a) k (a+1-k)

private theorem peelU (a k : Nat) : U a k=bit (west a k)+2*U a (k+1) := by
  by_cases inside : k≤a
  · unfold U
    rw [show a+1-k=(a+1-(k+1))+1 by omega,digits]
  · have w : west a k=false := cell_eq_false_of_lt a _ (by omega)
    simp only [U,show a+1-k=0 by omega,show a+1-(k+1)=0 by omega,digits,w,bit]
    decide

/-- z has exactly n factors of two, equivalently, an odd quotient. -/
def Order (n : Nat) (z : Int) : Prop := ∃ q : Int, z=(2:Int)^n*(2*q+1)

private theorem read_order (x y : Nat → Bool) (u h : Nat → Int)
    (ux : ∀ k, u k=bit (x k)+2*u (k+1))
    (hy : ∀ k, h k=3*bit (y k)+2*h (k+1)) :
    ∀ d k, (∀ j<d, x (k+j)=y (k+j)) → x (k+d)≠y (k+d) →
      Order d (3*u k-h k) := by
  intro d
  induction d with
  | zero =>
    intro k _ bad
    simp only [Nat.add_zero] at bad
    have u0 := ux k
    have h0 := hy k
    cases a : x k <;> cases b : y k
    · exact False.elim (bad (a.trans b.symm))
    · rw [a] at u0; rw [b] at h0
      change u k=0+2*u (k+1) at u0
      change h k=3*1+2*h (k+1) at h0
      exact ⟨3*u (k+1)-h (k+1)-2, by simp only [Int.pow_zero,Int.one_mul]; omega⟩
    · rw [a] at u0; rw [b] at h0
      change u k=1+2*u (k+1) at u0
      change h k=3*0+2*h (k+1) at h0
      exact ⟨3*u (k+1)-h (k+1)+1, by simp only [Int.pow_zero,Int.one_mul]; omega⟩
    · exact False.elim (bad (a.trans b.symm))
  | succ d ih =>
    intro k same bad
    have eq : x k=y k := by simpa using same 0 (by omega)
    have early (j : Nat) (hj : j<d) : x (k+1+j)=y (k+1+j) := by
      simpa only [show k+(j+1)=k+1+j by omega] using same (j+1) (by omega)
    rw [show k+(d+1)=k+1+d by omega] at bad
    obtain ⟨q,less⟩ := ih (k+1) early bad
    have u0 := ux k
    have h0 := hy k
    rw [eq] at u0
    refine ⟨q,?_⟩
    rw [show (2:Int)^(d+1)=2*(2:Int)^d by rw [Int.pow_succ,Int.mul_comm],
      Int.mul_assoc,←less]
    omega

private def blackCarry (k : Nat) : Int := if k%2=0 then -1 else -2

private theorem blackStep (k : Nat) :
    blackCarry k=3*bit (ev k)+2*blackCarry (k+1) := by
  by_cases z : k%2=0
  · simp [blackCarry,ev,bit,z,show ¬(k+1)%2=0 by omega]
  · simp [blackCarry,ev,bit,z,show (k+1)%2=0 by omega]

def signedTwo (d : Nat) : Int := if d%2=0 then (2:Int)^d else -((2:Int)^d)

private def whiteCarry (d k : Nat) : Int :=
  if k≤d then (if d%2=0 then (2:Int)^(d-k) else -((2:Int)^(d-k)))
  else if k%2=1 then -1 else -2

private theorem whiteStep (l k : Nat) :
    whiteCarry (l+1) k=3*bit (preRow k l)+2*whiteCarry (l+1) (k+1) := by
  let d := l+1
  change whiteCarry d k=3*bit (preRow k l)+2*whiteCarry d (k+1)
  by_cases before : k<d
  · have off : preRow k l=false := decide_eq_false (by dsimp [d] at before; omega)
    have ex : d-k=(d-(k+1))+1 := by omega
    simp only [whiteCarry,ite_eq_left (show k≤d by omega),ite_eq_left (show k+1≤d by omega),off]
    rw [ex,Int.pow_succ]
    by_cases z : d%2=0 <;> simp [z,bit] <;> omega
  · by_cases atD : k=d
    · subst k
      have on : preRow d l=true := decide_eq_true (by dsimp [d]; omega)
      by_cases z : d%2=0
      · simp [whiteCarry,bit,on,z,show ¬d+1≤d by omega,show (d+1)%2=1 by omega]
      · simp [whiteCarry,bit,on,z,show ¬d+1≤d by omega,show (d+1)%2≠1 by omega]
    · by_cases z : k%2=1
      · have on : preRow k l=true := decide_eq_true (by dsimp [d] at *; omega)
        simp [whiteCarry,bit,on,show ¬k≤d by omega,show ¬k+1≤d by omega,z,show (k+1)%2≠1 by omega]
      · have off : preRow k l=false := decide_eq_false (by dsimp [d] at *; omega)
        simp [whiteCarry,bit,off,show ¬k≤d by omega,show ¬k+1≤d by omega,z,show (k+1)%2=1 by omega]

/-- The first failure of the target color at or after age `a` occurs at offset `r`. -/
def First (a : Nat) (color : Bool) (r : Nat) :=
  (∀ j<r, center (a+j)=color) ∧ center (a+r)≠color

private theorem west_break {a r : Nat} {color : Bool} {y : Nat → Bool}
    (read : ∀ L, (∀ j<L, center (a+j)=color) ↔ ∀ k<L, west a k=y k)
    (first : First a color r) : (∀ k<r, west a k=y k) ∧ west a r≠y r := by
  have early := (read r).1 first.1
  refine ⟨early,?_⟩
  intro eq
  have longer := (read (r+1)).2 (by
    intro k hk
    by_cases e : k=r
    · simpa [e] using eq
    · exact early k (by omega))
  exact first.2 (longer r (by omega))

/-- The exact odd-cofactor formula for the first mismatch with black. -/
theorem black_order (a r : Nat) (first : First a true r) : Order r (3*U a 0+1) := by
  obtain ⟨ok,bad⟩ := west_break (black_iff a) first
  have h := read_order (west a) ev (U a) blackCarry (peelU a) blackStep r 0
    (by simpa only [Nat.zero_add] using ok) (by simpa only [Nat.zero_add] using bad)
  exact h

/-- The exact odd-cofactor formula for the first mismatch with white. -/
theorem white_order (a l r : Nat) (east : WestData.East cell a l) (first : First a false r) :
    Order r (3*U a 0 - signedTwo (l+1)) := by
  obtain ⟨ok,bad⟩ := west_break (fun L => white_iff a l L east) first
  have h := read_order (west a) (fun k => preRow k l) (U a) (whiteCarry (l+1))
    (peelU a) (whiteStep l) r 0 (by simpa only [Nat.zero_add] using ok)
    (by simpa only [Nat.zero_add] using bad)
  simpa only [whiteCarry,Nat.zero_le,ite_true,Nat.sub_zero,signedTwo] using h

/-- Distinct infinite suffixes at n+1 positions guarantee at least n+1
length-n factors of a one-sided binary sequence. -/
private theorem factors_of_futures (f : Nat → Bool) (n : Nat) (atTime : Nat → Nat)
    (separate : ∀ i j, i<j → j≤n → ∃ s, f (atTime i+s)≠f (atTime j+s)) :
    n+1≤factorCount f n := by
  have splitOrCount (k : Nat) : n+1≤factorCount f k ∨ 1≤rightSpecialCount f k := by
    by_cases inject : ∀ i j, i<n+1 → j<n+1 →
        (∀ r, r<k → f (atTime i+r)=f (atTime j+r)) → i=j
    · exact Or.inl (le_factorCount f k (n+1) atTime inject)
    apply Or.inr
    have pair : ∃ i j, i<j ∧ j≤n ∧ ∀ r<k, f (atTime i+r)=f (atTime j+r) := by
      apply Classical.byContradiction
      intro none
      apply inject
      intro i j hi hj agree
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact False.elim (none ⟨i,j,h,by omega,agree⟩)
      · exact h
      · exact False.elim (none ⟨j,i,h,by omega,fun r hr => (agree _ hr).symm⟩)
    obtain ⟨i,j,ij,jn,match0⟩ := pair
    obtain ⟨s,miss⟩ := separate i j ij jn
    have earliest (v : Nat) (hd : f (atTime i+v)≠f (atTime j+v)) :
        ∃ u, f (atTime i+u)≠f (atTime j+u) ∧ ∀ h<u, f (atTime i+h)=f (atTime j+h) := by
      induction v using Nat.strongRecOn with
      | ind v ih =>
        by_cases pre : ∃ h, h<v ∧ f (atTime i+h)≠f (atTime j+h)
        · obtain ⟨h,hv,hn⟩ := pre
          exact ih h hv hn
        · exact ⟨v,hd,fun h hv => Classical.byContradiction fun ne => pre ⟨h,hv,ne⟩⟩
    obtain ⟨u,fail,before⟩ := earliest s miss
    have ku : k≤u := by
      apply Classical.byContradiction
      intro h; exact fail (match0 u (by omega))
    let a := atTime i+(u-k)
    let b := atTime j+(u-k)
    have equalBlock : blk f a k = blk f b k := by
      apply (blk_eq_iff _ _ _ _).2
      intro h hh
      simpa [a,b,Nat.add_assoc] using before (u-k+h) (by omega)
    have different : f (a+k) ≠ f (b+k) := by
      rw [show a+k=atTime i+u by dsimp [a]; omega,show b+k=atTime j+u by dsimp [b]; omega]
      exact fail
    have special := rightSpecial_of_two equalBlock different
    have ss := countBelow_lt_of (rightSpecial_lt special) special
    change 1≤countBelow (RightSpecial f k) (2^k)
    omega
  have bound (k : Nat) (hk : k≤n) : k+1≤factorCount f k := by
    induction k with
    | zero => rw [factorCount_zero]; decide
    | succ k ih =>
      have prev := ih (by omega)
      rw [factorCount_succ]
      rcases splitOrCount k with h | h <;> omega
  exact bound n (by omega)

/-- A nondecreasing block on the actual center is sufficient because both
colors recur and any small genuine eventual period must cycle within it. -/
theorem factors_of_rise (a n : Nat)
    (rise : ∀ u v, u≤v → v≤n → center (a+u)=true → center (a+v)=true) :
    n+1≤factorCount center n := by
  apply factors_of_futures center n id
  intro i j ij jn
  change ∃ s, center (i+s)≠center (j+s)
  apply Classical.byContradiction
  intro identical
  let p := j-i
  have hp : 0<p := by dsimp [p]; omega
  have same (t : Nat) (ht : i≤t) : center (t+p)=center t := by
    have eq : center (i+(t-i))=center (j+(t-i)) :=
      Classical.byContradiction fun h => identical ⟨t-i,h⟩
    dsimp [p]; rw [show i+(t-i)=t by omega,show j+(t-i)=t+(j-i) by omega] at eq
    exact eq.symm
  have ends : center (a+j)=center (a+i) := by
    have eq := same (a+i) (by omega)
    rwa [show a+i+p=a+j by dsimp [p]; omega] at eq
  have block (v : Nat) (hv : v<p) : center (a+i+v)=center (a+i) := by
    have vj : i+v≤j := by dsimp [p] at hv; omega
    rw [Nat.add_assoc]
    cases z : center (a+i)
    · apply Bool.eq_false_iff.mpr
      intro b
      have yes := rise (i+v) j vj jn b
      rw [ends,z] at yes; contradiction
    · exact rise i (i+v) (by omega) (by omega) z
  have constant (v : Nat) : center (a+i+v)=center (a+i) := by
    have mul := periodic_mul same (v/p) (a+i+v%p) (by omega)
    have mod := Nat.mod_add_div v p
    rw [Nat.mul_comm p (v/p)] at mod
    rw [show a+i+v%p+v/p*p=a+i+v by omega] at mul
    exact mul.trans (block _ (Nat.mod_lt _ hp))
  cases z : center (a+i)
  · obtain ⟨t,lo,_,b⟩ := exists_black' (a+i+1) (by omega)
    have eq := constant (t-(a+i))
    rw [show a+i+(t-(a+i))=t by omega,z,b] at eq
    contradiction
  · obtain ⟨t,lo,_,b⟩ := exists_white (a+i+1) (by omega)
    have eq := constant (t-(a+i))
    rw [show a+i+(t-(a+i))=t by omega,z,b] at eq
    contradiction

private theorem count_of_whites {v n : Nat} (white : ∀ i<n, center (v+i)=false) :
    n+1≤factorCount center n := by
  apply factors_of_rise v n
  intro i j ij jn on
  by_cases last : i=n
  · have eq : j=i := by omega
    simpa only [eq] using on
  · have off := white i (by omega)
    rw [off] at on
    contradiction

private theorem gate_threshold (a L : Nat) (m : Int)
    (w : ∀ u<L, cell (a+u) m=false) :
    ∃ l, ∀ u<L, cell (a+u) (m+1)=decide (l≤u) := by
  let P := fun u => cell (a+u) (m+1)=true
  have stays (u v : Nat) (uv : u≤v) (vl : v<L) (on : P u) : P v := by
    induction v with
    | zero => simpa only [show u=0 by omega] using on
    | succ v ih =>
      by_cases z : u=v+1
      · simpa only [z] using on
      have prev := ih (by omega) (by omega)
      change cell (a+v) (m+1)=true at prev
      change cell (a+(v+1)) (m+1)=true
      rw [←Nat.add_assoc]
      change rule (cell (a+v) (m+1-1)) (cell (a+v) (m+1)) _ = true
      rw [show m+1-1=m by omega,w v (by omega),prev]; rfl
  by_cases yes : ∃ u, u<L ∧ P u
  · classical
    obtain ⟨u,ul,on⟩ := yes
    have least (v : Nat) (hit : P v) : ∃ j, j≤v ∧ P j ∧ ∀ h<j, ¬P h := by
      induction v using Nat.strongRecOn with
      | ind v ih =>
        by_cases before : ∃ s, s<v ∧ P s
        · obtain ⟨s,sv,hs⟩ := before
          obtain ⟨j,js,pj,first⟩ := ih s sv hs
          exact ⟨j,by omega,pj,first⟩
        · exact ⟨v,by omega,hit,fun h hv ph => before ⟨h,hv,ph⟩⟩
    obtain ⟨l,_,hit,first⟩ := least u on
    refine ⟨l,?_⟩
    intro v vl
    by_cases h : l≤v
    · rw [decide_eq_true h]; exact stays _ _ h vl hit
    · rw [decide_eq_false h]; exact Bool.eq_false_iff.mpr (first v (by omega))
  · refine ⟨L,?_⟩
    intro v vl
    rw [decide_eq_false (show ¬ L≤v by omega)]
    exact Bool.eq_false_iff.mpr (fun hit => yes ⟨v,vl,hit⟩)

theorem west_of_white (a L : Nat) (m : Int) (w : ∀ u<L, cell (a+u) m=false) :
    ∃ l, ∀ k u, u+k<L → cell (a+u) (m-(k:Int))=preRow k (l-u) := by
  obtain ⟨l,gate⟩ := gate_threshold a L m w
  refine ⟨l,?_⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u bound
    cases k with
    | zero => simpa [preRow] using w u (by omega)
    | succ k =>
      have back := cell_left (a+u) (m-(k:Int))
      rw [show m-(k:Int)-1=m-((k+1:Nat):Int) by omega] at back
      rw [back, show a+u+1=a+(u+1) by omega,ih k (by omega) (u+1) (by omega),
        ih k (by omega) u (by omega),show l-(u+1)=l-u-1 by omega]
      cases k with
      | zero =>
        simp only [Int.natCast_zero,Int.sub_zero,show preRow 0 (l-u-1)=false by rfl,
          show preRow 0 (l-u)=false by rfl,gate u (by omega)]
        by_cases h : l≤u
        · rw [decide_eq_true h,show l-u=0 by omega]; rfl
        · rw [decide_eq_false h,show preRow 1 (l-u)=false from decide_eq_false (by omega)]; rfl
      | succ k =>
        rw [show m-((k+1:Nat):Int)+1=m-(k:Int) by omega,ih k (by omega) u (by omega)]
        exact (preRow_step k (l-u)).symm

/-- A white run at +j on a set of consecutive ticks leaves a monotone center
segment if j is odd. At even positive j it leaves at most one black tick. -/
theorem white_factors (a j L n : Nat)
    (w : ∀ u<L, cell (a+u) (j:Int)=false)
    (budget : if j%2=1 then j+n<L else j+2*n≤L) :
    n+1≤factorCount center n := by
  obtain ⟨l,profile⟩ := west_of_white a L j w
  have c (u : Nat) (h : u+j<L) : center (a+u)=preRow j (l-u) := by
    simpa only [Int.sub_self,center] using profile j u h
  by_cases odd : j%2=1
  · rw [ite_eq_left odd] at budget
    apply factors_of_rise a n
    intro u v uv vn on
    rw [c u (by omega)] at on
    rw [c v (by omega)]
    have first := preRow_eq_true on
    exact decide_eq_true ⟨by omega,Or.inl odd⟩
  · rw [ite_eq_right odd] at budget
    by_cases black : ∃ u, u<n ∧ center (a+u)=true
    · obtain ⟨u,un,on⟩ := black
      have eq := preRow_eq_true ((c _ (by omega)).symm.trans on)
      apply count_of_whites (v:=a+n)
      intro v vn
      change center (a+n+v)=false
      rw [Nat.add_assoc,c _ (by omega)]
      exact decide_eq_false (by omega)
    · apply count_of_whites (v:=a)
      intro v vn; exact Bool.eq_false_iff.mpr fun b => black ⟨v,vn,b⟩

/-- If a sufficient eastern white interval can be obtained at every scale,
the official single-black-cell problem follows, including arbitrary onset. -/
theorem problem_of_white_runs
    (runs : ∀ n : Nat, ∃ a j L : Nat, (∀ u<L, cell (a+u) (j:Int)=false) ∧
      (if j%2=1 then j+n<L else j+2*n≤L)) : Problem1 := by
  rintro ⟨i,p,hp,per⟩
  let n := i+p
  obtain ⟨a,j,L,white,size⟩ := runs n
  have rich := white_factors a j L n white size
  have cap : factorCount center n≤i+p := by
    apply factorCount_le center n (i+p) id
    intro b
    by_cases early : b<i
    · exact ⟨b,by omega,fun _ _ => rfl⟩
    let s := b-i
    have unroll : i+s%p+(s/p)*p=b := by
      have div := Nat.mod_add_div s p
      rw [Nat.mul_comm p (s/p)] at div
      dsimp [s] at *; omega
    refine ⟨i+s%p,by have := Nat.mod_lt s hp; omega,?_⟩
    intro r _
    change center (i+s%p+r)=center (b+r)
    have v := periodic_mul per (s/p) (i+s%p+r) (by omega)
    rw [show i+s%p+r+s/p*p=b+r by omega] at v
    exact v.symm
  dsimp [n] at rich cap; omega

end Ruliology.CellularAutomata.Rule30RunReadoutFactors
