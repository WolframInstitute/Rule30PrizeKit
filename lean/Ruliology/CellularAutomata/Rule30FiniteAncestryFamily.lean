module

public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers
public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30DistinctionHorizons

/-!
# Finite ancestors of rows with a fixed eastern suffix

With endpoints `±a`, `family_iff` identifies the free interval in a
depth-`s` ancestor by tracing the rightmost difference. `word_bijection`
parametrizes the resulting rows by Boolean words. For `K < a`,
`modified_exists_iff` makes `patch_depth_bound` sharp. The classification
fixes the suffix east of `K` and leaves the western interior free.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FiniteAncestryFamily
open Rule30Realization (evol seed evol_seed)
open Rule30Jen (cell cell_eq_false_of_lt cell_left_edge)
open Rule30FiniteRoots
open Rule30DistinctionHorizons
open Rule30ZeroBoundaryBarriers (evol_restart evol_local_ge)
set_option maxHeartbeats 1000000

theorem singleton_span (a:Nat):Span (cell a) (-(a:Int)) (a:Int):=by
  refine ⟨by omega,cell_left_edge a,?_,cell_eq_false_of_lt a,?_⟩
  · exact Rule30Diagonals.R_zero a
  · exact Rule30Diagonals.cell_eq_false_of_gt a

/-- Finite rightmost discrepancy existence, with a prescribed lower bound. -/
private theorem rightmost_or_agree (x y:Int→Bool) (hi:Int)
    (out:∀p>hi,x p=y p):∀(n:Nat) (lo:Int),hi-lo≤(n:Int)→
      (∀p≥lo,x p=y p) ∨ ∃r≥lo,r≤hi ∧ HasRightmostDistinction x y r
  | 0,lo,h=>by
    by_cases C:hi<lo
    · exact Or.inl (fun p hp=>out p (by omega))
    · have E:lo=hi:=by omega
      subst lo
      by_cases D:x hi=y hi
      · refine Or.inl (fun p hp=>?_ )
        by_cases P:p=hi
        · simpa [P] using D
        · exact out p (by omega)
      · exact Or.inr ⟨hi,by omega,by omega,D,out⟩
  | n+1,lo,h=>by
    by_cases C:hi<lo
    · exact Or.inl (fun p hp=>out p (by omega))
    · obtain A|⟨r,hr,hR,D⟩:=rightmost_or_agree x y hi out n (lo+1) (by omega)
      · by_cases E:x lo=y lo
        · refine Or.inl (fun p hp=>?_ )
          by_cases P:p=lo
          · simpa [P] using E
          · exact A p (by omega)
        · exact Or.inr ⟨lo,by omega,by omega,E,fun p hp=>A p (by omega)⟩
      · exact Or.inr ⟨r,by omega,hR,D⟩

private theorem east_distinction {x y:Int→Bool} {r:Int}
    (D:HasRightmostDistinction x y r) (s:Nat):
    HasRightmostDistinction (evol x s) (evol y s) (r+s):=by
  obtain ⟨A,B⟩:=((relational_distinction_and_east_horizon_invariance x y).2.1 r D s)
  refine ⟨?_,?_⟩
  · intro E
    unfold distinction at B
    rw [E,Bool.xor_self] at B
    contradiction
  · intro p hp
    have H:=A p hp
    unfold distinction at H
    cases X:evol x s p <;> cases Y:evol y s p <;> simp_all

/-- Agreement on an output right halfline is exactly agreement on
the shifted input right halfline when an initial common right
tail is known. -/
theorem suffix_iff (x y:Int→Bool) (s:Nat) (K R:Int)
    (out:∀p>R,x p=y p):
    (∀p>K,evol x s p=evol y s p) ↔
      (∀p>K-(s:Int),x p=y p):=by
  constructor
  · intro P
    let lo:=K-(s:Int)+1
    obtain A|⟨r,hr,hR,D⟩:=rightmost_or_agree x y R out (R-lo).toNat lo (by omega)
    · intro p hp
      exact A p (by dsimp [lo];omega)
    · have E:=east_distinction D s
      exact False.elim (E.1 (P (r+s) (by dsimp [lo] at hr;omega)))
  · intro P p hp
    have E:=evol_local_ge (x:=y) (x':=x) (d:=0) (a:=K-(s:Int)+1)
      (fun p h=>by rw [Int.add_zero];exact P p (by omega)) s p (by omega)
    simpa using E

def freeLeft (a s:Nat):Int:= -((a-s:Nat):Int)+1
def freeCount (a s:Nat) (K:Int):Nat:=(min K ((a:Int)-1)+(a:Int)-2*(s:Int)).toNat

theorem free_interval (a s:Nat) (K p:Int) (hs:s≤a):
    (freeLeft a s≤p ∧ p<freeLeft a s+freeCount a s K) ↔
      (-((a-s:Nat):Int)<p ∧ p<((a-s:Nat):Int) ∧ p≤K-(s:Int)):=by
  unfold freeLeft freeCount
  by_cases E:K≤(a:Int)-1
  · rw [Int.min_eq_left E]
    omega
  · rw [Int.min_eq_right (by omega)]
    omega

def Allowed (a s:Nat) (K:Int) (x:Int→Bool):Prop:=
  ∀p,¬(freeLeft a s≤p ∧ p<freeLeft a s+freeCount a s K)→x p=cell (a-s) p

def Family (a s:Nat) (K:Int) (y:Int→Bool):Prop:=
  Span y (-(a:Int)) (a:Int) ∧ (∀p>K,y p=cell a p) ∧
    ∃x,FiniteNonzero x ∧ evol x s=y

private theorem restart_singleton (a s:Nat) (hs:s≤a):
    evol (cell (a-s)) s=cell a:=by
  funext p
  rw [←show evol seed (a-s)=cell (a-s) from funext (evol_seed _),
      evol_restart seed (a-s),show a-s+s=a by omega,evol_seed]

private theorem allowed_span (a s:Nat) (K:Int) (x:Int→Bool) (hs:s≤a)
    (A:Allowed a s K x):Span x (-((a-s:Nat):Int)) ((a-s:Nat):Int):=by
  have B:=singleton_span (a-s)
  have E (p:Int) (P:p≤-((a-s:Nat):Int) ∨ ((a-s:Nat):Int)≤p):x p=cell (a-s) p:=by
    apply A
    rw [free_interval a s K p hs]
    omega
  refine ⟨B.ordered,?_,?_,?_,?_⟩
  · rw [E _ (Or.inl (by omega)),B.left_black]
  · rw [E _ (Or.inr (by omega)),B.right_black]
  · intro p hp
    rw [E _ (Or.inl (by omega)),B.left_white p hp]
  · intro p hp
    rw [E _ (Or.inr (by omega)),B.right_white p hp]

/-- Every admissible ancestor and no other one is obtained by
changing the free input interval in the genuine earlier row. -/
theorem family_iff (a s:Nat) (K:Int) (hs:s≤a) (y:Int→Bool):
    Family a s K y ↔ ∃x,Allowed a s K x ∧ evol x s=y:=by
  constructor
  · rintro ⟨hy,out,⟨x,⟨lo,hi,hx⟩,he⟩⟩
    obtain ⟨L,R⟩:=ancestor_endpoints hx hy he
    have le:lo=-((a-s:Nat):Int):=by omega
    have re:hi=((a-s:Nat):Int):=by omega
    rw [le,re] at hx
    have B:=singleton_span (a-s)
    have E:∀p>((a-s:Nat):Int),x p=cell (a-s) p:=by
      intro p hp;rw [hx.right_white p hp,B.right_white p hp]
    have F:∀p>K-(s:Int),x p=cell (a-s) p:=
      (suffix_iff x (cell (a-s)) s K ((a-s:Nat):Int) E).1
        (fun p hp=>by rw [he,restart_singleton a s hs];exact out p hp)
    refine ⟨x,?_,he⟩
    intro p hp
    rw [free_interval a s K p hs] at hp
    by_cases A:p≤-((a-s:Nat):Int)
    · by_cases S:p=-((a-s:Nat):Int)
      · rw [S,hx.left_black,B.left_black]
      · rw [hx.left_white _ (by omega),B.left_white _ (by omega)]
    · by_cases C:((a-s:Nat):Int)≤p
      · by_cases S:p=((a-s:Nat):Int)
        · rw [S,hx.right_black,B.right_black]
        · rw [hx.right_white _ (by omega),B.right_white _ (by omega)]
      · exact F p (by omega)
  · rintro ⟨x,A,he⟩
    have B:=allowed_span a s K x hs A
    have S:=span_evol B s
    rw [he,show -((a-s:Nat):Int)-(s:Int)=-(a:Int) by omega,
      show ((a-s:Nat):Int)+(s:Int)=(a:Int) by omega] at S
    refine ⟨S,?_,⟨x,⟨_,_,B⟩,he⟩⟩
    intro p hp
    have E:∀p>K-(s:Int),x p=cell (a-s) p:=by
      intro p h
      apply A
      rw [free_interval a s K p hs]
      omega
    have F:∀p>((a-s:Nat):Int),x p=cell (a-s) p:=by
      intro p h
      apply A
      rw [free_interval a s K p hs]
      omega
    have G:=(suffix_iff x (cell (a-s)) s K ((a-s:Nat):Int) F).2 E p hp
    rw [he,restart_singleton a s hs] at G
    exact G

/-- A word can be chosen by prescribing the output bits from
right to left. At each step, the unique editable input at the
leftmost causal position can flip the corresponding output. -/
theorem prescribe (base:Int→Bool) (s:Nat) :
    ∀(d:Nat) (lo:Int) (w:Nat→Bool),
      ∃x,(∀p,¬(lo≤p ∧ p<lo+(d:Int))→x p=base p) ∧
        ∀i<d,evol x s (lo+(s:Int)+(i:Int))=w i
  | 0,lo,w=>⟨base,fun p _=>rfl,fun i hi=>by omega⟩
  | d+1,lo,w=>by
    obtain ⟨x,A,B⟩:=prescribe base s d (lo+1) (fun i=>w (i+1))
    by_cases H:evol x s (lo+s)=w 0
    · refine ⟨x,?_,?_⟩
      · intro p hp;apply A;omega
      · intro i hi
        cases i with
        | zero=>simpa using H
        | succ k=>
          have E:=B k (by omega)
          rw [show lo+1+(s:Int)+(k:Int)=lo+(s:Int)+(k+1:Nat) by omega] at E
          exact E
    · let y:Int→Bool:=fun p=>if p=lo then !x p else x p
      have D:HasRightmostDistinction y x lo:=by
        constructor
        · dsimp [y];simp
        · intro p hp;dsimp [y];rw [ite_eq_right (by omega)]
      have F:=east_distinction D s
      refine ⟨y,?_,?_⟩
      · intro p hp
        dsimp [y]
        rw [ite_eq_right (by omega)]
        apply A
        omega
      · intro i hi
        cases i with
        | zero=>
          have E:=F.1
          simp only [Int.natCast_zero,Int.add_zero]
          cases X:evol x s (lo+s) <;> cases Y:evol y s (lo+s) <;> cases W:w 0 <;> simp_all
        | succ k=>
          have E:=B k (by omega)
          rw [show lo+1+(s:Int)+(k:Int)=lo+(s:Int)+(k+1:Nat) by omega] at E
          rw [F.2 _ (by omega),E]

/-- Every word in the exact editable output interval is realized
by precisely one row in the finite-ancestor family. -/
theorem word_bijection (a s:Nat) (K:Int) (hs:s≤a)
    (w:Fin (freeCount a s K)→Bool):
    ∃y,Family a s K y ∧
      (∀i:Fin (freeCount a s K),y (freeLeft a s+(s:Int)+(i.val:Int))=w i) ∧
      ∀z,Family a s K z→
       (∀i:Fin (freeCount a s K),z (freeLeft a s+(s:Int)+(i.val:Int))=w i)→z=y:=by
  let d:=freeCount a s K
  let lo:=freeLeft a s
  let wNat (i:Nat):Bool:=if H:i<d then w ⟨i,H⟩ else false
  obtain ⟨x,A,B⟩:=prescribe (cell (a-s)) s d lo wNat
  have ax:Allowed a s K x:=A
  let y:=evol x s
  have wy:∀i:Fin d,y (lo+(s:Int)+(i.val:Int))=w i:=by
    intro i
    dsimp [y]
    rw [B i.val i.isLt]
    simp [wNat,i.isLt]
  refine ⟨y,(family_iff a s K hs y).2 ⟨x,ax,rfl⟩,wy,?_⟩
  intro z hz wz
  obtain ⟨x',ax',e⟩:=(family_iff a s K hs z).1 hz
  have out:∀p>lo+(d:Int)-1,x' p=x p:=by
    intro p hp
    rw [ax' p (by dsimp [lo,d] at hp;omega), ax p (by dsimp [lo,d] at hp;omega)]
  obtain same|⟨r,hr,hR,D⟩:=rightmost_or_agree x' x (lo+(d:Int)-1) out d lo (by omega)
  · have eq:x'=x:=by
      funext p
      by_cases H:lo≤p
      · exact same p H
      · rw [ax' p (by dsimp [lo] at H;omega),ax p (by dsimp [lo] at H;omega)]
    rw [←e,eq]
  · have E:=east_distinction D s
    let i:Fin d:=⟨(r-lo).toNat,by omega⟩
    have I:lo+(s:Int)+(i.val:Int)=r+(s:Int):=by dsimp [i];omega
    have X:=wz i
    have Y:=wy i
    change z (lo+(s:Int)+(i.val:Int))=w i at X
    rw [I,←e] at X
    rw [I] at Y
    exact False.elim (E.1 (X.trans Y.symm))

/-- A nontrivial modification confined west of K in an age-a row
with the real endpoints ±a cannot have a finite ancestor deeper
than floor((a+K-1)/2). This uses the genuine singleton comparison. -/
theorem patch_depth_bound (a s:Nat) (K:Int) (y x:Int→Bool)
    (hy:Span y (-(a:Int)) (a:Int)) (hx:FiniteNonzero x)
    (he:evol x s=y) (neq:y≠cell a) (out:∀p>K,y p=cell a p):
    2*(s:Int)+1≤(a:Int)+K:=by
  obtain ⟨lo,hi,hspan⟩:=hx
  obtain ⟨L,R⟩:=ancestor_endpoints hspan hy he
  have hs:s≤a:=by have := hspan.ordered; omega
  obtain ⟨z,A,hz⟩ := (family_iff a s K hs y).mp ⟨hy,out,x,⟨lo,hi,hspan⟩,he⟩
  apply Classical.byContradiction
  intro h
  have E : z = cell (a-s) := by
    funext p
    apply A
    rw [free_interval a s K p hs]
    omega
  rw [E, restart_singleton a s hs] at hz
  exact neq hz.symm

/-- A direct uniqueness guard for a proposed age-a row. A sufficiently
deep finite ancestor and agreement east of K already force the
entire original singleton row. -/
theorem deep_ancestry_rigid (a s:Nat) (K:Int) (y x:Int→Bool)
    (hy:Span y (-(a:Int)) (a:Int)) (hx:FiniteNonzero x)
    (he:evol x s=y) (out:∀p>K,y p=cell a p)
    (deep:(a:Int)+K<2*(s:Int)+1):y=cell a:=by
  by_cases E:y=cell a
  · exact E
  · exact False.elim (Int.not_lt_of_ge (patch_depth_bound a s K y x hy hx he E out) deep)

/-- For `K < a`, a modified row with a depth-`s` ancestor exists exactly
when `2s + 1 ≤ a + K`. The free interval supplies a witness. -/
theorem modified_exists_iff (a s:Nat) (K:Int) (hk:K<(a:Int)):
    (∃y,Family a s K y ∧ y≠cell a) ↔ 2*(s:Int)+1≤(a:Int)+K:=by
  constructor
  · rintro ⟨y,⟨hy,out,⟨x,hx,he⟩⟩,neq⟩
    exact patch_depth_bound a s K y x hy hx he neq out
  · intro H
    have hs:s≤a:=by omega
    have P:0<freeCount a s K:=by
      unfold freeCount
      rw [Int.min_eq_left (by omega)]
      omega
    let w:Fin (freeCount a s K)→Bool:=
      fun i=> !cell a (freeLeft a s+(s:Int)+(i.val:Int))
    obtain ⟨y,F,Q,_⟩:=word_bijection a s K hs w
    refine ⟨y,F,?_⟩
    intro E
    have C:=Q ⟨0,P⟩
    rw [E] at C
    dsimp [w] at C
    cases cell a (freeLeft a s+(s:Int)+0) <;> simp_all

/-- At the last depth permitting a modification, one or two input bits
are free. At the next depth none are free. -/
theorem near_threshold_counts (a:Nat) (K:Int)
    (lo:-(a:Int)<K) (hi:K<(a:Int)):
    let s:=((a:Int)+K-1).toNat/2
    s≤a ∧ (freeCount a s K=1 ∨ freeCount a s K=2) ∧ freeCount a (s+1) K=0:=by
  dsimp
  have E:K≤(a:Int)-1:=by omega
  unfold freeCount
  rw [Int.min_eq_left E]
  omega

theorem family_nested (a s:Nat) (K:Int) (y:Int→Bool):
    Family a (s+1) K y→Family a s K y:=by
  rintro ⟨hy,out,⟨x,hx,he⟩⟩
  refine ⟨hy,out,⟨evol x 1,finite_evol hx 1,?_⟩⟩
  rw [evol_add,show 1+s=s+1 by omega,he]

end Ruliology.CellularAutomata.Rule30FiniteAncestryFamily
