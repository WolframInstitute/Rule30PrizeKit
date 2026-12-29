module

public import Ruliology.CellularAutomata.Rule30StrikePeriods

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! A quantitative strike-arrival bound under centre alternation,
using geometric reconstruction rather than a bounded simulation. -/
namespace Ruliology.CellularAutomata.Rule30AlternatingStrikeArrival
open Rule30Jen (cell cell_left rule)
open Rule30Realization (evol seed evol_seed)
open Rule30Strikes
set_option maxHeartbeats 1000000

/-- A vertical black run determines the triangular black/white
stripe on its western side, with one tick lost per column. -/
theorem black_run_stripe (a L:Nat) (p:Int)
    (B:∀i≤L,cell (a+i) p=true):
    ∀j≤L,∀i,i+j≤L→cell (a+i) (p-(j:Nat))=decide (j%2=0):=by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih=>
    intro hj i hi
    cases j with
    | zero=>simpa using B i (by omega)
    | succ j=>
      cases j with
      | zero=>
        have C:=B i (by omega)
        have D:=B (i+1) (by omega)
        have V:=cell_left (a+i) p
        rw [show (a+i)+1=a+(i+1) by omega,D,C] at V
        simpa using V
      | succ j=>
        have C:=ih (j+1) (by omega) (by omega) i (by omega)
        have E:=ih (j+1) (by omega) (by omega) (i+1) (by omega)
        have F:=ih j (by omega) (by omega) i (by omega)
        have V:=cell_left (a+i) (p-(j+1:Nat))
        rw [show a+i+1=a+(i+1) by omega,E,C,
          show p-(j+1:Nat)+1=p-(j:Nat) by omega,F,
          show p-(j+1:Nat)-1=p-(j+1+1:Nat) by omega] at V
        rw [V]
        by_cases H:j%2=0
        · simp [H,show (j+1)%2=1 by omega,show (j+1+1)%2=0 by omega]
        · simp [H,show (j+1)%2=0 by omega,show (j+1+1)%2=1 by omega]

/-- At distance p east of the centre, an alternating centre
precludes a vertical black run of p+2 consecutive cells. -/
theorem no_long_east_black_run {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0) (a p:Nat) (ha:T≤a):
    ¬∀i≤p+1,cell (a+i) (p:Int)=true:=by
  intro B
  have H:=black_run_stripe a (p+1) (p:Int) B p (by omega) 0 (by omega)
  have G:=black_run_stripe a (p+1) (p:Int) B p (by omega) 1 (by omega)
  simp only [Int.sub_self,Nat.add_zero] at H G
  have E:=alt a ha
  rw [H,G] at E
  cases h:decide (p%2=0) <;> rw [h] at E <;> contradiction

private theorem stay_or_left (q:Cell) :∀k:Nat,
    (∃n≤k,(strike seed q n).2=q.2-1) ∨
    (∀n≤k,strike seed q n=(q.1+n,q.2))
  | 0=>by
    refine Or.inr ?_
    intro n hn
    have E:n=0:=by omega
    subst n
    rfl
  | k+1=>by
    obtain (⟨n,hn,h⟩|S):=stay_or_left q k
    · exact Or.inl ⟨n,by omega,h⟩
    · have E:=S k (by omega)
      by_cases W:evol seed (q.1+k) (q.2-1)=true
      · refine Or.inl ⟨k+1,by omega,?_⟩
        rw [strike,E,next,ite_eq_left W]
      · refine Or.inr (fun n hn=>?_ )
        by_cases N:n≤k
        · exact S n N
        · have Q:n=k+1:=by omega
          subst n
          rw [strike,E,next,ite_eq_right W]
          congr 1 <;> omega

/-- A black strike at a positive distance p from an alternating
centre hits the next western column within p+1 steps, at most
p of which are downward. -/
theorem next_west_bound {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0)
    (a p:Nat) (ha:T≤a) (B:Black seed (a,p)):
    ∃n≤p+1,∃u,a≤u ∧ u≤a+p ∧ strike seed (a,p) n=(u,(p:Int)-1):=by
  obtain ⟨n,hn,L⟩|S:=stay_or_left (a,p) (p+1)
  · let u:=(strike seed (a,p) n).1
    have H:=strike_level (x:=seed) (a,p) n
    have R:=strike_row (x:=seed) (a,p) n
    rw [L] at H
    refine ⟨n,hn,u,R.1,by dsimp [u];simp only at H;omega,?_⟩
    exact Prod.ext rfl L
  · exfalso
    apply no_long_east_black_run alt a p ha
    intro i hi
    have H:=strike_black B i
    rw [S i hi] at H
    unfold Black at H
    simpa [evol_seed] using H

def tri : Nat→Nat
  | 0=>0
  | p+1=>tri p+p+1

theorem tri_exact (p:Nat):2*tri p=p*(p+1):=by
  induction p with
  | zero=>rfl
  | succ p ih=>
    change 2*(tri p+p+1)=(p+1)*(p+1+1)
    rw [Nat.mul_succ (p+1) (p+1),Nat.succ_mul p (p+1)]
    omega

/-- A strike reaches the centre in triangularly bounded downward time.
No induced infinite right-side white barrier is needed. -/
theorem arrival_bound {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0):
    ∀(p a:Nat),T≤a→Black seed (a,p)→
      ∃u,a≤u ∧ u≤a+tri p ∧ ∃n,strike seed (a,p) n=(u,0) ∧ n≤p+tri p:=by
  intro p
  induction p with
  | zero=>
    intro a ha B
    exact ⟨a,by omega,by simp [tri],0,rfl,by simp [tri]⟩
  | succ p ih=>
    intro a ha B
    obtain ⟨n,hn,u,hu,hU,L⟩:=next_west_bound alt a (p+1) ha B
    rw [show ((p+1:Nat):Int)-1=(p:Int) by omega] at L
    have Q:=strike_black B n
    rw [L] at Q
    obtain ⟨v,hv,hV,m,M,hm⟩:=ih u (by omega) Q
    refine ⟨v,by omega,by rw [tri];omega,n+m,?_,?_⟩
    · rw [strike_add,L,M]
    · rw [tri];omega

/-- The actual right edge is black at every age, so the same bound
applies simultaneously at all sufficiently late edge starts. -/
theorem singleton_edge_arrival {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0) (a:Nat) (ha:T≤a):
    ∃u,a≤u ∧ u≤a+tri a ∧ strike seed (a,a) u=(u,0):=by
  have B:Black seed (a,a):=by
    unfold Black
    rw [evol_seed]
    exact Rule30Diagonals.R_zero a
  obtain ⟨u,hU,hV,n,L,_⟩:=arrival_bound alt a a ha B
  have H:=strike_level (x:=seed) (a,a) n
  rw [L] at H
  have E:n=u:=by simp only at H;omega
  rw [E] at L
  exact ⟨u,hU,hV,L⟩

/-- After a black visit to an alternating centre the next turn is
immediately west. In particular a strike can visit that column
only once after the onset. -/
theorem center_exit {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0) (t:Nat) (ht:T≤t)
    (B:Black seed (t,0)):next seed (t,0)=(t,-1):=by
  have C:cell t 0=true:=by simpa [Black,evol_seed] using B
  have H:=cell_left t 0
  rw [alt t ht,C] at H
  simp at H
  unfold next
  rw [evol_seed]
  change (if cell t (-1) then (t,-1) else (t+1,0))=(t,-1)
  have L:cell t (-1)=true:=by simpa using H
  rw [L]
  rfl

theorem col_nonincreasing (q:Cell) (n k:Nat):
    (strike seed q (n+k)).2≤(strike seed q n).2:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [show n+(k+1)=n+k+1 by omega,strike]
    unfold next
    split <;> simp only <;> omega

theorem center_visit_unique {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0) (q:Cell) (B:Black seed q)
    (ht:T≤q.1) {n m:Nat}
    (N:(strike seed q n).2=0) (M:(strike seed q m).2=0):n=m:=by
  have not_after (i j:Nat) (I:(strike seed q i).2=0) (J:(strike seed q j).2=0)
      (h:i<j):False:=by
    let r:=strike seed q i
    have H:T≤r.1:=Nat.le_trans ht (strike_row q i).1
    have R:r=(r.1,0):=Prod.ext rfl I
    have Bb:=strike_black B i
    change Black seed r at Bb
    rw [R] at Bb
    have K:=center_exit alt r.1 H Bb
    have V:(strike seed q (i+1)).2= -1:=by
      rw [strike]
      change (next seed r).2= -1
      rw [R,K]
    have E:=col_nonincreasing q (i+1) (j-(i+1))
    rw [show i+1+(j-(i+1))=j by omega,J,V] at E
    omega
  by_cases L:n<m
  · exact False.elim (not_after n m N M L)
  · by_cases H:m<n
    · exact False.elim (not_after m n M N H)
    · omega

/-- Order and parity of arrivals on the genuine right edge.
All differences between distinct late arrival times must be even. -/
theorem edge_arrival_order {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0)
    (a b u v:Nat) (ha:T≤a) (hab:a≤b)
    (A:strike seed (a,a) u=(u,0)) (B:strike seed (b,b) v=(v,0)):
    u≤v:=by
  have Ba:Black seed (a,a):=by unfold Black;rw [evol_seed];exact Rule30Diagonals.R_zero a
  have Q:=strike_order (x:=seed) (p:=(a,(a:Int))) (q:=(b,(b:Int))) (by simp) hab v
  rw [B] at Q
  have L:=strike_level (x:=seed) (a,a) v
  have C:(strike seed (a,a) v).2≤0:=by simp only at Q L;omega
  by_cases K:u≤v
  · exact K
  · have H:=col_nonincreasing (a,(a:Int)) v (u-v)
    rw [show v+(u-v)=u by omega,A] at H
    have M:(strike seed (a,a) v).2=0:=by simp only at H;omega
    have E:=center_visit_unique alt (a,(a:Int)) Ba ha (show (strike seed (a,a) u).2=0 by rw [A]) M
    omega

private theorem alt_two {T:Nat} (alt:∀t≥T,cell (t+1) 0= !cell t 0) (t:Nat) (ht:T≤t):
    cell (t+2) 0=cell t 0:=by
  rw [show t+2=(t+1)+1 by omega,alt (t+1) (by omega),alt t ht]
  simp

private theorem alt_even {T:Nat} (alt:∀t≥T,cell (t+1) 0= !cell t 0) (t:Nat) (ht:T≤t):
    ∀k,cell (t+2*k) 0=cell t 0
  | 0=>by simp
  | k+1=>by rw [show t+2*(k+1)=t+2*k+2 by omega,alt_two alt _ (by omega),alt_even alt t ht k]

theorem edge_arrival_parity {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0) (a b u v:Nat) (ha:T≤a) (hab:a≤b)
    (A:strike seed (a,a) u=(u,0)) (B:strike seed (b,b) v=(v,0)):
    u%2=v%2:=by
  have Ba:Black seed (a,a):=by unfold Black;rw [evol_seed];exact Rule30Diagonals.R_zero a
  have Bb:Black seed (b,b):=by unfold Black;rw [evol_seed];exact Rule30Diagonals.R_zero b
  have C:=strike_black Ba u
  have D:=strike_black Bb v
  rw [A] at C
  rw [B] at D
  unfold Black at C D
  simp only [evol_seed] at C D
  have P:=edge_arrival_order alt a b u v ha hab A B
  have R:=strike_row (x:=seed) (a,(a:Int)) u
  rw [A] at R
  have H:T≤u:=by simp only at R;omega
  by_cases E:u%2=v%2
  · exact E
  · exfalso
    have W:v=u+2*((v-u)/2)+1:=by omega
    rw [W,alt _ (by omega),alt_even alt u H,C] at D
    contradiction

/-- A cofinal odd change between edge-strike arrival times would
exclude eventual centre alternation; the witness is still open. -/
theorem no_alt_of_cofinal_odd_arrivals
    (H:∀T,∃a≥T,∃b≥a,∃u v,strike seed (a,a) u=(u,0) ∧
      strike seed (b,b) v=(v,0) ∧ u%2≠v%2):
    ¬∃T,∀t≥T,cell (t+1) 0= !cell t 0:=by
  rintro ⟨T,alt⟩
  obtain ⟨a,ha,b,hb,u,v,A,B,C⟩:=H T
  exact C (edge_arrival_parity alt a b u v ha hb A B)

/-- A finite white wall separates a black strike for as long
as the latter's row remains in the wall's time interval. -/
theorem finite_east_side (q:Cell) (U:Nat) (W:Nat→Int)
    (B:Black seed q) (east:W q.1<q.2)
    (white:∀t,q.1≤t→t≤U→cell t (W t)=false)
    (slow:∀t,q.1≤t→t<U→W (t+1)≤W t+1):
    ∀n,(strike seed q n).1≤U→W (strike seed q n).1<(strike seed q n).2:=by
  intro n
  induction n with
  | zero=>intro h;exact east
  | succ n ih=>
    intro h
    let r:=strike seed q n
    let v:=next seed r
    change v.1≤U at h
    have row_mono:r.1≤v.1:=by unfold v next;split <;> simp
    have late:q.1≤r.1:=(strike_row q n).1
    have H:=ih (by change r.1≤U;omega)
    change W r.1<r.2 at H
    have C:Black seed v:=next_black (strike_black B n)
    have E:W v.1≤v.2:=by
      by_cases X:evol seed r.1 (r.2-1)=true
      · unfold v next;rw [ite_eq_left X];simp only;omega
      · unfold v next at h ⊢
        rw [ite_eq_right X] at h ⊢
        simp only at h ⊢
        have S:=slow r.1 late (by omega)
        omega
    have N:W v.1≠v.2:=by
      intro A
      unfold Black at C
      rw [←A,evol_seed,white v.1 (by omega) h] at C
      contradiction
    change W v.1<v.2
    omega

/-- Under centre alternation a white wall that begins between
the centre and a black cell east of it cannot remain in the
eastern half for the entire triangular arrival time. -/
theorem no_long_east_white_wall {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0) (a p:Nat) (ha:T≤a)
    (B:Black seed (a,p)) (W:Nat→Int)
    (east:W a<(p:Int))
    (white:∀t,a≤t→t≤a+tri p→cell t (W t)=false)
    (nonneg:∀t,a≤t→t≤a+tri p→0≤W t)
    (slow:∀t,a≤t→t<a+tri p→W (t+1)≤W t+1):False:=by
  obtain ⟨u,hu,hU,n,L,_⟩:=arrival_bound alt p a ha B
  have E:=finite_east_side (a,(p:Int)) (a+tri p) W B east white slow n (by rw [L];exact hU)
  rw [L] at E
  have P:=nonneg u hu hU
  simp only at E
  omega

end Ruliology.CellularAutomata.Rule30AlternatingStrikeArrival
