module

public import Ruliology.CellularAutomata.Rule30Strikes
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30StrikePeriods

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! A local obstruction to changing black clusters at the centre.
The singleton orbit is the Kit's cell. The path is capped at its
second centre visit; later mergers are not ruled out. -/
namespace Ruliology.CellularAutomata.Rule30CentreClusterGap
open Rule30Jen (cell cell_left rule cell_eq_false_of_lt)
open Rule30Realization (evol seed evol_seed)
open Rule30Strikes

def Alt (T:Nat):Prop:=∀t≥T,cell (t+1) 0= !cell t 0
def Cap (T:Nat)(p:Cell):Prop:=Black seed p ∧ p.1≤T

theorem cap_black {T t:Nat}{z:Int}(B:cell t z=true)(L:t≤T):Cap T (t,z):=by
  constructor
  · simpa [Black,evol_seed] using B
  · exact L

theorem cap_forget {T:Nat}{p q:Cell}(L:Linked (Cap T) p q):Linked (Black seed) p q:=by
  induction L with
  |refl H=>exact .refl H.1
  |step H I J ih=>exact ih.step I J.1

theorem bl {t:Nat}(B:cell t 0=true)(W:cell (t+1) 0=false):cell t (-1)=true:=by
  have E:=cell_left t 0
  rw [show (0:Int)-1=-1 by decide,show (0:Int)+1=1 by decide,B,W] at E
  simpa using E

theorem wl {t:Nat}(W:cell t 0=false)(B:cell (t+1) 0=true):
    cell t (-1)= !cell t 1:=by
  have E:=cell_left t 0
  rw [show (0:Int)-1=-1 by decide,show (0:Int)+1=1 by decide,W,B] at E
  simpa using E

theorem left2 {t:Nat}(W:cell t 0=false)(L:cell (t+1) (-1)=true):
    cell t (-2)= !cell t (-1):=by
  have E:=cell_left t (-1)
  rw [show (-1:Int)-1=-2 by decide,show (-1:Int)+1=0 by decide,W,L] at E
  simpa using E

/-- Nine-cell isolated black site at -1. -/
def Isolated (a:Nat):Prop:=
  cell a (-5)=false ∧ cell a (-4)=false ∧ cell a (-3)=false ∧ cell a (-2)=false ∧
  cell a (-1)=true ∧ cell a 0=false ∧ cell a 1=false ∧ cell a 2=false ∧ cell a 3=false

theorem kick_white {a:Nat}(W:cell a 0=false)(B:cell (a+1) 0=true)
    (K:cell (a+2) 1=true):
    cell a 1=false ∧ cell a 2=false ∧ cell a 3=false:=by
  have E:cell (a+1) 1=rule (cell a 0) (cell a 1) (cell a 2):=rfl
  have F:cell (a+1) 2=rule (cell a 1) (cell a 2) (cell a 3):=rfl
  have G:cell (a+2) 1=rule (cell (a+1) 0) (cell (a+1) 1) (cell (a+1) 2):=rfl
  rw [W] at E;rw [B,E,F,K] at G
  cases h:cell a 1 <;> cases j:cell a 2 <;> cases k:cell a 3 <;> simp [rule,h,j,k] at G ⊢

/-- At the next white tick t=a+2, a white eastern neighbour gives
a vertical three-cell connection on column -1. A black eastern
neighbour can break the connection only by the isolated 9-cell word. -/
theorem linked_or_isolated (a:Nat)
    (W:cell a 0=false)(B:cell (a+1) 0=true)(W2:cell (a+2) 0=false)
    (B3:cell (a+3) 0=true)(W4:cell (a+4) 0=false):
    Linked (Cap (a+3)) (a+1,0) (a+3,0) ∨ Isolated a:=by
  have L1:=bl B W2
  have L3:cell (a+3) (-1)=true:=bl B3 (by simpa only [Nat.add_assoc] using W4)
  have L2:cell (a+2) (-1)= !cell (a+2) 1:=wl W2 (by simpa only [Nat.add_assoc] using B3)
  by_cases K:cell (a+2) 1=false
  · left
    rw [K] at L2
    have H:cell (a+2) (-1)=true:=L2
    have P:Linked (Cap (a+3)) (a+1,0) (a+1,-1):=
      (Linked.refl (cap_black B (by omega))).step (by unfold Touch;simp) (cap_black L1 (by omega))
    have Q:=P.step (r:=(a+2,-1)) (by unfold Touch;simp) (cap_black H (by omega))
    have R:=Q.step (r:=(a+3,-1)) (by unfold Touch;simp) (cap_black L3 (by omega))
    exact R.step (by unfold Touch;simp) (cap_black B3 (by omega))
  · have Kt:cell (a+2) 1=true:=by cases h:cell (a+2) 1 <;> simp [h] at K ⊢
    rw [Kt] at L2
    have L2w:cell (a+2) (-1)=false:=L2
    have West2:cell (a+2) (-2)=true:=by
      have E:=left2 W2 (by simpa only [Nat.add_assoc] using L3)
      rw [L2w] at E;exact E
    have Prev2:cell (a+1) (-2)=true:=by
      have E:=cell_left (a+1) (-1)
      rw [show (-1:Int)-1=-2 by decide,show (-1:Int)+1=0 by decide,L1,B,
        show a+1+1=a+2 by omega,L2w] at E
      simpa using E
    by_cases C:cell (a+2) (-3)=false
    · left
      have Next2:cell (a+3) (-2)=true:=by
        change rule (cell (a+2) (-2-1)) (cell (a+2) (-2)) (cell (a+2) (-2+1))=true
        rw [show (-2:Int)-1=-3 by decide,show (-2:Int)+1=-1 by decide,C,West2,L2w];rfl
      have P:Linked (Cap (a+3)) (a+1,0) (a+1,-1):=
        (Linked.refl (cap_black B (by omega))).step (by unfold Touch;simp) (cap_black L1 (by omega))
      have Q:=P.step (r:=(a+1,-2)) (by unfold Touch;simp) (cap_black Prev2 (by omega))
      have R:=Q.step (r:=(a+2,-2)) (by unfold Touch;simp) (cap_black West2 (by omega))
      have S:=R.step (r:=(a+3,-2)) (by unfold Touch;simp) (cap_black Next2 (by omega))
      have U:=S.step (r:=(a+3,-1)) (by unfold Touch;simp) (cap_black L3 (by omega))
      exact U.step (by unfold Touch;simp) (cap_black B3 (by omega))
    · right
      have Cb:cell (a+2) (-3)=true:=by cases h:cell (a+2) (-3) <;> simp [h] at C ⊢
      obtain ⟨R1,R2,R3⟩:=kick_white W B Kt
      have A1:cell a (-1)=true:=by rw [wl W B,R1];rfl
      have A2:cell a (-2)=false:=by rw [left2 W L1,A1];rfl
      have Prev3:cell (a+1) (-3)=false:=by
        have E:=cell_left (a+1) (-2)
        rw [show (-2:Int)-1=-3 by decide,show (-2:Int)+1=-1 by decide,
          show a+1+1=a+2 by omega,West2,Prev2,L1] at E
        simpa using E
      have A3:cell a (-3)=false:=by
        have E:=cell_left a (-2)
        rw [show (-2:Int)-1=-3 by decide,show (-2:Int)+1=-1 by decide,Prev2,A2,A1] at E
        simpa using E
      have A4:cell a (-4)=false:=by
        have E:=cell_left a (-3)
        rw [show (-3:Int)-1=-4 by decide,show (-3:Int)+1=-2 by decide,Prev3,A3,A2] at E
        simpa using E
      have Prev4:cell (a+1) (-4)=false:=by
        have E:=cell_left (a+1) (-3)
        rw [show (-3:Int)-1=-4 by decide,show (-3:Int)+1=-2 by decide,
          show a+1+1=a+2 by omega,Cb,Prev3,Prev2] at E
        simpa using E
      have A5:cell a (-5)=false:=by
        have E:=cell_left a (-4)
        rw [show (-4:Int)-1=-5 by decide,show (-4:Int)+1=-3 by decide,Prev4,A4,A3] at E
        simpa using E
      exact ⟨A5,A4,A3,A2,A1,W,R1,R2,R3⟩

theorem clock {T:Nat}(alt:Alt T)(a:Nat)(late:T≤a)(W:cell a 0=false):
    ∀i,cell (a+2*i) 0=false ∧ cell (a+2*i+1) 0=true
  |0=>by simp [W,alt a late]
  |i+1=>by
    obtain ⟨_,B⟩:=clock alt a late W i
    have F:cell (a+2*i+2) 0=false:=by rw [show a+2*i+2=a+2*i+1+1 by omega,alt _ (by omega),B];rfl
    have G:cell (a+2*i+3) 0=true:=by rw [show a+2*i+3=a+2*i+2+1 by omega,alt _ (by omega),F];rfl
    rw [show a+2*(i+1)=a+2*i+2 by omega,show a+2*i+2+1=a+2*i+3 by omega]
    exact ⟨F,G⟩

/-- If the isolated word is eventually absent on the white phase,
all subsequent black centre visits belong to one connected cluster.
This is a global statement on the actual singleton, not a local trap. -/
theorem one_tail_cluster {T:Nat}(alt:Alt T)(a:Nat)(late:T≤a)(W:cell a 0=false)
    (none:∀i,¬Isolated (a+2*i)):
    ∀i,Linked (Black seed) (a+1,0) (a+2*i+1,0)
  |0=>by
    have E:Black seed (a+1,0):=by simp [Black,evol_seed,alt a late,W]
    simpa using Linked.refl E
  |i+1=>by
    obtain ⟨X,Y⟩:=clock alt a late W i
    obtain ⟨Z,U⟩:=clock alt a late W (i+1)
    have V:cell (a+2*i+4) 0=false:=by
      rw [show a+2*i+4=a+2*(i+2) by omega];exact (clock alt a late W (i+2)).1
    rw [show a+2*(i+1)=a+2*i+2 by omega] at Z U ⊢
    have P:=linked_or_isolated (a+2*i) X Y Z (by simpa only [Nat.add_assoc] using U) V
    have H:=cap_forget (P.resolve_right (none i))
    exact (one_tail_cluster alt a late W none i).trans (by simpa only [Nat.add_assoc] using H)

/-- A black cell is connected along its row to the left-hand end
of its black run, within any cap containing that row. -/
theorem row_outlet (T t:Nat)(ht:t≤T) :
    ∀(k:Nat)(z:Int),cell t (z-(k:Int))=false→cell t z=true→
      ∃y:Int,y≤z ∧ cell t y=true ∧ cell t (y-1)=false ∧ Linked (Cap T) (t,z) (t,y)
  |0,z,F,B=>by simp at F;rw [B] at F;contradiction
  |k+1,z,F,B=>by
    by_cases H:cell t (z-1)=false
    · exact ⟨z,Int.le_refl _,B,H,.refl (cap_black B ht)⟩
    · have C:cell t (z-1)=true:=by cases e:cell t (z-1) <;> simp [e] at H ⊢
      have W:cell t (z-1-(k:Int))=false:=by
        rw [show z-1-(k:Int)=z-((k+1:Nat):Int) by omega];exact F
      obtain ⟨y,Y,U,V,L⟩:=row_outlet T t ht k (z-1) W C
      have P:Linked (Cap T) (t,z) (t,z-1):=
        (Linked.refl (cap_black B ht)).step (by unfold Touch;simp) (cap_black C ht)
      exact ⟨y,by omega,U,V,P.trans L⟩

theorem finite_row_outlet (T t:Nat)(ht:t≤T)(z:Int)(B:cell t z=true):
    ∃y:Int,y≤z ∧ cell t y=true ∧ cell t (y-1)=false ∧ Linked (Cap T) (t,z) (t,y):=by
  let k:Nat:=(z+t+1).toNat
  have P:z-(k:Int)< -(t:Int):=by dsimp [k];omega
  exact row_outlet T t ht k z (cell_eq_false_of_lt t _ P) B

theorem cap_white (t:Nat)(T:Nat)(_ht:t≤T)(z:Int):
    ∃y,y≤z∧evol seed t y=false:=by
  let y:=min z (-(t:Int)-1)
  exact ⟨y,Int.min_le_left _ _,by rw [evol_seed];exact cell_eq_false_of_lt t y (by
    dsimp [y];have E:=Int.min_le_right z (-(t:Int)-1);omega)⟩

/-- On the isolated word, the two black centre visits have distinct
outlets in the second row: they are *not* linked through the past.
They may still merge later; this theorem does not claim global
separation. -/
theorem isolated_separates_cap (a:Nat)(I:Isolated a):
    ¬Linked (Cap (a+3)) (a+1,0) (a+3,0):=by
  obtain ⟨A5,A4,A3,A2,A1,W,R1,R2,R3⟩:=I
  have V (t:Nat)(z:Int):cell (t+1) z=rule (cell t (z-1)) (cell t z) (cell t (z+1)):=rfl
  have P2:cell (a+1) (-2)=true:=by rw [V];simp [A3,A2,A1,rule]
  have P1:cell (a+1) (-1)=true:=by rw [V];simp [A2,A1,W,rule]
  have P0:cell (a+1) 0=true:=by rw [V];simp [A1,W,R1,rule]
  have P3:cell (a+1) (-3)=false:=by rw [V];simp [A4,A3,A2,rule]
  have P4:cell (a+1) (-4)=false:=by rw [V];simp [A5,A4,A3,rule]
  have Pr1:cell (a+1) 1=false:=by rw [V];simp [W,R1,R2,rule]
  have Pr2:cell (a+1) 2=false:=by rw [V];simp [R1,R2,R3,rule]
  have Q3:cell (a+2) (-3)=true:=by rw [show a+2=a+1+1 by omega,V];simp [P4,P3,P2,rule]
  have Q2:cell (a+2) (-2)=true:=by rw [show a+2=a+1+1 by omega,V];simp [P3,P2,P1,rule]
  have Q1:cell (a+2) (-1)=false:=by rw [show a+2=a+1+1 by omega,V];simp [P2,P1,P0,rule]
  have Q0:cell (a+2) 0=false:=by rw [show a+2=a+1+1 by omega,V];simp [P1,P0,Pr1,rule]
  have Qr1:cell (a+2) 1=true:=by rw [show a+2=a+1+1 by omega,V];simp [P0,Pr1,Pr2,rule]
  have U2:cell (a+3) (-2)=false:=by rw [show a+3=a+2+1 by omega,V];simp [Q3,Q2,Q1,rule]
  have U1:cell (a+3) (-1)=true:=by rw [show a+3=a+2+1 by omega,V];simp [Q2,Q1,Q0,rule]
  have U0:cell (a+3) 0=true:=by rw [show a+3=a+2+1 by omega,V];simp [Q1,Q0,Qr1,rule]
  have P:Linked (Cap (a+3)) (a+1,0) (a+1,-1):=
    (Linked.refl (cap_black P0 (by omega))).step (by unfold Touch;simp) (cap_black P1 (by omega))
  have Q:=P.step (r:=(a+1,-2)) (by unfold Touch;simp) (cap_black P2 (by omega))
  have R:=Q.step (r:=(a+2,-2)) (by unfold Touch;simp) (cap_black Q2 (by omega))
  have S:=R.step (r:=(a+2,-3)) (by unfold Touch;simp) (cap_black Q3 (by omega))
  obtain ⟨y,Y,Yb,Yw,L⟩:=finite_row_outlet (a+3) (a+2) (by omega) (-3) Q3
  have Ydown:cell (a+3) y=true:=by
    have E:=below_black (x:=seed) (t:=a+2) (z:=y) (by simpa [evol_seed] using Yb)
    rw [evol_seed,evol_seed,Yw] at E
    simpa using E
  have H:= (S.trans L).step (r:=(a+3,y)) (by unfold Touch;simp) (cap_black Ydown (by omega))
  obtain ⟨z,Z,Zb,Zw,U⟩:=finite_row_outlet (a+3) (a+3) (by omega) y Ydown
  have old:=H.trans U
  have new:Linked (Cap (a+3)) (a+3,0) (a+3,-1):=
    (Linked.refl (cap_black U0 (by omega))).step (by unfold Touch;simp) (cap_black U1 (by omega))
  intro impossible
  obtain ⟨w,_,_,unique⟩:=one_outlet (x:=seed) (T:=a+3) (fun t ht p=>cap_white t _ ht p)
    (cap_black (T:=a+3) P0 (by omega)).1 (show a+1≤a+3 by omega)
  have D:=unique z ⟨by simpa [evol_seed] using Zb,by simpa [evol_seed] using Zw⟩ old
  have E:=unique (-1) ⟨by simpa [evol_seed] using U1,by simpa [evol_seed] using U2⟩ (impossible.trans new)
  omega

/-- Under centre alternation, changing the run component in the
capped spacetime is exactly the isolated word, not just a sufficient
local filter. -/
theorem cap_separation_iff (a:Nat)
    (W:cell a 0=false)(B:cell (a+1) 0=true)(W2:cell (a+2) 0=false)
    (B3:cell (a+3) 0=true)(W4:cell (a+4) 0=false):
    (¬Linked (Cap (a+3)) (a+1,0) (a+3,0)) ↔ Isolated a :=
  ⟨fun h=>(linked_or_isolated a W B W2 B3 W4).resolve_left h,isolated_separates_cap a⟩

theorem seed_left:∀z<0,seed z=false:=by
  intro z hz;simp [seed,show z≠0 by omega]

theorem late_black_phase {T:Nat}(alt:Alt T)(a:Nat)(late:T≤a)(W:cell a 0=false)
    {t:Nat}(H:a≤t)(B:cell t 0=true):∃i,t=a+2*i+1:=by
  by_cases P:(t-a)%2=0
  · have E:t=a+2*((t-a)/2):=by omega
    rw [E,(clock alt a late W _).1] at B;contradiction
  · exact ⟨(t-a)/2,by omega⟩

/-- Absence of the isolated motif on the white phase forces all
sufficiently late genuine right-edge strikes into ONE global cluster.
The origin condition is essential: the true right edge is always black. -/
theorem late_edge_coalescence {T:Nat}(alt:Alt T)(a:Nat)(late:T≤a)(W:cell a 0=false)
    (none:∀i,¬Isolated (a+2*i))(b:Nat)(hb:a≤b):
    Linked (Black seed) (a+1,0) (b,b):=by
  have B:Black seed (b,b):=by
    simp only [Black,evol_seed]
    simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero b
  obtain ⟨n,C⟩:=reaches_column seed_left B (show (0:Int)≤(b:Int) by omega)
  let t:Nat:=(strike seed (b,b) n).1
  have R:b≤t:=(strike_row (x:=seed) (b,b) n).1
  have S:strike seed (b,b) n=(t,0):=Prod.ext rfl C
  have K:=strike_black B n
  rw [S] at K
  have Kb:cell t 0=true:=by simpa [Black,evol_seed] using K
  obtain ⟨i,E⟩:=late_black_phase alt a late W (by omega) Kb
  have L:=linked_strike B n
  rw [S,E] at L
  exact (one_tail_cluster alt a late W none i).trans L.symm

theorem late_edges_linked {T:Nat}(alt:Alt T)(a:Nat)(late:T≤a)(W:cell a 0=false)
    (none:∀i,¬Isolated (a+2*i))(b c:Nat)(hb:a≤b)(hc:a≤c):
    Linked (Black seed) (b,b) (c,c):=
  (late_edge_coalescence alt a late W none b hb).symm.trans
    (late_edge_coalescence alt a late W none c hc)

/-- If distinct genuine edge-origin clusters recur arbitrarily late,
an alternating centre must have arbitrarily late isolated motifs on
its white phase. The converse is not claimed (later mergers possible). -/
theorem cofinal_isolated_of_edge_separation {T:Nat}(alt:Alt T)(a:Nat)(late:T≤a)(W:cell a 0=false)
    (H:∀A,∃b c,A≤b∧A≤c∧¬Linked (Black seed) (b,b) (c,c)):
    ∀N,∃i,N≤i∧Isolated (a+2*i):=by
  intro N
  apply Classical.byContradiction
  intro no
  have F:∀i,¬Isolated ((a+2*N)+2*i):=by
    intro i I
    exact no ⟨N+i,by omega,by rwa [show a+2*N+2*i=a+2*(N+i) by omega] at I⟩
  obtain ⟨b,c,B,C,D⟩:=H (a+2*N)
  exact D (late_edges_linked alt _ (by omega) (clock alt a late W N).1 F b c B C)

open Rule30StrikePeriods

/-- If the motif ceases, the tail cluster is necessarily escaping,
not one of the ultimately periodic confined strike families. -/
theorem tail_escaping {T:Nat}(alt:Alt T)(a:Nat)(late:T≤a)(W:cell a 0=false)
    (none:∀i,¬Isolated (a+2*i)):
    ¬Confined seed (a+1,0):=by
  intro F
  have B:Black seed (a+1,0):=by
    simp [Black,evol_seed,alt a late,W]
  obtain ⟨U,hu⟩:=confined_leaves_column seed_left (by decide) B F 0
  exact hu (a+2*U+1) (by omega) (one_tail_cluster alt a late W none U)

/-- Unbounded occurrence of confined clusters (in particular, all
strikes confined) forces cofinal isolated words under alternation.
This connects a missing structural claim in the strike-period route
to a concrete local test, without assuming all strikes are confined. -/
theorem cofinal_isolated_of_all_confined {T:Nat}(alt:Alt T)(a:Nat)(late:T≤a)(W:cell a 0=false)
    (all:∀p,Black seed p→Confined seed p):
    ∀N,∃i,N≤i∧Isolated (a+2*i):=by
  intro N
  apply Classical.byContradiction
  intro no
  have F:∀i,¬Isolated ((a+2*N)+2*i):=by
    intro i I
    exact no ⟨N+i,by omega,by rwa [show a+2*N+2*i=a+2*(N+i) by omega] at I⟩
  have C:¬Confined seed (a+2*N+1,0):=
    tail_escaping alt (a+2*N) (by omega) (clock alt a late W N).1 F
  exact C (all _ (by simpa [Black,evol_seed] using (clock alt a late W N).2))

/-- The nonrecurrence branch of the isolated-word dichotomy
imposes an explicit simultaneous bound on EVERY periodic edge cutoff,
not merely some eventual finite bound. -/
theorem cutoff_bound_of_no_isolated {T:Nat}(alt:Alt T)(a:Nat)(late:T≤a)(W:cell a 0=false)
    (none:∀i,¬Isolated (a+2*i))(P E:Nat)(pos:0<P)
    (cut:∀t,Follows seed (t,t) P↔t<E):
    E≤a:=by
  apply Nat.le_of_not_gt
  intro H
  have F:Follows seed (a,a) P:=(cut a).2 (by omega)
  have L:=late_edge_coalescence alt a late W none a (by omega)
  have G:Follows seed (a+1,0) P:=(linked_follows L P).2 F
  have B:Black seed (a+1,0):=by simp [Black,evol_seed,alt a late,W]
  exact tail_escaping alt a late W none (confined_of_follows seed_left (by decide) B pos G)

/-- Alternative form with the exact cutoff family: an unbounded
edge cutoff sequence supplies a confined cluster beyond each age,
so under centre alternation the isolated word is cofinal. -/
theorem cofinal_isolated_of_unbounded_cuts {T:Nat}(alt:Alt T)(a:Nat)(late:T≤a)(W:cell a 0=false)
    (E:Nat→Nat)(cut:∀k t,Follows seed (t,t) (2^k)↔t<E k)
    (large:∀A,∃k,A<E k):∀N,∃i,N≤i∧Isolated (a+2*i):=
  cofinal_isolated_of_all_confined alt a late W ((seed_confined_iff_cuts cut).2 large)

end Ruliology.CellularAutomata.Rule30CentreClusterGap
