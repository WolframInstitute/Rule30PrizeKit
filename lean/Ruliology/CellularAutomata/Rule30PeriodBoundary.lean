module

public import Ruliology.CellularAutomata.Rule30CentreMerger

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! Physical-row frontier of a strike-period cutoff.  The integer frontier
is defined by the first real black cell failing a fixed positive period.
Large moves are exactly horizontal run births, not arbitrary moves of a
symbolic separator.  Uses the actual singleton throughout. -/
namespace Ruliology.CellularAutomata.Rule30PeriodBoundary
open Rule30Jen (cell cell_left rule)
open Rule30Realization (evol seed evol_seed)
open Rule30Strikes Rule30StrikePeriods Rule30CentreClusterGap Rule30CentreMerger

def Good (P t:Nat)(z:Int):Prop := Follows seed (t,z) P

def FirstBad (P t:Nat)(q:Int):Prop :=
  cell t q=true ∧ ¬Good P t q ∧ ∀z:Int,z<q→cell t z=true→Good P t z

theorem first_unique {P t:Nat}{q r:Int}(Q:FirstBad P t q)(R:FirstBad P t r):q=r:=by
  by_cases h:q<r
  · exact False.elim (Q.2.1 (R.2.2 q h Q.1))
  · by_cases h':r<q
    · exact False.elim (R.2.1 (Q.2.2 r h' R.1))
    · omega

theorem good_west {P t:Nat}{q r:Int}(pos:0<P)(Q:cell t q=true)(R:cell t r=true)(le:q≤r)(G:Good P t r):Good P t q:=by
  exact follows_west (x:=seed) Rule30StrikePeriods.seed_left (by decide) pos
    (by simpa [Black,evol_seed] using Q) (by simpa [Black,evol_seed] using R) le G

theorem bad_east {P t:Nat}{q r:Int}(pos:0<P)(Q:cell t q=true)(R:cell t r=true)(le:q≤r)(B:¬Good P t q):¬Good P t r:=
  fun G=>B (good_west pos Q R le G)

theorem good_next {P t:Nat}{q:Int}(pos:0<P)(Q:cell t q=true):
    Good P t q ↔ ∀z:Int,z≤q→cell (t+1) z=true→Good P (t+1) z:=by
  simpa only [Good,Black,evol_seed] using
    (follows_iff_next_row (x:=seed) Rule30StrikePeriods.seed_left (by decide) pos (t:=t) (z:=q) (by simpa [Black,evol_seed] using Q))

theorem frontier_step {P t:Nat}{q r:Int}(pos:0<P)(Q:FirstBad P t q)(R:FirstBad P (t+1) r):
    r≤q ∧ ∀z:Int,r≤z→z<q→cell t z=false:=by
  have le:r≤q:=by
    apply Classical.byContradiction; intro h
    apply Q.2.1
    exact (good_next pos Q.1).2 (fun z hz B=>R.2.2 z (by omega) B)
  refine ⟨le,?_⟩
  intro z l u
  cases E:cell t z with
  |false=>rfl
  |true=>
    have G:=Q.2.2 z u E
    exact False.elim (R.2.1 ((good_next pos E).1 G r l R.1))

theorem first_left_white {P t:Nat}{r:Int}(R:FirstBad P t r):cell t (r-1)=false:=by
  cases E:cell t (r-1) with
  |false=>rfl
  |true=>
    have G:=R.2.2 _ (by omega) E
    have L:Linked (Black seed) (t,r-1) (t,r):=
      (Linked.refl (by simpa [Black,evol_seed] using E)).step (by unfold Touch;simp) (by simpa [Black,evol_seed] using R.1)
    exact False.elim (R.2.1 ((linked_follows L P).1 G))

-- A physical first-bad frontier may retreat by more than two
-- sites in one tick only by creating a new horizontal run.
def NewbornRun (t:Nat)(r:Int):Prop :=
  cell t (r-2)=true ∧ cell t (r-1)=true ∧ cell t r=false ∧
  cell t (r+1)=false ∧ cell t (r+2)=false

theorem long_jump_iff {P t:Nat}{q r:Int}(pos:0<P)(Q:FirstBad P t q)(R:FirstBad P (t+1) r):
    r+3≤q ↔ NewbornRun t r:=by
  have ⟨le,W⟩:=frontier_step pos Q R
  constructor
  · intro H
    have A:=W r (by omega) (by omega)
    have B:=W (r+1) (by omega) (by omega)
    have C:=W (r+2) (by omega) (by omega)
    have F:=cell_left t r
    rw [R.1,A,B] at F
    have L:cell t (r-1)=true:=by simpa [rule] using F
    have G:=cell_left t (r-1)
    rw [show r-1+1=r by omega,first_left_white R,L,A] at G
    have LL:cell t (r-2)=true:=by simpa [show r-1-1=r-2 by omega,rule] using G
    exact ⟨LL,L,A,B,C⟩
  · intro H
    rcases H with ⟨_,_,A,B,C⟩
    apply Classical.byContradiction; intro N
    have E:q=r∨q=r+1∨q=r+2:=by omega
    rcases E with E|E|E <;> rw [E] at Q <;> exact Bool.noConfusion (Q.1.symm.trans (by assumption))

/-- Exact two-cell retreat: the first bad outlet moves to a
-- previous white site two cells west of its predecessor. -/
theorem two_jump_iff {P t:Nat}{q r:Int}(pos:0<P)(Q:FirstBad P t q)(R:FirstBad P (t+1) r):
    q=r+2 ↔ cell t (r-2)=true ∧ cell t (r-1)=true ∧ cell t r=false ∧
      cell t (r+1)=false ∧ cell t (r+2)=true:=by
  obtain ⟨le,W⟩:=frontier_step pos Q R
  constructor
  · intro E
    have A:=W r (by omega) (by omega)
    have B:=W (r+1) (by omega) (by omega)
    have F:=cell_left t r
    rw [R.1,A,B] at F
    have L:cell t (r-1)=true:=by simpa [rule] using F
    have G:=cell_left t (r-1)
    rw [show r-1+1=r by omega,first_left_white R,L,A] at G
    have LL:cell t (r-2)=true:=by simpa [show r-1-1=r-2 by omega,rule] using G
    exact ⟨LL,L,A,B,by rw [←E]; exact Q.1⟩
  · rintro ⟨_,_,A,B,C⟩
    apply Classical.byContradiction; intro N
    by_cases H:r+2<q
    · have E:=W (r+2) (by omega) H
      rw [C] at E;contradiction
    · have E:q=r∨q=r+1:=by omega
      rcases E with E|E <;> rw [E] at Q <;> exact Bool.noConfusion (Q.1.symm.trans (by assumption))


/-- A new first failure farther than two cells west is a completely
isolated newborn in the new cap: above and both sides are white. -/
theorem long_jump_isolated {P t:Nat}{q r:Int}(pos:0<P)(Q:FirstBad P t q)(R:FirstBad P (t+1) r)(H:r+3≤q):
    cell t r=false ∧ cell (t+1) (r-1)=false ∧ cell (t+1) (r+1)=false:=by
  obtain ⟨_,_,A,B,C⟩:=(long_jump_iff pos Q R).1 H
  have E:cell (t+1) (r+1)=rule (cell t r) (cell t (r+1)) (cell t (r+2)):=by
    have F:cell (t+1) (r+1)=rule (cell t (r+1-1)) (cell t (r+1)) (cell t (r+1+1)):=rfl
    rwa [show r+1-1=r by omega,show r+1+1=r+2 by omega] at F
  rw [A,B,C] at E
  exact ⟨A,first_left_white R,by simpa [rule] using E⟩

/-- Black side-connectivity in the cap cannot leave an isolated
newborn. This is a geometric statement, not an enumeration. -/
theorem isolated_cap_singleton {t:Nat}{r:Int}(A:cell t r=false)
    (L:cell (t+1) (r-1)=false)(R:cell (t+1) (r+1)=false):
    ∀{p:Cell},Linked (Cap (t+1)) (t+1,r) p→p=(t+1,r):=by
  intro p H
  induction H with
  |refl B=>rfl
  |@step q p H E B ih=>
    subst q
    rcases p with ⟨u,z⟩
    unfold Touch at E
    simp only at E
    rcases E with ⟨U,Ez|Ez⟩|⟨Ez,U|U⟩
    · have X:cell u z=true:=by simpa [Black,evol_seed] using B.1
      rw [←U,Ez] at X
      rw [R] at X;contradiction
    · have X:cell u z=true:=by simpa [Black,evol_seed] using B.1
      rw [←U,show z=r-1 by omega,L] at X;contradiction
    · have Z:=B.2
      simp only at Z;omega
    · have X:cell u z=true:=by simpa [Black,evol_seed] using B.1
      rw [←Ez,show u=t by omega,A] at X;contradiction

/-- Exact cap continuation criterion for the first-failure
frontier. Large jumps necessarily replace the capped component. -/
theorem frontier_link_iff {P t:Nat}{q r:Int}(pos:0<P)(Q:FirstBad P t q)(R:FirstBad P (t+1) r):
    Linked (Cap (t+1)) (t,q) (t+1,r) ↔ q≤r+2:=by
  obtain ⟨le,W⟩:=frontier_step pos Q R
  constructor
  · intro H
    apply Int.le_of_not_gt
    intro N
    obtain ⟨A,L,Rw⟩:=long_jump_isolated pos Q R (by omega)
    have E:=isolated_cap_singleton A L Rw H.symm
    have E1:=congrArg Prod.fst E
    simp only at E1;omega
  · intro H
    have E:q=r∨q=r+1∨q=r+2:=by omega
    have down:cell (t+1) q=true:=by
      have F:=below_black (x:=seed) (t:=t) (z:=q) (by simpa [Black,evol_seed] using Q.1)
      rw [evol_seed,evol_seed,first_left_white Q] at F
      exact F
    have V:Linked (Cap (t+1)) (t,q) (t+1,q):=
      (Linked.refl (cap_black Q.1 (by omega))).step (by unfold Touch;simp) (cap_black down (by omega))
    apply V.trans
    apply ((same_row_link_iff_solid le R.1 down).2 ?_).symm
    intro z hz hq
    by_cases e:z=r
    · rw [e];exact R.1
    by_cases e':z=q
    · rw [e'];exact down
    have Z:z=r+1:=by omega
    have Q2:q=r+2:=by omega
    have A:=W r (by omega) (by omega)
    have B:=W (r+1) (by omega) (by omega)
    rw [Z]
    change rule (cell t (r+1-1)) (cell t (r+1)) (cell t (r+1+1))=true
    rw [show r+1-1=r by omega,show r+1+1=q by omega,A,B,Q.1]
    rfl



/-- A strike-period cutoff between two consecutive black centre
visits has an EXACT physical frontier crossing: +1 to -1. -/
theorem centre_crossing {T a P:Nat}(alt:Alt T)(late:T≤a)(W:cell a 0=false)(pos:0<P)
    (G:Good P (a+1) 0)(B:¬Good P (a+3) 0):
    FirstBad P (a+2) 1 ∧ FirstBad P (a+3) (-1):=by
  have B1:cell (a+1) 0=true:=(clock alt a late W 0).2
  have W2:cell (a+2) 0=false:=(clock alt a late W 1).1
  have B3:cell (a+3) 0=true:=(clock alt a late W 1).2
  have W4:cell (a+4) 0=false:=(clock alt a late W 2).1
  have L:¬Linked (Cap (a+3)) (a+1,0) (a+3,0):=fun H=>B ((linked_follows (cap_forget H) P).1 G)
  obtain ⟨A5,A4,A3,A2,A1,_,R1,R2,R3⟩:=(cap_separation_iff a W B1 W2 B3 W4).1 L
  have V (t:Nat)(z:Int):cell (t+1) z=rule (cell t (z-1)) (cell t z) (cell t (z+1)):=rfl
  have P2:cell (a+1) (-2)=true:=by rw [V];simp [A3,A2,A1,rule]
  have P1:cell (a+1) (-1)=true:=by rw [V];simp [A2,A1,W,rule]
  have P3:cell (a+1) (-3)=false:=by rw [V];simp [A4,A3,A2,rule]
  have Pr1:cell (a+1) 1=false:=by rw [V];simp [W,R1,R2,rule]
  have Pr2:cell (a+1) 2=false:=by rw [V];simp [R1,R2,R3,rule]
  have Q2:cell (a+2) (-2)=true:=by rw [show a+2=a+1+1 by omega,V];simp [P3,P2,P1,rule]
  have Qr1:cell (a+2) 1=true:=by rw [show a+2=a+1+1 by omega,V];simp [B1,Pr1,Pr2,rule]
  have Ur1:cell (a+3) 1=true:=by
    have E:=below_black (x:=seed) (t:=a+2) (z:=1) (by simpa [Black,evol_seed] using Qr1)
    rw [evol_seed,evol_seed,show (1:Int)-1=0 by decide,W2] at E
    simpa [Nat.add_assoc] using E
  have K:Linked (Black seed) (a+2,1) (a+3,0):=
    ((Linked.refl (by simpa [Black,evol_seed] using Qr1)).step
      (r:=(a+3,1)) (by unfold Touch;simp <;> omega) (by simpa [Black,evol_seed] using Ur1)).step
      (by unfold Touch;simp) (by simpa [Black,evol_seed] using B3)
  have U1:cell (a+3) (-1)=true:=bl B3 (by simpa [Nat.add_assoc] using W4)
  have Gnext:∀z:Int,z≤0→cell (a+2) z=true→Good P (a+2) z:=by
    simpa [Nat.add_assoc] using (good_next pos B1).1 G
  have Gwest:=Gnext (-2) (by decide) Q2
  have Gwestnext:∀z:Int,z≤ -2→cell (a+3) z=true→Good P (a+3) z:=by
    simpa [Nat.add_assoc] using (good_next pos Q2).1 Gwest
  refine ⟨⟨Qr1,fun H=>B ((linked_follows K P).1 H),fun z hz h=>Gnext z (by omega) h⟩,⟨U1,?_,fun z hz h=>Gwestnext z (by omega) h⟩⟩
  intro H
  have K:Linked (Black seed) (a+3,-1) (a+3,0):=
    (Linked.refl (by simpa [Black,evol_seed] using U1)).step (by unfold Touch;simp) (by simpa [Black,evol_seed] using B3)
  exact B ((linked_follows K P).1 H)

/-- The first bad outlet is born at the actual right edge, not at
an arbitrary row or artificial boundary. -/
theorem edge_entry {P E:Nat}(pos:0<P)(cut:∀t,Follows seed (t,t) P↔t<E):FirstBad P E E:=by
  have edge (t:Nat):cell t t=true:=by simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero t
  refine ⟨edge E,fun H=>Nat.lt_irrefl _ ((cut E).1 H),?_⟩
  intro z hz B
  cases E with
  |zero=>rw [Rule30Jen.cell_eq_false_of_lt 0 z (by omega)] at B;contradiction
  |succ e=>
    have G:Good P e e:=(cut e).2 (by omega)
    exact (good_next pos (edge e)).1 G z (by omega) B

-- Recover the first bad cell from any bad black cell using only
-- finite left support; no search bound is imposed on the theorem.
theorem first_exists_of_bad {P t:Nat}{q:Int}(B:cell t q=true)(N:¬Good P t q):∃r≤q,FirstBad P t r:=by
  have go:∀k:Nat,∀z:Int,z-(k:Int)< -(t:Int)→cell t z=true→¬Good P t z→∃r≤z,FirstBad P t r:=by
    intro k
    induction k using Nat.strongRecOn with
    |ind k ih=>
      intro z low C D
      by_cases E:∃u:Int,u<z ∧ cell t u=true ∧ ¬Good P t u
      · obtain ⟨u,U,V,F⟩:=E
        let j:Nat:=(u+t+1).toNat
        have Z:-(t:Int)≤u:=by
          apply Int.le_of_not_gt;intro bad
          rw [Rule30Jen.cell_eq_false_of_lt t u bad] at V;contradiction
        have J:j<k:=by dsimp [j];omega
        obtain ⟨r,R,S⟩:=ih j J u (by dsimp [j];omega) V F
        exact ⟨r,by omega,S⟩
      · exact ⟨z,by omega,C,D,fun u hu V=>Classical.byContradiction (fun F=>E ⟨u,hu,V,F⟩)⟩
  exact go (q+t+1).toNat q (by omega) B N

theorem frontier_exists_at {P E t:Nat}(_pos:0<P)(cut:∀u,Follows seed (u,u) P↔u<E)(late:E≤t):∃q,FirstBad P t q:=by
  have edge:cell t t=true:=by simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero t
  obtain ⟨q,_,Q⟩:=first_exists_of_bad edge (fun H=>Nat.not_lt_of_ge late ((cut t).1 H))
  exact ⟨q,Q⟩


/-- The finite physical trajectory has an exact most recent birth:
either every step continued the original capped component, or the
last jump of length >=3 created an isolated newborn in its own cap,
and all later steps continued that new component. -/
theorem frontier_genealogy {P E:Nat}(pos:0<P)(f:Nat→Int)(F:∀n,FirstBad P (E+n) (f n)):
    ∀n, (∀i<n,f i≤f (i+1)+2) ∧ Linked (Cap (E+n)) (E,f 0) (E+n,f n) ∨
    ∃i<n, f (i+1)+3≤f i ∧ (∀j,i<j→j<n→f j≤f (j+1)+2) ∧
      NewbornRun (E+i) (f (i+1)) ∧
      Linked (Cap (E+n)) (E+i+1,f (i+1)) (E+n,f n) :=by
  intro n
  induction n with
  |zero=>left;exact ⟨fun i h=>False.elim (Nat.not_lt_zero i h),by simpa using Linked.refl (cap_black (F 0).1 (T:=E) (by omega))⟩
  |succ n ih=>
    have Q:=F n
    have R:FirstBad P (E+n+1) (f (n+1)):=by simpa [Nat.add_assoc] using F (n+1)
    by_cases J:f n≤f (n+1)+2
    · have step:Linked (Cap (E+(n+1))) (E+n,f n) (E+(n+1),f (n+1)):=by
        simpa [Nat.add_assoc] using (frontier_link_iff pos Q R).2 J
      rcases ih with ⟨A,B⟩|⟨i,I,J',N,C,K⟩
      · left;refine ⟨?_,(cap_mono (by omega) B).trans step⟩
        intro j h
        by_cases H:j=n
        · simpa [H] using J
        · exact A j (by omega)
      · right;refine ⟨i,by omega,J',?_,C,(cap_mono (by omega) K).trans step⟩
        intro j lo hi
        by_cases H:j=n
        · simpa [H] using J
        · exact N j lo (by omega)
    · right;refine ⟨n,by omega,by omega,fun j lo hi=>by omega,(long_jump_iff pos Q R).1 (by omega),?_⟩
      have B:Cap (E+(n+1)) (E+(n+1),f (n+1)):=cap_black (F (n+1)).1 (by omega)
      simpa [Nat.add_assoc] using Linked.refl B

theorem frontier_mono {P E:Nat}(pos:0<P)(f:Nat→Int)(F:∀n,FirstBad P (E+n) (f n)):
    ∀i j,i≤j→f j≤f i:=by
  intro i j h
  obtain ⟨d,rfl⟩:∃d,j=i+d:=⟨j-i,by omega⟩
  induction d with
  |zero=>simp
  |succ d ih=>
    have R:FirstBad P (E+(i+d)+1) (f (i+d+1)):=by simpa [Nat.add_assoc] using F (i+d+1)
    have S: f (i+d+1)≤f (i+d):=(frontier_step pos (F (i+d)) R).1
    exact Int.le_trans (by simpa [Nat.add_assoc] using S) (ih (by omega))

/-- Without a replacement born in the interior, the frontier can
retreat by at most two per row. The excess over this bound is not
just an unmodelled timing discrepancy: it certifies a real birth. -/
theorem no_birth_retreat {P E:Nat}(pos:0<P)(f:Nat→Int)(F:∀n,FirstBad P (E+n) (f n)):
    ∀n,(∀i<n,¬NewbornRun (E+i) (f (i+1)))→f 0≤f n+2*(n:Int):=by
  intro n
  induction n with
  |zero=>simp
  |succ n ih=>
    intro H
    have R:FirstBad P (E+n+1) (f (n+1)):=by simpa [Nat.add_assoc] using F (n+1)
    have L:f n≤f (n+1)+2:=by
      apply Int.le_of_not_gt;intro G
      exact H n (by omega) ((long_jump_iff pos (F n) R).1 (by omega))
    have A:=ih (fun i hi=>H i (by omega))
    omega

/-- A centre period split therefore has one of two concrete origins
on the first-bad frontier: the first failing edge or a latest
horizontal birth to the east of the centre. If the crossing is too
early relative to the edge cutoff, the latter is compulsory. -/
theorem centre_origin {T a P E:Nat}(alt:Alt T)(late:T≤a)(W:cell a 0=false)(pos:0<P)
    (cut:∀t,Follows seed (t,t) P↔t<E)(G:Good P (a+1) 0)(B:¬Good P (a+3) 0):
    E≤a+2 ∧
    ((Linked (Cap (a+3)) (E,E) (a+3,0) ∧ (E:Int)≤1+2*((a+2-E:Nat):Int)) ∨
      ∃u r,E≤u ∧ u<a+2 ∧ 1≤r ∧ NewbornRun u r ∧
        Linked (Cap (a+3)) (u+1,r) (a+3,0)):=by
  obtain ⟨Q,R⟩:=centre_crossing alt late W pos G B
  have edge:cell (a+2) ((a+2:Nat):Int)=true:=by simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero (a+2)
  have badEdge:¬Good P (a+2) ((a+2:Nat):Int):=bad_east pos Q.1 edge (by omega) Q.2.1
  have le:E≤a+2:=by
    apply Nat.le_of_not_gt;intro H
    exact badEdge ((cut (a+2)).2 H)
  let f:Nat→Int:=fun n=>Classical.choose (frontier_exists_at pos cut (t:=E+n) (by omega))
  have F:∀n,FirstBad P (E+n) (f n):=fun n=>Classical.choose_spec (frontier_exists_at pos cut (t:=E+n) (by omega))
  have f0:f 0=E:=first_unique (by simpa using F 0) (edge_entry pos cut)
  let n:=a+2-E
  have en:E+n=a+2:=by dsimp [n];omega
  have fn:f n=1:=first_unique (by simpa [en] using F n) Q
  have B3:cell (a+3) 0=true:=(clock alt a late W 1).2
  have bridge:Linked (Cap (a+3)) (a+2,1) (a+3,(-1:Int)):=by
    have H:FirstBad P (a+2+1) (-1):=by simpa [Nat.add_assoc] using R
    simpa [Nat.add_assoc] using (frontier_link_iff pos Q H).2 (by decide)
  have endLink:Linked (Cap (a+3)) (a+2,1) (a+3,0):=
    bridge.step (by unfold Touch;simp) (cap_black B3 (by omega))
  refine ⟨le,?_⟩
  rcases frontier_genealogy pos f F n with ⟨A,H⟩|⟨i,I,J,_,N,K⟩
  · left
    have HH:Linked (Cap (a+2)) (E,E) (a+2,1):=by simpa [f0,en,fn] using H
    refine ⟨(cap_mono (B:=a+3) (by omega) HH).trans endLink,?_⟩
    have S:=no_birth_retreat pos f F n (fun i hi bad=>by
      have R':FirstBad P (E+i+1) (f (i+1)):=by simpa [Nat.add_assoc] using F (i+1)
      have J: f (i+1)+3≤f i:=(long_jump_iff pos (F i) R').2 bad
      have := A i hi;omega)
    rw [f0,fn] at S
    exact S
  · right
    have u:E+i<a+2:=by omega
    have rr:1≤f (i+1):=by have Q:=frontier_mono pos f F (i+1) n (by omega);rw [fn] at Q;exact Q
    have KK:Linked (Cap (a+2)) (E+i+1,f (i+1)) (a+2,1):=by simpa [en,fn] using K
    exact ⟨E+i,f (i+1),by omega,u,rr,N,(cap_mono (B:=a+3) (by omega) KK).trans endLink⟩


/-- The five-cell birth condition in the same right-moving ray
orientation as the original Newton supports U_j. No left/right
reflection or freely chosen trace is used. -/
theorem newborn_rays {t:Nat}{r:Int}(h:r+2≤(t:Int)):
    NewbornRun t r ↔
    let j:Nat:=(t-r).toNat
    Rule30Diagonals.R (j+2) t=true ∧ Rule30Diagonals.R (j+1) t=true ∧
    Rule30Diagonals.R j t=false ∧ Rule30Diagonals.R (j-1) t=false ∧
    Rule30Diagonals.R (j-2) t=false:=by
  let j:Nat:=(t-r).toNat
  have J:(j:Int)=t-r:=by dsimp [j];omega
  change NewbornRun t r ↔ Rule30Diagonals.R (j+2) t=true ∧ Rule30Diagonals.R (j+1) t=true ∧
    Rule30Diagonals.R j t=false ∧ Rule30Diagonals.R (j-1) t=false ∧ Rule30Diagonals.R (j-2) t=false
  unfold Rule30Diagonals.R NewbornRun
  rw [show (t:Int)-((j+2:Nat):Int)=r-2 by omega,
      show (t:Int)-((j+1:Nat):Int)=r-1 by omega,
      show (t:Int)-(j:Int)=r by omega,
      show (t:Int)-((j-1:Nat):Int)=r+1 by omega,
      show (t:Int)-((j-2:Nat):Int)=r+2 by omega]

/-- The leap from the period frontier is charged to a true run
birth on five consecutive original rays. -/
theorem long_jump_rays {P t:Nat}{q r:Int}(pos:0<P)(Q:FirstBad P t q)(R:FirstBad P (t+1) r)(H:r+3≤q):
    let j:Nat:=(t-r).toNat
    2≤j ∧ Rule30Diagonals.R (j+2) t=true ∧ Rule30Diagonals.R (j+1) t=true ∧
    Rule30Diagonals.R j t=false ∧ Rule30Diagonals.R (j-1) t=false ∧ Rule30Diagonals.R (j-2) t=false:=by
  have le:q≤(t:Int):=by
    apply Int.le_of_not_gt;intro bad
    have X:=Rule30Diagonals.cell_eq_false_of_gt t q bad
    rw [Q.1] at X;contradiction
  exact ⟨by omega,(newborn_rays (by omega)).1 ((long_jump_iff pos Q R).1 H)⟩

/-- A quick crossing cannot be accounted for by the original
edge alone along the cutoff frontier; it requires a genuine
interior birth connected to the first failing centre visit. -/
theorem forced_birth_of_quick_crossing {T a P E:Nat}(alt:Alt T)(late:T≤a)(W:cell a 0=false)(pos:0<P)
    (cut:∀t,Follows seed (t,t) P↔t<E)(G:Good P (a+1) 0)(B:¬Good P (a+3) 0)
    (quick:2*a+5<3*E):
    ∃u r,E≤u ∧ u<a+2 ∧ 1≤r ∧ NewbornRun u r ∧ Linked (Cap (a+3)) (u+1,r) (a+3,0):=by
  obtain ⟨le,H⟩:=centre_origin alt late W pos cut G B
  rcases H with ⟨_,N⟩|N
  · omega
  · exact N

end Ruliology.CellularAutomata.Rule30PeriodBoundary
