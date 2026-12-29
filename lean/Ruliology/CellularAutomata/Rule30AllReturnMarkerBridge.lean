module

public import Ruliology.CellularAutomata.Rule30EastMarkerReturns
public import Ruliology.CellularAutomata.Rule30DyadicBandCrossing

/-!
# Decoding eastern markers from all four kick gaps

Under eventual centre alternation, `all_gap_facts` relates the 4, 6, 8
and 10 tick gaps between kicks to `Rule30MarkerDecoder.marker`.
`full_marker_decoder` reconstructs the marker from centre charges after
a black marker. `dyadic_lag_both_phases` forces charge disagreement in
each phase without a marker hypothesis. These constraints leave
alternation open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AllReturnMarkerBridge
open Rule30Jen (cell rule)
open Rule30MarkerDecoder
open Rule30EastMarkerReturns (phase alt_phase alt_center_period phase_period actual_first_return least_hit_before)
open Rule30DyadicBandCrossing (centreCharge centreCharge_read)

/-- At a kick the centre is white and its eastern neighbour is black. -/
def Kick (t : Nat) : Prop := cell t 0 = false ∧ cell t 1 = true

theorem marker_cells {t : Nat} (H : marker t = true) :
    cell t 1=false ∧ cell t 2=false ∧ cell t 3=true := by
  simpa [marker, mark, Bool.and_eq_true, and_assoc] using H

theorem marker_local {t : Nat} (H : marker t = true)
    (alt : ∀ s≥t, cell (s+1) 0 = !cell s 0) :
    cell (t+1) 1=cell t 0 ∧ cell (t+2) 1=cell t 0 ∧
    cell (t+3) 1= !cell t 0 ∧
    (cell t 0=false → cell (t+4) 1=false) := by
  obtain ⟨x,y,z⟩:=marker_cells H
  have C1:=alt t (by omega)
  have C2:=alt (t+1) (by omega)
  have C3:=alt (t+2) (by omega)
  have X1 : cell (t+1) 1=cell t 0 := by
    change rule (cell t 0) (cell t 1) (cell t 2)=cell t 0
    rw [x,y]; cases cell t 0 <;> rfl
  have Y1 : cell (t+1) 2=true := by
    change rule (cell t 1) (cell t 2) (cell t 3)=true
    rw [x,y,z];rfl
  have X2 : cell (t+2) 1=cell t 0 := by
    change rule (cell (t+1) 0) (cell (t+1) 1) (cell (t+1) 2)=cell t 0
    rw [C1,X1,Y1]; cases cell t 0 <;> rfl
  have Y2 : cell (t+2) 2= !cell t 0 := by
    change rule (cell (t+1) 1) (cell (t+1) 2) (cell (t+1) 3)= !cell t 0
    rw [X1,Y1]; cases cell t 0 <;> cases cell (t+1) 3 <;> rfl
  have X3 : cell (t+3) 1= !cell t 0 := by
    change rule (cell (t+2) 0) (cell (t+2) 1) (cell (t+2) 2)= !cell t 0
    rw [C2,C1,X2,Y2]; cases cell t 0 <;> rfl
  refine ⟨X1,X2,X3,fun W=>?_⟩
  change rule (cell (t+3) 0) (cell (t+3) 1) (cell (t+3) 2)=false
  rw [C3,C2,C1,X3,W]; cases cell (t+3) 2 <;> rfl

theorem white_charge {T t:Nat} (alt:∀s≥T,cell (s+1) 0= !cell s 0)
    (ht:T≤t) (W:cell t 0=false) : centreCharge t=cell (t+2) 1 := by
  rw [centreCharge_read]
  exact Rule30EastMarkerReturns.white_charge_read ht alt W

/-- The state before a first return of the marker, driven by alternating centre. -/
def freeState (p:Bool) (n:Nat):State :=
  run false false (phase p) (fun j=>decide (j=0)) n

theorem read_before (a d n:Nat) (hn:n<d)
    (alt:∀s≥a,cell (s+1) 0= !cell s 0)
    (A:marker a=true) (no:∀j,0<j→j<d→marker (a+j)=false):
    cell (a+n) 1=output (freeState (cell a 0) n) := by
  have E:run (cell a 1) (cell a 2) (fun i=>cell (a+i) 0)
      (fun i=>marker (a+i)) n=freeState (cell a 0) n:=by
    induction n with
    | zero =>
      simp [freeState,run,A,start]
    | succ n ih =>
      rw [run,ih (by omega),alt_phase a alt n,no (n+1) (by omega) hn]
      simp [freeState,run]
  have F:=marker_decode (fun i=>cell (a+i) 0) (fun i=>cell (a+i) 1)
    (fun i=>cell (a+i) 2) (fun i=>cell (a+i) 3) (fun i=>cell (a+i) 4)
    (fun _=>rfl) (fun _=>rfl) (fun _=>rfl) n
  exact F.symm.trans (congrArg output E)

/-- The first marker after time `a` occurs `d` ticks later. -/
def First (a d:Nat):Prop:=marker a=true ∧ marker (a+d)=true ∧ 0<d ∧
  ∀j,0<j→j<d→marker (a+j)=false

theorem first_exists {T a:Nat} (_ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (A:marker a=true):
    ∃d,First a d:=by
  obtain ⟨v,hv,V,_⟩:=Rule30EastMarkerReturns.white_marker_cofinal alt (a+1)
  have H:marker (a+(v-a))=true:=by rwa [show a+(v-a)=v by omega]
  obtain ⟨d,hpos,_,H1,H2⟩:=least_hit_before a (v-a) (by omega) H
  exact ⟨d,A,H1,hpos,H2⟩

theorem read_first {T a d n:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (F:First a d) (hn:n<d):
    cell (a+n) 1=output (freeState (cell a 0) n):=
  read_before a d n hn (fun s hs=>alt s (by omega)) F.1 F.2.2.2

theorem phase_first {T a d:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (F:First a d):
    Rule30EastMarkerReturns.Valid (cell a 0) d :=
  actual_first_return a d F.2.2.1 (fun s hs=>alt s (by omega)) F.1 F.2.1 F.2.2.2

theorem white_first_six {T a:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (A:marker a=true)
    (W:cell a 0=false):Kick (a+6) := by
  obtain ⟨d,F⟩:=first_exists ha alt A
  have V:=phase_first ha alt F
  rw [W] at V
  change d=5 ∨ d=9 ∨ (8≤d ∧ d%4=0) at V
  have P:cell (a+6) 0=false:=by
    rw [alt_phase a (fun s hs=>alt s (by omega)),W];rfl
  refine ⟨P,?_⟩
  by_cases D:d=5
  · subst d
    have B:cell (a+5) 0=true:=by
      rw [alt_phase a (fun s hs=>alt s (by omega)),W];rfl
    have H:=(marker_local F.2.1 (fun s hs=>alt s (by omega))).1
    rw [B] at H
    exact H
  · have R:=read_first ha alt F (n:=6) (by omega)
    rw [W] at R
    exact R

/-- The eastern marker occurs on a black centre tick. -/
def BlackMarker (a:Nat):Prop:=marker a=true ∧ cell a 0=true

theorem black_kick {T a:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (A:BlackMarker a):Kick (a+1):=by
  refine ⟨?_,?_⟩
  · rw [alt a ha,A.2];rfl
  · have R:=(marker_local A.1 (fun s hs=>alt s (by omega))).1
    rw [A.2] at R;exact R

theorem free_succ (p:Bool) (n:Nat):
    freeState p (n+1)=advance (freeState p n) (phase p n) false := by
  simp [freeState,run]

theorem free_period_white (n:Nat) (hn:4≤n):
    freeState false (n+4)=freeState false n:=by
  obtain ⟨k,E⟩:∃k,n=4+k:=⟨n-4,by omega⟩
  subst n
  clear hn
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [show 4+(k+1)+4=4+k+4+1 by omega,free_succ,ih,phase_period,
      show 4+(k+1)=4+k+1 by omega,free_succ]

theorem free_period_black (n:Nat) (hn:5≤n):
    freeState true (n+4)=freeState true n:=by
  obtain ⟨k,E⟩:∃k,n=5+k:=⟨n-5,by omega⟩
  subst n
  clear hn
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [show 5+(k+1)+4=5+k+4+1 by omega,free_succ,ih,phase_period,
      show 5+(k+1)=5+k+1 by omega,free_succ]

def OffsetKick (p:Bool) (n:Nat):Prop:=
  if p then n=1∨(7≤n∧n%4=3) else 6≤n∧n%4=2

instance (p:Bool) (n:Nat):Decidable (OffsetKick p n):=by unfold OffsetKick;infer_instance

theorem free_kick (p:Bool) (n:Nat):
    (phase p n=false∧output (freeState p n)=true) ↔ OffsetKick p n:=by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases H: n<9
    · have C:n=0∨n=1∨n=2∨n=3∨n=4∨n=5∨n=6∨n=7∨n=8:=by omega
      rcases C with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases p <;> decide
    · have E:n=n-4+4:=by omega
      have Q:phase p n=phase p (n-4):=(congrArg (phase p) E).trans (phase_period p _)
      have S:freeState p n=freeState p (n-4):=by
        apply (congrArg (freeState p) E).trans
        cases p
        · exact free_period_white _ (by omega)
        · exact free_period_black _ (by omega)
      rw [Q,S,ih (n-4) (by omega)]
      cases p <;> unfold OffsetKick <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> omega

theorem kick_inside {T a d n:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (F:First a d) (hn:n<d):
    Kick (a+n)↔OffsetKick (cell a 0) n:=by
  unfold Kick
  rw [alt_phase a (fun s hs=>alt s (by omega)),read_first ha alt F hn]
  exact free_kick _ _

theorem marker_not_kick {a:Nat} (A:marker a=true):¬Kick a:=by
  intro K
  unfold Kick at K
  rw [(marker_cells A).1] at K
  exact Bool.noConfusion K.2

def firstKickOffset (p:Bool):Nat:=if p then 1 else 6

theorem first_kick {T a:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (A:marker a=true):
    Kick (a+firstKickOffset (cell a 0)) ∧
    ∀j,j<firstKickOffset (cell a 0)→¬Kick (a+j):=by
  cases P:cell a 0
  · change Kick (a+6) ∧ ∀j,j<6→¬Kick (a+j)
    refine ⟨white_first_six ha alt A P,?_⟩
    intro j hj K
    have H:=marker_local A (fun s hs=>alt s (by omega))
    have R:j=0∨j=1∨j=2∨j=3∨j=4∨j=5:=by omega
    rcases R with rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Kick at K
    · exact marker_not_kick A K
    · have C:cell (a+1) 0=true:=by rw [alt a ha,P];rfl
      rw [C] at K;exact Bool.noConfusion K.1
    · rw [H.2.1,P] at K;exact Bool.noConfusion K.2
    · have C:cell (a+3) 0=true:=by rw [alt_phase a (fun s hs=>alt s (by omega)),P];rfl
      rw [C] at K;exact Bool.noConfusion K.1
    · rw [H.2.2.2 P] at K;exact Bool.noConfusion K.2
    · have C:cell (a+5) 0=true:=by rw [alt_phase a (fun s hs=>alt s (by omega)),P];rfl
      rw [C] at K;exact Bool.noConfusion K.1
  · change Kick (a+1) ∧ ∀j,j<1→¬Kick (a+j)
    refine ⟨black_kick ha alt ⟨A,P⟩,?_⟩
    intro j hj
    have E:j=0:=by omega
    simpa [E] using marker_not_kick A

def Gap (t g:Nat):Prop:=Kick t∧Kick (t+g)∧0<g∧
  ∀j,0<j→j<g→¬Kick (t+j)

/-- A next kick entirely inside one marker excursion. -/
theorem gap_inside {T a d n g:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (F:First a d)
    (hn:n<d) (hg:0<g) (hd:n+g<d)
    (A:OffsetKick (cell a 0) n) (B:OffsetKick (cell a 0) (n+g))
    (no:∀j,0<j→j<g→¬OffsetKick (cell a 0) (n+j)):
    Gap (a+n) g:=by
  refine ⟨(kick_inside ha alt F hn).mpr A,?_,hg,?_⟩
  · rw [Nat.add_assoc]
    exact (kick_inside ha alt F hd).mpr B
  · intro j hj hjg K
    apply no j hj hjg
    apply (kick_inside ha alt F (n:=n+j) (by omega)).mp
    rwa [←Nat.add_assoc]

/-- A next kick crossing the end of one marker excursion.
The first kick of the following excursion is already fixed. -/
theorem gap_across {T a d n:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (F:First a d)
    (hn:n<d) (A:OffsetKick (cell a 0) n)
    (no:∀m,n<m→m<d→¬OffsetKick (cell a 0) m):
    Gap (a+n) (d-n+firstKickOffset (cell (a+d) 0)):=by
  obtain ⟨K,N⟩:=first_kick (by omega : T≤a+d) alt F.2.1
  refine ⟨(kick_inside ha alt F hn).mpr A,?_,by omega,?_⟩
  · rwa [show a+n+(d-n+firstKickOffset (cell (a+d) 0))=a+d+firstKickOffset (cell (a+d) 0) by omega]
  · intro j hj hjg J
    by_cases L:n+j<d
    · apply no (n+j) (by omega) L
      apply (kick_inside ha alt F L).mp
      rwa [←Nat.add_assoc]
    · apply N (n+j-d) (by omega)
      rwa [show a+d+(n+j-d)=a+n+j by omega]

theorem marker_cover {T u:Nat} (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:marker u=true):
    ∀n,∃a d,u≤a∧a≤u+n∧u+n<a+d∧First a d:=by
  intro n
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih=>
    obtain ⟨d,F⟩:=first_exists hu alt U
    by_cases H:n<d
    · exact ⟨u,d,by omega,by omega,by omega,F⟩
    · have D:=F.2.2.1
      obtain ⟨a,e,h1,h2,h3,E⟩:=ih (n-d) (by omega)
        (u:=u+d) (by omega) F.2.1
      exact ⟨a,e,by omega,by omega,by omega,E⟩

def WhiteMarker (t:Nat):Prop:=marker t=true∧cell t 0=false

theorem black_before_offset {a d n:Nat} (F:First a d) (hn:n<d)
    (K:OffsetKick (cell a 0) n):
    BlackMarker (a+n-1)↔n=1:=by
  constructor
  · intro H
    by_cases E:n=1
    · exact E
    · have h:1<n:=by
        cases C:cell a 0 <;> simp [OffsetKick,C] at K <;> omega
      have M:=F.2.2.2 (n-1) (by omega) (by omega)
      rw [show a+(n-1)=a+n-1 by omega,H.1] at M;cases M
  · intro E
    subst n
    have B:cell a 0=true:=by
      cases C:cell a 0
      · simp [OffsetKick,C] at K
      · rfl
    simpa using (show BlackMarker a from ⟨F.1,B⟩)

/-- Allowed kick lengths and the positions of their accompanying markers. -/
def GapFacts (t g:Nat):Prop:=
  Gap t g ∧ (g=4∨g=6∨g=8∨g=10) ∧
  (BlackMarker (t-1)↔g=6∨g=10) ∧
  (g=8∨g=10→WhiteMarker (t+g-6))

/-- Each kick has an exact next gap determined by the marker-word
position. Proof uses the period-four decoder, including arbitrarily
long excursions, not a bounded-time return scan. -/
theorem from_offset {T a d n:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (F:First a d) (hn:n<d)
    (K:OffsetKick (cell a 0) n):
    ∃g,GapFacts (a+n) g:=by
  have V:=phase_first ha alt F
  have black:=black_before_offset F hn K
  have C:=alt_phase a (fun s hs=>alt s (by omega)) d
  cases P:cell a 0
  · rw [P] at V K
    change d=5∨d=9∨(8≤d∧d%4=0) at V
    change 6≤n∧n%4=2 at K
    have nb:n≠1:=by omega
    by_cases I:n+4<d
    · have G:=gap_inside ha alt F hn (g:=4) (by decide) I
        (by rw [P];exact K)
        (by rw [P];change 6≤n+4∧(n+4)%4=2;omega)
        (fun j hj h4 N=>by rw [P] at N;change 6≤n+j∧(n+j)%4=2 at N;omega)
      exact ⟨4,G,Or.inl rfl,by rw [black];omega,fun h=>by omega⟩
    · rcases V with h|h|h
      · omega
      · have N:n=6:=by omega
        subst d;subst n
        have B:cell (a+9) 0=true:=by rw [P] at C; exact C
        have G:=gap_across ha alt F hn (by rw [P];decide)
          (fun m lo hi N=>by rw [P] at N;change 6≤m∧m%4=2 at N;omega)
        rw [B] at G
        change Gap (a+6) 4 at G
        exact ⟨4,G,Or.inl rfl,by rw [black];omega,fun h=>by omega⟩
      · have E:d=n+2:=by omega
        have W:cell (a+d) 0=false:=by
          rw [P] at C;unfold phase at C
          rw [show d%2=0 by omega] at C
          exact C
        have G:=gap_across ha alt F hn (by rw [P];exact K)
          (fun m lo hi N=>by rw [P] at N;change 6≤m∧m%4=2 at N;omega)
        rw [W,show d-n=2 by omega] at G
        change Gap (a+n) 8 at G
        refine ⟨8,G,Or.inr (Or.inr (Or.inl rfl)),by rw [black];omega,fun _=>?_⟩
        rw [show a+n+8-6=a+d by omega]
        exact ⟨F.2.1,W⟩
  · rw [P] at V K
    change d=6∨(5≤d∧d%4=1) at V
    change n=1∨(7≤n∧n%4=3) at K
    rcases K with N|K
    · subst n
      rcases V with D|D
      · subst d
        have B:cell (a+6) 0=true:=by rw [P] at C;exact C
        have G:=gap_across ha alt F hn (by rw [P];decide)
          (fun m lo hi N=>by rw [P] at N;change m=1∨(7≤m∧m%4=3) at N;omega)
        rw [B] at G
        change Gap (a+1) 6 at G
        exact ⟨6,G,Or.inr (Or.inl rfl),by rw [black];omega,fun h=>by omega⟩
      · by_cases D5:d=5
        · subst d
          have W:cell (a+5) 0=false:=by rw [P] at C;exact C
          have G:=gap_across ha alt F hn (by rw [P];decide)
            (fun m lo hi N=>by rw [P] at N;change m=1∨(7≤m∧m%4=3) at N;omega)
          rw [W] at G
          change Gap (a+1) 10 at G
          refine ⟨10,G,Or.inr (Or.inr (Or.inr rfl)),by rw [black];omega,fun _=>?_⟩
          rw [show a+1+10-6=a+5 by omega]
          exact ⟨F.2.1,W⟩
        · have G:=gap_inside ha alt F hn (g:=6) (by decide) (by omega)
            (by rw [P];decide) (by rw [P];decide)
            (fun j hj hg N=>by rw [P] at N;change 1+j=1∨(7≤1+j∧(1+j)%4=3) at N;omega)
          exact ⟨6,G,Or.inr (Or.inl rfl),by rw [black];omega,fun h=>by omega⟩
    · by_cases I:n+4<d
      · have G:=gap_inside ha alt F hn (g:=4) (by decide) I
          (by rw [P];exact Or.inr K)
          (by rw [P];change n+4=1∨(7≤n+4∧(n+4)%4=3);omega)
          (fun j hj hg N=>by rw [P] at N;change n+j=1∨(7≤n+j∧(n+j)%4=3) at N;omega)
        exact ⟨4,G,Or.inl rfl,by rw [black];omega,fun h=>by omega⟩
      · have E:d=n+2:=by omega
        have W:cell (a+d) 0=false:=by
          rw [P] at C;unfold phase at C
          rw [show d%2=1 by omega] at C
          simp at C;exact C
        have G:=gap_across ha alt F hn (by rw [P];exact Or.inr K)
          (fun m lo hi N=>by rw [P] at N;change m=1∨(7≤m∧m%4=3) at N;omega)
        rw [W,show d-n=2 by omega] at G
        change Gap (a+n) 8 at G
        refine ⟨8,G,Or.inr (Or.inr (Or.inl rfl)),by rw [black];omega,fun _=>?_⟩
        rw [show a+n+8-6=a+d by omega]
        exact ⟨F.2.1,W⟩

theorem next_gap {T u t:Nat} (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:marker u=true)
    (ht:u≤t) (K:Kick t):∃g,GapFacts t g:=by
  obtain ⟨a,d,lo,L,R,F⟩:=marker_cover hu alt U (t-u)
  rw [show u+(t-u)=t by omega] at L R
  have F':OffsetKick (cell a 0) (t-a):=(kick_inside (by omega) alt F (by omega)).mp
    (by rwa [show a+(t-a)=t by omega])
  obtain ⟨g,G⟩:=from_offset (by omega) alt F (n:=t-a) (by omega) F'
  rw [show a+(t-a)=t by omega] at G
  exact ⟨g,G⟩

theorem gap_unique {t g h:Nat} (G:Gap t g) (H:Gap t h):g=h:=by
  by_cases L:g<h
  · exact False.elim (H.2.2.2 g G.2.2.1 L G.2.1)
  · by_cases R:h<g
    · exact False.elim (G.2.2.2 h H.2.2.1 R H.2.1)
    · omega

/-- After a marker on the alternating tail, every successive kick gap
has length 4, 6, 8 or 10 and satisfies the marker tests in `GapFacts`. -/
theorem all_gap_facts {T u t g:Nat} (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:marker u=true)
    (ht:u≤t) (G:Gap t g):GapFacts t g:=by
  obtain ⟨h,H⟩:=next_gap hu alt U ht G.1
  rwa [gap_unique H.1 G] at H

theorem black_marker_iff_long_gap {T u t:Nat} (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:marker u=true)
    (ht:u≤t):BlackMarker t↔Gap (t+1) 6∨Gap (t+1) 10:=by
  constructor
  · intro B
    obtain ⟨g,G⟩:=next_gap hu alt U (t:=t+1) (by omega) (black_kick (by omega) alt B)
    have H:=G.2.2.1.mp (by simpa using B)
    rcases H with E|E
    · exact Or.inl (E ▸ G.1)
    · exact Or.inr (E ▸ G.1)
  · intro G
    rcases G with G|G
    · have H:=all_gap_facts hu alt U (t:=t+1) (by omega) G
      exact H.2.2.1.mpr (Or.inl rfl)
    · have H:=all_gap_facts hu alt U (t:=t+1) (by omega) G
      exact H.2.2.1.mpr (Or.inr rfl)

theorem kick_cover {T u v:Nat} (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:marker u=true)
    (hv:u≤v) (V:Kick v):
    ∀n,∃a g,v≤a∧a≤v+n∧v+n<a+g∧GapFacts a g:=by
  intro n
  induction n using Nat.strongRecOn generalizing v with
  | ind n ih=>
    obtain ⟨g,G⟩:=next_gap hu alt U hv V
    by_cases H:n<g
    · exact ⟨v,g,by omega,by omega,by omega,G⟩
    · have pos:=G.1.2.2.1
      obtain ⟨a,d,h1,h2,h3,D⟩:=ih (n-g) (by omega)
        (v:=v+g) (by omega) G.1.2.1
      exact ⟨a,d,by omega,by omega,by omega,D⟩

/-- After an initial kick, every white marker is six ticks before the
end of an eight- or ten-tick gap, including the full mixed language. -/
theorem white_marker_iff_long_gap {T u v a:Nat} (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:marker u=true)
    (hv:u≤v) (V:Kick v) (ha:v≤a+2):
    WhiteMarker (a+6)↔Gap (a+4) 8∨Gap (a+2) 10:=by
  constructor
  · intro W
    obtain ⟨b,g,L,H,R,G⟩:=kick_cover hu alt U hv V (a+6-v)
    rw [show v+(a+6-v)=a+6 by omega] at H R
    have Hlt:b<a+6:=by
      by_cases E:b=a+6
      · have K:=G.1.1
        rw [E] at K
        exact False.elim (marker_not_kick W.1 K)
      · omega
    obtain ⟨K,N⟩:=first_kick (by omega : T≤a+6) alt W.1
    rw [W.2] at K N
    change Kick (a+6+6) at K
    have E:b+g=a+12:=by
      by_cases L:b+g<a+12
      · have Q:=N (b+g-(a+6)) (by change b+g-(a+6)<6;omega)
        rw [show a+6+(b+g-(a+6))=b+g by omega] at Q
        exact False.elim (Q G.1.2.1)
      · by_cases R':a+12<b+g
        · have Q:=G.1.2.2.2 (a+12-b) (by omega) (by omega)
          rw [show b+(a+12-b)=a+12 by omega] at Q
          exact False.elim (Q K)
        · omega
    rcases G.2.1 with h|h|h|h
    · omega
    · omega
    · have D:b=a+4:=by omega
      exact Or.inl (D ▸ h ▸ G.1)
    · have D:b=a+2:=by omega
      exact Or.inr (D ▸ h ▸ G.1)
  · intro H
    rcases H with H|H
    · have G:=all_gap_facts hu alt U (t:=a+4) (by omega) H
      have W:=G.2.2.2 (Or.inl rfl)
      rwa [show a+4+8-6=a+6 by omega] at W
    · have G:=all_gap_facts hu alt U (t:=a+2) (by omega) H
      have W:=G.2.2.2 (Or.inr rfl)
      rwa [show a+2+10-6=a+6 by omega] at W

open Rule30DyadicBandCrossing (centreCharge)

/-- A gap encoded by the charge on its white central phase. -/
def ChargeGap (a g:Nat):Prop:=
  centreCharge a=true∧centreCharge (a+g)=true∧0<g∧
  ∀j,0<j→j<g→j%2=0→centreCharge (a+j)=false

theorem charge_gap_iff {T a g:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0)
    (W:cell a 0=false) (even:g%2=0):
    Gap (a+2) g↔ChargeGap a g:=by
  have C (j:Nat):cell (a+j) 0=if j%2=0 then false else true:=by
    rw [alt_phase a (fun s hs=>alt s (by omega)),W]
    rfl
  have X (j:Nat) (he:j%2=0):Kick (a+2+j)↔centreCharge (a+j)=true:=by
    have Wj:cell (a+j) 0=false:=by rw [C,he];rfl
    have Wj2:cell (a+2+j) 0=false:=by
      rw [show a+2+j=a+(2+j) by omega,C,show (2+j)%2=0 by omega];rfl
    rw [white_charge alt (by omega) Wj]
    unfold Kick
    rw [Wj2,show a+2+j=a+j+2 by omega]
    simp
  have X0:=X 0 (by decide)
  simp only [Nat.add_zero] at X0
  have Xg:=X g even
  constructor
  · intro G
    refine ⟨X0.mp G.1,Xg.mp G.2.1,G.2.2.1,?_⟩
    intro j h1 h2 he
    cases Q:centreCharge (a+j)
    · rfl
    · exact False.elim (G.2.2.2 j h1 h2 ((X j he).mpr Q))
  · intro G
    refine ⟨X0.mpr G.1,Xg.mpr G.2.1,G.2.2.1,?_⟩
    intro j h1 h2 K
    by_cases E:j%2=0
    · have H:=(X j E).mp K
      rw [G.2.2.2 j h1 h2 E] at H
      cases H
    · have B:cell (a+2+j) 0=true:=by
        rw [show a+2+j=a+(2+j) by omega,C,ite_eq_right (show ¬(2+j)%2=0 by omega)]
      exact Bool.noConfusion (B.symm.trans K.1)

theorem marker_iff_charge_gaps {T u a:Nat} (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:BlackMarker u) (ha:u≤a):
    marker (a+6)=true ↔
      if cell a 0 then ChargeGap (a+5) 6∨ChargeGap (a+5) 10
      else ChargeGap (a+2) 8∨ChargeGap a 10 :=by
  have C:cell (a+6) 0=cell a 0:=by
    rw [alt_phase a (fun s hs=>alt s (by omega))];rfl
  cases P:cell a 0
  · have V:=black_kick hu alt U
    have H:=white_marker_iff_long_gap hu alt U.1 (v:=u+1) (by omega) V (a:=a) (by omega)
    unfold WhiteMarker at H
    rw [C,P] at H
    simp only [and_true] at H
    have W2:cell (a+2) 0=false:=(alt_center_period alt a (by omega)).trans P
    rw [charge_gap_iff (by omega : T≤a+2) alt W2 (g:=8) (by decide),
      charge_gap_iff (by omega : T≤a) alt P (g:=10) (by decide)] at H
    exact H
  · have H:=black_marker_iff_long_gap hu alt U.1 (t:=a+6) (by omega)
    unfold BlackMarker at H
    rw [C,P] at H
    simp only [and_true] at H
    have W5:cell (a+5) 0=false:=by rw [alt_phase a (fun s hs=>alt s (by omega)),P];rfl
    rw [show a+6+1=a+5+2 by omega,
      charge_gap_iff (by omega : T≤a+5) alt W5 (g:=6) (by decide),
      charge_gap_iff (by omega : T≤a+5) alt W5 (g:=10) (by decide)] at H
    exact H

def gapRead (a g:Nat):Bool:=
  centreCharge a && centreCharge (a+g) && decide (0<g) &&
  (List.range g).all (fun j=>if j=0∨j%2=1 then true else !centreCharge (a+j))

theorem gap_read_iff (a g:Nat):gapRead a g=true↔ChargeGap a g:=by
  unfold gapRead ChargeGap
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · intro ⟨⟨⟨A,B⟩,C⟩,D⟩
    refine ⟨A,B,C,fun j h1 h2 h3=>?_⟩
    have Q:=D j h2
    rw [ite_eq_right (by omega : ¬(j=0∨j%2=1))] at Q
    cases E:centreCharge (a+j)
    · rfl
    · rw [E] at Q;cases Q
  · intro ⟨A,B,C,D⟩
    refine ⟨⟨⟨A,B⟩,C⟩,fun j hj=>?_⟩
    by_cases H:j=0∨j%2=1
    · rw [ite_eq_left H]
    · rw [ite_eq_right H,D j (by omega) hj (by omega)];rfl

/-- All four possible gap lengths are decoded from at most sixteen
consecutive Newton charge dates, once the hypothesized phase is known. -/
theorem full_marker_decoder {T u a:Nat} (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:BlackMarker u) (ha:u≤a):
    marker (a+6) =
      if cell a 0 then gapRead (a+5) 6 || gapRead (a+5) 10
      else gapRead (a+2) 8 || gapRead a 10:=by
  have H:=marker_iff_charge_gaps hu alt U ha
  have boolEq:∀x y z:Bool,(x=true↔y=true∨z=true)→x=(y||z):=by decide
  cases P:cell a 0
  · rw [P] at H
    change (marker (a+6)=true ↔ ChargeGap (a+2) 8∨ChargeGap a 10) at H
    change marker (a+6)=(gapRead (a+2) 8 || gapRead a 10)
    exact boolEq _ _ _ (H.trans (or_congr (gap_read_iff (a+2) 8).symm (gap_read_iff a 10).symm))
  · rw [P] at H
    change (marker (a+6)=true ↔ ChargeGap (a+5) 6∨ChargeGap (a+5) 10) at H
    change marker (a+6)=(gapRead (a+5) 6 || gapRead (a+5) 10)
    exact boolEq _ _ _ (H.trans (or_congr (gap_read_iff (a+5) 6).symm (gap_read_iff (a+5) 10).symm))

theorem gap_read_congr (a b g:Nat)
    (H:∀j,j≤g→centreCharge (a+j)=centreCharge (b+j)):gapRead a g=gapRead b g:=by
  have eq0:=H 0 (by omega)
  simp only [Nat.add_zero] at eq0
  have eqg:=H g (by omega)
  have boolEq:∀x y:Bool,(x=true↔y=true)→x=y:=by decide
  apply boolEq
  rw [gap_read_iff, gap_read_iff]
  constructor
  · intro ⟨A,B,C,D⟩
    exact ⟨eq0.symm.trans A,eqg.symm.trans B,C,fun j h1 h2 h3=>(H j (by omega)).symm.trans (D j h1 h2 h3)⟩
  · intro ⟨A,B,C,D⟩
    exact ⟨eq0.trans A,eqg.trans B,C,fun j h1 h2 h3=>(H j (by omega)).trans (D j h1 h2 h3)⟩

/-- The singleton marker-window theorem now transports to Newton
charges with no pure 6/10 assumption; all four GE2 gaps covered. -/
theorem all_charge_defect_window {T u a k:Nat} (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:BlackMarker u) (ha:u≤a) (hk:0<k):
    ∃s,a≤s ∧ s+2*k<2*a+8*Nat.lcm 2 (2*k)+21 ∧
      centreCharge s≠centreCharge (s+2*k):=by
  obtain ⟨t,ht,he,H⟩:=marker_defect (P:=2) (by decide)
    (alt_center_period alt) (a:=a+6) (q:=2*k) (by omega) (by omega)
  let b:=t-6
  have E:b+6=t:=by dsimp [b];omega
  have L:a≤b:=by dsimp [b];omega
  have HA:=full_marker_decoder hu alt U (a:=b) (by omega)
  have HB:=full_marker_decoder hu alt U (a:=b+2*k) (by omega)
  rw [E] at HA
  rw [show b+2*k+6=t+2*k by omega] at HB
  have C:cell (b+2*k) 0=cell b 0:=Rule30DyadicBandCrossing.alt_even_shift alt b (by omega) k
  rw [C] at HB
  apply Classical.byContradiction
  intro N
  have eq (r:Nat) (hr:r≤15):centreCharge (b+r)=centreCharge (b+2*k+r):=by
    apply Classical.byContradiction
    intro D
    apply N
    refine ⟨b+r,by omega,by omega,?_⟩
    rwa [show b+r+2*k=b+2*k+r by omega]
  have sub (j g:Nat) (h:j+g≤15):gapRead (b+j) g=gapRead (b+2*k+j) g:=by
    apply gap_read_congr
    intro r hr
    rw [Nat.add_assoc,Nat.add_assoc]
    exact eq (j+r) (by omega)
  have S0:=sub 0 10 (by decide)
  simp only [Nat.add_zero] at S0
  apply H
  rw [HA,HB,sub 5 6 (by decide),sub 5 10 (by decide),sub 2 8 (by decide),S0]

/-- The mask version of Jen's theorem gives a sharper bound on the
white-phase charge directly. No marker or return hypothesis is needed. -/
theorem white_charge_defect_sharp {T a k:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (ha:T≤a) (hk:0<k):
    ∃s,a≤s∧s+2*k<2*a+4*k+2∧cell s 0=false∧
      centreCharge s≠centreCharge (s+2*k):=by
  obtain ⟨t,ht,he,W,H⟩:=Rule30MaskedJen.periodic_window (P:=2*k) (by omega)
    (fun s hs=>Rule30DyadicBandCrossing.alt_even_shift alt s hs k)
    (a+2*k+2) (by omega)
  let s:=t-2*k-2
  have E:s+2*k+2=t:=by dsimp [s];omega
  have L:a≤s:=by dsimp [s];omega
  have U:cell (s+2) 0=false:=by
    have Q:=Rule30DyadicBandCrossing.alt_even_shift alt (s+2) (by omega) k
    rw [show s+2+2*k=t by omega,W] at Q
    exact Q.symm
  have W0:cell s 0=false:=(alt_center_period alt s (by omega)).symm.trans U
  have W1:cell (s+2*k) 0=false:=(Rule30DyadicBandCrossing.alt_even_shift alt s (by omega) k).trans W0
  refine ⟨s,L,by omega,W0,?_⟩
  rw [white_charge alt (by omega) W0,white_charge alt (by omega) W1,E,
    show s+2=t-2*k by omega]
  exact H.symm

/-- The opposite phase inherits a discrepancy only one tick earlier,
by the exact complement relation of the two consecutive charge reads. -/
theorem black_charge_defect_sharp {T a k:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (ha:T≤a) (hk:0<k):
    ∃s,a≤s∧s+2*k<2*a+4*k+3∧cell s 0=true∧
      centreCharge s≠centreCharge (s+2*k):=by
  obtain ⟨t,ht,he,W,H⟩:=white_charge_defect_sharp alt (a:=a+1) (by omega) hk
  let s:=t-1
  have E:s+1=t:=by dsimp [s];omega
  have L:a≤s:=by dsimp [s];omega
  have B:cell s 0=true:=by
    have C:=alt s (by omega)
    rw [E,W] at C
    cases D:cell s 0 <;> rw [D] at C <;> first | cases C | rfl
  have B1:cell (s+2*k) 0=true:=(Rule30DyadicBandCrossing.alt_even_shift alt s (by omega) k).trans B
  refine ⟨s,L,by omega,B,?_⟩
  rw [Rule30DyadicBandCrossing.black_phase_exact_read alt (by omega) B,
    Rule30DyadicBandCrossing.black_phase_exact_read alt (by omega) B1]
  rw [←E,white_charge alt (by omega) (by rwa [E]),
    white_charge alt (by omega) (by
      have W1:cell (t+2*k) 0=false:=(Rule30DyadicBandCrossing.alt_even_shift alt t (by omega) k).trans W
      rwa [show s+1+2*k=t+2*k by omega]),
    show s+1+2=s+3 by omega,show s+1+2*k+2=s+2*k+3 by omega] at H
  intro Eq
  apply H
  cases X:cell (s+3) 1 <;> cases Y:cell (s+2*k+3) 1 <;>
    rw [X,Y] at Eq <;> first | cases Eq | rfl

open Rule30MahlerLucasEastAlgebra (eval binom2)
open Rule30DyadicBandCrossing (chargeSupport highBand difs_eval_highBand)
open Rule30DifferenceOrder (difs difs_two_pow)

/-- Three lists, with repetitions kept: translate the second Newton
charge by a dyadic time lag, then take its XOR with the first. -/
def rawLagCharge (h t:Nat):List Nat:=
  chargeSupport 1 t ++ chargeSupport 1 (t+2^h) ++
    highBand (2^h) (chargeSupport 1 (t+2^h))

open Rule30SingletonSupport (eval_append eval_count_parity)

theorem raw_lag_exact (h t:Nat):
    eval (rawLagCharge h t) t=(centreCharge t ^^ centreCharge (t+2^h)):=by
  unfold rawLagCharge centreCharge
  rw [eval_append,eval_append,←difs_eval_highBand,difs_two_pow]
  change ((eval (chargeSupport 1 t) t ^^ eval (chargeSupport 1 (t+2^h)) t) ^^
    (eval (chargeSupport 1 (t+2^h)) (t+2^h) ^^ eval (chargeSupport 1 (t+2^h)) t)) =
      (eval (chargeSupport 1 t) t ^^ eval (chargeSupport 1 (t+2^h)) (t+2^h))
  generalize eval (chargeSupport 1 t) t = x
  generalize eval (chargeSupport 1 (t+2^h)) t = y
  generalize eval (chargeSupport 1 (t+2^h)) (t+2^h) = z
  cases x <;> cases y <;> cases z <;> rfl

theorem eval_parity_count (xs:List Nat) (t:Nat):
    eval xs t=true ↔ ((xs.filter (fun b=>binom2 t b)).length)%2=1:=by
  simp only [eval_count_parity,decide_eq_true_eq]

/-- At every dyadic lag, the visible coefficient parity of the
translated charge must be odd within a bounded window in EACH phase
if the actual singleton centre eventually alternates. No pure-gap
hypothesis, no marker assumption, no finite search. -/
theorem dyadic_lag_both_phases {T a h:Nat} (hh:1≤h) (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (p:Bool):
    ∃s,a≤s∧s+2^h<2*a+2*2^h+3∧cell s 0=p∧
      ((rawLagCharge h s).filter (fun b=>binom2 s b)).length%2=1:=by
  let k:=2^(h-1)
  have kp:0<k:=Nat.pow_pos (by decide)
  have H:2^h=2*k:=by
    obtain ⟨j,E⟩:∃j,h=j+1:=⟨h-1,by omega⟩
    dsimp [k]
    rw [E,Nat.pow_succ,show j+1-1=j by omega]
    omega
  have W:∃s,a≤s∧s+2*k<2*a+4*k+3∧cell s 0=p∧centreCharge s≠centreCharge (s+2*k):=by
    cases p
    · obtain ⟨s,A,B,C,D⟩:=white_charge_defect_sharp alt ha kp
      exact ⟨s,A,by omega,C,D⟩
    · exact black_charge_defect_sharp alt ha kp
  obtain ⟨s,L,B,C,D⟩:=W
  refine ⟨s,L,by rw [H];omega,C,(eval_parity_count _ _).mp ?_⟩
  rw [raw_lag_exact,H]
  cases X:centreCharge s <;> cases Y:centreCharge (s+2*k) <;>
    first | rfl | exact False.elim (D (X.trans Y.symm))

end Ruliology.CellularAutomata.Rule30AllReturnMarkerBridge
