module

public import Ruliology.CellularAutomata.Rule30EastMarkerReturns
public import Ruliology.CellularAutomata.Rule30DyadicBandCrossing

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-
Transfer from the Galindo 001 marker decoder (#831, pinned 9bd35ee) and
the exact 11-cell marker-return language to the Nersissian Newton charge.
All statements are conditional on eventual alternation of the real singleton.
-/
namespace Ruliology.CellularAutomata.Rule30MarkerNewtonBridge
open Rule30Jen (cell rule)
open Rule30MarkerDecoder
open Rule30EastMarkerReturns (phase alt_phase alt_center_period white_return_phase actual_first_return least_hit_before)
open Rule30DyadicBandCrossing (centreCharge black_phase_exact_read chargeSupport centreCharge_read)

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

/-- A black marker forces four exact consecutive Newton charge evaluations. -/
theorem black_marker_charge {T a : Nat} (ht:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0)
    (H:marker (a+2)=true) (B:cell (a+2) 0=true) :
    centreCharge a=false ∧ centreCharge (a+1)=true ∧
    centreCharge (a+2)=true ∧ centreCharge (a+3)=false := by
  have C0:cell a 0=true:=(alt_center_period alt a ht).symm.trans B
  have C1:cell (a+1) 0=false:=by rw [alt a ht,C0];rfl
  have C3:cell (a+3) 0=false:=by rw [show a+3=a+2+1 by omega,alt _ (by omega),B];rfl
  obtain ⟨X1,X2,X3,_⟩:=marker_local H (fun s hs=>alt s (by omega))
  rw [B,show a+2+1=a+3 by omega] at X1
  rw [B,show a+2+3=a+5 by omega] at X3
  rw [black_phase_exact_read alt ht C0, white_charge alt (by omega) C1,
    black_phase_exact_read alt (by omega) B, white_charge alt (by omega) C3]
  rw [show a+1+2=a+3 by omega,show a+2+3=a+5 by omega,show a+3+2=a+5 by omega,X1,X3]
  decide

/-- A white marker forces a complementary ordered charge word. -/
theorem white_marker_charge {T a : Nat} (ht:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0)
    (H:marker (a+1)=true) (W:cell (a+1) 0=false) :
    centreCharge a=true ∧ centreCharge (a+1)=false ∧
    centreCharge (a+2)=true ∧ centreCharge (a+3)=false := by
  have B0:cell a 0=true:=by
    have V:=alt a ht
    rw [W] at V
    cases C:cell a 0 <;> rw [C] at V <;> first | cases V | rfl
  have B2:cell (a+2) 0=true:=by rw [show a+2=a+1+1 by omega,alt _ (by omega),W];rfl
  have W3:cell (a+3) 0=false:=(alt_center_period alt (a+1) (by omega)).trans W
  obtain ⟨X1,X2,X3,X4⟩:=marker_local H (fun s hs=>alt s (by omega))
  have E2:cell (a+3) 1=false:=by simpa [W,Nat.add_assoc] using X2
  have E4:cell (a+5) 1=false:=by simpa [Nat.add_assoc] using X4 W
  rw [black_phase_exact_read alt ht B0,white_charge alt (by omega) W,
    black_phase_exact_read alt (by omega) B2,white_charge alt (by omega) W3]
  rw [show a+1+2=a+3 by omega,show a+2+3=a+5 by omega,show a+3+2=a+5 by omega,E2,E4]
  decide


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

/-- Only the 6/10-tick subclass is assumed here. The other GE2 return
lengths 4/8 are not excluded by this hypothesis. -/
def PureGaps (T:Nat):Prop :=
  ∀u v,T≤u→u<v→Kick u→Kick v→
    (∀s,u<s→s<v→¬Kick s)→ v-u=6∨v-u=10

theorem pure_min {T:Nat} (P:PureGaps T) :
    ∀d a,T≤a→0<d→Kick a→Kick (a+d)→6≤d:=by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih=>
    intro a ha hp A B
    by_cases H:∃s,a<s ∧ s<a+d ∧ Kick s
    · obtain ⟨s,h1,h2,S⟩:=H
      have R:Kick (a+(s-a)):=by rwa [show a+(s-a)=s by omega]
      have I:=ih (s-a) (by omega) a ha (by omega) A R
      omega
    · have R:=P a (a+d) ha (by omega) A B (fun s h1 h2 S=>H ⟨s,h1,h2,S⟩)
      omega

theorem pure_no_four {T a:Nat} (P:PureGaps T) (ha:T≤a)
    (A:Kick a) (B:Kick (a+4)):False:=by
  have H:=pure_min P 4 a ha (by omega) A B
  omega

theorem pure_no_eight {T a:Nat} (P:PureGaps T) (ha:T≤a)
    (A:Kick a) (B:Kick (a+8)):False:=by
  by_cases H:∃s,a<s ∧ s<a+8 ∧ Kick s
  · obtain ⟨s,h1,h2,S⟩:=H
    have R:Kick (a+(s-a)):=by rwa [show a+(s-a)=s by omega]
    have V:Kick (s+(a+8-s)):=by rwa [show s+(a+8-s)=a+8 by omega]
    have U:=pure_min P (s-a) a ha (by omega) A R
    have W:=pure_min P (a+8-s) s (by omega) (by omega) S V
    omega
  · have J:=P a (a+8) ha (by omega) A B (fun s h1 h2 S=>H ⟨s,h1,h2,S⟩)
    omega

/-- On a pure 6/10 kick tail every white marker immediately returns
to a black marker exactly five ticks later. No bounded horizon is assumed. -/
theorem pure_white_first {T a d:Nat} (P:PureGaps T) (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (F:First a d)
    (W:cell a 0=false):d=5:=by
  have V:=phase_first ha alt F
  rw [W] at V
  change d=5 ∨ d=9 ∨ (8≤d ∧ d%4=0) at V
  rcases V with h|h|h
  · exact h
  · subst d
    have A:=white_first_six ha alt F.1 W
    have B:cell (a+9) 0=true:=by rw [alt_phase a (fun s hs=>alt s (by omega)),W];rfl
    have X:Kick (a+10):=by
      refine ⟨?_,?_⟩
      · rw [show a+10=a+9+1 by omega,alt _ (by omega),B];rfl
      · have R:=(marker_local F.2.1 (fun s hs=>alt s (by omega))).1
        rw [B] at R;exact R
    exact False.elim (pure_no_four P (by omega) A X)
  · by_cases D:d=8
    · subst d
      have A:=white_first_six ha alt F.1 W
      have W8:cell (a+8) 0=false:=by rw [alt_phase a (fun s hs=>alt s (by omega)),W];rfl
      have K:=white_first_six (by omega : T≤a+8) alt F.2.1 W8
      exact False.elim (pure_no_eight P (by omega) A K)
    · have A:=white_first_six ha alt F.1 W
      have X:Kick (a+10):=by
        refine ⟨?_,?_⟩
        · rw [alt_phase a (fun s hs=>alt s (by omega)),W];rfl
        · have R:=read_first ha alt F (n:=10) (by omega)
          rw [W] at R;exact R
      exact False.elim (pure_no_four P (by omega) A X)

/-- A black marker either returns to black in six ticks or to white
in five ticks; longer black-to-white excursions violate pure 6/10. -/
theorem pure_black_first {T a d:Nat} (P:PureGaps T) (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (F:First a d)
    (B:cell a 0=true):d=6∨d=5:=by
  have V:=phase_first ha alt F
  rw [B] at V
  change d=6 ∨ (5≤d ∧ d%4=1) at V
  rcases V with h|h
  · exact Or.inl h
  by_cases D:d=5
  · exact Or.inr D
  have A:Kick (a+7):=by
    refine ⟨?_,?_⟩
    · rw [alt_phase a (fun s hs=>alt s (by omega)),B];rfl
    · have R:=read_first ha alt F (n:=7) (by omega)
      rw [B] at R;exact R
  by_cases D:d=9
  · subst d
    have W9:cell (a+9) 0=false:=by rw [alt_phase a (fun s hs=>alt s (by omega)),B];rfl
    have K:=white_first_six (by omega : T≤a+9) alt F.2.1 W9
    exact False.elim (pure_no_eight P (by omega) A K)
  · have X:Kick (a+11):=by
      refine ⟨?_,?_⟩
      · rw [alt_phase a (fun s hs=>alt s (by omega)),B];rfl
      · have R:=read_first ha alt F (n:=11) (by omega)
        rw [B] at R;exact R
    exact False.elim (pure_no_four P (by omega) A X)


def BlackMarker (a:Nat):Prop:=marker a=true ∧ cell a 0=true

def Block (a d:Nat):Prop:=
  BlackMarker a ∧ BlackMarker (a+d) ∧ (d=6∨d=10) ∧
  ∀j,j<d→(marker (a+j)=true ↔ j=0∨(d=10∧j=5))

theorem pure_next_block {T a:Nat} (P:PureGaps T) (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (A:BlackMarker a):
    ∃d,Block a d:=by
  obtain ⟨d,F⟩:=first_exists ha alt A.1
  rcases pure_black_first P ha alt F A.2 with h|h
  · subst d
    refine ⟨6,A,⟨F.2.1,?_⟩,Or.inl rfl,?_⟩
    · rw [alt_phase a (fun s hs=>alt s (by omega)),A.2];rfl
    · intro j hj
      constructor
      · intro M
        by_cases Z:j=0
        · exact Or.inl Z
        · have C:=F.2.2.2 j (by omega) hj
          rw [M] at C;cases C
      · intro H
        rcases H with Z|Z
        · simpa [Z] using A.1
        · omega
  · subst d
    have W:cell (a+5) 0=false:=by rw [alt_phase a (fun s hs=>alt s (by omega)),A.2];rfl
    obtain ⟨e,G⟩:=first_exists (by omega : T≤a+5) alt F.2.1
    have E:=pure_white_first P (by omega) alt G W
    subst e
    refine ⟨10,A,⟨G.2.1,?_⟩,Or.inr rfl,?_⟩
    · rw [alt_phase a (fun s hs=>alt s (by omega)),A.2];rfl
    · intro j hj
      constructor
      · intro M
        by_cases Z:j=0
        · exact Or.inl Z
        by_cases Z5:j=5
        · exact Or.inr ⟨rfl,Z5⟩
        by_cases L:j<5
        · have C:=F.2.2.2 j (by omega) L
          rw [M] at C;cases C
        · have C:=G.2.2.2 (j-5) (by omega) (by omega)
          rw [show a+5+(j-5)=a+j by omega,M] at C;cases C
      · intro H
        rcases H with Z|⟨_,Z⟩
        · simpa [Z] using A.1
        · simpa [Z] using F.2.1

theorem block_cover {T u:Nat} (P:PureGaps T) (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:BlackMarker u):
    ∀n,∃a d,u≤a ∧ a≤u+n ∧ u+n<a+d ∧ Block a d := by
  intro n
  induction n using Nat.strongRecOn generalizing u with
  | ind n ih=>
    obtain ⟨d,B⟩:=pure_next_block P hu alt U
    by_cases H:n<d
    · exact ⟨u,d,by omega,by omega,by omega,B⟩
    · obtain ⟨a,e,h1,h2,h3,E⟩:=ih (n-d) (by rcases B.2.2.1 with h|h <;> omega)
        (u:=u+d) (by omega) B.2.1
      exact ⟨a,e,by omega,by omega,by omega,E⟩

theorem black_kick {T a:Nat} (ha:T≤a)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (A:BlackMarker a):Kick (a+1):=by
  refine ⟨?_,?_⟩
  · rw [alt a ha,A.2];rfl
  · have R:=(marker_local A.1 (fun s hs=>alt s (by omega))).1
    rw [A.2] at R;exact R

/-- The pure subclass has a lossless marker-to-kick correspondence.
Every black marker is exactly one tick before a kick, and conversely. -/
theorem black_marker_iff_kick {T u t:Nat} (P:PureGaps T) (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:BlackMarker u) (ht:u≤t):
    BlackMarker t ↔ Kick (t+1) := by
  constructor
  · exact black_kick (by omega) alt
  · intro K
    obtain ⟨a,d,lo,L,R,B⟩:=block_cover P hu alt U (t-u)
    rw [show u+(t-u)=t by omega] at L R
    by_cases E:a=t
    · exact E ▸ B.1
    · have X:=black_kick (by omega : T≤a) alt B.1
      have Y:=black_kick (by omega : T≤a+d) alt B.2.1
      have K1:Kick (a+1+(t-a)):=by rwa [show a+1+(t-a)=t+1 by omega]
      have K2:Kick (t+1+(a+d-t)):=by rwa [show t+1+(a+d-t)=a+d+1 by omega]
      have M:=pure_min P (t-a) (a+1) (by omega) (by omega) X K1
      have N:=pure_min P (a+d-t) (t+1) (by omega) (by omega) K K2
      rcases B.2.2.1 with D|D <;> omega

/-- A white marker is precisely the midpoint between black markers of
a 10-tick block: the corresponding kicks are four ticks before it
and six ticks after it. -/
theorem white_marker_iff_kicks {T u a:Nat} (P:PureGaps T) (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:BlackMarker u) (ha:u≤a):
    (marker (a+5)=true ∧ cell (a+5) 0=false) ↔
      (Kick (a+1) ∧ Kick (a+11)):=by
  constructor
  · intro ⟨M,W⟩
    obtain ⟨b,d,lo,L,R,B⟩:=block_cover P hu alt U (a+5-u)
    rw [show u+(a+5-u)=a+5 by omega] at L R
    have H:marker (b+(a+5-b))=true:=by rwa [show b+(a+5-b)=a+5 by omega]
    rcases (B.2.2.2 _ (by omega)).mp H with H|⟨D,H⟩
    · have E:b=a+5:=by omega
      have C:=B.1.2
      rw [E,W] at C;cases C
    · have E:b=a:=by omega
      subst b
      exact ⟨black_kick (by omega) alt B.1,by simpa [D] using black_kick (by omega : T≤a+d) alt B.2.1⟩
  · intro ⟨K,L⟩
    have A:BlackMarker a:=(black_marker_iff_kick P hu alt U ha).mpr K
    obtain ⟨d,B⟩:=pure_next_block P (by omega) alt A
    rcases B.2.2.1 with H|H
    · subst d
      have X:=black_kick (by omega : T≤a+6) alt B.2.1
      exact False.elim (pure_no_four P (by omega) X L)
    · subst d
      refine ⟨(B.2.2.2 5 (by omega)).mpr (Or.inr ⟨rfl,rfl⟩),?_⟩
      rw [alt_phase a (fun s hs=>alt s (by omega)),A.2];rfl

/-- The two marker phases are now decoded by Newton evaluations alone
once the (hypothetical) alternating phase is given. -/
theorem black_marker_iff_charge {T u t:Nat} (P:PureGaps T) (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:BlackMarker u)
    (ht:u≤t+1) (ht0:T≤t) (W:cell t 0=false):
    BlackMarker (t+1) ↔ centreCharge t=true := by
  rw [black_marker_iff_kick P hu alt U ht,white_charge alt ht0 W]
  have C:cell (t+2) 0=false:=(alt_center_period alt t ht0).trans W
  simp [Kick,C]

theorem white_marker_iff_charge {T u a:Nat} (P:PureGaps T) (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:BlackMarker u)
    (ha:u≤a+1) (ha0:T≤a) (W:cell a 0=false):
    (marker (a+6)=true ∧ cell (a+6) 0=false) ↔
      (centreCharge a=true ∧ centreCharge (a+10)=true):=by
  have H:=white_marker_iff_kicks P hu alt U ha
  have W2:cell (a+2) 0=false:=by rw [alt_phase a (fun s hs=>alt s (by omega)),W];rfl
  have W10:cell (a+10) 0=false:=by rw [alt_phase a (fun s hs=>alt s (by omega)),W];rfl
  have W12:cell (a+12) 0=false:=by rw [alt_phase a (fun s hs=>alt s (by omega)),W];rfl
  rw [white_charge alt ha0 W,white_charge alt (by omega) W10]
  simpa [Kick,W2,W12,Nat.add_assoc] using H


/-- The marker is a bounded-window Boolean function of the Newton charge.
The phase is part of the input; this does not assert a decoder without
hypothetical central alternation and pure gaps. -/
theorem marker_charge_decoder {T u a:Nat} (P:PureGaps T) (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:BlackMarker u) (ha:u≤a):
    marker (a+6) = if cell a 0 then centreCharge (a+5)
      else centreCharge a && centreCharge (a+10) := by
  have C:cell (a+6) 0=cell a 0:=by
    rw [alt_phase a (fun s hs=>alt s (by omega))];rfl
  cases W:cell a 0
  · have H:=white_marker_iff_charge P hu alt U (by omega) (by omega) W
    rw [W] at C
    rw [C] at H
    simp only [and_true] at H
    simp only [Bool.false_eq_true, ite_false]
    have F : ∀ x y z:Bool, (x=true ↔ y=true∧z=true) → x=(y&&z):=by decide
    exact F _ _ _ H
  · have W5:cell (a+5) 0=false:=by
      rw [alt_phase a (fun s hs=>alt s (by omega)),W];rfl
    have H:=black_marker_iff_charge P hu alt U (t:=a+5) (by omega) (by omega) W5
    unfold BlackMarker at H
    rw [show a+5+1=a+6 by omega,C,W] at H
    simp only [and_true] at H
    simp only [ite_true]
    have F:∀ x y:Bool,(x=true↔y=true)→x=y:=by decide
    exact F _ _ H

/-- Every positive even lag of the charge must have a disagreement
within a linear-in-age window, obtained by transporting the singleton
marker obstruction through the exact decoder rather than sampling orbits. -/
theorem charge_defect_window {T u a k:Nat} (P:PureGaps T) (hu:T≤u)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (U:BlackMarker u) (ha:u≤a) (hk:0<k):
    ∃s,a≤s ∧ s+2*k<2*a+8*Nat.lcm 2 (2*k)+16 ∧
      centreCharge s≠centreCharge (s+2*k):=by
  obtain ⟨t,ht,he,H⟩:=marker_defect (P:=2) (by decide)
    (alt_center_period alt) (a:=a+6) (q:=2*k) (by omega) (by omega)
  let b:=t-6
  have E:b+6=t:=by dsimp [b];omega
  have L:a≤b:=by dsimp [b];omega
  have HA:=marker_charge_decoder P hu alt U (a:=b) (by omega)
  have HB:=marker_charge_decoder P hu alt U (a:=b+2*k) (by omega)
  rw [E] at HA
  rw [show b+2*k+6=t+2*k by omega] at HB
  have C:cell (b+2*k) 0=cell b 0:=Rule30DyadicBandCrossing.alt_even_shift alt b (by omega) k
  rw [C] at HB
  apply Classical.byContradiction
  intro N
  have eq (r:Nat) (hr:r≤10):centreCharge (b+r)=centreCharge (b+2*k+r):=by
    apply Classical.byContradiction
    intro D
    apply N
    refine ⟨b+r,by omega,by omega,?_⟩
    rwa [show b+r+2*k=b+2*k+r by omega]
  have C0:=eq 0 (by omega)
  simp only [Nat.add_zero] at C0
  have C5:=eq 5 (by omega)
  have C10:=eq 10 (by omega)
  apply H
  rw [HA,HB,C0,C5,C10]

end Ruliology.CellularAutomata.Rule30MarkerNewtonBridge
