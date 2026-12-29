module

public import Ruliology.CellularAutomata.Rule30CentreClusterGap

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! Earliest future merger of two capped centre clusters.
Uses the actual singleton and the capped components of CentreClusterGap.
The merge criterion is a uniform spatial statement, with no simulation horizon. -/
namespace Ruliology.CellularAutomata.Rule30CentreMerger
open Rule30Jen (cell cell_left rule cell_eq_false_of_lt)
open Rule30Realization (evol seed evol_seed)
open Rule30Strikes
open Rule30CentreClusterGap

def Outlet (t:Nat)(p:Int):Prop := cell t p=true ∧ cell t (p-1)=false
def Solid (t:Nat)(p q:Int):Prop := ∀z:Int,p≤z→z≤q→cell t z=true

theorem cap_mono {A B:Nat}{p q:Cell}(h:A≤B)(L:Linked (Cap A) p q):
    Linked (Cap B) p q:=by
  induction L with
  |refl H=>exact .refl ⟨H.1,Nat.le_trans H.2 h⟩
  |step H I J ih=>exact ih.step I ⟨J.1,Nat.le_trans J.2 h⟩

theorem run_outlet (T t:Nat)(ht:t≤T) :
    ∀(k:Nat)(z:Int),cell t (z-(k:Int))=false→cell t z=true→
      ∃y:Int,y≤z ∧ Outlet t y ∧ Solid t y z ∧ Linked (Cap T) (t,z) (t,y)
  |0,z,F,B=>by simp at F;rw [B] at F;contradiction
  |k+1,z,F,B=>by
    by_cases H:cell t (z-1)=false
    · exact ⟨z,Int.le_refl _,⟨B,H⟩,fun v hv hu=>by rwa [show v=z by omega],.refl (cap_black B ht)⟩
    · have C:cell t (z-1)=true:=by cases e:cell t (z-1) <;> simp [e] at H ⊢
      have W:cell t (z-1-(k:Int))=false:=by
        rw [show z-1-(k:Int)=z-((k+1:Nat):Int) by omega];exact F
      obtain ⟨y,Y,U,V,L⟩:=run_outlet T t ht k (z-1) W C
      have P:Linked (Cap T) (t,z) (t,z-1):=
        (Linked.refl (cap_black B ht)).step (by unfold Touch;simp) (cap_black C ht)
      refine ⟨y,by omega,U,?_,P.trans L⟩
      intro v hv hu
      by_cases E:v=z
      · rwa [E]
      · exact V v hv (by omega)

theorem row_run (T t:Nat)(ht:t≤T)(z:Int)(B:cell t z=true):
    ∃y:Int,y≤z ∧ Outlet t y ∧ Solid t y z ∧ Linked (Cap T) (t,z) (t,y):=by
  let k:Nat:=(z+t+1).toNat
  have P:z-(k:Int)< -(t:Int):=by dsimp [k];omega
  exact run_outlet T t ht k z (cell_eq_false_of_lt t _ P) B

theorem outlet_down {t:Nat}{p:Int}(H:Outlet t p):cell (t+1) p=true:=by
  have E:=below_black (x:=seed) (t:=t) (z:=p) (by simpa [evol_seed,Black] using H.1)
  rw [evol_seed,evol_seed,H.2] at E
  exact E

theorem outlet_unique {t:Nat}{p q:Int}(P:Outlet t p)(Q:Outlet t q)
    (L:Linked (Cap t) (t,p) (t,q)):p=q:=by
  obtain ⟨w,_,_,unique⟩:=one_outlet (x:=seed) (T:=t) (fun u hu z=>cap_white u _ hu z)
    (cap_black (T:=t) P.1 (by omega)).1 (show t≤t by omega)
  have A:=unique p ⟨by simpa [evol_seed] using P.1,by simpa [evol_seed] using P.2⟩ (.refl (cap_black P.1 (by omega)))
  have B:=unique q ⟨by simpa [evol_seed] using Q.1,by simpa [evol_seed] using Q.2⟩ L
  omega

theorem solid_link (T t:Nat)(ht:t≤T)(p:Int):
    ∀k:Nat,Solid t p (p+k)→Linked (Cap T) (t,p) (t,p+k)
  |0,H=>by simpa using Linked.refl (cap_black (T:=T) (H p (by omega) (by omega)) ht)
  |k+1,H=>by
    have I:Solid t p (p+(k:Int)):=fun z l r=>H z l (by omega)
    have L:=solid_link T t ht p k I
    have B:=cap_black (T:=T) (H (p+((k+1:Nat):Int)) (by omega) (by omega)) ht
    exact L.step (by unfold Touch;simp;omega) B

theorem same_row_link_iff_solid {t:Nat}{p q:Int}(le:p≤q)(B:cell t p=true)(C:cell t q=true):
    Linked (Cap t) (t,p) (t,q) ↔ Solid t p q:=by
  constructor
  · intro L
    obtain ⟨y,hy,Y,S,P⟩:=row_run t t (by omega) p B
    obtain ⟨z,hz,Z,U,Q⟩:=row_run t t (by omega) q C
    have E:=outlet_unique Y Z (P.symm.trans (L.trans Q))
    intro v hv hu
    exact U v (by omega) hu
  · intro S
    have E:p+((q-p).toNat:Int)=q:=by omega
    simpa only [E] using solid_link t t (by omega) p (q-p).toNat (by rwa [E])

/-- Within the next cap, two previous outlets coalesce exactly
when every cell between them is black in the next row. -/
theorem merge_iff_solid {t:Nat}{p q:Int}(le:p≤q)(P:Outlet t p)(Q:Outlet t q):
    Linked (Cap (t+1)) (t,p) (t,q) ↔ Solid (t+1) p q:=by
  have A:Linked (Cap (t+1)) (t,p) (t+1,p):=
    (Linked.refl (cap_black P.1 (by omega))).step (by unfold Touch;simp) (cap_black (outlet_down P) (by omega))
  have B:Linked (Cap (t+1)) (t,q) (t+1,q):=
    (Linked.refl (cap_black Q.1 (by omega))).step (by unfold Touch;simp) (cap_black (outlet_down Q) (by omega))
  constructor
  · intro L
    exact (same_row_link_iff_solid le (outlet_down P) (outlet_down Q)).1 (A.symm.trans (L.trans B))
  · intro H
    exact A.trans (((same_row_link_iff_solid le (outlet_down P) (outlet_down Q)).2 H).trans B.symm)

/-- Inverting a solid black segment, from its black right endpoint,
forces a period-three word all the way to one cell west of it. -/
theorem solid_backwards {t:Nat}{p q:Int}(le:p≤q)(B:cell t q=true)
    (H:Solid (t+1) p q):
    ∀k:Nat,(k:Int)≤q-p+1→cell t (q-k)=decide (k%3=0):=by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    cases k with
    |zero=>simpa using B
    |succ k=>
      cases k with
      |zero=>
        have E:=cell_left t q
        rw [H q le (by omega),B] at E
        simpa [rule] using E
      |succ k=>
        have A:=ih (k+1) (by omega) (by omega)
        have C:=ih k (by omega) (by omega)
        have E:=cell_left t (q-((k+1:Nat):Int))
        rw [H _ (by omega) (by omega),
          show q-((k+1:Nat):Int)+1=q-(k:Int) by omega,A,C,
          show q-((k+1:Nat):Int)-1=q-((k+1+1:Nat):Int) by omega] at E
        have D:k%3=0∨k%3=1∨k%3=2:=by omega
        have E1:(k+1)%3=(k%3+1)%3:=by omega
        have E2:(k+1+1)%3=(k%3+2)%3:=by omega
        rw [E]
        rcases D with D|D|D <;> simp [E1,E2,D]

def Packed (t:Nat)(p q:Int):Prop :=
  ∀z:Int,p-1≤z→z≤q→cell t z=decide ((q-z)%3=0)

theorem solid_implies_packed {t:Nat}{p q:Int}(le:p≤q)(B:cell t q=true)(H:Solid (t+1) p q):
    Packed t p q:=by
  intro z l r
  let k:Nat:=(q-z).toNat
  have K:(k:Int)=q-z:=by dsimp [k];omega
  have E:=solid_backwards le B H k (by omega)
  rw [show q-(k:Int)=z by omega] at E
  have M:(k%3=0)↔(q-z)%3=0:=by omega
  simpa only [M] using E

theorem packed_implies_solid {t:Nat}{p q:Int}(_le:p≤q)(H:Packed t p q):
    Solid (t+1) p q:=by
  intro z l r
  change rule (cell t (z-1)) (cell t z) (cell t (z+1))=true
  rw [H (z-1) (by omega) (by omega),H z (by omega) (by omega)]
  by_cases E:z=q
  · subst z;simp [rule,show q-(q-1)=1 by omega]
  · rw [H (z+1) (by omega) (by omega)]
    have D:(q-z)%3=0∨(q-z)%3=1∨(q-z)%3=2:=by omega
    have A:(q-(z-1))%3=((q-z)%3+1)%3:=by omega
    have B:(q-(z+1))%3=((q-z)%3+2)%3:=by omega
    rcases D with D|D|D <;> simp [A,B,D,rule]

/-- Exact, unbounded-width merger test, in the PREVIOUS row. The
word is (100)^k1 with a white preceding cell. -/
theorem merge_iff_packed {t:Nat}{p q:Int}(le:p≤q)(P:Outlet t p)(Q:Outlet t q):
    Linked (Cap (t+1)) (t,p) (t,q) ↔ Packed t p q :=
  (merge_iff_solid le P Q).trans ⟨solid_implies_packed le Q.1,packed_implies_solid le⟩

theorem merge_gap_multiple {t:Nat}{p q:Int}(lt:p<q)(P:Outlet t p)(Q:Outlet t q)
    (L:Linked (Cap (t+1)) (t,p) (t,q)):(q-p)%3=0 ∧ p+3≤q:=by
  have F:Packed t p q:=(merge_iff_packed (by omega) P Q).1 L
  have E:=F p (by omega) (by omega)
  rw [P.1] at E
  have M:(q-p)%3=0:=of_decide_eq_true E.symm
  exact ⟨M,by omega⟩

/-- No intermediate outlet means that a one-row merger has gap
exactly three (not just some multiple of three). -/
theorem adjacent_merge_iff {t:Nat}{p q:Int}(lt:p<q)(P:Outlet t p)(Q:Outlet t q)
    (adj:∀z,p<z→z<q→¬Outlet t z):
    Linked (Cap (t+1)) (t,p) (t,q) ↔ q=p+3 ∧ cell t (p+1)=false ∧ cell t (p+2)=false:=by
  constructor
  · intro L
    have M:=merge_gap_multiple lt P Q L
    have F:Packed t p q:=(merge_iff_packed (by omega) P Q).1 L
    have eq:q=p+3:=by
      apply Classical.byContradiction
      intro h
      have G:Outlet t (q-3):=by
        constructor
        · rw [F _ (by omega) (by omega)];simp <;> omega
        · rw [F _ (by omega) (by omega)];simp <;> omega
      exact adj (q-3) (by omega) (by omega) G
    refine ⟨eq,?_,?_⟩
    · rw [F _ (by omega) (by omega)];simp [eq] <;> omega
    · rw [F _ (by omega) (by omega)];simp [eq] <;> omega
  · rintro ⟨E,A,B⟩
    apply (merge_iff_packed (by omega) P Q).2
    intro z l r
    have D:z=p-1∨z=p∨z=p+1∨z=p+2∨z=q:=by omega
    have Qb:cell t (p+3)=true:=by rw [←E];exact Q.1
    rcases D with D|D|D|D|D <;> rw [D] <;> simp [E,P.1,P.2,A,B,Qb] <;> omega

def OutletOf (t:Nat)(p:Cell)(y:Int):Prop :=
  Outlet t y ∧ Linked (Cap t) p (t,y)

theorem outlet_at {p:Cell}(B:Black seed p):
    ∀d:Nat,∃y:Int,y≤p.2 ∧ OutletOf (p.1+d) p y
  |0=>by
    obtain ⟨y,Y,U,_,L⟩:=row_run p.1 p.1 (by omega) p.2 (by simpa [Black,evol_seed] using B)
    exact ⟨y,Y,by simpa [OutletOf] using And.intro U L⟩
  |d+1=>by
    obtain ⟨y,Y,U,L⟩:=outlet_at B d
    let t:=p.1+d
    obtain ⟨z,Z,V,_,M⟩:=row_run (t+1) (t+1) (by omega) y (outlet_down U)
    have E:Linked (Cap (t+1)) p (t+1,y):=
      (cap_mono (B:=t+1) (by omega) L).step (by unfold Touch;dsimp [t];omega) (cap_black (outlet_down U) (by omega))
    exact ⟨z,by omega,V,E.trans M⟩

theorem outlet_of_left {p:Cell}{t:Nat}(H:p.1≤t)(B:Black seed p)
    (L:Black seed (p.1,p.2-1)):
    ∃y:Int,y≤p.2-1 ∧ OutletOf t p y:=by
  obtain ⟨y,Y,U,K⟩:=outlet_at L (t-p.1)
  have E:p.1+(t-p.1)=t:=by omega
  change Outlet (p.1+(t-p.1)) y at U
  rw [E] at U K
  have P:Linked (Cap t) p (p.1,p.2-1):=
    (Linked.refl ⟨B,H⟩).step (by unfold Touch;simp) ⟨L,H⟩
  exact ⟨y,Y,U,P.trans K⟩

theorem cap_exists {p q:Cell}(L:Linked (Black seed) p q):
    ∃t,Linked (Cap t) p q:=by
  induction L with
  |refl H=>exact ⟨p.1,.refl ⟨H,by omega⟩⟩
  |step H I J ih=>
    obtain ⟨t,K⟩:=ih
    exact ⟨max t _,(cap_mono (Nat.le_max_left _ _) K).step I ⟨J,Nat.le_max_right _ _⟩⟩

theorem first_merge_after {p q:Cell}{a:Nat}(sep:¬Linked (Cap a) p q)
    (global:Linked (Black seed) p q):
    ∃t,a≤t ∧ ¬Linked (Cap t) p q ∧ Linked (Cap (t+1)) p q:=by
  obtain ⟨b,B⟩:=cap_exists global
  have go:∀d:Nat,Linked (Cap (a+d)) p q→
      ∃t,a≤t∧¬Linked (Cap t) p q∧Linked (Cap (t+1)) p q:=by
    intro d
    induction d with
    |zero=>intro H;exact False.elim (sep (by simpa using H))
    |succ d ih=>
      intro H
      by_cases E:Linked (Cap (a+d)) p q
      · exact ih E
      · exact ⟨a+d,by omega,E,H⟩
  exact go (b-a) (cap_mono (by omega) B)

theorem outlet_merge_exact {p q:Cell}{t:Nat}{y z:Int}
    (Y:OutletOf t p y)(Z:OutletOf t q z)(le:y≤z):
    Linked (Cap (t+1)) p q ↔ Packed t y z:=by
  have A:=cap_mono (B:=t+1) (by omega) Y.2
  have B:=cap_mono (B:=t+1) (by omega) Z.2
  constructor
  · intro H
    exact (merge_iff_packed le Y.1 Z.1).1 (A.symm.trans (H.trans B))
  · intro H
    exact A.trans (((merge_iff_packed le Y.1 Z.1).2 H).trans B.symm)

/-- A split at the centre, if eventually healed, must have a
first merger of the two outlets strictly WEST of the centre.
The entire preimage interval is period three and becomes solid. -/
theorem isolated_future_merger {T a:Nat}(alt:Alt T)(late:T≤a)(I:Isolated a)
    (H:Linked (Black seed) (a+1,0) (a+3,0)):
    ∃t p q, a+3≤t ∧ p<q ∧ q≤(-1:Int) ∧ (q-p)%3=0 ∧
      ¬Linked (Cap t) (a+1,0) (a+3,0) ∧ Linked (Cap (t+1)) (a+1,0) (a+3,0) ∧
      ((OutletOf t (a+1,0) p ∧ OutletOf t (a+3,0) q) ∨
       (OutletOf t (a+1,0) q ∧ OutletOf t (a+3,0) p)) ∧ Packed t p q ∧ Solid (t+1) p q:=by
  obtain ⟨t,A,N,M⟩:=first_merge_after (isolated_separates_cap a I) H
  have W:cell a 0=false:=I.2.2.2.2.2.1
  have B1:cell (a+1) 0=true:=(clock alt a late W 0).2
  have B3:cell (a+3) 0=true:=(clock alt a late W 1).2
  have W2:cell (a+2) 0=false:=(clock alt a late W 1).1
  have W4:cell (a+4) 0=false:=(clock alt a late W 2).1
  have L1:=bl B1 W2
  have L3:cell (a+3) (-1)=true:=bl B3 (by simpa [Nat.add_assoc] using W4)
  obtain ⟨y,Y,U⟩:=outlet_of_left (p:=(a+1,0)) (t:=t) (by simp;omega)
    (by simpa [Black,evol_seed] using B1) (by simpa [Black,evol_seed] using L1)
  obtain ⟨z,Z,V⟩:=outlet_of_left (p:=(a+3,0)) (t:=t) (by simp;omega)
    (by simpa [Black,evol_seed] using B3) (by simpa [Black,evol_seed] using L3)
  have ne:y≠z:=by
    intro E
    rw [E] at U
    exact N (U.2.trans V.2.symm)
  simp only at Y Z
  by_cases le:y<z
  · have F:Packed t y z:=(outlet_merge_exact U V (by omega)).1 M
    have B:=merge_gap_multiple le U.1 V.1 ((merge_iff_packed (by omega) U.1 V.1).2 F)
    exact ⟨t,y,z,A,le,Z,B.1,N,M,Or.inl ⟨U,V⟩,F,packed_implies_solid (by omega) F⟩
  · have F:Packed t z y:=(outlet_merge_exact V U (by omega)).1 M.symm
    have B:=merge_gap_multiple (show z<y by omega) V.1 U.1 ((merge_iff_packed (by omega) V.1 U.1).2 F)
    exact ⟨t,z,y,A,by omega,Y,B.1,N,M,Or.inr ⟨U,V⟩,F,packed_implies_solid (by omega) F⟩

/-- A checkable local witness at the first healed split: 01001
in the real row at sites q-4,...,q, followed by 1111 in q-3,...,q.
It is insufficient to know about centre alternation alone. -/
def MergerWest (t:Nat)(q:Int):Prop :=
  q≤ -1 ∧ cell t (q-4)=false ∧ cell t (q-3)=true ∧ cell t (q-2)=false ∧
  cell t (q-1)=false ∧ cell t q=true ∧ Solid (t+1) (q-3) q

theorem isolated_healing_witness {T a:Nat}(alt:Alt T)(late:T≤a)(I:Isolated a)
    (H:Linked (Black seed) (a+1,0) (a+3,0)):
    ∃t q,a+3≤t∧MergerWest t q:=by
  obtain ⟨t,p,q,A,L,Q,M,_,_,_,F,S⟩:=isolated_future_merger alt late I H
  have gap:p+3≤q:=by omega
  refine ⟨t,q,A,Q,?_,?_,?_,?_,?_,fun z l r=>S z (by omega) r⟩
  all_goals rw [F _ (by omega) (by omega)] <;> simp <;> omega

/-- If the western merger motif disappears, every late isolated
centre word separates permanent clusters, not just capped ones. -/
theorem isolated_permanent_of_no_merger {T a:Nat}(alt:Alt T)(late:T≤a)(I:Isolated a)
    (none:∀t≥a+3,∀q,¬MergerWest t q):
    ¬Linked (Black seed) (a+1,0) (a+3,0):=by
  intro H
  obtain ⟨t,q,A,B⟩:=isolated_healing_witness alt late I H
  exact none t A q B

open Rule30StrikePeriods

/-- Eventual strike periods are monotone along the black centre
visits: any period of a later visit is a period of EVERY earlier one.
The intermediate outlet lies weakly west at the later time. -/
theorem center_follows_mono {s t P:Nat}(pos:0<P)(le:s≤t)
    (B:cell s 0=true)(C:cell t 0=true)(F:Follows seed (t,0) P):
    Follows seed (s,0) P:=by
  obtain ⟨y,Y,U,L⟩:=outlet_at (p:=(s,0)) (by simpa [Black,evol_seed] using B) (t-s)
  simp only at Y U L
  rw [show s+(t-s)=t by omega] at U L
  have K:=follows_west (x:=seed) Rule30StrikePeriods.seed_left (by decide) pos
    (by simpa [Black,evol_seed] using U.1)
    (by simpa [Black,evol_seed] using C) Y F
  exact (linked_follows (cap_forget L) P).2 K

/-- For every positive period there is a unique half-clock cutoff,
not merely a finite number of successful visits. No simulation bound. -/
theorem center_period_cut {T a:Nat}(alt:Alt T)(late:T≤a)(W:cell a 0=false)
    (P:Nat)(pos:0<P):
    ∃E:Nat,∀i:Nat,Follows seed (a+2*i+1,0) P ↔ i<E:=by
  obtain ⟨J,U,_,_,cut⟩:=period_cut (x:=seed) Rule30StrikePeriods.seed_left (by decide) pos
  let k:=J+U
  have bad:¬Follows seed (a+2*k+1,0) P:=by
    intro F
    have H:Black seed (a+2*k+1,0):=by simpa [Black,evol_seed] using (clock alt a late W k).2
    have E:=(cut _ H (by dsimp [k];omega)).1 F
    simp [diag] at E
    dsimp [k] at E
    omega
  have mono {i j:Nat}(le:i≤j)(F:Follows seed (a+2*j+1,0) P):Follows seed (a+2*i+1,0) P:=
    center_follows_mono pos (by omega) (clock alt a late W i).2 (clock alt a late W j).2 F
  have first:∀n:Nat,¬Follows seed (a+2*n+1,0) P→
      ∃E:Nat,∀i:Nat,Follows seed (a+2*i+1,0) P ↔ i<E:=by
    intro n
    induction n with
    |zero=>
      intro F
      exact ⟨0,fun i=>⟨fun h=>False.elim (F (mono (i:=0) (j:=i) (by omega) h)),by omega⟩⟩
    |succ n ih=>
      intro F
      by_cases good:Follows seed (a+2*n+1,0) P
      · exact ⟨n+1,fun i=>⟨fun h=>by
          apply Nat.lt_of_not_ge
          intro g
          exact F (mono g h),fun h=>mono (by omega) good⟩⟩
      · exact ih good
  exact first k bad

/-- If the edge cutoff extends beyond a given centre visit,
that visit must follow the same period. Thus arbitrarily large
edge cutoffs force arbitrarily late centre period cutoffs. -/
theorem edge_cut_lower_center {T a:Nat}(alt:Alt T)(late:T≤a)(W:cell a 0=false)
    (P E C:Nat)(pos:0<P)
    (edge:∀t,Follows seed (t,t) P↔t<E)
    (centre:∀i,Follows seed (a+2*i+1,0) P↔i<C):
    E≤a+2*C+1:=by
  apply Nat.le_of_not_gt
  intro H
  let t:=a+2*C+1
  have B:Black seed (t,0):=by simpa [t,Black,evol_seed] using (clock alt a late W C).2
  have R:Black seed (t,t):=by
    simp only [Black,evol_seed]
    simpa [Rule30Diagonals.R] using Rule30Diagonals.R_zero t
  have F:=follows_west (x:=seed) Rule30StrikePeriods.seed_left (by decide) pos B R (by omega) ((edge t).2 H)
  exact (Nat.lt_irrefl C) ((centre C).1 F)

/-- A positive central cutoff is a permanent split at its very
boundary, not just a transient cap separation. Its two outlet
traces can NEVER meet the period-three merger condition. -/
theorem center_cut_permanent {T a:Nat}(alt:Alt T)(late:T≤a)(W:cell a 0=false)
    (P i:Nat)(C:∀j,Follows seed (a+2*j+1,0) P ↔ j<i+1):
    Isolated (a+2*i) ∧
    ¬Linked (Black seed) (a+2*i+1,0) (a+2*i+3,0):=by
  have f:Follows seed (a+2*i+1,0) P:=(C i).2 (by omega)
  have no:¬Follows seed (a+2*i+3,0) P:=by
    rw [show a+2*i+3=a+2*(i+1)+1 by omega,C]
    omega
  have N:¬Linked (Black seed) (a+2*i+1,0) (a+2*i+3,0):=
    fun L=>no ((linked_follows L P).1 f)
  have W0:cell (a+2*i) 0=false:=(clock alt a late W i).1
  have B1:cell (a+2*i+1) 0=true:=(clock alt a late W i).2
  have W2:cell (a+2*i+2) 0=false:=by
    rw [show a+2*i+2=a+2*(i+1) by omega];exact (clock alt a late W (i+1)).1
  have B3:cell (a+2*i+3) 0=true:=by
    rw [show a+2*i+3=a+2*(i+1)+1 by omega];exact (clock alt a late W (i+1)).2
  have W4:cell (a+2*i+4) 0=false:=by
    rw [show a+2*i+4=a+2*(i+2) by omega];exact (clock alt a late W (i+2)).1
  have nc:¬Linked (Cap (a+2*i+3)) (a+2*i+1,0) (a+2*i+3,0):=fun h=>N (cap_forget h)
  refine ⟨?_,N⟩
  apply (cap_separation_iff (a+2*i) W0 (by simpa [Nat.add_assoc] using B1)
    (by simpa [Nat.add_assoc] using W2) (by simpa [Nat.add_assoc] using B3)
    (by simpa [Nat.add_assoc] using W4)).1
  simpa [Nat.add_assoc] using nc

theorem permanent_no_packing {t:Nat}{p q:Cell}{y z:Int}
    (N:¬Linked (Black seed) p q)
    (Y:OutletOf t p y)(Z:OutletOf t q z)(le:y≤z):
    ¬Packed t y z:=fun H=>N (cap_forget ((outlet_merge_exact Y Z le).2 H))

/-- If the actual edge cutoffs are unbounded, every late time
threshold has a permanent centre split, with an explicit dyadic
period that distinguishes the two visits. This is stronger than
recurrence of the local nine-cell word alone. -/
theorem cofinal_period_splits {T a:Nat}(alt:Alt T)(late:T≤a)(W:cell a 0=false)
    (E:Nat→Nat)(cut:∀k t,Follows seed (t,t) (2^k)↔t<E k)
    (large:∀A,∃k,A<E k):
    ∀N,∃i k,N≤i ∧ Isolated (a+2*i) ∧
      Follows seed (a+2*i+1,0) (2^k) ∧ ¬Follows seed (a+2*i+3,0) (2^k) ∧
      ¬Linked (Black seed) (a+2*i+1,0) (a+2*i+3,0):=by
  intro N
  obtain ⟨k,K⟩:=large (a+2*(N+1)+1)
  obtain ⟨C,c⟩:=center_period_cut alt late W (2^k) (Nat.two_pow_pos k)
  have H:=edge_cut_lower_center alt late W (2^k) (E k) C (Nat.two_pow_pos k) (cut k) c
  have D:N+1≤C:=by omega
  let i:=C-1
  have eq:C=i+1:=by dsimp [i];omega
  rw [eq] at c
  obtain ⟨I,L⟩:=center_cut_permanent alt late W (2^k) i c
  refine ⟨i,k,by dsimp [i];omega,I,(c i).2 (by omega),?_,L⟩
  rw [show a+2*i+3=a+2*(i+1)+1 by omega,c]
  omega

/-- A single large exact edge cutoff forces a genuine split
after the requested half-clock threshold. No cofinality hypothesis
is needed for this quantified, individual-period implication. -/
theorem large_edge_cut_forces_split {T a:Nat}(alt:Alt T)(late:T≤a)(W:cell a 0=false)
    (P E N:Nat)(pos:0<P)(edge:∀t,Follows seed (t,t) P↔t<E)
    (large:a+2*N+1<E):
    ∃i,N≤i ∧ Isolated (a+2*i) ∧ Follows seed (a+2*i+1,0) P ∧
      ¬Follows seed (a+2*i+3,0) P ∧ ¬Linked (Black seed) (a+2*i+1,0) (a+2*i+3,0):=by
  obtain ⟨C,c⟩:=center_period_cut alt late W P pos
  have H:=edge_cut_lower_center alt late W P E C pos edge c
  have D:N+1≤C:=by omega
  let i:=C-1
  have eq:C=i+1:=by dsimp [i];omega
  rw [eq] at c
  obtain ⟨I,L⟩:=center_cut_permanent alt late W P i c
  refine ⟨i,by dsimp [i];omega,I,(c i).2 (by omega),?_,L⟩
  rw [show a+2*i+3=a+2*(i+1)+1 by omega,c]
  omega

/-- Strengthens the previous 'no isolated word' bound: even if
the word recurs infinitely, healing every sufficiently late
split would bound ALL the edge cutoffs simultaneously. -/
theorem cutoff_bound_of_eventual_healing {T a:Nat}(alt:Alt T)(late:T≤a)(W:cell a 0=false)
    (N:Nat)(heal:∀i≥N,Isolated (a+2*i)→Linked (Black seed) (a+2*i+1,0) (a+2*i+3,0))
    (P E:Nat)(pos:0<P)(edge:∀t,Follows seed (t,t) P↔t<E):
    E≤a+2*N+1:=by
  apply Nat.le_of_not_gt
  intro H
  obtain ⟨i,h,I,_,_,L⟩:=large_edge_cut_forces_split alt late W P E N pos edge H
  exact L (heal i h I)

/-- A sufficient healing certificate can be expressed using the
actual outlet words (not an assumption of global linkage). -/
theorem cutoff_bound_of_eventual_packing {T a:Nat}(alt:Alt T)(late:T≤a)(W:cell a 0=false)
    (N:Nat)
    (heal:∀i≥N,Isolated (a+2*i)→∃t p q,p≤q ∧ Packed t p q ∧
      ((OutletOf t (a+2*i+1,0) p ∧ OutletOf t (a+2*i+3,0) q) ∨
       (OutletOf t (a+2*i+1,0) q ∧ OutletOf t (a+2*i+3,0) p)))
    (P E:Nat)(pos:0<P)(edge:∀t,Follows seed (t,t) P↔t<E):
    E≤a+2*N+1:=by
  apply cutoff_bound_of_eventual_healing alt late W N _ P E pos edge
  intro i hi I
  obtain ⟨t,p,q,L,F,Y|Y⟩:=heal i hi I
  · exact cap_forget ((outlet_merge_exact Y.1 Y.2 L).2 F)
  · exact (cap_forget ((outlet_merge_exact Y.2 Y.1 L).2 F)).symm

end Ruliology.CellularAutomata.Rule30CentreMerger
