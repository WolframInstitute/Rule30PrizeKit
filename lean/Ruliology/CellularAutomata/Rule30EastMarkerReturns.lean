module

public import Ruliology.CellularAutomata.Rule30Certificates.MarkerReturnWhiteCheck
public import Ruliology.CellularAutomata.Rule30Certificates.MarkerReturnBlackCheck

/-!
# First returns of the eastern 001 marker

`strip_return_iff` characterizes the first return times for both starting
phases on the eleven-cell strip by a checked transition table.
`white_marker_window` and `white_only_charge_skeleton` transfer constraints
to the singleton under eventual centre alternation. The free eastern
boundary permits paths whose realization by the singleton is unknown.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EastMarkerReturns
open Rule30Jen (cell rule EventuallyPeriodic)
open Rule30Prize (center)
open Rule30MarkerDecoder (mark marker marker_occurs marker_not_eventuallyPeriodic)

theorem cut_bound (p:Bool) (n:Nat):cut p n<startCycle p+4:=by
  unfold cut
  split
  · omega
  · omega

theorem cut_mod_two (p:Bool) (n:Nat):cut p n%2=n%2:=by
  unfold cut
  split
  · rfl
  · omega

theorem phase_cut (p:Bool) (n:Nat):phase p (cut p n)=phase p n:=by
  unfold phase
  rw [cut_mod_two]

theorem cut_succ (p:Bool) (n:Nat):cut p (n+1)=nextIndex p (cut p n):=by
  unfold cut nextIndex
  by_cases H:n<startCycle p
  · rw [ite_eq_left H]
    by_cases J:n+1<startCycle p
    · rw [ite_eq_left J,ite_eq_right (by omega)]
    · rw [ite_eq_right J,ite_eq_right (by omega)]
      omega
  · rw [ite_eq_right H,ite_eq_right (show ¬n+1<startCycle p by omega)]
    split <;> omega

theorem valid_cut (p:Bool) (n:Nat):Valid p (cut p n+1)↔Valid p (n+1):=by
  cases p <;> simp only [Valid,cut,startCycle,Bool.false_eq_true,ite_false,ite_true]
  all_goals split <;> omega

theorem checked (p:Bool) (n:Nat):checkStage p (cut p n)=true:=by
  have H:=cut_bound p n
  cases p
  · exact white_stages _ H
  · exact black_stages _ H

/-- All lengths, not merely the tabulated transient: if a surviving
strip produces a marker, the delay is in Valid; otherwise it stays
within the next certified state set. -/
theorem transition_sound (p:Bool) (n s:Nat) (e:Bool)
    (h:s∈table p (cut p n)):
    let v:=step (phase p n) e s
    (hit v=true→Valid p (n+1)) ∧
    (hit v=false→v∈table p (cut p (n+1))):=by
  have C:=checked p n
  simp only [checkStage,Bool.and_eq_true] at C
  have F:=List.all_eq_true.mp C.1.1 _ (mem_image (phase p (cut p n)) e h)
  rw [phase_cut,←cut_succ] at F
  dsimp only
  constructor
  · intro H
    rw [H,ite_eq_left rfl,decide_eq_true_eq] at F
    exact (valid_cut p n).1 F
  · intro H
    rw [H,ite_eq_right (by decide:¬false=true)] at F
    exact List.contains_iff_mem.mp F

/-- The check also certifies exactness at the set level: every
survivor has a non-hit incoming transition, and a return exists iff
the displayed delay is valid. -/
theorem transition_complete (p:Bool) (n v:Nat)
    (h:v∈table p (cut p (n+1))):
    hit v=false ∧ ∃s∈table p (cut p n),∃e:Bool,step (phase p n) e s=v:=by
  have C:=checked p n
  simp only [checkStage,Bool.and_eq_true] at C
  have F:=List.all_eq_true.mp C.1.2 v (by rwa [←cut_succ])
  rw [phase_cut] at F
  obtain ⟨no,Y⟩:=Bool.and_eq_true _ _ ▸ F
  have n0:hit v=false:=by
    cases E:hit v
    · rfl
    · rw [E] at no;cases no
  obtain ⟨s,hs,H⟩:=List.mem_flatMap.mp (List.contains_iff_mem.mp Y)
  refine ⟨n0,s,hs,?_⟩
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
  rcases H with H|H
  · exact ⟨false,H.symm⟩
  · exact ⟨true,H.symm⟩

theorem return_exists (p:Bool) (n:Nat):
    (∃s∈table p (cut p n),∃e:Bool,hit (step (phase p n) e s)=true) ↔
    Valid p (n+1):=by
  constructor
  · rintro ⟨s,hs,e,H⟩
    exact (transition_sound p n s e hs).1 H
  · intro H
    have C:=checked p n
    simp only [checkStage,Bool.and_eq_true] at C
    have f:=C.2
    have V:decide (Valid p (cut p n+1))=true:=decide_eq_true ((valid_cut p n).2 H)
    rw [phase_cut,V] at f
    have Y:(images (phase p n) (table p (cut p n))).any hit=true:=by
      have Q (b:Bool) (h:(b==true)=true):b=true:=by
        cases b
        · cases h
        · rfl
      exact Q _ f
    obtain ⟨v,hv,hvhit⟩:=List.any_eq_true.mp Y
    obtain ⟨s,hs,S⟩:=List.mem_flatMap.mp hv
    refine ⟨s,hs,?_⟩
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at S
    rcases S with S|S
    · exact ⟨false,by rwa [←S]⟩
    · exact ⟨true,by rwa [←S]⟩

theorem alt_phase (a:Nat) (alt:∀t≥a,cell (t+1) 0= !cell t 0) (n:Nat):
    cell (a+n) 0=phase (cell a 0) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [show a+(n+1)=a+n+1 by omega,alt (a+n) (by omega),ih]
    unfold phase
    rcases Nat.mod_two_eq_zero_or_one n with h|h
    · rw [h,show (n+1)%2=1 by omega]
      simp
    · rw [h,show (n+1)%2=0 by omega]
      cases cell a 0 <;> rfl

/-- Every genuine first return in an alternating-centre orbit obeys
the exact driven-strip language. No finite bound on the delay. -/
theorem actual_first_return (a d:Nat) (hd:0<d)
    (alt:∀t≥a,cell (t+1) 0= !cell t 0)
    (start:marker a=true) (finish:marker (a+d)=true)
    (no:∀j,0<j→j<d→marker (a+j)=false):
    Valid (cell a 0) d:=by
  let p:=cell a 0
  have on_path (n:Nat) (hn:n<d):strip (a+n)∈table p (cut p n):=by
    induction n with
    | zero=>
      have I:table p (cut p 0)=initial:=by cases p <;> first | exact init_white | exact init_black
      rw [I,Nat.add_zero]
      exact List.mem_filter.mpr ⟨List.mem_range.mpr (strip_lt a),(hit_strip a).trans start⟩
    | succ n ih=>
      have H:=transition_sound p n (strip (a+n)) (cell (a+n) 12) (ih (by omega))
      have E:step (phase p n) (cell (a+n) 12) (strip (a+n))=strip (a+n+1):=by
        rw [←alt_phase a alt n]
        exact step_projection _
      dsimp only at H
      rw [E,hit_strip,show a+n+1=a+(n+1) by omega] at H
      exact H.2 (no _ (by omega) hn)
  have H:=transition_sound p (d-1) (strip (a+(d-1))) (cell (a+(d-1)) 12)
    (on_path (d-1) (by omega))
  have E:step (phase p (d-1)) (cell (a+(d-1)) 12) (strip (a+(d-1)))=strip (a+d):=by
    rw [←alt_phase a alt (d-1),step_projection,show a+(d-1)+1=a+d by omega]
  dsimp only at H
  rw [E,hit_strip,show d-1+1=d by omega] at H
  exact H.1 finish

end Ruliology.CellularAutomata.Rule30EastMarkerReturns

namespace Ruliology.CellularAutomata.Rule30EastMarkerReturns
open Rule30Jen (cell rule EventuallyPeriodic)
open Rule30Prize (center)
open Rule30MarkerDecoder (mark marker marker_occurs marker_defect marker_not_eventuallyPeriodic)

theorem alt_center_period {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0):
    ∀t≥T,center (t+2)=center t:=by
  intro t ht
  change cell (t+2) 0=cell t 0
  rw [show t+2=t+1+1 by omega,alt (t+1) (by omega),alt t ht]
  cases cell t 0 <;> rfl

theorem least_hit_before (a d:Nat) (hd:0<d) (H:marker (a+d)=true):
    ∃k,0<k ∧ k≤d ∧ marker (a+k)=true ∧
        ∀j,0<j→j<k→marker (a+j)=false:=by
  induction d using Nat.strongRecOn with
  | ind d ih=>
    by_cases E:∃j,0<j ∧ j<d ∧ marker (a+j)=true
    · obtain ⟨j,hj,hjd,J⟩:=E
      obtain ⟨k,hk,hkj,K,N⟩:=ih j hjd hj J
      exact ⟨k,hk,by omega,K,N⟩
    · refine ⟨d,hd,by omega,H,fun j hj hjd=>?_⟩
      cases M:marker (a+j)
      · rfl
      · exact False.elim (E ⟨j,hj,hjd,M⟩)

/-- If both ends and every encountered marker share the black
phase, the first return is exactly six ticks and lies before v. -/
theorem next_black_six_before {u v:Nat} (huv:u<v)
    (alt:∀t≥u,cell (t+1) 0= !cell t 0)
    (A:marker u=true) (B:marker v=true)
    (black:∀t,u≤t→t≤v→marker t=true→cell t 0=true):
    u+6≤v ∧ marker (u+6)=true ∧
      ∀j,0<j→j<6→marker (u+j)=false:=by
  have E:marker (u+(v-u))=true:=by rwa [show u+(v-u)=v by omega]
  obtain ⟨k,hk,hkv,K,N⟩:=least_hit_before u (v-u) (by omega) E
  have R:=actual_first_return u k hk alt A K N
  have b:=black u (by omega) (by omega) A
  have e:=black (u+k) (by omega) (by omega) K
  have P:=alt_phase u alt k
  rw [b,e] at P
  have even:k%2=0:=by
    unfold phase at P
    by_cases H:k%2=0
    · exact H
    · rw [ite_eq_right H] at P
      cases P
  rw [b] at R
  change k=6 ∨ (5≤k ∧ k%4=1) at R
  have K6:k=6:=by omega
  subst k
  exact ⟨by omega,K,N⟩

/-- Two black marker hits bracketing an interval with no white hits
force exact period-six marker values throughout that interval. -/
theorem black_interval_marker_mod6 {u v:Nat} (_huv:u≤v)
    (alt:∀t≥u,cell (t+1) 0= !cell t 0)
    (A:marker u=true) (B:marker v=true)
    (black:∀t,u≤t→t≤v→marker t=true→cell t 0=true)
    (t:Nat) (ht:u≤t) (hv:t≤v):
    marker t=decide ((t-u)%6=0):=by
  have rows (n:Nat) (hn:u+6*n≤v):marker (u+6*n)=true:=by
    induction n with
    | zero=>simpa using A
    | succ n ih=>
      have R:=next_black_six_before (u:=u+6*n) (v:=v) (by omega)
        (fun t h=>alt t (by omega)) (ih (by omega)) B
        (fun t lo hi H=>black t (by omega) hi H)
      simpa only [show u+6*(n+1)=u+6*n+6 by omega] using R.2.1
  let n:=(t-u)/6
  let j:=(t-u)%6
  have E:t=u+6*n+j:=by dsimp [n,j];omega
  have J:j<6:=by dsimp [j];omega
  have R:=rows n (by omega)
  by_cases Z:j=0
  · rw [E,Z,Nat.add_zero,R]
    rw [show (u+6*n-u)%6=0 by omega];rfl
  · have R2:=next_black_six_before (u:=u+6*n) (v:=v) (by omega)
      (fun t h=>alt t (by omega)) R B
      (fun t lo hi H=>black t (by omega) hi H)
    rw [E,R2.2.2 j (by omega) J]
    rw [show (u+6*n+j-u)%6=j by omega,decide_eq_false Z]

/-- Quantitative cofinality of WHITE-phase hits, conditional on
eventual centre alternation. A black-only interval long enough
would force period six throughout the window of `Rule30MarkerDecoder.marker_defect`.
The factor 8 is a structural bound, not a simulation result. -/
theorem white_marker_window {T a:Nat} (ha:T≤a)
    (alt:∀t≥T,cell (t+1) 0= !cell t 0):
    ∃t,a≤t ∧ t<8*a+176 ∧ marker t=true ∧ cell t 0=false:=by
  have C:=alt_center_period alt
  obtain ⟨u,hu,hu2,U⟩:=marker_occurs (P:=2) (by decide) C ha
  have e:u<2*a+16:=by simpa using hu2
  obtain ⟨v,hv,hv2,V⟩:=marker_occurs (P:=2) (by decide) C
    (a:=2*u+48) (by omega)
  have f:v<4*u+112:=by omega
  apply Classical.byContradiction
  intro N
  have black:∀t,u≤t→t≤v→marker t=true→cell t 0=true:=by
    intro t ht htv H
    cases E:cell t 0
    · exact False.elim (N ⟨t,by omega,by omega,H,E⟩)
    · rfl
  obtain ⟨t,ht,ht2,neq⟩:=marker_defect (P:=2) (by decide) C
    (a:=u) (by omega) (q:=6) (by decide)
  have tt:t+6<2*u+48:=by
    rw [show Nat.lcm 2 6=6 by decide] at ht2
    omega
  have P:=black_interval_marker_mod6 (by omega : u≤v)
    (fun s h=>alt s (by omega)) U V black t ht (by omega)
  have Q:=black_interval_marker_mod6 (by omega : u≤v)
    (fun s h=>alt s (by omega)) U V black (t+6) (by omega) (by omega)
  rw [show (t+6-u)%6=(t-u)%6 by omega] at Q
  exact neq (P.trans Q.symm)

theorem white_marker_cofinal {T:Nat} (alt:∀t≥T,cell (t+1) 0= !cell t 0):
    ∀a,∃t≥a,marker t=true ∧ cell t 0=false:=by
  intro a
  obtain ⟨t,ht,_,H,W⟩:=white_marker_window (a:=max T a) (by omega) alt
  exact ⟨t,by omega,H,W⟩

end Ruliology.CellularAutomata.Rule30EastMarkerReturns

namespace Ruliology.CellularAutomata.Rule30EastMarkerReturns
open Rule30Jen (cell)
open Rule30MarkerDecoder (marker)

/-- A white-to-white first return has length a multiple of four,
at least eight. A white-to-black first return has length five or nine. -/
theorem white_return_phase (a d:Nat) (hd:0<d)
    (alt:∀t≥a,cell (t+1) 0= !cell t 0)
    (start:marker a=true) (A:cell a 0=false) (finish:marker (a+d)=true)
    (no:∀j,0<j→j<d→marker (a+j)=false):
    (cell (a+d) 0=false→8≤d ∧ d%4=0) ∧
    (cell (a+d) 0=true→d=5 ∨ d=9):=by
  have H:=actual_first_return a d hd alt start finish no
  rw [A] at H
  change d=5 ∨ d=9 ∨ (8≤d ∧ d%4=0) at H
  have P:=alt_phase a alt d
  rw [A] at P
  unfold phase at P
  constructor
  · intro E
    rw [E] at P
    have e:d%2=0:=by
      by_cases Z:d%2=0
      · exact Z
      · rw [ite_eq_right Z] at P
        cases P
    omega
  · intro E
    rw [E] at P
    have e:d%2=1:=by
      by_cases Z:d%2=0
      · rw [ite_eq_left Z] at P
        cases P
      · omega
    omega

/-- If all marker hits between two white hits are white, their
separation is a multiple of four. -/
theorem white_interval_residue (d u:Nat)
    (alt:∀t≥u,cell (t+1) 0= !cell t 0)
    (A:marker u=true) (B:marker (u+d)=true)
    (white:∀t,u≤t→t≤u+d→marker t=true→cell t 0=false):
    d%4=0:=by
  induction d using Nat.strongRecOn generalizing u with
  | ind d ih=>
    by_cases Z:d=0
    · rw [Z]
    · obtain ⟨k,hk,hkd,K,N⟩:=least_hit_before u d (by omega) B
      have W:=white_return_phase u k hk alt A (white u (by omega) (by omega) A) K N
      have R:=W.1 (white (u+k) (by omega) (by omega) K)
      have V:marker (u+k+(d-k))=true:=by rwa [show u+k+(d-k)=u+d by omega]
      have S:=ih (d-k) (by omega) (u+k) (fun t h=>alt t (by omega)) K V
        (fun t h1 h2 h3=>white t (by omega) (by omega) h3)
      omega

/-- A white-only tail, if it exists, has all marker hits in one
residue class modulo four. -/
theorem white_only_residue {T u:Nat} (hu:T≤u)
    (alt:∀t≥T,cell (t+1) 0= !cell t 0)
    (A:marker u=true) (white:∀t≥u,marker t=true→cell t 0=false):
    ∀t≥u,marker t=true→t%4=u%4:=by
  intro t ht H
  have B:marker (u+(t-u))=true:=by rwa [show u+(t-u)=t by omega]
  have C:=white_interval_residue (t-u) u (fun s h=>alt s (by omega)) A B
    (fun s lo _ H=>white s lo H)
  omega

/-- Between a white hit and a later black hit, some immediate
white-to-black return is exactly five or nine ticks long. -/
theorem cross_to_black (d a:Nat) (hd:0<d)
    (alt:∀t≥a,cell (t+1) 0= !cell t 0)
    (A:marker a=true) (W:cell a 0=false)
    (B:marker (a+d)=true) (C:cell (a+d) 0=true):
    ∃u k,a≤u ∧ u+k≤a+d ∧ (k=5∨k=9) ∧
      marker u=true ∧ cell u 0=false ∧
      marker (u+k)=true ∧ cell (u+k) 0=true ∧
      (∀j,0<j→j<k→marker (u+j)=false):=by
  induction d using Nat.strongRecOn generalizing a with
  | ind d ih=>
    obtain ⟨k,hk,hkd,K,N⟩:=least_hit_before a d hd B
    cases E:cell (a+k) 0
    · have hlt:k<d:=by
        by_cases H:k=d
        · rw [H,C] at E;cases E
        · omega
      have B':marker (a+k+(d-k))=true:=by rwa [show a+k+(d-k)=a+d by omega]
      have C':cell (a+k+(d-k)) 0=true:=by rwa [show a+k+(d-k)=a+d by omega]
      obtain ⟨u,j,lo,hi,J,H1,H2,H3,H4,H5⟩:=
        ih (d-k) (by omega) (a+k) (by omega) (fun t h=>alt t (by omega)) K E B' C'
      exact ⟨u,j,by omega,by omega,J,H1,H2,H3,H4,H5⟩
    · have H:=white_return_phase a k hk alt A W K N
      exact ⟨a,k,by omega,by omega,H.2 E,A,W,K,E,N⟩

theorem black_cofinal_forces_crosses {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0)
    (black:∀a,∃t≥a,marker t=true ∧ cell t 0=true):
    ∀a,∃u k,a≤u ∧ (k=5∨k=9) ∧
      marker u=true ∧ cell u 0=false ∧
      marker (u+k)=true ∧ cell (u+k) 0=true ∧
      (∀j,0<j→j<k→marker (u+j)=false):=by
  intro a
  obtain ⟨w,hw,W1,W2⟩:=white_marker_cofinal alt (max T a)
  obtain ⟨b,hb,B,C⟩:=black (w+1)
  have B':marker (w+(b-w))=true:=by rwa [show w+(b-w)=b by omega]
  have C':cell (w+(b-w)) 0=true:=by rwa [show w+(b-w)=b by omega]
  obtain ⟨u,k,lo,_,J,H1,H2,H3,H4,H5⟩:=cross_to_black (b-w) w (by omega)
    (fun t h=>alt t (by omega)) W1 W2 B' C'
  exact ⟨u,k,by omega,J,H1,H2,H3,H4,H5⟩

end Ruliology.CellularAutomata.Rule30EastMarkerReturns

namespace Ruliology.CellularAutomata.Rule30EastMarkerReturns
open Rule30Jen (cell rule)
open Rule30MarkerDecoder (mark marker)

abbrev Three:=Bool×Bool×Bool
def triple (t:Nat):Three:=(cell t 1,cell t 2,cell t 3)
def stepThree (p e:Bool) (x:Three):Three:=
  (rule p x.1 x.2.1,rule x.1 x.2.1 x.2.2,rule x.2.1 x.2.2 e)
def tripleMark (x:Three):Bool:=mark x.1 x.2.1 x.2.2
theorem triple_step (t:Nat):triple (t+1)=stepThree (cell t 0) (cell t 4) (triple t):=rfl

/-- Four actual updates, with the far eastern bits arbitrary. -/
theorem local_white_four : ∀ z w r s e:Bool,
    let a:Three:=(false,false,z)
    let b:=stepThree false w a
    let c:=stepThree true r b
    let d:=stepThree false s c
    let f:=stepThree true e d
    tripleMark b=false →
      b.1=false ∧ c.1= !z ∧ d.1=true ∧ f.1=false ∧ f.2.1=false := by decide

theorem white_four_step (t:Nat)
    (C0:cell t 0=false) (C1:cell (t+1) 0=true)
    (C2:cell (t+2) 0=false) (C3:cell (t+3) 0=true)
    (A:cell t 1=false) (B:cell t 2=false)
    (no:marker (t+1)=false):
    cell (t+1) 1=false ∧ cell (t+2) 1= !marker t ∧
    cell (t+3) 1=true ∧ cell (t+4) 1=false ∧ cell (t+4) 2=false:=by
  have S0:triple t=(false,false,cell t 3):=by simp [triple,A,B]
  have S1:=triple_step t
  rw [C0,S0] at S1
  have S2:=triple_step (t+1)
  rw [show t+1+1=t+2 by omega,C1] at S2
  have S3:=triple_step (t+2)
  rw [show t+2+1=t+3 by omega,C2] at S3
  have S4:=triple_step (t+3)
  rw [show t+3+1=t+4 by omega,C3] at S4
  have H:=local_white_four (cell t 3) (cell t 4) (cell (t+1) 4)
    (cell (t+2) 4) (cell (t+3) 4)
  dsimp only at H
  rw [←S1,←S2,←S3,←S4] at H
  have E:tripleMark (triple (t+1))=false:=no
  have R:=H E
  have M:marker t=cell t 3:=by simp [marker,mark,A,B]
  rw [M]
  exact R

/-- If all future marker hits are white, the aligned first eastern
column has a four-tick skeleton 00(!marker)1, and both eastern
register bits reset to zero at every aligned date. This is a useful
link to the charge phase selector, not a periodicity assertion. -/
theorem white_only_skeleton {T u:Nat} (hu:T≤u)
    (alt:∀t≥T,cell (t+1) 0= !cell t 0)
    (A:marker u=true) (white:∀t≥u,marker t=true→cell t 0=false):
    ∀k, let t:=u+4*k
      cell t 1=false ∧ cell t 2=false ∧
      cell (t+1) 1=false ∧ cell (t+2) 1= !marker t ∧ cell (t+3) 1=true:=by
  have W:=white u (by omega) A
  have C (k:Nat):cell (u+4*k) 0=false:=by
    rw [alt_phase u (fun s h=>alt s (by omega)) (4*k),W]
    unfold phase
    rw [show (4*k)%2=0 by omega]
    rfl
  have N (k:Nat):marker (u+4*k+1)=false:=by
    cases E:marker (u+4*k+1)
    · rfl
    · have R:=white_only_residue hu alt A white (u+4*k+1) (by omega) E
      omega
  have advance (k:Nat) (X:cell (u+4*k) 1=false) (Y:cell (u+4*k) 2=false):
      cell (u+4*k+1) 1=false ∧ cell (u+4*k+2) 1= !marker (u+4*k) ∧
      cell (u+4*k+3) 1=true ∧ cell (u+4*k+4) 1=false ∧ cell (u+4*k+4) 2=false:=by
    have B1:cell (u+4*k+1) 0=true:=by rw [alt _ (by omega),C];rfl
    have B2:cell (u+4*k+2) 0=false:=by
      rw [show u+4*k+2=u+4*k+1+1 by omega,alt _ (by omega),B1];rfl
    have B3:cell (u+4*k+3) 0=true:=by
      rw [show u+4*k+3=u+4*k+2+1 by omega,alt _ (by omega),B2];rfl
    exact white_four_step _ (C k) B1 B2 B3 X Y (N k)
  have reset (k:Nat):cell (u+4*k) 1=false ∧ cell (u+4*k) 2=false:=by
    induction k with
    | zero=>
      simp only [Nat.mul_zero,Nat.add_zero]
      simp only [marker,mark,Bool.and_eq_true,Bool.not_eq_true'] at A
      exact ⟨A.1.1,A.1.2⟩
    | succ k ih=>
      have R:=advance k ih.1 ih.2
      simpa only [show u+4*(k+1)=u+4*k+4 by omega] using R.2.2.2
  intro k
  dsimp only
  exact ⟨(reset k).1,(reset k).2,(advance k (reset k).1 (reset k).2).1,
    (advance k (reset k).1 (reset k).2).2.1,
    (advance k (reset k).1 (reset k).2).2.2.1⟩

end Ruliology.CellularAutomata.Rule30EastMarkerReturns
namespace Ruliology.CellularAutomata.Rule30EastMarkerReturns

inductive Reach (p:Bool):Nat→Nat→Prop where
  | start {s:Nat} : s<2048 → hit s=true → Reach p 0 s
  | next {n s:Nat} (e:Bool):Reach p n s→
      hit (step (phase p n) e s)=false→Reach p (n+1) (step (phase p n) e s)

theorem initial_cut (p:Bool):table p (cut p 0)=initial:=by cases p <;> first | exact init_white | exact init_black

theorem reach_sound {p:Bool} {n s:Nat} (h:Reach p n s):s∈table p (cut p n):=by
  induction h with
  | start hlt H=>
    rw [initial_cut]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hlt,H⟩
  | next e h no ih=>exact (transition_sound p _ _ e ih).2 no

theorem reach_complete (p:Bool) (n s:Nat) (h:s∈table p (cut p n)):Reach p n s:=by
  induction n generalizing s with
  | zero=>
    rw [initial_cut] at h
    obtain ⟨hlt,H⟩:=List.mem_filter.mp h
    exact Reach.start (List.mem_range.mp hlt) H
  | succ n ih=>
    obtain ⟨no,v,hv,e,E⟩:=transition_complete p n s h
    rw [←E] at no ⊢
    exact Reach.next e (ih v hv) no

def StripReturn (p:Bool) (d:Nat):Prop:=
  ∃n s e,d=n+1 ∧ Reach p n s ∧ hit (step (phase p n) e s)=true

/-- For either initial phase, `Valid` describes exactly the possible first
returns of the marker on the free eleven-cell strip. -/
theorem strip_return_iff (p:Bool) (d:Nat):StripReturn p d↔Valid p d:=by
  constructor
  · rintro ⟨n,s,e,rfl,H,K⟩
    exact (return_exists p n).1 ⟨s,reach_sound H,e,K⟩
  · intro H
    have d0:0<d:=by cases p <;> simp only [Valid,Bool.false_eq_true,ite_false,ite_true] at H <;> omega
    obtain ⟨s,hs,e,K⟩:=(return_exists p (d-1)).2 (by rwa [show d-1+1=d by omega])
    exact ⟨d-1,s,e,by omega,reach_complete p (d-1) s hs,K⟩

end Ruliology.CellularAutomata.Rule30EastMarkerReturns

namespace Ruliology.CellularAutomata.Rule30EastMarkerReturns
open Rule30Jen (cell cell_left)
open Rule30MarkerDecoder (marker)

/-- This is exactly the cell-level expression of centreCharge
from the Newton translation-charge branch, not the marker itself. -/
def alignedCharge (t:Nat):Bool:=cell (t+2) (-2) ^^ cell t 0

theorem white_charge_read {T t:Nat} (ht:T≤t)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (W:cell t 0=false):
    alignedCharge t=cell (t+2) 1:=by
  have B1:cell (t+1) 0=true:=by rw [alt t ht,W];rfl
  have W2:cell (t+2) 0=false:=by
    rw [show t+2=t+1+1 by omega,alt _ (by omega),B1];rfl
  have B3:cell (t+3) 0=true:=by
    rw [show t+3=t+2+1 by omega,alt _ (by omega),W2];rfl
  have W4:cell (t+4) 0=false:=by
    rw [show t+4=t+3+1 by omega,alt _ (by omega),B3];rfl
  have L2:cell (t+2) (-1)= !cell (t+2) 1:=by
    have H:=cell_left (t+2) 0
    change cell (t+2) (-1)=(cell (t+3) 0 ^^ (cell (t+2) 0 || cell (t+2) 1)) at H
    rw [W2,B3] at H
    cases E:cell (t+2) 1 <;> rw [E] at H <;> exact H
  have L3:cell (t+3) (-1)=true:=by
    have H:=cell_left (t+3) 0
    change cell (t+3) (-1)=(cell (t+4) 0 ^^ (cell (t+3) 0 || cell (t+3) 1)) at H
    rw [W4,B3] at H
    cases cell (t+3) 1 <;> exact H
  have X:cell (t+2) (-2)=cell (t+2) 1:=by
    have H:=cell_left (t+2) (-1)
    change cell (t+2) (-2)=(cell (t+3) (-1) ^^ (cell (t+2) (-1)||cell (t+2) 0)) at H
    rw [L2,L3,W2] at H
    cases E:cell (t+2) 1 <;> rw [E] at H <;> exact H
  rw [alignedCharge,X,W]
  cases cell (t+2) 1 <;> rfl

/-- In a white-only marker tail, the charge on the aligned white
phase equals the complement of the marker, and the other white
phase has zero charge. Connects the two research branches exactly. -/
theorem white_only_charge_skeleton {T u:Nat} (hu:T≤u)
    (alt:∀t≥T,cell (t+1) 0= !cell t 0)
    (A:marker u=true) (white:∀t≥u,marker t=true→cell t 0=false):
    ∀k, let t:=u+4*k
      alignedCharge t= !marker t ∧ alignedCharge (t+2)=false:=by
  intro k
  dsimp only
  have W:=white u (by omega) A
  have C:cell (u+4*k) 0=false:=by
    rw [alt_phase u (fun s h=>alt s (by omega)) (4*k),W]
    unfold phase
    rw [show (4*k)%2=0 by omega];rfl
  have D:cell (u+4*k+2) 0=false:=(alt_center_period alt (u+4*k) (by omega)).trans C
  have H:=white_only_skeleton hu alt A white k
  have H2:=white_only_skeleton hu alt A white (k+1)
  dsimp only at H H2
  rw [white_charge_read (by omega : T≤u+4*k) alt C,
    white_charge_read (by omega : T≤u+4*k+2) alt D,
    show u+4*k+2+2=u+4*(k+1) by omega]
  exact ⟨H.2.2.2.1,H2.1⟩

end Ruliology.CellularAutomata.Rule30EastMarkerReturns
