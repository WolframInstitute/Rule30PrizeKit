module

public import Ruliology.CellularAutomata.Rule30EastMarkerReturns

/-!
# Black markers recur under centre alternation

`white_only_forces_period_eight` makes a white-only marker tail periodic,
contradicting `Rule30MarkerDecoder.marker_not_eventuallyPeriodic` in
`no_white_only_tail`. `black_marker_window` bounds the wait using a rank
on aligned strip states. The assumption of alternation remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteOnlyCollapse
open Rule30EastMarkerReturns
open Rule30Jen (cell rule EventuallyPeriodic)
open Rule30Prize (center)
open Rule30MarkerDecoder (marker marker_not_eventuallyPeriodic)

def fast (p e:Bool) (s:Nat):Nat:=
  (((s<<<1)|||p.toNat) ^^^ (s|||((s>>>1)|||(e.toNat<<<10)))) % 2048

theorem fast_lt (p e:Bool) (s:Nat):fast p e s<2048:=Nat.mod_lt _ (by decide)

private theorem bool_bit (b:Bool) (i:Nat):
    b.toNat.testBit i=(if i=0 then b else false):=by
  by_cases Z:i=0
  · subst i;cases b <;> rfl
  · rw [ite_eq_right Z]
    apply Nat.testBit_lt_two_pow
    have H:2≤2^i:=Nat.pow_le_pow_right (by decide:0<2) (by omega:1≤i)
    have B:b.toNat≤1:=by cases b <;> decide
    omega

theorem fast_step (p e:Bool) (s:Nat) (hs:s<2048):fast p e s=step p e s:=by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi:i<11
  · have L:((s<<<1)|||p.toNat).testBit i=(if i=0 then p else s.testBit (i-1)):=by
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,bool_bit]
      by_cases Z:i=0
      · subst i;simp
      · simp [Z,show 1≤i by omega]
    have R:((s>>>1)|||(e.toNat<<<10)).testBit i=(if i=10 then e else s.testBit (i+1)):=by
      rw [Nat.testBit_or,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,bool_bit]
      by_cases Z:i=10
      · subst i
        have F:s.testBit 11=false:=Nat.testBit_lt_two_pow hs
        simp [F]
      · simp [Z,show ¬10≤i by omega,Nat.add_comm]
    unfold fast step
    change ((((s<<<1)|||p.toNat) ^^^ (s|||((s>>>1)|||(e.toNat<<<10)))) % 2^11).testBit i =
      (pack 11 _).testBit i
    rw [Nat.testBit_mod_two_pow,Nat.testBit_xor,L,Nat.testBit_or,R,pack_get hi]
    simp [hi,rule]
  · have H:2^11≤2^i:=Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (fast_lt p e s) H)]
    unfold step
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt 11 _) H)]

end Ruliology.CellularAutomata.Rule30WhiteOnlyCollapse

namespace Ruliology.CellularAutomata.Rule30WhiteOnlyCollapse
open Rule30EastMarkerReturns
open Rule30Jen (cell rule EventuallyPeriodic)
open Rule30Prize (center)
open Rule30MarkerDecoder (marker marker_not_eventuallyPeriodic)

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

open Rule30Certificates.MarkerReturnData

/-- Rank certificate of the condensation of the 512 aligned
strip states (the first two cells are white). Longest-path condensation ranks 0…13 were
generated from the fixed-width four-tick transition graph. -/
def rank (n:Nat):Nat:=(rankTab >>> (4*n)) % 16
def cycling (n:Nat):Bool:=decide (n=4∨n=69∨n=256∨n=305)

def b1 (n:Nat) (a:Bool):Nat:=fast false a (4*n)
def b2 (n:Nat) (a b:Bool):Nat:=fast true b (b1 n a)
def b3 (n:Nat) (a b c:Bool):Nat:=fast false c (b2 n a b)
def b4 (n:Nat) (a b c d:Bool):Nat:=fast true d (b3 n a b c)
def allowed (n:Nat) (a b c:Bool):Bool:=
  !hit (b1 n a) && !hit (b2 n a b) && !hit (b3 n a b c)
def target (n:Nat) (a b c d:Bool):Nat:=b4 n a b c d / 4

/-- Every permitted transition stays in the aligned strip and
does not decrease rank. Inside a constant rank, cycling is fixed
and the marker flips exactly when cycling is true. -/
def Good (n:Nat) (a b c d:Bool):Prop:=
  allowed n a b c=true →
    let m:=target n a b c d
    b4 n a b c d %4=0 ∧ m<512 ∧ rank n≤rank m ∧
    (rank n=rank m → cycling n=cycling m ∧
      hit (4*m)=(hit (4*n) ^^ cycling n))
instance (n:Nat) (a b c d:Bool):Decidable (Good n a b c d):=by unfold Good;infer_instance

theorem check_0:∀i:Fin 32,∀a b c d:Bool,Good (0+i.val) a b c d:=by decide +kernel
theorem check_1:∀i:Fin 32,∀a b c d:Bool,Good (32+i.val) a b c d:=by decide +kernel
theorem check_2:∀i:Fin 32,∀a b c d:Bool,Good (64+i.val) a b c d:=by decide +kernel
theorem check_3:∀i:Fin 32,∀a b c d:Bool,Good (96+i.val) a b c d:=by decide +kernel
theorem check_4:∀i:Fin 32,∀a b c d:Bool,Good (128+i.val) a b c d:=by decide +kernel
theorem check_5:∀i:Fin 32,∀a b c d:Bool,Good (160+i.val) a b c d:=by decide +kernel
theorem check_6:∀i:Fin 32,∀a b c d:Bool,Good (192+i.val) a b c d:=by decide +kernel
theorem check_7:∀i:Fin 32,∀a b c d:Bool,Good (224+i.val) a b c d:=by decide +kernel
theorem check_8:∀i:Fin 32,∀a b c d:Bool,Good (256+i.val) a b c d:=by decide +kernel
theorem check_9:∀i:Fin 32,∀a b c d:Bool,Good (288+i.val) a b c d:=by decide +kernel
theorem check_10:∀i:Fin 32,∀a b c d:Bool,Good (320+i.val) a b c d:=by decide +kernel
theorem check_11:∀i:Fin 32,∀a b c d:Bool,Good (352+i.val) a b c d:=by decide +kernel
theorem check_12:∀i:Fin 32,∀a b c d:Bool,Good (384+i.val) a b c d:=by decide +kernel
theorem check_13:∀i:Fin 32,∀a b c d:Bool,Good (416+i.val) a b c d:=by decide +kernel
theorem check_14:∀i:Fin 32,∀a b c d:Bool,Good (448+i.val) a b c d:=by decide +kernel
theorem check_15:∀i:Fin 32,∀a b c d:Bool,Good (480+i.val) a b c d:=by decide +kernel

theorem cert (n:Nat) (hn:n<512) (a b c d:Bool):Good n a b c d:=by
  let q:=n/32
  let i:Fin 32:=⟨n%32,by omega⟩
  have E:n=32*q+i.val:=by dsimp [q,i];omega
  have Q:q<16:=by dsimp [q];omega
  have A:q=0∨q=1∨q=2∨q=3∨q=4∨q=5∨q=6∨q=7∨q=8∨q=9∨q=10∨q=11∨q=12∨q=13∨q=14∨q=15:=by omega
  rw [E]
  rcases A with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15
  · rw [h0];exact check_0 i a b c d
  · rw [h1];exact check_1 i a b c d
  · rw [h2];exact check_2 i a b c d
  · rw [h3];exact check_3 i a b c d
  · rw [h4];exact check_4 i a b c d
  · rw [h5];exact check_5 i a b c d
  · rw [h6];exact check_6 i a b c d
  · rw [h7];exact check_7 i a b c d
  · rw [h8];exact check_8 i a b c d
  · rw [h9];exact check_9 i a b c d
  · rw [h10];exact check_10 i a b c d
  · rw [h11];exact check_11 i a b c d
  · rw [h12];exact check_12 i a b c d
  · rw [h13];exact check_13 i a b c d
  · rw [h14];exact check_14 i a b c d
  · rw [h15];exact check_15 i a b c d

theorem rank_bound_fin : ∀ i:Fin 512, rank i.val≤13:=by decide +kernel
theorem rank_bound (n:Nat) (hn:n<512):rank n≤13:=rank_bound_fin ⟨n,hn⟩

end Ruliology.CellularAutomata.Rule30WhiteOnlyCollapse

namespace Ruliology.CellularAutomata.Rule30WhiteOnlyCollapse
open Rule30EastMarkerReturns
open Rule30Jen (cell rule EventuallyPeriodic)
open Rule30Prize (center)
open Rule30MarkerDecoder (marker marker_not_eventuallyPeriodic)

theorem strip_four_div (t:Nat) (A:cell t 1=false) (B:cell t 2=false):
    4*(strip t/4)=strip t:=by
  have E0: (strip t).testBit 0=false:=(strip_read t 0 (by decide)).trans A
  have E1: (strip t).testBit 1=false:=(strip_read t 1 (by decide)).trans B
  have h0:strip t%2=0:=Nat.mod_two_eq_zero_iff_testBit_zero.mpr E0
  have E':(strip t/2).testBit 0=false:=by
    rw [Nat.testBit_div_two]
    exact E1
  have h1:(strip t/2)%2=0:=Nat.mod_two_eq_zero_iff_testBit_zero.mpr E'
  omega

/-- Four actual strip updates in the white, black, white, black phase. -/
theorem actual_block (t:Nat)
    (C0:cell t 0=false) (C1:cell (t+1) 0=true)
    (C2:cell (t+2) 0=false) (C3:cell (t+3) 0=true)
    (A:cell t 1=false) (B:cell t 2=false):
    let n:=strip t/4
    let a:=cell t 12
    let b:=cell (t+1) 12
    let c:=cell (t+2) 12
    let d:=cell (t+3) 12
    b1 n a=strip (t+1) ∧ b2 n a b=strip (t+2) ∧
      b3 n a b c=strip (t+3) ∧ b4 n a b c d=strip (t+4):=by
  dsimp only
  have H1:b1 (strip t/4) (cell t 12)=strip (t+1):=by
    rw [b1,strip_four_div t A B,fast_step _ _ _ (strip_lt t),←C0]
    exact step_projection t
  have H2:b2 (strip t/4) (cell t 12) (cell (t+1) 12)=strip (t+2):=by
    rw [b2,H1,fast_step _ _ _ (strip_lt _),←C1,step_projection,
      show t+1+1=t+2 by omega]
  have H3:b3 (strip t/4) (cell t 12) (cell (t+1) 12) (cell (t+2) 12)=strip (t+3):=by
    rw [b3,H2,fast_step _ _ _ (strip_lt _),←C2,step_projection,
      show t+2+1=t+3 by omega]
  have H4:b4 (strip t/4) (cell t 12) (cell (t+1) 12) (cell (t+2) 12) (cell (t+3) 12)=strip (t+4):=by
    rw [b4,H3,fast_step _ _ _ (strip_lt _),←C3,step_projection,
      show t+3+1=t+4 by omega]
  exact ⟨H1,H2,H3,H4⟩

/-- Every bounded nondecreasing natural-valued rank becomes constant. -/
theorem bounded_rank (f:Nat→Nat) (B:Nat)
    (bound:∀k,f k≤B) (up:∀k,f k≤f (k+1)):
    ∃K,∀k≥K,f k=f K:=by
  have monotone (a d:Nat):f a≤f (a+d):=by
    induction d with
    | zero=>simp
    | succ d ih=>exact Nat.le_trans ih (up (a+d))
  induction B with
  | zero=>exact ⟨0,fun k _=>by have A:=bound k;have B:=bound 0;omega⟩
  | succ B ih=>
    by_cases E:∃k,f k=B+1
    · obtain ⟨K,H⟩:=E
      refine ⟨K,fun k hk=>?_⟩
      have m:=monotone K (k-K)
      rw [show K+(k-K)=k by omega] at m
      have b:=bound k
      omega
    · apply ih
      intro k
      have b:=bound k
      have ne:f k≠B+1:=fun h=>E ⟨k,h⟩
      omega

/-- The white-only marker branch collapses to eventual period
eight of the marker, using only the fixed aligned strip rank. -/
theorem white_only_forces_period_eight {T u:Nat} (hu:T≤u)
    (alt:∀t≥T,cell (t+1) 0= !cell t 0)
    (A:marker u=true) (white:∀t≥u,marker t=true→cell t 0=false):
    ∃U,∀t≥U,marker (t+8)=marker t:=by
  let node:=fun k=>strip (u+4*k)/4
  have S (k:Nat):cell (u+4*k) 1=false ∧ cell (u+4*k) 2=false:=
    ⟨(white_only_skeleton hu alt A white k).1,(white_only_skeleton hu alt A white k).2.1⟩
  have D (k:Nat):4*node k=strip (u+4*k):=strip_four_div _ (S k).1 (S k).2
  have M (k:Nat):hit (4*node k)=marker (u+4*k):=by rw [D,hit_strip]
  have B (k:Nat):node k<512:=by
    have H:=strip_lt (u+4*k)
    dsimp [node];omega
  have W:=white u (by omega) A
  have C0 (k:Nat):cell (u+4*k) 0=false:=by
    rw [alt_phase u (fun s hs=>alt s (by omega)) (4*k),W]
    unfold phase;rw [show (4*k)%2=0 by omega];rfl
  have no (k j:Nat) (hj:0<j) (h4:j<4):marker (u+4*k+j)=false:=by
    cases E:marker (u+4*k+j)
    · rfl
    · have R:=white_only_residue hu alt A white (u+4*k+j) (by omega) E
      omega
  have transition (k:Nat):
      rank (node k)≤rank (node (k+1)) ∧
      (rank (node k)=rank (node (k+1))→
        cycling (node k)=cycling (node (k+1)) ∧
        hit (4*node (k+1))=(hit (4*node k) ^^ cycling (node k))):=by
    let t:=u+4*k
    have C1:cell (t+1) 0=true:=by rw [alt _ (by dsimp [t];omega),C0 k];rfl
    have C2:cell (t+2) 0=false:=by
      rw [show t+2=t+1+1 by omega,alt _ (by dsimp [t];omega),C1];rfl
    have C3:cell (t+3) 0=true:=by
      rw [show t+3=t+2+1 by omega,alt _ (by dsimp [t];omega),C2];rfl
    have P:=actual_block t (C0 k) C1 C2 C3 (S k).1 (S k).2
    dsimp only at P
    have ok:allowed (strip t/4) (cell t 12) (cell (t+1) 12) (cell (t+2) 12)=true:=by
      unfold allowed
      rw [P.1,P.2.1,P.2.2.1,hit_strip,hit_strip,hit_strip,
        no k 1 (by decide) (by decide),no k 2 (by decide) (by decide),no k 3 (by decide) (by decide)]
      rfl
    have H:=cert (node k) (B k) (cell t 12) (cell (t+1) 12) (cell (t+2) 12) (cell (t+3) 12) ok
    dsimp only at H
    have E:target (node k) (cell t 12) (cell (t+1) 12) (cell (t+2) 12) (cell (t+3) 12)=node (k+1):=by
      unfold target
      change b4 (strip t/4) (cell t 12) (cell (t+1) 12) (cell (t+2) 12) (cell (t+3) 12)/4=node (k+1)
      rw [P.2.2.2]
      unfold node t
      rw [show u+4*k+4=u+4*(k+1) by omega]
    rw [E] at H
    exact H.2.2
  obtain ⟨K,hK⟩:=bounded_rank (fun k=>rank (node k)) 13
    (fun k=>rank_bound (node k) (B k))
    (fun k=>(transition k).1)
  have periodic (k:Nat) (hk:K≤k):marker (u+4*(k+2))=marker (u+4*k):=by
    have E:rank (node k)=rank (node (k+1)):=(hK k hk).trans (hK (k+1) (by omega)).symm
    have F:rank (node (k+1))=rank (node (k+1+1)):=(hK (k+1) (by omega)).trans (hK (k+1+1) (by omega)).symm
    obtain ⟨C,H⟩:=(transition k).2 E
    obtain ⟨_,J⟩:=(transition (k+1)).2 F
    rw [←M (k+2),←M k,show k+2=k+1+1 by omega,J,H,←C]
    have X (a b:Bool):((a^^b)^^b)=a:=by cases a <;> cases b <;> rfl
    exact X _ _
  refine ⟨u+4*K,fun t ht=>?_⟩
  by_cases E:t%4=u%4
  · let k:=(t-u)/4
    have V:t=u+4*k:=by dsimp [k];omega
    have H:=periodic k (by omega)
    rw [←V,show u+4*(k+2)=t+8 by omega] at H
    exact H
  · have Z (s:Nat) (hs:u≤s) (hne:s%4≠u%4):marker s=false:=by
      cases X:marker s
      · rfl
      · exact False.elim (hne (white_only_residue hu alt A white s hs X))
    rw [Z t (by omega) E,Z (t+8) (by omega) (by omega)]

/-- `Rule30MarkerDecoder.marker_not_eventuallyPeriodic` excludes the whole white-only
branch, without a growing strip or an unproved GE2 assumption. -/
theorem no_white_only_tail {T u:Nat} (hu:T≤u)
    (alt:∀t≥T,cell (t+1) 0= !cell t 0)
    (A:marker u=true) (white:∀t≥u,marker t=true→cell t 0=false):False:=by
  have hcentre:EventuallyPeriodic center:=⟨T,2,by decide,alt_center_period alt⟩
  obtain ⟨U,H⟩:=white_only_forces_period_eight hu alt A white
  exact marker_not_eventuallyPeriodic hcentre ⟨U,8,by decide,H⟩

/-- Both marker phases, not just white, must occur arbitrarily late
if the actual singleton centre eventually alternates. -/
theorem black_marker_cofinal {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0):
    ∀a,∃t≥a,marker t=true ∧ cell t 0=true:=by
  intro a
  apply Classical.byContradiction
  intro N
  obtain ⟨u,hu,A,W⟩:=white_marker_cofinal alt (max T a)
  apply no_white_only_tail (T:=T) (u:=u) (by omega) alt A
  intro t ht H
  cases E:cell t 0
  · rfl
  · exact False.elim (N ⟨t,by omega,H,E⟩)

theorem cofinal_white_black_crosses {T:Nat}
    (alt:∀t≥T,cell (t+1) 0= !cell t 0):
    ∀a,∃u k,a≤u ∧ (k=5∨k=9) ∧
      marker u=true ∧ cell u 0=false ∧
      marker (u+k)=true ∧ cell (u+k) 0=true ∧
      (∀j,0<j→j<k→marker (u+j)=false):=
  black_cofinal_forces_crosses alt (black_marker_cofinal alt)

end Ruliology.CellularAutomata.Rule30WhiteOnlyCollapse

namespace Ruliology.CellularAutomata.Rule30WhiteOnlyCollapse
open Rule30EastMarkerReturns
open Rule30Jen (cell)
open Rule30MarkerDecoder (marker marker_defect)

def nodeAt (u k:Nat):Nat:=strip (u+4*k)/4

structure Prefix (u N:Nat):Prop where
  read : ∀k≤N, hit (4*nodeAt u k)=marker (u+4*k)
  bound : ∀k≤N, rank (nodeAt u k)≤13
  trans : ∀k<N, rank (nodeAt u k)≤rank (nodeAt u (k+1)) ∧
    (rank (nodeAt u k)=rank (nodeAt u (k+1))→
      cycling (nodeAt u k)=cycling (nodeAt u (k+1)) ∧
        hit (4*nodeAt u (k+1))=(hit (4*nodeAt u k) ^^ cycling (nodeAt u k)))
  off : ∀t,u≤t→t≤u+4*N→t%4≠u%4→marker t=false

theorem finite_white_prefix (u N:Nat)
    (alt:∀t≥u,cell (t+1) 0= !cell t 0)
    (A:marker u=true)
    (white:∀t,u≤t→t≤u+4*N→marker t=true→cell t 0=false):
    Prefix u N:=by
  have off (t:Nat) (lo:u≤t) (hi:t≤u+4*N) (ne:t%4≠u%4):marker t=false:=by
    cases E:marker t
    · rfl
    · have R:marker (u+(t-u))=true:=by rwa [show u+(t-u)=t by omega]
      have D:=white_interval_residue (t-u) u alt A R
        (fun s a b M=>white s a (by omega) M)
      exact False.elim (ne (by omega))
  have W:=white u (by omega) (by omega) A
  have C0 (k:Nat):cell (u+4*k) 0=false:=by
    rw [alt_phase u alt (4*k),W]
    unfold phase;rw [show (4*k)%2=0 by omega];rfl
  have C1 (k:Nat):cell (u+4*k+1) 0=true:=by rw [alt _ (by omega),C0];rfl
  have C2 (k:Nat):cell (u+4*k+2) 0=false:=by
    rw [show u+4*k+2=u+4*k+1+1 by omega,alt _ (by omega),C1];rfl
  have C3 (k:Nat):cell (u+4*k+3) 0=true:=by
    rw [show u+4*k+3=u+4*k+2+1 by omega,alt _ (by omega),C2];rfl
  have S (k:Nat) (hk:k≤N):cell (u+4*k) 1=false ∧ cell (u+4*k) 2=false:=by
    induction k with
    | zero=>
      simp only [Nat.mul_zero,Nat.add_zero]
      simp only [marker,Rule30MarkerDecoder.mark,Bool.and_eq_true,Bool.not_eq_true'] at A
      exact ⟨A.1.1,A.1.2⟩
    | succ k ih=>
      have R:=white_four_step (u+4*k) (C0 k) (C1 k) (C2 k) (C3 k)
        (ih (by omega)).1 (ih (by omega)).2
        (off _ (by omega) (by omega) (by omega))
      simpa only [show u+4*(k+1)=u+4*k+4 by omega] using R.2.2.2
  have D (k:Nat) (hk:k≤N):4*nodeAt u k=strip (u+4*k):=strip_four_div _ (S k hk).1 (S k hk).2
  have B (k:Nat):nodeAt u k<512:=by
    have H:=strip_lt (u+4*k)
    unfold nodeAt;omega
  refine ⟨fun k hk=>by rw [D k hk,hit_strip],fun k _=>rank_bound _ (B k),?_,off⟩
  intro k hk
  let t:=u+4*k
  have P:=actual_block t (C0 k) (C1 k) (C2 k) (C3 k) (S k (by omega)).1 (S k (by omega)).2
  dsimp only at P
  have ok:allowed (strip t/4) (cell t 12) (cell (t+1) 12) (cell (t+2) 12)=true:=by
    unfold allowed
    rw [P.1,P.2.1,P.2.2.1,hit_strip,hit_strip,hit_strip,
      off _ (by dsimp [t];omega) (by dsimp [t];omega) (by dsimp [t];omega),
      off _ (by dsimp [t];omega) (by dsimp [t];omega) (by dsimp [t];omega),
      off _ (by dsimp [t];omega) (by dsimp [t];omega) (by dsimp [t];omega)]
    rfl
  have H:=cert (nodeAt u k) (B k) (cell t 12) (cell (t+1) 12) (cell (t+2) 12) (cell (t+3) 12) ok
  dsimp only at H
  have E:target (nodeAt u k) (cell t 12) (cell (t+1) 12) (cell (t+2) 12) (cell (t+3) 12)=nodeAt u (k+1):=by
    unfold target
    change b4 (strip t/4) (cell t 12) (cell (t+1) 12) (cell (t+2) 12) (cell (t+3) 12)/4=nodeAt u (k+1)
    rw [P.2.2.2]
    unfold nodeAt t
    rw [show u+4*k+4=u+4*(k+1) by omega]
  rw [E] at H
  exact H.2.2

theorem prefix_rank_mono {u N:Nat} (P:Prefix u N)
    (i j:Nat) (hij:i≤j) (hj:j≤N):rank (nodeAt u i)≤rank (nodeAt u j):=by
  have H (d:Nat) (hd:i+d≤N):rank (nodeAt u i)≤rank (nodeAt u (i+d)):=by
    induction d with
    | zero=>simp
    | succ d ih=>exact Nat.le_trans (ih (by omega)) (P.trans _ (by omega)).1
  have E:=H (j-i) (by omega)
  rwa [show i+(j-i)=j by omega] at E

/-- A rank plateau forces lag-eight periodicity on all reads whose
two endpoints lie inside the plateau. -/
theorem plateau_marker {u N:Nat} (P:Prefix u N)
    (k l:Nat) (_kl:k≤l) (hl:l≤N)
    (E:rank (nodeAt u k)=rank (nodeAt u l))
    (t:Nat) (ht:u+4*k≤t) (hv:t+8≤u+4*l):
    marker (t+8)=marker t:=by
  have eq (j:Nat) (lo:k≤j) (hi:j≤l):
      rank (nodeAt u j)=rank (nodeAt u k):=by
    have A:=prefix_rank_mono P k j lo (by omega)
    have B:=prefix_rank_mono P j l hi hl
    omega
  by_cases H:t%4=u%4
  · let j:=(t-u)/4
    have V:t=u+4*j:=by dsimp [j];omega
    have jlo:k≤j:=by omega
    have jhi:j+2≤l:=by omega
    have U:rank (nodeAt u j)=rank (nodeAt u (j+1)):=
      (eq j jlo (by omega)).trans (eq (j+1) (by omega) (by omega)).symm
    have F:rank (nodeAt u (j+1))=rank (nodeAt u (j+1+1)):=
      (eq (j+1) (by omega) (by omega)).trans (eq (j+1+1) (by omega) (by omega)).symm
    obtain ⟨C,Q⟩:=(P.trans j (by omega)).2 U
    obtain ⟨_,R⟩:=(P.trans (j+1) (by omega)).2 F
    rw [V,show u+4*j+8=u+4*(j+1+1) by omega,
      ←P.read (j+1+1) (by omega),←P.read j (by omega),R,Q,←C]
    have X (a b:Bool):((a^^b)^^b)=a:=by cases a <;> cases b <;> rfl
    exact X _ _
  · rw [P.off t (by omega) (by omega) H,P.off (t+8) (by omega) (by omega) (by omega)]

/-- `Rule30MarkerDecoder.marker_defect` at lag eight forces a strict rank
increase in every sufficiently long aligned window. -/
theorem rank_must_rise {u N:Nat} (P:Prefix u N)
    (alt:∀t≥u,cell (t+1) 0= !cell t 0)
    (k l:Nat) (kl:k≤l) (hl:l≤N)
    (span:2*(u+4*k)+64≤u+4*l):
    rank (nodeAt u k)<rank (nodeAt u l):=by
  have H:=prefix_rank_mono P k l kl hl
  by_cases E:rank (nodeAt u k)=rank (nodeAt u l)
  · obtain ⟨t,ht,ht2,neq⟩:=marker_defect (T:=u) (P:=2) (by decide)
      (alt_center_period alt) (a:=u+4*k) (by omega) (q:=8) (by decide)
    rw [show Nat.lcm 2 8=8 by decide] at ht2
    exact False.elim (neq (plateau_marker P k l kl hl E t ht (by omega)).symm)
  · omega

def cuts (C:Nat):Nat→Nat
  | 0=>0
  | n+1=>2*cuts C n+C

theorem cuts_formula (C n:Nat):cuts C n+C=C*2^n:=by
  induction n with
  | zero=>simp [cuts]
  | succ n ih=>
    rw [cuts,Nat.pow_succ,←Nat.mul_assoc,←ih]
    omega

theorem cuts_mono (C i j:Nat) (h:i≤j):cuts C i≤cuts C j:=by
  have H (d:Nat):cuts C i≤cuts C (i+d):=by
    induction d with
    | zero=>simp
    | succ d ih=>
      rw [show i+(d+1)=i+d+1 by omega,cuts]
      omega
  have E:=H (j-i)
  rwa [show i+(j-i)=j by omega] at E

/-- Quantitative black-phase recurrence. A white-only interval
cannot survive fourteen doubling windows: the fixed graph has rank
at most thirteen. The bound is structural, not a time cutoff. -/
theorem black_marker_window {T a:Nat} (ha:T≤a)
    (alt:∀t≥T,cell (t+1) 0= !cell t 0):
    ∃t,a≤t ∧ t<16384*(8*a+243) ∧ marker t=true ∧ cell t 0=true:=by
  obtain ⟨u,hu,hu2,A,W⟩:=white_marker_window ha alt
  let C:=(u+3)/4+16
  let N:=cuts C 14
  have K:=cuts_formula C 14
  change cuts C 14+C=C*16384 at K
  have Cb:4*C≤u+67:=by dsimp [C];omega
  have Vb:u+4*N<16384*(8*a+243):=by dsimp [N];omega
  apply Classical.byContradiction
  intro no
  have white:∀t,u≤t→t≤u+4*N→marker t=true→cell t 0=false:=by
    intro t ht htv H
    cases E:cell t 0
    · rfl
    · exact False.elim (no ⟨t,by omega,by omega,H,E⟩)
  have P:=finite_white_prefix u N (fun t h=>alt t (by omega)) A white
  have rising (i:Nat) (hi:i<14):
      rank (nodeAt u (cuts C i))<rank (nodeAt u (cuts C (i+1))):=by
    apply rank_must_rise P (fun t h=>alt t (by omega))
      (cuts C i) (cuts C (i+1)) (cuts_mono C i (i+1) (by omega))
      (cuts_mono C (i+1) 14 (by omega))
    rw [cuts]
    dsimp [C]
    omega
  have lower (i:Nat) (hi:i≤14):i≤rank (nodeAt u (cuts C i)):=by
    induction i with
    | zero=>omega
    | succ i ih=>have R:=rising i (by omega);have L:=ih (by omega);omega
  have L:=lower 14 (by omega)
  have B:=P.bound N (by omega)
  change rank (nodeAt u (cuts C 14))≤13 at B
  omega
end Ruliology.CellularAutomata.Rule30WhiteOnlyCollapse
