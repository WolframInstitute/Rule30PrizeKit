module

public import Ruliology.CellularAutomata.Rule30AllReturnMarkerBridge

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-
Exact origin-aware high-band reduction of the dyadic Newton lag charge.
Uses the actual singleton clock, not a new bounded-age calculation.
-/
namespace Ruliology.CellularAutomata.Rule30LagHighBand
open Rule30Jen (cell cell_eq_false_of_lt)
open Rule30Diagonals (R D)
open Rule30MahlerLucasEastAlgebra (eval binom2 degree_outside)
open Rule30DyadicBandCrossing (chargeSupport chargeSupport_read chargeSupport_nodup difs_eval_at_zero
  explicit_period_two_clock highBand highBand_mem high_band_eval centreCharge first_charge_member)
open Rule30AllReturnMarkerBridge (rawLagCharge raw_lag_exact eval_parity_count dyadic_lag_both_phases)
open Rule30DifferenceOrder (difs)

private theorem difs_zero_prefix (f:Nat→Bool) (b t:Nat)
    (H:∀v,t≤v→v≤t+b→f v=false):difs b f t=false:=by
  induction b generalizing t with
  | zero=>exact H t (by omega) (by omega)
  | succ b ih=>
    change (difs b f (t+1) ^^ difs b f t)=false
    rw [ih (t+1) (fun v lo hi=>H v (by omega) (by omega)),
      ih t (fun v lo hi=>H v lo (by omega))]
    rfl

/-- All west depths strictly before ray eight have no two-tick
translation charge; outside the cone both readings are zero. -/
theorem charge_zero_before_eight (k t:Nat) (hk:8≤k) (ht:2*t<k+8):
    eval (chargeSupport 1 k) t=false:=by
  rw [chargeSupport_read]
  change (R (k+4) (t+2) ^^ R k t)=false
  by_cases outside:2*t<k
  · unfold R
    rw [cell_eq_false_of_lt _ _ (by omega),cell_eq_false_of_lt _ _ (by omega)]
    rfl
  · let j:=2*t-k
    have hj:j<8:=by dsimp [j];omega
    have A:R k t=D j t:=by unfold R D;congr 1;dsimp [j];omega
    have B:R (k+4) (t+2)=D j (t+2):=by unfold R D;congr 1;dsimp [j];omega
    rw [A,B,explicit_period_two_clock.1 j hj t (by omega)]
    cases D j t <;> rfl

/-- Uniform lower bound on every member of the charge support,
including odd diagonal indices (not only the exact even minimum). -/
theorem charge_origin_lower {k b:Nat} (hk:8≤k) (H:b∈chargeSupport 1 k):
    k+8≤2*b:=by
  by_cases L:2*b<k+8
  · have Z:=difs_zero_prefix (eval (chargeSupport 1 k)) b 0
      (fun v _ hv=>charge_zero_before_eight k v hk (by omega))
    rw [difs_eval_at_zero _ (chargeSupport_nodup _ _) _,show (decide (b∈chargeSupport 1 k):Bool)=true by simp [H]] at Z
    cases Z
  · omega

/-- A raw list retains duplicates, but every individual entry lies
beyond the origin-implied rank threshold. -/
theorem raw_origin_lower {h t b:Nat} (ht:8≤t) (M:b∈rawLagCharge h t):
    t+8≤2*b+2^h:=by
  have hp : (0:Nat)<2^h:=Nat.two_pow_pos h
  unfold rawLagCharge at M
  simp only [List.mem_append] at M
  rcases M with (M|M)|M
  · have L:=charge_origin_lower ht M
    omega
  · have L:=charge_origin_lower (by omega : 8≤t+2^h) M
    omega
  · have E:2^h+b∈chargeSupport 1 (t+2^h):=(highBand_mem _ _ _).mp M
    have L:=charge_origin_lower (by omega : 8≤t+2^h) E
    omega

/-- For any even diagonal t=2q and dyadic lag H=2d, the raw
minimum is attained exactly at q+4-d by the translated later
charge, strictly before either unshifted list. -/
theorem raw_even_minimum {h q d:Nat} (H:2^h=2*d)
    (hd:0<d) (hq:4≤q) (hqd:d≤q):
    let b:=q+4-d
    b∈highBand (2^h) (chargeSupport 1 (2*q+2^h)) ∧
    b∉chargeSupport 1 (2*q) ∧
    b∉chargeSupport 1 (2*q+2^h) ∧
    ∀a∈rawLagCharge h (2*q),b≤a:=by
  dsimp only
  have P:=first_charge_member q hq
  have Q:=first_charge_member (q+d) (by omega)
  have J:2*q+2^h=2*(q+d):=by omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [highBand_mem,J,H]
    rw [show 2*d+(q+4-d)=q+d+4 by omega]
    exact Q.1
  · intro E
    have L:=P.2 _ E
    omega
  · intro E
    rw [J] at E
    have L:=Q.2 _ E
    omega
  · intro a M
    have L:=raw_origin_lower (by omega : 8≤2*q) M
    omega

/-- If the lag fits in the dyadic block with the eight-cell origin
allowance, every low-band coefficient is invisible to Lucas.
This holds for both phases and does not assume alternation. -/
theorem raw_high_band {m h r:Nat} (N:8≤2^m) (hr:r<2^m)
    (buffer:r+2^h<2^m+8):
    eval (rawLagCharge h (2^m+r)) (2^m+r) =
      eval (highBand (2^m) (rawLagCharge h (2^m+r))) r:=by
  apply high_band_eval m r _ hr
  intro b M
  have Z:=raw_origin_lower (by omega : 8≤2^m+r) M
  omega

/-- In particular, lag eight never needs any rank below the highest
power of two in t, at ANY date t≥8. -/
theorem lag8_full_block (m r:Nat) (N:8≤2^m) (hr:r<2^m):
    (centreCharge (2^m+r) ^^ centreCharge (2^m+r+8))=
      eval (highBand (2^m) (rawLagCharge 3 (2^m+r))) r:=by
  rw [←show eval (rawLagCharge 3 (2^m+r)) (2^m+r)=
    (centreCharge (2^m+r) ^^ centreCharge (2^m+r+8)) from raw_lag_exact 3 _]
  exact raw_high_band N hr (by change r+8<2^m+8;omega)


open Rule30DyadicBandCrossing (support eval_support_R difs_eval_highBand)
open Rule30DifferenceOrder (difs_shift difs_xor difs_two_pow)

private theorem list_eval_append (xs ys:List Nat) (t:Nat):
    eval (xs++ys) t=(eval xs t ^^ eval ys t):=by
  induction xs with
  | nil=>simp [eval]
  | cons a xs ih=>
    simp only [List.cons_append,eval,ih]
    cases binom2 t a <;> cases eval xs t <;> cases eval ys t <;> rfl

/-- The raw list represents the full translated charge trace,
not just its value at the central evaluation date. -/
theorem raw_trace (h k v:Nat):
    eval (rawLagCharge h k) v=
    ((R (k+4) (v+2) ^^ R k v) ^^
      (R (k+2^h+4) (v+2^h+2) ^^ R (k+2^h) (v+2^h))):=by
  unfold rawLagCharge
  rw [list_eval_append,list_eval_append,←difs_eval_highBand,difs_two_pow]
  change ((eval (chargeSupport 1 k) v ^^ eval (chargeSupport 1 (k+2^h)) v) ^^
    (eval (chargeSupport 1 (k+2^h)) (v+2^h) ^^ eval (chargeSupport 1 (k+2^h)) v))=_
  rw [chargeSupport_read,chargeSupport_read,chargeSupport_read]
  generalize (R (k+2*2^1) (v+2^1) ^^ R k v)=a
  generalize (R (k+2^h+2*2^1) (v+2^h+2^1) ^^ R (k+2^h) (v+2^h))=b
  generalize (R (k+2^h+2*2^1) (v+2^1) ^^ R (k+2^h) v)=c
  change ((a ^^ c) ^^ (b ^^ c))=(a ^^ b)
  cases a <;> cases b <;> cases c <;> rfl

private theorem projected_read (N k b v:Nat):
    difs N (fun u=>R k (u+b)) v=eval (highBand N (support k)) (v+b):=by
  rw [difs_shift]
  change difs N (R k) (v+b)=_
  rw [←show eval (support k)=R k from funext (eval_support_R k),difs_eval_highBand]

/-- Every projected lag read uses just four actual right-diagonal
supports. The offsets are exactly the two translations composing
the lag and the original charge. -/
theorem projected_four (N h k v:Nat):
    eval (highBand N (rawLagCharge h k)) v =
      ((eval (highBand N (support (k+4))) (v+2) ^^ eval (highBand N (support k)) v) ^^
       (eval (highBand N (support (k+2^h+4))) (v+2^h+2) ^^
        eval (highBand N (support (k+2^h))) (v+2^h))):=by
  rw [←difs_eval_highBand,show eval (rawLagCharge h k)=_ from funext (raw_trace h k)]
  rw [difs_xor,difs_xor,difs_xor]
  change ((difs N (fun u=>R (k+4) (u+2)) v ^^ difs N (R k) v) ^^
    (difs N (fun u=>R (k+2^h+4) (u+2^h+2)) v ^^
      difs N (fun u=>R (k+2^h) (u+2^h)) v))=_
  rw [projected_read N (k+4) 2 v,
    show difs N (R k) v=eval (highBand N (support k)) v from by
      simpa only [Nat.add_zero] using projected_read N k 0 v]
  rw [show (fun u=>R (k+2^h+4) (u+2^h+2))=(fun u=>R (k+2^h+4) (u+(2^h+2))) by
    funext u;congr 1]
  rw [projected_read N (k+2^h+4) (2^h+2) v,projected_read N (k+2^h) (2^h) v]
  rw [Nat.add_assoc v]

/-- Exact full-block lag-eight formula with four supports U_t,
U_{t+4}, U_{t+8}, U_{t+12}; no degree below N=2^m enters,
even if the later read crosses the next dyadic seam. -/
theorem lag8_four_supports (m r:Nat) (N:8≤2^m) (hr:r<2^m):
    let t:=2^m+r
    (centreCharge t ^^ centreCharge (t+8))=
      ((eval (highBand (2^m) (support (t+4))) (r+2) ^^ eval (highBand (2^m) (support t)) r) ^^
        (eval (highBand (2^m) (support (t+12))) (r+10) ^^ eval (highBand (2^m) (support (t+8))) (r+8))):=by
  dsimp only
  rw [lag8_full_block m r N hr,projected_four]

/-- Under alternation, each dyadic block from N≥8 has a nonzero
lag-eight high-band parity for each central phase, either inside
that block or in the first eleven dates of the next. -/
theorem lag8_block_or_spill {T m:Nat} (N:8≤2^m) (late:T≤2^m)
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (p:Bool):
    (∃r,r<2^m∧cell (2^m+r) 0=p∧
      eval (highBand (2^m) (rawLagCharge 3 (2^m+r))) r=true) ∨
    (∃r,r<11∧cell (2^(m+1)+r) 0=p∧
      eval (highBand (2^(m+1)) (rawLagCharge 3 (2^(m+1)+r))) r=true):=by
  obtain ⟨s,lo,hi,C,D⟩:=dyadic_lag_both_phases (h:=3) (a:=2^m) (by decide) late alt p
  have H:eval (rawLagCharge 3 s) s=true:=(eval_parity_count _ _).mpr D
  have high:s<2*2^m+11:=by
    change s+8<2*2^m+2*8+3 at hi;omega
  by_cases L:s<2*2^m
  · let r:=s-2^m
    have E:2^m+r=s:=by dsimp [r];omega
    refine Or.inl ⟨r,by omega,by rwa [E],?_⟩
    rw [←raw_high_band N (by omega : r<2^m) (by change r+8<2^m+8;omega),E]
    exact H
  · have N2:2^(m+1)=2*2^m:=by rw [Nat.pow_succ,Nat.mul_comm]
    let r:=s-2^(m+1)
    have E:2^(m+1)+r=s:=by dsimp [r];omega
    have hr:r<11:=by dsimp [r];omega
    refine Or.inr ⟨r,hr,by rwa [E],?_⟩
    rw [←raw_high_band (by omega : 8≤2^(m+1)) (by omega : r<2^(m+1))
      (by change r+8<2^(m+1)+8;omega),E]
    exact H


def clippedHigh (N r:Nat) (xs:List Nat):List Nat:=
  (xs.filter fun a=>decide (N≤a∧a≤N+r)).map (fun a=>a-N)

theorem clip_high_exact (N r:Nat) (xs:List Nat):
    eval (highBand N xs) r=eval (clippedHigh N r xs) r:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    by_cases L:N≤a
    · by_cases U:a≤N+r
      · simp [highBand,clippedHigh,L,U,eval] at ih ⊢
        exact ih
      · have Z:binom2 r (a-N)=false:=degree_outside (by omega)
        simp [highBand,clippedHigh,L,U,eval,Z] at ih ⊢
        exact ih
    · simpa [highBand,clippedHigh,L] using ih

/-- Only ranks N..t+10 in the four genuine supports can be read,
with smaller caps t,t+2,t+8 for the other three parents. -/
theorem lag8_clipped (m r:Nat) (N:8≤2^m) (hr:r<2^m):
    let t:=2^m+r
    (centreCharge t ^^ centreCharge (t+8))=
      ((eval (clippedHigh (2^m) (r+2) (support (t+4))) (r+2) ^^
          eval (clippedHigh (2^m) r (support t)) r) ^^
        (eval (clippedHigh (2^m) (r+10) (support (t+12))) (r+10) ^^
          eval (clippedHigh (2^m) (r+8) (support (t+8))) (r+8))):=by
  dsimp only
  rw [lag8_four_supports m r N hr]
  simp only [clip_high_exact]

end Ruliology.CellularAutomata.Rule30LagHighBand
