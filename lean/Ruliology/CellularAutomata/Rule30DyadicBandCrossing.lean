module

public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra
public import Ruliology.CellularAutomata.Rule30LeftReset
public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30DifferenceOrder

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! Exact high-band Newton extraction on the actual singleton.
No simulated width or time horizon is involved. -/
namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals Rule30FiniteDiagonals

private theorem eq_bool_of_true_iff {a b:Bool} (h:a=true↔b=true):a=b:=by
  cases a <;> cases b <;> simp_all

/-- Adding the same leading bit to the evaluation time and the
coefficient index removes that bit from the Lucas test. -/
theorem high_basis (n r a:Nat) (hr:r<2^n) (ha:2^n≤a):
    binom2 (2^n+r) a=binom2 r (a-2^n) := by
  by_cases cap:a<2^n+2^n
  · let b:=a-2^n
    have hb:b<2^n:=by dsimp [b];omega
    have ae:a=2^n*1+b:=by dsimp [b];omega
    have te:2^n+r=2^n*1+r:=by simp
    apply eq_bool_of_true_iff
    rw [ae,te,show 2^n*1+b-2^n=b by omega,subset_bits,subset_bits]
    change (∀i,(2^n*1+b).testBit i=true→(2^n*1+r).testBit i=true) ↔
      ∀i,b.testBit i=true→r.testBit i=true
    constructor
    · intro h i hi
      have ilt:i<n:=by
        by_cases c:i<n
        · exact c
        · have hb':b<2^i:=Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_lt_two_pow hb'] at hi
          cases hi
      have H:=h i
      rw [Nat.testBit_two_pow_mul_add 1 hb, Nat.testBit_two_pow_mul_add 1 hr,
        ite_eq_left ilt,ite_eq_left ilt] at H
      exact H hi
    · intro h i hi
      by_cases ilt:i<n
      · rw [Nat.testBit_two_pow_mul_add 1 hb,ite_eq_left ilt] at hi
        rw [Nat.testBit_two_pow_mul_add 1 hr,ite_eq_left ilt]
        exact h i hi
      · rw [Nat.testBit_two_pow_mul_add 1 hb,ite_eq_right ilt] at hi
        rwa [Nat.testBit_two_pow_mul_add 1 hr,ite_eq_right ilt]
  · rw [degree_outside (show 2^n+r<a by omega),degree_outside (show r<a-2^n by omega)]

def highBand (N:Nat) (xs:List Nat):List Nat:=
  (xs.filter fun a=>decide (N≤a)).map (fun a=>a-N)

/-- All low-support coefficients are invisible in a short phase at
the start of the next dyadic block, provided their light-cone lower
bound excludes every submask of the phase. -/
theorem high_band_eval (n r:Nat) (xs:List Nat) (hr:r<2^n)
    (low:∀a∈xs,r<a):
    eval xs (2^n+r)=eval (highBand (2^n) xs) r := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have er:=ih (fun b hb=>low b (List.mem_cons_of_mem _ hb))
    by_cases h:2^n≤a
    · simp only [highBand,List.filter_cons,h,decide_true,ite_true,List.map_cons,eval]
      rw [high_basis n r a hr h]
      exact congrArg (xor (binom2 r (a-2^n))) er
    · have lo:r<a:=low a List.mem_cons_self
      have z:binom2 (2^n+r) a=false:=by
        rw [Nat.add_comm,basis_period n r a (by omega)]
        exact degree_outside lo
      simp only [highBand,List.filter_cons,h,decide_false,eval]
      rw [z]
      simpa [highBand] using er

private theorem seed_right (p:Int) (h:0<p):Rule30Realization.seed p=false:=by
  simp [Rule30Realization.seed,show p≠0 by omega]
private theorem seed_left (p:Int) (h:p<0-(0:Nat)):Rule30Realization.seed p=false:=by
  simp [Rule30Realization.seed,show p≠0 by omega]

def support (k:Nat):List Nat:=U Rule30Realization.seed 0 k
def band (n k:Nat):List Nat:=highBand (2^n) (support k)
def read (n k r:Nat):Bool:=eval (band n k) r

/-- The actual singleton's east-moving diagonal at time 2^n+r
has exclusively a translated high-band readout whenever k>2r.
The bound comes from the true single black origin, not from a
chosen computational cutoff. -/
theorem singleton_high_read (n r k:Nat) (hr:r<2^n) (far:2*r<k):
    R k (2^n+r)=read n k r := by
  have E:=diagonal_recurrence Rule30Realization.seed 0 seed_right (2^n+r) k
  have H:=high_band_eval n r (support k) hr (fun a ha=>by
    have K:=support_lower Rule30Realization.seed 0 0 seed_left k a ha
    omega)
  change eval (support k) (2^n+r)=Rd Rule30Realization.seed 0 k (2^n+r) at E
  have eq:Rd Rule30Realization.seed 0 k (2^n+r)=R k (2^n+r):=by
    simp [Rd,R,Rule30Realization.evol_seed]
  rw [eq] at E
  exact E.symm.trans H

/-- The three local defect checks on a west-moving ray through a
dyadic centre crossing can be written entirely in the high band
of the genuine right-diagonal Newton supports. -/
theorem crossing_reads (n r:Nat) (hn:1≤n) (hr:r<2^n):
    D (2^n-1) (2^n+r)=read n (2^n+2*r+1) r ∧
    D (2^n) (2^n+r)=read n (2^n+2*r) r ∧
    D (2^n+1) (2^n+r)=read n (2^n+2*r-1) r := by
  have hp:2≤2^n:=by
    have H:=Nat.pow_le_pow_right (by decide:0<2) hn
    exact H
  refine ⟨?_,?_,?_⟩
  · rw [←singleton_high_read n r (2^n+2*r+1) hr (by omega)]
    unfold D R
    congr 1 <;> omega
  · rw [←singleton_high_read n r (2^n+2*r) hr (by omega)]
    unfold D R
    congr 1 <;> omega
  · rw [←singleton_high_read n r (2^n+2*r-1) hr (by omega)]
    unfold D R
    congr 1 <;> omega

/-- The local AND criterion is exactly a relation between three
high-band support evaluations at the same low phase. -/
theorem and_crossing_iff (n r:Nat) (hn:1≤n) (hr:r<2^n):
    (D (2^n-1) (2^n+r)=(D (2^n) (2^n+r)&&D (2^n+1) (2^n+r))) ↔
    read n (2^n+2*r+1) r=(read n (2^n+2*r) r&&read n (2^n+2*r-1) r) := by
  obtain ⟨a,b,c⟩:=crossing_reads n r hn hr
  rw [a,b,c]

private theorem sym_preserves_nodup (xs ys:List Nat) (h:ys.Nodup):(sym xs ys).Nodup:=by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    unfold sym toggle
    split
    · exact ih.erase _
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

private theorem orMul_nodup (xs ys:List Nat):(orMul xs ys).Nodup:=by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons a xs ih=>exact sym_preserves_nodup _ _ ih

private theorem shifted_nodup {xs:List Nat} (h:xs.Nodup):(xs.map (·+1)).Nodup:=by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons a xs ih=>
    refine List.nodup_cons.mpr ⟨?_,ih (List.nodup_cons.mp h).2⟩
    intro conflict
    obtain ⟨b,hb,e⟩:=List.mem_map.mp conflict
    change b+1=a+1 at e
    exact (List.nodup_cons.mp h).1 (show a∈xs by rwa [show a=b by omega])

theorem support_nodup (k:Nat):(support k).Nodup:=by
  unfold support
  cases k with
  | zero=>change (constant (Rule30Realization.seed 0)).Nodup; unfold constant; split <;> decide
  | succ k=>
    cases k with
    | zero=>
      unfold U
      apply sym_preserves_nodup
      apply shifted_nodup; change (constant (Rule30Realization.seed 0)).Nodup; unfold constant; split <;> decide
    | succ k=>
      unfold U
      apply sym_preserves_nodup
      apply shifted_nodup
      unfold combined
      exact sym_preserves_nodup _ _ (orMul_nodup _ _)

private theorem highBand_nodup (N:Nat) {xs:List Nat} (h:xs.Nodup):(highBand N xs).Nodup:=by
  induction xs with
  | nil=>exact List.nodup_nil
  | cons a xs ih=>
    have H:=List.nodup_cons.mp h
    by_cases cap:N≤a
    · simp only [highBand,List.filter_cons,cap,decide_true,ite_true,List.map_cons]
      refine List.nodup_cons.mpr ⟨?_,ih H.2⟩
      intro c
      obtain ⟨b,hb,e⟩:=List.mem_map.mp c
      obtain ⟨mem,hbN⟩:=List.mem_filter.mp hb
      have nb:N≤b:=of_decide_eq_true hbN
      exact H.1 (show a∈xs by rwa [show a=b by omega])
    · simpa [highBand,cap] using ih H.2

theorem highBand_mem (N a:Nat) (xs:List Nat) :
    a∈highBand N xs ↔ N+a∈xs := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩:=List.mem_map.mp h
    obtain ⟨mem,hbN⟩:=List.mem_filter.mp hb
    have cap:N≤b:=of_decide_eq_true hbN
    rwa [show N+a=b by omega]
  · intro h
    apply List.mem_map.mpr
    exact ⟨N+a,List.mem_filter.mpr ⟨h,by simp⟩,by omega⟩

private theorem eval_indicator (xs:List Nat) (h:xs.Nodup) (t a:Nat)
    (basis:∀i∈xs,binom2 t i=decide (i=a)):
    eval xs t=decide (a∈xs) := by
  induction xs with
  | nil=>rfl
  | cons b xs ih=>
    have H:=List.nodup_cons.mp h
    rw [eval,basis b List.mem_cons_self,ih H.2 (fun i hi=>basis i (List.mem_cons_of_mem _ hi))]
    by_cases e:b=a
    · subst b
      simp [H.1]
    · simp [e,Ne.symm e,List.mem_cons]

private theorem eval_two_indicators (xs:List Nat) (h:xs.Nodup) (t a b:Nat)
    (ne:a≠b) (basis:∀i∈xs,binom2 t i=decide (i=a∨i=b)):
    eval xs t=xor (decide (a∈xs)) (decide (b∈xs)) := by
  induction xs with
  | nil=>rfl
  | cons k ks ih=>
    have H:=List.nodup_cons.mp h
    rw [eval,basis k List.mem_cons_self,ih H.2 (fun i hi=>basis i (List.mem_cons_of_mem _ hi))]
    by_cases A:k=a
    · subst k
      simp [H.1,ne,Ne.symm ne,List.mem_cons]
    · by_cases B:k=b
      · subst k
        simp [H.1,ne,Ne.symm ne,List.mem_cons]
      · simp [A,B,Ne.symm A,Ne.symm B,List.mem_cons]

def coeff (n k r:Nat):Bool:=decide (2^n+r∈support k)

theorem read_zero (n k:Nat):read n k 0=coeff n k 0:=by
  unfold read band coeff
  rw [eval_indicator _ (highBand_nodup _ (support_nodup k)) 0 0]
  · simp [highBand_mem]
  · intro i hi
    by_cases z:i=0
    · subst i; exact diagonal_unit _
    · rw [degree_outside (show 0<i by omega)]
      simp [z]

theorem read_power_two (n k m:Nat):read n k (2^m)=xor (coeff n k 0) (coeff n k (2^m)):=by
  unfold read band coeff
  rw [eval_two_indicators _ (highBand_nodup _ (support_nodup k)) (2^m) 0 (2^m)
    (by have := Nat.two_pow_pos m;omega)]
  · simp [highBand_mem]
  · intro i hi
    apply eq_bool_of_true_iff
    rw [power_two_support,decide_eq_true_eq]

/-- At the three crossing phases r=0,1,2 only two distinct Newton
indices per diagonal are needed. No lower rank enters. -/
theorem crossing_three_exact_read (n k:Nat):
    read n k 0=coeff n k 0 ∧
    read n k 1=xor (coeff n k 0) (coeff n k 1) ∧
    read n k 2=xor (coeff n k 0) (coeff n k 2) := by
  exact ⟨read_zero n k,read_power_two n k 0,read_power_two n k 1⟩

/-- The order-one delta identity is the exact AND test.
Replay the previously established local obstruction in this file
to make the algebraic criterion standalone. -/
theorem and_to_delta {j t:Nat} (hj:1≤j)
    (h:D (j-1) t=(D j t && D (j+1) t)):
    D (j+1) (t+1)=xor (D j t) (D (j+1) t) := by
  have E:=D_step (j-1) t
  rw [show j-1+2=j+1 by omega,show j-1+1=j by omega,h] at E
  cases a:D j t <;> cases b:D (j+1) t <;> simpa [a,b] using E

theorem three_and_obstruction {T j:Nat} (hj:1≤j) (late:T≤j)
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0)
    (A:∀r≤2,D (j-1) (j+r)=(D j (j+r)&&D (j+1) (j+r))) : False := by
  have H (r:Nat) (hr:r≤2):D (j+1) (j+r+1)=xor (D j (j+r)) (D (j+1) (j+r)):=
    and_to_delta hj (A r hr)
  have f:D (j+1) (j+1)≠D j j:=by
    have e:=alt j late
    rwa [center_eq_D j,center_eq_D (j+1)] at e
  have black:D (j+1) j=true:=by
    have E:=H 0 (by decide)
    simp only [Nat.add_zero] at E
    cases b:D (j+1) j
    · rw [b] at E
      cases a:D j j <;> exact False.elim (f (by simpa [a] using E))
    · rfl
  have e0:D (j+1) (j+1)=D (j+2) (j+1):=by
    have E:=D_step j j
    have F:=H 0 (by decide)
    simp only [Nat.add_zero] at F
    rw [black] at E F
    simp only [Bool.true_or] at E
    exact F.trans E.symm
  have prop (r:Nat) (hr:r≤2)
      (e:D (j+1) (j+r)=D (j+2) (j+r)):
      D (j+1) (j+r+1)=D (j+2) (j+r+1):=by
    have E:=D_step j (j+r)
    rw [←e,Bool.or_self,←H r hr] at E
    exact E.symm
  have e1:=prop 1 (by decide) e0
  have e2:=prop 2 (by decide) e1
  have flip:D (j+1) (j+2)≠D (j+1) (j+1):=by
    have E:=alt (j+1) (by omega)
    rw [center_eq_D (j+1),center_eq_D (j+2),←e1] at E
    exact E
  have child (t:Nat) (e:D (j+1) t=D (j+2) t):
      D (j+3) (t+1)=(D (j+3) t && !D (j+1) t):=by
    have E:=D_step (j+1) t
    rw [←e] at E
    cases a:D (j+1) t <;> cases b:D (j+3) t <;> simpa [a,b] using E
  have z:D (j+3) (j+3)=false:=by
    rw [show j+3=j+2+1 by omega,child (j+2) e1,child (j+1) e0]
    cases a:D (j+1) (j+1) <;> cases b:D (j+1) (j+2)
    · exact False.elim (flip (by rw [a,b]))
    · cases D (j+3) (j+1) <;> rfl
    · cases D (j+3) (j+1) <;> rfl
    · exact False.elim (flip (by rw [a,b]))
  have z1:D (j+3) (j+4)=false:=by
    rw [show j+4=j+3+1 by omega,child (j+3) e2,z]
    rfl
  have C:Rule30Jen.cell (j+3) 0=false:=by rwa [center_eq_D]
  have C1:Rule30Jen.cell (j+4) 0=true:=by
    have K:=alt (j+3) (by omega)
    rw [C] at K
    cases a:Rule30Jen.cell (j+4) 0 <;> simp_all
  have west:Rule30Jen.cell (j+4) (-1)=false:=by
    change Rule30Jen.cell (j+4) ((j+3:Nat)-(j+4:Nat):Int)=false at z1
    rwa [show (((j+3:Nat):Int)-↑(j+4:Nat))= -1 by omega] at z1
  have C2:Rule30Jen.cell (j+4+1) 0=true:=by
    change Rule30Jen.rule (Rule30Jen.cell (j+4) (-1))
      (Rule30Jen.cell (j+4) 0) (Rule30Jen.cell (j+4) 1)=true
    rw [west,C1]
    cases Rule30Jen.cell (j+4) 1 <;> rfl
  exact alt (j+4) (by omega) (C2.trans C1.symm)

/-- Pure support-membership target: no numerical evolution beyond
the algebraic definitions. The three dyadic phase reads have
degrees N, N+1, and N+2 only. -/
def phaseCoeff (n k r:Nat):Bool :=
  if r=0 then coeff n k 0 else xor (coeff n k 0) (coeff n k r)

def HighBandWitness (n:Nat):Prop :=
  ∀r≤2,phaseCoeff n (2^n+2*r+1) r=
    (phaseCoeff n (2^n+2*r) r && phaseCoeff n (2^n+2*r-1) r)

theorem read_phaseCoeff (n k r:Nat) (hr:r≤2):read n k r=phaseCoeff n k r:=by
  rcases (show r=0∨r=1∨r=2 by omega) with rfl|rfl|rfl
  · simpa [phaseCoeff] using read_zero n k
  · simpa [phaseCoeff] using read_power_two n k 0
  · simpa [phaseCoeff] using read_power_two n k 1

/-- Under eventual centre alternation, EVERY sufficiently late
dyadic exponent has a failed high-band support identity. -/
theorem no_highBand_at_alternating_crossing {n T:Nat} (hn:2≤n) (late:T≤2^n)
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0):¬HighBandWitness n := by
  intro W
  have hp:4≤2^n:=Nat.pow_le_pow_right (by decide:0<2) hn
  apply three_and_obstruction (show 1≤2^n by omega) late alt
  intro r hr
  apply (and_crossing_iff n r (by omega) (by omega)).2
  rw [read_phaseCoeff _ _ _ hr,read_phaseCoeff _ _ _ hr,read_phaseCoeff _ _ _ hr]
  exact W r hr

/-- A cofinal family of these explicit support tests would exclude
period two without any white-ray stabilization assumption. -/
theorem no_alt_of_cofinal_highBand (h:∀m,∃n,m≤n∧HighBandWitness n):
    ¬∃T,∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0 := by
  rintro ⟨T,alt⟩
  obtain ⟨n,hn,W⟩:=h (max 2 T)
  have p:n<2^n:=Nat.lt_two_pow_self
  exact no_highBand_at_alternating_crossing (by omega) (by omega) alt W

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals Rule30FiniteDiagonals

/-! A clock transfer between the true moving left edge and the
translated Newton bands on the opposite diagonals. -/

private theorem toggle_member_bit (xs:List Nat) (hn:xs.Nodup) (a b:Nat):
    (decide (a∈toggle b xs):Bool)=(decide (a=b) ^^ decide (a∈xs)) :=by
  by_cases E:a=b
  · subst b
    unfold toggle
    split
    · have hnot:a∉xs.erase a:=hn.not_mem_erase
      simp_all
    · simp [*]
  · unfold toggle
    split
    · have h:=List.mem_erase_of_ne (l:=xs) E
      simp [E,h]
    · simp_all

private theorem sym_member_bit (xs ys:List Nat) (hx:xs.Nodup) (hy:ys.Nodup) (a:Nat):
    (decide (a∈sym xs ys):Bool)=(decide (a∈xs) ^^ decide (a∈ys)) :=by
  induction xs with
  | nil=>simp only [sym,List.not_mem_nil,decide_false,Bool.false_xor] <;> rfl
  | cons b xs ih=>
    rw [sym,toggle_member_bit _ (sym_preserves_nodup _ _ hy),ih (List.nodup_cons.mp hx).2]
    by_cases E:a=b
    · subst b
      have N: a∉xs:=(List.nodup_cons.mp hx).1
      simp [N,List.mem_cons]
    · simp [List.mem_cons,E]

private theorem eval_small_zero (xs:List Nat) (t:Nat) (h:∀a∈xs,t<a):eval xs t=false:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [eval,degree_outside (h a List.mem_cons_self),ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))]
    rfl

/-- Triangularity: no read discrepancy through degree r if and only
if no support membership discrepancy through degree r. -/
theorem prefix_membership_iff_reads (xs ys:List Nat)
    (hx:xs.Nodup) (hy:ys.Nodup) (r:Nat):
    (∀a≤r,(a∈xs↔a∈ys)) ↔ (∀t≤r,eval xs t=eval ys t) :=by
  let Z:=sym xs ys
  have zh:Z.Nodup:=sym_preserves_nodup _ _ hy
  have zmem (a:Nat): (a∈Z) ↔ ¬(a∈xs↔a∈ys) :=by
    have H:=sym_member_bit xs ys hx hy a
    change (decide (a∈Z):Bool)=_ at H
    by_cases A:a∈xs <;> by_cases B:a∈ys <;> simp_all
  have zeval (t:Nat):eval Z t=(eval xs t ^^ eval ys t):=eval_sym xs hy t
  constructor
  · intro h t ht
    have Z0:=eval_small_zero Z t (fun a ha=>by
      by_cases E:a≤r
      · exact False.elim ((zmem a).1 ha (h a E))
      · omega)
    rw [zeval] at Z0
    cases A:eval xs t <;> cases B:eval ys t <;> simp_all
  · intro h a ha
    by_cases E:a∈Z
    · have existsMin:∃d≤a,d∈Z ∧ ∀b∈Z,d≤b:=by
        have aux : ∀u, (∃d≤u,d∈Z) → ∃d≤u,d∈Z ∧ ∀b∈Z,d≤b:=by
          intro u
          induction u using Nat.strongRecOn with
          | ind u ih=>
            intro ⟨d,hd,hm⟩
            by_cases small:∃b<u,b∈Z
            · obtain ⟨b,hb,hbmem⟩:=small
              obtain ⟨v,hv,hvmem,lower⟩:=ih b hb ⟨b,by omega,hbmem⟩
              exact ⟨v,by omega,hvmem,lower⟩
            · have eq:d=u:=by
                by_cases H:d=u
                · exact H
                · exact False.elim (small ⟨d,by omega,hm⟩)
              refine ⟨d,hd,hm,?_⟩
              intro b hb
              by_cases H:d≤b
              · exact H
              · exact False.elim (small ⟨b,by omega,hb⟩)
        exact aux a ⟨a,by omega,E⟩
      obtain ⟨d,hd,dm,lower⟩:=existsMin
      have black:eval Z d=true:=(degree_minimum_value zh dm lower).1
      rw [zeval,h d (by omega)] at black
      have F:(eval ys d ^^ eval ys d)=false:=by cases eval ys d <;> rfl
      rw [F] at black
      cases black
    · by_cases A:a∈xs <;> by_cases B:a∈ys <;> simp_all [zmem a]

/-- First unequal evaluation implies first unequal membership at
exactly the same index, with all earlier ranks agreeing. -/
theorem first_read_disagreement (xs ys:List Nat) (hx:xs.Nodup) (hy:ys.Nodup) (r:Nat)
    (early:∀t<r,eval xs t=eval ys t) (now:eval xs r≠eval ys r):
    (∀a<r,(a∈xs↔a∈ys)) ∧ ¬(r∈xs↔r∈ys) :=by
  have first:∀a<r,(a∈xs↔a∈ys):=by
    intro a ha
    exact (prefix_membership_iff_reads xs ys hx hy a).2 (fun t ht=>early t (by omega)) a (by omega)
  refine ⟨first,?_⟩
  intro h
  have H:∀a≤r,(a∈xs↔a∈ys):=by
    intro a ha
    by_cases E:a=r
    · simpa only [E] using h
    · exact first a (by omega)
  exact now ((prefix_membership_iff_reads xs ys hx hy r).1 H r (by omega))

/-- The two translated middle bands at successive doubling scales
read the same western diagonal at two times separated by 2^m.
eps=0 samples even-indexed west rays; eps=1 samples odd ones. -/
theorem scaled_band_read (m r eps:Nat) (hm:1≤m)
    (hr:r<2^m) (he:eps≤1):
    read m (2*2^m-eps) r=D (2*r+eps) (2^m+r) :=by
  have pos:2≤2^m:=Nat.pow_le_pow_right (by decide:0<2) hm
  rw [←singleton_high_read m r (2*2^m-eps) hr ?_]
  · unfold D R
    congr 1
    omega
  · -- at the last phase of an odd ray, the strict bound still holds
    omega

/-- Exact first-difference transfer. The earlier west-ray reads agree,
the first changing one is reflected at the corresponding translated
Newton rank, with no possible cancellation from lower ranks. -/
theorem first_scaled_band_disagreement (m r eps:Nat) (hm:1≤m)
    (hr:r<2^m) (he:eps≤1)
    (early:∀s<r,D (2*s+eps) (2^m+s)=D (2*s+eps) (2^(m+1)+s))
    (cross:D (2*r+eps) (2^m+r)≠D (2*r+eps) (2^(m+1)+r)):
    (∀s<r,(2^m+s∈support (2*2^m-eps)↔
      2^(m+1)+s∈support (2*2^(m+1)-eps))) ∧
    ¬(2^m+r∈support (2*2^m-eps)↔
      2^(m+1)+r∈support (2*2^(m+1)-eps)) :=by
  let A:=band m (2*2^m-eps)
  let B:=band (m+1) (2*2^(m+1)-eps)
  have dnA:A.Nodup:=highBand_nodup _ (support_nodup _)
  have dnB:B.Nodup:=highBand_nodup _ (support_nodup _)
  have pow:2^m≤2^(m+1):=Nat.pow_le_pow_right (by decide:0<2) (by omega)
  have er:∀s<r,eval A s=eval B s:=by
    intro s hs
    change read m (2*2^m-eps) s=read (m+1) (2*2^(m+1)-eps) s
    rw [scaled_band_read m s eps hm (by omega) he,scaled_band_read (m+1) s eps (by omega) (by omega) he]
    exact early s hs
  have no:eval A r≠eval B r:=by
    change read m (2*2^m-eps) r≠read (m+1) (2*2^(m+1)-eps) r
    rw [scaled_band_read m r eps hm hr he,scaled_band_read (m+1) r eps (by omega) (by omega) he]
    exact cross
  have F:=first_read_disagreement A B dnA dnB r er no
  dsimp [A,B,band] at F
  simpa only [highBand_mem] using F

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals Rule30FiniteDiagonals

/-- Uniform left-coordinate clock from the existing transducer theorem. -/
theorem singleton_D_uniform (j t:Nat) (ht:2^j-1≤t):
    D j (t+2^j)=D j t :=by
  apply left_recurrence_uniform_period D
  · intro t
    rw [D_zero,D_zero]
  · intro t
    rw [D_zero,D_one]
    rfl
  · exact D_step
  · exact ht

theorem D_uniform_mul (j t q:Nat) (ht:2^j-1≤t):
    D j (t+q*2^j)=D j t :=by
  induction q with
  | zero=>simp
  | succ q ih=>
    rw [Nat.succ_mul,←Nat.add_assoc,singleton_D_uniform j (t+q*2^j) (by omega),ih]

theorem D_uniform_dyadic (j m t:Nat) (hm:j≤m) (ht:2^j-1≤t):
    D j (t+2^m)=D j t :=by
  have E:2^m=2^(m-j)*2^j:=by
    rw [←Nat.pow_add,show m-j+j=m by omega]
  rw [E,D_uniform_mul j t _ ht]

/-- Every rank in the logarithmic head of the translated middle bands
is stable at all subsequent doubling scales. This is a uniform
algebraic consequence of the actual left-clock bound. -/
theorem stable_scaled_band_prefix (m r eps:Nat) (hm:1≤m)
    (hr:r<2^m) (he:eps≤1) (clock:2*r+eps≤m):
    ∀s≤r,(2^m+s∈support (2*2^m-eps)↔
      2^(m+1)+s∈support (2*2^(m+1)-eps)) :=by
  let A:=band m (2*2^m-eps)
  let B:=band (m+1) (2*2^(m+1)-eps)
  have dnA:A.Nodup:=highBand_nodup _ (support_nodup _)
  have dnB:B.Nodup:=highBand_nodup _ (support_nodup _)
  have pow:2^m≤2^(m+1):=Nat.pow_le_pow_right (by decide:0<2) (by omega)
  have er:∀s≤r,eval A s=eval B s:=by
    intro s hs
    change read m (2*2^m-eps) s=read (m+1) (2*2^(m+1)-eps) s
    rw [scaled_band_read m s eps hm (by omega) he,scaled_band_read (m+1) s eps (by omega) (by omega) he]
    have jm:2*s+eps≤m:=by omega
    have H:2^(2*s+eps)≤2^m:=Nat.pow_le_pow_right (by decide:0<2) jm
    have E:=D_uniform_dyadic (2*s+eps) m (2^m+s) jm (by omega)
    rw [show 2^m+s+2^m=2^(m+1)+s by rw [Nat.pow_succ];omega] at E
    exact E.symm
  have F:=(prefix_membership_iff_reads A B dnA dnB r).2 er
  dsimp [A,B,band] at F
  simpa only [highBand_mem] using F

/-- At fixed translated rank r, the membership in every subsequent
scale is determined by the same rank at one reference scale. -/
theorem stable_scaled_band_all (m r eps:Nat) (hm:1≤m)
    (hr:r<2^m) (he:eps≤1) (clock:2*r+eps≤m):
    ∀q,(2^m+r∈support (2*2^m-eps)↔
      2^(m+q)+r∈support (2*2^(m+q)-eps)) :=by
  intro q
  induction q with
  | zero=>simp
  | succ q ih=>
    have H:2^m≤2^(m+q):=Nat.pow_le_pow_right (by decide:0<2) (by omega)
    have E:=stable_scaled_band_prefix (m+q) r eps (by omega) (by omega) he (by omega) r (by omega)
    rw [show m+(q+1)=(m+q)+1 by omega]
    exact ih.trans E

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals Rule30FiniteDiagonals

/-- The antiperiodic left-clock charge is a parity on only three
memberships in two right-diagonal supports at a dyadic time. -/
def AntiBandCharge (m h j:Nat):Prop :=
    (coeff m (2*2^m-j) 0 ^^
      coeff m (2*2^m+2*2^h-j) 0 ^^
      coeff m (2*2^m+2*2^h-j) (2^h))=true

theorem anti_band_charge_iff (m h j:Nat)
    (hh:h<m) (hj:j<2*2^m):
    AntiBandCharge m h j ↔ D j (2^m+2^h)= !D j (2^m) :=by
  have pow:2^h<2^m:=Nat.pow_lt_pow_right (by decide:1<2) hh
  have A:D j (2^m)=read m (2*2^m-j) 0:=by
    rw [←singleton_high_read m 0 (2*2^m-j) (by have :=Nat.two_pow_pos m;omega) (by omega)]
    unfold D R
    congr 1
    omega
  have B:D j (2^m+2^h)=read m (2*2^m+2*2^h-j) (2^h):=by
    rw [←singleton_high_read m (2^h) (2*2^m+2*2^h-j) pow (by omega)]
    unfold D R
    congr 1
    omega
  rw [A,B,read_zero,read_power_two]
  unfold AntiBandCharge
  cases a:coeff m (2*2^m-j) 0 <;>
    cases b:coeff m (2*2^m+2*2^h-j) 0 <;>
    cases c:coeff m (2*2^m+2*2^h-j) (2^h) <;> decide

/-- With the west antiperiodicity hypothesis, all large dyadic
times carry a nonzero, sparse Newton charge. No computation of
large support arrays is used in this transfer theorem. -/
theorem cofinal_anti_band_charge (h j T:Nat)
    (anti:∀t≥T,D j (t+2^h)= !D j t):
    ∃m0,∀m≥m0,AntiBandCharge m h j :=by
  refine ⟨max (h+1) (max T j),?_⟩
  intro m hm
  have big:m<2^m:=Nat.lt_two_pow_self
  exact (anti_band_charge_iff m h j (by omega) (by omega)).2 (anti _ (by omega))

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals Rule30FiniteDiagonals
open Rule30LeftReset Rule30LeftUnbounded

/-! Replay of the generic unbounded anti-period argument from the
Kit's Rule30LeftAntiPeriod.D_antiperiodic_unbounded. The original
module also contains unrelated large numerical certificates;
this local proof uses only its two structural precursor theorems,
D_period_unbounded and D_evper_or_evwhite. -/

private theorem step_break {P:Nat→Prop} (h0:P 0) (h1:P 1):
    ∀m,¬P m→∃j,j+2≤m ∧ P j ∧ P (j+1) ∧ ¬P (j+2)
  | 0,h=>False.elim (h h0)
  | 1,h=>False.elim (h h1)
  | m+2,h=>by
    by_cases H:P (m+1)
    · by_cases G:P m
      · exact ⟨m,by omega,G,H,h⟩
      · obtain ⟨j,hj,A,B,C⟩:=step_break h0 h1 m G
        exact ⟨j,by omega,A,B,C⟩
    · obtain ⟨j,hj,A,B,C⟩:=step_break h0 h1 (m+1) H
      exact ⟨j,by omega,A,B,C⟩

private theorem anti_of_period_break {j L:Nat}
    (a:EvPer (D j) L) (b:EvPer (D (j+1)) L) (c:¬EvPer (D (j+2)) L):
    ∃T,∀t≥T,D (j+2) (t+L)= !D (j+2) t :=by
  rcases D_evper_or_evwhite a b with per|white
  · exact False.elim (c per)
  · obtain ⟨Ta,ha⟩:=a
    obtain ⟨Tb,hb⟩:=white
    let T:=max Ta Tb
    let delta:=fun t=>D (j+2) (t+L) ^^ D (j+2) t
    have same:∀t≥T,delta (t+1)=delta t:=by
      intro t ht
      dsimp [delta]
      rw [show t+1+L=(t+L)+1 by omega,D_step,D_step,
        ha t (by dsimp [T] at ht;omega),
        hb t (by dsimp [T] at ht;omega),
        hb (t+L) (by dsimp [T] at ht;omega)]
      cases D j t <;> cases D (j+2) (t+L) <;> cases D (j+2) t <;> rfl
    have uniform:∀t≥T,delta t=delta T:=by
      have H:∀n,delta (T+n)=delta T:=by
        intro n
        induction n with
        | zero=>rfl
        | succ n ih=>rw [show T+(n+1)=T+n+1 by omega,same _ (by omega),ih]
      intro t ht
      rw [show t=T+(t-T) by omega,H]
    cases E:delta T
    · apply False.elim
      apply c
      refine ⟨T,fun t ht=>?_⟩
      have H:=uniform t ht
      rw [E] at H
      dsimp [delta] at H
      cases A:D (j+2) (t+L) <;> cases B:D (j+2) t <;> simp_all
    · refine ⟨T,fun t ht=>?_⟩
      have H:=uniform t ht
      rw [E] at H
      dsimp [delta] at H
      cases A:D (j+2) (t+L) <;> cases B:D (j+2) t <;> simp_all

/-- For every dyadic lag, some real western diagonal induces
a three-coefficient parity charge at ALL sufficiently large
dyadic scales. Its actual spatial index is fixed for that lag;
this is deliberately not a claim about a centre crossing. -/
theorem singleton_cofinal_anti_band_charges (h:Nat):
    ∃j≤2^(2*2^h),∃m0,∀m≥m0,AntiBandCharge m h j :=by
  obtain ⟨j,hj,fail⟩:=D_period_unbounded (2^h) (Nat.two_pow_pos h)
  obtain ⟨i,hi,A,B,C⟩:=step_break
    (P:=fun k=>EvPer (D k) (2^h)) (D_zero_evper _) (D_one_evper _) j fail
  obtain ⟨T,ht⟩:=anti_of_period_break A B C
  obtain ⟨m0,H⟩:=cofinal_anti_band_charge h (i+2) T ht
  exact ⟨i+2,by omega,m0,H⟩

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals Rule30FiniteDiagonals
open Rule30LeftReset Rule30LeftUnbounded
open Rule30DifferenceOrder (dif difs difs_succ' difs_add difs_xor difs_shift difs_const difs_two_pow)

/-! Exact translation of Newton coefficients by a dyadic time lag,
and its first disagreement in the genuine singleton support arrays. -/

private theorem basis_zero_rank (k:Nat):binom2 0 k=decide (k=0):=by
  cases k with
  | zero=>rfl
  | succ k=>rw [degree_outside (by omega:0<k+1)];rfl

private theorem basis_zero_fun : (fun t=>binom2 t 0)=(fun _=>true):=by
  funext t
  unfold binom2
  simp

private theorem dif_basis_succ (k:Nat):
    dif (fun t=>binom2 t (k+1))=(fun t=>binom2 t k):=by
  funext t
  change (binom2 (t+1) (k+1) ^^ binom2 t (k+1))=binom2 t k
  rw [pascal]
  cases binom2 t (k+1) <;> cases binom2 t k <;> rfl

theorem difs_basis_at_zero (a k:Nat):
    difs a (fun t=>binom2 t k) 0=decide (a=k):=by
  induction a generalizing k with
  | zero=>
    rw [difs,basis_zero_rank]
    simp only [eq_comm]
  | succ a ih=>
    cases k with
    | zero=>rw [basis_zero_fun,difs_const];rfl
    | succ k=>
      rw [difs_succ',dif_basis_succ,ih]
      simp

theorem difs_eval_at_zero (xs:List Nat) (hn:xs.Nodup) (a:Nat):
    difs a (eval xs) 0=decide (a∈xs):=by
  induction xs with
  | nil=>
    cases a with
    | zero=>rfl
    | succ a=>
      change difs (a+1) (fun _=>false) 0=_
      rw [difs_const];rfl
  | cons k xs ih=>
    change difs a (fun t=>binom2 t k ^^ eval xs t) 0=_
    rw [difs_xor]
    change (difs a (fun t=>binom2 t k) 0 ^^ difs a (eval xs) 0)=_
    rw [difs_basis_at_zero,ih (List.nodup_cons.mp hn).2]
    by_cases E:a=k
    · subst k
      have N:a∉xs:=(List.nodup_cons.mp hn).1
      simp [N]
    · simp [List.mem_cons,E]

theorem eval_support_R (k t:Nat):eval (support k) t=R k t:=by
  have E:=diagonal_recurrence Rule30Realization.seed 0 seed_right t k
  change eval (support k) t=Rd Rule30Realization.seed 0 k t at E
  simpa [Rd,R,Rule30Realization.evol_seed] using E

def memberBit (k a:Nat):Bool:=decide (a∈support k)

theorem memberBit_difs (k a:Nat):memberBit k a=difs a (R k) 0:=by
  rw [←show eval (support k)=R k from funext (eval_support_R k)]
  exact (difs_eval_at_zero _ (support_nodup k) a).symm

/-- Translating the trace by H=2^h changes coefficient a by
XOR with coefficient a+H. No new support construction is required. -/
theorem dyadic_translate_coeff (k a h:Nat):
    difs a (fun t=>R k (t+2^h)) 0=
      (memberBit k a ^^ memberBit k (a+2^h)):=by
  rw [difs_shift]
  change difs a (R k) (0+2^h)=_
  rw [Nat.zero_add,memberBit_difs,memberBit_difs,
    Nat.add_comm a, difs_add,difs_two_pow]
  change difs a (R k) (2^h)= (difs a (R k) 0 ^^ (difs a (R k) (0+2^h) ^^ difs a (R k) 0))
  rw [Nat.zero_add]
  cases difs a (R k) (2^h) <;> cases difs a (R k) 0 <;> rfl

private theorem difs_prefix_equal {f g:Nat→Bool} (a t:Nat)
    (H:∀r≤a+t,t≤r→f r=g r):difs a f t=difs a g t:=by
  induction a generalizing t with
  | zero=>exact H t (by omega) (by omega)
  | succ a ih=>
    change (difs a f (t+1) ^^ difs a f t)=(difs a g (t+1) ^^ difs a g t)
    rw [ih (t+1) (fun r hr hl=>H r (by omega) (by omega)),ih t (fun r hr hl=>H r (by omega) hl)]

private theorem difs_last_difference {f g:Nat→Bool} (a t:Nat)
    (H:∀r<a+t,t≤r→f r=g r):
    (difs a f t ^^ difs a g t)=(f (a+t) ^^ g (a+t)):=by
  induction a generalizing t with
  | zero=>simp only [difs,Nat.zero_add]
  | succ a ih=>
    have e:=difs_prefix_equal (f:=f) (g:=g) a t (fun r hr hl=>H r (by omega) hl)
    have z:=ih (t+1) (fun r hr hl=>H r (by omega) (by omega))
    change ((difs a f (t+1) ^^ difs a f t) ^^
      (difs a g (t+1) ^^ difs a g t))=_
    rw [e,show a+1+t=a+(t+1) by omega,←z]
    cases difs a f (t+1) <;> cases difs a g (t+1) <;> cases difs a g t <;> rfl

/-- A common start for a finite prefix of eventually H-periodic rays. -/
private theorem common_start (H j:Nat)
    (P:∀i<j,EvPer (D i) H):∃T,∀i<j,∀t≥T,D i (t+H)=D i t:=by
  induction j with
  | zero=>exact ⟨0,fun i hi=>by omega⟩
  | succ j ih=>
    obtain ⟨S,hs⟩:=ih (fun i hi=>P i (by omega))
    obtain ⟨T,ht⟩:=P j (by omega)
    refine ⟨max S T,fun i hi t htime=>?_⟩
    by_cases e:i=j
    · subst i
      exact ht t (by omega)
    · exact hs i (by omega) t (by omega)

/-- Choose the *first* ray that does not retain lag H. Every
earlier ray has that eventual period, while this ray is anti-periodic. -/
theorem first_anti_clock (h:Nat):
    ∃j≤2^(2*2^h),∃T,(∀i<j,∀t≥T,D i (t+2^h)=D i t) ∧
      (∀t≥T,D j (t+2^h)= !D j t):=by
  obtain ⟨k,hk,C⟩:=D_period_unbounded (2^h) (Nat.two_pow_pos h)
  have least : ∀k, ¬EvPer (D k) (2^h) →
      ∃j≤k,¬EvPer (D j) (2^h) ∧ ∀i<j,EvPer (D i) (2^h):=by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih=>
      intro fail
      by_cases ex:∃i<k,¬EvPer (D i) (2^h)
      · obtain ⟨i,hi,fi⟩:=ex
        obtain ⟨j,hj,hf,hp⟩:=ih i hi fi
        exact ⟨j,by omega,hf,hp⟩
      · exact ⟨k,by omega,fail,fun i hi=>Classical.byContradiction fun H=>ex ⟨i,hi,H⟩⟩
  obtain ⟨j,hj,fail,early⟩:=least k C
  have j2:2≤j:=by
    by_cases H:2≤j
    · exact H
    · exfalso
      have e:j=0∨j=1:=by omega
      rcases e with rfl|rfl
      · exact fail (D_zero_evper _)
      · exact fail (D_one_evper _)
  have A:=early (j-2) (by omega)
  have B:=early (j-2+1) (by omega)
  have C':¬EvPer (D (j-2+2)) (2^h):=by simpa only [show j-2+2=j by omega] using fail
  obtain ⟨S,hs⟩:=anti_of_period_break A B C'
  obtain ⟨T,ht⟩:=common_start (2^h) j early
  refine ⟨j,by omega,max S T,fun i hi t hh=>ht i hi t (by omega),?_⟩
  intro t hh
  simpa only [show j-2+2=j by omega] using hs t (by omega)

/-- Compare R_k(t) with the later R_(k+2H)(t+H), preserving
the left-edge depth. First discrepancy of the actual traces. -/
theorem aligned_first_read {h j T a:Nat}
    (early:∀i<j,∀t≥T,D i (t+2^h)=D i t)
    (anti:∀t≥T,D j (t+2^h)= !D j t)
    (ha:2*T+j≤2*a):
    let k:=2*a-j
    (∀b<a,R (k+2*2^h) (b+2^h)=R k b) ∧
      R (k+2*2^h) (a+2^h)= !R k a:=by
  dsimp only
  constructor
  · intro b hb
    by_cases outside:2*b<2*a-j
    · unfold R
      rw [Rule30Jen.cell_eq_false_of_lt _ _ (by omega),
        Rule30Jen.cell_eq_false_of_lt _ _ (by omega)]
    · have hT:T≤b:=by omega
      have hi:2*b-(2*a-j)<j:=by omega
      have E:(2*b-(2*a-j):Nat)+ (2*a-j)=2*b:=by omega
      have A:R (2*a-j) b=D (2*b-(2*a-j)) b:=by
        unfold R D
        congr 1
        omega
      have B:R (2*a-j+2*2^h) (b+2^h)=D (2*b-(2*a-j)) (b+2^h):=by
        unfold R D
        congr 1
        omega
      rw [A,B,early _ hi _ hT]
  · have A:R (2*a-j) a=D j a:=by
      unfold R D
      congr 1
      omega
    have B:R (2*a-j+2*2^h) (a+2^h)=D j (a+2^h):=by
      unfold R D
      congr 1
      omega
    rw [A,B,anti _ (by omega)]

def TranslationCharge (h k a:Nat):Bool:=
  memberBit (k+2*2^h) a ^^ memberBit (k+2*2^h) (a+2^h) ^^ memberBit k a

/-- The first failed time-translation of the west clock forces a
first failed coefficient in EVERY sufficiently late aligned pair
of opposite supports, at rank a, not just at dyadic dates. -/
theorem aligned_first_charge {h j T a:Nat}
    (early:∀i<j,∀t≥T,D i (t+2^h)=D i t)
    (anti:∀t≥T,D j (t+2^h)= !D j t)
    (ha:2*T+j≤2*a):
    (∀b<a,TranslationCharge h (2*a-j) b=false) ∧
       TranslationCharge h (2*a-j) a=true:=by
  obtain ⟨E,N⟩:=aligned_first_read early anti ha
  have repr (b:Nat):TranslationCharge h (2*a-j) b=
       (difs b (fun t=>R (2*a-j+2*2^h) (t+2^h)) 0 ^^
          difs b (R (2*a-j)) 0):=by
    unfold TranslationCharge
    rw [dyadic_translate_coeff,memberBit_difs (2*a-j) b]
  constructor
  · intro b hb
    rw [repr,difs_prefix_equal (f:=fun t=>R (2*a-j+2*2^h) (t+2^h))
      (g:=R (2*a-j)) b 0 (fun r hr _=>E r (by omega))]
    cases difs b (R (2*a-j)) 0 <;> rfl
  · rw [repr,difs_last_difference (f:=fun t=>R (2*a-j+2*2^h) (t+2^h))
      (g:=R (2*a-j)) a 0 (fun r hr _=>E r (by omega)),Nat.add_zero,N]
    cases R (2*a-j) a <;> rfl

theorem singleton_translation_charge (h:Nat):
    ∃j≤2^(2*2^h),∃T,∀a≥T,
      (∀b<a,TranslationCharge h (2*a-j) b=false) ∧
        TranslationCharge h (2*a-j) a=true:=by
  obtain ⟨j,hj,T,E,N⟩:=first_anti_clock h
  exact ⟨j,hj,T+j,fun a ha=>aligned_first_charge E N (by omega)⟩

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30Diagonals Rule30MahlerLucasEastAlgebra

/-- Explicit first nine western rays, once tick four is reached.
This finite local identity is propagated by induction for all ticks. -/
def clock9 (j t:Nat):Bool:=
  if j=0 ∨ j=1 ∨ j=4 then true
  else if j=3 ∨ j=5 ∨ j=6 then decide (t%2=1)
  else if j=8 then decide (t%4<2)
  else false

private theorem clock9_step (j t:Nat) (hj:j+2≤8):
    clock9 (j+2) (t+1) =
      (clock9 j t ^^ (clock9 (j+1) t || clock9 (j+2) t)):=by
  have E:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6:=by omega
  have P:t%4=0∨t%4=1∨t%4=2∨t%4=3:=by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases P with H|H|H|H <;>
    simp [clock9,show t%2=(t%4)%2 by omega,
      show (t+1)%2=((t%4)+1)%2 by omega,
      show (t+1)%4=((t%4)+1)%4 by omega,H]

theorem singleton_clock9 (t j:Nat) (ht:4≤t) (hj:j≤8):
    D j t=clock9 j t:=by
  have all:∀n,∀j≤8,D j (4+n)=clock9 j (4+n):=by
    intro n
    induction n with
    | zero=>
      intro j hj
      have E:j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6∨j=7∨j=8:=by omega
      rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    | succ n ih=>
      intro j hj
      cases j with
      | zero=>rw [D_zero];simp [clock9]
      | succ j=>
        cases j with
        | zero=>rw [show 4+(n+1)=4+n+1 by omega,D_one];simp [clock9]
        | succ j=>
          rw [show j+1+1=j+2 by omega,
            show 4+(n+1)=4+n+1 by omega,D_step,
            ih j (by omega),ih (j+1) (by omega),ih (j+2) (by omega),
            ←clock9_step j (4+n) (by omega)]
  simpa only [show 4+(t-4)=t by omega] using all (t-4) j hj

theorem explicit_period_two_clock :
    (∀i<8,∀t≥4,D i (t+2)=D i t) ∧
       (∀t≥4,D 8 (t+2)= !D 8 t):=by
  constructor
  · intro i hi t ht
    rw [singleton_clock9 _ _ (by omega) (by omega),singleton_clock9 _ _ ht (by omega)]
    unfold clock9
    simp [show i≠8 by omega,show (t+2)%2=t%2 by omega]
  · intro t ht
    rw [singleton_clock9 _ _ (by omega) (by omega),singleton_clock9 _ _ ht (by omega)]
    simp only [clock9,show (8:Nat)≠0 by decide,show (8:Nat)≠1 by decide,show (8:Nat)≠4 by decide,
      show (8:Nat)≠3 by decide,show (8:Nat)≠5 by decide,show (8:Nat)≠6 by decide,
      or_self,ite_false,ite_true]
    have H:t%4=0∨t%4=1∨t%4=2∨t%4=3:=by omega
    rcases H with H|H|H|H <;> rw [show (t+2)%4=(t%4+2)%4 by omega,H] <;> decide

/-- Exact h=1 landmark. At EVERY even index 2q, q>=4, the
translation by four diagonals and two time ticks has its first
coefficient discrepancy at q+4 (four past the light-cone entry). -/
theorem period_two_translation_charge (q:Nat) (hq:4≤q):
    (∀b<q+4,TranslationCharge 1 (2*q) b=false) ∧
      TranslationCharge 1 (2*q) (q+4)=true:=by
  obtain ⟨E,N⟩:=explicit_period_two_clock
  have H:=aligned_first_charge (h:=1) (j:=8) (T:=4) (a:=q+4)
    (by simpa using E) (by simpa using N) (by omega)
  simpa only [show 2*(q+4)-8=2*q by omega] using H

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing

/-- In every adjacent pair of supports (M-1,M), one even index
k witnesses the exact translation defect at rank k/2+4.
Thus this obstruction does not rely on selecting dyadic dates. -/
theorem period_two_adjacent_support_charge (M:Nat) (hM:9≤M):
    ∃k, (k=M-1∨k=M) ∧ k%2=0 ∧
        (∀b<k/2+4,TranslationCharge 1 k b=false) ∧
        TranslationCharge 1 k (k/2+4)=true:=by
  let k:=2*(M/2)
  have hk:k=M-1∨k=M:=by dsimp [k];omega
  have q:4≤M/2:=by omega
  have H:=period_two_translation_charge (M/2) q
  exact ⟨k,hk,by dsimp [k];omega,by
    simpa only [k,show 2*(M/2)/2=M/2 by omega] using H⟩

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals
open Rule30DifferenceOrder (dif difs difs_succ' difs_add difs_xor difs_shift difs_const difs_two_pow)

/-! Lucas visibility of the exact first charge. The halving law
is the one in the Kit's MahlerLucasEastAlgebra, restated here as
a public true-iff lemma. -/
theorem binom_halve_true (t a:Nat):
    binom2 t a=true ↔ (a%2=0 ∨ t%2=1) ∧ binom2 (t/2) (a/2)=true:=by
  simp only [subset_bits]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · by_cases x:a%2=0
      · exact Or.inl x
      · exact Or.inr (Nat.mod_two_eq_one_iff_testBit_zero.mpr
          (h 0 (Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega))))
    · intro j aBit
      rw [Nat.testBit_div_two]
      exact h (j+1) (by simpa only [Nat.testBit_div_two] using aBit)
  · rintro ⟨low,high⟩ j aBit
    cases j with
    | zero=>
      rcases low with even|odd
      · have :=Nat.mod_two_eq_zero_iff_testBit_zero.mp even
        rw [this] at aBit
        cases aBit
      · exact Nat.mod_two_eq_one_iff_testBit_zero.mp odd
    | succ j=>
      simpa only [Nat.testBit_div_two] using high j (by simpa only [Nat.testBit_div_two] using aBit)

private theorem subset_double_self (s:Nat):
    binom2 (2*s) s=true → s=0:=by
  induction s using Nat.strongRecOn with
  | ind s ih=>
    intro H
    by_cases z:s=0
    · exact z
    obtain ⟨p,L⟩:=(binom_halve_true _ _).1 H
    have e:s%2=0:=by omega
    rw [show 2*s/2=s by omega,show s=2*(s/2) by omega] at L
    -- keep the denominator in the second argument canonical
    have LL:binom2 (2*(s/2)) (s/2)=true:=by
      simpa only [show 2*(s/2)/2=s/2 by omega] using L
    have Q:=ih (s/2) (by omega) LL
    omega

/-- A positive increment is contained in the shifted odd word
exactly for a word of consecutive low ones. -/
theorem increment_submask_odd (s:Nat):
    binom2 (2*s+1) (s+1)=true ↔ ∃r:Nat,s+1=2^r:=by
  constructor
  · induction s using Nat.strongRecOn with
    | ind s ih=>
      intro H
      obtain ⟨_,L⟩:=(binom_halve_true _ _).1 H
      rw [show (2*s+1)/2=s by omega] at L
      by_cases even:s%2=0
      · have LL:binom2 (2*(s/2)) (s/2)=true:=by
          rw [←show s=2*(s/2) by omega,←show (s+1)/2=s/2 by omega]
          exact L
        have Z:=subset_double_self _ LL
        exact ⟨0,by simp;omega⟩
      · have LL:binom2 (2*(s/2)+1) (s/2+1)=true:=by
          rw [←show s=2*(s/2)+1 by omega,←show (s+1)/2=s/2+1 by omega]
          exact L
        obtain ⟨r,hr⟩:=ih (s/2) (by omega) LL
        refine ⟨r+1,?_⟩
        rw [Nat.pow_succ,←hr]
        omega
  · rintro ⟨r,hr⟩
    induction r generalizing s with
    | zero=>
      have :s=0:=by simpa using hr
      subst s
      rfl
    | succ r ih=>
      have e:s=2*(s/2)+1:=by rw [Nat.pow_succ] at hr;omega
      have hh:s/2+1=2^r:=by rw [Nat.pow_succ] at hr;omega
      have L:=ih (s/2) hh
      apply (binom_halve_true _ _).2
      refine ⟨Or.inr (by omega),?_⟩
      rw [show (2*s+1)/2=s by omega,show (s+1)/2=s/2+1 by omega]
      simpa only [show 2*(s/2)+1=s by omega] using L

theorem increment_submask_even (s:Nat):
    binom2 (2*s) (s+1)=true ↔ ∃r:Nat,1≤r ∧ s+1=2^r:=by
  constructor
  · intro H
    obtain ⟨P,L⟩:=(binom_halve_true _ _).1 H
    have odd:s%2=1:=by omega
    have LL:binom2 (2*(s/2)+1) (s/2+1)=true:=by
      rw [show 2*(s/2)+1=s by omega,←show (s+1)/2=s/2+1 by omega]
      simpa only [show 2*s/2=s by omega] using L
    obtain ⟨r,hr⟩:=(increment_submask_odd _).1 LL
    refine ⟨r+1,by omega,?_⟩
    rw [Nat.pow_succ,←hr]
    omega
  · rintro ⟨r,hr,hs⟩
    obtain ⟨p,rfl⟩:∃p,r=p+1:=⟨r-1,by omega⟩
    rw [Nat.pow_succ] at hs
    have odd:s%2=1:=by omega
    have eq:s/2+1=2^p:=by omega
    have L:binom2 (2*(s/2)+1) (s/2+1)=true:=(increment_submask_odd _).2 ⟨p,eq⟩
    apply (binom_halve_true _ _).2
    refine ⟨Or.inl (by omega),?_⟩
    rw [show 2*s/2=s by omega,show (s+1)/2=s/2+1 by omega]
    simpa only [show 2*(s/2)+1=s by omega] using L

/-- Exact visibility at the central date M=2q of the first proven
translation charge, whose rank is q+4. It is visible only eight
ticks before a power of two: q=4(2^r−1), r>=1. -/
theorem first_charge_visible_iff (q:Nat):
    binom2 (2*q) (q+4)=true ↔ ∃r:Nat,1≤r ∧ q=4*(2^r-1):=by
  constructor
  · intro H
    obtain ⟨P,L⟩:=(binom_halve_true _ _).1 H
    have e:q%2=0:=by omega
    rw [show 2*q/2=q by omega,show (q+4)/2=q/2+2 by omega] at L
    have L1:binom2 (2*(q/2)) (q/2+2)=true:=by
      rw [←show q=2*(q/2) by omega]
      exact L
    obtain ⟨P2,L2⟩:=(binom_halve_true _ _).1 L1
    have e2:(q/2)%2=0:=by omega
    have L3:binom2 (2*(q/4)) (q/4+1)=true:=by
      rw [←show q/2=2*(q/4) by omega,←show (q/2+2)/2=q/4+1 by omega]
      simpa only [show 2*(q/2)/2=q/2 by omega] using L2
    obtain ⟨r,hr,hq⟩:=(increment_submask_even _).1 L3
    exact ⟨r,hr,by omega⟩
  · rintro ⟨r,hr,hq⟩
    have P:1≤2^r:=Nat.two_pow_pos r
    have e:q%2=0:=by omega
    have e2:(q/2)%2=0:=by omega
    have L3:binom2 (2*(q/4)) (q/4+1)=true:=
      (increment_submask_even _).2 ⟨r,hr,by omega⟩
    have L1:binom2 (2*(q/2)) (q/2+2)=true:=by
      apply (binom_halve_true _ _).2
      refine ⟨Or.inl (by omega),?_⟩
      rw [show 2*(q/2)/2=q/2 by omega,show (q/2+2)/2=q/4+1 by omega]
      rw [←show q/2=2*(q/4) by omega] at L3
      exact L3
    apply (binom_halve_true _ _).2
    refine ⟨Or.inl (by omega),?_⟩
    rw [show 2*q/2=q by omega,show (q+4)/2=q/2+2 by omega]
    rw [←show q=2*(q/2) by omega] at L1
    exact L1

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals
open Rule30DifferenceOrder (dif difs difs_succ' difs_add difs_xor difs_shift difs_const difs_two_pow)

private theorem difs_basis_at (a k t:Nat):
    difs a (fun t=>binom2 t k) t=
      (if a≤k then binom2 t (k-a) else false):=by
  induction a generalizing k with
  | zero=>simp [difs]
  | succ a ih=>
    cases k with
    | zero=>rw [basis_zero_fun,difs_const];simp
    | succ k=>
      rw [difs_succ',dif_basis_succ,ih]
      simp only [Nat.succ_le_succ_iff]
      by_cases E:a≤k
      · rw [ite_eq_left E,ite_eq_left E,show k+1-(a+1)=k-a by omega]
      · simp [E]

theorem difs_eval_highBand (a:Nat) (xs:List Nat) (t:Nat):
    difs a (eval xs) t=eval (highBand a xs) t:=by
  induction xs with
  | nil=>
    cases a with
    | zero=>rfl
    | succ a=>
      change difs (a+1) (fun _=>false) t=false
      rw [difs_const]
  | cons k xs ih=>
    change difs a (fun t=>binom2 t k ^^ eval xs t) t=_
    rw [difs_xor]
    change (difs a (fun t=>binom2 t k) t ^^ difs a (eval xs) t)=_
    rw [difs_basis_at,ih]
    by_cases E:a≤k
    · simp [highBand,E,eval]
    · simp [highBand,E]

private theorem highBand_mem_iff (H b:Nat) (xs:List Nat):
    b∈highBand H xs ↔ b+H∈xs:=by
  unfold highBand
  constructor
  · intro hm
    obtain ⟨k,hk,eq⟩:=List.mem_map.mp hm
    have Hk:=List.mem_filter.mp hk
    have le:H≤k:=of_decide_eq_true Hk.2
    simpa only [show b+H=k by omega] using Hk.1
  · intro hm
    apply List.mem_map.mpr
    refine ⟨b+H,List.mem_filter.mpr ⟨hm,by simp⟩,by omega⟩

/-- The actual Newton support of the aligned trace discrepancy. -/
def chargeSupport (h k:Nat):List Nat:=
  sym (sym (support (k+2*2^h)) (highBand (2^h) (support (k+2*2^h)))) (support k)

theorem chargeSupport_nodup (h k:Nat):(chargeSupport h k).Nodup:=
  sym_preserves_nodup _ _ (support_nodup k)

theorem chargeSupport_membership (h k b:Nat):
    (decide (b∈chargeSupport h k):Bool)=TranslationCharge h k b:=by
  unfold chargeSupport TranslationCharge memberBit
  have hn:=highBand_nodup (2^h) (support_nodup (k+2*2^h))
  rw [sym_member_bit _ _ (sym_preserves_nodup _ _ hn) (support_nodup k),
    sym_member_bit _ _ (support_nodup (k+2*2^h)) hn]
  simp only [highBand_mem_iff]

theorem chargeSupport_read (h k t:Nat):
    eval (chargeSupport h k) t=(R (k+2*2^h) (t+2^h) ^^ R k t):=by
  unfold chargeSupport
  rw [eval_sym _ (support_nodup k),
    eval_sym _ (highBand_nodup _ (support_nodup (k+2*2^h))),
    ←difs_eval_highBand,difs_two_pow]
  change ((eval (support (k+2*2^h)) t ^^
    (eval (support (k+2*2^h)) (t+2^h) ^^ eval (support (k+2*2^h)) t)) ^^
    eval (support k) t)=_
  simp only [eval_support_R]
  cases R (k+2*2^h) t <;> cases R (k+2*2^h) (t+2^h) <;> rfl

theorem first_charge_member (q:Nat) (hq:4≤q):
    q+4∈chargeSupport 1 (2*q) ∧ ∀b∈chargeSupport 1 (2*q),q+4≤b:=by
  obtain ⟨E,N⟩:=period_two_translation_charge q hq
  refine ⟨of_decide_eq_true ((chargeSupport_membership _ _ _).trans N),?_⟩
  intro b hb
  by_cases L:b<q+4
  · have Z:=chargeSupport_membership 1 (2*q) b
    rw [show (decide (b∈chargeSupport 1 (2*q)):Bool)=true by simp [hb],E b L] at Z
    cases Z
  · omega

private theorem eval_erase_xor (xs:List Nat) (hn:xs.Nodup) (a t:Nat)
    (hm:a∈xs):eval xs t=(binom2 t a ^^ eval (xs.erase a) t):=by
  have he:sym [a] xs=xs.erase a:=by simp [sym,toggle,hm]
  have E:=eval_sym [a] hn t
  rw [he] at E
  change eval (xs.erase a) t=((binom2 t a ^^ false) ^^ eval xs t) at E
  rw [E]
  cases binom2 t a <;> cases eval xs t <;> rfl

/-- First contribution and exact residual, on the genuine central cut.
This is a lossless split, not a claim that the residual vanishes. -/
theorem first_charge_split (q:Nat) (hq:4≤q):
    eval (chargeSupport 1 (2*q)) (2*q)=
      (binom2 (2*q) (q+4) ^^ eval ((chargeSupport 1 (2*q)).erase (q+4)) (2*q)):=
  eval_erase_xor _ (chargeSupport_nodup 1 (2*q)) _ _ (first_charge_member q hq).1

/-- The aligned charge evaluated at the centre, reconstructed from
two actual Newton supports. It compares centre(t) with west cell
-2 at t+2, not with centre(t+2). -/
def centreCharge (t:Nat):Bool:=eval (chargeSupport 1 t) t

theorem centreCharge_read (t:Nat):
    centreCharge t=(Rule30Jen.cell (t+2) (-2) ^^ Rule30Jen.cell t 0):=by
  unfold centreCharge
  rw [chargeSupport_read]
  unfold R
  rw [show 2^1=2 by decide,
    show ((t+2:Nat):Int)-((t+2*2:Nat):Int) = -2 by omega,
    show (t:Int)-(t:Nat)=0 by omega]

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals
open Rule30Jen (cell cell_left)

/-- Under a black-first alternating block, the two aligned charge
reads are opposite. The left-two cell is identical at the two
late dates; it equals the right-one cell at the white date. -/
theorem centreCharge_black_phase (t:Nat)
    (a:cell t 0=true) (b:cell (t+1) 0=false)
    (c:cell (t+2) 0=true) (d:cell (t+3) 0=false)
    (e:cell (t+4) 0=true) (f:cell (t+5) 0=false):
    centreCharge (t+1)= !centreCharge t:=by
  have hL2:cell (t+2) (-1)=true:=by
    have H:=cell_left (t+2) 0
    change cell (t+2) (-1)=(cell (t+3) 0 ^^ (cell (t+2) 0 || cell (t+2) 1)) at H
    rw [d,c] at H
    cases cell (t+2) 1 <;> exact H
  have hL4:cell (t+4) (-1)=true:=by
    have H:=cell_left (t+4) 0
    change cell (t+4) (-1)=(cell (t+5) 0 ^^ (cell (t+4) 0 || cell (t+4) 1)) at H
    rw [f,e] at H
    cases cell (t+4) 1 <;> exact H
  have hL3:cell (t+3) (-1)= !cell (t+3) 1:=by
    have H:=cell_left (t+3) 0
    change cell (t+3) (-1)=(cell (t+4) 0 ^^ (cell (t+3) 0 || cell (t+3) 1)) at H
    rw [e,d] at H
    cases E:cell (t+3) 1 <;> rw [E] at H <;> exact H
  have w2:cell (t+2) (-2)=cell (t+3) 1:=by
    have H:=cell_left (t+2) (-1)
    change cell (t+2) (-2)=(cell (t+3) (-1) ^^ (cell (t+2) (-1) || cell (t+2) 0)) at H
    rw [hL2,c,hL3] at H
    cases E:cell (t+3) 1 <;> rw [E] at H <;> exact H
  have w3:cell (t+3) (-2)=cell (t+3) 1:=by
    have H:=cell_left (t+3) (-1)
    change cell (t+3) (-2)=(cell (t+4) (-1) ^^ (cell (t+3) (-1) || cell (t+3) 0)) at H
    rw [hL4,d,hL3] at H
    cases E:cell (t+3) 1 <;> rw [E] at H <;> exact H
  rw [centreCharge_read,centreCharge_read,show t+1+2=t+3 by omega,w2,w3,a,b]
  cases cell (t+3) 1 <;> rfl

private theorem black_phase_from_alt {T t:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (ht:T≤t) (black:cell t 0=true):
    centreCharge (t+1)= !centreCharge t:=by
  have b:=alt t ht
  rw [black] at b
  have c:=alt (t+1) (by omega)
  rw [b] at c
  have d:=alt (t+2) (by omega)
  rw [show t+1+1=t+2 by omega] at c
  rw [c] at d
  have e:=alt (t+3) (by omega)
  rw [show t+2+1=t+3 by omega] at d
  rw [d] at e
  have f:=alt (t+4) (by omega)
  rw [show t+3+1=t+4 by omega] at e
  rw [e] at f
  exact centreCharge_black_phase t black b c d e f

theorem no_constant_charge_triple_on_alt {T t:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (ht:T≤t)
    (a:centreCharge t=centreCharge (t+1))
    (b:centreCharge (t+1)=centreCharge (t+2)):False:=by
  have impossible (x:Bool):x≠ !x:=by cases x <;> decide
  cases E:cell t 0
  · have H:cell (t+1) 0=true:=by rw [alt t ht,E];rfl
    have N:=black_phase_from_alt alt (t:=t+1) (by omega) H
    rw [show t+1+1=t+2 by omega,←b] at N
    exact impossible _ N
  · have N:=black_phase_from_alt alt ht E
    rw [←a] at N
    exact impossible _ N

theorem no_alt_of_cofinal_constant_charges
    (H:∀T,∃t≥T,centreCharge t=centreCharge (t+1) ∧ centreCharge (t+1)=centreCharge (t+2)):
    ¬∃T,∀s≥T,cell (s+1) 0= !cell s 0:=by
  rintro ⟨T,alt⟩
  obtain ⟨t,ht,a,b⟩:=H T
  exact no_constant_charge_triple_on_alt alt ht a b

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals
open Rule30Jen (cell)

private theorem all_ones_basis (r b:Nat):
    binom2 (2^r-1) b=true ↔ b<2^r:=by
  constructor
  · intro H
    have :=degree_le_age H
    have :=Nat.two_pow_pos r
    omega
  · intro H
    apply (subset_bits _ _).2
    intro i hi
    have P:=Nat.ge_two_pow_of_testBit hi
    have I:i<r:=by
      by_cases E:i<r
      · exact E
      · have :=Nat.pow_le_pow_right (by decide:0<2) (show r≤i by omega)
        omega
    rw [Nat.testBit_two_pow_sub_one]
    simp [I]

/-- At time 2^(r+3)-8, Lucas selects exactly the multiples of
eight through that time. This is a geometric mask identity. -/
theorem seam_eight_basis (r b:Nat):
    binom2 (8*(2^r-1)) b=true ↔ b%8=0∧b≤8*(2^r-1):=by
  rw [binom_halve_true,show (8*(2^r-1))%2=0 by omega,
    show (8*(2^r-1))/2=4*(2^r-1) by omega]
  simp only [Nat.zero_ne_one,or_false]
  rw [binom_halve_true,show (4*(2^r-1))%2=0 by omega,
    show (4*(2^r-1))/2=2*(2^r-1) by omega]
  simp only [Nat.zero_ne_one,or_false]
  rw [binom_halve_true,show (2*(2^r-1))%2=0 by omega,
    show (2*(2^r-1))/2=2^r-1 by omega,all_ones_basis]
  simp only [Nat.zero_ne_one,or_false]
  have pos:=Nat.two_pow_pos r
  omega

private theorem eval_count_parity (xs:List Nat) (t:Nat) :
    eval xs t=decide ((xs.filter (binom2 t)).length%2=1):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [eval,ih]
    cases E:binom2 t a
    · simp [E]
    · simp only [List.filter_cons,E,ite_true,List.length_cons,Bool.true_xor]
      apply eq_bool_of_true_iff
      simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      omega

def seamTime (r:Nat):Nat:=8*(2^r-1)
def seamResidualSupport (r:Nat):List Nat:=
  (chargeSupport 1 (seamTime r)).erase (4*2^r)
def seamResidual (r:Nat):Bool:=
  decide (((seamResidualSupport r).filter
    (fun b=>decide (b%8=0∧b≤seamTime r))).length%2=1)

private theorem eval_seam_filter (r:Nat) (xs:List Nat):
    eval xs (seamTime r)=decide (((xs.filter
      (fun b=>decide (b%8=0∧b≤seamTime r))).length)%2=1):=by
  rw [eval_count_parity]
  have pred:(binom2 (seamTime r))=(fun b=>decide (b%8=0∧b≤seamTime r)):=by
    funext b
    apply eq_bool_of_true_iff
    change binom2 (8*(2^r-1)) b=true ↔ (decide (b%8=0∧b≤8*(2^r-1)):Bool)=true
    rw [decide_eq_true_eq]
    exact seam_eight_basis r b
  rw [pred]

/-- The known first charge is visible at these cofinal dates.
All remaining terms are just the parity of the residual support's
multiples of eight, up to the evaluation time. -/
theorem seam_charge_residual (r:Nat) (hr:1≤r):
    centreCharge (seamTime r)= !seamResidual r:=by
  have P:2≤2^r:=Nat.pow_le_pow_right (by decide:0<2) hr
  let q:=4*(2^r-1)
  have hq:4≤q:=by dsimp [q];omega
  have ht:2*q=seamTime r:=by unfold seamTime q;omega
  have a:q+4=4*2^r:=by dsimp [q];omega
  have V:binom2 (2*q) (q+4)=true:=(first_charge_visible_iff q).2 ⟨r,hr,rfl⟩
  have E:=first_charge_split q hq
  rw [V,ht,a] at E
  change centreCharge (seamTime r)=(true ^^ eval (seamResidualSupport r) (seamTime r)) at E
  have F:eval (seamResidualSupport r) (seamTime r)=seamResidual r:=
    eval_seam_filter r (seamResidualSupport r)
  calc
    centreCharge (seamTime r) = (true ^^ eval (seamResidualSupport r) (seamTime r)) := E
    _ = (true ^^ seamResidual r) := congrArg (fun x=>true ^^ x) F
    _ = !seamResidual r := Bool.true_xor _

/-- Sufficient seam criterion for ruling out eventual alternation.
The actual recurrence of these residual inequalities remains open. -/
theorem no_alt_of_cofinal_residual_mismatch
    (H:∀T,∃r≥1,T+1≤seamTime r ∧
        seamResidual r≠centreCharge (seamTime r-1) ∧
        seamResidual r≠centreCharge (seamTime r+1)):
    ¬∃T,∀s≥T,cell (s+1) 0= !cell s 0:=by
  rintro ⟨T,alt⟩
  obtain ⟨r,hr,ht,A,B⟩:=H T
  have mid:=seam_charge_residual r hr
  have neg_eq_of_ne {x y:Bool} (h:x≠y):y= !x:=by cases x <;> cases y <;> simp_all
  have L:=neg_eq_of_ne A
  have R:=neg_eq_of_ne B
  apply no_constant_charge_triple_on_alt alt (t:=seamTime r-1) (by omega)
  · rw [show seamTime r-1+1=seamTime r by omega,L,mid]
  · rw [show seamTime r-1+1=seamTime r by omega,
      show seamTime r-1+2=seamTime r+1 by omega,mid,R]

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals
open Rule30Jen (cell cell_left rule)

/-! Stronger phase constraints on the same aligned Newton charges.
No extra bound on an orbit length, and no new simulated prefix. -/

theorem centreCharge_black_read (t:Nat)
    (a:cell t 0=true) (c:cell (t+2) 0=true)
    (d:cell (t+3) 0=false) (e:cell (t+4) 0=true):
    centreCharge t= !cell (t+3) 1:=by
  have hL2:cell (t+2) (-1)=true:=by
    have H:=cell_left (t+2) 0
    change cell (t+2) (-1)=(cell (t+3) 0 ^^ (cell (t+2) 0 || cell (t+2) 1)) at H
    rw [d,c] at H
    cases cell (t+2) 1 <;> exact H
  have hL3:cell (t+3) (-1)= !cell (t+3) 1:=by
    have H:=cell_left (t+3) 0
    change cell (t+3) (-1)=(cell (t+4) 0 ^^ (cell (t+3) 0 || cell (t+3) 1)) at H
    rw [e,d] at H
    cases E:cell (t+3) 1 <;> rw [E] at H <;> exact H
  have w2:cell (t+2) (-2)=cell (t+3) 1:=by
    have H:=cell_left (t+2) (-1)
    change cell (t+2) (-2)=(cell (t+3) (-1) ^^ (cell (t+2) (-1) || cell (t+2) 0)) at H
    rw [hL2,c,hL3] at H
    cases E:cell (t+3) 1 <;> rw [E] at H <;> exact H
  rw [centreCharge_read,a,w2]
  cases cell (t+3) 1 <;> rfl

theorem alt_two_step {T:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (t:Nat) (ht:T≤t):
    cell (t+2) 0=cell t 0:=by
  rw [show t+2=t+1+1 by omega,alt (t+1) (by omega),alt t ht]
  cases cell t 0 <;> rfl

theorem alt_even_shift {T:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (t:Nat) (ht:T≤t) (k:Nat):
    cell (t+2*k) 0=cell t 0:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [show t+2*(k+1)=t+2*k+2 by omega,alt_two_step alt (t+2*k) (by omega),ih]

theorem alt_same_parity {T t u:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0)
    (ht:T≤t) (hu:T≤u) (p:t%2=u%2):
    cell t 0=cell u 0:=by
  by_cases H:t≤u
  · have E:u=t+2*((u-t)/2):=by omega
    have L:=alt_even_shift alt t ht ((u-t)/2)
    rwa [←E,eq_comm] at L
  · have E:t=u+2*((t-u)/2):=by omega
    have L:=alt_even_shift alt u hu ((t-u)/2)
    rwa [←E] at L

theorem black_phase_exact_read {T t:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0)
    (ht:T≤t) (a:cell t 0=true):
    centreCharge t= !cell (t+3) 1:=by
  have c:cell (t+2) 0=true:=(alt_two_step alt t ht).trans a
  have d:cell (t+3) 0=false:=by
    rw [show t+3=t+2+1 by omega,alt (t+2) (by omega),c];rfl
  have e:cell (t+4) 0=true:=(alt_two_step alt (t+2) (by omega)).trans c
  exact centreCharge_black_read t a c d e

/-- A black right-one bit on a white central phase forces that bit
white two ticks later. This is the actual east-to-centre coupling. -/
theorem right_one_no_two_black (t:Nat)
    (W:cell t 0=false) (B:cell (t+1) 0=true)
    (X:cell t 1=true):
    cell (t+2) 1=false:=by
  have y:cell (t+1) 1=true:=by
    change (cell t 0 ^^ (cell t 1 || cell t 2))=true
    rw [W,X];cases cell t 2 <;> rfl
  change (cell (t+1) 0 ^^ (cell (t+1) 1 || cell (t+1) 2))=false
  rw [B,y];cases cell (t+1) 2 <;> rfl

/-- Across black phases, the charge bits form a golden-mean language:
two successive sampled zeros cannot occur. -/
theorem black_charge_no_two_zero {T t:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0)
    (ht:T≤t) (a:cell t 0=true)
    (z:centreCharge t=false):
    centreCharge (t+2)=true:=by
  have H:=black_phase_exact_read alt ht a
  have x:cell (t+3) 1=true:=by
    rw [z] at H
    have k (v:Bool) (e:false= !v):v=true:=by
      cases v
      · cases e
      · rfl
    exact k _ H
  have c:cell (t+2) 0=true:=(alt_two_step alt t ht).trans a
  have d:cell (t+3) 0=false:=by
    rw [show t+3=t+2+1 by omega,alt (t+2) (by omega),c];rfl
  have e:cell (t+4) 0=true:=(alt_two_step alt (t+2) (by omega)).trans c
  have y:=right_one_no_two_black (t+3) d e x
  have V:=black_phase_exact_read alt (t:=t+2) (by omega) c
  rw [show t+2+3=t+3+2 by omega,y] at V
  exact V

/-- White phases are the complementary samples: two successive
sampled ones cannot occur, once the preceding tick belongs to the tail. -/
theorem white_charge_no_two_one {T t:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0)
    (ht:T<t) (a:cell t 0=false)
    (z:centreCharge t=true):
    centreCharge (t+2)=false:=by
  have b:cell (t-1) 0=true:=by
    have H:=alt (t-1) (by omega)
    rw [show t-1+1=t by omega,a] at H
    have k (v:Bool) (e:false= !v):v=true:=by
      cases v
      · cases e
      · rfl
    exact k _ H
  have A:=black_phase_from_alt alt (t:=t-1) (by omega) b
  rw [show t-1+1=t by omega,z] at A
  have q:centreCharge (t-1)=false:=by
    have k (v:Bool) (e:true= !v):v=false:=by
      cases v
      · rfl
      · cases e
    exact k _ A
  have Z:=black_charge_no_two_zero alt (t:=t-1) (by omega) b q
  have B:cell (t+1) 0=true:=by rw [alt t (by omega),a];rfl
  have Y:=black_phase_from_alt alt (t:=t+1) (by omega) B
  rw [show t-1+2=t+1 by omega] at Z
  rw [show t+1+1=t+2 by omega,Z] at Y
  exact Y

theorem adjacent_charge_selects_white {T t:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (ht:T≤t)
    (E:centreCharge t=centreCharge (t+1)):
    cell t 0=false:=by
  cases a:cell t 0
  · rfl
  · have X:=black_phase_from_alt alt ht a
    rw [←E] at X
    have impossible (v:Bool):v≠ !v:=by cases v <;> decide
    exact False.elim (impossible _ X)

theorem two_charge_selects_phase {T t:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0) (ht:T<t)
    (E:centreCharge t=centreCharge (t+2)):
    cell t 0=centreCharge t:=by
  cases a:cell t 0 <;> cases z:centreCharge t
  · rfl
  · have X:=white_charge_no_two_one alt ht a z
    rw [←E,z] at X
    cases X
  · have X:=black_charge_no_two_zero alt (by omega) a z
    rw [←E,z] at X
    cases X
  · rfl

/-- The two sides of the residual test can be found at completely
different late seams: no simultaneous witness is needed. -/
def LeftPhaseWitness (r:Nat):Prop:=
  seamResidual r≠centreCharge (seamTime r-1) ∨
    (centreCharge (seamTime r)=true ∧
     centreCharge (seamTime r+2)=true)

def RightPhaseWitness (r:Nat):Prop:=
  seamResidual r≠centreCharge (seamTime r+1) ∨
    (centreCharge (seamTime r)=false ∧
     centreCharge (seamTime r+2)=false)

private theorem eq_not_of_ne {a b:Bool} (h:a≠b):b= !a:=by
  cases a <;> cases b <;> simp_all

theorem left_witness_selects_black {T r:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0)
    (hr:1≤r) (ht:T<seamTime r) (W:LeftPhaseWitness r):
    cell (seamTime r) 0=true:=by
  rcases W with L|⟨a,b⟩
  · have E:centreCharge (seamTime r-1)=centreCharge (seamTime r-1+1):=by
      rw [show seamTime r-1+1=seamTime r by omega,seam_charge_residual r hr]
      exact eq_not_of_ne L
    have C:=adjacent_charge_selects_white alt (by omega) E
    have B:=alt (seamTime r-1) (by omega)
    rw [show seamTime r-1+1=seamTime r by omega,C] at B
    exact B
  · have C:=two_charge_selects_phase alt ht (a.trans b.symm)
    exact C.trans a

theorem right_witness_selects_white {T r:Nat}
    (alt:∀s≥T,cell (s+1) 0= !cell s 0)
    (hr:1≤r) (ht:T<seamTime r) (W:RightPhaseWitness r):
    cell (seamTime r) 0=false:=by
  rcases W with R|⟨a,b⟩
  · have E:centreCharge (seamTime r)=centreCharge (seamTime r+1):=by
      rw [seam_charge_residual r hr]
      exact (eq_not_of_ne R).symm
    exact adjacent_charge_selects_white alt (by omega) E
  · have C:=two_charge_selects_phase alt ht (a.trans b.symm)
    exact C.trans a

theorem no_alt_of_separate_cofinal_witnesses
    (L:∀T,∃r≥1,T<seamTime r ∧ LeftPhaseWitness r)
    (R:∀T,∃r≥1,T<seamTime r ∧ RightPhaseWitness r):
    ¬∃T,∀s≥T,cell (s+1) 0= !cell s 0:=by
  rintro ⟨T,alt⟩
  obtain ⟨r,hr,ht,LW⟩:=L T
  obtain ⟨s,hs,hu,RW⟩:=R T
  have P:seamTime r%2=seamTime s%2:=by unfold seamTime;omega
  have C:=alt_same_parity alt (by omega : T≤seamTime r) (by omega : T≤seamTime s) P
  rw [left_witness_selects_black alt hr ht LW,right_witness_selects_white alt hs hu RW] at C
  cases C

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing

namespace Ruliology.CellularAutomata.Rule30DyadicBandCrossing
open Rule30MahlerLucasEastAlgebra Rule30Diagonals
theorem block_basis (h q e b:Nat) (he:e<2^h):
    binom2 (2^h*q+e) b=true ↔
      binom2 e (b%2^h)=true ∧ binom2 q (b/2^h)=true:=by
  have hm:b%2^h<2^h:=Nat.mod_lt _ (Nat.two_pow_pos h)
  have bd:b=2^h*(b/2^h)+b%2^h:=by
    rw [Nat.add_comm,Nat.mod_add_div]
  have bb (i:Nat):b.testBit i=(if i<h then (b%2^h).testBit i else (b/2^h).testBit (i-h)):=by
    calc
      b.testBit i = (2^h*(b/2^h)+b%2^h).testBit i := congrArg (fun x=>x.testBit i) bd
      _ = _ := Nat.testBit_two_pow_mul_add (b/2^h) hm i
  have tb (i:Nat):(2^h*q+e).testBit i=(if i<h then e.testBit i else q.testBit (i-h)) :=
    Nat.testBit_two_pow_mul_add q he i
  rw [subset_bits,subset_bits,subset_bits]
  constructor
  · intro H
    constructor
    · intro i bi
      have lo:i<h:=by
        by_cases L:i<h
        · exact L
        · have M:b%2^h<2^i:=Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide:0<2) (by omega))
          rw [Nat.testBit_lt_two_pow M] at bi
          cases bi
      have v:=H i
      rw [bb,tb,ite_eq_left lo,ite_eq_left lo] at v
      exact v bi
    · intro i bi
      have v:=H (i+h)
      rw [bb,tb,ite_eq_right (by omega),ite_eq_right (by omega),show i+h-h=i by omega] at v
      exact v bi
  · rintro ⟨L,H⟩ i bi
    by_cases lo:i<h
    · rw [bb,ite_eq_left lo] at bi
      rw [tb,ite_eq_left lo]
      exact L i bi
    · rw [bb,ite_eq_right lo] at bi
      rw [tb,ite_eq_right lo]
      exact H (i-h) bi

/-- The mask at M+e (0≤e<8) is the product of a low three-bit
submask test and an ordinary high-band size bound. -/
theorem seam_plus_basis (r e b:Nat) (he:e<8):
    binom2 (seamTime r+e) b=true ↔
      binom2 e (b%8)=true ∧ b/8<2^r:=by
  unfold seamTime
  change binom2 (2^3*(2^r-1)+e) b=true ↔ _
  rw [block_basis 3 (2^r-1) e b he,all_ones_basis]

/-- At the preceding tick, the low four-bit submask admits exactly
the residues 0,…,7, independently of r. -/
theorem seam_minus_basis (r b:Nat) (hr:1≤r):
    binom2 (seamTime r-1) b=true ↔ b%16<8 ∧ b/16<2^(r-1):=by
  have P:2^r=2*2^(r-1):=by
    rw [show r=r-1+1 by omega,Nat.pow_succ]
    rw [show r-1+1-1=r-1 by omega,Nat.mul_comm]
  have pos:=Nat.two_pow_pos (r-1)
  have E:seamTime r-1=2^4*(2^(r-1)-1)+(2^3-1):=by
    unfold seamTime
    rw [P]
    change 8*(2*2^(r-1)-1)-1=16*(2^(r-1)-1)+7
    omega
  rw [E,block_basis 4 (2^(r-1)-1) 7 b (by decide),all_ones_basis]
  change binom2 (2^3-1) (b%16)=true ∧ b/16<2^(r-1) ↔ _
  rw [all_ones_basis]

/-- All the masks needed by the separated tests, as direct support
parities, with no spacetime loop. -/
def seamPlusRead (r e:Nat):Bool:=
  decide (((chargeSupport 1 (seamTime r+e)).filter
    (fun b=>decide (binom2 e (b%8)=true ∧ b/8<2^r))).length%2=1)
def seamMinusRead (r:Nat):Bool:=
  decide (((chargeSupport 1 (seamTime r-1)).filter
    (fun b=>decide (b%16<8 ∧ b/16<2^(r-1)))).length%2=1)

theorem seamPlusRead_exact (r e:Nat) (he:e<8):
    centreCharge (seamTime r+e)=seamPlusRead r e:=by
  unfold centreCharge seamPlusRead
  rw [eval_count_parity]
  have P:(binom2 (seamTime r+e))=
      (fun b=>decide (binom2 e (b%8)=true ∧ b/8<2^r)):=by
    funext b
    apply eq_bool_of_true_iff
    rw [decide_eq_true_eq]
    exact seam_plus_basis r e b he
  rw [P]

theorem seamMinusRead_exact (r:Nat) (hr:1≤r):
    centreCharge (seamTime r-1)=seamMinusRead r:=by
  unfold centreCharge seamMinusRead
  rw [eval_count_parity]
  have P:(binom2 (seamTime r-1))=
      (fun b=>decide (b%16<8 ∧ b/16<2^(r-1))):=by
    funext b
    apply eq_bool_of_true_iff
    rw [decide_eq_true_eq]
    exact seam_minus_basis r b hr
  rw [P]

def SupportBlackWitness (r:Nat):Prop:=
  seamResidual r≠seamMinusRead r ∨
    (seamResidual r=false ∧ seamPlusRead r 2=true)

def SupportWhiteWitness (r:Nat):Prop:=
  seamResidual r≠seamPlusRead r 1 ∨
    (seamResidual r=true ∧ seamPlusRead r 2=false)

theorem support_black_iff (r:Nat) (hr:1≤r):
    SupportBlackWitness r ↔ LeftPhaseWitness r:=by
  unfold SupportBlackWitness LeftPhaseWitness
  rw [seam_charge_residual r hr,seamMinusRead_exact r hr,seamPlusRead_exact r 2 (by decide)]
  have E (v:Bool):(v=false)↔(!v)=true:=by cases v <;> decide
  rw [E]

theorem support_white_iff (r:Nat) (hr:1≤r):
    SupportWhiteWitness r ↔ RightPhaseWitness r:=by
  unfold SupportWhiteWitness RightPhaseWitness
  rw [seam_charge_residual r hr,seamPlusRead_exact r 1 (by decide),seamPlusRead_exact r 2 (by decide)]
  have E (v:Bool):(v=true)↔(!v)=false:=by cases v <;> decide
  rw [E]

/-- Independent cofinal recurrence of two exact support-phase
selectors suffices. Neither recurrence is proved by the identities. -/
theorem no_alt_of_separate_support_parities
    (L:∀T,∃r≥1,T<seamTime r ∧ SupportBlackWitness r)
    (R:∀T,∃r≥1,T<seamTime r ∧ SupportWhiteWitness r):
    ¬∃T,∀s≥T,Rule30Jen.cell (s+1) 0= !Rule30Jen.cell s 0:=by
  apply no_alt_of_separate_cofinal_witnesses
  · intro T
    obtain ⟨r,hr,ht,H⟩:=L T
    exact ⟨r,hr,ht,(support_black_iff r hr).1 H⟩
  · intro T
    obtain ⟨r,hr,ht,H⟩:=R T
    exact ⟨r,hr,ht,(support_white_iff r hr).1 H⟩

end Ruliology.CellularAutomata.Rule30DyadicBandCrossing
