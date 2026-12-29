module

public import Ruliology.CellularAutomata.Rule30StrikeOriginRigidity
public import Ruliology.CellularAutomata.Rule30StrikeCutoffFixture

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! A uniform obstruction to parity survival from a single right-rim
doubling. On genuine singleton trajectories, arbitrarily many
gap parity changes can be reproduced before either strike reaches
the centre. This is not a counterexample to central aperiodicity. -/
namespace Ruliology.CellularAutomata.Rule30StrikeParityCancellation
open Rule30Realization (seed)
open Rule30Strikes
open Rule30StrikePeriods (diag Follows follows_tail)
open Rule30StrikeOriginRigidity
open Rule30RightPeriods (Per per_R_periodic)
open Rule30Diagonals (R)

def gap (a b n:Nat):Nat:=edgeRow b n-edgeRow a n

theorem row_order {a b:Nat} (ab:a≤b) (n:Nat):edgeRow a n≤edgeRow b n:=
  strike_order (x:=seed) (p:=(a,(a:Int))) (q:=(b,(b:Int))) (by simp) ab n

theorem row_bound (a n:Nat):a≤edgeRow a n:=
  (strike_row (x:=seed) (a,(a:Int)) n).1

theorem row_step_bound (a n:Nat):
    edgeRow a n≤edgeRow a (n+1) ∧ edgeRow a (n+1)≤edgeRow a n+1:=by
  rw [rim_step]
  split <;> omega

/-- Two ordered strikes change their row gap by at most one per level. -/
theorem gap_step_bound {a b:Nat} (ab:a≤b) (n:Nat):
    gap a b n≤gap a b (n+1)+1 ∧ gap a b (n+1)≤gap a b n+1:=by
  have P:=row_step_bound a n
  have Q:=row_step_bound b n
  have H:=row_order ab n
  have I:=row_order ab (n+1)
  unfold gap
  omega

/-- The gap changes parity precisely when the two next turns
disagree. This includes mergers at the last unit gap. -/
theorem gap_flip_iff_turns {a b:Nat} (ab:a≤b) (n:Nat):
    gap a b (n+1)%2≠gap a b n%2 ↔
      R (n+1) (edgeRow a n)≠R (n+1) (edgeRow b n):=by
  have H:=row_order ab n
  have I:=row_order ab (n+1)
  unfold gap
  rw [rim_step a n,rim_step b n] at I ⊢
  cases E:R (n+1) (edgeRow a n) <;> cases F:R (n+1) (edgeRow b n) <;>
    simp [E,F] at I ⊢ <;> omega

/-- XOR of the OR input driving diagonal j+2, over an exact interval. -/
def orCharge (j u:Nat):Nat→Bool
  | 0=>false
  | l+1=>xor (orCharge j u l) (R (j+1) (u+l)||R j (u+l))

theorem R_interval (j u:Nat):∀l,R (j+2) (u+l)=xor (R (j+2) u) (orCharge j u l)
  | 0=>by simp [orCharge]
  | l+1=>by
    rw [show u+(l+1)=u+l+1 by omega,Rule30Diagonals.R_step,R_interval j u l,orCharge]
    cases R (j+2) u <;> cases orCharge j u l <;>
      cases (R (j+1) (u+l)||R j (u+l)) <;> rfl

/-- Exact parity transport of a gap from two adjacent support
readings. The OR parity between its current endpoints is the
correction at the next level. -/
theorem gap_flip_iff_or_charge {a b:Nat} (ab:a≤b) (j:Nat):
    gap a b (j+2)%2≠gap a b (j+1)%2 ↔
      orCharge j (edgeRow a (j+1)) (gap a b (j+1))=true:=by
  rw [gap_flip_iff_turns ab (j+1)]
  have H:edgeRow a (j+1)+gap a b (j+1)=edgeRow b (j+1):=by
    unfold gap
    have I:=row_order ab (j+1)
    omega
  have E:=R_interval j (edgeRow a (j+1)) (gap a b (j+1))
  rw [H] at E
  rw [E]
  cases R (j+2) (edgeRow a (j+1)) <;>
    cases orCharge j (edgeRow a (j+1)) (gap a b (j+1)) <;> decide

/-- Parity of all common-flight OR charges; j+1 is the starting
right-diagonal level, l the number of further steps. -/
def flightCharge (a b j:Nat):Nat→Bool
  | 0=>false
  | l+1=>xor (flightCharge a b j l)
      (orCharge (j+l) (edgeRow a (j+l+1)) (gap a b (j+l+1)))

theorem flightCharge_exact {a b:Nat} (ab:a≤b) (j:Nat):∀l,
    flightCharge a b j l=true ↔ gap a b (j+1+l)%2≠gap a b (j+1)%2
  | 0=>by simp [flightCharge]
  | l+1=>by
    have H:=flightCharge_exact ab j l
    have G:=gap_flip_iff_or_charge ab (j+l)
    rw [show j+l+2=j+1+(l+1) by omega,show j+l+1=j+1+l by omega] at G
    rw [flightCharge]
    have E:orCharge (j+l) (edgeRow a (j+l+1)) (gap a b (j+l+1))=
        orCharge (j+l) (edgeRow a (j+1+l)) (gap a b (j+1+l)):=by
      congr 2 <;> omega
    rw [E]
    generalize flightCharge a b j l=c at H ⊢
    generalize orCharge (j+l) (edgeRow a (j+1+l)) (gap a b (j+1+l))=q at G ⊢
    cases c <;> cases q <;> simp at H G ⊢ <;> omega

/-- A nonzero gap cannot keep its parity until the end of the true
western depth: parity preservation would imply a constant gap. -/
theorem gap_parity_break {a b:Nat} (ab:a≤b) (n:Nat)
    (pos:0<gap a b n):
    ∃k,0<k ∧ k≤(diag (strike seed (b,b) n)).toNat ∧
      gap a b (n+k)%2≠gap a b n%2:=by
  have H:edgeRow a n<edgeRow b n:=by unfold gap at pos;omega
  obtain ⟨k,hk,C⟩:=edge_gap_cannot_stabilize a b n H
  apply Classical.byContradiction
  intro no
  have Par:∀i≤k,gap a b (n+i)%2=gap a b n%2:=by
    intro i hi
    by_cases E:i=0
    · simp [E]
    · apply Classical.byContradiction
      intro N
      exact no ⟨i,by omega,Nat.le_trans hi hk,N⟩
  have Eq:∀i≤k,gap a b (n+i)=gap a b n:=by
    intro i
    induction i with
    | zero=>simp
    | succ i ih=>
      intro hi
      have A:=ih (by omega)
      have B:=gap_step_bound ab (n+i)
      have D:=Par (i+1) hi
      rw [show n+(i+1)=n+i+1 by omega] at D ⊢
      omega
  have V:=Eq k (by omega)
  have W:=row_order ab (n+k)
  unfold gap at V
  change edgeRow b (n+k)≠edgeRow a (n+k)+(edgeRow b n-edgeRow a n) at C
  omega

/-- If the two original strikes have different eventual periods, they
remain at strictly different rows at every common diagonal level. -/
theorem distinct_period_positive_gap {a b P:Nat} (ab:a≤b)
    (A:Follows seed (a,a) P) (B:¬Follows seed (b,b) P):
    ∀n,0<gap a b n:=by
  intro n
  have O:=row_order ab n
  by_cases E:edgeRow a n=edgeRow b n
  · have U:=strike_level (x:=seed) (a,(a:Int)) n
    have V:=strike_level (x:=seed) (b,(b:Int)) n
    have F:strike seed (a,(a:Int)) n=strike seed (b,(b:Int)) n:=
      Prod.ext E (by dsimp [edgeRow] at E;simp only at U V;omega)
    apply False.elim
    apply B
    rw [←follows_tail (x:=seed) (q:=(b,(b:Int))) n P,←F,
      follows_tail (x:=seed) (q:=(a,(a:Int))) n P]
    exact A
  · unfold gap
    omega

/-- The first cluster cut at period one separates age zero from
every age H>=2. The exact cutoff was already certified from #865. -/
theorem base_positive (H:Nat) (h:2≤H):∀n,0<gap 0 H n:=
  distinct_period_positive_gap (Nat.zero_le H)
    ((Rule30StrikeCutoffFixture.cutoff_one 0).2 (by decide))
    (fun A=>by have B: H<2:=(Rule30StrikeCutoffFixture.cutoff_one H).1 A;omega)

def Flips (f:Nat→Nat) (n d:Nat):Nat→Prop
  | 0=>n≤d
  | k+1=>∃m,n<m ∧ f m%2≠f n%2 ∧ Flips f m d k

theorem flips_start {f:Nat→Nat} {n d k:Nat} (F:Flips f n d k):n≤d:=by
  induction k generalizing n with
  | zero=>exact F
  | succ k ih=>
    obtain ⟨m,hm,_,R⟩:=F
    have E:=ih R
    omega

theorem flips_transfer {f g:Nat→Nat} {n d k:Nat}
    (eq:∀i≤d,g i=f i) (F:Flips f n d k):Flips g n d k:=by
  induction k generalizing n with
  | zero=>exact F
  | succ k ih=>
    obtain ⟨m,hm,E,Q⟩:=F
    have M:=flips_start Q
    refine ⟨m,hm,?_,ih Q⟩
    rw [eq m M,eq n (by omega)]
    exact E

/-- Every permanently separated true edge pair has arbitrarily
many subsequent parity flips. The proof does not run a finite
search or rely on a preset horizon. -/
theorem arbitrary_flips {a b:Nat} (ab:a≤b) (pos:∀n,0<gap a b n):
    ∀k n,∃d,Flips (gap a b) n d k:=by
  intro k
  induction k with
  | zero=>intro n;exact ⟨n,Nat.le_refl n⟩
  | succ k ih=>
    intro n
    obtain ⟨i,hi,_,B⟩:=gap_parity_break ab n (pos n)
    obtain ⟨d,D⟩:=ih (n+i)
    exact ⟨d,n+i,by omega,B,D⟩

/-- At every finite level prefix, a common shift equal to a period
of those diagonals exactly reproduces the gap history. -/
theorem gap_translate (a b d H:Nat) (P:Per d H):
    ∀n≤d,gap (a+H) (b+H) n=gap a b n:=by
  intro n hn
  unfold gap
  rw [rim_period_parallel d H P a n hn,rim_period_parallel d H P b n hn]
  omega

/-- For every dyadic period doubling and every required number of
subsequent odd/even changes, there are arbitrarily late genuine
right-edge starts H=2^h apart for which all these changes occur
while the two strikes are strictly east of the centre.
Consequently no uniform bound on the number of such corrections,
nor a no-compensation rule for the first odd record, can suffice. -/
theorem cofinal_record_flips (h J A k:Nat) (hh:1≤h)
    (P:Per J (2^h)) (N:¬Per (J+1) (2^h)):
    ∃a d,A≤a ∧ d<a ∧
      gap a (a+2^h) (J+1)%2=1 ∧
      Flips (gap a (a+2^h)) (J+1) d k ∧
      (∀n≤d,0<gap a (a+2^h) n) ∧
      (∀n≤d,0<(strike seed (a,a) n).2 ∧
        0<(strike seed (a+2^h,a+2^h) n).2):=by
  let H:=2^h
  have H2:2≤H:=Nat.pow_le_pow_right (by decide:0<2) hh
  have pos:=base_positive H H2
  obtain ⟨d,F⟩:=arbitrary_flips (Nat.zero_le H) pos k (J+1)
  let a:=(A+d+1)*2^d
  have aL:A+d+1≤a:=by
    dsimp [a]
    have V:1≤2^d:=Nat.two_pow_pos d
    calc
      A+d+1=(A+d+1)*1:=by simp
      _≤(A+d+1)*2^d:=Nat.mul_le_mul_left _ V
  have per:Per d a:=(per_R_periodic d).mul (A+d+1)
  have E:∀n≤d,gap a (a+H) n=gap 0 H n:=by
    intro n hn
    have G:=gap_translate 0 H d a per n hn
    simpa [Nat.add_comm H a] using G
  have FF:=flips_transfer E F
  refine ⟨a,d,by omega,by omega,dyadic_record_odd_gap J h a hh P N,FF,?_,?_⟩
  · intro n hn
    rw [E n hn]
    exact pos n
  · intro n hn
    have east (b i:Nat) (lt:i<b):0<(strike seed (b,b) i).2:=by
      have L:=strike_level (x:=seed) (b,(b:Int)) i
      have C:=row_bound b i
      dsimp [edgeRow] at C
      simp only at L
      omega
    exact ⟨east a n (by omega),east (a+2^h) n (Nat.lt_of_lt_of_le (by omega : n<a) (Nat.le_add_right a _))⟩

/-- At a dyadic record, alternation would require an exact
balance: the common-flight OR charge before the first crossing and
the remaining downward time of the second strike have opposite
parities. This separates the pre-crossing correction from the
terminal one-strike tail on the real orbit. -/
theorem record_compensation_split {T:Nat}
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0= !Rule30Jen.cell t 0)
    (J h a:Nat) (hh:1≤h) (ha:T≤a) (early:J+1<a)
    (P:Per J (2^h)) (N:¬Per (J+1) (2^h)):
    ∃u v,strike seed (a,a) u=(u,0) ∧
      strike seed (a+2^h,a+2^h) v=(v,0) ∧ u≤v ∧
      J+1≤u ∧
      (flightCharge a (a+2^h) J (u-(J+1))=true ↔
        (v-edgeRow (a+2^h) u)%2=0):=by
  obtain ⟨u,hu,_,C⟩:=Rule30AlternatingStrikeArrival.singleton_edge_arrival alt a ha
  have B:T≤a+2^h:=Nat.le_trans ha (Nat.le_add_right a _)
  obtain ⟨v,hv,_,D⟩:=Rule30AlternatingStrikeArrival.singleton_edge_arrival alt _ B
  have ab:a≤a+2^h:=Nat.le_add_right a _
  have O:=Rule30AlternatingStrikeArrival.edge_arrival_order alt a (a+2^h) u v ha ab C D
  have E:=Rule30AlternatingStrikeArrival.edge_arrival_parity alt a (a+2^h) u v ha ab C D
  have F:=dyadic_record_odd_gap J h a hh P N
  have H:=flightCharge_exact ab J (u-(J+1))
  rw [show J+1+(u-(J+1))=u by omega] at H
  have R:edgeRow a u=u:=congrArg Prod.fst C
  have K:edgeRow (a+2^h) u≤v:=by
    have M (b u v:Nat) (le:u≤v) (E:strike seed (b,b) v=(v,0)):edgeRow b u≤v:=by
      have W:=strike_row (x:=seed) (strike seed (b,(b:Int)) u) (v-u)
      rw [←strike_add,show u+(v-u)=v by omega,E] at W
      exact W.1
    exact M _ _ _ O D
  have Y:=row_order ab u
  rw [R] at Y
  have G:gap a (a+2^h) u=edgeRow (a+2^h) u-u:=by unfold gap;rw [R]
  refine ⟨u,v,C,D,O,by omega,?_⟩
  rw [H,G]
  change gap a (a+2^h) (J+1)%2=1 at F
  omega

end Ruliology.CellularAutomata.Rule30StrikeParityCancellation
