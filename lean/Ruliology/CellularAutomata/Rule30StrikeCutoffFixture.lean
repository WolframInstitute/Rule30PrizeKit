module

public import Ruliology.CellularAutomata.Rule30StrikePeriods

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! Independent exact edge-cutoff fixture for Herbert's pinned PR #865.
Four finite certificates imply unbounded-in-time claims via the
white-wall and strike theorems. Not central-column periodicity. -/
namespace Ruliology.CellularAutomata.Rule30StrikeCutoffFixture
open Rule30Jen (cell cell_eq_false_of_lt)
open Rule30Diagonals (D D_zero D_one D_step)
open Rule30Realization (evol seed evol_seed)
open Rule30Strikes
open Rule30StrikePeriods
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rowStep (x:Nat):Nat:=(x<<<2)^^^((x<<<1)|||x)
def packed : Nat→Nat
  | 0=>1
  | t+1=>rowStep (packed t)

private theorem rowStep_bit (x j:Nat):
    (rowStep x).testBit j=
      xor (if 2≤j then x.testBit (j-2) else false)
        ((if 1≤j then x.testBit (j-1) else false)||x.testBit j):=by
  unfold rowStep
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  by_cases h2:2≤j <;> by_cases h1:1≤j <;> simp [h2,h1]

theorem packed_bit (t j:Nat):(packed t).testBit j=D j t:=by
  induction t generalizing j with
  | zero=>
    cases j with
    | zero=>rfl
    | succ j=>
      unfold D cell packed
      rw [show (1:Nat).testBit (j+1)=false by
        exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega:j+1≠0))]
      simp
      omega
  | succ t ih=>
    rw [packed,rowStep_bit]
    cases j with
    | zero=>rw [ih];simp [D_zero]
    | succ j=>
      cases j with
      | zero=>
        simp only [show ¬2≤1 by decide,show 1≤1 by decide,ite_false,ite_true,Nat.sub_self]
        rw [ih 0,ih 1,D_zero,D_one]
        rfl
      | succ j=>
        rw [show j+1+1=j+2 by omega,ite_eq_left (by omega:2≤j+2),ite_eq_left (by omega:1≤j+2),
          show j+2-2=j by omega,show j+2-1=j+1 by omega,ih,ih,ih,D_step]

structure Cursor where
  t:Nat
  j:Nat
  bits:Nat
deriving DecidableEq

def cursorStep (c:Cursor):Cursor:=
  if c.j=0 then ⟨c.t+1,c.j+1,rowStep c.bits⟩
  else if c.bits.testBit (c.j-1) then ⟨c.t,c.j-1,c.bits⟩
  else ⟨c.t+1,c.j+1,rowStep c.bits⟩

def walk (c:Cursor):Nat→Cursor
  | 0=>c
  | n+1=>cursorStep (walk c n)

def physical (c:Cursor):Cell:=(c.t,(c.j:Int)-c.t)

private theorem next_exact (c:Cursor) (H:c.bits=packed c.t):
    physical (cursorStep c)=next seed (physical c) ∧ (cursorStep c).bits=packed (cursorStep c).t:=by
  unfold cursorStep next physical
  by_cases Z:c.j=0
  · rw [ite_eq_left Z]
    have W:evol seed c.t ((c.j:Int)-c.t-1)=false:=by rw [evol_seed];exact cell_eq_false_of_lt _ _ (by omega)
    rw [ite_eq_right (by simp [W])]
    constructor
    · change (c.t+1,((c.j+1:Nat):Int)-(c.t+1:Nat))=(c.t+1,(c.j:Int)-c.t)
      congr 1 <;> omega
    · rw [H];rfl
  · rw [ite_eq_right Z]
    have R:evol seed c.t ((c.j:Int)-c.t-1)=c.bits.testBit (c.j-1):=by
      rw [evol_seed,H,packed_bit]
      unfold D
      congr 1
      omega
    rw [R]
    cases E:c.bits.testBit (c.j-1)
    · simp [H,packed]
      omega
    · simp [H]
      omega

theorem walk_exact (t j:Nat):∀n,
    physical (walk ⟨t,j,packed t⟩ n)=strike seed (t,(j:Int)-t) n ∧
    (walk ⟨t,j,packed t⟩ n).bits=packed (walk ⟨t,j,packed t⟩ n).t:=by
  intro n
  induction n with
  | zero=>exact ⟨rfl,rfl⟩
  | succ n ih=>
    obtain ⟨A,B⟩:=next_exact _ ih.2
    rw [ih.1] at A
    exact ⟨A,B⟩

/-- A returning finite prefix propagates to all later rows. -/
theorem prefix_period (T J P:Nat) (_ht:1≤T)
    (base:∀j≤J,D j (T+P)=D j T):
    ∀t≥T,∀j≤J,D j (t+P)=D j t:=by
  have H:∀n,∀j≤J,D j (T+n+P)=D j (T+n):=by
    intro n
    induction n with
    | zero=>simpa using base
    | succ n ih=>
      intro j hj
      cases j with
      | zero=>simp [D_zero]
      | succ j=>
        cases j with
        | zero=>rw [show T+(n+1)+P=T+n+P+1 by omega,D_one,
          show T+(n+1)=T+n+1 by omega,D_one]
        | succ j=>
          rw [show T+(n+1)+P=T+n+P+1 by omega,show T+(n+1)=T+n+1 by omega,
            D_step,D_step,ih j (by omega),ih (j+1) (by omega),ih (j+2) hj]
  intro t ht' j hj
  simpa only [show T+(t-T)=t by omega] using H (t-T) j hj

theorem permanent_white (T J P:Nat) (pos:0<P)
    (per:∀t≥T,D J (t+P)=D J t)
    (base:∀r<P,D J (T+r)=false):∀t≥T,D J t=false:=by
  intro t ht
  induction t using Nat.strongRecOn with
  | ind t ih=>
    by_cases H:t<T+P
    · have E:=base (t-T) (by omega)
      rwa [show T+(t-T)=t by omega] at E
    · have E:=per (t-P) (by omega)
      rw [show t-P+P=t by omega] at E
      rw [E,ih (t-P) (by omega) (by omega)]

theorem permanent_anti (T J P:Nat) (hj:1≤J)
    (per:∀t≥T,∀j≤J,D j (t+P)=D j t)
    (white:∀t≥T,D J t=false) (base:D (J+1) (T+P)≠D (J+1) T):
    ∀t≥T,D (J+1) (t+P)≠D (J+1) t:=by
  have H:∀n,D (J+1) (T+n+P)≠D (J+1) (T+n):=by
    intro n
    induction n with
    | zero=>simpa using base
    | succ n ih=>
      rw [show T+(n+1)+P=T+n+P+1 by omega,show T+(n+1)=T+n+1 by omega,
        show J+1=(J-1)+2 by omega,D_step,D_step,
        show J-1+1=J by omega,show J-1+2=J+1 by omega,
        white _ (by omega),white _ (by omega),per (T+n) (by omega) (J-1) (by omega)]
      cases A:D (J-1) (T+n) <;> cases B:D (J+1) (T+n+P) <;>
        cases C:D (J+1) (T+n) <;> simp_all
  intro t ht
  simpa only [show T+(t-T)=t by omega] using H (t-T)

private theorem seed_left:∀z<0,seed z=false:=by
  intro z hz;simp [seed,show z≠0 by omega]
private theorem seed_black (t:Nat):Black seed (t,t):=by
  unfold Black
  rw [evol_seed]
  exact Rule30Diagonals.R_zero t

/-- Exact permanent-wall classifier for any explicitly certified
white wall and anti-periodic successor. -/
theorem wall_classifier (T J P:Nat) (pos:0<P)
    (per:∀t≥T,∀j≤J,D j (t+P)=D j t)
    (white:∀t≥T,D J t=false)
    (anti:∀t≥T,D (J+1) (t+P)≠D (J+1) t)
    (q:Cell) (hq:Black seed q) (ht:T≤q.1):
    Follows seed q P↔diag q<(J:Int):=by
  constructor
  · intro F
    obtain ⟨n,R⟩:=(follows_iff_return seed_left (by decide) hq pos).1 F
    let r:=strike seed q n
    have H:T≤r.1:=Nat.le_trans ht (strike_row q n).1
    have S: q.2<(J:Int)-q.1 ↔ r.2<(J:Int)-r.1:=
      strike_side (W:=fun t=>(J:Int)-t) (T:=T)
        (fun t ht=>by rw [evol_seed];exact white t ht) (fun t _=>by omega) hq ht n
    by_cases C:diag q<(J:Int)
    · exact C
    · exfalso
      have E:(J:Int)-r.1≤r.2:=by
        unfold diag at C
        by_cases Z:r.2<(J:Int)-r.1
        · have V:=S.2 Z
          omega
        · omega
      have K: (J:Int)<diag r:=by
        by_cases A:r.2=(J:Int)-r.1
        · have B:=strike_black hq n
          change evol seed r.1 r.2=true at B
          rw [A,evol_seed,show cell r.1 ((J:Int)-r.1)=D J r.1 from rfl,white _ H] at B
          contradiction
        · unfold diag;omega
      have z:(J+1:Nat)- (r.1:Int)≤r.2:=by unfold diag at K;omega
      have W:=R ((J+1:Nat)-(r.1:Int)) z
      rw [evol_seed,evol_seed] at W
      have U:D (J+1) (r.1+P)=D (J+1) r.1:=by
        unfold D
        rw [show ((J+1:Nat):Int)-(r.1+P:Nat)=((J+1:Nat):Int)-r.1-P by omega]
        exact W
      exact (anti r.1 H) U
  · intro west
    apply (follows_iff_return seed_left (by decide) hq pos).2
    refine ⟨0,?_⟩
    change PrefixReturn seed q P
    intro z hz
    rw [evol_seed,evol_seed]
    by_cases E:z< -(q.1:Int)
    · rw [cell_eq_false_of_lt _ _ (by omega),cell_eq_false_of_lt _ _ E]
    · let j:Nat:=(z+q.1).toNat
      have jbound:j≤J:=by unfold diag at west;dsimp [j];omega
      have V:=per q.1 ht j jbound
      unfold D at V
      have X:((j:Int)-q.1)=z:=by dsimp [j];omega
      have Y:((j:Int)-(q.1+P:Nat))=z-P:=by omega
      rw [X,Y] at V
      exact V

def WallCert (T J P:Nat):Prop:=
  packed T%2^(J+1)=packed (T+P)%2^(J+1) ∧
  (∀r:Fin P,(packed (T+r.val)).testBit J=false) ∧
  (packed (T+P)).testBit (J+1)≠(packed T).testBit (J+1)

instance (T J P:Nat):Decidable (WallCert T J P):=inferInstanceAs
  (Decidable (packed T%2^(J+1)=packed (T+P)%2^(J+1) ∧
    (∀r:Fin P,(packed (T+r.val)).testBit J=false) ∧
    (packed (T+P)).testBit (J+1)≠(packed T).testBit (J+1)))

theorem cert_wall (T J P:Nat) (ht:1≤T) (hj:1≤J) (pos:0<P) (C:WallCert T J P):
    (∀t≥T,∀j≤J,D j (t+P)=D j t) ∧
    (∀t≥T,D J t=false) ∧ (∀t≥T,D (J+1) (t+P)≠D (J+1) t):=by
  obtain ⟨A,B,C⟩:=C
  have E:∀j≤J,D j (T+P)=D j T:=by
    intro j hj
    have H:=congrArg (fun z:Nat=>z.testBit j) A
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at H
    simp only [show decide (j<J+1)=true by simp;omega,Bool.true_and,packed_bit] at H
    exact H.symm
  have per:=prefix_period T J P ht E
  have white:=permanent_white T J P pos (fun t ht=>per t ht J (by omega))
    (fun r hr=>by have H:=B ⟨r,hr⟩;simpa only [packed_bit] using H)
  have anti:=permanent_anti T J P hj per white (by simpa only [packed_bit] using C)
  exact ⟨per,white,anti⟩

def Landing (t T j:Nat):Prop:=
  physical (walk ⟨t,2*t,packed t⟩ (2*T-j))=(T,(j:Int)-T)
instance (t T j:Nat):Decidable (Landing t T j):=inferInstanceAs (Decidable (_ = (_:Cell)))

theorem landing_exact (t T j:Nat) (L:Landing t T j):
    strike seed (t,t) (2*T-j)=(T,(j:Int)-T):=by
  have E:=(walk_exact t (2*t) (2*T-j)).1
  rw [show ((2*t:Nat):Int)-t=t by omega] at E
  exact E.symm.trans L

theorem cert_cut (T J P E jlo jhi:Nat)
    (ht:1≤T) (hj:1≤J) (pos:0<P) (e:0<E)
    (C:WallCert T J P) (LL:Landing (E-1) T jlo) (HL:Landing E T jhi)
    (lo:jlo<J) (hi:J≤jhi):
    ∀t,Follows seed (t,t) P↔t<E:=by
  obtain ⟨per,white,anti⟩:=cert_wall T J P ht hj pos C
  have L:=landing_exact _ _ _ LL
  have R:=landing_exact _ _ _ HL
  have BL:=strike_black (seed_black (E-1)) (2*T-jlo)
  have BR:=strike_black (seed_black E) (2*T-jhi)
  rw [L] at BL
  rw [R] at BR
  have A: Follows seed (E-1,((E-1:Nat):Int)) P:=by
    apply (follows_tail (x:=seed) (q:=(E-1,((E-1:Nat):Int))) (2*T-jlo) P).1
    rw [L]
    exact (wall_classifier T J P pos per white anti _ BL (by omega)).2 (by unfold diag;omega)
  have B:¬Follows seed (E,(E:Int)) P:=by
    intro H
    have X:=(follows_tail (x:=seed) (q:=(E,(E:Int))) (2*T-jhi) P).2 H
    rw [R] at X
    have Z:=(wall_classifier T J P pos per white anti _ BR (by omega)).1 X
    unfold diag at Z
    omega
  obtain ⟨K,H⟩:=edge_cut pos
  have I:E-1<K:=(H _).1 A
  have U:¬E<K:=fun Z=>B ((H _).2 Z)
  have eq:K=E:=by omega
  simpa only [eq] using H

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cutoff_one : ∀t,Follows seed (t,t) 1↔t<2:=
  cert_cut 2 2 1 2 1 4 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cutoff_two : ∀t,Follows seed (t,t) 2↔t<4:=
  cert_cut 4 7 2 4 4 8 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cutoff_four : ∀t,Follows seed (t,t) 4↔t<16:=
  cert_cut 31 28 4 16 27 33 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cutoff_eight : ∀t,Follows seed (t,t) 8↔t<196:=
  cert_cut 501 399 8 196 372 421 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide)

end Ruliology.CellularAutomata.Rule30StrikeCutoffFixture
