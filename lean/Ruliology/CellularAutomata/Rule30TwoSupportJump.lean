module

public import Ruliology.CellularAutomata.Rule30SingletonSupport

/-!
# Reading a later centre cell from two Newton supports

`twoSupportBit_correct` propagates the supports at `M-1` and `M` to any
date `n ≥ M ≥ 1`. `rank_cap_A_sharp` and `rank_cap_B_sharp` test the
cutoffs on arbitrary inputs. `singleton_closed_cap_error` tracks the last
ranks on the singleton itself. The transfer gives no sublinear time bound.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport
open Rule30MahlerLucasEastAlgebra Rule30Diagonals Rule30FiniteDiagonals

private theorem sum_congr (f g:Nat→Bool) (t:Nat)
    (h:∀r<t,f r=g r):xorSum f t=xorSum g t := by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [xorSum,xorSum,ih (fun r hr=>h r (by omega)),h t (by omega)]

theorem R_integral (k t:Nat):
    R (k+2) t=xorSum (fun r=>R (k+1) r || R k r) t := by
  induction t with
  | zero=>change Rule30Jen.cell 0 ((0:Int)-(k+2:Nat))=false
          simp [Rule30Jen.cell,show (k:Int)+2≠0 by omega]
  | succ t ih=>rw [R_step,ih,xorSum]

/-- From two known traces, every successive trace is obtained by
exclusive prefix parity of OR, because the further initial seed
bits are white. -/
def fromPair (P Q:Nat→Bool):Nat→Nat→Bool
  | 0,t=>P t
  | 1,t=>Q t
  | d+2,t=>xorSum (fun r=>fromPair P Q (d+1) r || fromPair P Q d r) t

theorem fromPair_exact (k:Nat):∀d t,fromPair (eval (support k)) (eval (support (k+1))) d t=R (k+d) t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih=>
    intro t
    cases d with
    | zero=>simpa [fromPair] using support_read k t
    | succ d=>
      cases d with
      | zero=>simpa [fromPair] using support_read (k+1) t
      | succ d=>
        rw [show k+(d+1+1)=k+d+2 by omega,R_integral]
        change xorSum (fun r=>fromPair (eval (support k)) (eval (support (k+1))) (d+1) r ||
          fromPair (eval (support k)) (eval (support (k+1))) d r) t=_
        apply sum_congr
        intro r hr
        rw [ih (d+1) (by omega) r,ih d (by omega) r,show k+(d+1)=k+d+1 by omega]

/-- Every path consumes one tick and at most two diagonal indices.
The two starting traces need only these clipped time prefixes. -/
theorem fromPair_congr (P Q P' Q':Nat→Bool):
    ∀ d t,
      (∀ r≤t-(d+1)/2,P r=P' r) →
      (∀ r≤t-d/2,Q r=Q' r) →
      fromPair P Q d t=fromPair P' Q' d t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih=>
    intro t hp hq
    cases d with
    | zero=>exact hp t (by omega)
    | succ d=>
      cases d with
      | zero=>exact hq t (by omega)
      | succ d=>
        change xorSum (fun r=>fromPair P Q (d+1) r || fromPair P Q d r) t=
          xorSum (fun r=>fromPair P' Q' (d+1) r || fromPair P' Q' d r) t
        apply sum_congr
        intro r hr
        rw [ih (d+1) (by omega) r
          (fun v hv=>hp v (by omega)) (fun v hv=>hq v (by omega)),
          ih d (by omega) r (fun v hv=>hp v (by omega)) (fun v hv=>hq v (by omega))]

def clip (C:Nat) (S:List Nat):List Nat:=S.filter fun a=>decide (a≤C)

theorem clip_read (C t:Nat) (S:List Nat) (ht:t≤C):eval (clip C S) t=eval S t:=by
  induction S with
  | nil=>rfl
  | cons a S ih=>
    unfold clip at ih
    by_cases cap:a≤C
    · simp [clip,cap,eval,ih]
    · simp only [clip,List.filter_cons,cap,decide_false,eval]
      rw [degree_outside (show t<a by omega)]
      simpa using ih

/-- Computes the arbitrary central bit n ≥ M from the two supports
of indices M−1 and M. At input only the clipped ranks are needed. -/
def twoSupportBit (M n:Nat) (A B:List Nat):Bool:=
  let d:=n-M+1
  fromPair (eval (clip (n-(d+1)/2) A)) (eval (clip (n-d/2) B)) d n

/-- For `1 ≤ M ≤ n` the clipped supports at `M-1` and `M` suffice to
compute the singleton centre at time `n`. -/
theorem twoSupportBit_correct (M n:Nat) (hm:1≤M) (hn:M≤n):
    twoSupportBit M n (support (M-1)) (support M)=Rule30Jen.cell n 0:=by
  let d:=n-M+1
  unfold twoSupportBit
  change fromPair (eval (clip (n-(d+1)/2) (support (M-1))))
    (eval (clip (n-d/2) (support M))) d n=_
  rw [fromPair_congr _ _ (eval (support (M-1))) (eval (support M)) d n
    (fun r hr=>clip_read _ r _ hr) (fun r hr=>clip_read _ r _ hr)]
  have H:=fromPair_exact (M-1) d n
  rw [show M-1+1=M by omega,show M-1+d=n by dsimp [d];omega,←center_eq_R] at H
  exact H

/-- For doubling the rank caps are floor((3M−1)/2) and
floor(3M/2), respectively. No support of index > M is provided.
No complexity bound is claimed for computing the two initial supports. -/
theorem double_from_two (M:Nat) (hm:1≤M):
    fromPair (eval (clip ((3*M-1)/2) (support (M-1))))
      (eval (clip (3*M/2) (support M))) (M+1) (2*M)=
      Rule30Jen.cell (2*M) 0:=by
  have H:=twoSupportBit_correct M (2*M) hm (by omega)
  unfold twoSupportBit at H
  simpa only [show 2*M-M+1=M+1 by omega,
    show 2*M-(M+1+1)/2=(3*M-1)/2 by omega,
    show 2*M-(M+1)/2=3*M/2 by omega] using H

/-- Pure support algebra: integration shifts each surviving mask
by one after XOR-normalized OR multiplication. -/
def supportAdvance (A B:List Nat):Nat→List Nat×List Nat
  | 0=>(A,B)
  | d+1=>
    let q:=supportAdvance A B d
    (q.2,(combined q.2 q.1).map (·+1))

theorem supportAdvance_exact (k d:Nat):
    supportAdvance (support k) (support (k+1)) d=
      (support (k+d),support (k+d+1)) := by
  induction d with
  | zero=>rfl
  | succ d ih=>
    rw [supportAdvance,ih]
    simp only [show k+(d+1)=k+d+1 by omega,support_step (k+d),
      show k+d+1+1=k+d+2 by omega]

/-- At dyadic target n, the top-degree membership of the second
component after n−M spatial transitions is exactly the centre. -/
theorem dyadic_from_support_pair (M e:Nat) (hm:1≤M) (h: M≤2^e):
    Rule30Jen.cell (2^e) 0=
      decide (2^e∈(supportAdvance (support (M-1)) (support M) (2^e-M)).2) := by
  have E:=supportAdvance_exact (M-1) (2^e-M)
  rw [show M-1+1=M by omega,show M-1+(2^e-M)+1=2^e by omega] at E
  rw [E]
  exact singleton_dyadic_center e

/-! Sharpness for arbitrary boundary supports, not for the singleton pair. -/
def pulse (C t:Nat):Bool := decide (t=C)
def silent (_:Nat):Bool := false
def inputA (b C:Nat):Nat→Bool := if b=0 then pulse C else silent
def inputB (b C:Nat):Nat→Bool := if b=1 then pulse C else silent

theorem pair_step (P Q:Nat→Bool) (k t:Nat):
    fromPair P Q (k+2) (t+1) =
      (fromPair P Q (k+2) t ^^ (fromPair P Q (k+1) t || fromPair P Q k t)) := by
  rfl

theorem pair_zero (d t:Nat):fromPair silent silent d t=false := by
  induction d using Nat.strongRecOn generalizing t with
  | ind d ih=>
    cases d with
    | zero=>rfl
    | succ d=> cases d with
      | zero=>rfl
      | succ d=>
        induction t with
        | zero=>rfl
        | succ t ht=>
          rw [pair_step,ht,ih (d+1) (by omega) t,ih d (by omega) t];rfl

/-- No pulse can outrun the speed-two diagonal front. -/
theorem pulse_before (b C:Nat) (_hb:b≤1):
    ∀ d t, d+2*C>b+2*t →
      fromPair (inputA b C) (inputB b C) d t=false := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih=>
    intro t h
    cases d with
    | zero=>
      change inputA b C t=false
      by_cases H:b=0
      · simp [inputA,H,pulse,show t≠C by omega]
      · simp [inputA,H,silent]
    | succ d=>cases d with
      | zero=>
        change inputB b C t=false
        by_cases H:b=1
        · simp [inputB,H,pulse,show t≠C by omega]
        · simp [inputB,H,silent]
      | succ d=>
        induction t with
        | zero=>rfl
        | succ t ht=>
          rw [pair_step,ht (by omega),
              ih (d+1) (by omega) t (by omega),ih d (by omega) t (by omega)]
          rfl

/-- At the earliest arrival the leading cell is black. -/
theorem pulse_front (b C:Nat) (hb:b≤1):
    ∀ k, fromPair (inputA b C) (inputB b C) (b+2*k) (C+k)=true := by
  intro k
  induction k with
  | zero=>
    have H:b=0 ∨ b=1:=by omega
    rcases H with rfl|rfl <;> simp [fromPair,inputA,inputB,pulse]
  | succ k ih=>
    rw [show b+2*(k+1)=(b+2*k)+2 by omega,show C+(k+1)=(C+k)+1 by omega,pair_step,
        pulse_before b C hb (b+2*k+2) (C+k) (by omega),ih]
    simp

/-- The immediately trailing cell is also black at first arrival,
except the forced boundary at index one for a pulse on index zero. -/
theorem pulse_trail (b C k:Nat) (hb:b≤1) (hk:1≤k) (hd:2≤b+2*k-1):
    fromPair (inputA b C) (inputB b C) (b+2*k-1) (C+k)=true := by
  have E:b+2*k-1=(b+2*k-3)+2:=by omega
  have F:(b+2*k-3)+1=b+2*(k-1):=by omega
  rw [E,show C+k=C+(k-1)+1 by omega,pair_step,F,
      pulse_before b C hb (b+2*k-3+2) (C+(k-1)) (by omega),
      pulse_front b C hb (k-1)]
  simp

theorem pulse_at_cap (b d n:Nat) (hb:b≤1) (hd:2≤d) (hn:(d-b+1)/2≤n):
    fromPair (inputA b (n-(d-b+1)/2)) (inputB b (n-(d-b+1)/2)) d n=true := by
  let k:=(d-b+1)/2
  let C:=n-k
  have hk:1≤k:=by dsimp [k];omega
  have ht:C+k=n:=by dsimp [C];omega
  have H:d=b+2*k ∨ d=b+2*k-1:=by dsimp [k];omega
  change fromPair (inputA b C) (inputB b C) d n=true
  rcases H with H|H
  · rw [H,←ht,pulse_front b C hb]
  · rw [H,←ht,pulse_trail b C k hb hk (by omega)]

theorem mask_eq_pulse_through (C t:Nat) (h:t≤C):
    eval [C] t=pulse C t := by
  by_cases H:t=C
  · subst t
    simp [eval,pulse,binom2]
  · have Hlt:t<C:=by omega
    simp [eval,pulse,H,degree_outside Hlt]

/-- For arbitrary inputs, the last allowed rank of the first support alone
can turn the output black when the second support is empty. -/
theorem rank_cap_A_sharp (d n:Nat) (hd:2≤d) (hn:(d+1)/2≤n):
    fromPair (eval [n-(d+1)/2]) (eval []) d n=true := by
  rw [fromPair_congr (eval [n-(d+1)/2]) (eval []) (inputA 0 (n-(d+1)/2)) (inputB 0 (n-(d+1)/2)) d n
    (fun r hr=>by simpa [inputA] using mask_eq_pulse_through _ r hr)
    (fun r _=>rfl)]
  simpa using pulse_at_cap 0 d n (by omega) hd (by omega)

/-- For arbitrary inputs, the last allowed rank of the second support alone
can turn the output black when the first support is empty. -/
theorem rank_cap_B_sharp (d n:Nat) (hd:2≤d) (hn:d/2≤n):
    fromPair (eval []) (eval [n-d/2]) d n=true := by
  rw [fromPair_congr (eval []) (eval [n-d/2]) (inputA 1 (n-d/2)) (inputB 1 (n-d/2)) d n
    (fun r _=>rfl) (fun r hr=>by simpa [inputB] using mask_eq_pulse_through _ r hr)]
  simpa only [show d-1+1=d by omega] using pulse_at_cap 1 d n (by omega) hd (by omega)

/-- The two pairs have identical clipped supports for ANY smaller
cap c, yet their outputs disagree. The other input is unchanged. -/
theorem smaller_A_fails (d n c:Nat) (hd:2≤d) (hn:(d+1)/2≤n)
    (hc:c<n-(d+1)/2):
    clip c [n-(d+1)/2]=clip c [] ∧
    fromPair (eval [n-(d+1)/2]) (eval []) d n ≠
      fromPair (eval []) (eval []) d n := by
  constructor
  · simp [clip,show ¬ n-(d+1)/2≤c by omega]
  · rw [rank_cap_A_sharp d n hd hn]
    change true≠fromPair silent silent d n
    rw [pair_zero]
    decide

theorem smaller_B_fails (d n c:Nat) (hd:2≤d) (hn:d/2≤n)
    (hc:c<n-d/2):
    clip c [n-d/2]=clip c [] ∧
    fromPair (eval []) (eval [n-d/2]) d n ≠
      fromPair (eval []) (eval []) d n := by
  constructor
  · simp [clip,show ¬ n-d/2≤c by omega]
  · rw [rank_cap_B_sharp d n hd hn]
    change true≠fromPair silent silent d n
    rw [pair_zero]
    decide

/-! Exact Boolean derivative along the maximal-speed characteristic.
Arbitrary background, not only the zero background of the sharpness examples. -/

def changeInput (f:Nat→Bool) (C:Nat):Nat→Bool :=
  fun t=> f t ^^ binom2 t C

def changeA (b C:Nat) (P:Nat→Bool):Nat→Bool :=
  if b=0 then changeInput P C else P
def changeB (b C:Nat) (Q:Nat→Bool):Nat→Bool :=
  if b=1 then changeInput Q C else Q

theorem changeInput_before (f:Nat→Bool) (C t:Nat) (h:t<C):
    changeInput f C t=f t := by simp [changeInput,degree_outside h]

theorem changeInput_at (f:Nat→Bool) (C:Nat):changeInput f C C= !f C := by
  rw [changeInput,diagonal_unit]; cases f C <;> rfl

/-- At every point strictly ahead of the fastest possible wave, the
two evolutions are identical, even in a nonzero background. -/
theorem characteristic_agree (P Q:Nat→Bool) (b C:Nat):
    ∀ d t,d+2*C>b+2*t →
      fromPair (changeA b C P) (changeB b C Q) d t=fromPair P Q d t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih=>
    intro t h
    cases d with
    | zero=>
      change changeA b C P t=P t
      by_cases H:b=0
      · simp [changeA,H,changeInput_before _ _ _ (by omega: t<C)]
      · simp [changeA,H]
    | succ d=>cases d with
      | zero=>
        change changeB b C Q t=Q t
        by_cases H:b=1
        · simp [changeB,H,changeInput_before _ _ _ (by omega: t<C)]
        · simp [changeB,H]
      | succ d=>
        induction t with
        | zero=>rfl
        | succ t ht=>
          rw [pair_step,pair_step,ht (by omega),
              ih (d+1) (by omega) t (by omega),ih d (by omega) t (by omega)]

def openPath (P Q:Nat→Bool) (b C:Nat):Nat→Bool
  | 0=>true
  | k+1=>openPath P Q b C k && !fromPair P Q (b+2*k+1) (C+k)

theorem openPath_iff (P Q:Nat→Bool) (b C k:Nat):
    openPath P Q b C k=true ↔
      ∀ r<k,fromPair P Q (b+2*r+1) (C+r)=false := by
  induction k with
  | zero=>simp [openPath]
  | succ k ih=>
    rw [openPath,Bool.and_eq_true,ih]
    simp only [Bool.not_eq_true']
    constructor
    · rintro ⟨h,hk⟩ r hr
      by_cases H:r=k
      · simpa [H] using hk
      · exact h r (by omega)
    · intro h
      exact ⟨fun r hr=>h r (by omega),h k (by omega)⟩

private theorem derivative_gate (x y z g:Bool):
    ((x ^^ (g || y)) ^^ (x ^^ (g || z))) = ((y ^^ z) && !g) := by
  cases x <;> cases y <;> cases z <;> cases g <;> rfl

/-- The derivative at the first possible arrival is a product of the
unchanged neighbouring gate values. There is no assumption on P,Q. -/
theorem maximal_derivative (P Q:Nat→Bool) (b C:Nat) (hb:b≤1):
    ∀ k,
      (fromPair (changeA b C P) (changeB b C Q) (b+2*k) (C+k) ^^
       fromPair P Q (b+2*k) (C+k))=openPath P Q b C k := by
  intro k
  induction k with
  | zero=>
    have h:b=0∨b=1:=by omega
    rcases h with rfl|rfl
    · simp [fromPair,changeA,changeInput_at,openPath]
    · simp [fromPair,changeB,changeInput_at,openPath]
  | succ k ih=>
    rw [show b+2*(k+1)=b+2*k+2 by omega,show C+(k+1)=C+k+1 by omega,
      pair_step,pair_step,
      characteristic_agree P Q b C (b+2*k+2) (C+k) (by omega),
      characteristic_agree P Q b C (b+2*k+1) (C+k) (by omega),
      derivative_gate,ih,openPath]

theorem maximal_changes_iff (P Q:Nat→Bool) (b C k:Nat) (hb:b≤1):
    fromPair (changeA b C P) (changeB b C Q) (b+2*k) (C+k) ≠
       fromPair P Q (b+2*k) (C+k) ↔
      ∀ r<k,fromPair P Q (b+2*r+1) (C+r)=false := by
  rw [←openPath_iff,←maximal_derivative P Q b C hb k]
  cases fromPair (changeA b C P) (changeB b C Q) (b+2*k) (C+k) <;>
    cases fromPair P Q (b+2*k) (C+k) <;> decide

theorem eval_toggle (xs:List Nat) (C t:Nat) :
    eval (C::xs) t=changeInput (eval xs) C t := by
  simp only [eval,changeInput]
  cases binom2 t C <;> cases eval xs t <;> rfl

/-- For the genuine seed and an even distance from the input ray to
the target, the last input degree is influential iff a single
west-moving ray is white throughout the characteristic. -/
theorem singleton_maximal_changes_iff (M b C k:Nat)
    (hm:1≤M) (hb:b≤1) (_hk:1≤k) (target:M-1+b+2*k=C+k):
    fromPair (changeA b C (eval (support (M-1))))
      (changeB b C (eval (support M))) (b+2*k) (C+k)
      ≠Rule30Jen.cell (C+k) 0 ↔
    ∀ r<k,Rule30Jen.cell (C+r) ((k:Int)-1-(r:Int))=false := by
  have E := fromPair_exact (M-1) (b+2*k) (C+k)
  rw [show M-1+1=M by omega,show M-1+(b+2*k)=C+k by omega,←center_eq_R] at E
  rw [←E,maximal_changes_iff _ _ _ _ _ hb]
  have F (r:Nat):fromPair (eval (support (M-1))) (eval (support M)) (b+2*r+1) (C+r)=
      Rule30Jen.cell (C+r) ((k:Int)-1-(r:Int)) := by
    have H:=fromPair_exact (M-1) (b+2*r+1) (C+r)
    rw [show M-1+1=M by omega] at H
    rw [H]
    unfold R
    congr 1
    omega
  simp only [F]

/-- White gate window ending at centre one tick before n, in
physical coordinates. All even-speed channels for the same target
read nested suffixes of exactly this single west ray. -/
def GateWindow (n k:Nat):Prop :=
  ∀ r<k,Rule30Jen.cell (n-k+r) ((k:Int)-1-(r:Int))=false

theorem gateWindow_mono {n k l:Nat} (hn:k≤n) (h:l≤k)
    (w:GateWindow n k):GateWindow n l := by
  intro r hr
  have E:=w (k-l+r) (by omega)
  rwa [show n-k+(k-l+r)=n-l+r by omega,
    show (k:Int)-1-(↑(k-l+r):Int)=(l:Int)-1-(r:Int) by omega] at E

/-- A black gate anywhere in the window kills the first-arrival
derivative. In particular a black centre at n−1 kills EVERY maximal
even-speed channel for the target n, no matter the starting ray. -/
theorem gateWindow_last_black {n k:Nat} (hk:1≤k) (hn:k≤n)
    (black:Rule30Jen.cell (n-1) 0=true):¬GateWindow n k := by
  intro h
  have E:=h (k-1) (by omega)
  rw [show n-k+(k-1)=n-1 by omega,show (k:Int)-1-(↑(k-1):Int)=0 by omega,black] at E
  cases E

/-- An exact criterion using a fixed target time and the maximal
characteristic; arbitrary distance 2k to the chosen starting ray. -/
theorem singleton_rank_influence_iff (M b n k:Nat)
    (hm:1≤M) (hb:b≤1) (hk:1≤k) (target:M-1+b+2*k=n):
    fromPair (changeA b (n-k) (eval (support (M-1))))
      (changeB b (n-k) (eval (support M))) (b+2*k) n
      ≠Rule30Jen.cell n 0 ↔ GateWindow n k := by
  have H:=singleton_maximal_changes_iff M b (n-k) k hm hb hk (by omega)
  rwa [show n-k+k=n by omega] at H

/-- If the centre alternates from T, there cannot be even one
unblocked maximal coefficient channel at both of two consecutive
late target dates, regardless of the choice of starting pair. -/
theorem alternating_gate_exclusion (T n k l:Nat)
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0)
    (old:T+1≤n) (hk:1≤k) (hl:1≤l) (kn:k≤n) (ln:l≤n+1):
    ¬(GateWindow n k ∧ GateWindow (n+1) l) := by
  rintro ⟨A,B⟩
  have hA:=A (k-1) (by omega)
  have hB:=B (l-1) (by omega)
  rw [show n-k+(k-1)=n-1 by omega,
    show (k:Int)-1-(↑(k-1):Int)=0 by omega] at hA
  rw [show n+1-l+(l-1)=n by omega,
    show (l:Int)-1-(↑(l-1):Int)=0 by omega] at hB
  have H:=alt (n-1) (by omega)
  rw [show n-1+1=n by omega,hA,hB] at H
  exact H rfl

/-- For a fixed distance k, two adjacent late indices with open
channels would already exclude eventual alternation. This is a
condition on the true ray, not on abstract return paths. -/
theorem no_alt_of_cofinal_open_channels
    (h:∀N,∃n k l,N≤n∧1≤k∧1≤l∧k≤n∧l≤n+1∧
      GateWindow n k∧GateWindow (n+1) l):
    ¬∃T,∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0 := by
  rintro ⟨T,alt⟩
  obtain ⟨n,k,l,hn,hk,hl,kn,ln,A,B⟩:=h (T+1)
  exact alternating_gate_exclusion T n k l alt hn hk hl kn ln ⟨A,B⟩

/-! Joint suppression of both last visible coefficients. This
is stronger than separate sensitivity tests, which need not survive
simultaneous flips in a nonlinear system. -/

theorem joint_ahead (P Q P' Q':Nat→Bool) (C:Nat)
    (hp:∀t<C,P' t=P t) (hq:∀t<C,Q' t=Q t):
    ∀ d t,d+2*C>1+2*t→fromPair P' Q' d t=fromPair P Q d t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih=>
    intro t h
    cases d with
    | zero=>exact hp t (by omega)
    | succ d=>cases d with
      | zero=>exact hq t (by omega)
      | succ d=>
        induction t with
        | zero=>rfl
        | succ t ht=>
          rw [pair_step,pair_step,ht (by omega),
              ih (d+1) (by omega) t (by omega),ih d (by omega) t (by omega)]

theorem joint_front_derivative (P Q P' Q':Nat→Bool) (C:Nat)
    (hp:∀t<C,P' t=P t) (hq:∀t<C,Q' t=Q t):
    ∀ r,(fromPair P' Q' (1+2*r) (C+r) ^^ fromPair P Q (1+2*r) (C+r))=
      ((Q' C ^^ Q C) && openPath P Q 1 C r) := by
  intro r
  induction r with
  | zero=>simp [fromPair,openPath]
  | succ r ih=>
    rw [show 1+2*(r+1)=1+2*r+2 by omega,show C+(r+1)=C+r+1 by omega,
      pair_step,pair_step,
      joint_ahead P Q P' Q' C hp hq (1+2*r+2) (C+r) (by omega),
      joint_ahead P Q P' Q' C hp hq (1+2*r+1) (C+r) (by omega),
      derivative_gate,ih,openPath,Bool.and_assoc]

theorem joint_two_caps_erased (P Q P' Q':Nat→Bool) (C k:Nat)
    (hp:∀t<C,P' t=P t) (hq:∀t<C,Q' t=Q t)
    (hk:1≤k)
    (gate:∃r<k-1,fromPair P Q (2+2*r) (C+r)=true)
    (last:fromPair P Q (2*k-1) (C+k-1)=true):
    fromPair P' Q' (2*k) (C+k)=fromPair P Q (2*k) (C+k) := by
  have H:=joint_front_derivative P Q P' Q' C hp hq (k-1)
  have shut:openPath P Q 1 C (k-1)=false := by
    cases E:openPath P Q 1 C (k-1)
    · rfl
    · obtain ⟨r,hr,G⟩:=gate
      have W:=(openPath_iff P Q 1 C (k-1)).1 E r hr
      rw [show 1+2*r+1=2+2*r by omega,G] at W
      cases W
  rw [shut,Bool.and_false,show 1+2*(k-1)=2*k-1 by omega,
    show C+(k-1)=C+k-1 by omega,last] at H
  have F:fromPair P' Q' (2*k-1) (C+k-1)=true := by
    cases E:fromPair P' Q' (2*k-1) (C+k-1) <;> simp_all
  rw [show 2*k=(2*k-2)+2 by omega,show C+k=C+k-1+1 by omega,
    pair_step,pair_step,
    joint_ahead P Q P' Q' C hp hq (2*k-2+2) (C+k-1) (by omega),
    show 2*k-2+1=2*k-1 by omega,F,last]
  rfl

/-- Both caps are the same C when the starting pair M−1,M has
distance 2k from its first ray to the target. For the genuine seed,
a black bit on the ray n−2 before the last tick, followed by a black
centre at n−1, makes BOTH last visible input ranks unnecessary.
In fact arbitrary replacement of both traces from C onward is safe. -/
theorem singleton_joint_cap_cut (M C k:Nat) (P' Q':Nat→Bool)
    (hm:1≤M) (hk:1≤k) (target:M-1+2*k=C+k)
    (hp:∀t<C,P' t=eval (support (M-1)) t)
    (hq:∀t<C,Q' t=eval (support M) t)
    (gate:∃r<k-1,Rule30Jen.cell (C+r) ((k:Int)-2-(r:Int))=true)
    (last:Rule30Jen.cell (C+k-1) 0=true):
    fromPair P' Q' (2*k) (C+k)=Rule30Jen.cell (C+k) 0 := by
  let P:=eval (support (M-1))
  let Q:=eval (support M)
  have read (d t:Nat):fromPair P Q d t=Rule30Jen.cell t ((t:Int)-(M-1:Nat)-(d:Nat)):=by
    dsimp [P,Q]
    have H:=fromPair_exact (M-1) d t
    rw [show M-1+1=M by omega] at H
    rw [H]
    unfold R
    congr 1
    omega
  have g:∃r<k-1,fromPair P Q (2+2*r) (C+r)=true :=by
    obtain ⟨r,hr,G⟩:=gate
    refine ⟨r,hr,?_⟩
    rw [read,show (↑(C+r):Int)-↑(M-1)-↑(2+2*r)=(k:Int)-2-(r:Int) by omega,G]
  have L:fromPair P Q (2*k-1) (C+k-1)=true :=by
    rw [read,show (↑(C+k-1):Int)-↑(M-1)-↑(2*k-1)=0 by omega,last]
  rw [joint_two_caps_erased P Q P' Q' C k hp hq hk g L,read,
    show (↑(C+k):Int)-↑(M-1)-↑(2*k)=0 by omega]

/-- Concrete rank-prefix saving for both supports: replace the old
inclusive cap C by C−1, with no restriction on the erased values. -/
theorem singleton_joint_clip (M C k:Nat)
    (hm:1≤M) (hk:1≤k) (hc:0<C) (target:M-1+2*k=C+k)
    (gate:∃r<k-1,Rule30Jen.cell (C+r) ((k:Int)-2-(r:Int))=true)
    (last:Rule30Jen.cell (C+k-1) 0=true):
    fromPair (eval (clip (C-1) (support (M-1)))) (eval (clip (C-1) (support M))) (2*k) (C+k)
      =Rule30Jen.cell (C+k) 0 := by
  apply singleton_joint_cap_cut M C k _ _ hm hk target
    (fun t ht=>clip_read _ _ _ (by omega)) (fun t ht=>clip_read _ _ _ (by omega))
    gate last

private theorem gate_joint (u v u' v':Bool):
    ((u' || v') ^^ (u || v))=
      ((((u' ^^ u) && !v) ^^ ((v' ^^ v) && !u)) ^^ ((u' ^^ u)&&(v' ^^ v))) := by
  cases u <;> cases v <;> cases u' <;> cases v' <;> rfl

/-- Two-bit exact derivative transport. e: leading discrepancy, f:
one index behind. No widening band or approximation is needed for
the first trailing arrival. -/
def twoChannel (P Q:Nat→Bool) (C:Nat) (a b:Bool):Nat→Bool×Bool
  | 0=>(b,a)
  | r+1=>
    let z:=twoChannel P Q C a b r
    let u:=fromPair P Q (1+2*r) (C+r)
    let v:=fromPair P Q (2*r) (C+r)
    let g:=fromPair P Q (2+2*r) (C+r)
    (z.1 && !g,((z.1 && !v) ^^ (z.2 && !u)) ^^ (z.1 && z.2))

theorem twoChannel_exact (P Q P' Q':Nat→Bool) (C:Nat)
    (hp:∀t<C,P' t=P t) (hq:∀t<C,Q' t=Q t):
    ∀ r,twoChannel P Q C (P' C ^^ P C) (Q' C ^^ Q C) r=
      (fromPair P' Q' (1+2*r) (C+r) ^^ fromPair P Q (1+2*r) (C+r),
       fromPair P' Q' (2*r) (C+r) ^^ fromPair P Q (2*r) (C+r)) := by
  intro r
  induction r with
  | zero=>rfl
  | succ r ih=>
    rw [twoChannel,ih,show 1+2*(r+1)=1+2*r+2 by omega,
      show 2*(r+1)=2*r+2 by omega,show C+(r+1)=C+r+1 by omega]
    apply Prod.ext
    · simp only
      rw [pair_step,pair_step,
        joint_ahead P Q P' Q' C hp hq (1+2*r+2) (C+r) (by omega),
        joint_ahead P Q P' Q' C hp hq (1+2*r+1) (C+r) (by omega),
        derivative_gate]
      simp only [show 2+2*r=1+2*r+1 by omega]
    · simp only
      rw [pair_step,pair_step,
        joint_ahead P Q P' Q' C hp hq (2*r+2) (C+r) (by omega)]
      have X(x a b:Bool):((x^^a)^^(x^^b))=(a^^b):=by
        cases x <;> cases a <;> cases b <;> rfl
      rw [X,gate_joint,show 2*r+1=1+2*r by omega]

/-- At the target, an arbitrary simultaneous choice of both cap bits
is represented exactly by the second derivative-channel component. -/
theorem joint_cap_map (P Q P' Q':Nat→Bool) (C k:Nat)
    (hp:∀t<C,P' t=P t) (hq:∀t<C,Q' t=Q t):
    fromPair P' Q' (2*k) (C+k)=
      (fromPair P Q (2*k) (C+k) ^^
      (twoChannel P Q C (P' C ^^ P C) (Q' C ^^ Q C) k).2) := by
  rw [twoChannel_exact _ _ _ _ _ hp hq]
  simp only
  cases fromPair P' Q' (2*k) (C+k) <;> cases fromPair P Q (2*k) (C+k) <;> rfl

/-- If a target is sensitive to either or both last cap bits despite
its preceding black centre, then the whole preceding characteristic
must be white on ray n−2. Under eventual alternation that ray is
also white at its centre crossing n−2. -/
theorem visible_caps_force_white (M C k:Nat) (P' Q':Nat→Bool)
    (hm:1≤M) (hk:2≤k) (target:M-1+2*k=C+k)
    (hp:∀t<C,P' t=eval (support (M-1)) t)
    (hq:∀t<C,Q' t=eval (support M) t)
    (last:Rule30Jen.cell (C+k-1) 0=true)
    (vis:fromPair P' Q' (2*k) (C+k)≠Rule30Jen.cell (C+k) 0):
    ∀r<k-1,Rule30Jen.cell (C+r) ((k:Int)-2-(r:Int))=false := by
  intro r hr
  cases G:Rule30Jen.cell (C+r) ((k:Int)-2-(r:Int))
  · rfl
  · exact False.elim (vis (singleton_joint_cap_cut M C k P' Q' hm (by omega)
      target hp hq ⟨r,hr,G⟩ last))

/-! Odd distance: A can first vary one tick before B. At time C
its leading discrepancy is at index two, and B's at index one.
This is the case n=2M for even M. -/
theorem joint_ahead_odd (P Q P' Q':Nat→Bool) (C:Nat)
    (hp:∀t<C-1,P' t=P t) (hq:∀t<C,Q' t=Q t):
    ∀ d t,d+2*C>2+2*t→fromPair P' Q' d t=fromPair P Q d t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih=>
    intro t h
    cases d with
    | zero=>exact hp t (by omega)
    | succ d=>cases d with
      | zero=>exact hq t (by omega)
      | succ d=>
        induction t with
        | zero=>rfl
        | succ t ht=>
          rw [pair_step,pair_step,ht (by omega),
              ih (d+1) (by omega) t (by omega),ih d (by omega) t (by omega)]

theorem joint_front_derivative_odd (P Q P' Q':Nat→Bool) (C:Nat)
    (hp:∀t<C-1,P' t=P t) (hq:∀t<C,Q' t=Q t):
    ∀ r,(fromPair P' Q' (2+2*r) (C+r) ^^ fromPair P Q (2+2*r) (C+r))=
      ((fromPair P' Q' 2 C ^^ fromPair P Q 2 C) && openPath P Q 2 C r) := by
  intro r
  induction r with
  | zero=>simp [openPath]
  | succ r ih=>
    rw [show 2+2*(r+1)=2+2*r+2 by omega,show C+(r+1)=C+r+1 by omega,
      pair_step,pair_step,
      joint_ahead_odd P Q P' Q' C hp hq (2+2*r+2) (C+r) (by omega),
      joint_ahead_odd P Q P' Q' C hp hq (2+2*r+1) (C+r) (by omega),
      derivative_gate,ih,openPath,Bool.and_assoc]

theorem joint_two_caps_erased_odd (P Q P' Q':Nat→Bool) (C k:Nat)
    (hp:∀t<C-1,P' t=P t) (hq:∀t<C,Q' t=Q t)
    (hk:1≤k)
    (gate:∃r<k-1,fromPair P Q (3+2*r) (C+r)=true)
    (last:fromPair P Q (2*k) (C+k-1)=true):
    fromPair P' Q' (2*k+1) (C+k)=fromPair P Q (2*k+1) (C+k) := by
  have H:=joint_front_derivative_odd P Q P' Q' C hp hq (k-1)
  have shut:openPath P Q 2 C (k-1)=false := by
    cases E:openPath P Q 2 C (k-1)
    · rfl
    · obtain ⟨r,hr,G⟩:=gate
      have W:=(openPath_iff P Q 2 C (k-1)).1 E r hr
      rw [show 2+2*r+1=3+2*r by omega,G] at W
      cases W
  rw [shut,Bool.and_false,show 2+2*(k-1)=2*k by omega,
    show C+(k-1)=C+k-1 by omega,last] at H
  have F:fromPair P' Q' (2*k) (C+k-1)=true := by
    cases E:fromPair P' Q' (2*k) (C+k-1) <;> simp_all
  rw [show 2*k+1=(2*k-1)+2 by omega,show C+k=C+k-1+1 by omega,
    pair_step,pair_step,
    joint_ahead_odd P Q P' Q' C hp hq (2*k-1+2) (C+k-1) (by omega),
    show 2*k-1+1=2*k by omega,F,last]
  rfl

theorem singleton_joint_cap_cut_odd (M C k:Nat) (P' Q':Nat→Bool)
    (hm:1≤M) (hk:1≤k) (target:M-1+2*k+1=C+k)
    (hp:∀t<C-1,P' t=eval (support (M-1)) t)
    (hq:∀t<C,Q' t=eval (support M) t)
    (gate:∃r<k-1,Rule30Jen.cell (C+r) ((k:Int)-2-(r:Int))=true)
    (last:Rule30Jen.cell (C+k-1) 0=true):
    fromPair P' Q' (2*k+1) (C+k)=Rule30Jen.cell (C+k) 0 := by
  let P:=eval (support (M-1))
  let Q:=eval (support M)
  have read (d t:Nat):fromPair P Q d t=Rule30Jen.cell t ((t:Int)-(M-1:Nat)-(d:Nat)):=by
    dsimp [P,Q]
    have H:=fromPair_exact (M-1) d t
    rw [show M-1+1=M by omega] at H
    rw [H]
    unfold R
    congr 1
    omega
  have g:∃r<k-1,fromPair P Q (3+2*r) (C+r)=true :=by
    obtain ⟨r,hr,G⟩:=gate
    refine ⟨r,hr,?_⟩
    rw [read,show (↑(C+r):Int)-↑(M-1)-↑(3+2*r)=(k:Int)-2-(r:Int) by omega,G]
  have L:fromPair P Q (2*k) (C+k-1)=true :=by
    rw [read,show (↑(C+k-1):Int)-↑(M-1)-↑(2*k)=0 by omega,last]
  rw [joint_two_caps_erased_odd P Q P' Q' C k hp hq hk g L,read,
    show (↑(C+k):Int)-↑(M-1)-↑(2*k+1)=0 by omega]

/-- At time 4k=2M for M=2k, the generic caps (3k−1,3k)
can both be lowered to (3k−2,3k−1) under the two genuine gates.
Not a claim about all k without the gates. -/
theorem doubled_joint_clip (k:Nat) (hk:2≤k)
    (gate:∃r<k-1,Rule30Jen.cell (3*k+r) ((k:Int)-2-(r:Int))=true)
    (last:Rule30Jen.cell (4*k-1) 0=true):
    fromPair (eval (clip (3*k-2) (support (2*k-1))))
      (eval (clip (3*k-1) (support (2*k)))) (2*k+1) (4*k)
      =Rule30Jen.cell (4*k) 0 := by
  have H:=singleton_joint_cap_cut_odd (2*k) (3*k) k
    (eval (clip (3*k-2) (support (2*k-1))))
    (eval (clip (3*k-1) (support (2*k))))
    (by omega) (by omega) (by omega)
    (fun t ht=>clip_read _ _ _ (by omega)) (fun t ht=>clip_read _ _ _ (by omega))
    gate (by simpa only [show 3*k+k-1=4*k-1 by omega] using last)
  simpa only [show 3*k+k=4*k by omega] using H

/-- Under a black predecessor, if the clipped computation at the
double time fails, ray 4k−2 must be white at every gate time. -/
theorem doubled_clip_failure_forces_white (k:Nat) (hk:2≤k)
    (last:Rule30Jen.cell (4*k-1) 0=true)
    (failure:fromPair (eval (clip (3*k-2) (support (2*k-1))))
      (eval (clip (3*k-1) (support (2*k)))) (2*k+1) (4*k)
      ≠Rule30Jen.cell (4*k) 0):
    ∀r<k-1,Rule30Jen.cell (3*k+r) ((k:Int)-2-(r:Int))=false := by
  intro r hr
  cases G:Rule30Jen.cell (3*k+r) ((k:Int)-2-(r:Int))
  · rfl
  · exact False.elim (failure (doubled_joint_clip k hk ⟨r,hr,G⟩ last))

/-! Two nearby target dates supply a genuine bridge to period two:
two failures of the smaller support predictors at white-phase
dates would force incompatible white lanes crossing the centre. -/
def oddClip (M C k:Nat):Bool :=
  fromPair (eval (clip (C-2) (support (M-1))))
    (eval (clip (C-1) (support M))) (2*k+1) (C+k)

theorem odd_clip_failure_lane (M C k:Nat) (hm:1≤M) (hc:2≤C) (hk:2≤k)
    (target:M-1+2*k+1=C+k)
    (last:Rule30Jen.cell (C+k-1) 0=true)
    (failure:oddClip M C k≠Rule30Jen.cell (C+k) 0):
    ∀r<k-1,Rule30Jen.cell (C+r) ((k:Int)-2-(r:Int))=false := by
  intro r hr
  cases G:Rule30Jen.cell (C+r) ((k:Int)-2-(r:Int))
  · rfl
  · apply False.elim (failure ?_)
    unfold oddClip
    exact singleton_joint_cap_cut_odd M C k _ _ hm (by omega) target
      (fun t ht=>clip_read _ _ _ (by omega))
      (fun t ht=>clip_read _ _ _ (by omega)) ⟨r,hr,G⟩ last

/-- Two white lanes ending at their respective centre crossings,
two indices apart, cannot persist in these last phases with a black
centre one tick before the first crossing. -/
theorem crossing_lanes_conflict (t:Nat)
    (black:Rule30Jen.cell t 0=true)
    (a:D (t+1) t=false) (a1:D (t+1) (t+1)=false)
    (b:D (t+3) t=false) (b1:D (t+3) (t+1)=false)
    (b2:D (t+3) (t+2)=false):False := by
  have E:=D_step (t+1) t
  rw [show t+1+2=t+3 by omega,show t+1+1=t+2 by omega,a,b,b1] at E
  have c:D (t+2) t=false:=by
    cases H:D (t+2) t
    · rfl
    · rw [H] at E; cases E
  have F:=D_step (t+1) (t+1)
  rw [show t+1+2=t+3 by omega,show t+1+1=t+2 by omega,a1,b1,b2] at F
  have c1:D (t+2) (t+1)=false:=by
    cases H:D (t+2) (t+1)
    · rfl
    · rw [H] at F; cases F
  have B:D t t=true:=by
    unfold D
    simpa using black
  have G:=D_step t t
  rw [B,a,c,c1] at G
  cases G

theorem two_odd_clip_failures_impossible (M C k:Nat)
    (hm:1≤M) (hc:2≤C) (hk:4≤k) (target:M-1+2*k+1=C+k)
    (b0:Rule30Jen.cell (C+k-3) 0=true)
    (b1:Rule30Jen.cell (C+k-1) 0=true)
    (b2:Rule30Jen.cell (C+k+1) 0=true)
    (f:oddClip M C k≠Rule30Jen.cell (C+k) 0)
    (g:oddClip M (C+1) (k+1)≠Rule30Jen.cell (C+k+2) 0):False := by
  let t:=C+k-3
  have A:=odd_clip_failure_lane M C k hm hc (by omega) target b1 f
  have B:=odd_clip_failure_lane M (C+1) (k+1) hm (by omega) (by omega)
    (by omega) (by simpa only [show C+1+(k+1)-1=C+k+1 by omega] using b2)
    (by simpa only [show C+1+(k+1)=C+k+2 by omega] using g)
  have a:D (t+1) t=false:=by
    have H:=A (k-3) (by omega)
    unfold D
    have E: (↑(t+1):Int)-↑(t)=(↑(k):Int)-2-↑(k-3) := by dsimp [t];omega
    rw [E,show t=(C)+(k-3) by dsimp [t];omega]
    exact H
  have a1:D (t+1) (t+1)=false:=by
    have H:=A (k-2) (by omega)
    unfold D
    have E: (↑(t+1):Int)-↑(t+1)=(↑(k):Int)-2-↑(k-2) := by dsimp [t];omega
    rw [E,show t+1=(C)+(k-2) by dsimp [t];omega]
    exact H
  have b:D (t+3) t=false:=by
    have H:=B (k-4) (by omega)
    unfold D
    have E: (↑(t+3):Int)-↑(t)=(↑(k+1):Int)-2-↑(k-4) := by dsimp [t];omega
    rw [E,show t=(C+1)+(k-4) by dsimp [t];omega]
    exact H
  have b1':D (t+3) (t+1)=false:=by
    have H:=B (k-3) (by omega)
    unfold D
    have E: (↑(t+3):Int)-↑(t+1)=(↑(k+1):Int)-2-↑(k-3) := by dsimp [t];omega
    rw [E,show t+1=(C+1)+(k-3) by dsimp [t];omega]
    exact H
  have b2':D (t+3) (t+2)=false:=by
    have H:=B (k-2) (by omega)
    unfold D
    have E: (↑(t+3):Int)-↑(t+2)=(↑(k+1):Int)-2-↑(k-2) := by dsimp [t];omega
    rw [E,show t+2=(C+1)+(k-2) by dsimp [t];omega]
    exact H
  exact crossing_lanes_conflict t b0 a a1 b b1' b2'

private theorem opposite (a b:Bool) (h:a≠b):a= !b:=by
  cases a <;> cases b <;> simp_all

/-- On ANY late white phase of an alternating centre, at least one of
the two smaller-rank predictions from the SAME pair U_(M−1),U_M,
two ticks apart, must be white. A double black prediction is a
finite witness against that phase, regardless of earlier transient. -/
theorem alternating_odd_clip_no_double_black (M C k T:Nat)
    (hm:1≤M) (hc:2≤C) (hk:4≤k) (target:M-1+2*k+1=C+k)
    (old:T+3≤C+k)
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0)
    (white:Rule30Jen.cell (C+k) 0=false):
    ¬(oddClip M C k=true ∧ oddClip M (C+1) (k+1)=true) := by
  rintro ⟨F,G⟩
  let n:=C+k
  change Rule30Jen.cell n 0=false at white
  have prev:Rule30Jen.cell (n-1) 0=true:=by
    have H:=alt (n-1) (by dsimp [n];omega)
    rw [show n-1+1=n by dsimp [n];omega,white] at H
    simpa using opposite _ _ (Ne.symm H)
  have prev2:Rule30Jen.cell (n-2) 0=false:=by
    have H:=alt (n-2) (by dsimp [n];omega)
    rw [show n-2+1=n-1 by dsimp [n];omega,prev] at H
    simpa using opposite _ _ (Ne.symm H)
  have prev3:Rule30Jen.cell (n-3) 0=true:=by
    have H:=alt (n-3) (by dsimp [n];omega)
    rw [show n-3+1=n-2 by dsimp [n];omega,prev2] at H
    simpa using opposite _ _ (Ne.symm H)
  have next:Rule30Jen.cell (n+1) 0=true:=by
    have H:=alt n (by dsimp [n];omega)
    rw [white] at H
    simpa using opposite _ _ H
  have next2:Rule30Jen.cell (n+2) 0=false:=by
    have H:=alt (n+1) (by dsimp [n];omega)
    rw [show n+1+1=n+2 by omega,next] at H
    simpa using opposite _ _ H
  apply two_odd_clip_failures_impossible M C k hm hc hk target prev3 prev next
  · rw [F,white]; decide
  · rw [G,next2]; decide

/-- The even and odd near-double tests use only the two starting
supports of indices M−1 and M, where M=2k+eps. The two dates are
4k+eps and 4k+eps+2. -/
def DoubleBlack (k eps:Nat):Prop :=
  oddClip (2*k+eps) (3*k+eps) k=true ∧
  oddClip (2*k+eps) (3*k+eps+1) (k+1)=true

theorem no_alt_of_cofinal_double_black
    (cofinal:∀eps≤1,∀K,∃k,K≤k∧DoubleBlack k eps):
    ¬∃T,∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0 := by
  rintro ⟨T,alt⟩
  have two (t:Nat) (ht:T≤t):Rule30Jen.cell (t+2) 0=Rule30Jen.cell t 0:=by
    have H:=alt t ht
    have G:=alt (t+1) (by omega)
    rw [show t+1+1=t+2 by omega] at G
    rw [opposite _ _ G,opposite _ _ H]
    cases Rule30Jen.cell t 0 <;> rfl
  have W:∃w,T≤w∧w≤T+1∧Rule30Jen.cell w 0=false:=by
    cases E:Rule30Jen.cell T 0
    · exact ⟨T,by omega,by omega,E⟩
    · refine ⟨T+1,by omega,by omega,?_⟩
      have H:=alt T (by omega)
      rw [E] at H
      simpa using opposite _ _ H
  obtain ⟨w,hw,_,white⟩:=W
  have every (r:Nat):Rule30Jen.cell (w+2*r) 0=false:=by
    induction r with
    | zero=>simpa using white
    | succ r ih=>
      rw [show w+2*(r+1)=w+2*r+2 by omega,two _ (by omega),ih]
  let eps:=w%2
  obtain ⟨k,hk,A,B⟩:=cofinal eps (by dsimp [eps];omega) (max 4 (w+3))
  have same:4*k+eps=w+2*((4*k+eps-w)/2):=by dsimp [eps];omega
  have wh:Rule30Jen.cell (3*k+eps+k) 0=false:=by
    rw [show 3*k+eps+k=4*k+eps by omega,same,every]
  apply alternating_odd_clip_no_double_black (2*k+eps) (3*k+eps) k T
    (by omega) (by omega) (by omega) (by omega) (by omega) alt wh
  exact ⟨A,B⟩

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport

/-! Exact equal-cap erasure, derived from the two-channel transport and
the reference recurrence. All words are actual reference reads, not
modelled as independent for the application. -/
def leadingWord (P Q:Nat→Bool) (C i:Nat):Bool :=
  fromPair P Q (1+2*i) (C+i)
def trailingWord (P Q:Nat→Bool) (C i:Nat):Bool :=
  fromPair P Q (2*i) (C+i)
def gateWord (P Q:Nat→Bool) (C i:Nat):Bool :=
  fromPair P Q (2+2*i) (C+i)
def survivalWord (P Q:Nat→Bool) (C:Nat):Nat→Bool
  | 0=>true
  | i+1=>survivalWord P Q C i && !gateWord P Q C i
def whiteFlag (P Q:Nat→Bool) (C:Nat):Nat→Bool
  | 0=>true
  | i+1=>whiteFlag P Q C i && !leadingWord P Q C i
def equalFlag (P Q:Nat→Bool) (C:Nat):Nat→Bool
  | 0=>true
  | i+1=>equalFlag P Q C i && (leadingWord P Q C i == survivalWord P Q C i)

theorem whiteFlag_iff (P Q:Nat→Bool) (C k:Nat):
    whiteFlag P Q C k=true ↔ ∀ i<k,leadingWord P Q C i=false := by
  induction k with
  | zero=>simp [whiteFlag]
  | succ k ih=>
    rw [whiteFlag,Bool.and_eq_true,ih]
    simp only [Bool.not_eq_true']
    constructor
    · rintro ⟨h,hk⟩ i hi
      by_cases e:i=k
      · simpa [e] using hk
      · exact h i (by omega)
    · intro h
      exact ⟨fun i hi=>h i (by omega),h k (by omega)⟩

theorem equalFlag_iff (P Q:Nat→Bool) (C k:Nat):
    equalFlag P Q C k=true ↔ ∀ i<k,leadingWord P Q C i=survivalWord P Q C i := by
  induction k with
  | zero=>simp [equalFlag]
  | succ k ih=>
    rw [equalFlag,Bool.and_eq_true,ih]
    simp only [beq_iff_eq]
    constructor
    · rintro ⟨h,hk⟩ i hi
      by_cases e:i=k
      · simpa [e] using hk
      · exact h i (by omega)
    · intro h
      exact ⟨fun i hi=>h i (by omega),h k (by omega)⟩

private theorem trailingWord_step (P Q:Nat→Bool) (C i:Nat):
    trailingWord P Q C (i+1)=
      (gateWord P Q C i ^^ (leadingWord P Q C i || trailingWord P Q C i)) := by
  unfold trailingWord gateWord leadingWord
  rw [show 2*(i+1)=2*i+2 by omega,show C+(i+1)=C+i+1 by omega,pair_step,
    show 2*i+1=1+2*i by omega,show 2*i+2=2+2*i by omega]

private theorem derivative_lead (P Q:Nat→Bool) (C:Nat) (a b:Bool) (i:Nat):
    (twoChannel P Q C a b i).1=(b && survivalWord P Q C i) := by
  induction i with
  | zero=>simp [twoChannel,survivalWord]
  | succ i ih=>simp only [twoChannel,ih,survivalWord,gateWord,Bool.and_assoc]

private theorem derivative_zero (P Q:Nat→Bool) (C:Nat) (a:Bool) (i:Nat):
    (twoChannel P Q C a false i).2=(a && whiteFlag P Q C i) := by
  induction i with
  | zero=>simp [twoChannel,whiteFlag]
  | succ i ih=>
    simp [twoChannel,derivative_lead,ih,whiteFlag,leadingWord,Bool.and_assoc]

private theorem difference_step (e u v f h:Bool):
    ((((e && !v) ^^ (f && !u)) ^^ (e && f)) ^^
      (((e && !v) ^^ (h && !u)) ^^ (e && h)))=
        ((f ^^ h) && (u == e)) := by
  cases e <;> cases u <;> cases v <;> cases f <;> cases h <;> rfl

private theorem derivative_difference (P Q:Nat→Bool) (C i:Nat):
    ((twoChannel P Q C false true i).2 ^^ (twoChannel P Q C true true i).2)=
      equalFlag P Q C i := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    simp only [twoChannel,derivative_lead,Bool.true_and,equalFlag,leadingWord]
    rw [difference_step,ih]

/-- Boolean inductive invariant for the b=1,a=0 derivative branch. -/
def ErasureInvariant (e a b v f:Bool):Prop :=
  (e=true → (a=false→v=true) ∧ (b=false→f= !v)) ∧
  (e=false→a=false→b=false→f=false)
private theorem invariant_step (e a b v f u g:Bool):
    ErasureInvariant e a b v f →
    ErasureInvariant (e && !g) (a && !u) (b && (u==e))
      (g ^^ (u||v)) (((e && !v) ^^ (f && !u)) ^^ (e && f)) := by
  unfold ErasureInvariant
  cases e <;> cases a <;> cases b <;> cases v <;> cases f <;> cases u <;> cases g <;>
    decide

theorem erasureInvariant (P Q:Nat→Bool) (C i:Nat):
    ErasureInvariant (survivalWord P Q C i) (whiteFlag P Q C i)
      (equalFlag P Q C i) (trailingWord P Q C i)
      (twoChannel P Q C false true i).2 := by
  induction i with
  | zero=>simp [ErasureInvariant,survivalWord,whiteFlag,equalFlag,twoChannel]
  | succ i ih=>
    rw [survivalWord,whiteFlag,equalFlag,trailingWord_step]
    change ErasureInvariant _ _ _ _
      ((((twoChannel P Q C false true i).1 && !(trailingWord P Q C i)) ^^
      ((twoChannel P Q C false true i).2 && !(leadingWord P Q C i))) ^^
      ((twoChannel P Q C false true i).1 && (twoChannel P Q C false true i).2))
    rw [derivative_lead,Bool.true_and]
    exact invariant_step _ _ _ _ _ _ _ ih

theorem exact_derivative_erasure (P Q:Nat→Bool) (C k:Nat):
    (∀ a b,(twoChannel P Q C a b k).2=false) ↔
      whiteFlag P Q C k=false ∧ equalFlag P Q C k=false := by
  constructor
  · intro h
    have H:=h true false
    rw [derivative_zero,Bool.true_and] at H
    exact ⟨H,by rw [← derivative_difference,h false true,h true true];rfl⟩
  · rintro ⟨A,B⟩ a b
    have F:(twoChannel P Q C false true k).2=false :=by
      have ⟨H,J⟩:=erasureInvariant P Q C k
      cases E:survivalWord P Q C k
      · exact J E A B
      · obtain ⟨V,Z⟩:=H E
        rw [Z B,V A]
        rfl
    cases b
    · rw [derivative_zero,A,Bool.and_false]
    · cases a
      · exact F
      · have D:=derivative_difference P Q C k
        rw [F,B] at D
        simpa using D

theorem exact_joint_erasure (P Q:Nat→Bool) (C k:Nat):
    (∀ P' Q':Nat→Bool,(∀t<C,P' t=P t) → (∀t<C,Q' t=Q t) →
      fromPair P' Q' (2*k) (C+k)=fromPair P Q (2*k) (C+k)) ↔
    (∃ i<k,leadingWord P Q C i=true) ∧
    (∃ i<k,leadingWord P Q C i≠survivalWord P Q C i) := by
  have E:(∀ P' Q':Nat→Bool,(∀t<C,P' t=P t) → (∀t<C,Q' t=Q t) →
      fromPair P' Q' (2*k) (C+k)=fromPair P Q (2*k) (C+k)) ↔
      (∀ a b,(twoChannel P Q C a b k).2=false) :=by
    constructor
    · intro h a b
      let P':Nat→Bool:=fun t=>if t=C then P t ^^ a else P t
      let Q':Nat→Bool:=fun t=>if t=C then Q t ^^ b else Q t
      have hp:∀t<C,P' t=P t:=by intro t ht; simp [P',show t≠C by omega]
      have hq:∀t<C,Q' t=Q t:=by intro t ht; simp [Q',show t≠C by omega]
      have H:=joint_cap_map P Q P' Q' C k hp hq
      rw [h P' Q' hp hq] at H
      have X(x y:Bool):((x^^y)^^x)=y:=by cases x <;> cases y <;> rfl
      have pX:(P' C ^^ P C)=a:=by simp [P',X]
      have qX:(Q' C ^^ Q C)=b:=by simp [Q',X]
      rw [pX,qX] at H
      cases Z:(twoChannel P Q C a b k).2
      · rfl
      · rw [Z] at H
        cases W:fromPair P Q (2*k) (C+k) <;> simp [W] at H
    · intro h P' Q' hp hq
      rw [joint_cap_map P Q P' Q' C k hp hq,h,Bool.xor_false]
  rw [E,exact_derivative_erasure]
  constructor
  · rintro ⟨A,B⟩
    constructor
    · classical
      by_cases h:∃i<k,leadingWord P Q C i=true
      · exact h
      · exfalso
        have W:∀i<k,leadingWord P Q C i=false:=by
          intro i hi
          cases U:leadingWord P Q C i
          · rfl
          · exact False.elim (h ⟨i,hi,U⟩)
        rw [(whiteFlag_iff P Q C k).2 W] at A
        contradiction
    · classical
      by_cases h:∃i<k,leadingWord P Q C i≠survivalWord P Q C i
      · exact h
      · exfalso
        have W:∀i<k,leadingWord P Q C i=survivalWord P Q C i:=by
          intro i hi
          by_cases N:leadingWord P Q C i=survivalWord P Q C i
          · exact N
          · exact False.elim (h ⟨i,hi,N⟩)
        rw [(equalFlag_iff P Q C k).2 W] at B
        contradiction
  · rintro ⟨⟨i,hi,U⟩,⟨j,hj,V⟩⟩
    constructor
    · cases A:whiteFlag P Q C k
      · rfl
      · have H:=(whiteFlag_iff P Q C k).1 A i hi
        rw [U] at H
        contradiction
    · cases B:equalFlag P Q C k
      · rfl
      · exact False.elim (V ((equalFlag_iff P Q C k).1 B j hj))

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport

theorem survivalWord_monotone (P Q:Nat→Bool) (C i j:Nat) (h:i≤j)
    (w:survivalWord P Q C i=false):survivalWord P Q C j=false :=by
  induction j with
  | zero=>simpa [show i=0 by omega] using w
  | succ j ih=>
    by_cases H:i=j+1
    · simpa [H] using w
    · rw [survivalWord,ih (by omega),Bool.false_and]

/-- A rising reference gate guarantees erasure, even if the adjacent
leading gate has not closed. -/
theorem rising_word_erasure (P Q P' Q':Nat→Bool) (C k:Nat)
    (hp:∀t<C,P' t=P t) (hq:∀t<C,Q' t=Q t)
    (i j:Nat) (hij:i<j) (hj:j<k)
    (wi:leadingWord P Q C i=false) (bj:leadingWord P Q C j=true):
    fromPair P' Q' (2*k) (C+k)=fromPair P Q (2*k) (C+k) :=by
  apply (exact_joint_erasure P Q C k).2 _ P' Q' hp hq
  refine ⟨⟨j,hj,bj⟩,?_⟩
  cases E:survivalWord P Q C i
  · have F:=survivalWord_monotone P Q C i j (by omega) E
    exact ⟨j,hj,by rw [bj,F];decide⟩
  · exact ⟨i,by omega,by rw [wi,E];decide⟩

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport

open Rule30MahlerLucasEastAlgebra
theorem shift_pair (P Q:Nat→Bool):
    ∀ d t,fromPair Q (fromPair P Q 2) d t=fromPair P Q (d+1) t :=by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih=>
    intro t
    cases d with
    | zero=>rfl
    | succ d=> cases d with
      | zero=>rfl
      | succ d=>
        change xorSum (fun r=>fromPair Q (fromPair P Q 2) (d+1) r ||
          fromPair Q (fromPair P Q 2) d r) t=
          xorSum (fun r=>fromPair P Q (d+2) r || fromPair P Q (d+1) r) t
        apply sum_congr
        intro r hr
        rw [ih (d+1) (by omega) r,ih d (by omega) r]

private theorem shifted_second_before (P Q P' Q':Nat→Bool) (C:Nat)
    (hp:∀t<C-1,P' t=P t) (hq:∀t<C,Q' t=Q t):
    ∀ t<C,fromPair P' Q' 2 t=fromPair P Q 2 t :=by
  intro t ht
  change xorSum (fun r=>fromPair P' Q' 1 r || fromPair P' Q' 0 r) t =
    xorSum (fun r=>fromPair P Q 1 r || fromPair P Q 0 r) t
  apply sum_congr
  intro r hr
  change (Q' r || P' r)=(Q r || P r)
  rw [hp r (by omega),hq r (by omega)]

theorem odd_input_derivative (P Q P' Q':Nat→Bool) (C:Nat)
    (hc:0<C) (hp:∀t<C-1,P' t=P t) (hq:∀t<C,Q' t=Q t):
    (fromPair P' Q' 2 C ^^ fromPair P Q 2 C)=
      ((P' (C-1) ^^ P (C-1)) && !Q (C-1)) :=by
  rw [show C=C-1+1 by omega] -- only expand C in the output reads
  rw [pair_step,pair_step]
  rw [shifted_second_before P Q P' Q' C hp hq (C-1) (by omega)]
  change ((fromPair P Q 2 (C-1) ^^ (Q' (C-1)||P' (C-1))) ^^
    (fromPair P Q 2 (C-1) ^^ (Q (C-1)||P (C-1))))=_
  rw [hq (C-1) (by omega),derivative_gate]
  simp only [show C-1+1-1=C-1 by omega]

/-- At odd distance the earlier cap from the first input must pass
one additional gate, which may erase it before the equal-cap stage.
This handles even M at n=2M. -/
theorem exact_odd_joint_erasure (P Q:Nat→Bool) (C k:Nat) (hc:0<C):
    (∀ P' Q':Nat→Bool,(∀t<C-1,P' t=P t) → (∀t<C,Q' t=Q t) →
      fromPair P' Q' (2*k+1) (C+k)=fromPair P Q (2*k+1) (C+k)) ↔
    whiteFlag Q (fromPair P Q 2) C k=false ∧
      (Q (C-1)=true ∨ equalFlag Q (fromPair P Q 2) C k=false) :=by
  let V:=fromPair P Q 2
  have formula (P' Q':Nat→Bool) (hp:∀t<C-1,P' t=P t) (hq:∀t<C,Q' t=Q t):
      fromPair P' Q' (2*k+1) (C+k)=
        (fromPair P Q (2*k+1) (C+k) ^^
          (twoChannel Q V C (Q' C ^^ Q C)
            ((P' (C-1) ^^ P (C-1)) && !Q (C-1)) k).2) :=by
    have H:=joint_cap_map Q V Q' (fromPair P' Q' 2) C k hq
      (shifted_second_before P Q P' Q' C hp hq)
    dsimp [V] at H ⊢
    rw [odd_input_derivative P Q P' Q' C hc hp hq] at H
    rw [shift_pair,shift_pair] at H
    exact H
  have X(x y:Bool):((x^^y)^^x)=y:=by cases x <;> cases y <;> rfl
  have Z (a b:Bool) (h:∀ P' Q':Nat→Bool,(∀t<C-1,P' t=P t) →
      (∀t<C,Q' t=Q t) → fromPair P' Q' (2*k+1) (C+k)=fromPair P Q (2*k+1) (C+k)):
      (twoChannel Q V C a (b && !Q (C-1)) k).2=false :=by
    let P':Nat→Bool:=fun t=>if t=C-1 then P t ^^ b else P t
    let Q':Nat→Bool:=fun t=>if t=C then Q t ^^ a else Q t
    have hp:∀t<C-1,P' t=P t:=by intro t ht; simp [P',show t≠C-1 by omega]
    have hq:∀t<C,Q' t=Q t:=by intro t ht; simp [Q',show t≠C by omega]
    have H:=formula P' Q' hp hq
    rw [h P' Q' hp hq] at H
    have pX:(P' (C-1) ^^ P (C-1))=b:=by simp [P',X]
    have qX:(Q' C ^^ Q C)=a:=by simp [Q',X]
    rw [pX,qX] at H
    cases E:(twoChannel Q V C a (b && !Q (C-1)) k).2
    · rfl
    · rw [E] at H
      cases W:fromPair P Q (2*k+1) (C+k) <;> simp [W] at H
  constructor
  · intro h
    cases E:Q (C-1)
    · have all:∀a b,(twoChannel Q V C a b k).2=false:=by
        intro a b
        simpa [E] using Z a b h
      have ⟨A,B⟩:=(exact_derivative_erasure Q V C k).1 all
      exact ⟨A,Or.inr B⟩
    · have H:=Z true false h
      simp only [Bool.false_and,derivative_zero,Bool.true_and] at H
      exact ⟨H,Or.inl rfl⟩
  · rintro ⟨A,B⟩ P' Q' hp hq
    rw [formula P' Q' hp hq]
    rcases B with G|B
    · rw [G,Bool.not_true,Bool.and_false,derivative_zero,A,Bool.and_false,Bool.xor_false]
    · have all:∀a b,(twoChannel Q V C a b k).2=false:=
        (exact_derivative_erasure Q V C k).2 ⟨A,B⟩
      rw [all,Bool.xor_false]

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport
open Rule30MahlerLucasEastAlgebra Rule30Diagonals

/-- Two black centres at distance two force a rising pair of colours
on the entire leading reference word of any length at least three. -/
theorem two_black_rising (n C k:Nat) (hn:n=C+k) (hk:3≤k)
    (b0:Rule30Jen.cell (n-3) 0=true) (b1:Rule30Jen.cell (n-1) 0=true):
    ∃ i<k-1, D (n-1) (C+i)=false ∧ D (n-1) (C+(k-1))=true :=by
  have B:D (n-1) (C+(k-1))=true:=by
    rw [show C+(k-1)=n-1 by omega,← center_eq_D]; exact b1
  cases W:D (n-1) (n-3)
  · exact ⟨k-3,by omega,by rw [show C+(k-3)=n-3 by omega,W],B⟩
  · have H:=D_step (n-3) (n-3)
    rw [show n-3+2=n-1 by omega,show n-3+1=n-2 by omega,
      ← center_eq_D,b0,W] at H
    have white:D (n-1) (n-2)=false:=by
      cases U:D (n-2) (n-3) <;> simpa [U] using H
    exact ⟨k-2,by omega,by rw [show C+(k-2)=n-2 by omega,white],B⟩

/-- For odd distance, two preceding black centre bits suffice to delete
both last visible ranks, without knowing any gates on the adjacent ray. -/
theorem singleton_odd_cut_two_black (M C k:Nat) (P' Q':Nat→Bool)
    (hm:1≤M) (hk:3≤k) (target:M-1+2*k+1=C+k)
    (hp:∀t<C-1,P' t=eval (support (M-1)) t)
    (hq:∀t<C,Q' t=eval (support M) t)
    (b0:Rule30Jen.cell (C+k-3) 0=true)
    (b1:Rule30Jen.cell (C+k-1) 0=true):
    fromPair P' Q' (2*k+1) (C+k)=Rule30Jen.cell (C+k) 0 :=by
  let P:=eval (support (M-1))
  let Q:=eval (support M)
  let V:=fromPair P Q 2
  have read (d t:Nat):fromPair P Q d t=Rule30Jen.cell t ((t:Int)-(M-1:Nat)-(d:Nat)):=by
    dsimp [P,Q]
    have H:=fromPair_exact (M-1) d t
    rw [show M-1+1=M by omega] at H
    rw [H]
    unfold R
    congr 1
    omega
  have word (i:Nat):leadingWord Q V C i=D (C+k-1) (C+i) :=by
    unfold leadingWord V
    rw [shift_pair,read]
    unfold D
    congr 1
    omega
  obtain ⟨i,hi,W,B⟩:=two_black_rising (C+k) C k rfl hk b0 b1
  have Eq:=rising_word_erasure Q V Q' (fromPair P' Q' 2) C k hq
    (shifted_second_before P Q P' Q' C hp hq) i (k-1) hi (by omega)
    (by rw [word];exact W) (by rw [word];exact B)
  dsimp [V] at Eq
  rw [shift_pair,shift_pair,read] at Eq
  rw [Eq,show (↑(C+k):Int)-↑(M-1)-↑(2*k+1)=0 by omega]

/-- At time 2M, M even, a black centre at the preceding odd tick and
two ticks earlier certifies the smaller pair of support caps. -/
theorem doubled_clip_two_black (k:Nat) (hk:3≤k)
    (b0:Rule30Jen.cell (4*k-3) 0=true) (b1:Rule30Jen.cell (4*k-1) 0=true):
    fromPair (eval (clip (3*k-2) (support (2*k-1))))
      (eval (clip (3*k-1) (support (2*k)))) (2*k+1) (4*k)
      =Rule30Jen.cell (4*k) 0 :=by
  have H:=singleton_odd_cut_two_black (2*k) (3*k) k
    (eval (clip (3*k-2) (support (2*k-1))))
    (eval (clip (3*k-1) (support (2*k)))) (by omega) hk (by omega)
    (fun t ht=>clip_read _ _ _ (by omega)) (fun t ht=>clip_read _ _ _ (by omega))
    (by rw [show 3*k+k-3=4*k-3 by omega];exact b0)
    (by rw [show 3*k+k-1=4*k-1 by omega];exact b1)
  rw [show 3*k+k=4*k by omega] at H
  exact H

theorem oddClip_two_black (M C k:Nat) (hm:1≤M) (hc:2≤C) (hk:3≤k)
    (target:M-1+2*k+1=C+k)
    (b0:Rule30Jen.cell (C+k-3) 0=true)
    (b1:Rule30Jen.cell (C+k-1) 0=true):
    oddClip M C k=Rule30Jen.cell (C+k) 0 :=by
  unfold oddClip
  exact singleton_odd_cut_two_black M C k _ _ hm hk target
    (fun t ht=>clip_read _ _ _ (by omega)) (fun t ht=>clip_read _ _ _ (by omega)) b0 b1

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport

/-- Strengthens the two-target obstruction: each white phase prediction
must itself be white if the two earlier black centres are present. -/
theorem alternating_odd_clip_white (M C k T:Nat)
    (hm:1≤M) (hc:2≤C) (hk:3≤k) (target:M-1+2*k+1=C+k)
    (old:T+3≤C+k)
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0)
    (white:Rule30Jen.cell (C+k) 0=false):
    oddClip M C k=false := by
  let n:=C+k
  change Rule30Jen.cell n 0=false at white
  have prev:Rule30Jen.cell (n-1) 0=true:=by
    have H:=alt (n-1) (by dsimp [n];omega)
    rw [show n-1+1=n by dsimp [n];omega,white] at H
    simpa using opposite _ _ (Ne.symm H)
  have prev2:Rule30Jen.cell (n-2) 0=false:=by
    have H:=alt (n-2) (by dsimp [n];omega)
    rw [show n-2+1=n-1 by dsimp [n];omega,prev] at H
    simpa using opposite _ _ (Ne.symm H)
  have prev3:Rule30Jen.cell (n-3) 0=true:=by
    have H:=alt (n-3) (by dsimp [n];omega)
    rw [show n-3+1=n-2 by dsimp [n];omega,prev2] at H
    simpa using opposite _ _ (Ne.symm H)
  rw [oddClip_two_black M C k hm hc hk target prev3 prev,white]

def SingleBlack (k eps:Nat):Prop :=
  oddClip (2*k+eps) (3*k+eps) k=true

theorem no_alt_of_cofinal_single_black
    (cofinal:∀eps≤1,∀K,∃k,K≤k∧SingleBlack k eps):
    ¬∃T,∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0 := by
  rintro ⟨T,alt⟩
  have two (t:Nat) (ht:T≤t):Rule30Jen.cell (t+2) 0=Rule30Jen.cell t 0:=by
    have H:=alt t ht
    have G:=alt (t+1) (by omega)
    rw [show t+1+1=t+2 by omega] at G
    rw [opposite _ _ G,opposite _ _ H]
    cases Rule30Jen.cell t 0 <;> rfl
  have W:∃w,T≤w∧w≤T+1∧Rule30Jen.cell w 0=false:=by
    cases E:Rule30Jen.cell T 0
    · exact ⟨T,by omega,by omega,E⟩
    · refine ⟨T+1,by omega,by omega,?_⟩
      have H:=alt T (by omega)
      rw [E] at H
      simpa using opposite _ _ H
  obtain ⟨w,hw,_,white⟩:=W
  have every (r:Nat):Rule30Jen.cell (w+2*r) 0=false:=by
    induction r with
    | zero=>simpa using white
    | succ r ih=>
      rw [show w+2*(r+1)=w+2*r+2 by omega,two _ (by omega),ih]
  let eps:=w%2
  obtain ⟨k,hk,A⟩:=cofinal eps (by dsimp [eps];omega) (max 4 (w+3))
  have same:4*k+eps=w+2*((4*k+eps-w)/2):=by dsimp [eps];omega
  have wh:Rule30Jen.cell (3*k+eps+k) 0=false:=by
    rw [show 3*k+eps+k=4*k+eps by omega,same,every]
  have H:=alternating_odd_clip_white (2*k+eps) (3*k+eps) k T
    (by omega) (by omega) (by omega) (by omega) (by omega) alt wh
  unfold SingleBlack at A
  rw [A] at H
  contradiction

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport
open Rule30MahlerLucasEastAlgebra Rule30Diagonals

/-! A failed last-rank cut forces exact coincidence on the preceding
two west diagonals, not a constant word on an east diagonal. -/

theorem clip_failure_forces_coincidence (M C k:Nat)
    (hm:1≤M) (hc:2≤C) (hk:2≤k)
    (target:M-1+2*k+1=C+k)
    (failure:oddClip M C k≠Rule30Jen.cell (C+k) 0):
    ∀ i<k-1, D (C+k-3) (C+i)=D (C+k-2) (C+i) :=by
  let P:=eval (support (M-1))
  let Q:=eval (support M)
  let V:=fromPair P Q 2
  have read (d t:Nat):fromPair P Q d t=Rule30Jen.cell t ((t:Int)-(M-1:Nat)-(d:Nat)):=by
    dsimp [P,Q]
    have H:=fromPair_exact (M-1) d t
    rw [show M-1+1=M by omega] at H
    rw [H]
    unfold R
    congr 1
    omega
  have word (i:Nat):leadingWord Q V C i=D (C+k-1) (C+i) :=by
    unfold leadingWord V
    rw [shift_pair,read]
    unfold D
    congr 1
    omega
  have gate (i:Nat):gateWord Q V C i=D (C+k-2) (C+i) :=by
    unfold gateWord V
    rw [shift_pair,read]
    unfold D
    congr 1
    omega
  have flags : whiteFlag Q V C k=true ∨ equalFlag Q V C k=true :=by
    cases H0:whiteFlag Q V C k
    · cases H1:equalFlag Q V C k
      · have E:=(exact_odd_joint_erasure P Q C k (by omega)).2 ⟨H0,Or.inr H1⟩
          (eval (clip (C-2) (support (M-1)))) (eval (clip (C-1) (support M)))
          (fun t ht=>clip_read _ _ _ (by omega)) (fun t ht=>clip_read _ _ _ (by omega))
        rw [read,show (↑(C+k):Int)-↑(M-1)-↑(2*k+1)=0 by omega] at E
        exact False.elim (failure E)
      · exact Or.inr rfl
    · exact Or.inl rfl
  intro i hi
  have recu : D (C+k-1) (C+i+1) =
      (D (C+k-1) (C+i) && !D (C+k-2) (C+i)) :=by
    rcases flags with W|E
    · have h:=(whiteFlag_iff Q V C k).1 W
      have a:=h i (by omega)
      have b:=h (i+1) (by omega)
      rw [word] at a b
      rw [show C+i+1=C+(i+1) by omega,b,a]
      rfl
    · have h:=(equalFlag_iff Q V C k).1 E
      have a:=h i (by omega)
      have b:=h (i+1) (by omega)
      rw [word] at a b
      rw [show C+i+1=C+(i+1) by omega,b,survivalWord,← a,gate]
  have H:=D_step (C+k-3) (C+i)
  rw [show C+k-3+2=C+k-1 by omega,show C+k-3+1=C+k-2 by omega,recu] at H
  cases a:D (C+k-3) (C+i) <;>
    cases b:D (C+k-2) (C+i) <;>
    cases u:D (C+k-1) (C+i) <;> simp_all

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport
open Rule30Diagonals

/-- Two adjacent coincident pairs and a second coincidence of the
downstream pair constrain the upstream bit and the downstream update. -/
theorem pair_coincidence_gate (j t:Nat)
    (a:D j t=D (j+1) t)
    (b:D (j+2) t=D (j+3) t)
    (b1:D (j+2) (t+1)=D (j+3) (t+1)):
    (D j t && !D (j+2) t)=false ∧
    D (j+2) (t+1) = (!D j t && D (j+2) t) :=by
  have E:=D_step j t
  have F:=D_step (j+1) t
  rw [show j+1+2=j+3 by omega,show j+1+1=j+2 by omega] at F
  rw [←a,←b,←b1] at F
  rw [←a] at E
  cases A:D j t <;> cases B:D (j+2) t <;> simp_all

/-- Three aligned pair coincidences cannot cross a white-to-black
centre transition if the two forward pairs persist another tick. -/
theorem triple_coincidence_crossing (t:Nat)
    (w:Rule30Jen.cell t 0=false) (black:Rule30Jen.cell (t+1) 0=true)
    (a:D t t=D (t+1) t)
    (a1:D t (t+1)=D (t+1) (t+1))
    (b:D (t+2) t=D (t+3) t)
    (b1:D (t+2) (t+1)=D (t+3) (t+1))
    (b2:D (t+2) (t+2)=D (t+3) (t+2))
    (c:D (t+4) t=D (t+5) t)
    (c1:D (t+4) (t+1)=D (t+5) (t+1))
    (c2:D (t+4) (t+2)=D (t+5) (t+2)):False :=by
  have W:D t t=false:=by rw [←center_eq_D]; exact w
  have B:D (t+1) (t+1)=true:=by rw [←center_eq_D];exact black
  have H:=pair_coincidence_gate t t a b b1
  have G:=pair_coincidence_gate (t+2) t b (by simpa only [show t+2+2=t+4 by omega,show t+2+3=t+5 by omega] using c)
      (by simpa only [show t+2+2=t+4 by omega,show t+2+3=t+5 by omega] using c1)
  have H1:=pair_coincidence_gate t (t+1) a1 b1 b2
  have G1:=pair_coincidence_gate (t+2) (t+1) b1
      (by simpa only [show t+2+2=t+4 by omega,show t+2+3=t+5 by omega] using c1)
      (by simpa only [show t+2+2=t+4 by omega,show t+2+3=t+5 by omega,show t+1+1=t+2 by omega] using c2)
  rw [W] at H
  rw [←a1] at B
  rw [B] at H1
  simp only [show t+2+2=t+4 by omega] at G G1
  cases X:D (t+2) t <;> cases Y:D (t+4) t <;> simp_all

/-- Failure of a one-rank cut at three consecutive same-parity
black targets would force the incompatible triple coincidence. -/
theorem three_black_clip_failures_impossible (M C k:Nat)
    (hm:1≤M) (hc:2≤C) (hk:5≤k) (target:M-1+2*k+1=C+k)
    (w:Rule30Jen.cell (C+k-3) 0=false)
    (b:Rule30Jen.cell (C+k-2) 0=true)
    (f:oddClip M C k≠Rule30Jen.cell (C+k) 0)
    (g:oddClip M (C+1) (k+1)≠Rule30Jen.cell (C+k+2) 0)
    (h:oddClip M (C+2) (k+2)≠Rule30Jen.cell (C+k+4) 0):False :=by
  let t:=C+k-3
  have A:=clip_failure_forces_coincidence M C k hm hc (by omega) target f
  have B:=clip_failure_forces_coincidence M (C+1) (k+1) hm (by omega) (by omega) (by omega)
    (by simpa only [show C+1+(k+1)=C+k+2 by omega] using g)
  have E:=clip_failure_forces_coincidence M (C+2) (k+2) hm (by omega) (by omega) (by omega)
    (by simpa only [show C+2+(k+2)=C+k+4 by omega] using h)
  have aa (r:Nat) (hr:r<2):D t (t+r)=D (t+1) (t+r):=by
    have H:=A (k-3+r) (by omega)
    rw [show C+(k-3+r)=t+r by dsimp [t];omega,show C+k-2=t+1 by dsimp [t];omega] at H
    exact H
  have bb (r:Nat) (hr:r<3):D (t+2) (t+r)=D (t+3) (t+r):=by
    have H:=B (k-4+r) (by omega)
    rw [show C+1+(k-4+r)=t+r by dsimp [t];omega,
      show C+1+(k+1)-3=t+2 by dsimp [t];omega,
      show C+1+(k+1)-2=t+3 by dsimp [t];omega] at H
    exact H
  have cc (r:Nat) (hr:r<3):D (t+4) (t+r)=D (t+5) (t+r):=by
    have H:=E (k-5+r) (by omega)
    rw [show C+2+(k-5+r)=t+r by dsimp [t];omega,
      show C+2+(k+2)-3=t+4 by dsimp [t];omega,
      show C+2+(k+2)-2=t+5 by dsimp [t];omega] at H
    exact H
  exact triple_coincidence_crossing t w (by simpa only [show t+1=C+k-2 by dsimp [t];omega] using b)
    (aa 0 (by decide)) (aa 1 (by decide))
    (bb 0 (by decide)) (bb 1 (by decide)) (bb 2 (by decide))
    (cc 0 (by decide)) (cc 1 (by decide)) (cc 2 (by decide))

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport

/-- All four predictions use the same two initial supports. The three
white forecasts and the final black one test a single time parity. -/
def MixedClip (M C k:Nat):Prop :=
  oddClip M C k=false ∧ oddClip M (C+1) (k+1)=false ∧
  oddClip M (C+2) (k+2)=false ∧ oddClip M (C+3) (k+3)=true

theorem no_mixed_clip_on_alternating_tail (M C k T:Nat)
    (hm:1≤M) (hc:2≤C) (hk:5≤k) (target:M-1+2*k+1=C+k)
    (old:T+3≤C+k)
    (alt:∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0):
    ¬MixedClip M C k :=by
  rintro ⟨f,g,h,j⟩
  let n:=C+k
  have two (t:Nat) (ht:T≤t):Rule30Jen.cell (t+2) 0=Rule30Jen.cell t 0:=by
    have H:=alt t ht
    have G:=alt (t+1) (by omega)
    rw [show t+1+1=t+2 by omega] at G
    rw [opposite _ _ G,opposite _ _ H]
    cases Rule30Jen.cell t 0 <;> rfl
  have q1:=two n (by dsimp [n];omega)
  have q2:=two (n+2) (by dsimp [n];omega)
  have q3:=two (n+4) (by dsimp [n];omega)
  rw [show n+2+2=n+4 by omega,q1] at q2
  rw [show n+4+2=n+6 by omega,q2] at q3
  cases E:Rule30Jen.cell n 0
  · have wh:Rule30Jen.cell (C+3+(k+3)) 0=false:=by
      rw [show C+3+(k+3)=n+6 by dsimp [n];omega,q3,E]
    have H:=alternating_odd_clip_white M (C+3) (k+3) T hm (by omega) (by omega)
       (by omega) (by omega) alt wh
    rw [j] at H
    cases H
  · have black:Rule30Jen.cell (n-2) 0=true:=by
      have H:=two (n-2) (by dsimp [n];omega)
      rw [show n-2+2=n by dsimp [n];omega,E] at H
      exact H.symm
    have white:Rule30Jen.cell (n-3) 0=false:=by
      have H:=alt (n-3) (by dsimp [n];omega)
      rw [show n-3+1=n-2 by dsimp [n];omega,black] at H
      simpa using opposite _ _ (Ne.symm H)
    apply three_black_clip_failures_impossible M C k hm hc hk target white black
    · rw [f,show C+k=n by rfl,E]
      decide
    · rw [g,show C+k+2=n+2 by rfl,q1,E]
      decide
    · rw [h,show C+k+4=n+4 by rfl,q2,E]
      decide

/-- Unlike a witness criterion requiring both possible parities,
a cofinal mixed clip at any choice of parity excludes alternation. -/
theorem no_alt_of_cofinal_mixed_clip
    (cofinal:∀K,∃k eps,K≤k ∧ eps≤1 ∧ MixedClip (2*k+eps) (3*k+eps) k):
    ¬∃T,∀t≥T,Rule30Jen.cell (t+1) 0≠Rule30Jen.cell t 0 :=by
  rintro ⟨T,alt⟩
  obtain ⟨k,eps,hk,he,mix⟩:=cofinal (max 5 (T+3))
  exact no_mixed_clip_on_alternating_tail (2*k+eps) (3*k+eps) k T
    (by omega) (by omega) (by omega) (by omega) (by omega) alt mix

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport
open Rule30MahlerLucasEastAlgebra Rule30Diagonals

/-! The exact two-channel response reduces to three Boolean indicators,
without retaining the entire derivative trajectory. -/

theorem surviving_trailing_read (P Q:Nat→Bool) (C i:Nat)
    (h:survivalWord P Q C i=true):
    trailingWord P Q C i=(trailingWord P Q C 0 || !whiteFlag P Q C i) :=by
  induction i with
  | zero=>simp [whiteFlag]
  | succ i ih=>
    rw [survivalWord,Bool.and_eq_true] at h
    obtain ⟨e,g⟩:=h
    have gg:gateWord P Q C i=false:=by
      cases H:gateWord P Q C i <;> simp_all
    rw [trailingWord_step,gg,ih e,whiteFlag]
    cases A:trailingWord P Q C 0 <;> cases B:whiteFlag P Q C i <;>
      cases U:leadingWord P Q C i <;> rfl

theorem flag_disjoint (P Q:Nat→Bool) (C i:Nat) (hi:0<i):
    (whiteFlag P Q C i && equalFlag P Q C i)=false :=by
  induction i with
  | zero=>omega
  | succ i ih=>
    cases i with
    | zero=>simp [whiteFlag,equalFlag,survivalWord]
    | succ i=>
      have H:=ih (by omega)
      rw [whiteFlag,equalFlag]
      cases A:whiteFlag P Q C (i+1) <;> cases B:equalFlag P Q C (i+1) <;> simp_all

private theorem closed_branch_step (e a b v v0 f u g:Bool)
    (hd:(a&&b)=false)
    (hv:e=true→v=(v0 || !a))
    (hf:f=((a||b)&& !v0)):
    (((e && !v) ^^ (f && !u)) ^^ (e && f)) =
      (((a && !u) || (b && (u==e))) && !v0) :=by
  revert hd hv hf
  cases e <;> cases a <;> cases b <;> cases v <;> cases v0 <;>
    cases f <;> cases u <;> cases g <;> decide

theorem closed_second_branch (P Q:Nat→Bool) (C k:Nat) (hk:0<k):
    (twoChannel P Q C false true k).2 =
       ((whiteFlag P Q C k || equalFlag P Q C k) && !trailingWord P Q C 0) :=by
  induction k with
  | zero=>omega
  | succ k ih=>
    cases k with
    | zero=>
      simp only [twoChannel,leadingWord,trailingWord,whiteFlag,equalFlag,survivalWord]
      cases fromPair P Q (1+2*0) (C+0) <;> cases fromPair P Q (2*0) (C+0) <;> rfl
    | succ k=>
      change ((((twoChannel P Q C false true (k+1)).1 && !trailingWord P Q C (k+1)) ^^
         ((twoChannel P Q C false true (k+1)).2 && !leadingWord P Q C (k+1))) ^^
         ((twoChannel P Q C false true (k+1)).1 && (twoChannel P Q C false true (k+1)).2))=_
      rw [derivative_lead,Bool.true_and,whiteFlag,equalFlag]
      exact closed_branch_step _ _ _ _ _ _ _ (gateWord P Q C (k+1))
        (flag_disjoint P Q C (k+1) (by omega))
        (surviving_trailing_read P Q C (k+1)) (ih (by omega))

/-- The full Boolean derivative for both input-cap toggles. -/
theorem closed_two_channel (P Q:Nat→Bool) (C k:Nat) (hk:0<k) (a b:Bool):
    (twoChannel P Q C a b k).2 =
      (((a && whiteFlag P Q C k) ^^
       (b && ((whiteFlag P Q C k || equalFlag P Q C k) && !trailingWord P Q C 0))) ^^
      ((a&&b) && (whiteFlag P Q C k ^^ equalFlag P Q C k))) :=by
  cases a <;> cases b
  · rw [derivative_zero]; rfl
  · rw [closed_second_branch _ _ _ _ hk]; simp
  · rw [derivative_zero]; simp
  · have H:=derivative_difference P Q C k
    rw [closed_second_branch _ _ _ _ hk] at H
    cases A:whiteFlag P Q C k <;> cases B:equalFlag P Q C k <;>
      cases V:trailingWord P Q C 0 <;>
      cases F:(twoChannel P Q C true true k).2 <;> simp_all

/-- If the later input-cap bit is unchanged, and the original read
there is black, simultaneous changes to the earlier cap cannot matter. -/
theorem joint_earlier_erased_of_black (P Q P' Q':Nat→Bool) (C k:Nat) (hk:0<k)
    (hp:∀t<C,P' t=P t) (hq:∀t<C,Q' t=Q t)
    (heq:P' C=P C) (black:P C=true):
    fromPair P' Q' (2*k) (C+k)=fromPair P Q (2*k) (C+k) :=by
  rw [joint_cap_map _ _ _ _ _ _ hp hq,closed_two_channel _ _ _ _ hk,heq,black]
  unfold trailingWord
  simp [fromPair,black]

/-- At odd distance this condition only reads the later input Q,
not the states of the intervening diagonal cone. -/
theorem odd_earlier_erased_of_black (P Q P' Q':Nat→Bool) (C k:Nat) (hk:0<k)
    (hp:∀t<C-1,P' t=P t) (hq:∀t<C,Q' t=Q t)
    (heq:Q' C=Q C) (black:Q C=true):
    fromPair P' Q' (2*k+1) (C+k)=fromPair P Q (2*k+1) (C+k) :=by
  have H:=joint_earlier_erased_of_black Q (fromPair P Q 2) Q' (fromPair P' Q' 2) C k hk
    hq (shifted_second_before P Q P' Q' C hp hq) heq black
  rw [shift_pair,shift_pair] at H
  exact H

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport
open Rule30MahlerLucasEastAlgebra Rule30Diagonals

def rankParity (xs:List Nat) (c:Nat):Bool :=
  match xs with
  | []=>false
  | a::ys=> (decide (a=c)) ^^ rankParity ys c

theorem clip_top_difference (xs:List Nat) (c:Nat) (hc:0<c):
    (eval (clip (c-1) xs) c ^^ eval xs c)=rankParity xs c :=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    by_cases H:a≤c-1
    · have ne:a≠c:=by omega
      simp only [clip,List.filter_cons,H,decide_true,ite_true,eval,rankParity,ne,decide_false,Bool.false_xor]
      change ((binom2 c a ^^ eval (clip (c-1) xs) c) ^^
        (binom2 c a ^^ eval xs c))=rankParity xs c
      rw [←ih]
      cases binom2 c a <;> cases eval (clip (c-1) xs) c <;> cases eval xs c <;> rfl
    · simp only [clip,List.filter_cons,H,decide_false,eval,rankParity]
      change (eval (clip (c-1) xs) c ^^ (binom2 c a ^^ eval xs c))=_
      by_cases E:a=c
      · subst a
        rw [diagonal_unit,←ih]
        simp only [decide_true]
        cases eval (clip (c-1) xs) c <;> cases eval xs c <;> rfl
      · have hh:c<a:=by omega
        rw [degree_outside hh,←ih]
        simp [E]

/-- The two omitted degrees and two local reads are enough to certify
exactness in a class of cases, without looking at the target cone. -/
theorem source_cap_certificate (M C k:Nat)
    (hm:1≤M) (hc:2≤C) (hk:1≤k) (target:M-1+2*k+1=C+k)
    (zeroQ:rankParity (support M) C=false)
    (good:rankParity (support (M-1)) (C-1)=false ∨
       eval (support M) (C-1)=true ∨ eval (support M) C=true):
    oddClip M C k=Rule30Jen.cell (C+k) 0 :=by
  let P:=eval (support (M-1))
  let Q:=eval (support M)
  let P':=eval (clip (C-2) (support (M-1)))
  let Q':=eval (clip (C-1) (support M))
  have read:fromPair P Q (2*k+1) (C+k)=Rule30Jen.cell (C+k) 0:=by
    dsimp [P,Q]
    have H:=fromPair_exact (M-1) (2*k+1) (C+k)
    rw [show M-1+1=M by omega] at H
    rw [H]
    unfold R
    congr 1
    omega
  have hp:∀t<C-1,P' t=P t:=fun t ht=>clip_read _ _ _ (by omega)
  have hq:∀t<C,Q' t=Q t:=fun t ht=>clip_read _ _ _ (by omega)
  have dQ:(Q' C ^^ Q C)=false:=by
    dsimp [Q',Q]
    rw [clip_top_difference _ _ (by omega),zeroQ]
  have eQ:Q' C=Q C:=by
    cases A:Q' C <;> cases B:Q C <;> simp_all
  change fromPair P' Q' (2*k+1) (C+k)=_
  rw [←read]
  rcases good with A|B|B
  · have dP:(P' (C-1) ^^ P (C-1))=false:=by
      dsimp [P',P]
      rw [show C-2=C-1-1 by omega,clip_top_difference _ _ (by omega),A]
    have E:=joint_cap_map Q (fromPair P Q 2) Q' (fromPair P' Q' 2) C k hq
      (shifted_second_before P Q P' Q' C hp hq)
    rw [odd_input_derivative P Q P' Q' C (by omega) hp hq,dP,dQ] at E
    rw [Bool.false_and,derivative_zero,Bool.false_and,Bool.xor_false,shift_pair,shift_pair] at E
    exact E
  · have E:=joint_cap_map Q (fromPair P Q 2) Q' (fromPair P' Q' 2) C k hq
      (shifted_second_before P Q P' Q' C hp hq)
    rw [odd_input_derivative P Q P' Q' C (by omega) hp hq,dQ] at E
    change Q (C-1)=true at B
    rw [B,Bool.not_true,Bool.and_false,derivative_zero,Bool.false_and,Bool.xor_false,
       shift_pair,shift_pair] at E
    exact E
  · exact odd_earlier_erased_of_black P Q P' Q' C k (by omega) hp hq eQ B

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport
open Rule30MahlerLucasEastAlgebra Rule30Diagonals

/-- Exact error of the cap-truncated singleton prediction.
The two cap coefficients are a and b (the earlier one is gated);
W and E are the two disjoint geometric exceptional flags.
This is no longer a two-channel evolution of the perturbation. -/
theorem singleton_closed_cap_error (M C k:Nat)
    (hm:1≤M) (hc:2≤C) (hk:1≤k) (target:M-1+2*k+1=C+k):
    let P:=eval (support (M-1))
    let Q:=eval (support M)
    let V:=fromPair P Q 2
    let a:=rankParity (support M) C
    let b:=rankParity (support (M-1)) (C-1) && !Q (C-1)
    let W:=whiteFlag Q V C k
    let E:=equalFlag Q V C k
    (oddClip M C k ^^ Rule30Jen.cell (C+k) 0)=
      (((a&&W) ^^ (b&&((W||E)&& !Q C))) ^^ ((a&&b)&&(W^^E))) :=by
  dsimp only
  let P:=eval (support (M-1))
  let Q:=eval (support M)
  let P':=eval (clip (C-2) (support (M-1)))
  let Q':=eval (clip (C-1) (support M))
  have read:fromPair P Q (2*k+1) (C+k)=Rule30Jen.cell (C+k) 0:=by
    dsimp [P,Q]
    have H:=fromPair_exact (M-1) (2*k+1) (C+k)
    rw [show M-1+1=M by omega] at H
    rw [H]
    unfold R
    congr 1
    omega
  have hp:∀t<C-1,P' t=P t:=fun t ht=>clip_read _ _ _ (by omega)
  have hq:∀t<C,Q' t=Q t:=fun t ht=>clip_read _ _ _ (by omega)
  have dQ:(Q' C ^^ Q C)=rankParity (support M) C:=by
    dsimp [Q',Q]
    rw [clip_top_difference _ _ (by omega)]
  have dP:(P' (C-1) ^^ P (C-1))=rankParity (support (M-1)) (C-1):=by
    dsimp [P',P]
    rw [show C-2=C-1-1 by omega,clip_top_difference _ _ (by omega)]
  have H:=joint_cap_map Q (fromPair P Q 2) Q' (fromPair P' Q' 2) C k hq
      (shifted_second_before P Q P' Q' C hp hq)
  rw [odd_input_derivative P Q P' Q' C (by omega) hp hq,dQ,dP,
    closed_two_channel _ _ _ _ (by omega),shift_pair,shift_pair,read] at H
  have L(x y:Bool): ((x^^y)^^x)=y:=by cases x <;> cases y <;> rfl
  change (fromPair P' Q' (2*k+1) (C+k) ^^ Rule30Jen.cell (C+k) 0)=_
  rw [H,L]
  rfl

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport
open Rule30MahlerLucasEastAlgebra Rule30Diagonals

private theorem eq_of_true_iff (a b:Bool) (h:(a=true)↔(b=true)):a=b:=by
  cases a <;> cases b <;> simp_all

private theorem binom_double (t a:Nat):
    binom2 (2*t) a=(decide (a%2=0) && binom2 t (a/2)) :=by
  apply eq_of_true_iff
  simp only [subset_bits,Bool.and_eq_true,decide_eq_true_eq]
  have low: (2*t).testBit 0=false:=Nat.mod_two_eq_zero_iff_testBit_zero.mp (by omega)
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · by_cases E:a%2=0
      · exact E
      · have H:=h 0 (Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega))
        rw [low] at H
        cases H
    · intro j hj
      have H:=h (j+1) (by rwa [←Nat.testBit_div_two])
      rw [←Nat.testBit_div_two,show 2*t/2=t by omega] at H
      exact H
  · rintro ⟨E,h⟩ j hj
    cases j with
    | zero=>rw [Nat.mod_two_eq_zero_iff_testBit_zero.mp E] at hj;cases hj
    | succ j=>
      rw [←Nat.testBit_div_two,show 2*t/2=t by omega]
      exact h j (by rwa [Nat.testBit_div_two])

theorem three_power_basis (m a:Nat):
    binom2 (3*2^m) a=decide (a=0∨a=2^m∨a=2*2^m∨a=3*2^m) :=by
  induction m generalizing a with
  | zero=>
    by_cases H:a≤3
    · have ha:a=0∨a=1∨a=2∨a=3:=by omega
      rcases ha with rfl|rfl|rfl|rfl <;> decide
    · rw [show 3*2^0=3 by decide,degree_outside (show 3<a by omega)]
      have E:¬(a=0∨a=2^0∨a=2*2^0∨a=3*2^0):=by simp; omega
      rw [decide_eq_false E]
  | succ m ih=>
    rw [Nat.pow_succ,show 3*(2^m*2)=2*(3*2^m) by omega,binom_double,ih]
    apply eq_of_true_iff
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega

private theorem read_three_mask (m:Nat) (xs:List Nat)
    (low:∀a∈xs,2^m≤a):
    eval xs (3*2^m)=
      ((rankParity xs (2^m) ^^ rankParity xs (2*2^m)) ^^ rankParity xs (3*2^m)) :=by
  have pos:=Nat.two_pow_pos m
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    have h:=low a List.mem_cons_self
    rw [eval,three_power_basis,ih (fun a ha=>low a (List.mem_cons_of_mem _ ha))]
    simp only [rankParity]
    by_cases A:a=2^m
    · have B:a≠2*2^m:=by omega
      have C:a≠3*2^m:=by omega
      rw [show decide (a=0∨a=2^m∨a=2*2^m∨a=3*2^m)=true from decide_eq_true (Or.inr (Or.inl A)),
        decide_eq_true A,decide_eq_false B,decide_eq_false C]
      cases rankParity xs (2^m) <;> cases rankParity xs (2*2^m) <;> cases rankParity xs (3*2^m) <;> rfl
    · by_cases B:a=2*2^m
      · have C:a≠3*2^m:=by omega
        rw [show decide (a=0∨a=2^m∨a=2*2^m∨a=3*2^m)=true from decide_eq_true (Or.inr (Or.inr (Or.inl B))),
          decide_eq_false A,decide_eq_true B,decide_eq_false C]
        cases rankParity xs (2^m) <;> cases rankParity xs (2*2^m) <;> cases rankParity xs (3*2^m) <;> rfl
      · by_cases C:a=3*2^m
        · rw [show decide (a=0∨a=2^m∨a=2*2^m∨a=3*2^m)=true from decide_eq_true (Or.inr (Or.inr (Or.inr C))),
            decide_eq_false A,decide_eq_false B,decide_eq_true C]
          cases rankParity xs (2^m) <;> cases rankParity xs (2*2^m) <;> cases rankParity xs (3*2^m) <;> rfl
        · have E:¬(a=0∨a=2^m∨a=2*2^m∨a=3*2^m):=by omega
          rw [decide_eq_false E,decide_eq_false A,decide_eq_false B,decide_eq_false C]
          simp only [Bool.false_xor]

theorem singleton_min_rank_parity (d:Nat) (hd:0<d):
    rankParity (support (2*d)) d=true :=by
  have low:∀a∈support (2*d),d≤a := (singleton_exact_minimum d).2
  have empty:clip (d-1) (support (2*d))=[]:=by
    unfold clip
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have H:=low a ha
    simp [show ¬a≤d-1 by omega]
  rw [←clip_top_difference _ _ hd,empty]
  change (false ^^ eval (support (2*d)) d)=true
  rw [Bool.false_xor]
  exact singleton_diagonal_black d

/-- At the doubling dates M=2^(m+1), n=2M, only three rank
coefficients contribute to the later source read at C=3M/2.
The lowest coefficient is fixed by the singleton's black edge. -/
theorem dyadic_later_source (m:Nat):
    eval (support (2*2^m)) (3*2^m) =
      ((true ^^ rankParity (support (2*2^m)) (2*2^m)) ^^
        rankParity (support (2*2^m)) (3*2^m)) :=by
  have low:∀a∈support (2*2^m),2^m≤a:=(singleton_exact_minimum (2^m)).2
  rw [read_three_mask m _ low,singleton_min_rank_parity _ (Nat.two_pow_pos m)]

/-- Absence (even parity) of two specified later-source ranks at a
dyadic doubling is sufficient for the last-rank cut, independently
of every rank of the earlier support and of eventual alternation. -/
theorem dyadic_two_rank_certificate (m:Nat)
    (p:rankParity (support (2*2^m)) (2*2^m)=false)
    (q:rankParity (support (2*2^m)) (3*2^m)=false):
    oddClip (2*2^m) (3*2^m) (2^m)=Rule30Jen.cell (4*2^m) 0 :=by
  have pos:=Nat.two_pow_pos m
  have black:eval (support (2*2^m)) (3*2^m)=true:=by
    rw [dyadic_later_source,p,q]
    rfl
  have R:=source_cap_certificate (2*2^m) (3*2^m) (2^m) (by omega) (by omega)
    (by omega) (by omega) q (Or.inr (Or.inr black))
  rw [show 3*2^m+2^m=4*2^m by omega] at R
  exact R

end Ruliology.CellularAutomata.Rule30TwoSupportJump

namespace Ruliology.CellularAutomata.Rule30TwoSupportJump
open Rule30SingletonSupport
open Rule30MahlerLucasEastAlgebra Rule30Diagonals

private theorem dyadic_rank_read (xs:List Nat) (m:Nat)
    (low:∀a∈xs,0<a):eval xs (2^m)=rankParity xs (2^m) :=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    rw [eval,ih (fun a ha=>low a (List.mem_cons_of_mem _ ha)),rankParity]
    have H:binom2 (2^m) a=decide (a=2^m):=by
      apply eq_of_true_iff
      rw [power_two_support,decide_eq_true_eq]
      have h:=low a List.mem_cons_self
      omega
    rw [H]

theorem dyadic_center_rank_parity (m:Nat):
    Rule30Jen.cell (2*2^m) 0=rankParity (support (2*2^m)) (2*2^m) :=by
  have H:=support_read (2*2^m) (2*2^m)
  unfold R at H
  simp only [Int.sub_self] at H
  rw [←H]
  have low:∀a∈support (2*2^m),0<a:=by
    intro a ha
    have :=(singleton_exact_minimum (2^m)).2 a ha
    have :=Nat.two_pow_pos m
    omega
  rw [show 2*2^m=2^(m+1) by rw [Nat.pow_succ];omega]
  apply dyadic_rank_read
  simpa only [show 2^(m+1)=2*2^m by rw [Nat.pow_succ];omega] using low

private theorem cap_white_boolean (a b W E:Bool) (h:(W&&E)=false):
    (((a&&W) ^^ (b&&((W||E)&& !(true ^^ false ^^ a)))) ^^ ((a&&b)&&(W^^E)))=(a&&W) :=by
  revert h
  cases a <;> cases b <;> cases W <;> cases E <;> decide

/-- If the centre bit at the preceding dyadic time is white, the last-rank cut
error at the doubled date is independent of the earlier omitted
coefficient. The only possible error is the later cap coefficient
times the all-white characteristic flag. -/
theorem dyadic_white_center_cap_error (m:Nat)
    (white:Rule30Jen.cell (2*2^m) 0=false):
    let P:=eval (support (2*2^m-1))
    let Q:=eval (support (2*2^m))
    let V:=fromPair P Q 2
    (oddClip (2*2^m) (3*2^m) (2^m) ^^ Rule30Jen.cell (4*2^m) 0)=
      (rankParity (support (2*2^m)) (3*2^m) && whiteFlag Q V (3*2^m) (2^m)) :=by
  dsimp only
  have pos:=Nat.two_pow_pos m
  have zeroP:rankParity (support (2*2^m)) (2*2^m)=false:=by
    rw [←dyadic_center_rank_parity,white]
  have source:=dyadic_later_source m
  rw [zeroP] at source
  have H:=singleton_closed_cap_error (2*2^m) (3*2^m) (2^m)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only at H
  rw [show 3*2^m+2^m=4*2^m by omega,source] at H
  rw [H]
  let P:=eval (support (2*2^m-1))
  let Q:=eval (support (2*2^m))
  let V:=fromPair P Q 2
  have dis:=flag_disjoint Q V (3*2^m) (2^m) pos
  exact cap_white_boolean _ _ _ _ dis

end Ruliology.CellularAutomata.Rule30TwoSupportJump
