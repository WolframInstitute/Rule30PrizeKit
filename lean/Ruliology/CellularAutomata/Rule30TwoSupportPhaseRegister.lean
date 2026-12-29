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
Two adjacent right-diagonal supports encode an exact dyadic phase
register of the singleton's actual western clock. No central-period
hypothesis, bounded horizon, or synthetic trace is used.
-/
namespace Ruliology.CellularAutomata.Rule30TwoSupportPhaseRegister
open Rule30Diagonals (R D D_zero)
open Rule30DyadicBandCrossing (first_anti_clock support eval_support_R
  highBand difs_eval_highBand)
open Rule30MahlerLucasEastAlgebra (eval)
open Rule30DifferenceOrder (difs)

private theorem add_mul_of_mod {H a b:Nat} (ab:a≤b) (M:a%H=b%H):
    ∃q,b=a+H*q:=by
  refine ⟨b/H-a/H,?_⟩
  have E: a/H≤b/H:=Nat.div_le_div_right ab
  have F: H*(a/H)≤H*(b/H):=Nat.mul_le_mul_left H E
  rw [Nat.mul_sub_left_distrib]
  have A:=Nat.mod_add_div a H
  have B:=Nat.mod_add_div b H
  omega

private theorem anti_mul {f:Nat→Bool} {T H:Nat}
    (anti:∀t≥T,f (t+H)= !f t) (t q:Nat) (ht:T≤t):
    f (t+H*q)=(if q%2=0 then f t else !f t):=by
  induction q with
  | zero=>simp
  | succ q ih=>
    rw [Nat.mul_succ,←Nat.add_assoc,anti _ (by omega),ih]
    rcases Nat.mod_two_eq_zero_or_one q with e|e
    · have E:(q+1)%2=1:=by omega
      simp [e,E]
    · have E:(q+1)%2=0:=by omega
      simp [e,E]

private theorem per_mul {f:Nat→Bool} {T H:Nat}
    (per:∀t≥T,f (t+H)=f t) (t q:Nat) (ht:T≤t):
    f (t+H*q)=f t:=by
  induction q with
  | zero=>simp
  | succ q ih=>rw [Nat.mul_succ,←Nat.add_assoc,per _ (by omega),ih]

private theorem per_mod {f:Nat→Bool} {T H a b:Nat}
    (per:∀t≥T,f (t+H)=f t) (ha:T≤a) (hb:T≤b)
    (M:a%H=b%H):f a=f b:=by
  rcases Nat.le_total a b with ab|ba
  · obtain ⟨q,E⟩:=add_mul_of_mod ab M
    rw [E,per_mul per _ _ ha]
  · obtain ⟨q,E⟩:=add_mul_of_mod ba M.symm
    rw [E,per_mul per _ _ hb]

/-- At each depth the first nonperiodic ray is read at the corresponding
entry offset of one of the two source diagonals. -/
def probe (a j:Nat):Bool:=D j (a+j/2)

def PhaseRegister (h J T:Nat):Prop:=
  (∀j≤J,∀t≥T,D j (t+2^h)=D j t) ∧
  ∀a b, T≤a→T≤b→
    ((∀j≤J,probe a j=probe b j)↔a%2^h=b%2^h)

private theorem same_probe_of_period {h J T a b:Nat}
    (P:∀j≤J,∀t≥T,D j (t+2^h)=D j t)
    (ha:T≤a) (hb:T≤b) (M:a%2^h=b%2^h):
    ∀j≤J,probe a j=probe b j:=by
  intro j hj
  unfold probe
  apply per_mod (P j hj) (by omega) (by omega)
  rw [Nat.add_mod a, Nat.add_mod b,M]

private theorem mod_double_of_probe_order {H j T a b:Nat}
    (anti:∀t≥T,D j (t+H)= !D j t)
    (ha:T≤a) (ab:a≤b) (M:a%H=b%H)
    (E:probe a j=probe b j):a%(H*2)=b%(H*2):=by
  obtain ⟨q,B⟩:=add_mul_of_mod ab M
  have e:D j (a+j/2)=D j (a+j/2+H*q):=by
    unfold probe at E
    rw [B] at E
    simpa only [Nat.add_assoc, Nat.add_comm (H*q) (j/2)] using E
  have A:=anti_mul anti (a+j/2) q (by omega)
  rw [A] at e
  have Q:q%2=0:=by
    by_cases Q:q%2=0
    · exact Q
    · simp [Q] at e
  obtain ⟨k,K⟩:∃k,q=2*k:=⟨q/2,by omega⟩
  rw [B,K,←Nat.mul_assoc,Nat.add_mul_mod_self_left]

private theorem mod_double_of_probe {H j T a b:Nat}
    (anti:∀t≥T,D j (t+H)= !D j t)
    (ha:T≤a) (hb:T≤b) (M:a%H=b%H)
    (E:probe a j=probe b j):a%(H*2)=b%(H*2):=by
  rcases Nat.le_total a b with ab|ba
  · exact mod_double_of_probe_order anti ha ab M E
  · exact (mod_double_of_probe_order anti hb ba M.symm E.symm).symm

/-- A new first anti-ray lies strictly outside every prefix already
known to have the smaller clock. -/
private theorem anti_beyond {h J T j S:Nat}
    (P:∀i≤J,∀t≥T,D i (t+2^h)=D i t)
    (anti:∀t≥S,D j (t+2^h)= !D j t):J<j:=by
  apply Classical.byContradiction
  intro C
  have p:=P j (by omega) (max T S) (by omega)
  have a:=anti (max T S) (by omega)
  rw [p] at a
  cases E:D j (max T S) <;> rw [E] at a <;> contradiction

/-- Same exact phase decoder with h selected depths, one new probe
per clock doubling. All probes belong to the certified prefix. -/
theorem sparse_phase_register (h:Nat):
    ∃ (J T:Nat) (js:List Nat),js.length=h ∧
      (∀i∈js,i≤J) ∧ PhaseRegister h J T ∧
      ∀a b,T≤a→T≤b→((∀i∈js,probe a i=probe b i)↔a%2^h=b%2^h):=by
  induction h with
  | zero=>
    refine ⟨0,0,[],rfl,by simp,?_,?_⟩
    · constructor
      · intro i hi t ht
        have E:i=0:=by omega
        subst i
        rw [D_zero,D_zero]
      · intro a b ha hb
        constructor
        · intro _; simp only [Nat.pow_zero,Nat.mod_one]
        · intro _ i hi
          have E:i=0:=by omega
          subst i
          simp [probe,D_zero]
    · intro a b ha hb
      simp only [List.not_mem_nil,false_implies,implies_true,Nat.pow_zero,Nat.mod_one]
  | succ h ih=>
    obtain ⟨J,T,js,L,In,P,decode⟩:=ih
    obtain ⟨j,_,S,early,anti⟩:=first_anti_clock h
    have order:=anti_beyond P.1 anti
    have period:∀i≤j,∀t≥max T S,D i (t+2^(h+1))=D i t:=by
      intro i hi t ht
      rw [Nat.pow_succ,show t+2^h*2=(t+2^h)+2^h by omega]
      by_cases E:i=j
      · subst i
        have st:S≤t:=Nat.le_trans (Nat.le_max_right T S) ht
        have st2:S≤t+2^h:=Nat.le_trans st (Nat.le_add_right _ _)
        rw [anti (t+2^h) st2,anti t st]
        simp
      · have st:S≤t:=Nat.le_trans (Nat.le_max_right T S) ht
        have st2:S≤t+2^h:=Nat.le_trans st (Nat.le_add_right _ _)
        rw [early i (by omega) (t+2^h) st2,early i (by omega) t st]
    have inside:∀i∈j::js,i≤j:=by
      intro i hi
      rcases List.mem_cons.mp hi with rfl|H
      · omega
      · have:=In i H
        omega
    have sparse:∀a b,max T S≤a→max T S≤b→
        ((∀i∈j::js,probe a i=probe b i)↔a%2^(h+1)=b%2^(h+1)):=by
      intro a b ha hb
      constructor
      · intro E
        have M: a%2^h=b%2^h:=(decode a b (by omega) (by omega)).mp
          (fun i hi=>E i (List.mem_cons_of_mem _ hi))
        rw [Nat.pow_succ]
        exact mod_double_of_probe anti (by omega) (by omega) M
          (E j (by simp))
      · intro M i hi
        exact same_probe_of_period period ha hb M i (inside i hi)
    refine ⟨j,max T S,j::js,by simp [L],inside,⟨period,?_⟩,sparse⟩
    intro a b ha hb
    constructor
    · intro eq
      exact (sparse a b ha hb).mp (fun i hi=>eq i (inside i hi))
    · exact same_probe_of_period period ha hb

/-- The selected depth j is read solely from support 2a or 2a−1,
depending on its parity. -/
theorem probe_support (a j:Nat) (ha:1≤a):
    probe a j=eval (support (2*a-j%2)) (a+j/2):=by
  rw [eval_support_R]
  unfold probe D R
  congr 1
  omega

def entryCoeff (a eps r:Nat):Bool:=
  eval (highBand r (support (2*a-eps))) a

theorem entryCoeff_exact (a eps r:Nat):
    entryCoeff a eps r=difs r (R (2*a-eps)) a:=by
  unfold entryCoeff
  rw [←difs_eval_highBand,show eval (support (2*a-eps))=R (2*a-eps) from
    funext (eval_support_R _)]

theorem entry_read (a eps r:Nat) (ha:1≤a) (he:eps≤1):
    R (2*a-eps) (a+r)=probe a (2*r+eps):=by
  unfold R probe D
  have E:(2*r+eps)/2=r:=by omega
  rw [E]
  congr 1
  omega

/-! First on-entry Newton difference for arbitrary odd multiples of
the failed dyadic clock, not only a single power-of-two shift. -/

private theorem difs_agree {f g:Nat→Bool} (r t:Nat)
    (E:∀s,t≤s→s≤t+r→f s=g s):difs r f t=difs r g t:=by
  induction r generalizing t with
  | zero=>exact E t (by omega) (by omega)
  | succ r ih=>
    change (difs r f (t+1) ^^ difs r f t)=(difs r g (t+1) ^^ difs r g t)
    rw [ih (t+1) (fun s lo hi=>E s (by omega) (by omega)),
        ih t (fun s lo hi=>E s lo (by omega))]

private theorem difs_last {f g:Nat→Bool} (r t:Nat)
    (E:∀s,t≤s→s<t+r→f s=g s):
    (difs r f t ^^ difs r g t)=(f (t+r) ^^ g (t+r)):=by
  induction r generalizing t with
  | zero=>simp only [difs,Nat.add_zero]
  | succ r ih=>
    have H:=difs_agree (f:=f) (g:=g) r t (fun s lo hi=>E s lo (by omega))
    have L:=ih (t+1) (fun s lo hi=>E s (by omega) (by omega))
    change ((difs r f (t+1) ^^ difs r f t) ^^
      (difs r g (t+1) ^^ difs r g t))=_
    rw [H,show t+(r+1)=t+1+r by omega,←L]
    cases difs r f (t+1) <;> cases difs r g (t+1) <;> cases difs r g t <;> rfl

private theorem entryCoeff_shift (a eps r:Nat):
    entryCoeff a eps r=difs r (fun s=>R (2*a-eps) (a+s)) 0:=by
  rw [entryCoeff_exact]
  have E:(fun s=>R (2*a-eps) (a+s))=(fun s=>R (2*a-eps) (s+a)):=by
    funext s; rw [Nat.add_comm]
  rw [E,Rule30DifferenceOrder.difs_shift]; simp only [Nat.zero_add]

theorem first_entry_difference {h j T a q:Nat}
    (early:∀i<j,∀t≥T,D i (t+2^h)=D i t)
    (anti:∀t≥T,D j (t+2^h)= !D j t)
    (ha:T≤a) (a1:1≤a) :
    let b:=a+2^h*(2*q+1)
    (∀eps≤1,∀r,2*r+eps<j→entryCoeff a eps r=entryCoeff b eps r) ∧
    (entryCoeff a (j%2) (j/2) ^^ entryCoeff b (j%2) (j/2))=true:=by
  dsimp only
  let b:=a+2^h*(2*q+1)
  have b1:1≤b:=by dsimp [b]; exact Nat.le_trans a1 (Nat.le_add_right _ _)
  have read (eps s:Nat) (he:eps≤1) (hs:2*s+eps<j):
      R (2*a-eps) (a+s)=R (2*b-eps) (b+s):=by
    rw [entry_read a eps s a1 he, entry_read b eps s b1 he]
    unfold probe b
    rw [show a+2^h*(2*q+1)+(2*s+eps)/2=a+(2*s+eps)/2+2^h*(2*q+1) by omega]
    rw [per_mul (early _ hs) _ _ (by omega)]
  constructor
  · intro eps he r hr
    rw [entryCoeff_shift,entryCoeff_shift]
    apply difs_agree r 0
    intro s lo hi
    exact read eps s he (by omega)
  · rw [entryCoeff_shift,entryCoeff_shift,difs_last (j/2) 0
        (fun s lo hi=>read (j%2) s (by omega) (by omega))]
    simp only [Nat.zero_add]
    rw [entry_read a (j%2) (j/2) a1 (by omega),
        entry_read b (j%2) (j/2) b1 (by omega)]
    have J:2*(j/2)+j%2=j:=by omega
    rw [J]
    unfold probe b
    rw [show a+2^h*(2*q+1)+j/2=a+j/2+2^h*(2*q+1) by omega,
      anti_mul anti _ _ (by omega)]
    have odd:(2*q+1)%2=1:=by omega
    simp only [odd,Nat.reduceEqDiff,ite_false]
    cases D j (a+j/2) <;> rfl

theorem singleton_first_entry_difference (h:Nat):
    ∃j≤2^(2*2^h),∃T,∀a≥T,∀q,
      let b:=a+2^h*(2*q+1)
      (∀eps≤1,∀r,2*r+eps<j→entryCoeff a eps r=entryCoeff b eps r) ∧
      (entryCoeff a (j%2) (j/2) ^^ entryCoeff b (j%2) (j/2))=true:=by
  obtain ⟨j,J,T,E,A⟩:=first_anti_clock h
  exact ⟨j,J,max T 1,fun a ha q=>first_entry_difference E A (by omega) (by omega)⟩

private theorem difs_prefix_iff {f g:Nat→Bool} (r:Nat):
    (∀s≤r,difs s f 0=difs s g 0)↔∀s≤r,f s=g s:=by
  constructor
  · intro E s hs
    induction s using Nat.strongRecOn with
    | ind s ih=>
      have L:=difs_last (f:=f) (g:=g) s 0
        (fun v _ hv=>ih v (by omega) (by omega))
      rw [E s hs] at L
      simp only [Nat.zero_add] at L
      cases X:f s <;> cases Y:g s <;> cases Z:difs s g 0 <;>
        simp_all
  · intro E s hs
    exact difs_agree s 0 (fun v _ hv=>E v (by omega))

theorem coeff_prefix_iff_probe_prefix (J a b:Nat) (a1:1≤a) (b1:1≤b):
    (∀eps≤1,∀r,2*r+eps≤J→entryCoeff a eps r=entryCoeff b eps r)
      ↔ (∀j≤J,probe a j=probe b j):=by
  constructor
  · intro C j hj
    let eps:=j%2
    let r:=j/2
    have H:2*r+eps=j:=by dsimp [eps,r]; omega
    have he:eps≤1:=by dsimp [eps]; omega
    have E:∀s≤r,difs s (fun v=>R (2*a-eps) (a+v)) 0=
        difs s (fun v=>R (2*b-eps) (b+v)) 0:=by
      intro s hs
      rw [←entryCoeff_shift,←entryCoeff_shift]
      exact C eps he s (by omega)
    have F: R (2*a-eps) (a+r)=R (2*b-eps) (b+r):=
      (difs_prefix_iff r).mp E r (by omega)
    rw [entry_read a eps r a1 he,entry_read b eps r b1 he,H] at F
    exact F
  · intro P eps he r hr
    rw [entryCoeff_shift,entryCoeff_shift]
    exact (difs_prefix_iff r).mpr (fun s hs=>by
      rw [entry_read a eps s a1 he,entry_read b eps s b1 he]
      exact P _ (by omega)) r (by omega)

theorem phase_register (h:Nat):∃J T,PhaseRegister h J T:=by
  obtain ⟨J,T,js,L,I,P,E⟩:=sparse_phase_register h
  exact ⟨J,T,P⟩

/-- The two entry-shifted support headers distinguish exactly the
age residues, for every dyadic clock. This is an iff, not a mere
necessary period bound. -/
theorem two_support_phase_register (h:Nat):
    ∃J T,∀a b,T≤a→T≤b→
      ((∀eps≤1,∀r,2*r+eps≤J→entryCoeff a eps r=entryCoeff b eps r)
       ↔a%2^h=b%2^h):=by
  obtain ⟨J,T,P,E⟩:=phase_register h
  refine ⟨J,max T 1,fun a b ha hb=>?_⟩
  rw [coeff_prefix_iff_probe_prefix J a b (by omega) (by omega)]
  exact E a b (by omega) (by omega)

/-- In particular, bounded positive return gaps cannot recur to the
same exact header before a full dyadic clock has elapsed. -/
theorem no_short_return_header_repeat (h:Nat):
    ∃J T,∀a b,T≤a→a<b→b<a+2^h→
      ∃eps≤1,∃r,2*r+eps≤J∧entryCoeff a eps r≠entryCoeff b eps r:=by
  obtain ⟨J,T,E⟩:=two_support_phase_register h
  refine ⟨J,T,fun a b ha ab short=>?_⟩
  apply Classical.byContradiction
  intro N
  have same:∀eps≤1,∀r,2*r+eps≤J→entryCoeff a eps r=entryCoeff b eps r:=by
    intro eps he r hr
    exact Classical.byContradiction fun H=>N ⟨eps,he,r,hr,H⟩
  have M: a%2^h=b%2^h:=(E a b ha (by omega)).mp same
  obtain ⟨q,Q⟩:=add_mul_of_mod (by omega : a≤b) M
  cases q with
  | zero=>simp at Q;omega
  | succ q=>
    rw [Nat.mul_succ] at Q
    omega

/-- The first new relative coefficient for the 6/10 returns is rank
four in the even diagonal. The 4/8 returns preserve the entire
rank-four header on that diagonal. -/
theorem gap_four_rank (a g:Nat) (ha:4≤a)
    (G:g=4∨g=6∨g=8∨g=10):
    (∀eps≤1,∀r,2*r+eps<8→entryCoeff a eps r=entryCoeff (a+g) eps r) ∧
    (entryCoeff a 0 4 ^^ entryCoeff (a+g) 0 4)=decide (g=6∨g=10):=by
  obtain ⟨E,A⟩:=Rule30DyadicBandCrossing.explicit_period_two_clock
  have preserve:∀k,∀eps≤1,∀r,2*r+eps<8→
      entryCoeff a eps r=entryCoeff (a+2*k) eps r:=by
    intro k eps he r hr
    rw [entryCoeff_shift,entryCoeff_shift]
    apply difs_agree r 0
    intro s lo hi
    rw [entry_read a eps s (by omega) he,entry_read (a+2*k) eps s (by omega) he]
    unfold probe
    rw [show a+2*k+(2*s+eps)/2=a+(2*s+eps)/2+2*k by omega,
      per_mul (E (2*s+eps) (by omega)) _ _ (by omega)]
  have antiEven:∀k,entryCoeff a 0 4=entryCoeff (a+4*k) 0 4:=by
    intro k
    rw [entryCoeff_shift,entryCoeff_shift]
    apply difs_agree 4 0
    intro s lo hi
    rw [entry_read a 0 s (by omega) (by omega),entry_read (a+4*k) 0 s (by omega) (by omega)]
    unfold probe
    have period:∀t≥4,D (2*s+0) (t+4)=D (2*s+0) t:=by
      intro t ht
      rcases (by omega : 2*s+0<8∨2*s+0=8) with h|h
      · rw [show t+4=(t+2)+2 by omega,E _ h _ (by omega),E _ h _ ht]
      · rw [h,show t+4=(t+2)+2 by omega,A _ (by omega),A _ ht]
        simp
    rw [show a+4*k+(2*s+0)/2=a+(2*s+0)/2+4*k by omega,
      per_mul period _ _ (by omega)]
  have oddk (q:Nat):
      (entryCoeff a 0 4 ^^ entryCoeff (a+2*(2*q+1)) 0 4)=true:=by
    simpa using (first_entry_difference (h:=1) (j:=8) (T:=4) E A ha (by omega) (q:=q)).2
  constructor
  · intro eps he r hr
    obtain ⟨k,K⟩:∃k,g=2*k:=⟨g/2,by rcases G with h|h|h|h <;> omega⟩
    rw [K]; exact preserve k eps he r hr
  · rcases G with rfl|rfl|rfl|rfl
    · have H:=antiEven 1
      rw [show 4*1=4 by decide] at H
      rw [←H]
      cases entryCoeff a 0 4 <;> rfl
    · exact oddk 1
    · have H:=antiEven 2
      rw [show 4*2=8 by decide] at H
      rw [←H]
      cases entryCoeff a 0 4 <;> rfl
    · exact oddk 2

/-- Only three selected readings of each adjacent support pair are
enough to distinguish all four possible outgoing gap lengths. -/
theorem sparse_gap_decoder:
    ∃ (T:Nat) (js:List Nat),js.length=3 ∧ ∀a g d,T≤a→
      (g=4∨g=6∨g=8∨g=10)→(d=4∨d=6∨d=8∨d=10)→
        ((∀j∈js,
          eval (support (2*(a+g)-j%2)) (a+g+j/2)=
          eval (support (2*(a+d)-j%2)) (a+d+j/2))↔g=d):=by
  obtain ⟨J,T,js,L,I,P,E⟩:=sparse_phase_register 3
  refine ⟨max T 1,js,L,?_⟩
  intro a g d ha G D
  constructor
  · intro H
    have eq:∀i∈js,probe (a+g) i=probe (a+d) i:=by
      intro i hi
      rw [probe_support _ _ (by omega),probe_support _ _ (by omega)]
      exact H i hi
    have M: (a+g)%2^3=(a+d)%2^3:=(E _ _ (by omega) (by omega)).mp eq
    change (a+g)%8=(a+d)%8 at M
    rcases G with rfl|rfl|rfl|rfl <;> rcases D with rfl|rfl|rfl|rfl <;> omega
  · intro H
    subst d
    intro i hi
    rfl

private theorem bounded_gaps_sum (v:Nat→Nat) (G:Nat)
    (step:∀n,v n<v (n+1)∧v (n+1)≤v n+G) (n k:Nat):
    v (n+k)≤v n+G*k ∧ (0<k→v n<v (n+k)):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have H:=step (n+k)
    rw [Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    constructor
    · have A:v (n+k+1)≤v n+G*k+G:=by omega
      exact A
    · intro _
      by_cases Z:k=0
      · subst k
        simpa using H.1
      · have:=ih.2 (by omega)
        omega

/-- Every block of returns whose total width is less than the chosen
clock has pairwise distinct normalized support headers. In
particular, under gaps at most 10, any floor((2^h−1)/10)+1
consecutive returns have distinct headers. -/
theorem bounded_return_block_separation (h G:Nat):
    ∃J T,∀v:Nat→Nat,
      (∀n,T≤v n)→(∀n,v n<v (n+1)∧v (n+1)≤v n+G)→
      ∀n k,0<k→G*k<2^h→
      ∃eps≤1,∃r,2*r+eps≤J∧entryCoeff (v n) eps r≠entryCoeff (v (n+k)) eps r:=by
  obtain ⟨J,T,E⟩:=no_short_return_header_repeat h
  refine ⟨J,T,fun v late step n k pos width=>?_⟩
  have H:=bounded_gaps_sum v G step n k
  exact E _ _ (late n) (H.2 pos) (by omega)

open Rule30Jen (cell)
open Rule30MarkerDecoder (marker)
open Rule30MarkerNewtonBridge (Kick)
open Rule30AllReturnMarkerBridge (GapFacts)

/-- Actual GE2 return chains under the alternating-centre hypothesis
inherit the separation; not an assumption about a free symbolic word. -/
theorem genuine_gap_chain_headers (h:Nat):
    ∃J T0,∀T (_alt:∀s≥T,cell (s+1) 0= !cell s 0),
      ∀u,T≤u→marker u=true→∀v:Nat→Nat,
      (∀n,max T0 u≤v n)→
      (∀n,Kick (v n))→
      (∀n,Rule30AllReturnMarkerBridge.Gap (v n) (v (n+1)-v n))→
      ∀n k,0<k→10*k<2^h→
        ∃eps≤1,∃r,2*r+eps≤J∧entryCoeff (v n) eps r≠entryCoeff (v (n+k)) eps r:=by
  obtain ⟨J,T0,E⟩:=bounded_return_block_separation h 10
  refine ⟨J,T0,fun T alt u hu U v late K gaps=>?_⟩
  apply E v (fun n=>by have:=late n;omega)
  intro n
  have H:=Rule30AllReturnMarkerBridge.all_gap_facts hu alt U
    (by have:=late n;omega) (gaps n)
  have pos:=H.1.2.2.1
  have types:=H.2.1
  rcases types with h|h|h|h <;> omega

/-! Raw ranks and entry-shifted ranks are different. The first raw
difference may be produced by time translation before the genuine
western clock changes. -/
open Rule30DyadicBandCrossing (memberBit memberBit_difs dyadic_translate_coeff)
open Rule30MahlerLucasEastAlgebra (support_lower singleton_exact_minimum)

def rawEntry (a eps r:Nat):Bool:=memberBit (2*a-eps) (a+r)

private theorem origin_min_rank {a eps b:Nat} (he:eps≤1)
    (M:b∈support (2*a-eps)):a≤b:=by
  have H:=support_lower Rule30Realization.seed 0 0
    (fun p hp=>by simp [Rule30Realization.seed,show p≠0 by omega]) (2*a-eps) b M
  omega

private theorem early_raw_zero {a eps r:Nat} (he:eps≤1) (hr:r<a):
    memberBit (2*a-eps) r=false:=by
  unfold memberBit
  apply decide_eq_false
  intro M
  exact Nat.not_lt_of_ge (origin_min_rank he M) hr

private theorem raw_first_even (a:Nat):rawEntry a 0 0=true:=by
  unfold rawEntry memberBit
  simp only [Nat.sub_zero,Nat.add_zero]
  apply decide_eq_true
  exact (singleton_exact_minimum a).1

private theorem aligned_translate_before {h j T a eps r:Nat}
    (early:∀i<j,∀t≥T,D i (t+2^h)=D i t)
    (ha:T≤a) (a1:1≤a) (he:eps≤1) (hr:2*r+eps<j):
    let H:=2^h
    (memberBit (2*a-eps+2*H) (a+r) ^^
       memberBit (2*a-eps+2*H) (a+r+H) ^^ memberBit (2*a-eps) (a+r))=false:=by
  dsimp only
  let k:=2*a-eps
  let H:=2^h
  have E:∀v≤a+r,R (k+2*H) (v+H)=R k v:=by
    intro v hv
    by_cases out: v<a
    · unfold R k
      rw [Rule30Jen.cell_eq_false_of_lt _ _ (by omega),Rule30Jen.cell_eq_false_of_lt _ _ (by omega)]
    · let i:=2*v-k
      have hi:i<j:=by dsimp [i,k];omega
      have A:R k v=D i v:=by unfold R D i k;congr 1;omega
      have B:R (k+2*H) (v+H)=D i (v+H):=by unfold R D i k;congr 1;omega
      rw [A,B,early i hi v (by omega)]
  have C:=difs_agree (f:=fun v=>R (k+2*H) (v+H)) (g:=R k) (a+r) 0
    (fun v _ hv=>E v (by omega))
  change difs (a+r) (fun v=>R (k+2*2^h) (v+2^h)) 0=difs (a+r) (R k) 0 at C
  rw [dyadic_translate_coeff,←memberBit_difs] at C
  change (memberBit (2*a-eps+2*2^h) (a+r) ^^
       memberBit (2*a-eps+2*2^h) (a+r+2^h) ^^ memberBit (2*a-eps) (a+r))=false
  change (memberBit (k+2*2^h) (a+r) ^^
       memberBit (k+2*2^h) (a+r+2^h) ^^ memberBit k (a+r))=false
  rw [C]
  cases memberBit k (a+r) <;> rfl

/-- If the first change of the western clock is later than depth
2H, the unshifted, origin-normalized raw support headers already
change at relative rank H. This is caused by time translation,
not by the first real west-clock mismatch. -/
theorem raw_translation_before_clock {h j T a:Nat}
    (early:∀i<j,∀t≥T,D i (t+2^h)=D i t)
    (ha:T≤a) (a1:1≤a) (slow:2*2^h<j):
    (∀eps≤1,∀r<2^h,rawEntry a eps r=rawEntry (a+2^h) eps r) ∧
    (rawEntry a 0 (2^h) ^^ rawEntry (a+2^h) 0 (2^h))=true:=by
  let H:=2^h
  have Hpos:0<H:=Nat.two_pow_pos h
  have index (eps:Nat) (he:eps≤1):2*(a+H)-eps=2*a-eps+2*H:=by omega
  constructor
  · intro eps he r hr
    have C:=aligned_translate_before (h:=h) (j:=j) (T:=T) (a:=a) (eps:=eps)
      (r:=r) early ha a1 he (by omega)
    dsimp only at C
    change 2*H<j at slow
    change r<H at hr
    have Z:=early_raw_zero (a:=a+H) (eps:=eps) (r:=a+r) he (by omega)
    rw [index eps he] at Z
    change (memberBit (2*a-eps+2*H) (a+r) ^^
       memberBit (2*a-eps+2*H) (a+r+H) ^^ memberBit (2*a-eps) (a+r))=false at C
    rw [Z] at C
    unfold rawEntry
    rw [index eps he,show a+H+r=a+r+H by omega]
    revert C
    cases memberBit (2*a-eps+2*H) (a+r+H) <;> cases memberBit (2*a-eps) (a+r) <;> decide
  · have C:=aligned_translate_before (h:=h) (j:=j) (T:=T) (a:=a) (eps:=0)
      (r:=H) early ha a1 (by decide) (by omega)
    dsimp only at C
    have one:=raw_first_even (a+H)
    unfold rawEntry at one
    rw [Nat.add_zero,index 0 (by decide)] at one
    change (memberBit (2*a-0+2*H) (a+H) ^^
      memberBit (2*a-0+2*H) (a+H+H) ^^ memberBit (2*a-0) (a+H))=false at C
    rw [one] at C
    unfold rawEntry
    rw [index 0 (by decide)]
    change (memberBit (2*a-0) (a+H) ^^ memberBit (2*a-0+2*H) (a+H+H))=true
    revert C
    cases memberBit (2*a-0) (a+H) <;> cases memberBit (2*a-0+2*H) (a+H+H) <;> decide

/-- For 6 or 10 ticks the raw support pair changes at offset two,
whereas its entry-shifted Newton pair changes only at offset four.
No genuine early west-clock difference is encoded by that raw
offset-two mismatch. -/
theorem raw_rank_two_step (a:Nat) (ha:4≤a):
    (∀eps≤1,∀r<2,rawEntry a eps r=rawEntry (a+2) eps r) ∧
      (rawEntry a 0 2 ^^ rawEntry (a+2) 0 2)=true:=by
  exact raw_translation_before_clock (h:=1) (j:=8) (T:=4)
    Rule30DyadicBandCrossing.explicit_period_two_clock.1 ha (by omega) (by decide)

theorem raw_rank_two_multiples (a k:Nat) (ha:4≤a):
    (∀eps≤1,∀r<2,rawEntry a eps r=rawEntry (a+2*k) eps r) ∧
      rawEntry (a+2*k) 0 2=(if k%2=0 then rawEntry a 0 2 else !rawEntry a 0 2):=by
  have f:∀t≥4,rawEntry (t+2) 0 2= !rawEntry t 0 2:=by
    intro t ht
    have C:=(raw_rank_two_step t ht).2
    revert C
    cases rawEntry t 0 2 <;> cases rawEntry (t+2) 0 2 <;> decide
  constructor
  · intro eps he r hr
    have p:∀t≥4,rawEntry (t+2) eps r=rawEntry t eps r:=fun t ht=>
      ((raw_rank_two_step t ht).1 eps he r hr).symm
    exact (per_mul (f:=fun t=>rawEntry t eps r) (H:=2) p a k ha).symm
  · exact anti_mul (f:=fun t=>rawEntry t 0 2) (H:=2) f a k ha

/-- The entry-shifted rank r uses only original coefficients
between the cone entry a and a+r. No later ranks are needed. -/
def sourceBand (a r:Nat) (xs:List Nat):List Nat:=
  xs.filter (fun b=>decide (a≤b∧b≤a+r))

private theorem eval_source_band (a r:Nat) (xs:List Nat)
    (lo:∀b∈xs,a≤b):
    eval (highBand r xs) a=eval (highBand r (sourceBand a r xs)) a:=by
  induction xs with
  | nil=>rfl
  | cons b xs ih=>
    have L:=lo b (by simp)
    have E:=ih (fun c C=>lo c (List.mem_cons_of_mem _ C))
    by_cases U:b≤a+r
    · by_cases R:r≤b
      · simp [sourceBand,highBand,L,U,R,eval] at E ⊢
        exact E
      · simp [sourceBand,highBand,L,U,R] at E ⊢
        exact E
    · have R:r≤b:=by omega
      have Z:Rule30MahlerLucasEastAlgebra.binom2 a (b-r)=false:=
        Rule30MahlerLucasEastAlgebra.degree_outside (by omega)
      simp [sourceBand,highBand,L,U,R,eval,Z] at E ⊢
      exact E

theorem entryCoeff_source_band (a eps r:Nat) (he:eps≤1):
    entryCoeff a eps r=
      eval (highBand r (sourceBand a r (support (2*a-eps)))) a:=by
  unfold entryCoeff
  exact eval_source_band a r _ (fun b M=>origin_min_rank he M)

end Ruliology.CellularAutomata.Rule30TwoSupportPhaseRegister
