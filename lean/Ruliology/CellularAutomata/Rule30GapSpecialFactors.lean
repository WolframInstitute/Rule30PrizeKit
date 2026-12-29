module

public import Ruliology.CellularAutomata.Rule30ZeroWallDiagonals

/-!
Contributed by Tigran Nersissian with ChatGPT (OpenAI), as part of the
consolidated Rule 30 support-set and singleton research. Earlier results
and source credits are identified in the module and accompanying PR.
These are partial results, not a resolution of the prize problems.
-/

@[expose] public section
/-! A purely symbolic restriction on pure 3/5 returns: a gap decision
word with at most one right-special factor for all sufficiently large lengths cannot be
the gate of a nonzero finitely supported constrained zero-wall row.
The expansion 0 ↦ 100, 1 ↦ 10000 preserves uniqueness of right-special
factors after an explicit symbolic threshold. In particular any finite
constrained origin requires unbounded additive complexity excess in the
return decision word itself. -/

namespace Ruliology.CellularAutomata.Rule30GapSpecialFactors
open Rule30ZeroBoundary Rule30ZeroWallDiagonals

def gap (b:Bool):Nat := if b then 5 else 3
def clock (g:Nat→Bool): Nat→Nat
  | 0 => 0
  | n+1 => clock g n + gap (g n)

theorem gap_cases (b:Bool) : gap b=3 ∨ gap b=5 := by cases b <;> decide
theorem clock_step (g:Nat→Bool) (i:Nat) : clock g (i+1)=clock g i+gap (g i) := rfl
theorem clock_mono (g:Nat→Bool) {i j:Nat} (h:i≤j) : clock g i≤clock g j := by
  induction j with
  | zero =>
    have E:i=0 := by omega
    subst i; exact Nat.le_refl _
  | succ j ih =>
    by_cases E:i=j+1
    · subst i; exact Nat.le_refl _
    · have h' := ih (by omega)
      rw [clock_step]; omega
theorem clock_strict (g:Nat→Bool) {i j:Nat} (h:i<j) : clock g i<clock g j := by
  have E := clock_mono g (show i+1≤j by omega)
  rw [clock_step] at E
  rcases gap_cases (g i) with h|h <;> omega
theorem clock_inj (g:Nat→Bool) {i j:Nat} (h:clock g i=clock g j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|e|r
  · have := clock_strict g l; omega
  · exact e
  · have := clock_strict g r; omega

def PulseWord (g G:Nat→Bool):Prop := ∀ t, G t=true ↔ ∃ i,clock g i=t

theorem pulse_at {g G:Nat→Bool} (P:PulseWord g G) (i:Nat) : G (clock g i)=true :=
  (P _).2 ⟨i,rfl⟩

theorem pulse_between {g G:Nat→Bool} (P:PulseWord g G) (i t:Nat)
    (lo:clock g i<t) (hi:t<clock g (i+1)) : G t=false := by
  cases h:G t with
  | false=>rfl
  | true=>
    obtain ⟨j,hj⟩:=(P t).1 h
    by_cases E:j≤i
    · have := clock_mono g E; omega
    · have := clock_mono g (show i+1≤j by omega); omega

theorem prev_pulse {g G:Nat→Bool} (P:PulseWord g G) {i:Nat} (hi:0<i) :
    G (clock g i-gap (g (i-1)))=true := by
  rw [show i=(i-1)+1 by omega,clock_step]
  simp only [Nat.add_sub_cancel]
  exact pulse_at P _

theorem prev_white {g G:Nat→Bool} (P:PulseWord g G) {i r:Nat} (hi:0<i)
    (hr:0<r) (hgap:r<gap (g (i-1))) :
    G (clock g i-r)=false := by
  apply pulse_between P (i-1)
  · have E:clock g i=clock g (i-1)+gap (g (i-1)) := by
      exact (congrArg (clock g) (show i=(i-1)+1 by omega)).trans (clock_step g (i-1))
    omega
  · have E:clock g i=clock g (i-1)+gap (g (i-1)) := by
      exact (congrArg (clock g) (show i=(i-1)+1 by omega)).trans (clock_step g (i-1))
    have K:=show clock g (i-1+1)=clock g i by congr 1; omega
    rw [K]; omega

/-- At most one right-special decision factor at each length >= K, written
backwards from its differing continuation. No eventual periodicity or
density hypothesis is used. -/
def UniquePastFrom (g:Nat→Bool) (K:Nat):Prop :=
  ∀ k a b c d:Nat, K≤k → k≤a → k≤b → k≤c → k≤d →
  (∀ l, 0<l→l≤k→g (a-l)=g (b-l)) →
  (∀ l, 0<l→l≤k→g (c-l)=g (d-l)) →
  g a≠g b → g c≠g d →
  ∀ l,0<l→l≤k→g (a-l)=g (c-l)

def UniquePast (g:Nat→Bool):Prop := UniquePastFrom g 0

private theorem before_three {g G:Nat→Bool} (P:PulseWord g G) (i r:Nat)
    (hr:0<r) (h3:r<3) (hbound:r≤clock g i) : G (clock g i-r)=false := by
  have hi:0<i := by
    apply Classical.byContradiction
    intro hn
    have H:i=0:=by omega
    subst i; change r≤0 at hbound; omega
  exact prev_white P hi hr (by rcases gap_cases (g (i-1)) with h|h <;> omega)

/-- Compare two right-special observations, walking backwards over whole
gaps of equal length. The only test at a split is the position three
ticks before the current pulse. -/
theorem walk {g G:Nat→Bool} {K:Nat} (P:PulseWord g G) (U:UniquePastFrom g K) :
    ∀ r k a b c d:Nat, K≤k → k≤a → k≤b → k≤c → k≤d →
    (∀ l,0<l→l≤k→g (a-l)=g (b-l)) →
    (∀ l,0<l→l≤k→g (c-l)=g (d-l)) →
    g a≠g b → g c≠g d →
    r≤clock g (a-k) → r≤clock g (b-k) →
    r≤clock g (c-k) → r≤clock g (d-k) →
    (∀ s≤r,G (clock g (a-k)-s)=G (clock g (b-k)-s)) →
    (∀ s≤r,G (clock g (c-k)-s)=G (clock g (d-k)-s)) →
    G (clock g (a-k)-r)=G (clock g (c-k)-r) := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro k a b c d Kk ak bk ck dk ab cd eab ecd ra rb rc rd Wab Wcd
    by_cases Z:r=0
    · subst r; simp only [Nat.sub_zero,pulse_at P]
    by_cases S:r<3
    · rw [before_three P _ _ (by omega) S ra,before_three P _ _ (by omega) S rc]
    have pos (i:Nat) (h:r≤clock g i):0<i := by
      apply Classical.byContradiction
      intro n
      have E:i=0:=by omega
      subst i; change r≤0 at h; omega
    have pa:=pos _ ra; have pb:=pos _ rb; have pc:=pos _ rc; have pd:=pos _ rd
    have bit (i:Nat) (hi:0<i) : G (clock g i-3)= !g (i-1) := by
      cases h:g (i-1) with
      | false =>
        have E:gap (g (i-1))=3:=by rw [h];rfl
        simpa [gap,h] using prev_pulse P hi
      | true =>
        have E:gap (g (i-1))=5:=by rw [h];rfl
        rw [prev_white P hi (by omega) (by omega)]
        rfl
    have eq1:=Wab 3 (by omega)
    have eq2:=Wcd 3 (by omega)
    rw [bit _ pa,bit _ pb] at eq1
    rw [bit _ pc,bit _ pd] at eq2
    have extab : ∀ l,0<l→l≤k+1→g (a-l)=g (b-l) := by
      intro l hp hl
      by_cases E:l≤k
      · exact ab l hp E
      · have :l=k+1:=by omega
        subst l
        rw [show a-(k+1)=a-k-1 by omega,show b-(k+1)=b-k-1 by omega]
        simpa using congrArg Bool.not eq1
    have extcd : ∀ l,0<l→l≤k+1→g (c-l)=g (d-l) := by
      intro l hp hl
      by_cases E:l≤k
      · exact cd l hp E
      · have :l=k+1:=by omega
        subst l
        rw [show c-(k+1)=c-k-1 by omega,show d-(k+1)=d-k-1 by omega]
        simpa using congrArg Bool.not eq2
    have extac := U (k+1) a b c d (by omega) (by omega) (by omega) (by omega) (by omega)
      extab extcd eab ecd (k+1) (by omega) (by omega)
    let h:=gap (g (a-(k+1)))
    have step' (i:Nat) (hp:k<i):clock g (i-k)=clock g (i-(k+1))+gap (g (i-(k+1))) :=
      (congrArg (clock g) (show i-k=i-(k+1)+1 by omega)).trans (clock_step g _)
    have ha:clock g (a-k)=clock g (a-(k+1))+h := step' a (by omega)
    have hb:clock g (b-k)=clock g (b-(k+1))+h := by
      rw [step' b (by omega),←extab (k+1) (by omega) (by omega)]
    have hc:clock g (c-k)=clock g (c-(k+1))+h := by
      rw [step' c (by omega),←extac]
    have hd:clock g (d-k)=clock g (d-(k+1))+h := by
      rw [step' d (by omega),←extcd (k+1) (by omega) (by omega),←extac]
    have hh:0<h:=by dsimp [h]; rcases gap_cases (g (a-(k+1))) with H|H <;> omega
    by_cases L:r<h
    · have Lc:r<gap (g (c-k-1)) := by rw [show c-k-1=c-(k+1) by omega,←extac]; exact L
      have La:r<gap (g (a-k-1)) := by rw [show a-k-1=a-(k+1) by omega]; exact L
      rw [prev_white P pa (by omega) La,prev_white P pc (by omega) Lc]
    · have H := ih (r-h) (by omega) (k+1) a b c d (by omega) (by omega) (by omega) (by omega) (by omega)
          extab extcd eab ecd (by omega) (by omega) (by omega) (by omega)
          (fun s hs=>by
            have E:=Wab (s+h) (by omega)
            rw [ha,hb] at E
            simpa only [show clock g (a-(k+1))+h-(s+h)=clock g (a-(k+1))-s by omega,
              show clock g (b-(k+1))+h-(s+h)=clock g (b-(k+1))-s by omega] using E)
          (fun s hs=>by
            have E:=Wcd (s+h) (by omega)
            rw [hc,hd] at E
            simpa only [show clock g (c-(k+1))+h-(s+h)=clock g (c-(k+1))-s by omega,
              show clock g (d-(k+1))+h-(s+h)=clock g (d-(k+1))-s by omega] using E)
      rw [ha,hc,show clock g (a-(k+1))+h-r=clock g (a-(k+1))-(r-h) by omega,
        show clock g (c-(k+1))+h-r=clock g (c-(k+1))-(r-h) by omega]
      exact H

theorem pulse_plus_three {g G:Nat→Bool} (P:PulseWord g G) (a:Nat) :
    G (clock g a+3)= !g a := by
  cases h:g a with
  | false =>
    have E:clock g (a+1)=clock g a+3:=by rw [clock_step,h];rfl
    rw [←E,pulse_at P]
    rfl
  | true =>
    have E:clock g (a+1)=clock g a+5:=by rw [clock_step,h];rfl
    rw [pulse_between P a _ (by omega) (by omega)]
    rfl

theorem pulse_plus_five_of_long {g G:Nat→Bool} (P:PulseWord g G) (a:Nat) (h:g a=true) :
    G (clock g a+5)=true := by
  have E:clock g (a+1)=clock g a+5:=by rw [clock_step,h];rfl
  rw [←E,pulse_at P]

/-- Every length >= 5 right-special pulse factor ends two whites
after a pulse. Its two continuations correspond to opposite return gaps. -/
theorem split_indices {g G:Nat→Bool} (P:PulseWord g G)
    (i j n:Nat) (hn:5≤n)
    (eq:∀ r<n,G (i+r)=G (j+r)) (bi:G (i+n)=true) (bj:G (j+n)=false) :
    ∃ a b, clock g a=i+n-3 ∧ clock g b=j+n-3 ∧ g a=false ∧ g b=true := by
  obtain ⟨k,hk⟩:=(P _).1 bi
  have kp:0<k := by
    apply Classical.byContradiction
    intro N
    have E:k=0:=by omega
    subst k; change 0=i+n at hk;omega
  let a:=k-1
  have E:clock g (a+1)=i+n:=by rw [show a+1=k by dsimp [a];omega,hk]
  rw [clock_step] at E
  have short:g a=false := by
    cases C:g a with
    | false=>rfl
    | true=>
      have L:gap (g a)=5:=by rw [C];rfl
      have xa:clock g a=i+n-5:=by omega
      have pb:G (j+n-5)=true := by
        have h:=eq (n-5) (by omega)
        rw [show i+(n-5)=clock g a by omega, pulse_at P,
          show j+(n-5)=j+n-5 by omega] at h
        exact h.symm
      obtain ⟨b,hb⟩:=(P _).1 pb
      have wi:G (clock g a+3)=false:=by rw [pulse_plus_three P,C];rfl
      have wj:=eq (n-2) (by omega)
      rw [show i+(n-2)=clock g a+3 by omega,wi,
        show j+(n-2)=clock g b+3 by omega,pulse_plus_three P] at wj
      have long:g b=true:=by
        cases X:g b with
        | false=>rw [X] at wj;cases wj
        | true=>rfl
      have hi:=pulse_plus_five_of_long P b long
      rw [show clock g b+5=j+n by omega,bj] at hi
      contradiction
  have L:gap (g a)=3:=by rw [short];rfl
  have xa:clock g a=i+n-3:=by omega
  have pb:G (j+n-3)=true := by
    have h:=eq (n-3) (by omega)
    rw [show i+(n-3)=clock g a by omega,pulse_at P,
      show j+(n-3)=j+n-3 by omega] at h
    exact h.symm
  obtain ⟨b,hb⟩:=(P _).1 pb
  have E2:=pulse_plus_three P b
  rw [show clock g b+3=j+n by omega,bj] at E2
  have long:g b=true:=by
    cases X:g b with
    | false=>rw [X] at E2;cases E2
    | true=>rfl
  exact ⟨a,b,xa,hb,short,long⟩

def span (g:Nat→Bool) (a k:Nat):Nat := clock g a-clock g (a-k)

theorem clock_upper (g:Nat→Bool) : ∀ a,clock g a≤5*a
  | 0 => by change 0≤5*0;omega
  | a+1 => by
    rw [clock_step]
    have H:=clock_upper g a
    rcases gap_cases (g a) with e|e <;> omega

theorem span_step (g:Nat→Bool) (a k:Nat) (h:k<a) :
    span g a (k+1)=span g a k+gap (g (a-(k+1))) := by
  have E:clock g (a-k)=clock g (a-(k+1))+gap (g (a-(k+1))) :=
    (congrArg (clock g) (show a-k=a-(k+1)+1 by omega)).trans (clock_step g _)
  have H:=clock_mono g (show a-k≤a by omega)
  unfold span
  omega

theorem span_upper (g:Nat→Bool) (a:Nat) : ∀ k≤a,span g a k≤5*k := by
  intro k
  induction k with
  | zero=>intro _;simp [span]
  | succ k ih =>
    intro h
    rw [span_step g a k (by omega)]
    have H:=ih (by omega)
    rcases gap_cases (g (a-(k+1))) with e|e <;> omega

theorem span_equal_of_past (g:Nat→Bool) (a b k:Nat) (ha:k≤a) (hb:k≤b)
    (eq:∀ l,0<l→l≤k→g (a-l)=g (b-l)) : span g a k=span g b k := by
  induction k with
  | zero=>simp [span]
  | succ k ih=>
    rw [span_step g a k (by omega),span_step g b k (by omega),
      eq (k+1) (by omega) (by omega),ih (by omega) (by omega)
        (fun l h hl=>eq l h (by omega))]

private theorem prev_three_eq {g G:Nat→Bool} (P:PulseWord g G) (a:Nat) (ha:0<a):
    G (clock g a-3)= !g (a-1) := by
  cases h:g (a-1) with
  | false=>simpa [gap,h] using prev_pulse P ha
  | true=>
    have E:gap (g (a-1))=5:=by rw [h];rfl
    rw [prev_white P ha (by omega) (by omega)]
    rfl

/-- A common backward pulse window of length 5K determines the
last K gap decisions, even if they have no shared temporal phase. -/
theorem equal_past {g G:Nat→Bool} (P:PulseWord g G) (a b B K:Nat)
    (hB:5*K≤B) (ha:B≤clock g a) (hb:B≤clock g b)
    (eq:∀ s≤B,G (clock g a-s)=G (clock g b-s)) :
    K≤a ∧ K≤b ∧ (∀ l,0<l→l≤K→g (a-l)=g (b-l)) := by
  have ha':K≤a:=by have :=clock_upper g a;omega
  have hb':K≤b:=by have :=clock_upper g b;omega
  refine ⟨ha',hb',?_⟩
  have H:∀ k≤K,∀ l,0<l→l≤k→g (a-l)=g (b-l) := by
    intro k
    induction k with
    | zero=>intro _ l h hl;omega
    | succ k ih=>
      intro hk l hl hle
      by_cases E:l≤k
      · exact ih (by omega) l hl E
      · have hk1:l=k+1:=by omega
        subst l
        have S:=span_equal_of_past g a b k (by omega) (by omega) (ih (by omega))
        have U:=span_upper g a k (by omega)
        have Q:=eq (span g a k+3) (by omega)
        have AM:=clock_mono g (show a-k≤a by omega)
        have BM:=clock_mono g (show b-k≤b by omega)
        rw [show clock g a-(span g a k+3)=clock g (a-k)-3 by unfold span;omega,
            show clock g b-(span g a k+3)=clock g (b-k)-3 by rw [S];unfold span;omega,
            prev_three_eq P _ (by omega),prev_three_eq P _ (by omega)] at Q
        have V:=congrArg Bool.not Q
        simpa only [Bool.not_not,show a-k-1=a-(k+1) by omega,
          show b-k-1=b-(k+1) by omega] using V
  exact H K (by omega)

/-- A finite sequence of equal gaps gives exactly equal pulse words
between its first and last endpoints. -/
theorem equal_span_pulses {g G:Nat→Bool} (P:PulseWord g G)
    (a c k r:Nat) (ha:k≤a) (hc:k≤c)
    (eq:∀ l,0<l→l≤k→g (a-l)=g (c-l))
    (hr:r≤span g a k) : G (clock g a-r)=G (clock g c-r) := by
  have S:=span_equal_of_past g a c k ha hc eq
  have dir (a c:Nat) (ha:k≤a) (hc:k≤c)
      (eq:∀ l,0<l→l≤k→g (a-l)=g (c-l)) (hr:r≤span g a k)
      (hit:G (clock g a-r)=true) : G (clock g c-r)=true := by
    obtain ⟨i,hi⟩:=(P _).1 hit
    have ia:i≤a:=by
      apply Classical.byContradiction
      intro N
      have :=clock_strict g (show a<i by omega)
      omega
    have ai:a-k≤i:=by
      apply Classical.byContradiction
      intro N
      have V:=clock_strict g (show i<a-k by omega)
      have M:=clock_mono g (show a-k≤a by omega)
      unfold span at hr
      omega
    let l:=a-i
    have lk:l≤k:=by dsimp [l];omega
    have H:=span_equal_of_past g a c l (by omega) (by omega) (fun l hl hh=>eq l hl (by omega))
    have R:r=span g a l:=by
      unfold span
      rw [show a-l=i by dsimp [l];omega,hi]
      unfold span at hr
      omega
    rw [R,H]
    have :=clock_mono g (show c-l≤c by omega)
    have E:clock g c-span g c l=clock g (c-l):=by unfold span;omega
    rw [E,pulse_at P]
  cases x:G (clock g a-r) <;> cases y:G (clock g c-r)
  · rfl
  · have H:=dir c a hc ha (fun l hl hh=>(eq l hl hh).symm) (by omega) y
    rw [x] at H;contradiction
  · have H:=dir a c ha hc eq hr x
    rw [y] at H;contradiction
  · rfl

/-- Two arbitrary right-special pulse factors of the same length are
identical. This conclusion is independent of the number of returns. -/
theorem special_unique_expanded {g G:Nat→Bool} {K:Nat} (P:PulseWord g G) (U:UniquePastFrom g K)
    (i j u v n:Nat) (hn:5*K+5≤n)
    (eq1:∀ r<n,G (i+r)=G (j+r)) (eq2:∀ r<n,G (u+r)=G (v+r))
    (bi:G (i+n)=true) (bj:G (j+n)=false)
    (bu:G (u+n)=true) (bv:G (v+n)=false) :
    ∀ r<n,G (i+r)=G (u+r) := by
  obtain ⟨a,b,ha,hb,ga,gb⟩:=split_indices P i j n (by omega) eq1 bi bj
  obtain ⟨c,d,hc,hd,gc,gd⟩:=split_indices P u v n (by omega) eq2 bu bv
  have AB : ∀ s≤n-3,G (clock g a-s)=G (clock g b-s) := by
    intro s hs
    have E:=eq1 (n-3-s) (by omega)
    rw [ha,hb]
    simpa only [show i+(n-3-s)=i+n-3-s by omega,show j+(n-3-s)=j+n-3-s by omega] using E
  have CD : ∀ s≤n-3,G (clock g c-s)=G (clock g d-s) := by
    intro s hs
    have E:=eq2 (n-3-s) (by omega)
    rw [hc,hd]
    simpa only [show u+(n-3-s)=u+n-3-s by omega,show v+(n-3-s)=v+n-3-s by omega] using E
  obtain ⟨ak,bk,ab⟩:=equal_past P a b (n-3) K (by omega) (by omega) (by omega) AB
  obtain ⟨ck,dk,cd⟩:=equal_past P c d (n-3) K (by omega) (by omega) (by omega) CD
  have eab:g a≠g b:=by rw [ga,gb];decide
  have ecd:g c≠g d:=by rw [gc,gd];decide
  have ac:=U K a b c d (by omega) ak bk ck dk ab cd eab ecd
  let S:=span g a K
  have Sab:S=span g b K:=span_equal_of_past g a b K ak bk ab
  have Sac:S=span g c K:=span_equal_of_past g a c K ak ck ac
  have Scd:span g c K=span g d K:=span_equal_of_past g c d K ck dk cd
  have Sad:S=span g d K:=Sac.trans Scd
  have Aa:clock g a=clock g (a-K)+S:=by
    have M:=clock_mono g (show a-K≤a by omega)
    dsimp [S,span];omega
  have Ab:clock g b=clock g (b-K)+S:=by
    have M:=clock_mono g (show b-K≤b by omega)
    rw [Sab];unfold span;omega
  have Ac:clock g c=clock g (c-K)+S:=by
    have M:=clock_mono g (show c-K≤c by omega)
    rw [Sac];unfold span;omega
  have Ad:clock g d=clock g (d-K)+S:=by
    have M:=clock_mono g (show d-K≤d by omega)
    rw [Sad];unfold span;omega
  intro r hr
  by_cases L:r≤n-3
  · let τ:=n-3-r
    have τb:τ≤n-3:=by dsimp [τ];omega
    have F:G (clock g a-τ)=G (clock g c-τ) := by
      by_cases T:τ≤S
      · exact equal_span_pulses P a c K τ ak ck ac T
      · have F:=walk P U (τ-S) K a b c d (by omega) ak bk ck dk ab cd eab ecd
          (by omega) (by omega) (by omega) (by omega)
          (fun s hs=>by
            have E:=AB (s+S) (by omega)
            rw [Aa,Ab] at E
            simpa only [show clock g (a-K)+S-(s+S)=clock g (a-K)-s by omega,
              show clock g (b-K)+S-(s+S)=clock g (b-K)-s by omega] using E)
          (fun s hs=>by
            have E:=CD (s+S) (by omega)
            rw [Ac,Ad] at E
            simpa only [show clock g (c-K)+S-(s+S)=clock g (c-K)-s by omega,
              show clock g (d-K)+S-(s+S)=clock g (d-K)-s by omega] using E)
        rw [Aa,Ac,show clock g (a-K)+S-τ=clock g (a-K)-(τ-S) by omega,
          show clock g (c-K)+S-τ=clock g (c-K)-(τ-S) by omega]
        exact F
    rw [ha,hc] at F
    dsimp [τ] at F
    simpa only [show i+n-3-(n-3-r)=i+r by omega,
      show u+n-3-(n-3-r)=u+r by omega] using F
  · have H1:clock g a<i+r:=by omega
    have H2:i+r<clock g (a+1):=by rw [clock_step,ga];change _<clock g a+3;omega
    have H3:clock g c<u+r:=by omega
    have H4:u+r<clock g (c+1):=by rw [clock_step,gc];change _<clock g c+3;omega
    rw [pulse_between P a _ H1 H2,pulse_between P c _ H3 H4]

/-- This transfer uses no finite orbit check. A unique right-special
decision factor at every length >= K implies at most one right-special
factor of the complemented pulse word for every length >= 5K+5. -/
theorem special_count {g G:Nat→Bool} {K:Nat} (P:PulseWord g G) (U:UniquePastFrom g K)
    (n:Nat) (hn:5*K+5≤n) : rightSpecialCount (fun t=>!G t) n≤1 := by
  let f:=fun t=>!G t
  have uniq : ∀ c d, RightSpecial f n c → RightSpecial f n d → c=d := by
    intro c d h k
    obtain ⟨⟨i,hi,bi⟩,⟨j,hj,bj⟩⟩:=h
    obtain ⟨⟨u,hu,bu⟩,⟨v,hv,bv⟩⟩:=k
    have eq1:∀ r<n,G (i+r)=G (j+r) := by
      intro r hr
      have E:(!G (i+r))= (!G (j+r)):=(blk_eq_iff f i j n).1 (hi.trans hj.symm) r hr
      simpa using congrArg Bool.not E
    have eq2:∀ r<n,G (u+r)=G (v+r) := by
      intro r hr
      have E:(!G (u+r))= (!G (v+r)):=(blk_eq_iff f u v n).1 (hu.trans hv.symm) r hr
      simpa using congrArg Bool.not E
    have E:=special_unique_expanded P U i j u v n hn eq1 eq2
      (by dsimp [f] at bi; cases H:G (i+n) with | false=>rw [H] at bi;cases bi | true=>rfl)
      (by dsimp [f] at bj; cases H:G (j+n) with | false=>rfl | true=>rw [H] at bj;cases bj)
      (by dsimp [f] at bu; cases H:G (u+n) with | false=>rw [H] at bu;cases bu | true=>rfl)
      (by dsimp [f] at bv; cases H:G (v+n) with | false=>rfl | true=>rw [H] at bv;cases bv)
    exact hi.symm.trans (((blk_eq_iff f i u n).2 (fun r hr=>congrArg Bool.not (E r hr))).trans hu)
  by_cases h:∃ c,RightSpecial f n c
  · obtain ⟨c,hc⟩:=h
    unfold rightSpecialCount
    calc
      countBelow (RightSpecial f n) (2^n) =
        countBelow (fun x=>x=c) (2^n) := by
          apply countBelow_congr
          intro x hx
          exact ⟨fun h=>uniq x c h hc,fun h=>h.symm ▸ hc⟩
      _≤1 := countBelow_eq_le_one c _
  · unfold rightSpecialCount
    have E:countBelow (RightSpecial f n) (2^n)=countBelow (fun _=>False) (2^n) := by
      apply countBelow_congr
      intro x _
      exact ⟨fun H=>h ⟨x,H⟩,False.elim⟩
    rw [E,countBelow_false]
    omega

theorem expanded_complexity {g G:Nat→Bool} {K:Nat} (P:PulseWord g G) (U:UniquePastFrom g K) :
    ∀ n,5*K+5≤n → factorCount (fun t=>!G t) n≤n+factorCount (fun t=>!G t) (5*K+5) := by
  let B:=5*K+5
  have H: ∀ m, factorCount (fun t=>!G t) (B+m)≤m+factorCount (fun t=>!G t) B := by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>
      rw [show B+(m+1)=B+m+1 by omega,factorCount_succ]
      have S:=special_count P U (B+m) (by dsimp [B];omega)
      omega
  intro n hn
  have E:=H (n-B)
  have HB:B≤n:=hn
  rw [show B+(n-B)=n by omega] at E
  dsimp [B] at E HB
  omega

/-- Exclusion of an entire aperiodic family, not a length cutoff:
the finite-support complexity theorem forces the decision word itself
to have two distinct right-special factors at arbitrarily large lengths. -/
theorem no_finite_unique_special {g G:Nat→Bool} {K:Nat} (P:PulseWord g G) (U:UniquePastFrom g K) :
    ¬ FinSupp (Theta (fun t=>!G t)) := by
  intro H
  obtain ⟨N,hN⟩:=Theta_complexity _ H (factorCount (fun t=>!G t) (5*K+5))
  have E:=expanded_complexity P U (N+5*K+5) (by omega)
  have F:=hN (N+5*K+5) (by omega)
  omega

/-! The gap decisions themselves have unbounded additive complexity
excess; the conclusion concerns the return order rather than the
padded wall trace. -/

theorem unique_of_special_count (g:Nat→Bool) (K:Nat)
    (H:∀ n,K≤n→rightSpecialCount g n≤1) : UniquePastFrom g K := by
  intro k a b c d hk ha hb hc hd ab cd eab ecd l hl hlk
  have Eab:blk g (a-k) k=blk g (b-k) k:=(blk_eq_iff g _ _ k).2 (fun r hr=>by
    have E:=ab (k-r) (by omega) (by omega)
    simpa only [show a-(k-r)=a-k+r by omega,show b-(k-r)=b-k+r by omega] using E)
  have Ecd:blk g (c-k) k=blk g (d-k) k:=(blk_eq_iff g _ _ k).2 (fun r hr=>by
    have E:=cd (k-r) (by omega) (by omega)
    simpa only [show c-(k-r)=c-k+r by omega,show d-(k-r)=d-k+r by omega] using E)
  have S1:=rightSpecial_of_two Eab (by
    simpa only [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb] using eab)
  have S2:=rightSpecial_of_two Ecd (by
    simpa only [Nat.sub_add_cancel hc,Nat.sub_add_cancel hd] using ecd)
  have eq:blk g (a-k) k=blk g (c-k) k:=by
    apply Classical.byContradiction
    intro N
    have C:=rightSpecialCount_two N S1 S2
    have B:=H k hk
    omega
  have E:=(blk_eq_iff g _ _ k).1 eq (k-l) (by omega)
  simpa only [show a-k+(k-l)=a-l by omega,show c-k+(k-l)=c-l by omega] using E

theorem two_specials_cofinal {g G:Nat→Bool} (P:PulseWord g G) (H:FinSupp (Theta (fun t=>!G t))) :
    ∀ K,∃ n,K≤n ∧ 2≤rightSpecialCount g n := by
  intro K
  apply Classical.byContradiction
  intro N
  have B:∀ n,K≤n→rightSpecialCount g n≤1:=by
    intro n hn
    apply Nat.le_of_not_gt
    intro V
    exact N ⟨n,hn,by omega⟩
  exact no_finite_unique_special P (unique_of_special_count g K B) H

theorem positive_special_of_later (g:Nat→Bool) {n m:Nat} (hn:n≤m)
    (H:0<rightSpecialCount g m) : 0<rightSpecialCount g n := by
  have hit:∃ c,RightSpecial g m c:=by
    apply Classical.byContradiction
    intro N
    have E:countBelow (RightSpecial g m) (2^m)=countBelow (fun _=>False) (2^m):=by
      apply countBelow_congr
      intro c hc
      exact ⟨fun h=>N ⟨c,h⟩,False.elim⟩
    unfold rightSpecialCount at H
    rw [E,countBelow_false] at H
    omega
  obtain ⟨c,⟨⟨i,hi,bi⟩,⟨j,hj,bj⟩⟩⟩:=hit
  have E:blk g (i+(m-n)) n=blk g (j+(m-n)) n:=(blk_eq_iff g _ _ n).2 (fun r hr=>by
    have F:=(blk_eq_iff g _ _ m).1 (hi.trans hj.symm) (m-n+r) (by omega)
    simpa only [Nat.add_assoc] using F)
  have S:=rightSpecial_of_two E (by
    rw [show i+(m-n)+n=i+m by omega,show j+(m-n)+n=j+m by omega,bi,bj]
    decide)
  exact countBelow_lt_of (P:=RightSpecial g n) (rightSpecial_lt S) S |> (fun H=>Nat.lt_of_le_of_lt (Nat.zero_le _) H)

theorem gap_complexity_excess {g G:Nat→Bool} (P:PulseWord g G)
    (H:FinSupp (Theta (fun t=>!G t))) :
    ∀ K,∃ N,∀ n,N≤n→n+K<factorCount g n := by
  have pos:∀ n,0<rightSpecialCount g n:=by
    intro n
    obtain ⟨m,hm,h2⟩:=two_specials_cofinal P H n
    exact positive_special_of_later g hm (by omega)
  have grows:∀ n d,factorCount g n+d≤factorCount g (n+d):=by
    intro n d
    induction d with
    | zero=>simp
    | succ d ih=>
      rw [show n+(d+1)=n+d+1 by omega,factorCount_succ]
      have S:=pos (n+d)
      omega
  have surplus:∀ K,∃ n,n+K<factorCount g n:=by
    intro K
    induction K with
    | zero=>exact ⟨0,by rw [factorCount_zero];decide⟩
    | succ K ih=>
      obtain ⟨i,hi⟩:=ih
      obtain ⟨j,hj,h2⟩:=two_specials_cofinal P H i
      have E:=grows i (j-i)
      rw [show i+(j-i)=j by omega] at E
      refine ⟨j+1,?_⟩
      rw [factorCount_succ]
      omega
  intro K
  obtain ⟨N,hN⟩:=surplus K
  refine ⟨N,fun n hn=>?_⟩
  have E:=grows N (n-N)
  rw [show N+(n-N)=n by omega] at E
  omega

open Rule30Jen Rule30Prize

/-- Direct singleton adapter. The clock starts on a black-center
phase; the gate is sampled at its white phases. Finite support is
automatic from the single black initial cell. -/
theorem singleton_gap_complexity {T:Nat}
    (alt:∀ k,cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (g:Nat→Bool) (P:PulseWord g (fun k=>cell (T+2*k+1) 1)) :
    ∀ K,∃ N,∀ n,N≤n→n+K<factorCount g n := by
  have hw:∀ t,T≤t→(center t && center (t+1))=false:=by
    intro t ht
    obtain ⟨j,rfl|rfl⟩:∃ j,t=T+2*j∨t=T+2*j+1:=⟨(t-T)/2,by omega⟩
    · show (cell (T+2*j) 0 && cell (T+2*j+1) 0)=false
      rw [(alt j).1,(alt j).2];rfl
    · show (cell (T+2*j+1) 0 && cell (T+2*j+1+1) 0)=false
      rw [(alt j).2];rfl
  have Z:=left_half_is_zbl hw
  have X:InX (leftRow T):=fun k=>by
    rw [Z (2*k) 1 (by omega)]
    exact Rule30PeriodTwo.m1_even alt k
  have E:Theta (fun k=>!cell (T+2*k+1) 1)=zrow (leftRow T) 0:=by
    symm
    apply Theta_unique X
    intro k
    rw [Z (2*k+1) 1 (by omega)]
    have V:=Rule30PeriodTwo.p1_odd alt k
    have VV:=congrArg Bool.not V
    change cell (T+(2*k+1)) (-1)= !cell (T+2*k+1) 1
    simpa only [←Nat.add_assoc,Bool.not_not] using VV.symm
  have F:FinSupp (Theta (fun k=>!cell (T+2*k+1) 1)):=by
    refine ⟨T,fun k hk=>?_⟩
    rw [E,zrow_zero_of_pos _ (by omega)]
    exact leftRow_fin T k hk
  exact gap_complexity_excess P F

theorem shifted_clock (g:Nat→Bool) (q:Nat) :
    ∀ i,clock g (q+i)=clock g q+clock (fun r=>g (q+r)) i := by
  intro i
  induction i with
  | zero=>simp [clock]
  | succ i ih=>rw [show q+(i+1)=q+i+1 by omega,clock_step,clock_step,ih];omega

theorem pulse_shift {g G:Nat→Bool} (P:PulseWord g G) (q:Nat) :
    PulseWord (fun i=>g (q+i)) (fun t=>G (clock g q+t)) := by
  intro t
  rw [P]
  constructor
  · rintro ⟨i,hi⟩
    have H:q≤i:=by
      apply Classical.byContradiction
      intro N
      have :=clock_strict g (show i<q by omega)
      omega
    refine ⟨i-q,?_⟩
    have E:=shifted_clock g q (i-q)
    rw [show q+(i-q)=i by omega,hi] at E
    omega
  · rintro ⟨i,hi⟩
    exact ⟨q+i,by rw [shifted_clock,hi]⟩

/-- Arbitrarily late return suffixes have unbounded additive
complexity excess too, on the very same singleton orbit. -/
theorem singleton_every_return_tail {T:Nat}
    (alt:∀ k,cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (g:Nat→Bool) (P:PulseWord g (fun k=>cell (T+2*k+1) 1)) (q:Nat) :
    ∀ K,∃ N,∀ n,N≤n→n+K<factorCount (fun i=>g (q+i)) n := by
  let T':=T+2*clock g q
  have alt':∀ k,cell (T'+2*k) 0=true ∧ cell (T'+2*k+1) 0=false:=by
    intro k
    have E:T'+2*k=T+2*(clock g q+k):=by dsimp [T'];omega
    rw [E]
    exact alt (clock g q+k)
  have PP:PulseWord (fun i=>g (q+i)) (fun k=>cell (T'+2*k+1) 1):=by
    have E:=pulse_shift P q
    intro t
    have Q:T'+2*t+1=T+2*(clock g q+t)+1:=by dsimp [T'];omega
    change cell (T'+2*t+1) 1=true ↔ _
    rw [Q]
    exact E t
  exact singleton_gap_complexity alt' _ PP

/-! Exact enumeration from the raw local 3/5 premise, without an
extra assumption that a clock representation exists. -/
def Pure35 (G:Nat→Bool):Prop :=
  ∀ r,G r=true→∃ d, (d=3∨d=5) ∧ G (r+d)=true ∧ ∀ s,0<s→s<d→G (r+s)=false

def pickLong (G:Nat→Bool) (r:Nat):Bool := !G (r+3)
def returnTime (G:Nat→Bool):Nat→Nat
  | 0=>0
  | i+1=>returnTime G i+gap (pickLong G (returnTime G i))
def decision (G:Nat→Bool) (i:Nat):Bool := pickLong G (returnTime G i)

theorem return_clock (G:Nat→Bool):∀ i,clock (decision G) i=returnTime G i
  | 0=>rfl
  | i+1=>by rw [clock_step,return_clock G i];rfl

theorem next_return {G:Nat→Bool} (H:Pure35 G) {r:Nat} (hr:G r=true):
    G (r+gap (pickLong G r))=true ∧
    ∀ s,0<s→s<gap (pickLong G r)→G (r+s)=false := by
  obtain ⟨d,hD,hit,white⟩:=H r hr
  rcases hD with rfl|rfl
  · have E:gap (pickLong G r)=3:=by unfold pickLong;rw [hit];rfl
    rw [E];exact ⟨hit,white⟩
  · have E:gap (pickLong G r)=5:=by
      unfold pickLong
      rw [white 3 (by decide) (by decide)]
      rfl
    rw [E];exact ⟨hit,white⟩

theorem return_black {G:Nat→Bool} (h0:G 0=true) (H:Pure35 G) :
    ∀ i,G (returnTime G i)=true
  | 0=>h0
  | i+1=>(next_return H (return_black h0 H i)).1

theorem time_bracket (g:Nat→Bool):∀ t,∃ i,clock g i≤t ∧ t<clock g (i+1) := by
  intro t
  induction t with
  | zero=>refine ⟨0,by change 0≤0;omega,?_⟩
          rw [clock_step];change 0<0+gap (g 0)
          rcases gap_cases (g 0) with h|h <;> omega
  | succ t ih=>
    obtain ⟨i,lo,hi⟩:=ih
    by_cases E:t+1=clock g (i+1)
    · refine ⟨i+1,by omega,?_⟩
      rw [clock_step,←E]
      rcases gap_cases (g (i+1)) with h|h <;> omega
    · exact ⟨i,by omega,by omega⟩

theorem pulse_of_pure {G:Nat→Bool} (h0:G 0=true) (H:Pure35 G) :
    PulseWord (decision G) G := by
  intro t
  constructor
  · intro ht
    obtain ⟨i,lo,hi⟩:=time_bracket (decision G) t
    by_cases E:clock (decision G) i=t
    · exact ⟨i,E⟩
    · have R:=next_return H (return_black h0 H i)
      rw [←return_clock G i] at R
      have W:=R.2 (t-clock (decision G) i) (by omega) (by
        have HH:=hi
        rw [clock_step] at HH
        have D:decision G i=pickLong G (clock (decision G) i):=by rw [return_clock];rfl
        rw [D] at HH
        omega)
      rw [Nat.add_sub_of_le lo,ht] at W
      contradiction
  · rintro ⟨i,hi⟩
    rw [←hi,return_clock]
    exact return_black h0 H i

/-- Singleton, actual raw pure 3/5 gate, starting at its first chosen
pulse. Every return suffix has factor complexity n+unbounded excess. -/
theorem singleton_pure35_return_complexity {T:Nat}
    (alt:∀ k,cell (T+2*k) 0=true ∧ cell (T+2*k+1) 0=false)
    (start:cell (T+1) 1=true)
    (pure:Pure35 (fun k=>cell (T+2*k+1) 1)) (q:Nat) :
    ∀ K,∃ N,∀ n,N≤n→n+K<factorCount (fun i=>decision (fun k=>cell (T+2*k+1) 1) (q+i)) n :=
  singleton_every_return_tail alt _ (pulse_of_pure (by simpa using start) pure) q

end Ruliology.CellularAutomata.Rule30GapSpecialFactors



