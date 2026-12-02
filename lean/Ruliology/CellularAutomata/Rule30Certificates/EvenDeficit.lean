module

public import Ruliology.CellularAutomata.Rule30Certificates.PeriodBudget
public import Ruliology.CellularAutomata.Rule30WhitePaddingMixtures

/-! An even-offset near-period witness has at most two islands: the unknown
K-tick arc and a single isolated pulse. One application of black_outside_block
places the pulse far from both ends of the unknown arc, and then the two
separated islands form a forbidden schedule. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.EvenDeficit
open Rule30Jen Rule30Prize Rule30CenterRuns Rule30RunReadoutFactors
open Rule30ArbitraryWhitePadding PeriodBudget

def margin (K : Nat) := max 10 (paddingThreshold (K+1))
def boxWidth (K : Nat) := K+2*margin K
def bound (K : Nat) := boxWidth K + paddingThreshold (boxWidth K)

private theorem last_on {f : Nat → Bool} (n : Nat) (nonempty : ∃ i, i<n ∧ f i=true) :
    ∃ i, i<n ∧ f i=true ∧ ∀ j, i<j → j<n → f j=false := by
  induction n with
  | zero => obtain ⟨i,lt,_⟩ := nonempty; omega
  | succ n ih =>
    cases bit : f n with
    | true => exact ⟨n,by omega,bit,fun _ lo hi => by omega⟩
    | false =>
      obtain ⟨v,lt,on⟩ := nonempty
      have vn : v<n := by
        by_cases eq : v=n
        · rw [eq,bit] at on; contradiction
        · omega
      obtain ⟨i,ii,hit,final⟩ := ih ⟨v,vn,on⟩
      exact ⟨i,by omega,hit,fun j lo hi => by
        by_cases eq : j=n
        · rwa [eq]
        · exact final j lo (by omega)⟩

private theorem repeat_island {a p n s b : Nat} (per : PeriodFrom a p) (late : a≤s)
    (island : Island n s b) (m : Nat) : Island n (s+m*p) (b+m*p) := by
  obtain ⟨e,short,on,space,white⟩ := island
  refine ⟨e,short,?_,by omega,?_⟩
  · rw [show s+m*p+e=s+e+m*p by omega,periodic_mul per m (s+e) (by omega),on]
  · intro t lo hi
    have h := periodic_mul per m (t-m*p) (by omega)
    rw [show t-m*p+m*p=t by omega] at h
    exact h.trans (white _ (by omega) (by omega))

private theorem two_islands {a p n s b : Nat} (hp : 0<p) (hn : 0<n) (per : PeriodFrom a p)
    (late : a≤s) (first : Island n s b) (second : Island n b (s+p)) : False := by
  let start (m : Nat) := (if m%2=0 then s else b)+(m/2)*p
  apply no_island_schedule hp hn per start (by simpa [start] using late)
  intro m
  by_cases even : m%2=0
  · simpa only [start,ite_eq_left even,ite_eq_right (show ¬(m+1)%2=0 by omega),
      show (m+1)/2=m/2 by omega] using repeat_island per late first (m/2)
  · obtain ⟨e,_,_,space,_⟩ := first
    have eq : s+((m+1)/2)*p=s+p+(m/2)*p := by
      rw [show (m+1)/2=m/2+1 by omega,Nat.succ_mul]; omega
    simp only [start,ite_eq_right even,ite_eq_left (show (m+1)%2=0 by omega),eq]
    exact repeat_island per (by omega) second (m/2)

private theorem separated {a p K g : Nat} (per : PeriodFrom a p)
    (ten : 10≤g) (fits : K+2*g+paddingThreshold (K+2*g)≤p)
    (one : ∀ u v, u<p-K → v<p-K → center (a+u)=true → center (a+v)=true → u=v) :
    ∃ c, g≤c ∧ c+g<p-K ∧ center (a+c)=true ∧
      (∀ u, u<p-K → center (a+u)=true → u=c) ∧
      (∃ d, d<K ∧ center (a+(p-K)+d)=true) := by
  let W := K+2*g
  let r := p-K
  have width : W=K+2*g := rfl
  change W+paddingThreshold W≤p at fits
  have cover : r+K=p := by dsimp [r]; omega
  obtain ⟨i,j,ip,jp,ne,onI,onJ⟩ := two_black_phases per (by omega)
  have tail : ∃ d, d<K ∧ center (a+r+d)=true := by
    by_cases ir : i<r
    · have jr : r≤j := by
        apply Nat.le_of_not_gt
        intro jsmall
        exact ne (one i j ir jsmall onI onJ)
      exact ⟨j-r,by omega,by rwa [show a+r+(j-r)=a+j by omega]⟩
    · exact ⟨i-r,by omega,by rwa [show a+r+(i-r)=a+i by omega]⟩
  obtain ⟨d,dK,on⟩ := tail
  let t := a+(r-g)
  have inside : ∃ v, v<W ∧ center (t+v)=true :=
    ⟨g+d,by omega,by simpa only [show t+(g+d)=a+r+d by dsimp [t]; omega] using on⟩
  have p' : PeriodFrom t p := fun u ut => per u (by dsimp [t] at ut; omega)
  obtain ⟨v,start,stop,visible⟩ := black_outside_block p' (by omega : W≤p) (by omega) inside
  let c := r-g+v-p
  have centre : t+v=a+c+p := by dsimp [t,c]; omega
  rw [centre,per (a+c) (by omega)] at visible
  have left : g≤c := by dsimp [c]; omega
  have right : c+g<r := by dsimp [c]; omega
  have unique (u : Nat) (ur : u<r) (lit : center (a+u)=true) : u=c :=
    one u c ur (by omega) lit visible
  exact ⟨c,left,right,visible,unique,d,dK,on⟩

/-- Generic one-pulse arc exclusion, independent of how the observer obtained
it: the last K unknown phases may have any ordering or weight. -/
theorem one_pulse_arc {a p K : Nat} (hp : 0<p) (per : PeriodFrom a p)
    (one : ∀ u v, u<p-K → v<p-K → center (a+u)=true → center (a+v)=true → u=v) :
    p < bound K := by
  apply Nat.lt_of_not_ge
  intro huge
  let g := margin K
  let r := p-K
  have ten : 10≤g := Nat.le_max_left _ _
  have gapQ : paddingThreshold (K+1)≤g := Nat.le_max_right _ _
  obtain ⟨c,left,right,visible,unique,tail⟩ := separated per ten huge one
  change c+g<r at right
  have cover : r+K=p := by dsimp [r] at *; omega
  obtain ⟨d,dK,on,last⟩ := last_on (f:=fun d => center (a+r+d)) K tail
  have first : Island (K+1) (a+c) (a+r) := by
    refine ⟨0,by omega,by simpa using visible,by omega,?_⟩
    intro u lo hi
    apply Bool.eq_false_iff.mpr
    intro lit
    have w := unique (u-a) (by omega) (by rwa [show a+(u-a)=u by omega])
    omega
  have second : Island (K+1) (a+r) (a+c+p) := by
    refine ⟨d,by omega,on,by omega,?_⟩
    intro u lo hi
    by_cases old : u<a+p
    · have clear := last (u-(a+r)) (by omega) (by omega)
      simpa only [show a+r+(u-(a+r))=u by omega] using clear
    · apply Bool.eq_false_iff.mpr
      intro lit
      have eq := per (u-p) (by omega)
      rw [show u-p+p=u by omega,lit] at eq
      have w := unique (u-p-a) (by omega) (by rw [show a+(u-p-a)=u-p by omega]; exact eq.symm)
      omega
  exact two_islands hp (by omega) per (by omega) first second

theorem even_near_period {a j L T p K : Nat} (hp : 0<p) (per : PeriodFrom T p)
    (late : T≤a) (even : j%2=0) (w : WhiteRun a j L) (near : j+p≤L+K) :
    p<bound K := by
  apply one_pulse_arc hp (fun t ht => per t (by omega) : PeriodFrom a p)
  obtain ⟨l,profile⟩ := west_of_white a L j w
  have pulse (u : Nat) (hu : u<p-K) (on : center (a+u)=true) : u=l+1-j := by
    have eq := profile j u (by omega)
    rw [Int.sub_self] at eq
    change cell (a+u) 0=true at on
    have pRow := preRow_eq_true (eq.symm.trans on)
    omega
  intro u v hu hv bu bv
  exact (pulse u hu bu).trans (pulse v hv bv).symm

open Rule30WhitePaddingMixtures Maintenance Schedule

/-- The singleton pulse needs only its own width-one warmup. The stripe
created by its white tail must protect the larger K-bit island. -/
def affineMargin (K : Nat) :=
  10 + Physical.warmup 1 + Physical.bound 1 + Maintenance.padding (K+1)

def affineBox (K : Nat) := K+2*affineMargin K
def singleBound (K : Nat) := affineBox K+paddingThreshold (affineBox K)

theorem affine_box_formula (K : Nat) : affineBox K =
    39*K + 78 + 2*Physical.warmup 1 + 2*Physical.bound 1 := by
  unfold affineBox affineMargin
  rw [Maintenance.padding_eq]
  omega

private theorem pulse_stripe {a K r c : Nat} (left : affineMargin K≤c)
    (right : c+affineMargin K<r) (on : center (a+c)=true)
    (unique : ∀ u, u<r → center (a+u)=true → u=c) :
    StripeAt (K+1) (a+r) := by
  have warm : Physical.warmup 1≤c := by unfold affineMargin at left; omega
  have room : Physical.bound 1+9*horizon (K+1)≤r-c-1 := by
    unfold affineMargin Maintenance.padding at right
    omega
  have off (u : Nat) (less : u<r) (ne : u≠c) : center (a+u)=false :=
    Bool.eq_false_iff.mpr (fun yes => ne (unique u less yes))
  have prior (v : Nat) (hv : v<Physical.warmup 1) : cell (a+c-Physical.warmup 1+v) 0=false := by
    rw [show a+c-Physical.warmup 1+v=a+(c-Physical.warmup 1+v) by omega]
    exact off _ (by omega) (by omega)
  obtain ⟨i,lo,hi,w⟩ := Physical.physical_white_witness (a+c-Physical.warmup 1) 1 0
    (by decide) (by decide) prior
  have witness : ∃ i : Nat, 1≤i ∧ i≤Physical.bound 1 ∧ cell (a+c) i=false :=
    ⟨i,lo,hi,by simpa only [show a+c-Physical.warmup 1+Physical.warmup 1+0=a+c by omega] using w⟩
  have after (v : Nat) (hv : v<r-c-1) : cell (a+c+1+v) 0=false := by
    rw [show a+c+1+v=a+(c+1+v) by omega]
    exact off _ (by omega) (by omega)
  have stripe := (Capture.tail_and_stripe (a+c) (Physical.bound 1) (horizon (K+1)) (r-c-1)
    on witness after room).2
  unfold StripeAt
  simpa only [show a+c+1+(r-c-1)=a+r by omega] using stripe

/-- Only linear maintenance is needed at the unknown block. The exponential
padding function is applied *once*, to a block of affine width in K. -/
theorem one_pulse_arc_single {a p K : Nat} (per : PeriodFrom a p)
    (one : ∀ u v, u<p-K → v<p-K → center (a+u)=true → center (a+v)=true → u=v) :
    p<singleBound K := by
  apply Nat.lt_of_not_ge
  intro huge
  let g := affineMargin K
  let r := p-K
  have ten : 10≤g := by dsimp [g,affineMargin]; omega
  obtain ⟨c,left,right,visible,unique,tail⟩ := separated per ten huge one
  change c+g<r at right
  have cover : r+K=p := by dsimp [r] at *; omega
  have keep : padding (K+1)≤g := by dsimp [g,affineMargin]; omega
  have clear (v : Nat) (vr : v<r) (ne : v≠c) : center (a+v)=false :=
    Bool.eq_false_iff.mpr (fun yes => ne (unique v vr yes))
  let chunk := (List.range K).map (fun v => center (a+r+v))
  have len : chunk.length=K := by simp [chunk]
  have get (v : Nat) (vK : v<K) : chunk.getD v false=center (a+r+v) := by
    simp [chunk,List.getD_eq_getElem?_getD,vK]
  let words (i : Nat) := if i=0 then chunk else [true]
  let gaps (i : Nat) := if i=0 then c else r-c-1
  have i0 : offset words gaps 0=0 := rfl
  have i1 : offset words gaps 1=K+c := by
    simp [offset,words,gaps,len]
  have i2 : offset words gaps 2=p := by
    change offset words gaps 1+(words 1).length+gaps 1=p
    rw [i1]
    change K+c+1+(r-c-1)=p
    omega
  have sizes (i : Nat) (_hi : i<2) : (words i).length≤K+1 := by
    dsimp [words]; split <;> simp [len]
  have dark (i : Nat) (_hi : i<2) : ∃ z, z<(words i).length ∧ (words i).getD z false=true := by
    by_cases iz : i=0
    · obtain ⟨v,hi,hit⟩ := tail
      exact ⟨v,by simpa only [words,ite_eq_left iz,len] using hi,
        by simpa only [words,ite_eq_left iz,get v hi] using hit⟩
    · exact ⟨0,by simp [words,iz],by simp [words,iz]⟩
  have spaces (i : Nat) (_hi : i<2) : padding (K+1)≤gaps i := by
    unfold gaps; split <;> omega
  apply not_repeats_from_stripe (K+1) (a+r) 2 words gaps (by omega) (by decide)
    sizes dark spaces (pulse_stripe left right visible unique)
  intro m i hi v hv
  rw [i2]
  have same (z : Nat) : cell (a+r+m*p+offset words gaps i+z) 0 =
      cell (a+r+offset words gaps i+z) 0 := by
    rw [show a+r+m*p+offset words gaps i+z=a+r+offset words gaps i+z+m*p by omega]
    exact periodic_mul per m _ (by omega)
  rw [same]
  rcases Nat.lt_or_ge i 1 with iz | ip
  · have zero : i=0 := by omega
    subst i
    simp only [i0,Nat.add_zero,words,gaps,ite_eq_left (show 0=0 by rfl),len] at hv ⊢
    by_cases early : v<K
    · exact (get v early).symm
    · have vv : a+r+v=a+(v-K)+p := by omega
      change center (a+r+v)=_
      rw [vv,per _ (by omega),clear (v-K) (by omega) (by omega),
        List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
      rfl
  · have oi : i=1 := by omega
    subst i
    simp only [i1,words,gaps,ite_eq_right (show ¬(1:Nat)=0 by decide),List.length_cons,List.length_nil] at hv ⊢
    change center (a+r+(K+c)+v)=_
    rw [show a+r+(K+c)+v=a+(c+v)+p by omega,per _ (by omega)]
    cases v with
    | zero => exact visible
    | succ v => exact clear (c+(v+1)) (by omega) (by omega)

theorem even_single_exponential {a j L T p K : Nat} (per : PeriodFrom T p)
    (late : T≤a) (even : j%2=0) (w : WhiteRun a j L) (near : j+p≤L+K) :
    p<singleBound K := by
  apply one_pulse_arc_single (fun t ht => per t (by omega) : PeriodFrom a p)
  obtain ⟨l,profile⟩ := west_of_white a L j w
  have pulse (u : Nat) (hu : u<p-K) (on : center (a+u)=true) : u=l+1-j := by
    have eq := profile j u (by omega)
    rw [Int.sub_self] at eq
    change cell (a+u) 0=true at on
    have pRow := preRow_eq_true (eq.symm.trans on)
    omega
  intro u v hu hv bu bv
  exact (pulse u hu bu).trans (pulse v hv bv).symm

end Ruliology.CellularAutomata.Rule30Certificates.EvenDeficit
