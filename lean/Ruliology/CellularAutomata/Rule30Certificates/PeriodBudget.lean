module

public import Ruliology.CellularAutomata.Rule30RunReadoutFactors
public import Ruliology.CellularAutomata.Rule30DirectColumn
public import Ruliology.CellularAutomata.Rule30WhiteEndNine
public import Ruliology.CellularAutomata.Rule30White17Runs
public import Ruliology.CellularAutomata.Rule30WordRotation
public import Ruliology.CellularAutomata.Rule30ArbitraryWhitePadding

/-! A finite eastern white witness against a specified period of the singleton
centre. The period need not be least. The run must start in its periodic tail.

`Rule30WhitePaddingMixtures` already excludes cyclic lists of arbitrary
bounded islands, with a linear maintenance gap and two larger entry gaps. The
schedule lemma here uses the `Rule30ArbitraryWhitePadding` physical witness and
stripe capture at every island. It allows the choice of schedule itself to be
nonperiodic. `Rule30SparseWhitePeriods` bounds the period in terms of
its white phase count. The clustering application concerns the black count. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodBudget
open Rule30Jen Rule30Prize Rule30CenterRuns
open Rule30RunReadoutFactors Rule30Realization

def PeriodFrom (a p : Nat) := ∀ t, a≤t → center (t+p)=center t
def WhiteRun (a j L : Nat) := ∀ u<L, cell (a+u) j=false

private theorem reduce {a p : Nat} (per : PeriodFrom a p) (t : Nat) :
    center (a+t)=center (a+t%p) := by
  have d := Nat.mod_add_div t p
  have h := periodic_mul per (t/p) (a+t%p) (by omega)
  rw [Nat.mul_comm (t/p) p] at h
  rwa [show a+t%p+p*(t/p)=a+t by omega] at h

private theorem both (a p : Nat) (hp : 0<p) (h : PeriodFrom a p) (b : Bool) :
    ∃ u, u<p ∧ center (a+u)=b := by
  have future : ∃ t, a≤t ∧ center t=b := by
    cases b with
    | false =>
      obtain ⟨t,ht,_,hb⟩ := exists_white (a+1) (by omega)
      exact ⟨t,by omega,hb⟩
    | true =>
      obtain ⟨t,ht,_,hb⟩ := exists_black' (a+1) (by omega)
      exact ⟨t,by omega,hb⟩
  obtain ⟨t,ht,hb⟩ := future
  refine ⟨(t-a)%p,Nat.mod_lt _ hp,?_⟩
  rw [←reduce h (t-a),show a+(t-a)=t by omega,hb]

/-- Any single-seed periodic tail has two black ticks at temporal distance
one through ten, arbitrarily late. A sparse tail would determine the masked
neighbour and hence have no long copies; periodicity supplies such copies. -/
theorem close_blacks {a p : Nat} (hp : 0<p) (per : PeriodFrom a p) (T : Nat) :
    ∃ t s, T≤t ∧ 1≤s ∧ s≤10 ∧ center t=true ∧ center (t+s)=true := by
  apply Classical.byContradiction
  intro none
  obtain ⟨b,hb,_,on⟩ := exists_black' (T+a+1) (by omega)
  let c := fun t => center (b+t)
  have sparse : Rule30SparsePulseWall.Sparse c := by
    refine ⟨by simpa [c] using on,?_,?_⟩
    · intro t ht s lo hi
      apply Bool.eq_false_iff.mpr
      intro hs
      exact none ⟨b+t,s,by omega,lo,hi,ht,by simpa [c,Nat.add_assoc] using hs⟩
    · intro t
      obtain ⟨z,hz,_,bz⟩ := exists_black' (b+t+1) (by omega)
      exact ⟨z-b,by omega,by simpa [c,show b+(z-b)=z by omega] using bz⟩
  have hSeed : Rule30SparsePulseWall.Sparse (fun t => evol seed (b+t) 0) := by
    simpa only [evol_seed,center,c] using sparse
  have forbid := Rule30DirectColumn.sparse_no_copies seed 0 0 rfl
    (fun i hi => decide_eq_false (by omega)) b hSeed
  apply forbid
  intro H
  refine ⟨0,fun N => ⟨H,H+N*p,H+N*p,by omega,?_,by omega,?_⟩⟩
  · have := Nat.le_mul_of_pos_right N hp; omega
  · intro s _
    simp only [evol_seed]
    change center (b+(H+s))=center (b+(H+N*p+s))
    rw [show b+(H+N*p+s)=b+(H+s)+N*p by omega]
    exact (periodic_mul per N _ (by omega)).symm

/-- A single black phase would make the physical column the indicated word,
independently of the choice of starting phase. -/
theorem two_phases_of_pulse_exclusion {a p : Nat} (per : PeriodFrom a p) (hp : 0<p)
    (excluded : ¬Rule30StripCertificates.EventuallyWord (true :: List.replicate (p-1) false)) :
    ∃ u v, u<p ∧ v<p ∧ u≠v ∧ center (a+u)=true ∧ center (a+v)=true := by
  apply Classical.byContradiction
  intro noTwo
  obtain ⟨u,hu,on⟩ := both a p hp per true
  have alone (v : Nat) (hv : v<p) (ne : u≠v) : center (a+v)=false :=
    Bool.eq_false_iff.mpr (fun vOn => noTwo ⟨u,v,hu,hv,ne,on,vOn⟩)
  apply excluded
  refine ⟨a+u,fun t ht => ?_⟩
  have shifted : PeriodFrom (a+u) p := fun z hz => per z (by omega)
  let k := (t-(a+u))%p
  have hk : k<p := Nat.mod_lt _ hp
  have old : cell t 0=center (a+u+k) := by
    change center t=center (a+u+(t-(a+u))%p)
    simpa only [show a+u+(t-(a+u))=t by omega] using reduce shifted (t-(a+u))
  rw [old]
  simp only [List.length_cons,List.length_replicate,show p-1+1=p by omega]
  change center (a+u+k)=(true::List.replicate (p-1) false).getD k false
  cases eq : k with
  | zero => change center (a+u)=true; exact on
  | succ n =>
    have outside : u≠(u+k)%p := by
      by_cases h : u+k<p
      · rw [Nat.mod_eq_of_lt h]; omega
      · rw [Nat.mod_eq_sub_mod (by omega : p≤u+k),Nat.mod_eq_of_lt (by omega)]
        omega
    have off := alone ((u+k)%p) (Nat.mod_lt _ hp) outside
    rw [←reduce per (u+k),←Nat.add_assoc,eq] at off
    simpa [List.getD_eq_getElem?_getD, List.getElem?_replicate,show n<p-1 by omega] using off

/-- The one-pulse exclusion of `Rule30WhiteEndNine` starts at nine intervening whites. -/
theorem two_black_phases {a p : Nat} (per : PeriodFrom a p) (hp : 10≤p) :
    ∃ u v, u<p ∧ v<p ∧ u≠v ∧ center (a+u)=true ∧ center (a+v)=true :=
  two_phases_of_pulse_exclusion per (by omega)
    (Rule30WhiteEndNine.not_eventually_white_end_ge9 (p-1) (by omega))

private theorem profile {a j L : Nat} (w : WhiteRun a j L) :
    ∃ l, ∀ u, u+j<L → center (a+u)=preRow j (l-u) := by
  obtain ⟨l,h⟩ := west_of_white a L j w
  exact ⟨l,fun u hu => by simpa only [Int.sub_self,center] using h j u hu⟩

/-- At odd offset a full P+1 ticks visible at zero would make a whole period
constant: its middle lies between its two equal endpoints in a monotone word. -/
theorem odd_budget {a j L p : Nat} (hp : 0<p) (per : PeriodFrom a p)
    (w : WhiteRun a j L) (odd : j%2=1) : L≤j+p := by
  apply Nat.le_of_not_gt
  intro tooLong
  obtain ⟨l,h⟩ := profile w
  have forward (u v : Nat) (uv : u≤v) (vp : v≤p) (black : center (a+u)=true) :
      center (a+v)=true := by
    have old := preRow_eq_true ((h u (by omega)).symm.trans black)
    rw [h v (by omega)]
    exact decide_eq_true ⟨by omega,Or.inl odd⟩
  obtain ⟨u,hu,on⟩ := both a p hp per true
  obtain ⟨v,hv,off⟩ := both a p hp per false
  have last := forward u p (by omega) (by omega) on
  have first : center (a+0)=true := by simpa [per a (by omega)] using last
  have hit := forward 0 v (by omega) (by omega) first
  simp_all

private theorem unique_even {a j L : Nat} (w : WhiteRun a j L) (even : j%2≠1)
    {u v : Nat} (hu : u+j<L) (hv : v+j<L)
    (bu : center (a+u)=true) (bv : center (a+v)=true) : u=v := by
  obtain ⟨l,h⟩ := profile w
  have p1 := preRow_eq_true ((h u hu).symm.trans bu)
  have p2 := preRow_eq_true ((h v hv).symm.trans bv)
  omega

/-- For even offsets, once a proposed period has length at least ten, a
surplus of just P (the two parities differ by one) already excludes it. -/
theorem even_budget {a j L p : Nat} (hp : 10≤p) (per : PeriodFrom a p)
    (w : WhiteRun a j L) (even : j%2≠1) : L<j+p := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨u,v,hu,hv,ne,bu,bv⟩ := two_black_phases per hp
  exact ne (unique_even w even (by omega) (by omega) bu bv)

/-- Even for a short period, 2P central observations give two copies of a
black phase. Together with odd_budget this gives budgets 4/3 for period two. -/
theorem even_budget_all {a j L p : Nat} (hp : 0<p) (per : PeriodFrom a p)
    (w : WhiteRun a j L) (even : j%2≠1) : L<j+2*p := by
  apply Nat.lt_of_not_ge
  intro enough
  obtain ⟨u,hu,bu⟩ := both a p hp per true
  have bv : center (a+(u+p))=true := by rw [←Nat.add_assoc,per (a+u) (by omega),bu]
  have := unique_even w even (by omega) (by omega) bu bv
  omega

/-- One full monochrome-rise period would repeat a single white run and a
single black run. The two kit run exclusions limit its lengths to 16 and 8. -/
private theorem sorted_period_short {a p q : Nat} (hp : 0<p) (per : PeriodFrom a p)
    (part : ∀ u, u<p → center (a+u)=decide (q≤u)) : p≤24 := by
  obtain ⟨white,hw,off⟩ := both a p hp per false
  obtain ⟨black,hb,on⟩ := both a p hp per true
  have hq : 0<q ∧ q<p := by
    rw [part _ hw] at off
    rw [part _ hb] at on
    simp only [decide_eq_false_iff_not,decide_eq_true_eq] at off on
    omega
  have cycle (t : Nat) : center (a+t)=decide (q≤t%p) := by
    rw [reduce per t,part _ (Nat.mod_lt _ hp)]
  by_cases manyWhites : 17≤q
  · have word : Rule30StripCertificates.EventuallyWord
        (List.replicate q false ++ List.replicate (p-q) true) := by
      refine ⟨a,fun t ht => ?_⟩
      rw [show t=a+(t-a) by omega] at ⊢
      change center (a+(t-a))=_
      rw [cycle]
      simp only [show a+(t-a)-a=t-a by omega,List.length_append,List.length_replicate,
        show q+(p-q)=p by omega]
      let k := (t-a)%p
      have hk : k<p := Nat.mod_lt _ hp
      change decide (q≤k) = _
      by_cases early : k<q
      · change decide (q≤k) = (List.replicate q false ++ List.replicate (p-q) true).getD k false
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using early)]
        simp [early,show ¬q≤k by omega]
      · have later : (List.replicate q false).length≤k := by simp; omega
        change decide (q≤k) = (List.replicate q false ++ List.replicate (p-q) true).getD k false
        rw [List.getD_eq_getElem?_getD,List.getElem?_append_right later]
        simp [show k-q<p-q by omega,show q≤k by omega]
    have strip : Rule30FiniteStrips.EventuallyWord seed 0
        (List.replicate q false ++ List.replicate (p-q) true) := by
      obtain ⟨T,h⟩ := word
      exact ⟨T,fun t ht => by rw [Rule30Realization.evol_seed]; exact h t ht⟩
    have swapped := Rule30WordRotation.eventuallyWord_swap
      (by simp only [List.length_append,List.length_replicate]; omega) strip
    have rot : Rule30StripCertificates.EventuallyWord
        (List.replicate (p-q) true ++ List.replicate q false) := by
      obtain ⟨T,h⟩ := swapped
      exact ⟨T,fun t ht => by rw [←Rule30Realization.evol_seed]; exact h t ht⟩
    exact False.elim (Rule30White17Runs.not_eventually_black_white _ q (by omega) manyWhites rot)
  apply Classical.byContradiction
  intro tooLong
  have longBlack : 9≤p-q := by omega
  have runs (u : Nat) (hu : a≤u) (white : evol seed (u+9) 0=false)
      (black : evol seed (u+8) 0=true) : ∀ s, s<9 → evol seed (u+s) 0=true := by
    let k := (u-a)%p
    have hk : k<p := Nat.mod_lt _ hp
    have read (s : Nat) : evol seed (u+s) 0=decide (q≤(k+s)%p) := by
      rw [evol_seed]
      change center (u+s)=_
      rw [show u+s=a+((u-a)+s) by omega,cycle]
      simp [k,Nat.mod_add_mod]
    rw [read] at white black
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at black white
    have last : (k+8)%p=p-1 := by
      have shift : (k+9)%p=(((k+8)%p)+1)%p :=
        (Nat.mod_add_mod (k+8) p 1).symm
      have range := Nat.mod_lt (k+8) hp
      apply Classical.byContradiction
      intro ne
      rw [shift,Nat.mod_eq_of_lt (by omega)] at white
      omega
    have pos : k+8=p-1 := by
      by_cases h : k+8<p
      · rwa [Nat.mod_eq_of_lt h] at last
      · rw [Nat.mod_eq_sub_mod (by omega : p≤k+8),Nat.mod_eq_of_lt (by omega)] at last
        omega
    intro s hs
    rw [read,Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_true (by omega)
  apply Rule30FiniteBlackRuns.not_eventuallyPeriodic_of_long_one_runs (x:=seed) (lo:=0)
    rfl (fun i hi => decide_eq_false (by omega)) 0 runs
  exact ⟨a,p,hp,fun t ht => by simpa [evol_seed,center] using per t ht⟩

/-- For proposed periods at least 25, neither parity can sustain a single
in-tail witness with surplus P. No assertion of optimal cutoff 25 is made. -/
theorem single_period_budget {a j L p : Nat} (hp : 25≤p) (per : PeriodFrom a p)
    (w : WhiteRun a j L) : L<j+p := by
  by_cases odd : j%2=1
  · apply Nat.lt_of_not_ge
    intro sufficient
    obtain ⟨l,read⟩ := profile w
    have part (u : Nat) (hu : u<p) : center (a+u)=decide (l+1-j≤u) := by
      rw [read _ (by omega)]
      unfold preRow
      congr 1
      apply propext
      omega
    have := sorted_period_short (by omega) per part
    omega
  · exact even_budget (by omega) per w odd

/-- In a proposed sufficiently long period, a black-containing n-tick block
must have another black elsewhere. Start at the block, in the periodic tail. -/
theorem black_outside_block {a p n : Nat} (per : PeriodFrom a p) (hn : n≤p)
    (large : Rule30ArbitraryWhitePadding.paddingThreshold n≤p-n)
    (inside : ∃ i, i<n ∧ center (a+i)=true) :
    ∃ i, n≤i ∧ i<p ∧ center (a+i)=true := by
  apply Classical.byContradiction
  intro missing
  let block := (List.range n).map (fun i => center (a+i))
  have len : block.length=n := by simp [block]
  have get (i : Nat) (hi : i<n) : block.getD i false=center (a+i) := by
    simp [block,List.getD_eq_getElem?_getD,hi]
  have contains : ∃ i, i<block.length ∧ block.getD i false=true := by
    obtain ⟨i,hi,on⟩ := inside
    exact ⟨i,by omega,(get i hi).trans on⟩
  apply Rule30ArbitraryWhitePadding.not_eventually_padded_word block (p-n) contains
    (by simpa only [len] using large)
  refine ⟨a,fun t ht => ?_⟩
  have hp : 0<p := by obtain ⟨_,hi,_⟩ := inside; omega
  let k := (t-a)%p
  have hk : k<p := Nat.mod_lt _ hp
  have old : cell t 0=center (a+k) := by
    change center t=center (a+(t-a)%p)
    simpa only [show a+(t-a)=t by omega] using reduce per (t-a)
  rw [old]
  simp only [List.length_append,len,List.length_replicate,show n+(p-n)=p by omega]
  change center (a+k)=(block ++ List.replicate (p-n) false).getD k false
  by_cases early : k<n
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_left (by omega : k<block.length)]
    exact (get k early).symm
  · rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : block.length≤k),len]
    have off := Bool.eq_false_iff.mpr (fun b => missing ⟨k,by omega,hk,b⟩)
    simpa [show k-n<p-n by omega] using off

/-- Sufficiently long candidate periods need at least three black phases.
The first two are within ten ticks; the third lies outside their eleven-site
cluster in the same period. The assertion holds after every requested cutoff. -/
theorem three_black_phases {a p : Nat} (per : PeriodFrom a p)
    (large : 11 + Rule30ArbitraryWhitePadding.paddingThreshold 11 ≤ p) (T : Nat) :
    ∃ t s k, T≤t ∧ a≤t ∧ 1≤s ∧ s≤10 ∧ 11≤k ∧ k<p ∧
      center t=true ∧ center (t+s)=true ∧ center (t+k)=true := by
  obtain ⟨t,s,ht,hs,dist,on,second⟩ := close_blacks (by omega) per (T+a)
  have shifted : PeriodFrom t p := fun u hu => per u (by omega)
  obtain ⟨k,hk,len,third⟩ := black_outside_block (n:=11) shifted (by omega) (by omega)
    ⟨0,by decide,by simpa using on⟩
  exact ⟨t,s,k,by omega,by omega,hs,dist,hk,len,on,second,third⟩

open Rule30ArbitraryWhitePadding

/-- A black-containing island ends at its last black s+e, within n ticks of
its start. The whites after it last through b-1. The next island can begin
at b with either colour. -/
def Island (n s b : Nat) : Prop :=
  ∃ e, e<n ∧ center (s+e)=true ∧ s+e+1+paddingThreshold n≤b ∧
    ∀ t, s+e<t → t<b → center t=false

private def Warm (n s : Nat) : Prop := Physical.warmup n≤s ∧
  ∀ r, r<Physical.warmup n → center (s-Physical.warmup n+r)=false

private theorem ends_warm {n s b : Nat} (h : Island n s b) : Warm n b := by
  obtain ⟨e,_,_,room,white⟩ := h
  have enough : Physical.warmup n≤paddingThreshold n := Nat.le_max_left _ _
  exact ⟨by omega,fun r hr => white _ (by omega) (by omega)⟩

/-- The white witness and stripe capture of `Rule30ArbitraryWhitePadding` compose locally. Consecutive
islands may have different contents, widths and lengths of white padding. -/
private theorem island_capture {n s b : Nat} (hn : 0<n) (before : Warm n s)
    (h : Island n s b) :
    (∀ t, s+stripeWidth n≤t → t≤b → cell t 1=true) ∧
    (∀ i : Int, 1≤i → i≤2*(stripeWidth n : Int)+1 → cell b i=EarlyCases.stripe i) := by
  obtain ⟨enough,pre⟩ := before
  obtain ⟨e,he,dark,room,white⟩ := h
  obtain ⟨p,hp,hB,hW⟩ :=
    Physical.physical_white_witness (s-Physical.warmup n) n e hn he pre
  have atBlack : ∃ p : Nat, 1≤p ∧ p≤Physical.bound n ∧ cell (s+e) p=false :=
    ⟨p,hp,hB,by simpa only [show s-Physical.warmup n+Physical.warmup n=s by omega] using hW⟩
  let L := b-(s+e+1)
  have budget : Physical.bound n+9*stripeWidth n≤paddingThreshold n := Nat.le_max_right _ _
  have length : Physical.bound n+9*stripeWidth n≤L := by dsimp [L]; omega
  have gap (k : Nat) (hk : k<L) : cell (s+e+1+k) 0=false :=
    white _ (by omega) (by dsimp [L] at hk; omega)
  obtain ⟨tail,band⟩ := Capture.tail_and_stripe (s+e) (Physical.bound n) (stripeWidth n)
    L dark atBlack gap length
  constructor
  · intro t lo hi
    have k := tail (t-(s+e+1)) (by dsimp [stripeWidth] at lo; omega) (by dsimp [L]; omega)
    rwa [show s+e+1+(t-(s+e+1))=t by dsimp [stripeWidth] at lo; omega] at k
  · simpa only [show s+e+1+L=b by dsimp [L]; omega] using band

private theorem island_shift {a p n s b : Nat} (per : PeriodFrom a p) (late : a≤s)
    (h : Island n s b) : Island n (s+p) (b+p) := by
  obtain ⟨e,he,on,space,white⟩ := h
  refine ⟨e,he,?_,by omega,?_⟩
  · rw [show s+p+e=s+e+p by omega,per _ (by omega),on]
  · intro t ht htb
    have eq := per (t-p) (by omega)
    rw [show t-p+p=t by omega] at eq
    exact eq.trans (white _ (by omega) (by omega))

/-- A periodic singleton centre cannot have an infinite schedule of bounded
black-containing islands with long white gaps. The island schedule itself
need not be periodic. No minimum period or upper gap length is assumed. -/
theorem no_island_schedule {a p n : Nat} (hp : 0<p) (hn : 0<n) (per : PeriodFrom a p)
    (start : Nat → Nat) (late : a≤start 0)
    (islands : ∀ m, Island n (start m) (start (m+1))) : False := by
  have increasing (m : Nat) : start m<start (m+1) := by
    obtain ⟨e,_,_,space,_⟩ := islands m; omega
  have allLate (m : Nat) : a≤start m := by
    induction m with
    | zero => exact late
    | succ m ih => have := increasing m; omega
  have shifted (m : Nat) := island_shift per (allLate m) (islands m)
  have summaries (z : Nat → Nat) (tile : ∀ m, Island n (z m) (z (m+1))) (m : Nat) :
      (∀ i : Int, 1≤i → i≤2*(stripeWidth n : Int)+1 → cell (z (m+2)) i=EarlyCases.stripe i) ∧
      (∀ t, z (m+2)+stripeWidth n≤t → t≤z (m+3) → cell t 1=true) :=
    ⟨(island_capture hn (ends_warm (tile m)) (tile (m+1))).2,
     (island_capture hn (ends_warm (tile (m+1))) (tile (m+2))).1⟩
  have cover (d : Nat) : ∃ m, start (m+2)≤start 2+d ∧ start 2+d<start (m+3) := by
    induction d with
    | zero => exact ⟨0,by simp,by simpa using increasing 2⟩
    | succ d ih =>
      obtain ⟨m,lo,hi⟩ := ih
      by_cases same : start 2+(d+1)<start (m+3)
      · exact ⟨m,by omega,same⟩
      · exact ⟨m+1,by change start (m+3)≤_; omega,
          by change _<start (m+3+1); have := increasing (m+3); omega⟩
  apply not_adjacent 0 ⟨a,p,hp,per⟩
  refine ⟨start 2,p,hp,fun t ht => ?_⟩
  change cell (t+p) 1=cell t 1
  obtain ⟨m,lo,endAt⟩ := cover (t-start 2)
  rw [show start 2+(t-start 2)=t by omega] at lo endAt
  let s := start (m+2)
  have h := summaries start islands m
  have h' := summaries (fun v => start v+p) shifted m
  by_cases after : s+stripeWidth n≤t
  · have c := h.2 t after (by omega)
    have c' := h'.2 (t+p) (by dsimp [s] at after; omega) (by omega)
    exact c'.trans c.symm
  · have same (u : Nat) : cell (s+u) 0=cell (s+p+u) 0 := by
      rw [show s+p+u=s+u+p by omega]
      exact (per _ (by have := allLate (m+2); dsimp [s]; omega)).symm
    have row (i : Int) (hi : 1≤i) (hr : i≤((2*stripeWidth n+1 : Nat):Int)) :
        cell s i=cell (s+p) i := (h.1 i hi (by omega)).trans (h'.1 i hi (by omega)).symm
    have eq := Rule30BlackRuns.cone_agree s (s+p) (2*stripeWidth n+1) same row (t-s) 1
      (by decide) (by dsimp [s] at *; omega)
    simpa only [show s+(t-s)=t by dsimp [s]; omega,show s+p+(t-s)=t+p by dsimp [s]; omega] using eq.symm

/-- Exact period-two thresholds for the observation method in arbitrary
histories. Realization gives a complete alternating centre from time zero.
The two initial right halves have their single black at +3 and +5. -/
theorem alternating_controls :
    (∃ x : Int → Bool, (∀ t, evol x t 0=decide (t%2=1)) ∧ ∀ t<3, evol x t 1=false) ∧
    (∃ x : Int → Bool, (∀ t, evol x t 0=decide (t%2=1)) ∧ ∀ t<5, evol x t 2=false) := by
  let c := fun t : Nat => decide (t%2=1)
  let r₁ := fun i : Int => decide (i=3)
  let r₂ := fun i : Int => decide (i=5)
  constructor
  · refine ⟨conf r₁ c,(realize r₁ c).2,fun t ht => ?_⟩
    rw [evol_conf]
    obtain rfl | rfl | rfl : t=0 ∨ t=1 ∨ t=2 := by omega
    all_goals rfl
  · refine ⟨conf r₂ c,(realize r₂ c).2,fun t ht => ?_⟩
    rw [evol_conf]
    obtain rfl | rfl | rfl | rfl | rfl : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
    all_goals rfl

end Ruliology.CellularAutomata.Rule30Certificates.PeriodBudget
