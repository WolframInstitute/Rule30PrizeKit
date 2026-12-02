module

public import Ruliology.CellularAutomata.Rule30Certificates.SurplusDeficit
public import Ruliology.CellularAutomata.Rule30WhitePulse

/-! A nearly monotone period has a short black suffix, which leaves just
one bounded block of possible black phases. The physical inputs are the kit's
black shield, pulse survival, white capture, and masked Jen obstruction. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.OddDeficit
open Rule30Prize Rule30Jen Rule30CenterRuns
open Rule30RunReadoutFactors Rule30Realization Rule30ArbitraryWhitePadding
open PeriodBudget

private def Shield (A K : Nat) :=
  ∀ i : Int, 1≤i → i≤2*((K: Int)+1) → cell A i=Rule30WhitePulse.stripe (-1) i

/-- A black run ending at A supplies the entire band at A, and supplies a
black cell among the first K+2 neighbours after any K following ticks. -/
private theorem enter {A K : Nat} (room : 9*(K+1)≤A)
    (black : ∀ s, s<9*(K+1) → center (A-9*(K+1)+s)=true) :
    Shield A K ∧ Capture.Near (A+K) (K+2) := by
  have drive (s : Nat) (hs : s<9*(K+1)) :
      evol seed (A-9*(K+1)+s) (-1+1)=true := by
    simpa only [evol_seed,center,show (-1:Int)+1=0 by decide] using black s hs
  have endAt : A-9*(K+1)+9*(K+1)=A := by omega
  constructor
  · intro i hi hu
    have h := Rule30WhitePulse.shield_stripe seed (-1) (A-9*(K+1)) (K+1) drive i
      (by omega) (by omega)
    simpa only [evol_seed,endAt] using h
  · let d := 2*(K/2)+2
    have h := Rule30WhitePulse.black_survives_pulse seed (-1) (A-9*(K+1)) K drive
    refine ⟨d,by dsimp [d]; omega,by dsimp [d]; omega,?_⟩
    simpa only [evol_seed,endAt,show (-1:Int)+(2*(K/2)+3 : Nat)=(d:Int) by dsimp [d]; omega] using h

private theorem captured {t K q : Nat} (near : Capture.Near t (K+2))
    (white : ∀ i, i<q → center (t+i)=false) (u : Nat) (enough : K+1≤u) (hu : u≤q) :
    cell (t+u) 1=true := by
  obtain ⟨v,h1,h2,on⟩ := Capture.near_white_run (K+1) (by omega : K+1+1≤K+2)
    (fun s hs => white s (by omega)) near
  have v1 : v=1 := by omega
  subst v
  have endOn := Rule30BlackRuns.black_stays (t+(K+1)) (u-(K+1))
    (fun i hi => by simpa only [center,Nat.add_assoc] using white (K+1+i) (by omega)) on
    (u-(K+1)) (Nat.le_refl _)
  simpa only [show t+(K+1)+(u-(K+1))=t+u by omega] using endOn

/-- Suppose a period starts with q white ticks followed by b black ticks
and then K arbitrary ticks. The black block has at most 9K+8 ticks. -/
theorem black_suffix_short {a p q b K : Nat} (hp : 0<p) (per : PeriodFrom a p)
    (len : q+b+K=p) (part : ∀ i, i<q+b → center (a+i)=decide (q≤i)) :
    b<9*(K+1) := by
  apply Nat.lt_of_not_ge
  intro long
  let A := fun m : Nat => a+(q+b)+m*p
  have endEq (m : Nat) : A m+K = a+(m+1)*p := by dsimp [A]; rw [Nat.add_mul,Nat.one_mul]; omega
  have phase (m i : Nat) : center (a+m*p+i)=center (a+i) := by
    rw [show a+m*p+i=a+i+m*p by omega]
    exact periodic_mul per m _ (by omega)
  have entry (m : Nat) : Shield (A m) K ∧ Capture.Near (A m+K) (K+2) := by
    apply enter (by dsimp [A]; omega)
    intro s hs
    rw [show A m-9*(K+1)+s=a+m*p+(q+b-9*(K+1)+s) by dsimp [A]; omega,
        phase,part _ (by omega)]
    exact decide_eq_true (by omega)
  have middle (m i : Nat) (hi : i<q+b) :
      center (A m+K+i)=decide (q≤i) := by rw [endEq,phase,part i hi]
  have tail (m i : Nat) (lo : K+1≤i) (hi : i≤q) : cell (A m+K+i) 1=true := by
    apply captured (entry m).2 (q:=q) _ i lo hi
    intro s hs
    rw [middle _ _ (by omega)]
    exact decide_eq_false (by omega)
  have phases (m s : Nat) (hs : s<p) :
      Rule30MaskedJen.orCol 0 (A (m+1)+s)=Rule30MaskedJen.orCol 0 (A m+s) := by
    have drv (i : Nat) : cell (A (m+1)+i) 0=cell (A m+i) 0 := by
      rw [show A (m+1)+i=A m+i+p by dsimp [A]; rw [Nat.add_mul,Nat.one_mul]; omega]
      exact per _ (by dsimp [A]; omega)
    change (cell (A (m+1)+s) 0 || cell (A (m+1)+s) 1)=(cell (A m+s) 0 || cell (A m+s) 1)
    rw [drv]
    by_cases early : s<2*(K+1)
    · have bands (i : Int) (lo : 1≤i) (hi : i≤(2*(K+1) : Nat)) :
          cell (A (m+1)) i=cell (A m) i :=
        ((entry (m+1)).1 i lo (by omega)).trans ((entry m).1 i lo (by omega)).symm
      rw [Rule30BlackRuns.cone_agree _ _ (2*(K+1)) drv bands s 1 (by decide) (by omega)]
    · by_cases whites : s<K+q
      · have read (n : Nat) : cell (A n+s) 1=true := by
          simpa only [show A n+K+(s-K)=A n+s by omega] using tail n (s-K) (by omega) (by omega)
        rw [read,read]
      · have on := middle m (s-K) (by omega)
        rw [show A m+K+(s-K)=A m+s by omega,decide_eq_true (by omega : q≤s-K)] at on
        change cell (A m+s) 0=true at on
        simp [on]
  apply Rule30MaskedJen.orCol_not_eventuallyPeriodic 0 ⟨a,p,hp,per⟩
  exact ⟨a+(q+b)+2*p,p,hp,phase_periodic _ (a+(q+b)) p hp
    (fun m _ s hs => phases m s hs)⟩

/-- One possible block of n black-containing phases leaves too much white
padding once p reaches n plus `Rule30ArbitraryWhitePadding.paddingThreshold n`. The block is the last n
ticks of the stated period. -/
private theorem padded_period {a p n : Nat} (hp : 0<p) (per : PeriodFrom a p)
    (off : ∀ i, i<p-n → center (a+i)=false) :
    p<n+paddingThreshold n := by
  apply Nat.lt_of_not_ge
  intro big
  let A := a+(p-n)
  have per' : PeriodFrom A p := fun t ht => per t (by dsimp [A] at ht; omega)
  have white (i : Nat) (lo : n≤i) (hi : i<p) : center (A+i)=false := by
    rw [show A+i=a+(i-n)+p by dsimp [A]; omega,per _ (by omega)]
    exact off _ (by omega)
  obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp (Rule30BlackPhasePeriods.count_positive hp per')
  obtain ⟨htp,on⟩ := Rule30BlackPhasePeriods.mem_offsets.mp ht
  have inside : t<n := by
    apply Nat.lt_of_not_ge
    intro late
    simp [white _ late htp] at on
  obtain ⟨i,lo,hi,on'⟩ := black_outside_block per' (n:=n) (by omega) (by omega) ⟨t,inside,on⟩
  simp [white _ lo hi] at on'

/-- If the centre is nondecreasing for all but the final K ticks of its
period, the period is at most singly exponential in K. -/
theorem sorted_near_period {a p q K : Nat} (hp : 0<p) (per : PeriodFrom a p)
    (part : ∀ i, i<p-K → center (a+i)=decide (q≤i)) :
    p<(10*K+8)+paddingThreshold (10*K+8) := by
  let n := 10*K+8
  apply padded_period (n:=n) hp per
  intro i hi
  have enough : K≤p := by dsimp [n] at hi; omega
  let w := min q (p-K)
  let b := p-K-w
  have shape (j : Nat) (hj : j<w+b) : center (a+j)=decide (w≤j) := by
    rw [part j (by dsimp [w,b] at hj; omega)]
    congr 1
    apply propext
    dsimp [w,b] at *
    omega
  have short := black_suffix_short (q:=w) (b:=b) (K:=K) hp per
    (by dsimp [w,b]; omega) shape
  rw [part _ (by dsimp [n] at hi; omega)]
  apply decide_eq_false
  dsimp [n,w,b] at *
  omega

/-- The centre profile supplied at odd offset is nondecreasing. When its
visible length comes within K of one full proposed period, that period is
bounded by a computable singly exponential function of K alone. -/
theorem odd_near_period {a j L T p K : Nat} (hp : 0<p) (per : PeriodFrom T p)
    (late : T≤a) (odd : j%2=1) (w : WhiteRun a j L) (near : j+p≤L+K) :
    p<(10*K+8)+paddingThreshold (10*K+8) := by
  obtain ⟨l,profile⟩ := west_of_white a L j w
  apply sorted_near_period (a:=a) (q:=l+1-j) hp (fun t ht => per t (by omega))
  intro u hu
  have h := profile j u (by omega)
  rw [Int.sub_self] at h
  change cell (a+u) 0=_
  rw [h]
  unfold preRow
  congr 1
  apply propext
  omega

theorem odd_growing_deficit {a j L T p : Nat} (K : Nat) (hp : 0<p)
    (large : (10*K+8)+paddingThreshold (10*K+8)≤p) (per : PeriodFrom T p)
    (late : T≤a) (odd : j%2=1) (w : WhiteRun a j L) : L+K<j+p := by
  apply Nat.lt_of_not_ge
  intro near
  exact Nat.not_lt_of_ge large (odd_near_period hp per late odd w near)

end Ruliology.CellularAutomata.Rule30Certificates.OddDeficit
