module

public import Ruliology.CellularAutomata.Rule30Certificates.PeriodBudget
public import Ruliology.CellularAutomata.Rule30LeftUnbounded

/-! Period lengths with at most K black phases admit an explicit bound
depending only on K. Empty scales in the list of inter-black spacings produce
the variable-island schedules excluded by PeriodBudget. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.CyclicClusters
open Rule30Prize Rule30ArbitraryWhitePadding PeriodBudget

structure Dates (a p k : Nat) where
  time : Nat → Nat
  late : a≤time 0
  increasing : ∀ i, time i < time (i+1)
  cycle : ∀ i, time (i+k)=time i+p
  black : ∀ i, center (time i)=true
  clear : ∀ i t, time i<t → t<time (i+1) → center t=false

def scale (K : Nat) : Nat → Nat
  | 0 => 1
  | s+1 => max (scale K s+1) (paddingThreshold (K*scale K s+1)+1)

def bound (K : Nat) := K*scale K (K+1)

private theorem grows (K s : Nat) : scale K s < scale K (s+1) :=
  Nat.le_max_left _ _

private theorem mono (K : Nat) {i j : Nat} (le : i≤j) : scale K i ≤ scale K j := by
  induction j with
  | zero => rw [show i=0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i≤j
    · exact Nat.le_trans (ih h) (Nat.le_of_lt (grows K j))
    · rw [show i=j+1 by omega]; exact Nat.le_refl _

private def gap {a p k : Nat} (d : Dates a p k) (i : Nat) := d.time (i+1)-d.time i

private theorem length_gap {a p k : Nat} (d : Dates a p k) (i : Nat) :
    d.time i+gap d i=d.time (i+1) := by
  dsimp [gap]
  have := d.increasing i
  omega

private theorem gap_residue {a p k : Nat} (d : Dates a p k) (hk : 0<k) (i : Nat) :
    gap d i=gap d (i%k) := by
  have cyc (u : Nat) : gap d (u+k)=gap d u := by
    unfold gap
    rw [show u+k+1=u+1+k by omega,d.cycle,d.cycle]
    omega
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i<k
    · rw [Nat.mod_eq_of_lt small]
    · have eq : i-k+k=i := by omega
      have h := ih (i-k) (by omega)
      have mod_eq : (i-k)%k=i%k := by conv => rhs; rw [←eq,Nat.add_mod_right]
      rw [←cyc (i-k),eq] at h
      rwa [mod_eq] at h

/-- Among the K+1 consecutive open spacing bands one has no representative
among ≤K gaps. The omitted lower and upper endpoints count as short and long. -/
private theorem empty_band {a p k K : Nat} (d : Dates a p k) (hk : 0<k) (cap : k≤K) :
    ∃ s, s≤K ∧ ∀ i, gap d i≤scale K s ∨ scale K (s+1)≤gap d i := by
  classical
  apply Classical.byContradiction
  intro missing
  have bad (s : Nat) (hs : s≤K) : ∃ r, r<k ∧ scale K s<gap d r ∧ gap d r<scale K (s+1) := by
    apply Classical.byContradiction
    intro h
    apply missing
    refine ⟨s,hs,fun i => ?_⟩
    rw [gap_residue d hk i]
    have hr := Nat.mod_lt i hk
    by_cases short : gap d (i%k)≤scale K s
    · exact Or.inl short
    · exact Or.inr (Nat.le_of_not_gt (fun lt => h ⟨_,hr,by omega,lt⟩))
  let ix (s : Nat) := if h : s≤K then Classical.choose (bad s h) else 0
  have spec (s : Nat) (h : s≤K) : ix s<k ∧ scale K s<gap d (ix s) ∧ gap d (ix s)<scale K (s+1) := by
    simpa only [ix,dite_eq_left h] using Classical.choose_spec (bad s h)
  have ord {s t : Nat} (h : s<t) (ht : t≤K) : ix s≠ix t := by
    intro eq
    have first := (spec s (by omega)).2.2
    have second := (spec t ht).2.1
    have middle := mono K (show s+1≤t by omega)
    rw [eq] at first
    omega
  have count := Rule30LeftUnbounded.pigeonhole k (K+1) ix (fun i hi => (spec i (by omega)).1)
    (fun i j hi hj eq => by
      rcases Nat.lt_trichotomy i j with a | b | c
      · exact False.elim (ord a (by omega) eq)
      · exact b
      · exact False.elim (ord c (by omega) eq.symm))
  omega

private theorem span {a p k n : Nat} (d : Dates a p k) (i m : Nat)
    (short : ∀ j, j<m → gap d (i+j)≤n) : d.time (i+m)≤d.time i+m*n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have earlier := ih (fun j hj => short j (by omega))
    have last := short m (by omega)
    have eq := length_gap d (i+m)
    rw [Nat.succ_mul,←Nat.add_assoc]
    omega

private theorem first_hit {P : Nat → Prop} {v : Nat} (hit : P v) :
    ∃ j, j≤v ∧ P j ∧ ∀ h, h<j → ¬P h := by
  classical
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases prev : ∃ h, h<v ∧ P h
    · obtain ⟨h,lt,p⟩ := prev
      obtain ⟨j,le,pj,first⟩ := ih h lt p
      exact ⟨j,by omega,pj,first⟩
    · exact ⟨v,Nat.le_refl _,hit,fun h lt ph => prev ⟨h,lt,ph⟩⟩

/-- The explicit bound is independent of the transient, period, and positions
of the black dates. The proposed period need not be least. -/
theorem period_bound {a p k K : Nat} (d : Dates a p k) (hp : 0<p) (hk : 0<k)
    (cap : k≤K) (per : PeriodFrom a p) : p≤bound K := by
  classical
  apply Nat.le_of_not_gt
  intro longP
  obtain ⟨s,hs,splitGap⟩ := empty_band d hk cap
  let w := scale K s
  let n := K*w+1
  have limit : K*w≤bound K := Nat.mul_le_mul_left K (mono K (show s≤K+1 by omega))
  have pad : paddingThreshold n+1 ≤ scale K (s+1) := Nat.le_max_right _ _
  have someBig (i : Nat) : ∃ j, j<k ∧ scale K (s+1)≤gap d (i+j) := by
    apply Classical.byContradiction
    intro none
    have sh (j : Nat) (lt : j<k) : gap d (i+j)≤w := by
      rcases splitGap (i+j) with h | h
      · exact h
      · exact False.elim (none ⟨j,lt,h⟩)
    have total := span d i k sh
    rw [d.cycle] at total
    have kc := Nat.mul_le_mul_right w cap
    omega
  have block (i : Nat) : ∃ v, Island n (d.time i) (d.time v) := by
    obtain ⟨h,hk',big⟩ := someBig i
    obtain ⟨j,le,whole,first⟩ := first_hit (P:=fun j => scale K (s+1)≤gap d (i+j)) big
    have short (l : Nat) (lt : l<j) : gap d (i+l)≤w :=
      (splitGap (i+l)).resolve_right (first l lt)
    have within := span d i j short
    have kc := Nat.mul_le_mul_right w (show j≤K by omega)
    have monot (z : Nat) : d.time i≤d.time (i+z) := by
      induction z with
      | zero => simp
      | succ z ih =>
        have step := d.increasing (i+z)
        rw [←Nat.add_assoc]
        omega
    have lo := monot j
    let off := d.time (i+j)-d.time i
    have index : d.time i+off=d.time (i+j) := by dsimp [off]; omega
    have last := length_gap d (i+j)
    refine ⟨i+j+1,off,?_,?_,?_,?_⟩
    · dsimp [off,n]; omega
    · rw [index]; exact d.black _
    · rw [index]
      omega
    · rw [index]; exact d.clear (i+j)
  let next (i : Nat) := Classical.choose (block i)
  let index (m : Nat) : Nat := Nat.rec (motive:=fun _ => Nat) 0 (fun _ j => next j) m
  apply no_island_schedule hp (show 0<n by dsimp [n]; omega) per (fun m => d.time (index m)) d.late
  intro m
  exact Classical.choose_spec (block (index m))

end Ruliology.CellularAutomata.Rule30Certificates.CyclicClusters
