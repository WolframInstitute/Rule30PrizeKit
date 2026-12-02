module

public import Ruliology.CellularAutomata.Rule30Certificates.CyclicClusters

/-! Enumerating all the physical black dates of a proposed singleton period. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BlackPhasePeriods

open Rule30Prize Rule30Jen Rule30Certificates
open PeriodBudget CyclicClusters

/-- The increasing offsets of the black ticks in the first complete period
beginning at the proposed onset. -/
def offsets (a p : Nat) : List Nat := (List.range p).filter fun u => center (a+u)

theorem mem_offsets {a p r : Nat} : r ∈ offsets a p ↔ r<p ∧ center (a+r)=true := by
  simp [offsets]

theorem periodic_at {a p : Nat} (per : PeriodFrom a p) (r q : Nat) :
    center (a+q*p+r)=center (a+r) := by
  rw [show a+q*p+r=a+r+q*p by omega]
  exact periodic_mul per q _ (by omega)

theorem offset_of_black {a p t : Nat} (hp : 0<p) (per : PeriodFrom a p)
    (late : a≤t) (black : center t=true) : (t-a)%p ∈ offsets a p := by
  have d := Nat.mod_add_div (t-a) p
  rw [Nat.mul_comm p ((t-a)/p)] at d
  exact mem_offsets.mpr ⟨Nat.mod_lt _ hp, (periodic_at per ((t-a)%p) ((t-a)/p)).symm.trans
    (by rwa [show a+(t-a)/p*p+(t-a)%p=t by omega])⟩

theorem count_positive {a p : Nat} (hp : 0<p) (per : PeriodFrom a p) :
    0<(offsets a p).length := by
  have lateBlack : ∃ t, a≤t ∧ center t=true := by
    apply Classical.byContradiction
    intro h
    exact center_not_eventually_constant ⟨a,false,fun t ht =>
      Bool.eq_false_iff.mpr (fun on => h ⟨t,ht,on⟩)⟩
  obtain ⟨t,late,on⟩ := lateBlack
  exact List.length_pos_iff_exists_mem.mpr ⟨_,offset_of_black hp per late on⟩

def date (a p : Nat) (l : List Nat) (h : 0<l.length) (i : Nat) : Nat :=
  a+i/l.length*p+l[i%l.length]'(Nat.mod_lt _ h)

/-- The black dates enumerate the filtered offsets once per copy of the period.
Their exact translation by p and their white open intervals discharge every
schedule hypothesis of the cyclic cluster bound. -/
def physical_dates {a p : Nat} (hp : 0<p) (per : PeriodFrom a p) :
    Dates a p (offsets a p).length := by
  let l := offsets a p
  have hk : 0<l.length := count_positive hp per
  let d := date a p l hk
  have bits (i : Nat) (hi : i<l.length) : l[i]<p ∧ center (a+l[i])=true :=
    mem_offsets.mp (List.getElem_mem (l:=l) hi)
  have inc {i j : Nat} (hij : i<j) : d i<d j := by
    have qi : i/l.length≤j/l.length := Nat.div_le_div_right (by omega)
    have hi := Nat.mod_lt i hk
    have hj := Nat.mod_lt j hk
    dsimp [d,date]
    by_cases eq : i/l.length=j/l.length
    · have di := Nat.mod_add_div i l.length
      have dj := Nat.mod_add_div j l.length
      rw [eq] at di
      have sort : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
      have smaller := List.pairwise_iff_getElem.mp sort _ _ hi hj (by omega)
      rw [eq]
      omega
    · have gap : (i/l.length+1)*p≤j/l.length*p :=
        Nat.mul_le_mul_right p (by omega)
      rw [Nat.add_mul,Nat.one_mul] at gap
      have bound := (bits _ hi).1
      omega
  have occurrence {t : Nat} (lt : a≤t) (on : center t=true) : ∃ i, d i=t := by
    have inList : (t-a)%p ∈ l := offset_of_black hp per lt on
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp inList
    refine ⟨j+((t-a)/p)*l.length,?_⟩
    dsimp [d,date]
    simp only [Nat.add_mul_div_right _ _ hk,Nat.div_eq_of_lt hj,Nat.zero_add,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hj,eq]
    have sum := Nat.mod_add_div (t-a) p
    rw [Nat.mul_comm p ((t-a)/p)] at sum
    omega
  refine ⟨d,by dsimp [d,date]; omega,fun i => inc (by omega),?_,?_,?_⟩
  · intro i
    change date a p l hk (i+l.length)=date a p l hk i+p
    unfold date
    simp only [Nat.add_div_right _ hk,Nat.add_mod_right,Nat.add_mul,Nat.one_mul]
    omega
  · intro i
    dsimp [d,date]
    rw [periodic_at per]
    exact (bits _ (Nat.mod_lt i hk)).2
  · intro i t lo hi
    apply Bool.eq_false_iff.mpr
    intro black
    obtain ⟨j,hit⟩ := occurrence (by dsimp [d,date] at lo; omega) black
    by_cases le : j≤i
    · by_cases eq : j=i
      · subst j; omega
      · have less := inc (show j<i by omega); omega
    · by_cases eq : j=i+1
      · subst j; omega
      · have more := inc (show i+1<j by omega); omega

/-- A directly applicable bound on every positive candidate period with at
most K black ticks per cycle. The proposed period need not be least. -/
theorem period_bound_of_count {a p K : Nat} (hp : 0<p) (per : PeriodFrom a p)
    (h : (List.range p).countP (fun r => center (a+r)) ≤ K) : p ≤ CyclicClusters.bound K := by
  apply CyclicClusters.period_bound (physical_dates hp per) hp (count_positive hp per) _ per
  simpa only [List.countP_eq_length_filter,offsets] using h

/-- The finite cycle count is exactly the increment of the kit's black count. -/
theorem count_eq_increment (a p : Nat) :
    (List.range p).countP (fun r => center (a+r)) = blackCount (a+p)-blackCount a := by
  unfold blackCount
  rw [←List.countP_eq_length_filter,←List.countP_eq_length_filter,List.range_add,
      List.countP_append,List.countP_map]
  simp [Function.comp_def]

theorem period_bound_of_increment {a p K : Nat} (hp : 0<p) (per : PeriodFrom a p)
    (h : blackCount (a+p)-blackCount a ≤ K) : p ≤ CyclicClusters.bound K :=
  period_bound_of_count hp per ((count_eq_increment a p) ▸ h)

end Ruliology.CellularAutomata.Rule30BlackPhasePeriods
