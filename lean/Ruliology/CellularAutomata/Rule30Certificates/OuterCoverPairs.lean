module

public import Ruliology.CellularAutomata.Rule30Certificates.OuterCoverPairChecks

/-! An explicit certificate interface for the 174-member two-stage bound. `prefixOK`
and `weightOK` are the two closed finite calculations in the accompanying exact census. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OuterCover.PairRevision
open Ruliology.CellularAutomata Rule30ZeroBoundary IntegerForm Rule30LateTwins

private theorem mod_R (k u : Nat) :
    R (u % 2^(k+2)) % 2^k = R u % 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < k
  · have hi : i < k+2 := by omega
    have hi1 : 1+i < k+2 := by omega
    have hi2 : 2+i < k+2 := by omega
    simp [R,Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftRight,h,hi,hi1,hi2]
  · simp [Nat.testBit_mod_two_pow,h]

private theorem drivers_low (k u : Nat) : drivers k (u%4^k) = drivers k u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [drivers]
    congr 1
    · rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)
    · rw [← ih (R (u%4^(k+1))), ← ih (R u)]
      congr 1
      have e : (4:Nat) = 2^2 := by decide
      rw [e,← Nat.pow_mul,← Nat.pow_mul, Nat.mul_succ]
      exact mod_R _ _

private def follow : List Nat → List Nat → List Nat
  | [], xs => xs
  | d::ds, xs => follow ds (children d xs)

private theorem follow_hit (ds xs : List Nat) {x : Nat} (hx : x ∈ xs) :
    drive ds x ∈ follow ds xs := by
  induction ds generalizing xs x with
  | nil => exact hx
  | cons d ds ih => exact ih (children d xs) (step_mem hx)

private theorem prefix_sound (ds xs : List Nat) (p : Nat)
    (legal : ∀ d ∈ ds, d < 4) (ok : checkPrefix ds.length p xs = true) :
    small (prefixCap (code ds p)) 5 (follow ds xs) = true := by
  induction ds generalizing xs p with
  | nil => exact ok
  | cons d ds ih =>
    have hd := legal d List.mem_cons_self
    have mem : d ∈ ([0,1,2,3] : List Nat) := by simp; omega
    exact ih _ _ (fun i hi => legal i (List.mem_cons_of_mem _ hi))
      (List.all_eq_true.mp ok d mem)

private theorem code_weight (u : Nat) :
    weight u = prefixCap (code (drivers 5 u) 0) := by
  have closed : ∀ x ∈ List.range 1024,
      weight x = prefixCap (code (drivers 5 x) 0) := by decide +kernel
  rw [← drivers_low 5 u]
  simpa [weight,Nat.mod_mod] using closed (u%1024) (List.mem_range.mpr (by omega))

private theorem weight_le (x : Nat) : weight x ≤ 23 := by
  have h : ∀ x ∈ List.range 1024, weight x ≤ 23 := by decide +kernel
  simpa [weight] using h (x%1024) (List.mem_range.mpr (by omega))

private theorem drivers_append (n m u : Nat) :
    drivers (n+m) u = drivers n u ++ drivers m (iterR n u) := by
  induction n generalizing u with
  | zero => simp [drivers,iterR]
  | succ n ih => simpa [Nat.succ_add,drivers,iterR] using congrArg (u%4 :: ·) (ih (R u))

private theorem drive_append (a b : List Nat) (x : Nat) :
    drive (a++b) x = drive b (drive a x) := by
  induction a generalizing x with
  | nil => rfl
  | cons d a ih => exact ih (step d x)

private theorem nodup_trim (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,nodup_trim _⟩
termination_by xs.length
decreasing_by
  have := List.length_filter_le (fun b => !b == x) xs
  simpa using Nat.lt_succ_of_le this

theorem extensions_weight
    (prefixOK : checkPrefix 5 0 (List.range 1024) = true) (u : Nat) :
    (extensions u).length ≤ weight u := by
  let ds := drivers 5 u
  let es := drivers 5 (iterR 5 u)
  have ok := prefix_sound ds (List.range 1024) 0 (drivers_legal 5 u)
    (by simpa [ds,drivers_length] using prefixOK)
  obtain ⟨C,len,hit⟩ := small_sound es (follow ds (List.range 1024))
    (drivers_legal 5 (iterR 5 u)) (by simpa [es,drivers_length] using ok)
  let lift := fun w => 1024*iterR 10 u+w
  have sub : extensions u ⊆ C.map lift := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := (mem_extensions_iff _ _).mp hw
    let r := 1024*u+x
    have hr : r >>> 10 = u := by dsimp [r]; rw [Nat.shiftRight_eq_div_pow]; omega
    have hx' : r%1024=x := by dsimp [r]; omega
    have h := hit _ (follow_hit ds (List.range 1024) (List.mem_range.mpr hx))
    have eq : ds++es=drivers 10 u := (drivers_append 5 5 u).symm
    rw [←drive_append,eq,←hr,←hx',drive_physical] at h
    apply List.mem_map.mpr
    refine ⟨_,h,?_⟩
    have shift := iterR_shiftRight 10 r 10
    rw [hr,Nat.shiftRight_eq_div_pow] at shift
    dsimp [lift]
    rw [←shift]
    exact Nat.div_add_mod _ _
  have hh := (nodup_trim _).length_le_of_subset sub
  rw [List.length_map] at hh
  rw [code_weight]
  exact Nat.le_trans hh len

private theorem weight_bound (xs : List Nat) : weightSum xs ≤ xs.length*23 := by
  induction xs with
  | nil => simp [weightSum]
  | cons x xs ih =>
    simp only [weightSum,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    have := weight_le x
    omega

private theorem weighted_sound (ds xs : List Nat)
    (legal : ∀ d ∈ ds, d < 4) (ok : checkWeighted ds.length xs = true) :
    ∃ C : List Nat, weightSum C ≤ 174 ∧ ∀ x ∈ xs, drive ds x ∈ C := by
  induction ds generalizing xs with
  | nil => exact ⟨xs,of_decide_eq_true ok,fun _ hx => hx⟩
  | cons d ds ih =>
    by_cases h : xs.length*23 ≤ 174
    · refine ⟨xs.map (drive (d::ds)),?_,fun _ hx => List.mem_map_of_mem hx⟩
      exact Nat.le_trans (weight_bound _) (by simpa using h)
    · simp only [List.length_cons,checkWeighted,decide_eq_true_eq,Bool.or_eq_true,
        List.all_eq_true] at ok
      have hd := legal d List.mem_cons_self
      have mem : d ∈ ([0,1,2,3] : List Nat) := by simp; omega
      obtain ⟨C,len,hit⟩ := ih (children d xs)
        (fun i hi => legal i (List.mem_cons_of_mem _ hi)) (ok.resolve_left h d mem)
      exact ⟨C,len,fun x hx => hit _ (step_mem hx)⟩

private theorem flat_weight {f : Nat → List Nat} (xs : List Nat)
    (h : ∀ x, (f x).length ≤ weight x) :
    (xs.flatMap f).length ≤ weightSum xs := by
  induction xs with
  | nil => simp [weightSum]
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,weightSum,List.map_cons,List.sum_cons] at *
    exact Nat.add_le_add (h x) ih

/-- Each entry is a distinct final twenty-cell extension. -/
def paired (u : Nat) : List Nat := ((extensions u).flatMap extensions).eraseDups

theorem paired_size_of_checks
    (prefixOK : checkPrefix 5 0 (List.range 1024) = true)
    (weightOK : checkWeighted 10 (List.range 1024) = true) (u : Nat) :
    (paired u).length ≤ 174 := by
  obtain ⟨C,sz,hit⟩ := weighted_sound (drivers 10 u) (List.range 1024)
    (drivers_legal 10 u) (by simpa [drivers_length] using weightOK)
  let ext := fun x => extensions (1024*iterR 10 u + x%1024)
  have bound (x : Nat) : (ext x).length ≤ weight x := by
    simpa [ext,weight] using extensions_weight prefixOK (1024*iterR 10 u + x%1024)
  apply Nat.le_trans (List.Nodup.length_le_of_subset (nodup_trim _) (l₂ := C.flatMap ext) ?_)
    (Nat.le_trans (flat_weight C bound) sz)
  intro w hw
  obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hw)
  obtain ⟨x,hx,rfl⟩ := (mem_extensions_iff _ _).mp hv
  let r := 1024*u+x
  have hr : r >>> 10 = u := by dsimp [r]; rw [Nat.shiftRight_eq_div_pow]; omega
  have hx' : r%1024=x := by dsimp [r]; omega
  have low := hit _ (List.mem_range.mpr hx)
  rw [←hr,←hx',drive_physical] at low
  refine List.mem_flatMap.mpr ⟨_,low,?_⟩
  have hi := iterR_shiftRight 10 r 10
  rw [hr,Nat.shiftRight_eq_div_pow] at hi
  simp only [ext,Nat.mod_mod,←hi,Nat.div_add_mod]
  exact hw

private theorem pairs_mem (k x : Nat) :
    x ∈ bands paired k ↔ x ∈ bands extensions (2*k) := by
  induction k generalizing x with
  | zero => simp only [bands]
  | succ k ih =>
    rw [Nat.mul_succ]
    change x ∈ (bands paired k).flatMap paired ↔ x ∈ ((bands extensions (2*k)).flatMap extensions).flatMap extensions
    simp only [List.mem_flatMap,paired,List.mem_eraseDups]
    constructor
    · rintro ⟨a,ha,b,hb,hx⟩
      exact ⟨b,⟨a,(ih a).mp ha,hb⟩,hx⟩
    · rintro ⟨b,⟨a,ha,hb⟩,hx⟩
      exact ⟨a,(ih a).mpr ha,b,hb,hx⟩

/-- A uniform local bound on the distinct grandchildren propagates to every
depth at the original standard-age threshold. Odd depths take one ordinary extension. -/
theorem paired_cover_of_size {R : Nat} (localBound : ∀ u, (paired u).length ≤ R) (m : Nat) :
    ∃ C : List Nat, C.length ≤ R^(m/2)*23^(m%2) ∧
      ∀ y t : Nat, y ≠ 0 → 10*m+10 ≤ t → leading (10*m) (iter F t y) ∈ C := by
  let k := m/2
  have size := bands_size localBound k
  have h := (listed_band m).2
  rcases Nat.mod_two_eq_zero_or_one m with even | odd
  · refine ⟨bands paired k,?_,fun y t nz age => ?_⟩
    · simpa [even,k] using size
    · exact (pairs_mem k _).mpr (by simpa only [show 2*k=m by dsimp [k]; omega] using h y t nz age)
  · refine ⟨(bands paired k).flatMap extensions,?_,fun y t nz age => ?_⟩
    · have length (L : List Nat) : (L.flatMap extensions).length ≤ L.length*23 := by
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
          have := extensions_size x
          omega
      simpa [odd,k] using Nat.le_trans (length _) (Nat.mul_le_mul_right 23 size)
    · have raw := h y t nz age
      have eq : bands extensions m = (bands extensions (2*k)).flatMap extensions := by
        rw [show m=2*k+1 by dsimp [k]; omega]; rfl
      rw [eq] at raw
      obtain ⟨v,hv,hx⟩ := List.mem_flatMap.mp raw
      exact List.mem_flatMap.mpr ⟨v,(pairs_mem k v).mpr hv,hx⟩

/-- The two independent closed checks specialize the generic bridge to 174. -/
theorem paired_cover_of_checks
    (prefixOK : checkPrefix 5 0 (List.range 1024) = true)
    (weightOK : checkWeighted 10 (List.range 1024) = true) (m : Nat) :
    ∃ C : List Nat, C.length ≤ 174^(m/2)*23^(m%2) ∧
      ∀ y t : Nat, y ≠ 0 → 10*m+10 ≤ t → leading (10*m) (iter F t y) ∈ C :=
  paired_cover_of_size (paired_size_of_checks prefixOK weightOK) m

end Ruliology.CellularAutomata.Rule30OuterCover.PairRevision
