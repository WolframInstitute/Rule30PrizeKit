module

public import Ruliology.CellularAutomata.Rule30Coupled
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30RestartVisibility
public import Ruliology.CellularAutomata.Rule30WesternReferences
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryLanes
public import Ruliology.CellularAutomata.Rule30Orbit.WestTree
public import Ruliology.CellularAutomata.Rule30PeriodTwoMass

/-!
# An exact mass criterion for coupled center columns

Fix any binary sequence ω. Among rows matching ω at the center on dates
0 through n, count the initially black cells at distances 1 through n
on both sides together. The minimum is unbounded exactly when `CQ ω`
holds (`CQ_iff_mass`). Every horizon has a match supported in [−n,n]
(`prefix_realizable`). The center itself is excluded from the count.

Equivalently, for every m some n > m forces a black cell at a distance
in (m,n] in every such match (`CQ_iff_shell`). Indeed the finitely many
rows supported in [−m,m] have a common deadline for failure under `CQ ω`.
A white shell would preserve the entire observed center prefix on cutting
the row down to that interval. Iterating the shell condition gives the
mass lower bounds. No periodicity or growth rate is assumed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CoupledMass

open Rule30Realization (evol conf realize)
open Rule30Coupled (CQ CQ_iff_no_finite_config)
open Rule30LightCone (evol_window)
open Rule30RestartVisibility (trace)
open Rule30WesternReferences.Recurrent (Prefix separate)
open Rule30ZeroBoundaryLanes (pack pack_lt testBit_pack)
open Rule30Orbit.Coupled (unpack)
open Rule30PeriodTwoMass (cnt cnt_le cnt_mono cnt_stable)

/-- Initial black count on sites −1,…,−n and 1,…,n. -/
def mass (x : Int → Bool) (n : Nat) : Nat :=
  cnt (fun j => x (-(j:Int)-1)) n + cnt (fun j => x ((j:Int)+1)) n

/-- Prefix length n+1 includes date n. The row outside [−n,n] is unrestricted. -/
def UnboundedMass (ω : Nat → Bool) : Prop :=
  ∀ K : Nat, ∃ n : Nat, ∀ x : Int → Bool, Prefix (trace x) ω (n+1) → K < mass x n

/-- At every inner radius, a common outer radius forces a new black site. -/
def FreshShell (ω : Nat → Bool) : Prop :=
  ∀ m : Nat, ∃ n : Nat, m < n ∧ ∀ x : Int → Bool, Prefix (trace x) ω (n+1) →
    ∃ p : Int, m < p.natAbs ∧ p.natAbs ≤ n ∧ x p = true

private def encodeWindow (m : Nat) (x : Int → Bool) : Nat :=
  pack (fun i => x ((i:Int)-m)) (2*m+1)

private theorem cut (m : Nat) (x : Int → Bool) (p : Int) :
    unpack (encodeWindow m x) m p = if p.natAbs ≤ m then x p else false := by
  unfold unpack encodeWindow
  by_cases hp : p.natAbs ≤ m
  · have lo : 0 ≤ (m:Int)+p := by omega
    have hi : ((m:Int)+p).toNat < 2*m+1 := by omega
    have eq : (((m:Int)+p).toNat : Int) - m = p := by omega
    simp only [ite_eq_left lo, ite_eq_left hp, testBit_pack, decide_eq_true hi, Bool.true_and, eq]
  · rw [ite_eq_right hp]
    by_cases lo : 0 ≤ (m:Int)+p
    · have hi : ¬ ((m:Int)+p).toNat < 2*m+1 := by omega
      simp only [ite_eq_left lo, testBit_pack, decide_eq_false hi, Bool.false_and]
    · exact ite_eq_right lo

/-- Every finite center prefix can be realized with white exterior. -/
theorem prefix_realizable (ω : Nat → Bool) (n : Nat) :
    ∃ x : Int → Bool, (∀ p : Int, n < p.natAbs → x p = false) ∧
      Prefix (trace x) ω (n+1) := by
  let R : Int → Bool := fun _ => false
  let y := conf R ω
  refine ⟨unpack (encodeWindow n y) n, ?_, ?_⟩
  · intro p hp
    rw [cut, ite_eq_right (by omega)]
  · intro t ht
    change evol (unpack (encodeWindow n y) n) t 0 = ω t
    calc
      _ = evol y t 0 := by
        apply evol_window
        intro p lo hi
        rw [cut, ite_eq_left (by omega)]
      _ = ω t := (realize R ω).2 t

private theorem shell_of_CQ {ω : Nat → Bool} (h : CQ ω) : FreshShell ω := by
  intro m
  let rows := (List.range (2^(2*m+1))).map (fun z => trace (unpack z m))
  obtain ⟨d, distinguish⟩ := separate (ω :: rows)
  let n := m+d+1
  refine ⟨n, by unfold n; omega, ?_⟩
  intro x hx
  apply Classical.byContradiction
  intro empty
  let y := unpack (encodeWindow m x) m
  have inside : ∀ p : Int, p.natAbs ≤ n → y p = x p := by
    intro p hp
    unfold y
    rw [cut]
    by_cases hpm : p.natAbs ≤ m
    · exact ite_eq_left hpm
    · rw [ite_eq_right hpm]
      cases b : x p with
      | false => rfl
      | true => exact False.elim (empty ⟨p, by omega, hp, b⟩)
  have mem : trace y ∈ rows := by
    have bound : encodeWindow m x < 2^(2*m+1) :=
      pack_lt (fun i => x ((i:Int)-m)) (2*m+1)
    exact List.mem_map.mpr ⟨encodeWindow m x, List.mem_range.mpr bound, rfl⟩
  have same : Prefix (trace y) ω d := by
    intro t ht
    have le : t ≤ n := by unfold n; omega
    have eq : evol y t 0 = evol x t 0 :=
      evol_window (fun p lo hi => inside p (by omega))
    exact eq.trans (hx t (by omega))
  have whole := distinguish (trace y) (List.mem_cons.mpr (Or.inr mem))
    ω (List.mem_cons.mpr (Or.inl rfl)) same
  apply (CQ_iff_no_finite_config ω).mp h
  refine ⟨y, ⟨m, ?_⟩, fun t => congrFun whole t⟩
  intro p hp
  unfold y
  rw [cut, ite_eq_right (by omega)]

private theorem mass_mono (x : Int → Bool) {m n : Nat} (h : m ≤ n) :
    mass x m ≤ mass x n :=
  Nat.add_le_add (cnt_mono (fun j => x (-(j:Int)-1)) h)
    (cnt_mono (fun j => x ((j:Int)+1)) h)

private theorem mass_rises {x : Int → Bool} {m n : Nat} {p : Int}
    (lo : m < p.natAbs) (hi : p.natAbs ≤ n) (black : x p = true) :
    mass x m < mass x n := by
  let j := p.natAbs - 1
  have left := mass_mono x (show m ≤ j by unfold j; omega)
  have right := mass_mono x (show j+1 ≤ n by unfold j; omega)
  have key : ∀ f g : Nat → Bool, (f j = true ∨ g j = true) →
      cnt f j + cnt g j < cnt f (j+1) + cnt g (j+1) := by
    intro f g h
    simp only [cnt]
    rcases h with h | h <;> rw [if_pos h] <;> split <;> omega
  have step : mass x j < mass x (j+1) := by
    unfold mass
    by_cases neg : p < 0
    · apply key
      left
      show x (-(j:Int)-1) = true
      rw [show -(j:Int)-1 = p by unfold j; omega]
      exact black
    · apply key
      right
      show x ((j:Int)+1) = true
      rw [show (j:Int)+1 = p by unfold j; omega]
      exact black
  exact Nat.lt_of_le_of_lt left (Nat.lt_of_lt_of_le step right)

private theorem mass_of_shell {ω : Nat → Bool} (h : FreshShell ω) : UnboundedMass ω := by
  have aux : ∀ k : Nat, ∃ m : Nat, ∀ x : Int → Bool,
      Prefix (trace x) ω (m+1) → k ≤ mass x m := by
    intro k
    induction k with
    | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨m, bound⟩ := ih
      obtain ⟨n, lt, shell⟩ := h m
      refine ⟨n, ?_⟩
      intro x hx
      obtain ⟨p, lo, hi, black⟩ := shell x hx
      have prev := bound x (fun t ht => hx t (by omega))
      exact Nat.lt_of_le_of_lt prev (mass_rises lo hi black)
  intro K
  exact aux (K+1)

private theorem count_bound (f : Nat → Bool) {m : Nat}
    (h : ∀ i, m ≤ i → f i = false) (n : Nat) : cnt f n ≤ m := by
  by_cases le : n ≤ m
  · exact Nat.le_trans (cnt_le f n) le
  rw [cnt_stable f h n (by omega)]
  exact cnt_le f m

private theorem CQ_of_mass {ω : Nat → Bool} (h : UnboundedMass ω) : CQ ω := by
  apply (CQ_iff_no_finite_config ω).mpr
  rintro ⟨x, ⟨m, white⟩, full⟩
  obtain ⟨n, bound⟩ := h (m+m)
  have big := bound x (fun t _ => full t)
  have small : mass x n ≤ m+m :=
    Nat.add_le_add
      (count_bound (fun j => x (-(j:Int)-1)) (m := m)
        (fun j hj => white (-(j:Int)-1) (by omega)) n)
      (count_bound (fun j => x ((j:Int)+1)) (m := m)
        (fun j hj => white ((j:Int)+1) (by omega)) n)
  exact Nat.not_lt_of_ge small big

/-- A new occupied shell beyond every fixed radius is equivalent to CQ. -/
theorem CQ_iff_shell (ω : Nat → Bool) : CQ ω ↔ FreshShell ω :=
  ⟨shell_of_CQ, fun h => CQ_of_mass (mass_of_shell h)⟩

/-- No finite realization exactly when the minimum initial mass of a
matching cone is unbounded. Both halves contribute to the same budget. -/
theorem CQ_iff_mass (ω : Nat → Bool) : CQ ω ↔ UnboundedMass ω :=
  ⟨fun h => mass_of_shell (shell_of_CQ h), CQ_of_mass⟩

end Ruliology.CellularAutomata.Rule30CoupledMass
