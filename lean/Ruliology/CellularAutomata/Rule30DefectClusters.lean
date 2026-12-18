module

public import Ruliology.CellularAutomata.Rule30MultiEpochDefects

/-!
# Defect clusters of the white restart: post-cancellation front scan and multi-epoch chains

Fix a driver `c`, two left halves `X`, `Y`, the difference `Δ_t = Dif c X Y t` and the reference
evolution `B_t = L c Y t`. Every site `p ≤ -1` of `Δ_t` falls into one of five local patterns, on
which `Rule30DefectRecurrence.dif_recurrence` simplifies to:

* two adjacent defects `Δ(p) = Δ(p+1) = 1`: `Δ'(p) = ¬(Δ(p-1) ⊕ B(p) ⊕ B(p+1))` (`pair_site`), so
  inside a run of defects `Δ'(p) = B(p) ⊕ B(p+1)` (`interior_site`) and at its western end
  `Δ'(p) = ¬(B(p) ⊕ B(p+1))` (`west_edge_site`);
* eastern end of a run, `Δ(p) = 1`, `Δ(p+1) = 0`: `Δ'(p) = Δ(p-1) ⊕ ¬B(p+1)` (`east_end_site`);
* clear site just west of a defect: `Δ'(p) = Δ(p-1) ⊕ ¬B(p)` (`gap_site`);
* clear site with a clear eastern neighbour: `Δ'(p) = Δ(p-1)` (`clear_pair_site`).

**Defect clusters.** `DefectCluster Δ r` says that `Δ` is `true` on `-1, …, -r` and `false` on
`-(r+1)`, with `r ≥ 2`; `ClusterAt Δ m r` is a run of `r` defects on `-m, …, -(m+r-1)` closed by a
clear site at `-(m+r)`. Every cancellation state `Δ_t(-1) = Δ_t(-2) = true` of the single-seed
difference `Delta s t` has a unique cluster length `r ≤ s + t` (`singleton_defect_cluster_exists`).
On a white step the cluster clears at `-1` (`defect_cluster_head`), its interior takes the adjacent
XOR of `B_t` (`defect_cluster_interior`: `Δ_{t+1}(p) = B_t(p) ⊕ B_t(p+1)` for `-r < p ≤ -2`), and
its western end takes the negation (`defect_cluster_tail`: `Δ_{t+1}(-r) = ¬(B_t(-r) ⊕ B_t(-r+1))`).

**Post-cancel front scan.** Writing `Flat B m k` when `B` is constant on `-m, …, -(m+k-1)`, the
first change of `B` inside a cluster determines the new front (`cluster_front_wall`,
`cluster_front_homogeneous`, `cluster_resonant_clear`, `cluster_trichotomy`). For a cancelling
cluster at `m = 1`: a change between `-j` and `-(j+1)` with `j ≤ r - 2` gives `J = j`; constant `B`
on `[-r, -1]` gives `J = r - 1`; and constant `B` on `[-(r-1), -1]` with `B(-r) ≠ B(-r+1)` clears
the whole cluster, giving `J ≥ r` (`defect_cluster_front_classification`,
`defect_cluster_front_lt_iff`, `defect_cluster_clear_iff`). When a cluster clears completely, the
front behind it is decided at `-(m+r)` (`resonant_stop`, `resonant_wide_gap`,
`resonant_narrow_single`, `resonant_narrow_continue`). The inductive predicate `Scan` packages this
cluster-by-cluster traversal: every scan produces a front (`scan_front`), and for any finitely
supported difference every front comes from a scan (`front_scan`), characterizing the post-cancel
front of every single-seed cancellation (`singleton_post_cancel_scan_iff`).

**Early steps (`t ≤ 2`).** On a surviving age the white restart satisfies `B_t(-1) = B_t(-2)` at
every white step `t ≤ 2` (`young_background_flat`), so any size-`2` cluster cancellation at `t ≤ 2`
leaves `J = 1` (`young_cancel_front_one`).

**Multi-epoch chains.** An `n`-cancellation chain `EpochChain s d l` from initial front `d` survives
to `arrival d l = d + Σ (k + 1 + J)` (`arrival_eq`, `chain_survival`), fails there iff the center is
black (`n_epoch_first_failure_iff`), and with `k` trailing white sits fails first at
`arrival d l + k` (`n_epoch_first_failure_after_sits`).

**Comparison rules.** Inside a run of defects, rule 90 gives `false`, rule 150 gives `true`, and
rule 210 gives `¬(B(p) ⊕ B(p+1))` (`cluster_interior_g90`, `cluster_interior_g150`,
`cluster_interior_g210`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DefectClusters

open Rule30Jen Rule30DrivenLeft Rule30MarkedGaps Rule30GapAndEchoBridges Rule30DefectRecurrence
  Rule30MultiEpochDefects
/-! ### The five site kinds -/

section Sites

variable {c : Nat → Bool} {X Y : Int → Bool} {t : Nat}

/-- **Adjacent-pair identity**: two adjacent defects. -/
theorem pair_site {p : Int} (hp : p ≤ -1) (h0 : Dif c X Y t p = true)
    (h1 : Dif c X Y t (p + 1) = true) :
    Dif c X Y (t + 1) p = !(xor (xor (Dif c X Y t (p - 1)) (L c Y t p)) (L c Y t (p + 1))) := by
  rw [dif_recurrence t hp, h0, h1]
  cases Dif c X Y t (p - 1) <;> cases L c Y t p <;> cases L c Y t (p + 1) <;> rfl

/-- **Inside a run of defects the defect is the background derivative.** -/
theorem interior_site {p : Int} (hp : p ≤ -1) (hm : Dif c X Y t (p - 1) = true)
    (h0 : Dif c X Y t p = true) (h1 : Dif c X Y t (p + 1) = true) :
    Dif c X Y (t + 1) p = xor (L c Y t p) (L c Y t (p + 1)) := by
  rw [pair_site hp h0 h1, hm]
  cases L c Y t p <;> cases L c Y t (p + 1) <;> rfl

/-- **At the western end of a run the defect is the complemented derivative.** -/
theorem west_edge_site {p : Int} (hp : p ≤ -1) (hm : Dif c X Y t (p - 1) = false)
    (h0 : Dif c X Y t p = true) (h1 : Dif c X Y t (p + 1) = true) :
    Dif c X Y (t + 1) p = !(xor (L c Y t p) (L c Y t (p + 1))) := by
  rw [pair_site hp h0 h1, hm]
  cases L c Y t p <;> cases L c Y t (p + 1) <;> rfl

theorem east_end_site {p : Int} (hp : p ≤ -1) (h0 : Dif c X Y t p = true)
    (h1 : Dif c X Y t (p + 1) = false) :
    Dif c X Y (t + 1) p = xor (Dif c X Y t (p - 1)) (!L c Y t (p + 1)) := by
  rw [dif_recurrence t hp, h0, h1]
  cases Dif c X Y t (p - 1) <;> cases L c Y t p <;> cases L c Y t (p + 1) <;> rfl

theorem gap_site {p : Int} (hp : p ≤ -1) (h0 : Dif c X Y t p = false)
    (h1 : Dif c X Y t (p + 1) = true) :
    Dif c X Y (t + 1) p = xor (Dif c X Y t (p - 1)) (!L c Y t p) := by
  rw [dif_recurrence t hp, h0, h1]
  cases Dif c X Y t (p - 1) <;> cases L c Y t p <;> cases L c Y t (p + 1) <;> rfl

theorem clear_pair_site {p : Int} (hp : p ≤ -1) (h0 : Dif c X Y t p = false)
    (h1 : Dif c X Y t (p + 1) = false) :
    Dif c X Y (t + 1) p = Dif c X Y t (p - 1) := by
  rw [dif_recurrence t hp, h0, h1]
  cases Dif c X Y t (p - 1) <;> cases L c Y t p <;> cases L c Y t (p + 1) <;> rfl

/-- The boundary is an eastern end whose eastern background is the driver. -/
theorem boundary_as_east_end (here : Dif c X Y t (-1) = true) :
    Dif c X Y (t + 1) (-1) = xor (Dif c X Y t (-2)) (!c t) := by
  rw [east_end_site (p := -1) (by omega) here
    (by rw [show (-1 : Int) + 1 = 0 by omega]; exact dif_col0 c X Y t),
    show (-1 : Int) - 1 = -2 by omega, show (-1 : Int) + 1 = 0 by omega, L_col0]

end Sites

/-! ### Defect clusters -/

/-- A run of `r` defects on `-m, …, -(m + r - 1)`, closed by a clear site on `-(m + r)`. -/
def ClusterAt (Δ : Int → Bool) (m r : Nat) : Prop :=
  1 ≤ m ∧ (∀ i : Nat, i < r → Δ (-((m + i : Nat) : Int)) = true) ∧
    Δ (-((m + r : Nat) : Int)) = false

/-- **An `r`-defect cluster at the boundary**: defects on `-1, …, -r`, a clear `-(r+1)`, `r ≥ 2`. -/
def DefectCluster (Δ : Int → Bool) (r : Nat) : Prop :=
  2 ≤ r ∧ (∀ j : Nat, 1 ≤ j → j ≤ r → Δ (-(j : Int)) = true) ∧ Δ (-((r : Int) + 1)) = false

theorem defectCluster_iff {Δ : Int → Bool} {r : Nat} : DefectCluster Δ r ↔ 2 ≤ r ∧ ClusterAt Δ 1 r := by
  constructor
  · rintro ⟨h2, hall, hend⟩
    refine ⟨h2, Nat.le_refl 1, fun i hi => hall (1 + i) (by omega) (by omega), ?_⟩
    rw [show -((1 + r : Nat) : Int) = -((r : Int) + 1) by omega]
    exact hend
  · rintro ⟨h2, _, hall, hend⟩
    refine ⟨h2, fun j hj1 hjr => ?_, ?_⟩
    · have e := hall (j - 1) (by omega)
      rwa [show -((1 + (j - 1) : Nat) : Int) = -(j : Int) by omega] at e
    · rw [show -((r : Int) + 1) = -((1 + r : Nat) : Int) by omega]
      exact hend

/-- **The cluster size is unique.** -/
theorem defectCluster_unique {Δ : Int → Bool} {r r' : Nat} (h : DefectCluster Δ r)
    (h' : DefectCluster Δ r') : r = r' := by
  rcases Nat.lt_trichotomy r r' with lt | eq | gt
  · have e := h'.2.1 (r + 1) (by omega) (by omega)
    rw [show -(((r + 1 : Nat)) : Int) = -((r : Int) + 1) by omega, h.2.2] at e
    cases e
  · exact eq
  · have e := h.2.1 (r' + 1) (by omega) (by omega)
    rw [show -(((r' + 1 : Nat)) : Int) = -((r' : Int) + 1) by omega, h'.2.2] at e
    cases e

/-- **Every cancellation state with a clear site beyond `-N` has a defect cluster of size `≤ N`.** -/
theorem defectCluster_exists {Δ : Int → Bool} (h1 : Δ (-1) = true) (h2 : Δ (-2) = true) {N : Nat}
    (hN : Δ (-(N : Int) - 1) = false) : ∃ r, DefectCluster Δ r ∧ r ≤ N := by
  obtain ⟨n, hn, hmin⟩ := exists_least_nat (P := fun n : Nat => Δ (-(n : Int) - 1) = false) ⟨N, hN⟩
  have hn' : Δ (-(n : Int) - 1) = false := hn
  have hn2 : 2 ≤ n := by
    refine Classical.byContradiction fun hlt => ?_
    rcases (show n = 0 ∨ n = 1 by omega) with e | e
    · rw [e, show -((0 : Nat) : Int) - 1 = -1 by omega, h1] at hn'
      cases hn'
    · rw [e, show -((1 : Nat) : Int) - 1 = -2 by omega, h2] at hn'
      cases hn'
  refine ⟨n, ⟨hn2, fun j hj1 hjn => ?_, ?_⟩, ?_⟩
  · have e : ¬ Δ (-((j - 1 : Nat) : Int) - 1) = false := hmin (j - 1) (by omega)
    rw [show -((j - 1 : Nat) : Int) - 1 = -(j : Int) by omega] at e
    cases h : Δ (-(j : Int))
    · exact absurd h e
    · rfl
  · rw [show -((n : Int) + 1) = -(n : Int) - 1 by omega]
    exact hn'
  · apply Nat.le_of_not_lt
    intro lt
    exact hmin N lt hN

/-- The singleton defect vanishes beyond `-(s + t)`. -/
theorem delta_beyond_cone (s t : Nat) {p : Int} (hp : p < -((s + t : Nat) : Int)) :
    Delta s t p = false := by
  rw [delta_eq s t (p := p) (by omega), Rule30Jen.cell_eq_false_of_lt (s + t) p hp,
    white_restart_support (fun u => cell (s + u) 0) t p (by omega)]
  rfl

/-- **Every cancellation state of the singleton has a unique defect cluster, inside the cone.** -/
theorem singleton_defect_cluster_exists {s t : Nat} (h1 : Delta s t (-1) = true)
    (h2 : Delta s t (-2) = true) :
    ∃ r, DefectCluster (Delta s t) r ∧ r ≤ s + t ∧ ∀ r', DefectCluster (Delta s t) r' → r' = r := by
  obtain ⟨r, hr, hle⟩ := defectCluster_exists (N := s + t) h1 h2
    (delta_beyond_cone s t (p := -((s + t : Nat) : Int) - 1) (by omega))
  exact ⟨r, hr, hle, fun r' h' => defectCluster_unique h' hr⟩

/-! ### Cluster front cases -/

section Cluster

variable {c : Nat → Bool} {X Y : Int → Bool} {t m r : Nat}

/-- The background is constant on `-m, …, -(m + k - 1)`. -/
def Flat (B : Int → Bool) (m k : Nat) : Prop :=
  ∀ i : Nat, i < k → B (-((m + i : Nat) : Int)) = B (-(m : Int))

theorem flat_of_adjacent {B : Int → Bool} {k : Nat}
    (adj : ∀ i : Nat, 1 ≤ i → i < k → B (-((m + i : Nat) : Int)) = B (-((m + i - 1 : Nat) : Int))) :
    Flat B m k := by
  intro i
  induction i with
  | zero => intro _; rw [Nat.add_zero]
  | succ i ih =>
    intro hi
    rw [adj (i + 1) (by omega) hi, show m + (i + 1) - 1 = m + i by omega]
    exact ih (by omega)

theorem flat_mono {B : Int → Bool} {k k' : Nat} (h : Flat B m k) (hk : k' ≤ k) : Flat B m k' :=
  fun i hi => h i (by omega)

theorem cluster_interior (hC : ClusterAt (Dif c X Y t) m r) {k : Nat} (hk1 : 1 ≤ k)
    (hk : k + 2 ≤ r) :
    Dif c X Y (t + 1) (-((m + k : Nat) : Int)) =
      xor (L c Y t (-((m + k : Nat) : Int))) (L c Y t (-((m + k - 1 : Nat) : Int))) := by
  obtain ⟨hm, hall, _⟩ := hC
  rw [interior_site (by omega)
    (by rw [show -((m + k : Nat) : Int) - 1 = -((m + (k + 1) : Nat) : Int) by omega]
        exact hall (k + 1) (by omega))
    (hall k (by omega))
    (by rw [show -((m + k : Nat) : Int) + 1 = -((m + (k - 1) : Nat) : Int) by omega]
        exact hall (k - 1) (by omega)),
    show -((m + k : Nat) : Int) + 1 = -((m + k - 1 : Nat) : Int) by omega]

theorem cluster_tail (hC : ClusterAt (Dif c X Y t) m r) (hr : 2 ≤ r) :
    Dif c X Y (t + 1) (-((m + (r - 1) : Nat) : Int)) =
      !(xor (L c Y t (-((m + (r - 1) : Nat) : Int))) (L c Y t (-((m + (r - 1) - 1 : Nat) : Int)))) := by
  obtain ⟨hm, hall, hend⟩ := hC
  rw [west_edge_site (by omega)
    (by rw [show -((m + (r - 1) : Nat) : Int) - 1 = -((m + r : Nat) : Int) by omega]
        exact hend)
    (hall (r - 1) (by omega))
    (by rw [show -((m + (r - 1) : Nat) : Int) + 1 = -((m + (r - 2) : Nat) : Int) by omega]
        exact hall (r - 2) (by omega)),
    show -((m + (r - 1) : Nat) : Int) + 1 = -((m + (r - 1) - 1 : Nat) : Int) by omega]

/-- Positions west of `-m` inside a window are `-(m + k)`. -/
theorem exists_offset {p : Int} (hp : ¬ -(m : Int) ≤ p) : ∃ k : Nat, 1 ≤ k ∧ p = -((m + k : Nat) : Int) :=
  ⟨(-p).toNat - m, by omega, by omega⟩

/-- **Case 1, an internal background wall**: the front stops at the wall. -/
theorem cluster_front_wall (hC : ClusterAt (Dif c X Y t) m r)
    (clear : DefectClear (Dif c X Y (t + 1)) m) {i : Nat} (hi1 : 1 ≤ i) (hi : i + 2 ≤ r)
    (flat : Flat (L c Y t) m i)
    (wall : L c Y t (-((m + i : Nat) : Int)) ≠ L c Y t (-((m + i - 1 : Nat) : Int))) :
    Front (Dif c X Y (t + 1)) (m + i - 1) := by
  refine ⟨fun p lo hi' => ?_, ?_⟩
  · by_cases hpm : -(m : Int) ≤ p
    · exact clear p hpm hi'
    · obtain ⟨k, hk1, rfl⟩ := exists_offset hpm
      rw [cluster_interior hC hk1 (by omega), flat k (by omega),
        show m + k - 1 = m + (k - 1) by omega, flat (k - 1) (by omega)]
      cases L c Y t (-(m : Int)) <;> rfl
  · rw [show -((m + i - 1 : Nat) : Int) - 1 = -((m + i : Nat) : Int) by omega,
      cluster_interior hC hi1 hi]
    revert wall
    cases L c Y t (-((m + i : Nat) : Int)) <;> cases L c Y t (-((m + i - 1 : Nat) : Int)) <;> simp

/-- **Case 2, a homogeneous background across the cluster**: the front stops at its tail. -/
theorem cluster_front_homogeneous (hC : ClusterAt (Dif c X Y t) m r)
    (clear : DefectClear (Dif c X Y (t + 1)) m) (hr : 2 ≤ r) (flat : Flat (L c Y t) m r) :
    Front (Dif c X Y (t + 1)) (m + r - 2) := by
  refine ⟨fun p lo hi' => ?_, ?_⟩
  · by_cases hpm : -(m : Int) ≤ p
    · exact clear p hpm hi'
    · obtain ⟨k, hk1, rfl⟩ := exists_offset hpm
      rw [cluster_interior hC hk1 (by omega), flat k (by omega),
        show m + k - 1 = m + (k - 1) by omega, flat (k - 1) (by omega)]
      cases L c Y t (-(m : Int)) <;> rfl
  · rw [show -((m + r - 2 : Nat) : Int) - 1 = -((m + (r - 1) : Nat) : Int) by omega,
      cluster_tail hC hr, flat (r - 1) (by omega),
      show m + (r - 1) - 1 = m + (r - 2) by omega, flat (r - 2) (by omega)]
    cases L c Y t (-(m : Int)) <;> rfl

/-- **Case 3, resonance**: a wall at the tail clears the whole cluster. -/
theorem cluster_resonant_clear (hC : ClusterAt (Dif c X Y t) m r)
    (clear : DefectClear (Dif c X Y (t + 1)) m) (hr : 2 ≤ r) (flat : Flat (L c Y t) m (r - 1))
    (wall : L c Y t (-((m + (r - 1) : Nat) : Int)) ≠ L c Y t (-((m + (r - 1) - 1 : Nat) : Int))) :
    DefectClear (Dif c X Y (t + 1)) (m + r - 1) := by
  intro p lo hi'
  by_cases hpm : -(m : Int) ≤ p
  · exact clear p hpm hi'
  · obtain ⟨k, hk1, rfl⟩ := exists_offset hpm
    by_cases hk : k + 2 ≤ r
    · rw [cluster_interior hC hk1 hk, flat k (by omega),
        show m + k - 1 = m + (k - 1) by omega, flat (k - 1) (by omega)]
      cases L c Y t (-(m : Int)) <;> rfl
    · obtain rfl : k = r - 1 := by omega
      rw [cluster_tail hC hr]
      revert wall
      cases L c Y t (-((m + (r - 1) : Nat) : Int)) <;>
        cases L c Y t (-((m + (r - 1) - 1 : Nat) : Int)) <;> simp

/-- **The three cases are exhaustive**: the first background wall inside the cluster. -/
theorem cluster_trichotomy (B : Int → Bool) (hr : 2 ≤ r) :
    (∃ i, 1 ≤ i ∧ i + 2 ≤ r ∧ Flat B m i ∧
        B (-((m + i : Nat) : Int)) ≠ B (-((m + i - 1 : Nat) : Int))) ∨
      Flat B m r ∨
      (Flat B m (r - 1) ∧ B (-((m + (r - 1) : Nat) : Int)) ≠ B (-((m + (r - 1) - 1 : Nat) : Int))) := by
  by_cases ex : ∃ i, 1 ≤ i ∧ i < r ∧ B (-((m + i : Nat) : Int)) ≠ B (-((m + i - 1 : Nat) : Int))
  · obtain ⟨i, ⟨hi1, hir, hw⟩, hmin⟩ := exists_least_nat ex
    have flat : Flat B m i := flat_of_adjacent fun k hk1 hk => by
      refine Classical.byContradiction fun hne => ?_
      exact hmin k hk ⟨hk1, by omega, hne⟩
    by_cases hi : i + 2 ≤ r
    · exact Or.inl ⟨i, hi1, hi, flat, hw⟩
    · obtain rfl : i = r - 1 := by omega
      exact Or.inr (Or.inr ⟨flat, hw⟩)
  · refine Or.inr (Or.inl (flat_of_adjacent fun k hk1 hk => ?_))
    refine Classical.byContradiction fun hne => ?_
    exact ex ⟨k, hk1, hk, hne⟩

/-! ### Behind a resonant cluster -/

/-- **The front stops just behind a resonant cluster iff `Δ(-(m+r+1)) = B(-(m+r))`.** -/
theorem resonant_stop (hC : ClusterAt (Dif c X Y t) m r) (hr : 2 ≤ r)
    (clearR : DefectClear (Dif c X Y (t + 1)) (m + r - 1)) :
    Front (Dif c X Y (t + 1)) (m + r - 1) ↔
      Dif c X Y t (-((m + r + 1 : Nat) : Int)) = L c Y t (-((m + r : Nat) : Int)) := by
  obtain ⟨hm, hall, hend⟩ := hC
  have e : Dif c X Y (t + 1) (-((m + r : Nat) : Int)) =
      xor (Dif c X Y t (-((m + r + 1 : Nat) : Int))) (!L c Y t (-((m + r : Nat) : Int))) := by
    rw [gap_site (by omega) hend
      (by rw [show -((m + r : Nat) : Int) + 1 = -((m + (r - 1) : Nat) : Int) by omega]
          exact hall (r - 1) (by omega)),
      show -((m + r : Nat) : Int) - 1 = -((m + r + 1 : Nat) : Int) by omega]
  constructor
  · rintro ⟨_, edge⟩
    rw [show -((m + r - 1 : Nat) : Int) - 1 = -((m + r : Nat) : Int) by omega, e] at edge
    revert edge
    cases Dif c X Y t (-((m + r + 1 : Nat) : Int)) <;> cases L c Y t (-((m + r : Nat) : Int)) <;> simp
  · intro h
    refine ⟨clearR, ?_⟩
    rw [show -((m + r - 1 : Nat) : Int) - 1 = -((m + r : Nat) : Int) by omega, e, h]
    cases L c Y t (-((m + r : Nat) : Int)) <;> rfl

/-- **A wide gap behind a resonant cluster**: with `g ≥ 2` clear sites and a lit background at
`-(m+r)`, the front jumps across the gap. -/
theorem resonant_wide_gap (hC : ClusterAt (Dif c X Y t) m r) (hr : 2 ≤ r)
    (clearR : DefectClear (Dif c X Y (t + 1)) (m + r - 1)) {g : Nat} (hg : 2 ≤ g)
    (gap : ∀ i : Nat, i < g → Dif c X Y t (-((m + r + i : Nat) : Int)) = false)
    (next : Dif c X Y t (-((m + r + g : Nat) : Int)) = true)
    (lit : L c Y t (-((m + r : Nat) : Int)) = true) :
    Front (Dif c X Y (t + 1)) (m + r + g - 2) := by
  obtain ⟨hm, hall, hend⟩ := hC
  have e0 : Dif c X Y (t + 1) (-((m + r : Nat) : Int)) = false := by
    rw [gap_site (by omega) hend
      (by rw [show -((m + r : Nat) : Int) + 1 = -((m + (r - 1) : Nat) : Int) by omega]
          exact hall (r - 1) (by omega)),
      show -((m + r : Nat) : Int) - 1 = -((m + r + 1 : Nat) : Int) by omega, lit]
    have g1 := gap 1 (by omega)
    rw [show m + r + 1 = m + r + 1 from rfl] at g1
    rw [g1]
    rfl
  have ev : ∀ k : Nat, 1 ≤ k → k < g →
      Dif c X Y (t + 1) (-((m + r + k : Nat) : Int)) = Dif c X Y t (-((m + r + k + 1 : Nat) : Int)) := by
    intro k hk1 hk
    rw [clear_pair_site (by omega) (gap k hk)
      (by rw [show -((m + r + k : Nat) : Int) + 1 = -((m + r + (k - 1) : Nat) : Int) by omega]
          exact gap (k - 1) (by omega)),
      show -((m + r + k : Nat) : Int) - 1 = -((m + r + k + 1 : Nat) : Int) by omega]
  refine ⟨fun p lo hi' => ?_, ?_⟩
  · by_cases hp : -((m + r - 1 : Nat) : Int) ≤ p
    · exact clearR p hp hi'
    · by_cases hp0 : p = -((m + r : Nat) : Int)
      · rw [hp0]
        exact e0
      · obtain ⟨k, hk1, rfl⟩ : ∃ k : Nat, 1 ≤ k ∧ p = -((m + r + k : Nat) : Int) :=
          ⟨(-p).toNat - (m + r), by omega, by omega⟩
        rw [ev k hk1 (by omega), show m + r + k + 1 = m + r + (k + 1) by omega]
        exact gap (k + 1) (by omega)
  · rw [show -((m + r + g - 2 : Nat) : Int) - 1 = -((m + r + (g - 1) : Nat) : Int) by omega,
      ev (g - 1) (by omega) (by omega), show m + r + (g - 1) + 1 = m + r + g by omega]
    exact next

/-- **A narrow gap behind a resonant cluster, dark background**: the site behind the gap is the
complement of the next one. -/
theorem resonant_narrow (hC : ClusterAt (Dif c X Y t) m r) (hr : 2 ≤ r)
    (clearR : DefectClear (Dif c X Y (t + 1)) (m + r - 1))
    (next : Dif c X Y t (-((m + r + 1 : Nat) : Int)) = true)
    (dark : L c Y t (-((m + r : Nat) : Int)) = false) :
    DefectClear (Dif c X Y (t + 1)) (m + r) ∧
      Dif c X Y (t + 1) (-((m + r + 1 : Nat) : Int)) = !Dif c X Y t (-((m + r + 2 : Nat) : Int)) := by
  obtain ⟨hm, hall, hend⟩ := hC
  have e0 : Dif c X Y (t + 1) (-((m + r : Nat) : Int)) = false := by
    rw [gap_site (by omega) hend
      (by rw [show -((m + r : Nat) : Int) + 1 = -((m + (r - 1) : Nat) : Int) by omega]
          exact hall (r - 1) (by omega)),
      show -((m + r : Nat) : Int) - 1 = -((m + r + 1 : Nat) : Int) by omega, next, dark]
    rfl
  refine ⟨fun p lo hi' => ?_, ?_⟩
  · by_cases hp : -((m + r - 1 : Nat) : Int) ≤ p
    · exact clearR p hp hi'
    · rw [show p = -((m + r : Nat) : Int) by omega]
      exact e0
  · rw [east_end_site (by omega) next
      (by rw [show -((m + r + 1 : Nat) : Int) + 1 = -((m + r : Nat) : Int) by omega]
          exact hend),
      show -((m + r + 1 : Nat) : Int) - 1 = -((m + r + 2 : Nat) : Int) by omega,
      show -((m + r + 1 : Nat) : Int) + 1 = -((m + r : Nat) : Int) by omega, dark]
    cases Dif c X Y t (-((m + r + 2 : Nat) : Int)) <;> rfl

/-- Behind a narrow gap and a dark background, a lone defect becomes the front. -/
theorem resonant_narrow_single (hC : ClusterAt (Dif c X Y t) m r) (hr : 2 ≤ r)
    (clearR : DefectClear (Dif c X Y (t + 1)) (m + r - 1))
    (hC2 : ClusterAt (Dif c X Y t) (m + r + 1) 1)
    (dark : L c Y t (-((m + r : Nat) : Int)) = false) :
    Front (Dif c X Y (t + 1)) (m + r) := by
  have next := hC2.2.1 0 (by omega)
  have lone := hC2.2.2
  rw [show m + r + 1 + 0 = m + r + 1 by omega] at next
  rw [show m + r + 1 + 1 = m + r + 2 by omega] at lone
  obtain ⟨cl, e⟩ := resonant_narrow hC hr clearR next dark
  refine ⟨cl, ?_⟩
  rw [show -((m + r : Nat) : Int) - 1 = -((m + r + 1 : Nat) : Int) by omega, e, lone]
  rfl

/-- Behind a narrow gap and a dark background, a cluster of size `≥ 2` restarts the scan. -/
theorem resonant_narrow_continue (hC : ClusterAt (Dif c X Y t) m r) (hr : 2 ≤ r)
    (clearR : DefectClear (Dif c X Y (t + 1)) (m + r - 1)) {r2 : Nat}
    (hC2 : ClusterAt (Dif c X Y t) (m + r + 1) r2) (hr2 : 2 ≤ r2)
    (dark : L c Y t (-((m + r : Nat) : Int)) = false) :
    DefectClear (Dif c X Y (t + 1)) (m + r + 1) := by
  have next := hC2.2.1 0 (by omega)
  have two := hC2.2.1 1 (by omega)
  rw [show m + r + 1 + 0 = m + r + 1 by omega] at next
  rw [show m + r + 1 + 1 = m + r + 2 by omega] at two
  obtain ⟨cl, e⟩ := resonant_narrow hC hr clearR next dark
  intro p lo hi'
  by_cases hp : -((m + r : Nat) : Int) ≤ p
  · exact cl p hp hi'
  · rw [show p = -((m + r + 1 : Nat) : Int) by omega, e, two]
    rfl

end Cluster

/-! ### The scan: every post-cancel front, cluster by cluster -/

/-- **The post-cancel scan** from a cluster at `-m` of size `≥ 2` whose eastern side is already
clear after the tick, ending at the front `J`. -/
inductive Scan (Δ B : Int → Bool) : Nat → Nat → Prop
  | wall {m r i : Nat} : ClusterAt Δ m r → 2 ≤ r → 1 ≤ i → i + 2 ≤ r → Flat B m i →
      B (-((m + i : Nat) : Int)) ≠ B (-((m + i - 1 : Nat) : Int)) → Scan Δ B m (m + i - 1)
  | homogeneous {m r : Nat} : ClusterAt Δ m r → 2 ≤ r → Flat B m r → Scan Δ B m (m + r - 2)
  | stop {m r : Nat} : ClusterAt Δ m r → 2 ≤ r → Flat B m (r - 1) →
      B (-((m + (r - 1) : Nat) : Int)) ≠ B (-((m + (r - 1) - 1 : Nat) : Int)) →
      Δ (-((m + r + 1 : Nat) : Int)) = B (-((m + r : Nat) : Int)) → Scan Δ B m (m + r - 1)
  | wide {m r g : Nat} : ClusterAt Δ m r → 2 ≤ r → Flat B m (r - 1) →
      B (-((m + (r - 1) : Nat) : Int)) ≠ B (-((m + (r - 1) - 1 : Nat) : Int)) → 2 ≤ g →
      (∀ i : Nat, i < g → Δ (-((m + r + i : Nat) : Int)) = false) →
      Δ (-((m + r + g : Nat) : Int)) = true → B (-((m + r : Nat) : Int)) = true →
      Scan Δ B m (m + r + g - 2)
  | single {m r : Nat} : ClusterAt Δ m r → 2 ≤ r → Flat B m (r - 1) →
      B (-((m + (r - 1) : Nat) : Int)) ≠ B (-((m + (r - 1) - 1 : Nat) : Int)) →
      ClusterAt Δ (m + r + 1) 1 → B (-((m + r : Nat) : Int)) = false → Scan Δ B m (m + r)
  | next {m r r2 J : Nat} : ClusterAt Δ m r → 2 ≤ r → Flat B m (r - 1) →
      B (-((m + (r - 1) : Nat) : Int)) ≠ B (-((m + (r - 1) - 1 : Nat) : Int)) →
      ClusterAt Δ (m + r + 1) r2 → 2 ≤ r2 → B (-((m + r : Nat) : Int)) = false →
      Scan Δ B (m + r + 1) J → Scan Δ B m J

section ScanTheorems

variable {c : Nat → Bool} {X Y : Int → Bool} {t : Nat}

/-- **Every scan ends at the post-cancel front.** -/
theorem scan_front {m J : Nat} (h : Scan (Dif c X Y t) (L c Y t) m J)
    (clear : DefectClear (Dif c X Y (t + 1)) m) : Front (Dif c X Y (t + 1)) J := by
  induction h with
  | wall hC _ hi1 hi flat w => exact cluster_front_wall hC clear hi1 hi flat w
  | homogeneous hC hr flat => exact cluster_front_homogeneous hC clear hr flat
  | stop hC hr flat w e =>
    exact (resonant_stop hC hr (cluster_resonant_clear hC clear hr flat w)).2 e
  | wide hC hr flat w hg gap nx lit =>
    exact resonant_wide_gap hC hr (cluster_resonant_clear hC clear hr flat w) hg gap nx lit
  | single hC hr flat w hC2 dark =>
    exact resonant_narrow_single hC hr (cluster_resonant_clear hC clear hr flat w) hC2 dark
  | next hC hr flat w hC2 hr2 dark _ ih =>
    exact ih (resonant_narrow_continue hC hr (cluster_resonant_clear hC clear hr flat w) hC2 hr2
      dark)

/-- A run of defects starting at `-m` inside a finite support has a size. -/
theorem clusterAt_exists {Δ : Int → Bool} {m N : Nat} (hm : 1 ≤ m)
    (fin : ∀ p : Int, p < -(N : Int) → Δ p = false) : ∃ r, ClusterAt Δ m r := by
  obtain ⟨r, hr, hmin⟩ := exists_least_nat (P := fun r : Nat => Δ (-((m + r : Nat) : Int)) = false)
    ⟨N + 1, fin _ (by omega)⟩
  refine ⟨r, hm, fun i hi => ?_, hr⟩
  have e : ¬ Δ (-((m + i : Nat) : Int)) = false := hmin i hi
  cases h : Δ (-((m + i : Nat) : Int))
  · exact absurd h e
  · rfl

theorem clusterAt_le {Δ : Int → Bool} {m r N : Nat} (hC : ClusterAt Δ m r) (hr : 1 ≤ r)
    (fin : ∀ p : Int, p < -(N : Int) → Δ p = false) : m ≤ N := by
  apply Nat.le_of_not_lt
  intro lt
  have e := hC.2.1 0 hr
  rw [fin _ (by omega)] at e
  cases e

/-- **Every front of a finitely supported defect is reached by a scan.** -/
theorem front_scan {N : Nat} (fin : ∀ p : Int, p < -(N : Int) → Dif c X Y t p = false) :
    ∀ (n m r J : Nat), N + 1 - m = n → ClusterAt (Dif c X Y t) m r → 2 ≤ r →
      DefectClear (Dif c X Y (t + 1)) m → Front (Dif c X Y (t + 1)) J →
      Scan (Dif c X Y t) (L c Y t) m J := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro m r J hn hC hr clear hJ
    rcases cluster_trichotomy (m := m) (L c Y t) hr with ⟨i, hi1, hi, flat, w⟩ | flat |
      ⟨flat, w⟩
    · rw [front_unique hJ (cluster_front_wall hC clear hi1 hi flat w)]
      exact Scan.wall hC hr hi1 hi flat w
    · rw [front_unique hJ (cluster_front_homogeneous hC clear hr flat)]
      exact Scan.homogeneous hC hr flat
    · have clearR := cluster_resonant_clear hC clear hr flat w
      by_cases st : Dif c X Y t (-((m + r + 1 : Nat) : Int)) = L c Y t (-((m + r : Nat) : Int))
      · rw [front_unique hJ ((resonant_stop hC hr clearR).2 st)]
        exact Scan.stop hC hr flat w st
      · cases hB : L c Y t (-((m + r : Nat) : Int))
        · have nx : Dif c X Y t (-((m + r + 1 : Nat) : Int)) = true := by
            rw [hB] at st
            cases h : Dif c X Y t (-((m + r + 1 : Nat) : Int))
            · exact absurd h st
            · rfl
          have hm1 : 1 ≤ m + r + 1 := by omega
          obtain ⟨r2, hC2⟩ := clusterAt_exists hm1 fin
          have hr2 : 1 ≤ r2 := by
            rcases Nat.eq_zero_or_pos r2 with z | z
            · have e := hC2.2.2
              rw [z, show m + r + 1 + 0 = m + r + 1 by omega, nx] at e
              cases e
            · exact z
          by_cases one : r2 = 1
          · subst one
            rw [front_unique hJ (resonant_narrow_single hC hr clearR hC2 hB)]
            exact Scan.single hC hr flat w hC2 hB
          · have hle := clusterAt_le hC2 hr2 fin
            exact Scan.next hC hr flat w hC2 (by omega) hB
              (ih (N + 1 - (m + r + 1)) (by omega) (m + r + 1) r2 J rfl hC2 (by omega)
                (resonant_narrow_continue hC hr clearR hC2 (by omega) hB) hJ)
        · have d1 : Dif c X Y t (-((m + r + 1 : Nat) : Int)) = false := by
            rw [hB] at st
            cases h : Dif c X Y t (-((m + r + 1 : Nat) : Int))
            · rfl
            · exact absurd h st
          have ex : ∃ g : Nat, Dif c X Y t (-((m + r + g : Nat) : Int)) = true := by
            refine Classical.byContradiction fun none => ?_
            have z : ∀ g : Nat, Dif c X Y t (-((m + r + g : Nat) : Int)) = false := fun g => by
              cases h : Dif c X Y t (-((m + r + g : Nat) : Int))
              · rfl
              · exact absurd ⟨g, h⟩ none
            have dark : ∀ p : Int, p ≤ -((m + r : Nat) : Int) → Dif c X Y (t + 1) p = false := by
              intro p hp
              obtain ⟨k, rfl⟩ : ∃ k : Nat, p = -((m + r + k : Nat) : Int) :=
                ⟨(-p).toNat - (m + r), by omega⟩
              by_cases k0 : k = 0
              · subst k0
                have hC' := hC
                obtain ⟨hm, hall, hend⟩ := hC'
                rw [show m + r + 0 = m + r by omega, gap_site (by omega) hend
                  (by rw [show -((m + r : Nat) : Int) + 1 = -((m + (r - 1) : Nat) : Int) by omega]
                      exact hall (r - 1) (by omega)),
                  show -((m + r : Nat) : Int) - 1 = -((m + r + 1 : Nat) : Int) by omega, d1, hB]
                rfl
              · rw [clear_pair_site (by omega) (z k)
                  (by rw [show -((m + r + k : Nat) : Int) + 1 = -((m + r + (k - 1) : Nat) : Int) by omega]
                      exact z (k - 1)),
                  show -((m + r + k : Nat) : Int) - 1 = -((m + r + (k + 1) : Nat) : Int) by omega]
                exact z (k + 1)
            have edge := hJ.2
            by_cases hJm : (J : Int) + 1 ≤ ((m + r - 1 : Nat) : Int)
            · rw [clearR _ (by omega) (by omega)] at edge
              cases edge
            · rw [dark _ (by omega)] at edge
              cases edge
          obtain ⟨g, hg, hmin⟩ := exists_least_nat ex
          have g2 : 2 ≤ g := by
            rcases (show g = 0 ∨ g = 1 ∨ 2 ≤ g by omega) with z | z | z
            · rw [z, show m + r + 0 = m + r by omega, hC.2.2] at hg
              cases hg
            · rw [z, d1] at hg
              cases hg
            · exact z
          have gap : ∀ i : Nat, i < g → Dif c X Y t (-((m + r + i : Nat) : Int)) = false := by
            intro i hi
            cases h : Dif c X Y t (-((m + r + i : Nat) : Int))
            · rfl
            · exact absurd h (hmin i hi)
          rw [front_unique hJ (resonant_wide_gap hC hr clearR g2 gap hg hB)]
          exact Scan.wide hC hr flat w g2 gap hg hB

end ScanTheorems

/-! ### The cancelling cluster (`m = 1`) -/

section Boundary

variable {c : Nat → Bool} {X Y : Int → Bool} {t r : Nat}

theorem flat_one_iff {B : Int → Bool} {j : Nat} :
    Flat B 1 j ↔ ∀ i : Nat, 1 ≤ i → i ≤ j → B (-(i : Int)) = B (-1) := by
  constructor
  · intro h i hi1 hij
    have e := h (i - 1) (by omega)
    rwa [show -((1 + (i - 1) : Nat) : Int) = -(i : Int) by omega,
      show -((1 : Nat) : Int) = -1 by omega] at e
  · intro h i hi
    rw [show -((1 + i : Nat) : Int) = -((i + 1 : Nat) : Int) by omega,
      show -((1 : Nat) : Int) = -1 by omega]
    exact h (i + 1) (by omega) (by omega)

/-- **Head**: on a white tick the cluster clears at `-1`. -/
theorem defect_cluster_head (off : c t = false) (hK : DefectCluster (Dif c X Y t) r) :
    Dif c X Y (t + 1) (-1) = false := by
  have hr := hK.1
  exact cancel_law off (hK.2.1 1 (by omega) (by omega)) (hK.2.1 2 (by omega) hr)

/-- **Interior**: inside the cluster the new defect is the discrete derivative of the background. -/
theorem defect_cluster_interior (hK : DefectCluster (Dif c X Y t) r) {p : Int} (lo : -(r : Int) < p)
    (hi : p ≤ -2) : Dif c X Y (t + 1) p = xor (L c Y t p) (L c Y t (p + 1)) := by
  obtain ⟨_, hall, _⟩ := hK
  have at_ : ∀ q : Int, -(r : Int) ≤ q → q ≤ -1 → Dif c X Y t q = true := fun q l h => by
    have e := hall (-q).toNat (by omega) (by omega)
    rwa [show -(((-q).toNat : Nat) : Int) = q by omega] at e
  exact interior_site (by omega) (at_ _ (by omega) (by omega)) (at_ _ (by omega) (by omega))
    (at_ _ (by omega) (by omega))

/-- **Tail**: at the western edge of the cluster the new defect is the complemented derivative. -/
theorem defect_cluster_tail (hK : DefectCluster (Dif c X Y t) r) :
    Dif c X Y (t + 1) (-(r : Int)) = !(xor (L c Y t (-(r : Int))) (L c Y t (-(r : Int) + 1))) := by
  obtain ⟨hr, hall, hend⟩ := hK
  apply west_edge_site (by omega)
  · rw [show -(r : Int) - 1 = -((r : Int) + 1) by omega]
    exact hend
  · exact hall r (by omega) (Nat.le_refl r)
  · have e := hall (r - 1) (by omega) (by omega)
    rwa [show -((r - 1 : Nat) : Int) = -(r : Int) + 1 by omega] at e

theorem clear_one_of_cancel (off : c t = false) (hK : DefectCluster (Dif c X Y t) r) :
    DefectClear (Dif c X Y (t + 1)) 1 := fun p lo hi => by
  rw [show p = -1 by omega]
  exact defect_cluster_head off hK

/-- **The post-cancel front classification for every cancellation** (`e = 2`, `3` and `≥ 4`
together): a wall inside the cluster stops the front at the wall, a homogeneous background stops it
at the tail, and resonance clears the whole cluster; one of the three always happens. -/
theorem defect_cluster_front_classification (off : c t = false) (hK : DefectCluster (Dif c X Y t) r) :
    (∀ j : Nat, 1 ≤ j → j + 2 ≤ r → Flat (L c Y t) 1 j →
        L c Y t (-(j : Int) - 1) ≠ L c Y t (-(j : Int)) → Front (Dif c X Y (t + 1)) j) ∧
      (Flat (L c Y t) 1 r → Front (Dif c X Y (t + 1)) (r - 1)) ∧
      (Flat (L c Y t) 1 (r - 1) → L c Y t (-(r : Int)) ≠ L c Y t (-(r : Int) + 1) →
        DefectClear (Dif c X Y (t + 1)) r) ∧
      ((∃ j : Nat, 1 ≤ j ∧ j + 2 ≤ r ∧ Flat (L c Y t) 1 j ∧
          L c Y t (-(j : Int) - 1) ≠ L c Y t (-(j : Int))) ∨
        Flat (L c Y t) 1 r ∨
        (Flat (L c Y t) 1 (r - 1) ∧ L c Y t (-(r : Int)) ≠ L c Y t (-(r : Int) + 1))) := by
  have hC := (defectCluster_iff.1 hK).2
  have hr := hK.1
  have clear := clear_one_of_cancel off hK
  have p1 : ∀ j : Nat, -((1 + j : Nat) : Int) = -(j : Int) - 1 := fun j => by omega
  have p2 : ∀ j : Nat, 1 ≤ j → -((1 + j - 1 : Nat) : Int) = -(j : Int) := fun j hj => by omega
  have p3 : -((1 + (r - 1) : Nat) : Int) = -(r : Int) := by omega
  have p4 : -((1 + (r - 1) - 1 : Nat) : Int) = -(r : Int) + 1 := by omega
  refine ⟨fun j hj1 hj flat w => ?_, fun flat => ?_, fun flat w => ?_, ?_⟩
  · have h := cluster_front_wall hC clear hj1 hj flat (by rwa [p1, p2 j hj1])
    rwa [show 1 + j - 1 = j by omega] at h
  · have h := cluster_front_homogeneous hC clear hr flat
    rwa [show 1 + r - 2 = r - 1 by omega] at h
  · have h := cluster_resonant_clear hC clear hr flat (by rwa [p3, p4])
    rwa [show 1 + r - 1 = r by omega] at h
  · rcases cluster_trichotomy (m := 1) (L c Y t) hr with ⟨i, hi1, hi, flat, w⟩ | flat | ⟨flat, w⟩
    · exact Or.inl ⟨i, hi1, hi, flat, by rwa [p1, p2 i hi1] at w⟩
    · exact Or.inr (Or.inl flat)
    · exact Or.inr (Or.inr ⟨flat, by rwa [p3, p4] at w⟩)

/-- **Fronts inside the cluster**: `J < r` happens exactly at a wall (`J ≤ r - 2`) or for a
homogeneous background (`J = r - 1`). -/
theorem defect_cluster_front_lt_iff (off : c t = false) (hK : DefectCluster (Dif c X Y t) r) {J : Nat}
    (hJ : J < r) :
    Front (Dif c X Y (t + 1)) J ↔
      (1 ≤ J ∧ J + 2 ≤ r ∧ Flat (L c Y t) 1 J ∧ L c Y t (-(J : Int) - 1) ≠ L c Y t (-(J : Int))) ∨
        (J = r - 1 ∧ Flat (L c Y t) 1 r) := by
  obtain ⟨c1, c2, c3, tri⟩ := defect_cluster_front_classification off hK
  have hr := hK.1
  constructor
  · intro h
    rcases tri with ⟨j, hj1, hj, flat, w⟩ | flat | ⟨flat, w⟩
    · rw [front_unique h (c1 j hj1 hj flat w)]
      exact Or.inl ⟨hj1, hj, flat, w⟩
    · exact Or.inr ⟨front_unique h (c2 flat), flat⟩
    · have z := (c3 flat w) (-(J : Int) - 1) (by omega) (by omega)
      rw [h.2] at z
      cases z
  · rintro (⟨hj1, hj, flat, w⟩ | ⟨rfl, flat⟩)
    · exact c1 J hj1 hj flat w
    · exact c2 flat

/-- **Resonance is exactly the clearing of the whole cluster.** -/
theorem defect_cluster_clear_iff (off : c t = false) (hK : DefectCluster (Dif c X Y t) r) :
    DefectClear (Dif c X Y (t + 1)) r ↔
      Flat (L c Y t) 1 (r - 1) ∧ L c Y t (-(r : Int)) ≠ L c Y t (-(r : Int) + 1) := by
  obtain ⟨c1, c2, c3, tri⟩ := defect_cluster_front_classification off hK
  have hr := hK.1
  constructor
  · intro cl
    rcases tri with ⟨j, hj1, hj, flat, w⟩ | flat | h
    · have z := cl (-(j : Int) - 1) (by omega) (by omega)
      rw [(c1 j hj1 hj flat w).2] at z
      cases z
    · have z := cl (-((r - 1 : Nat) : Int) - 1) (by omega) (by omega)
      rw [(c2 flat).2] at z
      cases z
    · exact h
  · rintro ⟨flat, w⟩
    exact c3 flat w

/-- **The singleton's post-cancel front is the scan's output.** For every cancellation of the
singleton on a white tick, with its unique defect cluster `r`, a front `J` of the next tick is reached
by a scan from the cancelling cluster, and every such scan ends at it. -/
theorem singleton_post_cancel_scan_iff {s t r J : Nat} (off : cell (s + t) 0 = false)
    (hK : DefectCluster (Delta s t) r) :
    Front (Delta s (t + 1)) J ↔ Scan (Delta s t) (Bg s t) 1 J := by
  have clear := clear_one_of_cancel (c := fun u => cell (s + u) 0) (X := cell s)
    (Y := fun _ => false) off hK
  constructor
  · intro h
    exact front_scan (c := fun u => cell (s + u) 0) (X := cell s) (Y := fun _ => false)
      (N := s + t) (fun p hp => delta_beyond_cone s t hp) _ 1 r J rfl (defectCluster_iff.1 hK).2
      hK.1 clear h
  · intro h
    exact scan_front (c := fun u => cell (s + u) 0) (X := cell s) (Y := fun _ => false) h clear

/-- **`Rule30MultiEpochDefects`'s `e ≥ 4` trichotomy as one scan step** of a size-2 cluster. -/
theorem post_cancel_front_iff_of_cluster {e J : Nat} (he : 4 ≤ e) (off : c t = false)
    (hK : DefectCluster (Dif c X Y t) 2)
    (clear : ∀ p : Int, -(e : Int) ≤ p → p ≤ -3 → Dif c X Y t p = false)
    (third : Dif c X Y t (-(e : Int) - 1) = true) :
    Front (Dif c X Y (t + 1)) J ↔
      (J = 1 ∧ xor (L c Y t (-1)) (L c Y t (-2)) = false) ∨
        (J = 2 ∧ xor (L c Y t (-1)) (L c Y t (-2)) = true ∧ L c Y t (-3) = false) ∨
        (J = e - 1 ∧ xor (L c Y t (-1)) (L c Y t (-2)) = true ∧ L c Y t (-3) = true) :=
  post_cancel_front_iff he off (hK.2.1 1 (by omega) (by omega)) (hK.2.1 2 (by omega) (by omega))
    clear third

end Boundary

/-! ### The young background -/

theorem bg_values (s : Nat) :
    Bg s 0 (-1) = false ∧ Bg s 0 (-2) = false ∧ Bg s 1 (-1) = cell s 0 ∧ Bg s 1 (-2) = false ∧
      Bg s 2 (-1) = (cell s 0 || cell (s + 1) 0) ∧ Bg s 2 (-2) = cell s 0 := by
  simp [Bg, L, rule]

/-- **The white restart is flat at `-1, -2` on every surviving white tick `t ≤ 2`**: on surviving
ages a black tick `t ≤ 1` forces the next center black (`Failed`), so `B_t(-1) = B_t(-2)`. -/
theorem young_background_flat {s t : Nat} (ht : t ≤ 2) (surv : Survives s t)
    (off : cell (s + t) 0 = false) : Bg s t (-1) = Bg s t (-2) := by
  obtain ⟨b01, b02, b11, b12, b21, b22⟩ := bg_values s
  have reading : ∀ k, k < t → cell (s + k) 0 = true → Bg s k (-1) = !cell (s + (k + 1)) 0 :=
    fun k hk on => Classical.byContradiction fun ne => surv k hk ⟨on, ne⟩
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
  · rw [b01, b02]
  · rw [b11, b12]
    cases h0 : cell s 0
    · rfl
    · have r0 := reading 0 (by omega) (by rw [Nat.add_zero]; exact h0)
      rw [b01, show s + (0 + 1) = s + 1 by omega, off] at r0
      cases r0
  · rw [b21, b22]
    cases h1 : cell (s + 1) 0
    · cases cell s 0 <;> rfl
    · have r1 := reading 1 (by omega) h1
      rw [b11, show s + (1 + 1) = s + 2 by omega, off] at r1
      rw [r1]
      rfl

/-- **Young size-2 cancellations have a unit post-cancel front.** -/
theorem young_cancel_front_one {s t : Nat} (ht : t ≤ 2) (surv : Survives s t)
    (off : cell (s + t) 0 = false) (hK : DefectCluster (Delta s t) 2) :
    Front (Delta s (t + 1)) 1 := by
  have flat : Flat (Bg s t) 1 2 := by
    refine flat_one_iff.2 fun i hi1 hi2 => ?_
    rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
    · rfl
    · rw [show -(((2 : Nat)) : Int) = -2 by omega]
      exact (young_background_flat ht surv off).symm
  exact (defect_cluster_front_classification (c := fun u => cell (s + u) 0) (X := cell s)
    (Y := fun _ => false) off hK).2.1 flat

/-! ### Many epochs -/

/-- The arrival tick after the epochs `l` of `(sits, post-cancel front)` from an arrival at `d`. -/
def arrival (d : Nat) : List (Nat × Nat) → Nat
  | [] => d
  | (k, J) :: l => arrival (d + k + 1 + J) l

/-- **An `n`-cancel trajectory**: from an arrival at `a`, each epoch `(k, J)` is `k` sits closed by
a cancellation, followed by the post-cancel front `J`. -/
def EpochChain (s : Nat) : Nat → List (Nat × Nat) → Prop
  | _, [] => True
  | a, (k, J) :: l => SitsThenCancel s a k ∧ Front (Delta s (a + k + 1)) J ∧
      EpochChain s (a + k + 1 + J) l

theorem arrival_eq (d : Nat) (l : List (Nat × Nat)) :
    arrival d l = d + (l.map fun e => e.1 + 1 + e.2).sum := by
  induction l generalizing d with
  | nil => simp [arrival]
  | cons e l ih =>
    obtain ⟨k, J⟩ := e
    simp only [arrival, ih, List.map_cons, List.sum_cons]
    omega

/-- **Chain survival**: an `n`-cancel trajectory survives up to its last arrival, which is
occupied. -/
theorem chain_survival {s : Nat} :
    ∀ (l : List (Nat × Nat)) (a : Nat), Survives s a → Delta s a (-1) = true →
      EpochChain s a l → Survives s (arrival a l) ∧ Delta s (arrival a l) (-1) = true
  | [], a, surv, here, _ => ⟨surv, here⟩
  | (k, J) :: l, a, surv, here, chain => by
    obtain ⟨episode, front, rest⟩ := chain
    obtain ⟨survk, occ, _⟩ := (occupied_episode_iff surv here).2 episode
    obtain ⟨_, surv2, _⟩ := second_epoch_failure_iff (t := a + k) (survives_mono survk (by omega))
      (episode.1 k (Nat.le_refl k)) (occ k (Nat.le_refl k)) episode.2.2 front
    have arr : Delta s (a + k + 1 + J) (-1) = true := (easternmost_reaches_minus_one front).1
    exact chain_survival l (a + k + 1 + J) surv2 arr rest

/-- **The first failure of an `n`-cancel trajectory**: from an initial front `d`, the restart
survives to the last arrival `arrival d l = d + Σ (k + 1 + J)`, and fails there iff the center is
black. -/
theorem n_epoch_first_failure_iff {s d : Nat} {l : List (Nat × Nat)} (h0 : Front (Delta s 0) d)
    (chain : EpochChain s d l) :
    Survives s (arrival d l) ∧ Delta s (arrival d l) (-1) = true ∧
      (FirstFailure (fun u => cell (s + u) 0) (arrival d l) ↔ cell (s + arrival d l) 0 = true) := by
  have e0 := epoch (s := s) (t := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) h0
  rw [Nat.zero_add] at e0
  have arr : Delta s d (-1) = true := by
    have := (easternmost_reaches_minus_one h0).1
    rwa [Nat.zero_add] at this
  obtain ⟨surv, here⟩ := chain_survival l d e0.1 arr chain
  refine ⟨surv, here, (first_failure_iff_failed surv).trans ?_⟩
  rw [failed_iff_delta, here]
  simp

/-- **The first failure as a sum**: a final run of `k` white sits before a black tick puts the first
failure at `d + Σ (k_i + 1 + J_i) + k`. -/
theorem n_epoch_first_failure_after_sits {s d k : Nat} {l : List (Nat × Nat)}
    (h0 : Front (Delta s 0) d) (chain : EpochChain s d l)
    (sits : ∀ j, j < k → cell (s + (arrival d l + j)) 0 = false ∧
      Delta s (arrival d l + j) (-2) = false)
    (on : cell (s + (arrival d l + k)) 0 = true) :
    FirstFailure (fun u => cell (s + u) 0) (d + (l.map fun e => e.1 + 1 + e.2).sum + k) := by
  obtain ⟨surv, here, _⟩ := n_epoch_first_failure_iff h0 chain
  have P : ∀ j, j ≤ k → Survives s (arrival d l + j) ∧ Delta s (arrival d l + j) (-1) = true := by
    intro j
    induction j with
    | zero => intro _; exact ⟨surv, here⟩
    | succ j ih =>
      intro hj
      obtain ⟨sj, hj'⟩ := ih (by omega)
      obtain ⟨w, cl⟩ := sits j (by omega)
      refine ⟨survives_succ_of_white sj w, ?_⟩
      have e := arrival_dichotomy w hj'
      rw [cl] at e
      rw [show arrival d l + (j + 1) = arrival d l + j + 1 by omega, e]
      rfl
  obtain ⟨sk, hk⟩ := P k (Nat.le_refl k)
  rw [← arrival_eq]
  exact (first_failure_iff_failed sk).2 ((failed_iff_delta s _).2 ⟨on, hk⟩)

/-! ### Comparison with rules 90, 150 and 210 -/

section ComparisonRules

open Rule30Realization Rule30MarkedGapsBarriers

variable {c : Nat → Bool} {X Y : Int → Bool} {t : Nat}

/-- **Rule 90**: inside a run of defects the defect dies, whatever the background. -/
theorem cluster_interior_g90 {p : Int} (hp : p < 0) (hm : DifG g90 c X Y t (p - 1) = true)
    (h1 : DifG g90 c X Y t (p + 1) = true) : DifG g90 c X Y (t + 1) p = false := by
  rw [difG_g90_step t hp, hm, h1]
  rfl

/-- **Rule 150**: inside a run of defects the defect survives, whatever the background. -/
theorem cluster_interior_g150 {p : Int} (hp : p < 0) (hm : DifG g150 c X Y t (p - 1) = true)
    (h0 : DifG g150 c X Y t p = true) (h1 : DifG g150 c X Y t (p + 1) = true) :
    DifG g150 c X Y (t + 1) p = true := by
  rw [difG_g150_step t hp, hm, h0, h1]
  rfl

/-- **Rule 210** shares the background derivative, complemented. -/
theorem cluster_interior_g210 {p : Int} (hp : p < 0) (hm : DifG g210 c X Y t (p - 1) = true)
    (h0 : DifG g210 c X Y t p = true) (h1 : DifG g210 c X Y t (p + 1) = true) :
    DifG g210 c X Y (t + 1) p = !(xor (LG g210 c Y t p) (LG g210 c Y t (p + 1))) := by
  rw [difG_g210_step t hp, hm, h0, h1]
  cases LG g210 c Y t p <;> cases LG g210 c Y t (p + 1) <;> rfl

end ComparisonRules

end Ruliology.CellularAutomata.Rule30DefectClusters
