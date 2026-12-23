module

public import Ruliology.CellularAutomata.Rule30DefectClusters

/-!
# Rule 210 defect clusters, the parity twist, and white-restart prefix locality

Rule 210 sites. For the defect `Δ = DifG g210 c X Y t` over the background
`B = LG g210 c Y t` the five site kinds obey: interior `¬(B(p) ⊕ B(p+1))`
(`Rule30DefectClusters.cluster_interior_g210`), western edge `B(p) ⊕ B(p+1)`
(`west_edge_site_g210`), eastern end `Δ(p-1) ⊕ B(p+1)` (`east_end_site_g210`), gap
`Δ(p-1) ⊕ ¬B(p)` (`gap_site_g210`, the same law as rule 30) and clear-pair `Δ(p-1)`.

The parity twist. With `twist B p = B p ⊕ [p even]`, adjacent differences are complemented
(`twist_pair`). A `CancelProfile Δ' B r` (cleared head, `Δ'(p) = B(p) ⊕ B(p+1)` inside,
`Δ'(-r) = ¬(B(-r) ⊕ B(-r+1))` at the tail) has a front decided by the first wall and is cleared
exactly at resonance (`profile_front`, `profile_clear`). Rule 30 on a white tick produces the profile
of its own background (`cancel_profile_g30`); rule 210 on a black tick produces the profile of
the twisted background (`cancel_profile_g210`), whence its front law and resonance law
(`defect_cluster_front_g210`, `defect_cluster_resonant_g210`): rule 210 resonates when its background
alternates on `-(r-1), …, -1` and is flat across the tail.

Rule 30 vs. rule 210 separation for every `r ≥ 2`. The two resonance conditions exclude each other on every
background (`resonance_exclusive`), so no common background lets an `r`-cluster of rule 30 and one
of rule 210 both clear (`rule30_g210_resonance_exclusive`). Behind a resonant rule-210 cluster the front stops
iff `Δ(-(r+2)) = B(-(r+1))` (`resonant_stop_g210`), read on the untwisted background; the twist
fixes the site `-(r+1)` iff `r` is even (`twist_at_gap`). No position-dependent background flip
carries rule 210's local defect law onto rule 30's (`no_background_dictionary`).

Early white-restart background. `B_t(-1)`, `B_t(-2)` depend only on the driver prefix
`c 0, …, c (t-1)` (`L_prefix`, `bg_prefix`), and survival to `t` on `c 0, …, c t`
(`survives_prefix`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DefectClusterComparison

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30MarkedGaps Rule30MarkedGapsBarriers
  Rule30GapAndEchoBridges Rule30DefectRecurrence Rule30MultiEpochDefects
  Rule30DefectClusters

/-! ### Rule 210 site laws -/

section Sites210

variable {c : Nat → Bool} {X Y : Int → Bool} {t : Nat}

theorem west_edge_site_g210 {p : Int} (hp : p < 0) (hm : DifG g210 c X Y t (p - 1) = false)
    (h0 : DifG g210 c X Y t p = true) (h1 : DifG g210 c X Y t (p + 1) = true) :
    DifG g210 c X Y (t + 1) p = xor (LG g210 c Y t p) (LG g210 c Y t (p + 1)) := by
  rw [difG_g210_step t hp, hm, h0, h1]
  cases LG g210 c Y t p <;> cases LG g210 c Y t (p + 1) <;> rfl

theorem east_end_site_g210 {p : Int} (hp : p < 0) (h0 : DifG g210 c X Y t p = true)
    (h1 : DifG g210 c X Y t (p + 1) = false) :
    DifG g210 c X Y (t + 1) p = xor (DifG g210 c X Y t (p - 1)) (LG g210 c Y t (p + 1)) := by
  rw [difG_g210_step t hp, h0, h1]
  cases DifG g210 c X Y t (p - 1) <;> cases LG g210 c Y t p <;> cases LG g210 c Y t (p + 1) <;> rfl

theorem gap_site_g210 {p : Int} (hp : p < 0) (h0 : DifG g210 c X Y t p = false)
    (h1 : DifG g210 c X Y t (p + 1) = true) :
    DifG g210 c X Y (t + 1) p = xor (DifG g210 c X Y t (p - 1)) (!LG g210 c Y t p) := by
  rw [difG_g210_step t hp, h0, h1]
  cases DifG g210 c X Y t (p - 1) <;> cases LG g210 c Y t p <;> cases LG g210 c Y t (p + 1) <;> rfl

theorem clear_pair_site_g210 {p : Int} (hp : p < 0) (h0 : DifG g210 c X Y t p = false)
    (h1 : DifG g210 c X Y t (p + 1) = false) :
    DifG g210 c X Y (t + 1) p = DifG g210 c X Y t (p - 1) := by
  rw [difG_g210_step t hp, h0, h1]
  cases DifG g210 c X Y t (p - 1) <;> cases LG g210 c Y t p <;> cases LG g210 c Y t (p + 1) <;> rfl

end Sites210

/-! ### The parity twist and cancellation profiles -/

/-- The parity twist of a background: every even site is complemented. -/
def twist (B : Int → Bool) (p : Int) : Bool := xor (B p) (decide (p % 2 = 0))

theorem twist_pair (B : Int → Bool) (p : Int) :
    xor (twist B p) (twist B (p + 1)) = !(xor (B p) (B (p + 1))) := by
  unfold twist
  by_cases e : p % 2 = 0
  · have e' : ¬ (p + 1) % 2 = 0 := by omega
    simp only [e, e', decide_true, decide_false]
    cases B p <;> cases B (p + 1) <;> rfl
  · have e' : (p + 1) % 2 = 0 := by omega
    simp only [e, e', decide_true, decide_false]
    cases B p <;> cases B (p + 1) <;> rfl

/-- The twist fixes the site `-(r+1)` exactly when `r` is even. -/
theorem twist_at_gap (B : Int → Bool) (r : Nat) :
    twist B (-((r + 1 : Nat) : Int)) = B (-((r + 1 : Nat) : Int)) ↔ r % 2 = 0 := by
  unfold twist
  by_cases e : r % 2 = 0
  · have e' : ¬ (-((r + 1 : Nat) : Int)) % 2 = 0 := by omega
    simp only [e, e', decide_false, Bool.xor_false]
  · have e' : (-((r + 1 : Nat) : Int)) % 2 = 0 := by omega
    simp only [e, e', decide_true, iff_false]
    cases B (-((r + 1 : Nat) : Int)) <;> simp

theorem flat_iff_adj {B : Int → Bool} {j : Nat} :
    Flat B 1 j ↔ ∀ p : Int, -(j : Int) ≤ p → p ≤ -2 → B p = B (p + 1) := by
  rw [flat_one_iff]
  constructor
  · intro h p lo hi
    have a := h (-p).toNat (by omega) (by omega)
    have b := h (-p - 1).toNat (by omega) (by omega)
    rw [show -(((-p).toNat : Nat) : Int) = p by omega] at a
    rw [show -(((-p - 1).toNat : Nat) : Int) = p + 1 by omega] at b
    rw [a, b]
  · intro h i
    induction i with
    | zero => intro h1; exact absurd h1 (by omega)
    | succ i ih =>
      intro _ hij
      by_cases i0 : i = 0
      · subst i0
        rw [show -((0 + 1 : Nat) : Int) = -1 by omega]
      · have e := h (-((i + 1 : Nat) : Int)) (by omega) (by omega)
        rw [e, show -((i + 1 : Nat) : Int) + 1 = -(i : Int) by omega]
        exact ih (by omega) (by omega)

/-- The one-step profile of a cancelling cluster of size `r` over the background `B`. -/
def CancelProfile (Δ' B : Int → Bool) (r : Nat) : Prop :=
  Δ' (-1) = false ∧ (∀ p : Int, -(r : Int) < p → p ≤ -2 → Δ' p = xor (B p) (B (p + 1))) ∧
    Δ' (-(r : Int)) = !(xor (B (-(r : Int))) (B (-(r : Int) + 1)))

theorem profile_clear_iff {Δ' B : Int → Bool} {r J : Nat} (P : CancelProfile Δ' B r)
    (hJ : J < r) : DefectClear Δ' J ↔ Flat B 1 J := by
  rw [flat_iff_adj]
  constructor
  · intro h p lo hi
    have e := h p (by omega) (by omega)
    rw [P.2.1 p (by omega) hi] at e
    revert e
    cases B p <;> cases B (p + 1) <;> simp
  · intro h p lo hi
    by_cases m1 : p = -1
    · rw [m1]; exact P.1
    · rw [P.2.1 p (by omega) (by omega), h p lo (by omega)]
      cases B (p + 1) <;> rfl

/-- A cancellation profile has front `J < r` if and only if the first background wall lies at `J` or the background is flat across the whole cluster. -/
theorem profile_front {Δ' B : Int → Bool} {r : Nat} (hr : 2 ≤ r) (P : CancelProfile Δ' B r)
    {J : Nat} (hJ : J < r) :
    Front Δ' J ↔ (1 ≤ J ∧ J + 2 ≤ r ∧ Flat B 1 J ∧ B (-(J : Int) - 1) ≠ B (-(J : Int))) ∨
      (J = r - 1 ∧ Flat B 1 r) := by
  have cl := profile_clear_iff P hJ
  unfold Front
  rw [cl]
  rcases Nat.eq_zero_or_pos J with z | z
  · subst z
    rw [show -((0 : Nat) : Int) - 1 = -1 by omega, P.1]
    constructor
    · rintro ⟨_, h⟩; cases h
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega
  · by_cases inner : J + 2 ≤ r
    · rw [P.2.1 (-(J : Int) - 1) (by omega) (by omega), show -(J : Int) - 1 + 1 = -(J : Int) by omega]
      constructor
      · rintro ⟨f, w⟩
        refine Or.inl ⟨z, inner, f, ?_⟩
        intro e; rw [e] at w; revert w; cases B (-(J : Int)) <;> simp
      · rintro (⟨_, _, f, w⟩ | ⟨h, _⟩)
        · refine ⟨f, ?_⟩
          revert w; cases B (-(J : Int) - 1) <;> cases B (-(J : Int)) <;> simp
        · omega
    · have hJr : J = r - 1 := by omega
      have edge : -(J : Int) - 1 = -(r : Int) := by omega
      rw [edge, P.2.2, flat_iff_adj, flat_iff_adj]
      constructor
      · rintro ⟨f, w⟩
        refine Or.inr ⟨hJr, fun p lo hi => ?_⟩
        by_cases pr : p = -(r : Int)
        · rw [pr]
          revert w; cases B (-(r : Int)) <;> cases B (-(r : Int) + 1) <;> simp
        · exact f p (by omega) hi
      · rintro (⟨_, h, _⟩ | ⟨_, f⟩)
        · omega
        · refine ⟨fun p lo hi => f p (by omega) hi, ?_⟩
          rw [f (-(r : Int)) (by omega) (by omega)]
          cases B (-(r : Int) + 1) <;> rfl

/-- The whole cluster clears if and only if the background is flat on `-(r-1), …, -1` and has a wall at the tail. -/
theorem profile_clear {Δ' B : Int → Bool} {r : Nat} (hr : 2 ≤ r) (P : CancelProfile Δ' B r) :
    DefectClear Δ' r ↔ Flat B 1 (r - 1) ∧ B (-(r : Int)) ≠ B (-(r : Int) + 1) := by
  constructor
  · intro h
    refine ⟨(profile_clear_iff P (by omega)).1 (clear_mono h (by omega)), ?_⟩
    have e := h (-(r : Int)) (by omega) (by omega)
    rw [P.2.2] at e
    intro q; rw [q] at e; revert e; cases B (-(r : Int) + 1) <;> simp
  · rintro ⟨f, w⟩ p lo hi
    by_cases pr : p = -(r : Int)
    · rw [pr, P.2.2]
      revert w; cases B (-(r : Int)) <;> cases B (-(r : Int) + 1) <;> simp
    · exact (profile_clear_iff P (by omega : r - 1 < r)).2 f p (by omega) hi

/-! ### Rule 30 and rule 210 cancellations -/

section Cancel

variable {c : Nat → Bool} {X Y : Int → Bool} {t r : Nat}

/-- Rule 30 cancels on a white tick into the profile of its own background. -/
theorem cancel_profile_g30 (off : c t = false) (hK : DefectCluster (Dif c X Y t) r) :
    CancelProfile (Dif c X Y (t + 1)) (L c Y t) r :=
  ⟨defect_cluster_head off hK, fun _ lo hi => defect_cluster_interior hK lo hi, defect_cluster_tail hK⟩

/-- Under rule 210, an `r`-defect cluster clears at site `-1` on a black tick. -/
theorem defect_cluster_head_g210 (on : c t = true) (hK : DefectCluster (DifG g210 c X Y t) r) :
    DifG g210 c X Y (t + 1) (-1) = false := by
  have hr := hK.1
  have h1 : DifG g210 c X Y t (-1) = true := hK.2.1 1 (by omega) (by omega)
  have h2 : DifG g210 c X Y t (-2) = true := hK.2.1 2 (by omega) hK.1
  rw [boundaryG_g210, h1, h2, on]
  rfl

/-- Under rule 210, the western edge `-r` steps to `B(-r) ⊕ B(-r + 1)`. -/
theorem defect_cluster_tail_g210 (hK : DefectCluster (DifG g210 c X Y t) r) :
    DifG g210 c X Y (t + 1) (-(r : Int)) =
      xor (LG g210 c Y t (-(r : Int))) (LG g210 c Y t (-(r : Int) + 1)) := by
  obtain ⟨hr, hall, hend⟩ := hK
  apply west_edge_site_g210 (by omega)
  · rw [show -(r : Int) - 1 = -((r : Int) + 1) by omega]
    exact hend
  · exact hall r (by omega) (Nat.le_refl r)
  · have e := hall (r - 1) (by omega) (by omega)
    rwa [show -((r - 1 : Nat) : Int) = -(r : Int) + 1 by omega] at e

/-- Under rule 210, each interior site `-(r - 1) ≤ p ≤ -2` steps to `twist B p ⊕ twist B (p + 1)`. -/
theorem defect_cluster_interior_g210 (hK : DefectCluster (DifG g210 c X Y t) r) {p : Int}
    (lo : -(r : Int) < p) (hi : p ≤ -2) :
    DifG g210 c X Y (t + 1) p = xor (twist (LG g210 c Y t) p) (twist (LG g210 c Y t) (p + 1)) := by
  obtain ⟨_, hall, _⟩ := hK
  have at_ : ∀ q : Int, -(r : Int) ≤ q → q ≤ -1 → DifG g210 c X Y t q = true := fun q l h => by
    have e := hall (-q).toNat (by omega) (by omega)
    rwa [show -(((-q).toNat : Nat) : Int) = q by omega] at e
  rw [twist_pair, cluster_interior_g210 (by omega) (at_ _ (by omega) (by omega))
    (at_ _ (by omega) (by omega)) (at_ _ (by omega) (by omega))]

/-- Rule 210 cancels on a black tick into the profile of its twisted background. -/
theorem cancel_profile_g210 (on : c t = true) (hK : DefectCluster (DifG g210 c X Y t) r) :
    CancelProfile (DifG g210 c X Y (t + 1)) (twist (LG g210 c Y t)) r :=
  ⟨defect_cluster_head_g210 on hK, fun _ lo hi => defect_cluster_interior_g210 hK lo hi, by
    rw [defect_cluster_tail_g210 hK, twist_pair, Bool.not_not]⟩

/-- Inside a rule-210 cluster cancelled on a black tick, the post-cancel front obeys the cancellation-profile front law on the twisted background. -/
theorem defect_cluster_front_g210 (on : c t = true) (hK : DefectCluster (DifG g210 c X Y t) r)
    {J : Nat} (hJ : J < r) :
    Front (DifG g210 c X Y (t + 1)) J ↔
      (1 ≤ J ∧ J + 2 ≤ r ∧ Flat (twist (LG g210 c Y t)) 1 J ∧
          twist (LG g210 c Y t) (-(J : Int) - 1) ≠ twist (LG g210 c Y t) (-(J : Int))) ∨
        (J = r - 1 ∧ Flat (twist (LG g210 c Y t)) 1 r) :=
  profile_front hK.1 (cancel_profile_g210 on hK) hJ

/-- Under rule 210 on a black tick, an `r`-cluster clears if and only if the background alternates on `-(r-1), …, -1` and is flat across `-r, -r + 1`. -/
theorem defect_cluster_resonant_g210 (on : c t = true) (hK : DefectCluster (DifG g210 c X Y t) r) :
    DefectClear (DifG g210 c X Y (t + 1)) r ↔
      (∀ p : Int, -(r : Int) < p → p ≤ -2 → LG g210 c Y t p ≠ LG g210 c Y t (p + 1)) ∧
        LG g210 c Y t (-(r : Int)) = LG g210 c Y t (-(r : Int) + 1) := by
  rw [profile_clear hK.1 (cancel_profile_g210 on hK), flat_iff_adj]
  have tp := twist_pair (LG g210 c Y t)
  constructor
  · rintro ⟨f, w⟩
    refine ⟨fun p lo hi e => ?_, ?_⟩
    · have q := tp p
      rw [f p (by omega) hi, e] at q
      revert q; cases twist (LG g210 c Y t) (p + 1) <;> cases LG g210 c Y t (p + 1) <;> simp
    · have q := tp (-(r : Int))
      revert q w
      cases twist (LG g210 c Y t) (-(r : Int)) <;> cases twist (LG g210 c Y t) (-(r : Int) + 1) <;>
        cases LG g210 c Y t (-(r : Int)) <;> cases LG g210 c Y t (-(r : Int) + 1) <;> simp
  · rintro ⟨f, w⟩
    refine ⟨fun p lo hi => ?_, ?_⟩
    · have q := tp p
      have ne := f p (by omega) hi
      revert q ne
      cases twist (LG g210 c Y t) p <;> cases twist (LG g210 c Y t) (p + 1) <;>
        cases LG g210 c Y t p <;> cases LG g210 c Y t (p + 1) <;> simp
    · have q := tp (-(r : Int))
      rw [w] at q
      revert q
      cases twist (LG g210 c Y t) (-(r : Int)) <;> cases twist (LG g210 c Y t) (-(r : Int) + 1) <;>
        cases LG g210 c Y t (-(r : Int) + 1) <;> simp

/-- Behind a cleared rule-210 cluster, the new front stops at `r` if and only if `Δ(-(r+2)) = B(-(r+1))`. -/
theorem resonant_stop_g210 (hK : DefectCluster (DifG g210 c X Y t) r)
    (clear : DefectClear (DifG g210 c X Y (t + 1)) r) :
    Front (DifG g210 c X Y (t + 1)) r ↔
      DifG g210 c X Y t (-((r + 2 : Nat) : Int)) = LG g210 c Y t (-((r + 1 : Nat) : Int)) := by
  obtain ⟨hr, hall, hend⟩ := hK
  have e : DifG g210 c X Y (t + 1) (-((r + 1 : Nat) : Int)) =
      xor (DifG g210 c X Y t (-((r + 2 : Nat) : Int))) (!LG g210 c Y t (-((r + 1 : Nat) : Int))) := by
    rw [gap_site_g210 (by omega)
      (by rw [show -((r + 1 : Nat) : Int) = -((r : Int) + 1) by omega]; exact hend)
      (by rw [show -((r + 1 : Nat) : Int) + 1 = -(r : Int) by omega]
          exact hall r (by omega) (Nat.le_refl r)),
      show -((r + 1 : Nat) : Int) - 1 = -((r + 2 : Nat) : Int) by omega]
  unfold Front
  rw [show -(r : Int) - 1 = -((r + 1 : Nat) : Int) by omega, e]
  constructor
  · rintro ⟨_, edge⟩
    revert edge
    cases DifG g210 c X Y t (-((r + 2 : Nat) : Int)) <;>
      cases LG g210 c Y t (-((r + 1 : Nat) : Int)) <;> simp
  · intro h
    refine ⟨clear, ?_⟩
    rw [h]
    cases LG g210 c Y t (-((r + 1 : Nat) : Int)) <;> rfl

end Cancel

/-! ### Rule 30 vs. rule 210 separation -/

/-- On every background and for every `r ≥ 2`, the rule-30 and rule-210 cluster-clearing conditions cannot both hold. -/
theorem resonance_exclusive (B : Int → Bool) {r : Nat} (hr : 2 ≤ r) :
    ¬ ((Flat B 1 (r - 1) ∧ B (-(r : Int)) ≠ B (-(r : Int) + 1)) ∧
      (Flat (twist B) 1 (r - 1) ∧ twist B (-(r : Int)) ≠ twist B (-(r : Int) + 1))) := by
  rintro ⟨⟨f, w⟩, ⟨f', w'⟩⟩
  rw [flat_iff_adj] at f f'
  by_cases r2 : r = 2
  · subst r2
    have q := twist_pair B (-((2 : Nat) : Int))
    revert q w w'
    cases B (-((2 : Nat) : Int)) <;> cases B (-((2 : Nat) : Int) + 1) <;>
      cases twist B (-((2 : Nat) : Int)) <;> cases twist B (-((2 : Nat) : Int) + 1) <;> simp
  · have a := f (-2) (by omega) (by omega)
    have b := f' (-2) (by omega) (by omega)
    have q := twist_pair B (-2)
    rw [a, b] at q
    revert q; cases twist B (-2 + 1) <;> cases B (-2 + 1) <;> simp

/-- Over a common background on `-r, …, -1`, an `r`-cluster of rule 30 cancelled on a white tick and an `r`-cluster of rule 210 cancelled on a black tick never both clear. -/
theorem rule30_g210_resonance_exclusive {c c' : Nat → Bool} {X Y X' Y' : Int → Bool} {t t' r : Nat}
    (same : ∀ p : Int, -(r : Int) ≤ p → p ≤ -1 → L c Y t p = LG g210 c' Y' t' p)
    (off : c t = false) (hK : DefectCluster (Dif c X Y t) r)
    (on : c' t' = true) (hK' : DefectCluster (DifG g210 c' X' Y' t') r) :
    ¬ (DefectClear (Dif c X Y (t + 1)) r ∧ DefectClear (DifG g210 c' X' Y' (t' + 1)) r) := by
  rintro ⟨h30, h210⟩
  have hr := hK.1
  have r30 := (profile_clear hr (cancel_profile_g30 off hK)).1 h30
  have r210 := (profile_clear hr (cancel_profile_g210 on hK')).1 h210
  apply resonance_exclusive (LG g210 c' Y' t') hr
  refine ⟨⟨?_, ?_⟩, r210⟩
  · have f := r30.1
    rw [flat_iff_adj] at f ⊢
    intro p lo hi
    rw [← same p (by omega) (by omega), ← same (p + 1) (by omega) (by omega)]
    exact f p lo hi
  · rw [← same _ (by omega) (by omega), ← same _ (by omega) (by omega)]
    exact r30.2

/-! ### No background dictionary for the local defect law -/

/-- Rule 30's local defect law at a site, for a free defect row `Δ` and background `B`. -/
def stepLaw30 (Δ B : Int → Bool) (p : Int) : Bool :=
  xor (xor (xor (Δ (p - 1)) ((!B (p + 1)) && Δ p)) ((!B p) && Δ (p + 1))) (Δ p && Δ (p + 1))

/-- Rule 210's local defect law at a site. -/
def stepLaw210 (Δ B : Int → Bool) (p : Int) : Bool :=
  xor (xor (xor (Δ (p - 1)) (B (p + 1) && Δ p)) ((!B p) && Δ (p + 1))) (Δ p && Δ (p + 1))

theorem stepLaw30_spec {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) {p : Int} (hp : p ≤ -1) :
    Dif c X Y (t + 1) p = stepLaw30 (Dif c X Y t) (L c Y t) p :=
  dif_recurrence t hp

theorem stepLaw210_spec {c : Nat → Bool} {X Y : Int → Bool} (t : Nat) {p : Int} (hp : p < 0) :
    DifG g210 c X Y (t + 1) p = stepLaw210 (DifG g210 c X Y t) (LG g210 c Y t) p :=
  difG_g210_step t hp

/-- No position-dependent flip `σ` of the background turns rule 210's local defect law into rule 30's at every site `p ≤ -2`. -/
theorem no_background_dictionary :
    ¬ ∃ σ : Int → Bool, ∀ Δ B : Int → Bool, ∀ p : Int, p ≤ -2 →
      stepLaw210 Δ B p = stepLaw30 Δ (fun q => xor (B q) (σ q)) p := by
  rintro ⟨σ, h⟩
  have e1 := h (fun q => decide (q = -4)) (fun _ => false) (-4) (by omega)
  have e2 := h (fun q => decide (q = -2)) (fun _ => false) (-3) (by omega)
  simp [stepLaw210, stepLaw30] at e1 e2
  cases hσ : σ (-3) <;> simp_all

/-! ### The early white-restart background -/

/-- The driven left half at `p < 0`, tick `t`, reads the driver only through `c 0, …, c (t-1)`. -/
theorem L_prefix {c c' : Nat → Bool} {Y : Int → Bool} :
    ∀ {t : Nat}, (∀ u, u < t → c u = c' u) → ∀ p : Int, p < 0 → L c Y t p = L c' Y t p
  | 0, _, p, hp => by rw [L_zero hp, L_zero hp]
  | t + 1, h, p, hp => by
    have ih := L_prefix (c := c) (c' := c') (Y := Y) (t := t) (fun u hu => h u (by omega))
    rw [L_succ hp, L_succ hp, ih (p - 1) (by omega), ih p hp]
    by_cases q : p + 1 < 0
    · rw [ih (p + 1) q]
    · rw [show p + 1 = 0 by omega, L_col0, L_col0, h t (by omega)]

/-- The white-restart background at `-1` and `-2` at tick `t` depends only on `c 0, …, c (t - 1)`. -/
theorem bg_prefix {s s' t : Nat} (h : ∀ u, u < t → cell (s + u) 0 = cell (s' + u) 0) :
    Bg s t (-1) = Bg s' t (-1) ∧ Bg s t (-2) = Bg s' t (-2) :=
  ⟨L_prefix h (-1) (by omega), L_prefix h (-2) (by omega)⟩

/-- Survival to tick `t` depends only on `c 0, …, c t`. -/
theorem survives_prefix {c c' : Nat → Bool} {t : Nat} (h : ∀ u, u ≤ t → c u = c' u) :
    (∀ k, k < t → ¬ Failed c k) ↔ (∀ k, k < t → ¬ Failed c' k) :=
  ⟨fun s k hk => (not_congr (failed_congr (t := k) fun u hu => h u (by omega))).1 (s k hk),
    fun s k hk => (not_congr (failed_congr (t := k) fun u hu => h u (by omega))).2 (s k hk)⟩

end Ruliology.CellularAutomata.Rule30DefectClusterComparison
