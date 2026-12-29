module

public import Ruliology.CellularAutomata.Rule30CrystalTruncationAndPatternFloors

@[expose] public section

/-!
# Rule 30: finite-state horizon reflection and bounds for periodic crystals

This module builds on `Rule30CrystalTruncationAndPatternFloors` and `Rule30PeriodTwoNoFloor`,
establishing finite-state horizon periodicity for eternal space-time periodic crystals, a finite
reflection principle for all space-time periodic crystals `(c, x)` of spatial depth period `P ≥ 2`
and temporal period `Q ≥ 1` (`k ≤ Q * 2 ^ e + 1`, and `k ≤ Q * 2 ^ e` when eternal), and
shifted-periodic survival bounds `n ≤ crystalSurvival c x B n < n + B` for eternal periodic
crystals conditional on excess-`B` failure over the finite prefix `n < P` and `1 ≤ k ≤ Q * 2 ^ B`.

Whereas `Rule30PeriodTwoNoFloor` establishes eternal validity and truncation validity
(`trunc_valid_c9`, `trunc_valid_c14`) for `row9` and `row14` and rules out a uniform density
floor across all periodic center patterns, and `Rule30CrystalTruncationAndPatternFloors` computes
exact cutoff horizons for `row9` and `row14`, this module derives general post-cutoff
periodicity, finite reflection bounds, and conditional shifted-periodic survival bounds for
arbitrary space-time periodic crystals.

## Overview

1. Causal prefix invariance and eternal truncation characterization.
   - `gvalid_iff_of_agree_prefix` proves causal prefix invariance: seeds agreeing on bits `< H`
     have identical `GValid` status at horizon `H`.
   - `eternal_iff_forall_gvalid_trunc` shows that an infinite row `x` is `Eternal c x` if and only
     if every truncation `trunc x n` is `GValid` up to horizon `n`.

2. Finite-state `Q * 2 ^ J` pigeonhole and post-cutoff `GValid` eventual periodicity.
   - `crystal_diagBlock_iter_periodic` proves by finite pigeonhole on `Q * 2 ^ J` states that
     iterating `crystalDiagBlock c x P Q J` from any `(p₀, w₀)` (`p₀ < Q`, `w₀ < 2 ^ J`) enters
     a cycle with `1 ≤ per` and `pre + per ≤ Q * 2 ^ J`.
   - Combining `orb_mod_two_pow_of_init`, `orb_shift`, `orb_mod_two_pow_step`, and
     `crystalDiagBlock` across arbitrary cutoff residues `r < P` yields
     `crystal_trunc_gvalid_eventuallyPeriodic`: for every eternal space-time periodic crystal
     `(c, x, P, Q)`, residue `r < P`, and post-cutoff window `J`, there exist `pre` and `per` with
     `1 ≤ per` and `pre + per ≤ Q * 2 ^ J` such that for all `k ≥ pre + 1` and all `e ≤ J`,
     `GValid c (trunc x (P * (k + per) + r)) (P * (k + per) + r + e) ↔ GValid c (trunc x (P * k + r)) (P * k + r + e)`.

3. Finite reflection principle and shifted-periodic survival horizon.
   - `gvalidBool` decides `GValid c X H` (`gvalidBool_eq_true_iff`), and `crystalSurvival c x B n`
     computes `max { H ≤ n + B | GValid c (trunc x n) H }`.
   - `crystal_trunc_excess_bound_iff_prefix` proves that for every space-time periodic crystal
     `(c, x, P, Q)`, residue `r < P`, and excess `e`, both universal non-survival and universal
     survival at excess `e` across all blocks `k ≥ 1` are equivalent to checking only the finite
     prefix `1 ≤ k ≤ Q * 2 ^ e + 1` (and `1 ≤ k ≤ Q * 2 ^ e` when `Eternal c x` holds,
     `crystal_trunc_excess_bound_iff_prefix_eternal`).
   - `crystal_survival_bounds_and_periodicity` proves that whenever an eternal periodic crystal
     `(c, x, P, Q)` fails `GValid` at excess `B` on `n < P` and across blocks `1 ≤ k ≤ Q * 2 ^ B`
     for each residue `r < P`, `crystalSurvival c x B n` is the exact maximum `GValid` horizon
     for every `n : Nat`, satisfies `n ≤ crystalSurvival c x B n < n + B`, is eventually
     shifted-periodic from `N₀ = P * (Q * 2 ^ B)` with period `1 ≤ T ≤ P * (Q * 2 ^ B) ^ P`, and
     repeats every post-`N₀` excess value infinitely often.

4. Closed-form evaluation on the all-black center and alternating crystal.
   - Evaluates `crystalSurvival` in closed form on `(constTrue, altRow)` (`constTrue := fun _ => true`,
     `altRow i := decide (i % 2 = 1)`, `P = 2`, `Q = 1`), proving `altRow_crystal`,
     `trunc_altRow_gvalid_exact`, `trunc_altRow_not_gvalid_succ`, `crystalSurvival_altRow_exact`,
     and `crystalSurvival_altRow_period_and_bounds`: for every `n : Nat`, the survival horizon is
     `2 * (n / 2) + 1` (matching `n + 1` on even `n` and `n` on odd `n`, with shifted period `2`).

Whether non-constant periodic center patterns of period `P ≥ 2` admit positive per-pattern finite
`GValid` density floors or whether every eternal periodic crystal has a finite truncation excess
bound, together with `Rule30Coupled.CQ` and Rule 30 Prize Problems 1 to 3, remains open.
-/

namespace Ruliology.CellularAutomata
namespace Rule30CrystalTruncationBounds

open Rule30PeriodTwoNoFloor
open Rule30CrystalTruncationAndPatternFloors

/-! ## Section 1: Antitonicity, causal prefix invariance, and eternal truncation characterization -/

/-- Horizon antitonicity of `GValid`: validity to horizon `H'` implies validity to every
shorter horizon `H ≤ H'`. -/
private theorem gvalid_anti {c : Nat → Bool} {X H H' : Nat} (hv : GValid c X H') (h : H ≤ H') :
    GValid c X H := by
  intro t ht
  obtain ⟨k1, k2, k3⟩ := hv t (by omega)
  exact ⟨k1, fun hd hc1 hlt => k2 hd hc1 (by omega), fun hd hc1 hlt => k3 hd hc1 (by omega)⟩

private theorem kick_eq_of_agree_prefix (c : Nat → Bool) (X Y H : Nat)
    (hXY : ∀ i, i < H → X.testBit i = Y.testBit i) (t : Nat) (ht : t < H) :
    kick c X t = kick c Y t := by
  unfold kick tr
  rw [orb_mod_two_pow_step c X Y H hXY t 0 (by omega)]

/-- Causal prefix invariance of `GValid`: two finite seeds that agree on all bits `< H` have
identical `GValid` status at horizon `H`. -/
theorem gvalid_iff_of_agree_prefix (c : Nat → Bool) (X Y H : Nat)
    (hXY : ∀ i, i < H → X.testBit i = Y.testBit i) :
    GValid c X H ↔ GValid c Y H := by
  have hk : ∀ t, t < H → kick c X t = kick c Y t := kick_eq_of_agree_prefix c X Y H hXY
  constructor
  · intro hv t ht
    obtain ⟨k1, k2, k3⟩ := hv t ht
    refine ⟨fun hd => k1 (by rw [hk t ht]; exact hd),
      fun hd hc1 h1 => by rw [← hk (t + 1) h1]; exact k2 (by rw [hk t ht]; exact hd) hc1 h1,
      fun hd hc1 h2 => by rw [← hk (t + 2) h2]; exact k3 (by rw [hk t ht]; exact hd) hc1 h2⟩
  · intro hv t ht
    obtain ⟨k1, k2, k3⟩ := hv t ht
    refine ⟨fun hd => k1 (by rw [← hk t ht]; exact hd),
      fun hd hc1 h1 => by rw [hk (t + 1) h1]; exact k2 (by rw [← hk t ht]; exact hd) hc1 h1,
      fun hd hc1 h2 => by rw [hk (t + 2) h2]; exact k3 (by rw [← hk t ht]; exact hd) hc1 h2⟩

/-- Universal truncation lower bound: every `n`-bit truncation of an eternal row `x` is `GValid`
through horizon `n`. -/
theorem gvalid_trunc_self {c x : Nat → Bool} (hx : Eternal c x) (n : Nat) :
    GValid c (trunc x n) n :=
  gvalid_of_eternal hx (trunc x n) n (fun i hi => testBit_trunc x n i hi)

private theorem kick_trunc_eq_kickF (c x : Nat → Bool) (N t : Nat) (ht : t < N) :
    kick c (trunc x N) t = kickF c x t := by
  unfold kick kickF tr
  rw [orb_agree c (trunc x N) x t N (fun i hi => testBit_trunc x N i hi) 0 (by omega)]

/-- An infinite row `x` is `Eternal` beside `c` if and only if every finite truncation
`trunc x n` is `GValid` up to horizon `n`. -/
theorem eternal_iff_forall_gvalid_trunc (c x : Nat → Bool) :
    Eternal c x ↔ ∀ n, GValid c (trunc x n) n := by
  constructor
  · exact gvalid_trunc_self
  · intro h t
    have hv := h (t + 3) t (by omega)
    obtain ⟨k1, k2, k3⟩ := hv
    have hk0 := kick_trunc_eq_kickF c x (t + 3) t (by omega)
    have hk1 := kick_trunc_eq_kickF c x (t + 3) (t + 1) (by omega)
    have hk2 := kick_trunc_eq_kickF c x (t + 3) (t + 2) (by omega)
    refine ⟨fun hd => k1 (by rw [hk0]; exact hd),
      fun hd hc1 => by rw [← hk1]; exact k2 (by rw [hk0]; exact hd) hc1 (by omega),
      fun hd hc1 => by rw [← hk2]; exact k3 (by rw [hk0]; exact hd) hc1 (by omega)⟩

/-! ## Section 2: Finite-state `Q * 2 ^ J` pigeonhole and post-cutoff `GValid` eventual periodicity -/

/-- One `P`-step diagonal block transition as a state-to-state map on `Nat × Nat`. -/
def crystalDiagStep (c x : Nat → Bool) (P Q J : Nat) (s : Nat × Nat) : Nat × Nat :=
  crystalDiagBlock c x P Q J s.1 s.2

/-- `m`-fold iteration of `crystalDiagStep c x P Q J`. -/
def crystalDiagIter (c x : Nat → Bool) (P Q J : Nat) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | m + 1, s => crystalDiagStep c x P Q J (crystalDiagIter c x P Q J m s)

private theorem crystalDiagIter_add (c x : Nat → Bool) (P Q J : Nat) (s : Nat × Nat) :
    ∀ a b, crystalDiagIter c x P Q J (a + b) s =
      crystalDiagIter c x P Q J b (crystalDiagIter c x P Q J a s)
  | _, 0 => rfl
  | a, b + 1 => by
    rw [← Nat.add_assoc]
    show crystalDiagStep c x P Q J (crystalDiagIter c x P Q J (a + b) s) =
      crystalDiagStep c x P Q J (crystalDiagIter c x P Q J b (crystalDiagIter c x P Q J a s))
    rw [crystalDiagIter_add c x P Q J s a b]

private theorem crystalDiagBlockAux_lt (c x : Nat → Bool) (P Q J phase : Nat) :
    ∀ r w, crystalDiagBlockAux c x P Q J phase r w < 2 ^ J
  | 0, w => Nat.mod_lt _ (Nat.pow_pos (by decide))
  | r + 1, w => Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem crystalDiagIter_bounds (c x : Nat → Bool) (P Q J : Nat) (hQ : 0 < Q)
    (s : Nat × Nat) (h1 : s.1 < Q) (h2 : s.2 < 2 ^ J) :
    ∀ m, (crystalDiagIter c x P Q J m s).1 < Q ∧ (crystalDiagIter c x P Q J m s).2 < 2 ^ J
  | 0 => ⟨h1, h2⟩
  | _ + 1 =>
    ⟨Nat.mod_lt _ hQ, crystalDiagBlockAux_lt c x P Q J _ P _⟩

private theorem exists_hit_le (g : Nat → Nat) (v : Nat) :
    ∀ n, (∃ i, i ≤ n ∧ g i = v) ∨ (∀ i, i ≤ n → g i ≠ v)
  | 0 =>
    if h : g 0 = v then Or.inl ⟨0, Nat.le_refl 0, h⟩
    else Or.inr (fun i hi => by
      have hi0 : i = 0 := by omega
      rw [hi0]
      exact h)
  | n + 1 =>
    match exists_hit_le g v n with
    | Or.inl ⟨i, hi, heq⟩ => Or.inl ⟨i, by omega, heq⟩
    | Or.inr hne =>
      if h : g (n + 1) = v then Or.inl ⟨n + 1, Nat.le_refl _, h⟩
      else Or.inr (fun i hi => by
        by_cases hlt : i ≤ n
        · exact hne i hlt
        · have : i = n + 1 := by omega
          subst this
          exact h)

private theorem exists_other_hit_le (g : Nat → Nat) (v i₀ : Nat) :
    ∀ n, (∃ j, j ≤ n ∧ j ≠ i₀ ∧ g j = v) ∨ (∀ j, j ≤ n → j ≠ i₀ → g j ≠ v)
  | 0 =>
    if h : 0 ≠ i₀ ∧ g 0 = v then Or.inl ⟨0, Nat.le_refl 0, h.1, h.2⟩
    else Or.inr (fun j hj hne => by
      have : j = 0 := by omega
      subst this
      intro heq
      exact h ⟨hne, heq⟩)
  | n + 1 =>
    match exists_other_hit_le g v i₀ n with
    | Or.inl ⟨j, hj, hne, heq⟩ => Or.inl ⟨j, by omega, hne, heq⟩
    | Or.inr hall =>
      if h : n + 1 ≠ i₀ ∧ g (n + 1) = v then Or.inl ⟨n + 1, Nat.le_refl _, h.1, h.2⟩
      else Or.inr (fun j hj hne heq => by
        by_cases hlt : j ≤ n
        · exact hall j hlt hne heq
        · have : j = n + 1 := by omega
          subst this
          exact h ⟨hne, heq⟩)

private theorem nat_pigeonhole :
    ∀ M (g : Nat → Nat), (∀ i, i ≤ M → g i < M) →
      ∃ a b, a < b ∧ b ≤ M ∧ g a = g b
  | 0, g, hg => absurd (hg 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | M + 1, g, hg => by
    rcases exists_hit_le g M (M + 1) with ⟨i₀, hi₀, hgi₀⟩ | hno
    · rcases exists_other_hit_le g M i₀ (M + 1) with ⟨j, hj, hne, hgj⟩ | honly
      · by_cases hlt : i₀ < j
        · exact ⟨i₀, j, hlt, hj, hgi₀.trans hgj.symm⟩
        · exact ⟨j, i₀, by omega, hi₀, hgj.trans hgi₀.symm⟩
      · let g' : Nat → Nat := fun k => if k < i₀ then g k else g (k + 1)
        have hg' : ∀ k, k ≤ M → g' k < M := by
          intro k hk
          dsimp only [g']
          by_cases hki : k < i₀
          · simp only [hki, ↓reduceIte]
            have hlt1 := hg k (by omega)
            have hne1 := honly k (by omega) (by omega)
            omega
          · simp only [hki, ↓reduceIte]
            have hlt1 := hg (k + 1) (by omega)
            have hne1 := honly (k + 1) (by omega) (by omega)
            omega
        obtain ⟨a, b, hab, hbM, heq⟩ := nat_pigeonhole M g' hg'
        let idx : Nat → Nat := fun k => if k < i₀ then k else k + 1
        have hidx : ∀ k, g' k = g (idx k) := fun k => by
          dsimp only [g', idx]
          split <;> rfl
        refine ⟨idx a, idx b, ?_, ?_, ?_⟩
        · dsimp only [idx]
          split <;> split <;> omega
        · dsimp only [idx]
          split <;> omega
        · rw [← hidx a, ← hidx b]
          exact heq
    · have hg' : ∀ i, i ≤ M → g i < M := by
        intro i hi
        have hlt := hg i (by omega)
        have hne := hno i (by omega)
        omega
      obtain ⟨a, b, hab, hbM, heq⟩ := nat_pigeonhole M g hg'
      exact ⟨a, b, hab, by omega, heq⟩

private theorem encode_pair_inj {W : Nat} (s₁ s₂ : Nat × Nat) (h1 : s₁.2 < W) (h2 : s₂.2 < W)
    (heq : s₁.1 * W + s₁.2 = s₂.1 * W + s₂.2) : s₁ = s₂ := by
  have hq1 : (s₁.1 * W + s₁.2) / W = s₁.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, Nat.add_zero]
  have hq2 : (s₂.1 * W + s₂.2) / W = s₂.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h2, Nat.add_zero]
  have hr1 : (s₁.1 * W + s₁.2) % W = s₁.2 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  have hr2 : (s₂.1 * W + s₂.2) % W = s₂.2 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  have hf : s₁.1 = s₂.1 := by rw [← hq1, ← hq2, heq]
  have hs : s₁.2 = s₂.2 := by rw [← hr1, ← hr2, heq]
  cases s₁; cases s₂; simp_all

/-- Finite-state pigeonhole for `crystalDiagBlock`: from any valid initial state
`(p₀, w₀) ∈ [0, Q) × [0, 2 ^ J)`, iterating `crystalDiagBlock c x P Q J` becomes periodic with
`1 ≤ per` and `pre + per ≤ Q * 2 ^ J`. -/
theorem crystal_diagBlock_iter_periodic (c x : Nat → Bool) (P Q J : Nat)
    (hQ : 0 < Q) (p₀ w₀ : Nat) (hp₀ : p₀ < Q) (hw₀ : w₀ < 2 ^ J) :
    ∃ pre per, 1 ≤ per ∧ pre + per ≤ Q * 2 ^ J ∧
      ∀ m, pre ≤ m →
        crystalDiagIter c x P Q J (m + per) (p₀, w₀) =
          crystalDiagIter c x P Q J m (p₀, w₀) := by
  let g : Nat → Nat := fun m =>
    let s := crystalDiagIter c x P Q J m (p₀, w₀)
    s.1 * 2 ^ J + s.2
  have hg : ∀ i, i ≤ Q * 2 ^ J → g i < Q * 2 ^ J := by
    intro i _
    have hb := crystalDiagIter_bounds c x P Q J hQ (p₀, w₀) hp₀ hw₀ i
    have hmul : (crystalDiagIter c x P Q J i (p₀, w₀)).1 * 2 ^ J + 2 ^ J ≤ Q * 2 ^ J := by
      have h1 : (crystalDiagIter c x P Q J i (p₀, w₀)).1 + 1 ≤ Q := hb.1
      calc (crystalDiagIter c x P Q J i (p₀, w₀)).1 * 2 ^ J + 2 ^ J
          = ((crystalDiagIter c x P Q J i (p₀, w₀)).1 + 1) * 2 ^ J := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ Q * 2 ^ J := Nat.mul_le_mul_right (2 ^ J) h1
    have h2 : (crystalDiagIter c x P Q J i (p₀, w₀)).2 < 2 ^ J := hb.2
    dsimp only [g]
    omega
  obtain ⟨a, b, hab, hbM, heq⟩ := nat_pigeonhole (Q * 2 ^ J) g hg
  have hba := crystalDiagIter_bounds c x P Q J hQ (p₀, w₀) hp₀ hw₀ a
  have hbb := crystalDiagIter_bounds c x P Q J hQ (p₀, w₀) hp₀ hw₀ b
  have hseq : crystalDiagIter c x P Q J a (p₀, w₀) = crystalDiagIter c x P Q J b (p₀, w₀) :=
    encode_pair_inj _ _ hba.2 hbb.2 heq
  refine ⟨a, b - a, by omega, by omega, ?_⟩
  intro m hm
  have hdecomp : m + (b - a) = b + (m - a) := by omega
  have hdecomp' : m = a + (m - a) := by omega
  rw [hdecomp, crystalDiagIter_add, ← hseq, ← crystalDiagIter_add, ← hdecomp']

private theorem diagRunFrom_lt (c x : Nat → Bool) (N J w₀ : Nat) :
    ∀ t, diagRunFrom c x N J w₀ t < 2 ^ J
  | 0 => Nat.mod_lt _ (Nat.pow_pos (by decide))
  | t + 1 => Nat.mod_lt _ (Nat.pow_pos (by decide))

private def diagInitAux (c x : Nat → Bool) (P Q J r : Nat) : Nat → Nat
  | 0 => 0
  | s + 1 =>
    let t := s % Q
    let b1 := orbF c x t (r - 1 - s)
    let b2 := if s + 1 < r then orbF c x t (r - 2 - s) else orbF c x t (P - 1)
    diagStep J (diagInitAux c x P Q J r s) b1 b2

private def diagInit (c x : Nat → Bool) (P Q J r : Nat) : Nat :=
  diagInitAux c x P Q J r r

private theorem diagInit_lt (c x : Nat → Bool) (P Q J r : Nat) :
    diagInit c x P Q J r < 2 ^ J := by
  unfold diagInit
  cases r with
  | zero => exact Nat.pow_pos (by decide)
  | succ r => exact Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem diagRun_init_eq (c x : Nat → Bool) (P Q J r : Nat)
    (hP : 2 ≤ P) (hr : r < P)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (hd : ∀ t i, orbF c x t (i + P) = orbF c x t i)
    (k : Nat) (hk : 1 ≤ k) :
    ∀ s, s ≤ r → diagRun c x (P * k + r) J s = diagInitAux c x P Q J r s := by
  have ht_mod : ∀ t i, orbF c x t i = orbF c x (t % Q) i := fun t i =>
    periodic_mod (f := fun u => orbF c x u i) (fun u => ht u i) t
  have hd_mod : ∀ t i, orbF c x t i = orbF c x t (i % P) := fun t i =>
    periodic_mod (f := fun j => orbF c x t j) (fun j => hd t j) i
  intro s
  induction s with
  | zero =>
    intro _
    simp [diagRun, diagRunFrom, diagInitAux]
  | succ s ih =>
    intro hs
    simp only [diagRun, diagRunFrom, diagInitAux]
    change diagStep J (diagRun c x (P * k + r) J s) _ _ = _
    rw [ih (by omega)]
    have hge2 : 2 ≤ P * k + r - s := by
      have : P ≤ P * k := Nat.le_mul_of_pos_right P hk
      omega
    simp only [hge2, ↓reduceIte]
    have hb1 : orbF c x s (P * k + r - s - 1) = orbF c x (s % Q) (r - 1 - s) := by
      rw [ht_mod s, hd_mod (s % Q)]
      have hsub : P * k + r - s - 1 = (r - 1 - s) + k * P := by
        rw [Nat.mul_comm k P]; omega
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show r - 1 - s < P by omega)]
    have hb2 : orbF c x s (P * k + r - s - 2) =
        if s + 1 < r then orbF c x (s % Q) (r - 2 - s) else orbF c x (s % Q) (P - 1) := by
      rw [ht_mod s, hd_mod (s % Q)]
      by_cases hsr : s + 1 < r
      · simp only [hsr, ↓reduceIte]
        have hsub : P * k + r - s - 2 = (r - 2 - s) + k * P := by
          rw [Nat.mul_comm k P]; omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show r - 2 - s < P by omega)]
      · simp only [hsr, ↓reduceIte]
        have hsub : P * k + r - s - 2 = (P - 1) + (k - 1) * P := by
          have hpk : P * k = P + (k - 1) * P := by
            rw [Nat.mul_comm (k - 1) P, show P + P * (k - 1) = P * (1 + (k - 1)) by
              rw [Nat.mul_add, Nat.mul_one]]
            congr 1; omega
          omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show P - 1 < P by omega)]
    rw [hb1, hb2]

private theorem diagRun_block_step (c x : Nat → Bool) (P Q J r : Nat)
    (hP : 2 ≤ P)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (hd : ∀ t i, orbF c x t (i + P) = orbF c x t i)
    (k m : Nat) (hm : m + 1 < k) :
    diagRun c x (P * k + r) J (r + P * (m + 1)) =
      (crystalDiagBlock c x P Q J ((r + P * m) % Q)
        (diagRun c x (P * k + r) J (r + P * m))).2 := by
  have ht_mod : ∀ t i, orbF c x t i = orbF c x (t % Q) i := fun t i =>
    periodic_mod (f := fun u => orbF c x u i) (fun u => ht u i) t
  have hd_mod : ∀ t i, orbF c x t i = orbF c x t (i % P) := fun t i =>
    periodic_mod (f := fun j => orbF c x t j) (fun j => hd t j) i
  have haux : ∀ s, s ≤ P →
      diagRun c x (P * k + r) J (r + P * m + s) =
        crystalDiagBlockAux c x P Q J ((r + P * m) % Q) s
          (diagRun c x (P * k + r) J (r + P * m)) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [Nat.add_zero, crystalDiagBlockAux]
      exact (Nat.mod_eq_of_lt (diagRunFrom_lt c x (P * k + r) J 0 (r + P * m))).symm
    | succ s ih =>
      intro hs
      rw [show r + P * m + (s + 1) = (r + P * m + s) + 1 by omega]
      simp only [diagRun, diagRunFrom, crystalDiagBlockAux]
      change diagStep J (diagRun c x (P * k + r) J (r + P * m + s)) _ _ = _
      rw [ih (by omega)]
      have hge2 : 2 ≤ P * k + r - (r + P * m + s) := by
        have hkm : m + 2 ≤ k := hm
        have hmul : P * (m + 2) ≤ P * k := Nat.mul_le_mul_left P hkm
        rw [Nat.mul_add] at hmul
        omega
      simp only [hge2, ↓reduceIte]
      have ht_eq : (r + P * m + s) % Q = ((r + P * m) % Q + s) % Q := by
        have h1 : ((r + P * m) % Q + s) % Q = ((r + P * m) % Q % Q + s % Q) % Q := Nat.add_mod _ _ _
        rw [Nat.mod_mod] at h1
        rw [Nat.add_mod, h1]
      have hb1 : orbF c x (r + P * m + s) (P * k + r - (r + P * m + s) - 1) =
          orbF c x (((r + P * m) % Q + s) % Q) (P - 1 - s) := by
        rw [ht_mod (r + P * m + s), ht_eq, hd_mod (((r + P * m) % Q + s) % Q)]
        have hsub : P * k + r - (r + P * m + s) - 1 = (P - 1 - s) + (k - m - 1) * P := by
          have hpk : P * k = P * m + P + (k - m - 1) * P := by
            rw [Nat.mul_comm (k - m - 1) P,
              show P * m + P + P * (k - m - 1) = P * (m + 1 + (k - m - 1)) by
                rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]]
            congr 1; omega
          omega
        rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show P - 1 - s < P by omega)]
      have hb2 : orbF c x (r + P * m + s) (P * k + r - (r + P * m + s) - 2) =
          if s + 1 < P then orbF c x (((r + P * m) % Q + s) % Q) (P - 2 - s)
          else orbF c x (((r + P * m) % Q + s) % Q) (P - 1) := by
        rw [ht_mod (r + P * m + s), ht_eq, hd_mod (((r + P * m) % Q + s) % Q)]
        by_cases hs1 : s + 1 < P
        · simp only [hs1, ↓reduceIte]
          have hsub : P * k + r - (r + P * m + s) - 2 = (P - 2 - s) + (k - m - 1) * P := by
            have hpk : P * k = P * m + P + (k - m - 1) * P := by
              rw [Nat.mul_comm (k - m - 1) P,
                show P * m + P + P * (k - m - 1) = P * (m + 1 + (k - m - 1)) by
                  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]]
              congr 1; omega
            omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show P - 2 - s < P by omega)]
        · simp only [hs1, ↓reduceIte]
          have hsub : P * k + r - (r + P * m + s) - 2 = (P - 1) + (k - m - 2) * P := by
            have hpk : P * k = P * m + P + P + (k - m - 2) * P := by
              rw [Nat.mul_comm (k - m - 2) P,
                show P * m + P + P + P * (k - m - 2) = P * (m + 1 + 1 + (k - m - 2)) by
                  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]]
              congr 1; omega
            omega
          rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show P - 1 < P by omega)]
      rw [hb1, hb2]
      rfl
  rw [Nat.mul_succ, ← Nat.add_assoc]
  exact haux P (Nat.le_refl _)

private theorem diagRun_eq_iter (c x : Nat → Bool) (P Q J r : Nat)
    (hP : 2 ≤ P) (hr : r < P)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (hd : ∀ t i, orbF c x t (i + P) = orbF c x t i)
    (k : Nat) (hk : 1 ≤ k) :
    ∀ m, m < k →
      ((r + P * m) % Q, diagRun c x (P * k + r) J (r + P * m)) =
        crystalDiagIter c x P Q J m (r % Q, diagInit c x P Q J r) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.mul_zero, Nat.add_zero, crystalDiagIter]
    congr 1
    exact diagRun_init_eq c x P Q J r hP hr ht hd k hk r (Nat.le_refl r)
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    have hstep := diagRun_block_step c x P Q J r hP ht hd k m hm
    have hphase : (r + P * (m + 1)) % Q = ((r + P * m) % Q + P) % Q := by
      rw [Nat.mul_succ, ← Nat.add_assoc]
      have h1 : ((r + P * m) % Q + P) % Q = ((r + P * m) % Q % Q + P % Q) % Q := Nat.add_mod _ _ _
      rw [Nat.mod_mod] at h1
      rw [Nat.add_mod, h1]
    show ((r + P * (m + 1)) % Q, diagRun c x (P * k + r) J (r + P * (m + 1))) =
      crystalDiagStep c x P Q J (crystalDiagIter c x P Q J m (r % Q, diagInit c x P Q J r))
    rw [← ih']
    unfold crystalDiagStep crystalDiagBlock
    rw [hphase, hstep]
    rfl

private def crystalFinalBlockAux (c x : Nat → Bool) (P Q J : Nat) (phase : Nat) : Nat → Nat → Nat
  | 0, w => w % 2 ^ J
  | s + 1, w =>
    let t := (phase + s) % Q
    let b1 := orbF c x t (P - 1 - s)
    let b2 := if s + 1 < P then orbF c x t (P - 2 - s) else c t
    diagStep J (crystalFinalBlockAux c x P Q J phase s w) b1 b2

private theorem diagRun_final_eq (c x : Nat → Bool) (P Q J r : Nat)
    (hc : ∀ t, c (t + Q) = c t)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (k : Nat) (hk : 1 ≤ k) :
    diagRun c x (P * k + r) J (P * k + r) =
      crystalFinalBlockAux c x P Q J ((r + P * (k - 1)) % Q) P
        (diagRun c x (P * k + r) J (r + P * (k - 1))) := by
  have hc_mod : ∀ t, c t = c (t % Q) := fun t => periodic_mod hc t
  have ht_mod : ∀ t i, orbF c x t i = orbF c x (t % Q) i := fun t i =>
    periodic_mod (f := fun u => orbF c x u i) (fun u => ht u i) t
  have hN : P * k + r = r + P * (k - 1) + P := by
    have hpk : P * k = P * (k - 1) + P := by
      rw [← Nat.mul_succ, show (k - 1).succ = k by omega]
    omega
  have haux : ∀ s, s ≤ P →
      diagRun c x (P * k + r) J (r + P * (k - 1) + s) =
        crystalFinalBlockAux c x P Q J ((r + P * (k - 1)) % Q) s
          (diagRun c x (P * k + r) J (r + P * (k - 1))) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [Nat.add_zero, crystalFinalBlockAux]
      exact (Nat.mod_eq_of_lt (diagRunFrom_lt c x (P * k + r) J 0 (r + P * (k - 1)))).symm
    | succ s ih =>
      intro hs
      rw [show r + P * (k - 1) + (s + 1) = (r + P * (k - 1) + s) + 1 by omega]
      simp only [diagRun, diagRunFrom, crystalFinalBlockAux]
      change diagStep J (diagRun c x (P * k + r) J (r + P * (k - 1) + s)) _ _ = _
      rw [ih (by omega)]
      have ht_eq : (r + P * (k - 1) + s) % Q = ((r + P * (k - 1)) % Q + s) % Q := by
        have h1 : ((r + P * (k - 1)) % Q + s) % Q =
            ((r + P * (k - 1)) % Q % Q + s % Q) % Q := Nat.add_mod _ _ _
        rw [Nat.mod_mod] at h1
        rw [Nat.add_mod, h1]
      have hsub1 : P * k + r - (r + P * (k - 1) + s) - 1 = P - 1 - s := by omega
      have hb1 : orbF c x (r + P * (k - 1) + s) (P * k + r - (r + P * (k - 1) + s) - 1) =
          orbF c x (((r + P * (k - 1)) % Q + s) % Q) (P - 1 - s) := by
        rw [hsub1, ht_mod (r + P * (k - 1) + s), ht_eq]
      have hcond : (2 ≤ P * k + r - (r + P * (k - 1) + s)) ↔ (s + 1 < P) := by omega
      have hb2 : (if 2 ≤ P * k + r - (r + P * (k - 1) + s)
            then orbF c x (r + P * (k - 1) + s) (P * k + r - (r + P * (k - 1) + s) - 2)
            else c (r + P * (k - 1) + s)) =
          if s + 1 < P then orbF c x (((r + P * (k - 1)) % Q + s) % Q) (P - 2 - s)
          else c (((r + P * (k - 1)) % Q + s) % Q) := by
        by_cases hs1 : s + 1 < P
        · have h2 : 2 ≤ P * k + r - (r + P * (k - 1) + s) := hcond.mpr hs1
          simp only [h2, hs1, ↓reduceIte]
          have hsub2 : P * k + r - (r + P * (k - 1) + s) - 2 = P - 2 - s := by omega
          rw [hsub2, ht_mod (r + P * (k - 1) + s), ht_eq]
        · have h2 : ¬ (2 ≤ P * k + r - (r + P * (k - 1) + s)) := fun h => hs1 (hcond.mp h)
          simp only [h2, hs1, ↓reduceIte]
          rw [hc_mod (r + P * (k - 1) + s), ht_eq]
      rw [hb1, hb2]
      rfl
  simpa only [← hN] using haux P (Nat.le_refl P)

private theorem gvalid_succ_iff (c : Nat → Bool) (X H : Nat) (hH : 2 ≤ H) :
    GValid c X (H + 1) ↔
      GValid c X H ∧
      stepKickOK (c (H - 1)) (c H) (kick c X (H - 2)) (kick c X (H - 1)) (kick c X H) = true := by
  constructor
  · intro hv
    refine ⟨gvalid_anti hv (by omega), ?_⟩
    have h0 := (hv H (by omega)).1
    have h1 := (hv (H - 1) (by omega)).2.1
    have h2 := (hv (H - 2) (by omega)).2.2
    rw [show H - 1 + 1 = H by omega] at h1
    rw [show H - 2 + 1 = H - 1 by omega, show H - 2 + 2 = H by omega] at h2
    unfold stepKickOK
    cases hk0 : kick c X H <;> cases hc0 : c H <;> cases hk1 : kick c X (H - 1) <;>
      cases hk2 : kick c X (H - 2) <;> cases hc1 : c (H - 1) <;> simp_all
  · rintro ⟨hv, hok⟩ t ht
    by_cases hlt : t < H
    · obtain ⟨k1, k2, k3⟩ := hv t hlt
      refine ⟨k1, fun hd hc1 hlt1 => ?_, fun hd hc1 hlt2 => ?_⟩
      · by_cases h1 : t + 1 < H
        · exact k2 hd hc1 h1
        · have heq : t = H - 1 := by omega
          subst heq
          rw [show H - 1 + 1 = H by omega] at hc1 ⊢
          unfold stepKickOK at hok
          cases hk0 : kick c X H <;> simp_all
      · by_cases h2 : t + 2 < H
        · exact k3 hd hc1 h2
        · have heq : t = H - 2 := by omega
          subst heq
          rw [show H - 2 + 1 = H - 1 by omega] at hc1
          rw [show H - 2 + 2 = H by omega]
          unfold stepKickOK at hok
          cases hk0 : kick c X H <;> simp_all
    · have heq : t = H := by omega
      subst heq
      refine ⟨fun hd => ?_, fun _ _ h => by omega, fun _ _ h => by omega⟩
      unfold stepKickOK at hok
      cases hc0 : c t <;> simp_all

private theorem gvalid_iff_of_same_diagState (c x : Nat → Bool) (P Q J r : Nat)
    (hP : 2 ≤ P) (hr : r < P)
    (hc : ∀ t, c (t + Q) = c t)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (hd : ∀ t i, orbF c x t (i + P) = orbF c x t i)
    (hEt : Eternal c x)
    (k₁ k₂ : Nat) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hstate : crystalDiagIter c x P Q J (k₁ - 1) (r % Q, diagInit c x P Q J r) =
              crystalDiagIter c x P Q J (k₂ - 1) (r % Q, diagInit c x P Q J r)) :
    ∀ e, e ≤ J →
      (GValid c (trunc x (P * k₁ + r)) (P * k₁ + r + e) ↔
        GValid c (trunc x (P * k₂ + r)) (P * k₂ + r + e)) := by
  have hc_mod : ∀ t, c t = c (t % Q) := fun t => periodic_mod hc t
  have ht_mod : ∀ t i, orbF c x t i = orbF c x (t % Q) i := fun t i =>
    periodic_mod (f := fun u => orbF c x u i) (fun u => ht u i) t
  have hs1 := diagRun_eq_iter c x P Q J r hP hr ht hd k₁ hk₁ (k₁ - 1) (by omega)
  have hs2 := diagRun_eq_iter c x P Q J r hP hr ht hd k₂ hk₂ (k₂ - 1) (by omega)
  have hpair : ((r + P * (k₁ - 1)) % Q, diagRun c x (P * k₁ + r) J (r + P * (k₁ - 1))) =
      ((r + P * (k₂ - 1)) % Q, diagRun c x (P * k₂ + r) J (r + P * (k₂ - 1))) :=
    hs1.trans (hstate.trans hs2.symm)
  have hphase : (r + P * (k₁ - 1)) % Q = (r + P * (k₂ - 1)) % Q := congrArg Prod.fst hpair
  have hword : diagRun c x (P * k₁ + r) J (r + P * (k₁ - 1)) =
      diagRun c x (P * k₂ + r) J (r + P * (k₂ - 1)) := congrArg Prod.snd hpair
  let N₁ := P * k₁ + r
  let N₂ := P * k₂ + r
  have hN₁ : N₁ = r + P * (k₁ - 1) + P := by
    have : P * k₁ = P * (k₁ - 1) + P := by rw [← Nat.mul_succ, show (k₁ - 1).succ = k₁ by omega]
    omega
  have hN₂ : N₂ = r + P * (k₂ - 1) + P := by
    have : P * k₂ = P * (k₂ - 1) + P := by rw [← Nat.mul_succ, show (k₂ - 1).succ = k₂ by omega]
    omega
  have hN₁_ge2 : 2 ≤ N₁ := by omega
  have hN₂_ge2 : 2 ≤ N₂ := by omega
  have hmod_shift : ∀ d, (r + P * (k₁ - 1) + d) % Q = (r + P * (k₂ - 1) + d) % Q := by
    intro d
    rw [Nat.add_mod, hphase, ← Nat.add_mod]
  have hc_shift : ∀ d, c (r + P * (k₁ - 1) + d) = c (r + P * (k₂ - 1) + d) := by
    intro d
    rw [hc_mod, hmod_shift d, ← hc_mod]
  have hkF_shift : ∀ d, kickF c x (r + P * (k₁ - 1) + d) = kickF c x (r + P * (k₂ - 1) + d) := by
    intro d
    unfold kickF
    rw [ht_mod, hmod_shift d, ← ht_mod, hc_shift d,
      show r + P * (k₁ - 1) + d + 1 = r + P * (k₁ - 1) + (d + 1) by omega,
      show r + P * (k₂ - 1) + d + 1 = r + P * (k₂ - 1) + (d + 1) by omega,
      hc_shift (d + 1)]
  have hrem : orb c (trunc x N₁) N₁ % 2 ^ J = orb c (trunc x N₂) N₂ % 2 ^ J := by
    have h1 := orb_mod_two_pow_of_init c x (trunc x N₁) N₁ J 0
      (fun i hi => testBit_trunc x N₁ i hi)
      (fun j _ => by
        rw [Nat.zero_testBit]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (trunc_lt x N₁) (Nat.pow_le_pow_right (by decide) (by omega))))
    have h2 := orb_mod_two_pow_of_init c x (trunc x N₂) N₂ J 0
      (fun i hi => testBit_trunc x N₂ i hi)
      (fun j _ => by
        rw [Nat.zero_testBit]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (trunc_lt x N₂) (Nat.pow_le_pow_right (by decide) (by omega))))
    rw [h1, h2]
    change diagRun c x N₁ J N₁ = diagRun c x N₂ J N₂
    rw [diagRun_final_eq c x P Q J r hc ht k₁ hk₁, diagRun_final_eq c x P Q J r hc ht k₂ hk₂,
      hphase, hword]
  have hbits : ∀ i, i < J → (orb c (trunc x N₁) N₁).testBit i = (orb c (trunc x N₂) N₂).testBit i := by
    intro i hi
    have htb := congrArg (fun n => n.testBit i) hrem
    simpa [Nat.testBit_mod_two_pow, hi] using htb
  have hcfun : (fun u => c (N₁ + u)) = (fun u => c (N₂ + u)) := by
    funext u
    rw [show N₁ + u = r + P * (k₁ - 1) + (P + u) by omega,
        show N₂ + u = r + P * (k₂ - 1) + (P + u) by omega]
    exact hc_shift (P + u)
  have hkick_post : ∀ s, s < J → kick c (trunc x N₁) (N₁ + s) = kick c (trunc x N₂) (N₂ + s) := by
    intro s hs
    unfold kick tr
    rw [orb_shift c (trunc x N₁) N₁ s, orb_shift c (trunc x N₂) N₂ s, hcfun]
    rw [orb_mod_two_pow_step (fun u => c (N₂ + u)) (orb c (trunc x N₁) N₁) (orb c (trunc x N₂) N₂)
      J hbits s 0 (by omega)]
    have hc0 : c (N₁ + s) = c (N₂ + s) := congrFun hcfun s
    have hc1 : c (N₁ + s + 1) = c (N₂ + s + 1) := by
      rw [show N₁ + s + 1 = N₁ + (s + 1) by omega, show N₂ + s + 1 = N₂ + (s + 1) by omega]
      exact congrFun hcfun (s + 1)
    rw [hc0, hc1]
  have hkick_m1 : kick c (trunc x N₁) (N₁ - 1) = kick c (trunc x N₂) (N₂ - 1) := by
    rw [kick_trunc_eq_kickF c x N₁ (N₁ - 1) (by omega),
        kick_trunc_eq_kickF c x N₂ (N₂ - 1) (by omega),
        show N₁ - 1 = r + P * (k₁ - 1) + (P - 1) by omega,
        show N₂ - 1 = r + P * (k₂ - 1) + (P - 1) by omega]
    exact hkF_shift (P - 1)
  have hkick_m2 : kick c (trunc x N₁) (N₁ - 2) = kick c (trunc x N₂) (N₂ - 2) := by
    rw [kick_trunc_eq_kickF c x N₁ (N₁ - 2) (by omega),
        kick_trunc_eq_kickF c x N₂ (N₂ - 2) (by omega),
        show N₁ - 2 = r + P * (k₁ - 1) + (P - 2) by omega,
        show N₂ - 2 = r + P * (k₂ - 1) + (P - 2) by omega]
    exact hkF_shift (P - 2)
  have hc_m1 : c (N₁ - 1) = c (N₂ - 1) := by
    rw [show N₁ - 1 = r + P * (k₁ - 1) + (P - 1) by omega,
        show N₂ - 1 = r + P * (k₂ - 1) + (P - 1) by omega]
    exact hc_shift (P - 1)
  intro e
  induction e with
  | zero =>
    intro _
    simp only [Nat.add_zero]
    exact ⟨fun _ => gvalid_trunc_self hEt N₂, fun _ => gvalid_trunc_self hEt N₁⟩
  | succ e ih =>
    intro he
    have ih' := ih (by omega)
    rw [show P * k₁ + r + (e + 1) = (N₁ + e) + 1 by omega,
        show P * k₂ + r + (e + 1) = (N₂ + e) + 1 by omega]
    rw [gvalid_succ_iff c (trunc x N₁) (N₁ + e) (by omega),
        gvalid_succ_iff c (trunc x N₂) (N₂ + e) (by omega)]
    have hc_prev : c (N₁ + e - 1) = c (N₂ + e - 1) := by
      cases e with
      | zero => simpa using hc_m1
      | succ e' =>
        rw [show N₁ + (e' + 1) - 1 = N₁ + e' by omega,
            show N₂ + (e' + 1) - 1 = N₂ + e' by omega]
        exact congrFun hcfun e'
    have hc_cur : c (N₁ + e) = c (N₂ + e) := congrFun hcfun e
    have hk_cur : kick c (trunc x N₁) (N₁ + e) = kick c (trunc x N₂) (N₂ + e) :=
      hkick_post e (by omega)
    have hk_prev1 : kick c (trunc x N₁) (N₁ + e - 1) = kick c (trunc x N₂) (N₂ + e - 1) := by
      cases e with
      | zero => simpa using hkick_m1
      | succ e' =>
        rw [show N₁ + (e' + 1) - 1 = N₁ + e' by omega,
            show N₂ + (e' + 1) - 1 = N₂ + e' by omega]
        exact hkick_post e' (by omega)
    have hk_prev2 : kick c (trunc x N₁) (N₁ + e - 2) = kick c (trunc x N₂) (N₂ + e - 2) := by
      cases e with
      | zero => simpa using hkick_m2
      | succ e' =>
        cases e' with
        | zero =>
          rw [show N₁ + 1 - 2 = N₁ - 1 by omega, show N₂ + 1 - 2 = N₂ - 1 by omega]
          exact hkick_m1
        | succ e'' =>
          rw [show N₁ + (e'' + 2) - 2 = N₁ + e'' by omega,
              show N₂ + (e'' + 2) - 2 = N₂ + e'' by omega]
          exact hkick_post e'' (by omega)
    rw [hc_prev, hc_cur, hk_cur, hk_prev1, hk_prev2]
    exact ⟨fun ⟨h1, h2⟩ => ⟨ih'.mp h1, h2⟩, fun ⟨h1, h2⟩ => ⟨ih'.mpr h1, h2⟩⟩

/-- Post-cutoff `GValid` eventual periodicity for every eternal space-time periodic crystal
`(c, x, P, Q)`: for every residue `r < P` and post-cutoff window `J`, there exist `pre` and `per`
with `1 ≤ per` and `pre + per ≤ Q * 2 ^ J` such that for all `k ≥ pre + 1` and all `e ≤ J`,
`GValid` at excess `e` past cutoff `P * k + r` repeats with block period `per`. -/
theorem crystal_trunc_gvalid_eventuallyPeriodic (c x : Nat → Bool) (P Q J r : Nat)
    (hP : 2 ≤ P) (hQ : 0 < Q) (hr : r < P)
    (hc : ∀ t, c (t + Q) = c t)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (hd : ∀ t i, orbF c x t (i + P) = orbF c x t i)
    (hEt : Eternal c x) :
    ∃ pre per, 1 ≤ per ∧ pre + per ≤ Q * 2 ^ J ∧
      ∀ k, pre + 1 ≤ k → ∀ e, e ≤ J →
        (GValid c (trunc x (P * (k + per) + r)) (P * (k + per) + r + e) ↔
          GValid c (trunc x (P * k + r)) (P * k + r + e)) := by
  obtain ⟨pre, per, hper, hsum, hiter⟩ :=
    crystal_diagBlock_iter_periodic c x P Q J hQ (r % Q) (diagInit c x P Q J r)
      (Nat.mod_lt r hQ) (diagInit_lt c x P Q J r)
  refine ⟨pre, per, hper, hsum, ?_⟩
  intro k hk e he
  have hst := hiter (k - 1) (by omega)
  rw [show k - 1 + per = k + per - 1 by omega] at hst
  exact gvalid_iff_of_same_diagState c x P Q J r hP hr hc ht hd hEt
    (k + per) k (by omega) (by omega) hst e he

/-! ## Section 3: Finite reflection principle and universal shifted-periodic survival horizon -/

/-- One-step Boolean check for the kick rules at time `t` within horizon `H`. -/
def gvalidStepAt (c : Nat → Bool) (X H t : Nat) : Bool :=
  let k := kick c X t
  (!k || !c t) &&
  (!k || c (t + 1) || !(decide (t + 1 < H)) || kick c X (t + 1)) &&
  (!k || !c (t + 1) || !(decide (t + 2 < H)) || !kick c X (t + 2))

private theorem gvalidStepAt_eq_true_iff (c : Nat → Bool) (X H t : Nat) :
    gvalidStepAt c X H t = true ↔
      (kick c X t = true → c t = false) ∧
      (kick c X t = true → c (t + 1) = false → t + 1 < H → kick c X (t + 1) = true) ∧
      (kick c X t = true → c (t + 1) = true → t + 2 < H → kick c X (t + 2) = false) := by
  unfold gvalidStepAt
  cases kick c X t <;> cases c t <;> cases c (t + 1) <;>
    cases kick c X (t + 1) <;> cases kick c X (t + 2) <;>
    by_cases h1 : t + 1 < H <;> by_cases h2 : t + 2 < H <;> simp_all

/-- Prefix conjunction helper for `gvalidBool`. -/
def gvalidBoolAux (c : Nat → Bool) (X H : Nat) : Nat → Bool
  | 0 => true
  | m + 1 => gvalidBoolAux c X H m && gvalidStepAt c X H m

private theorem gvalidBoolAux_eq_true_iff (c : Nat → Bool) (X H : Nat) :
    ∀ m, gvalidBoolAux c X H m = true ↔ ∀ t, t < m → gvalidStepAt c X H t = true
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | m + 1 => by
    simp only [gvalidBoolAux, Bool.and_eq_true, gvalidBoolAux_eq_true_iff c X H m]
    constructor
    · rintro ⟨hall, hm⟩ t ht
      by_cases hlt : t < m
      · exact hall t hlt
      · have : t = m := by omega
        subst this
        exact hm
    · intro h
      exact ⟨fun t ht => h t (by omega), h m (Nat.lt_succ_self m)⟩

/-- Computable Boolean decision procedure for `GValid c X H`. -/
def gvalidBool (c : Nat → Bool) (X H : Nat) : Bool :=
  gvalidBoolAux c X H H

/-- Soundness and completeness of `gvalidBool`. -/
theorem gvalidBool_eq_true_iff (c : Nat → Bool) (X H : Nat) :
    gvalidBool c X H = true ↔ GValid c X H := by
  unfold gvalidBool GValid
  rw [gvalidBoolAux_eq_true_iff]
  constructor
  · intro h t ht
    exact (gvalidStepAt_eq_true_iff c X H t).mp (h t ht)
  · intro h t ht
    exact (gvalidStepAt_eq_true_iff c X H t).mpr (h t ht)

private theorem periodic_prop_reduce (P : Nat → Prop) (pre per : Nat)
    (hper : 1 ≤ per)
    (hstep : ∀ k, pre + 1 ≤ k → (P (k + per) ↔ P k)) :
    ∀ k, 1 ≤ k → ∃ k', 1 ≤ k' ∧ k' ≤ pre + per ∧ (P k ↔ P k') := by
  have hmul : ∀ q k, pre + 1 ≤ k → (P (k + per * q) ↔ P k) := by
    intro q
    induction q with
    | zero => intro k _; simp
    | succ q ih =>
      intro k hk
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hstep (k + per * q) (by omega)).trans (ih k hk)
  intro k hk
  by_cases hle : k ≤ pre + per
  · exact ⟨k, hk, hle, Iff.rfl⟩
  · let d := k - (pre + 1)
    let k' := (pre + 1) + d % per
    have hk'1 : 1 ≤ k' := by omega
    have hk'2 : k' ≤ pre + per := by
      have hrem : d % per < per := Nat.mod_lt d hper
      omega
    have hk_eq : k = k' + per * (d / per) := by
      have hdiv := Nat.mod_add_div d per
      have hsub : k = (pre + 1) + d := by omega
      omega
    refine ⟨k', hk'1, hk'2, ?_⟩
    rw [hk_eq]
    exact hmul (d / per) k' (by omega)

/-- Finite reflection principle for eternal periodic crystals: at excess `e`, both universal
non-survival and universal survival across all blocks `k ≥ 1` are decided by the first
`Q * 2 ^ e` blocks alone. -/
theorem crystal_trunc_excess_bound_iff_prefix_eternal (c x : Nat → Bool) (P Q r e : Nat)
    (hP : 2 ≤ P) (hQ : 0 < Q) (hr : r < P)
    (hc : ∀ t, c (t + Q) = c t)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (hd : ∀ t i, orbF c x t (i + P) = orbF c x t i)
    (hEt : Eternal c x) :
    ((∀ k, 1 ≤ k → ¬ GValid c (trunc x (P * k + r)) (P * k + r + e)) ↔
      (∀ k, 1 ≤ k → k ≤ Q * 2 ^ e → ¬ GValid c (trunc x (P * k + r)) (P * k + r + e))) ∧
    ((∀ k, 1 ≤ k → GValid c (trunc x (P * k + r)) (P * k + r + e)) ↔
      (∀ k, 1 ≤ k → k ≤ Q * 2 ^ e → GValid c (trunc x (P * k + r)) (P * k + r + e))) := by
  obtain ⟨pre, per, hper, hsum, hiff⟩ :=
    crystal_trunc_gvalid_eventuallyPeriodic c x P Q e r hP hQ hr hc ht hd hEt
  have hred := periodic_prop_reduce
    (fun k => GValid c (trunc x (P * k + r)) (P * k + r + e))
    pre per hper (fun k hk => hiff k hk e (Nat.le_refl e))
  constructor
  · constructor
    · intro h k hk _; exact h k hk
    · intro h k hk
      obtain ⟨k', hk'1, hk'2, heq⟩ := hred k hk
      exact fun hv => h k' hk'1 (by omega) (heq.mp hv)
  · constructor
    · intro h k hk _; exact h k hk
    · intro h k hk
      obtain ⟨k', hk'1, hk'2, heq⟩ := hred k hk
      exact heq.mpr (h k' hk'1 (by omega))

private def krulesBool (c x : Nat → Bool) (t : Nat) : Bool :=
  let k := kickF c x t
  (!k || !c t) &&
  (!k || c (t + 1) || kickF c x (t + 1)) &&
  (!k || !c (t + 1) || !kickF c x (t + 2))

private theorem krulesBool_eq_true_iff (c x : Nat → Bool) (t : Nat) :
    krulesBool c x t = true ↔ KRules c x t := by
  unfold krulesBool KRules
  cases kickF c x t <;> cases c t <;> cases c (t + 1) <;>
    cases kickF c x (t + 1) <;> cases kickF c x (t + 2) <;> simp

private theorem exists_krules_false_or_all (c x : Nat → Bool) :
    ∀ m, (∀ t, t < m → KRules c x t) ∨ (∃ t, t < m ∧ ¬ KRules c x t)
  | 0 => Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
  | m + 1 =>
    match exists_krules_false_or_all c x m with
    | Or.inr ⟨t, ht, hnot⟩ => Or.inr ⟨t, by omega, hnot⟩
    | Or.inl hall =>
      if h : krulesBool c x m = true then
        Or.inl (fun t ht => by
          by_cases hlt : t < m
          · exact hall t hlt
          · have htm : t = m := by omega
            rw [htm]
            exact (krulesBool_eq_true_iff c x m).mp h)
      else
        Or.inr ⟨m, Nat.lt_succ_self m, fun hk => h ((krulesBool_eq_true_iff c x m).mpr hk)⟩

private theorem eternal_or_witness_of_periodic (c x : Nat → Bool) (Q : Nat) (hQ : 0 < Q)
    (hc : ∀ t, c (t + Q) = c t)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i) :
    Eternal c x ∨ (∃ t₀, t₀ < Q ∧ ¬ KRules c x t₀) := by
  rcases exists_krules_false_or_all c x Q with hall | hwit
  · left
    have hc_mod : ∀ t, c t = c (t % Q) := fun t => periodic_mod hc t
    have ht_mod : ∀ t i, orbF c x t i = orbF c x (t % Q) i := fun t i =>
      periodic_mod (f := fun u => orbF c x u i) (fun u => ht u i) t
    have hadd_mod : ∀ t d, (t + d) % Q = (t % Q + d) % Q := by
      intro t d
      have h1 : (t % Q + d) % Q = (t % Q % Q + d % Q) % Q := Nat.add_mod _ _ _
      rw [Nat.mod_mod] at h1
      rw [Nat.add_mod, h1]
    have hkF_mod : ∀ t, kickF c x t = kickF c x (t % Q) := by
      intro t
      unfold kickF
      rw [ht_mod t 0, hc_mod t, hc_mod (t + 1), hadd_mod t 1, ← hc_mod (t % Q + 1)]
    intro t
    have hr := hall (t % Q) (Nat.mod_lt t hQ)
    have hc0 : c t = c (t % Q) := hc_mod t
    have hc1 : c (t + 1) = c (t % Q + 1) := by rw [hc_mod (t + 1), hadd_mod t 1, ← hc_mod]
    have hk0 : kickF c x t = kickF c x (t % Q) := hkF_mod t
    have hk1 : kickF c x (t + 1) = kickF c x (t % Q + 1) := by
      rw [hkF_mod (t + 1), hadd_mod t 1, ← hkF_mod]
    have hk2 : kickF c x (t + 2) = kickF c x (t % Q + 2) := by
      rw [hkF_mod (t + 2), hadd_mod t 2, ← hkF_mod]
    unfold KRules at hr ⊢
    rw [hk0, hk1, hk2, hc0, hc1]
    exact hr
  · exact Or.inr hwit

private theorem not_gvalid_of_not_krules (c x : Nat → Bool) (N H t₀ : Nat)
    (htN : t₀ + 2 < N) (hNH : N ≤ H) (hnot : ¬ KRules c x t₀) :
    ¬ GValid c (trunc x N) H := by
  intro hv
  obtain ⟨k1, k2, k3⟩ := hv t₀ (by omega)
  have hk0 := kick_trunc_eq_kickF c x N t₀ (by omega)
  have hk1 := kick_trunc_eq_kickF c x N (t₀ + 1) (by omega)
  have hk2 := kick_trunc_eq_kickF c x N (t₀ + 2) (by omega)
  apply hnot
  refine ⟨fun hd => k1 (by rw [hk0]; exact hd),
    fun hd hc1 => by rw [← hk1]; exact k2 (by rw [hk0]; exact hd) hc1 (by omega),
    fun hd hc1 => by rw [← hk2]; exact k3 (by rw [hk0]; exact hd) hc1 (by omega)⟩

/-- Finite reflection principle for all space-time periodic crystals `(c, x, P, Q)` (without
assuming `Eternal c x`): for every residue `r < P` and excess `e`, both universal non-survival
and universal survival across all blocks `k ≥ 1` are equivalent to checking only the finite
prefix `1 ≤ k ≤ Q * 2 ^ e + 1`. -/
theorem crystal_trunc_excess_bound_iff_prefix (c x : Nat → Bool) (P Q r e : Nat)
    (hP : 2 ≤ P) (hQ : 0 < Q) (hr : r < P)
    (hc : ∀ t, c (t + Q) = c t)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (hd : ∀ t i, orbF c x t (i + P) = orbF c x t i) :
    ((∀ k, 1 ≤ k → ¬ GValid c (trunc x (P * k + r)) (P * k + r + e)) ↔
      (∀ k, 1 ≤ k → k ≤ Q * 2 ^ e + 1 → ¬ GValid c (trunc x (P * k + r)) (P * k + r + e))) ∧
    ((∀ k, 1 ≤ k → GValid c (trunc x (P * k + r)) (P * k + r + e)) ↔
      (∀ k, 1 ≤ k → k ≤ Q * 2 ^ e + 1 → GValid c (trunc x (P * k + r)) (P * k + r + e))) := by
  rcases eternal_or_witness_of_periodic c x Q hQ hc ht with hEt | ⟨t₀, ht₀, hnot⟩
  · have h := crystal_trunc_excess_bound_iff_prefix_eternal c x P Q r e hP hQ hr hc ht hd hEt
    exact ⟨⟨fun hall k hk _ => hall k hk, fun hpre => h.1.mpr (fun k hk hle => hpre k hk (by omega))⟩,
           ⟨fun hall k hk _ => hall k hk, fun hpre => h.2.mpr (fun k hk hle => hpre k hk (by omega))⟩⟩
  · have hM_ge : Q ≤ Q * 2 ^ e := Nat.le_mul_of_pos_right Q (Nat.pow_pos (by decide))
    constructor
    · constructor
      · intro hall k hk _; exact hall k hk
      · intro hpre k hk
        by_cases hle : k ≤ Q * 2 ^ e + 1
        · exact hpre k hk hle
        · have hN : t₀ + 2 < P * k + r := by
            have hkQ : Q + 1 ≤ k := by omega
            have hmul : 2 * (Q + 1) ≤ P * k := Nat.mul_le_mul hP hkQ
            omega
          exact not_gvalid_of_not_krules c x (P * k + r) (P * k + r + e) t₀ hN (by omega) hnot
    · constructor
      · intro hall k hk _; exact hall k hk
      · intro hpre
        have hv := hpre (Q * 2 ^ e + 1) (by omega) (Nat.le_refl _)
        have hN : t₀ + 2 < P * (Q * 2 ^ e + 1) + r := by
          have hkQ : Q + 1 ≤ Q * 2 ^ e + 1 := by omega
          have hmul : 2 * (Q + 1) ≤ P * (Q * 2 ^ e + 1) := Nat.mul_le_mul hP hkQ
          omega
        exact absurd hv (not_gvalid_of_not_krules c x _ _ t₀ hN (by omega) hnot)

/-- Downward search helper for `crystalSurvival`: returns `max { H ≤ M | GValid c X H }`. -/
def maxGValidAux (c : Nat → Bool) (X : Nat) : Nat → Nat
  | 0 => 0
  | H + 1 => if gvalidBool c X (H + 1) then H + 1 else maxGValidAux c X H

private theorem maxGValidAux_le (c : Nat → Bool) (X : Nat) :
    ∀ M, maxGValidAux c X M ≤ M
  | 0 => Nat.le_refl 0
  | M + 1 => by
    unfold maxGValidAux
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (maxGValidAux_le c X M) (Nat.le_succ M)

private theorem gvalid_maxGValidAux (c : Nat → Bool) (X : Nat) :
    ∀ M, GValid c X (maxGValidAux c X M)
  | 0 => fun _ h => absurd h (Nat.not_lt_zero _)
  | M + 1 => by
    unfold maxGValidAux
    split
    · next h => exact (gvalidBool_eq_true_iff c X (M + 1)).mp h
    · exact gvalid_maxGValidAux c X M

private theorem maxGValidAux_maximal (c : Nat → Bool) (X : Nat) :
    ∀ M H, H ≤ M → GValid c X H → H ≤ maxGValidAux c X M
  | 0, H, hH, _ => by omega
  | M + 1, H, hH, hv => by
    unfold maxGValidAux
    split
    · exact hH
    · next hnot =>
      have hne : H ≠ M + 1 := by
        intro heq
        subst heq
        exact hnot ((gvalidBool_eq_true_iff c X (M + 1)).mpr hv)
      exact maxGValidAux_maximal c X M H (by omega) hv

private theorem not_gvalid_maxGValidAux_succ (c : Nat → Bool) (X M : Nat)
    (hfail : ¬ GValid c X M) :
    ¬ GValid c X (maxGValidAux c X M + 1) ∧ maxGValidAux c X M < M := by
  have hle := maxGValidAux_le c X M
  have hgv := gvalid_maxGValidAux c X M
  have hlt : maxGValidAux c X M < M := by
    by_cases heq : maxGValidAux c X M = M
    · rw [heq] at hgv; exact absurd hgv hfail
    · omega
  refine ⟨fun hsucc => ?_, hlt⟩
  have hmax := maxGValidAux_maximal c X M (maxGValidAux c X M + 1) (by omega) hsucc
  omega

/-- Exact computable survival horizon `max { H ≤ n + B | GValid c (trunc x n) H }` of the
`n`-bit truncation `trunc x n` capped at excess `B`. -/
def crystalSurvival (c x : Nat → Bool) (B n : Nat) : Nat :=
  maxGValidAux c (trunc x n) (n + B)

private theorem crystalSurvival_eq_of_exact (c x : Nat → Bool) (B n H : Nat)
    (hH : H ≤ n + B) (hv : GValid c (trunc x n) H) (hfail : ¬ GValid c (trunc x n) (H + 1)) :
    crystalSurvival c x B n = H := by
  unfold crystalSurvival
  have hge := maxGValidAux_maximal c (trunc x n) (n + B) H hH hv
  have hgv := gvalid_maxGValidAux c (trunc x n) (n + B)
  by_cases hgt : H < maxGValidAux c (trunc x n) (n + B)
  · exact absurd (gvalid_anti hgv (by omega)) hfail
  · omega

private theorem common_block_period (c x : Nat → Bool) (P Q B : Nat)
    (hP : 2 ≤ P) (hQ : 0 < Q)
    (hc : ∀ t, c (t + Q) = c t)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (hd : ∀ t i, orbF c x t (i + P) = orbF c x t i)
    (hEt : Eternal c x) :
    ∀ m, m ≤ P →
      ∃ K, 1 ≤ K ∧ K ≤ (Q * 2 ^ B) ^ m ∧
        ∀ r, r < m → ∀ k, Q * 2 ^ B ≤ k → ∀ e, e ≤ B →
          (GValid c (trunc x (P * (k + K) + r)) (P * (k + K) + r + e) ↔
            GValid c (trunc x (P * k + r)) (P * k + r + e)) := by
  let M := Q * 2 ^ B
  have hiter_mul : ∀ (PropF : Nat → Prop) (step start : Nat),
      (∀ k, start ≤ k → (PropF (k + step) ↔ PropF k)) →
      ∀ q k, start ≤ k → (PropF (k + step * q) ↔ PropF k) := by
    intro PropF step start hstep q
    induction q with
    | zero => intro k _; simp
    | succ q ih =>
      intro k hk
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (hstep (k + step * q) (by omega)).trans (ih k hk)
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨1, Nat.le_refl 1, Nat.le_refl 1, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨K, hK1, hK_le, hK_iff⟩ := ih (by omega)
    obtain ⟨pre, per, hper1, hsum, hper_iff⟩ :=
      crystal_trunc_gvalid_eventuallyPeriodic c x P Q B m hP hQ (by omega) hc ht hd hEt
    refine ⟨K * per, Nat.mul_pos hK1 hper1, ?_, ?_⟩
    · rw [Nat.pow_succ]
      exact Nat.mul_le_mul hK_le (by omega)
    · intro r hr k hk e he
      by_cases hlt : r < m
      · exact hiter_mul
          (fun j => GValid c (trunc x (P * j + r)) (P * j + r + e))
          K M (fun j hj => hK_iff r hlt j hj e he) per k hk
      · have heq : r = m := by omega
        subst heq
        rw [Nat.mul_comm K per]
        exact hiter_mul
          (fun j => GValid c (trunc x (P * j + r)) (P * j + r + e))
          per M (fun j hj => hper_iff j (by omega) e he) K k hk

/-- Universal truncation survival bounds and eventual shifted periodicity for eternal space-time
periodic crystals: if an eternal periodic crystal `(c, x, P, Q)` fails `GValid` at excess `B` on
`n < P` and across blocks `1 ≤ k ≤ Q * 2 ^ B` for every residue `r < P`, then
`crystalSurvival c x B n` is the exact maximum `GValid` horizon for every `n : Nat`, satisfies
`n ≤ crystalSurvival c x B n < n + B`, is eventually shifted-periodic from `P * (Q * 2 ^ B)` with
period `1 ≤ T ≤ P * (Q * 2 ^ B) ^ P`, and repeats every post-`P * (Q * 2 ^ B)` excess infinitely
often. -/
theorem crystal_survival_bounds_and_periodicity (c x : Nat → Bool) (P Q B : Nat)
    (hP : 2 ≤ P) (hQ : 0 < Q)
    (hc : ∀ t, c (t + Q) = c t)
    (ht : ∀ t i, orbF c x (t + Q) i = orbF c x t i)
    (hd : ∀ t i, orbF c x t (i + P) = orbF c x t i)
    (hEt : Eternal c x)
    (hSmall : ∀ n, n < P → ¬ GValid c (trunc x n) (n + B))
    (hBlocks : ∀ r, r < P → ∀ k, 1 ≤ k → k ≤ Q * 2 ^ B →
      ¬ GValid c (trunc x (P * k + r)) (P * k + r + B)) :
    (∀ n, GValid c (trunc x n) (crystalSurvival c x B n)) ∧
    (∀ n, ¬ GValid c (trunc x n) (crystalSurvival c x B n + 1)) ∧
    (∀ n, n ≤ crystalSurvival c x B n ∧ crystalSurvival c x B n < n + B) ∧
    (∃ T, 1 ≤ T ∧ T ≤ P * (Q * 2 ^ B) ^ P ∧
      ∀ n, P * (Q * 2 ^ B) ≤ n →
        crystalSurvival c x B (n + T) = crystalSurvival c x B n + T) ∧
    (∀ n₀, P * (Q * 2 ^ B) ≤ n₀ → ∀ m, ∃ n, m ≤ n ∧
      crystalSurvival c x B n - n = crystalSurvival c x B n₀ - n₀) := by
  have hfail_all : ∀ n, ¬ GValid c (trunc x n) (n + B) := by
    intro n
    by_cases hlt : n < P
    · exact hSmall n hlt
    · have hk : 1 ≤ n / P := Nat.div_pos (by omega) (by omega)
      have hr : n % P < P := Nat.mod_lt n (by omega)
      have hdecomp : P * (n / P) + n % P = n := Nat.div_add_mod n P
      have href := (crystal_trunc_excess_bound_iff_prefix_eternal c x P Q (n % P) B
        hP hQ hr hc ht hd hEt).1.mpr (hBlocks (n % P) hr)
      have hres := href (n / P) hk
      rwa [hdecomp] at hres
  have hgv : ∀ n, GValid c (trunc x n) (crystalSurvival c x B n) := fun n =>
    gvalid_maxGValidAux c (trunc x n) (n + B)
  have hnsucc : ∀ n, ¬ GValid c (trunc x n) (crystalSurvival c x B n + 1) := fun n =>
    (not_gvalid_maxGValidAux_succ c (trunc x n) (n + B) (hfail_all n)).1
  have hbounds : ∀ n, n ≤ crystalSurvival c x B n ∧ crystalSurvival c x B n < n + B := fun n =>
    ⟨maxGValidAux_maximal c (trunc x n) (n + B) n (by omega) (gvalid_trunc_self hEt n),
     (not_gvalid_maxGValidAux_succ c (trunc x n) (n + B) (hfail_all n)).2⟩
  obtain ⟨K, hK1, hK_le, hK_iff⟩ := common_block_period c x P Q B hP hQ hc ht hd hEt P (Nat.le_refl P)
  have hper : ∀ n, P * (Q * 2 ^ B) ≤ n →
      crystalSurvival c x B (n + P * K) = crystalSurvival c x B n + P * K := by
    intro n hn
    let k := n / P
    let r := n % P
    have hr : r < P := Nat.mod_lt n (by omega)
    have hdecomp : P * k + r = n := Nat.div_add_mod n P
    have hk : Q * 2 ^ B ≤ k := by
      have hdiv : Q * 2 ^ B = (P * (Q * 2 ^ B)) / P := by
        rw [Nat.mul_div_right _ (by omega)]
      have hmono : (P * (Q * 2 ^ B)) / P ≤ n / P := Nat.div_le_div_right hn
      omega
    have hdecomp2 : P * (k + K) + r = n + P * K := by
      rw [Nat.mul_add]
      omega
    let e₀ := crystalSurvival c x B n - n
    have hb := hbounds n
    have he₀_lt : e₀ < B := by omega
    have hsurv_eq : crystalSurvival c x B n = n + e₀ := by omega
    have hiff0 := hK_iff r hr k hk e₀ (by omega)
    have hiff1 := hK_iff r hr k hk (e₀ + 1) (by omega)
    rw [hdecomp, hdecomp2] at hiff0 hiff1
    have hv2 : GValid c (trunc x (n + P * K)) (n + P * K + e₀) := by
      apply hiff0.mpr
      rw [← hsurv_eq]
      exact hgv n
    have hnf2 : ¬ GValid c (trunc x (n + P * K)) (n + P * K + e₀ + 1) := by
      intro hv
      apply hnsucc n
      rw [hsurv_eq, show n + e₀ + 1 = n + (e₀ + 1) by omega]
      exact hiff1.mp (by rwa [← Nat.add_assoc])
    have heq := crystalSurvival_eq_of_exact c x B (n + P * K) (n + P * K + e₀) (by omega) hv2 hnf2
    omega
  have hPi1 : 1 ≤ P * K := Nat.mul_pos (by omega) hK1
  have hPi_le : P * K ≤ P * (Q * 2 ^ B) ^ P := Nat.mul_le_mul_left P hK_le
  have hinf : ∀ n₀, P * (Q * 2 ^ B) ≤ n₀ → ∀ m, ∃ n, m ≤ n ∧
      crystalSurvival c x B n - n = crystalSurvival c x B n₀ - n₀ := by
    intro n₀ hn₀ m
    have hiter : ∀ q, crystalSurvival c x B (n₀ + (P * K) * q) =
        crystalSurvival c x B n₀ + (P * K) * q := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, hper (n₀ + P * K * q) (by omega), ih, Nat.add_assoc]
    refine ⟨n₀ + (P * K) * m, ?_, ?_⟩
    · have : m ≤ (P * K) * m := Nat.le_mul_of_pos_left m hPi1
      omega
    · rw [hiter m]
      have := (hbounds n₀).1
      omega
  exact ⟨hgv, hnsucc, hbounds, ⟨P * K, hPi1, hPi_le, hper⟩, hinf⟩

/-! ## Section 4: Closed-form evaluation on the all-black center and alternating crystal -/

/-- The constant all-black center column `fun _ => true`. -/
def constTrue : Nat → Bool := fun _ => true

/-- The alternating left half-row `decide (i % 2 = 1)` of spatial period `2`. -/
def altRow (i : Nat) : Bool := decide (i % 2 = 1)

private theorem stepF_constTrue_altRow : stepF true altRow = altRow := by
  funext i
  cases i with
  | zero => decide
  | succ j =>
    show xor (decide ((j + 2) % 2 = 1)) (decide ((j + 1) % 2 = 1) || decide (j % 2 = 1)) =
      decide ((j + 1) % 2 = 1)
    have hm : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hm with h0 | h1
    · have h1' : (j + 1) % 2 = 1 := by omega
      have h2' : (j + 2) % 2 = 0 := by omega
      simp [h0, h1', h2']
    · have h1' : (j + 1) % 2 = 0 := by omega
      have h2' : (j + 2) % 2 = 1 := by omega
      simp [h1, h1', h2']

private theorem orbF_constTrue_altRow : ∀ t, orbF constTrue altRow t = altRow
  | 0 => rfl
  | t + 1 => by
    show stepF true (orbF constTrue altRow t) = altRow
    rw [orbF_constTrue_altRow t, stepF_constTrue_altRow]

/-- `(constTrue, altRow)` is an eternal space-time periodic crystal with spatial depth period `2`
and temporal period `1`. -/
theorem altRow_crystal :
    (∀ t, constTrue (t + 1) = constTrue t) ∧
    (∀ t i, orbF constTrue altRow (t + 1) i = orbF constTrue altRow t i) ∧
    (∀ t i, orbF constTrue altRow t (i + 2) = orbF constTrue altRow t i) ∧
    Eternal constTrue altRow := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_⟩
  · intro t i
    rw [orbF_constTrue_altRow (t + 1), orbF_constTrue_altRow t]
  · intro t i
    rw [orbF_constTrue_altRow t]
    unfold altRow
    have : (i + 2) % 2 = i % 2 := by omega
    rw [this]
  · intro t
    have hk : kickF constTrue altRow t = false := by
      unfold kickF
      rw [orbF_constTrue_altRow t]
      rfl
    refine ⟨(fun h => by rw [hk] at h; cases h),
      (fun h => by rw [hk] at h; cases h),
      (fun h => by rw [hk] at h; cases h)⟩

/-- Exact `GValid` survival of `trunc altRow n` beside `constTrue`: every truncation survives
through `2 * (n / 2) + 1` (i.e. `n + 1` for even `n`, `n` for odd `n`). -/
theorem trunc_altRow_gvalid_exact (n : Nat) :
    GValid constTrue (trunc altRow n) (2 * (n / 2) + 1) := by
  apply gvalid_of_eternal altRow_crystal.2.2.2 (trunc altRow n) (2 * (n / 2) + 1)
  intro i hi
  by_cases hin : i < n
  · exact testBit_trunc altRow n i hin
  · have hn_even : n % 2 = 0 := by omega
    have hi_eq : i = n := by omega
    subst hi_eq
    have hbit : (trunc altRow i).testBit i = false :=
      Nat.testBit_lt_two_pow (trunc_lt altRow i)
    rw [hbit]
    unfold altRow
    simp [hn_even]

/-- Exact `GValid` failure of `trunc altRow n` at `2 * (n / 2) + 2` for every `n : Nat`. -/
theorem trunc_altRow_not_gvalid_succ (n : Nat) :
    ¬ GValid constTrue (trunc altRow n) (2 * (n / 2) + 2) := by
  intro hv
  have hpin := gvalid_constTrue_bits (2 * (n / 2) + 2) (trunc altRow n) hv
    (2 * (n / 2) + 1) (by omega)
  have hbit : (trunc altRow n).testBit (2 * (n / 2) + 1) = false :=
    Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (trunc_lt altRow n) (Nat.pow_le_pow_right (by decide) (by omega)))
  have hmod : (2 * (n / 2) + 1) % 2 = 1 := by omega
  rw [hbit, hmod] at hpin
  cases hpin

/-- Exact closed form of `crystalSurvival constTrue altRow B n` for every cap `B ≥ 2` and every
`n : Nat`. -/
theorem crystalSurvival_altRow_exact (B : Nat) (hB : 2 ≤ B) (n : Nat) :
    crystalSurvival constTrue altRow B n = 2 * (n / 2) + 1 :=
  crystalSurvival_eq_of_exact constTrue altRow B n (2 * (n / 2) + 1) (by omega)
    (trunc_altRow_gvalid_exact n) (trunc_altRow_not_gvalid_succ n)

/-- Bounds and exact shifted period `2` for `crystalSurvival constTrue altRow 2 n`. -/
theorem crystalSurvival_altRow_period_and_bounds (n : Nat) :
    n ≤ crystalSurvival constTrue altRow 2 n ∧
    crystalSurvival constTrue altRow 2 n ≤ n + 1 ∧
    crystalSurvival constTrue altRow 2 (n + 2) = crystalSurvival constTrue altRow 2 n + 2 := by
  rw [crystalSurvival_altRow_exact 2 (Nat.le_refl 2) n,
      crystalSurvival_altRow_exact 2 (Nat.le_refl 2) (n + 2)]
  omega

end Rule30CrystalTruncationBounds
end Ruliology.CellularAutomata
