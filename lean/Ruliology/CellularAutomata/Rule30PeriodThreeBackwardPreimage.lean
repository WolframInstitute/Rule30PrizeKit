module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Backward Sideways Preimage Structure `(c_{d+1}, c_{d+2}) ↦ c_d` Across All Depths

1. **Exact 1-Step Backward Forcing & Two-Branch Realizability (`zrow_or_eq_xor`,
   `backward_forced_at_white`, `backward_black_consistency`, `backward_consistent_at_black`)**:
   by `zrow_inv`, `(zrow L t (d + 1) || zrow L t d) = xor (zrow L (t + 1) (d + 1)) (zrow L t (d + 2))`.
   Whenever `zrow L t (d + 1) = false`, `zrow L t d` is uniquely forced; whenever
   `zrow L t (d + 1) = true`, consistency requires `xor (zrow L (t + 1) (d + 1)) (zrow L t (d + 2)) = true`
   and both branches `zrow L t d ∈ {false, true}` are realized by finitely supported starts
   sharing `(zrow _ t (d + 1), zrow _ (t + 1) (d + 1), zrow _ t (d + 2))` at every depth `d ≥ 1`.
2. **2-Step Backward Pruning, Wall Uniqueness & `B1` Linear Contrast
   (`backward_forced_zero_of_next_true`, `backward_two_step_forced_at_black`,
   `wall_backward_forced`, `rule90_backward_unique`, `rule150_backward_unique`)**:
   one step further west (`d = k + 1 ≥ 1`), any tick with `zrow L (t + 1) (k + 1) = true` prunes
   the black branch `zrow L t (k + 1) = true` even when `zrow L t (k + 2) = true`; at `d = 0`,
   `zrow L t 0 = false` forces `zrow L t 2 = xor (zrow L (t + 1) 1) (zrow L t 1)`. By contrast, `B1`
   rules 90 and 150 have unconditionally unique backward steps at both white and black ticks.
-/

@[expose] public section
set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30PeriodThreeBackwardPreimage

open Rule30ZeroBoundary (zrow zrow_inv zrow_wall zrow_shift zrow_det zrow_pivot complete_near_wall FinSupp)

/-- **Left-permutive backward OR identity.** -/
theorem zrow_or_eq_xor (L : Nat → Bool) (t d : Nat) :
    (zrow L t (d + 1) || zrow L t d) = xor (zrow L (t + 1) (d + 1)) (zrow L t (d + 2)) := by
  rw [zrow_inv L t d]
  cases zrow L (t + 1) (d + 1) <;> cases (zrow L t (d + 1) || zrow L t d) <;> rfl

/-- **Exact backward forcing at white ticks (`c_{d+1}(t) = false`).** -/
theorem backward_forced_at_white (L : Nat → Bool) (t d : Nat)
    (hw : zrow L t (d + 1) = false) :
    zrow L t d = xor (zrow L (t + 1) (d + 1)) (zrow L t (d + 2)) := by
  have h := zrow_or_eq_xor L t d
  rw [hw, Bool.false_or] at h
  exact h

/-- **Necessary local consistency at black ticks (`c_{d+1}(t) = true`).** -/
theorem backward_black_consistency (L : Nat → Bool) (t d : Nat)
    (hb : zrow L t (d + 1) = true) :
    xor (zrow L (t + 1) (d + 1)) (zrow L t (d + 2)) = true := by
  have h := zrow_or_eq_xor L t d
  rw [hb, Bool.true_or] at h
  exact h.symm

/-- **Algebraic two-branch freedom at black ticks.** When `c_{d+1}(t) = true`, both `b = false` and
`b = true` satisfy `(true || b) = xor c_fut c_deep` iff `xor c_fut c_deep = true`. -/
theorem backward_local_at_black (c_fut c_deep b : Bool) :
    ((true || b) = xor c_fut c_deep) ↔ xor c_fut c_deep = true := by
  cases c_fut <;> cases c_deep <;> cases b <;> decide

private theorem tune_at_depth (c : Nat → Bool) (L : Nat → Bool) (H t' m : Nat) (target : Bool)
    (hF : FinSupp L) (hH : t' + m < H) (hL : ∀ s, s < H → zrow L s 1 = c s) :
    ∃ (c' : Nat → Bool) (L' : Nat → Bool),
      FinSupp L' ∧
      (∀ s, s < H → zrow L' s 1 = c' s) ∧
      (∀ s, s < t' + m → c' s = c s) ∧
      zrow L' t' (m + 1) = target := by
  by_cases hok : zrow L t' (m + 1) = target
  · exact ⟨c, L, hF, hL, fun _ _ => rfl, hok⟩
  · let c' : Nat → Bool := fun s => if s = t' + m then !c s else c s
    obtain ⟨L', hL'z, hL'c⟩ := complete_near_wall (fun _ => false) c' H
    have hF' : FinSupp L' := ⟨H + 1, fun k hk => hL'z k (by omega)⟩
    have hag : ∀ i, i < m → zrow L (t' + i) 1 = zrow L' (t' + i) 1 := by
      intro i hi
      rw [hL (t' + i) (by omega), hL'c (t' + i) (by omega)]
      simp [c']; omega
    have hpiv := zrow_pivot L L' m t' hag
    rw [hL (t' + m) hH, hL'c (t' + m) hH] at hpiv
    simp only [c', ↓reduceIte] at hpiv
    have hxor : xor (c (t' + m)) (!c (t' + m)) = true := by cases c (t' + m) <;> rfl
    rw [hxor] at hpiv
    have htarget : zrow L' t' (m + 1) = target := by
      revert hpiv hok
      cases zrow L t' (m + 1) <;> cases zrow L' t' (m + 1) <;> cases target <;> decide
    refine ⟨c', L', hF', hL'c, fun s hs => ?_, htarget⟩
    simp [c']; omega

/-- **Realized two-branch ambiguity at black ticks (`backward_consistent_at_black`).**
For every time `t` and positive depth `d ≥ 1`, there exist two finitely supported ZBL starts
`L₀, L₁` with `zrow L₀ t (d + 1) = zrow L₁ t (d + 1) = true`, matching `(t + 1, d + 1)` and
`(t, d + 2)` cells, yet opposite `zrow L₀ t d = false` and `zrow L₁ t d = true`. -/
theorem backward_consistent_at_black (t d : Nat) (hd : 1 ≤ d) :
    ∃ L₀ L₁ : Nat → Bool,
      FinSupp L₀ ∧ FinSupp L₁ ∧
      zrow L₀ t (d + 1) = true ∧ zrow L₁ t (d + 1) = true ∧
      zrow L₀ (t + 1) (d + 1) = zrow L₁ (t + 1) (d + 1) ∧
      zrow L₀ t (d + 2) = zrow L₁ t (d + 2) ∧
      zrow L₀ t d = false ∧ zrow L₁ t d = true := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  let H := t + k + 4
  let c₀ : Nat → Bool := fun _ => false
  obtain ⟨M₀, hM₀z, hM₀c⟩ := complete_near_wall (fun _ => false) c₀ H
  have hFM₀ : FinSupp M₀ := ⟨H + 1, fun j hj => hM₀z j (by omega)⟩
  obtain ⟨c₁, M₁, hFM₁, hM₁c, _, hM₁_val⟩ :=
    tune_at_depth c₀ M₀ H t k false hFM₀ (by omega) hM₀c
  obtain ⟨cA, LA, hFLA, hLAc, hcA_ag, hLA_d1⟩ :=
    tune_at_depth c₁ M₁ H t (k + 1) true hFM₁ (by omega) hM₁c
  have hLA_d : zrow LA t (k + 1) = false := by
    rw [zrow_det LA M₁ (k + 1) t (fun i hi => by
      rw [hLAc (t + i) (by omega), hM₁c (t + i) (by omega)]; exact hcA_ag (t + i) (by omega))]
    exact hM₁_val
  obtain ⟨d₁, N₁, hFN₁, hN₁c, _, hN₁_val⟩ :=
    tune_at_depth c₀ M₀ H t k true hFM₀ (by omega) hM₀c
  obtain ⟨d₂, N₂, hFN₂, hN₂c, hd₂_ag, hN₂_d1⟩ :=
    tune_at_depth d₁ N₁ H t (k + 1) true hFN₁ (by omega) hN₁c
  have hN₂_d : zrow N₂ t (k + 1) = true := by
    rw [zrow_det N₂ N₁ (k + 1) t (fun i hi => by
      rw [hN₂c (t + i) (by omega), hN₁c (t + i) (by omega)]; exact hd₂_ag (t + i) (by omega))]
    exact hN₁_val
  obtain ⟨d₃, LB, hFLB, hLBc, hd₃_ag, hLB_fut⟩ :=
    tune_at_depth d₂ N₂ H (t + 1) (k + 1) (zrow LA (t + 1) (k + 2)) hFN₂ (by omega) hN₂c
  have hLB_d : zrow LB t (k + 1) = true := by
    rw [zrow_det LB N₂ (k + 1) t (fun i hi => by
      rw [hLBc (t + i) (by omega), hN₂c (t + i) (by omega)]; exact hd₃_ag (t + i) (by omega))]
    exact hN₂_d
  have hLB_d1 : zrow LB t (k + 2) = true := by
    rw [zrow_det LB N₂ (k + 2) t (fun i hi => by
      rw [hLBc (t + i) (by omega), hN₂c (t + i) (by omega)]; exact hd₃_ag (t + i) (by omega))]
    exact hN₂_d1
  have hdeep : zrow LA t (k + 3) = zrow LB t (k + 3) := by
    rw [show k + 3 = (k + 1) + 2 from rfl, zrow_inv LA t (k + 1), zrow_inv LB t (k + 1)]
    rw [hLA_d1, hLB_d1, Bool.true_or, Bool.true_or, hLB_fut]
  exact ⟨LA, LB, hFLA, hFLB, hLA_d1, hLB_d1, hLB_fut.symm, hdeep, hLA_d, hLB_d⟩

/-- **Next-tick black pruning.** At any depth `k + 1 ≥ 1`, if `zrow L t (k + 2) = true` and
`zrow L (t + 1) (k + 1) = true`, then `zrow L t (k + 1)` is forced to `false`. -/
theorem backward_forced_zero_of_next_true (L : Nat → Bool) (t k : Nat)
    (hb : zrow L t (k + 2) = true) (hnext : zrow L (t + 1) (k + 1) = true) :
    zrow L t (k + 1) = false := by
  cases h : zrow L t (k + 1)
  · rfl
  · have hc := backward_black_consistency L t k h
    rw [hnext, hb] at hc
    cases hc

/-- **2-step ZBL backward forcing across a black tick.** Even when `zrow L t (k + 2) = true`,
a white tick at `(t + 1, k + 2)` with `xor (zrow L (t + 2) (k + 2)) (zrow L (t + 1) (k + 3)) = true`
forces `zrow L (t + 1) (k + 1) = true` and hence uniquely forces `zrow L t (k + 1) = false`. -/
theorem backward_two_step_forced_at_black (L : Nat → Bool) (t k : Nat)
    (hb : zrow L t (k + 2) = true)
    (hw1 : zrow L (t + 1) (k + 2) = false)
    (hxor1 : xor (zrow L (t + 2) (k + 2)) (zrow L (t + 1) (k + 3)) = true) :
    zrow L t (k + 1) = false := by
  have h1 := backward_forced_at_white L (t + 1) (k + 1) hw1
  rw [show t + 1 + 1 = t + 2 by omega, show k + 1 + 2 = k + 3 by omega, hxor1] at h1
  exact backward_forced_zero_of_next_true L t k hb h1

/-- **Wall backward uniqueness (`d = 0`).** Because `zrow L t 0 = false`, `zrow L t 2` and
`(zrow L t 1, zrow L (t + 1) 1)` satisfy an exact XOR relation with zero branching. -/
theorem wall_backward_forced (L : Nat → Bool) (t : Nat) :
    zrow L t 2 = xor (zrow L (t + 1) 1) (zrow L t 1) := by
  rw [zrow_inv L t 0, zrow_wall, Bool.or_false]

def evolG (g : Bool → Bool → Bool) (x : Int → Bool) : Nat → Int → Bool
  | 0, p => x p
  | t + 1, p => xor (evolG g x t (p - 1)) (g (evolG g x t p) (evolG g x t (p + 1)))

/-- **`B1` Barrier Contrast (Rule 90).** Because `g90 b c = c` is bi-permutive, backward sideways
step `(c_p, c_{p+1}) ↦ c_{p-1}` — AND forward-east step `(c_{p-1}, c_p) ↦ c_{p+1}` — is
unconditionally unique at both white and black ticks without any `001` skeleton. -/
theorem rule90_backward_unique (x : Int → Bool) (t : Nat) (p : Int) :
    evolG (fun _ r => r) x t (p + 1) = xor (evolG (fun _ r => r) x (t + 1) p) (evolG (fun _ r => r) x t (p - 1)) := by
  show evolG (fun _ r => r) x t (p + 1) = xor (xor (evolG (fun _ r => r) x t (p - 1)) (evolG (fun _ r => r) x t (p + 1))) (evolG (fun _ r => r) x t (p - 1))
  cases evolG (fun _ r => r) x t (p - 1) <;> cases evolG (fun _ r => r) x t (p + 1) <;> rfl

/-- **`B1` Barrier Contrast (Rule 150).** Because `g150 b c = xor b c` is bi-permutive, every
adjacent pair `(c_{p-1}, c_p)` determines `c_{p+1}` (and `(c_p, c_{p+1})` determines `c_{p-1}`)
with zero black-tick branching. -/
theorem rule150_backward_unique (x : Int → Bool) (t : Nat) (p : Int) :
    evolG xor x t (p + 1) = xor (evolG xor x (t + 1) p) (xor (evolG xor x t (p - 1)) (evolG xor x t p)) := by
  show evolG xor x t (p + 1) = xor (xor (evolG xor x t (p - 1)) (xor (evolG xor x t p) (evolG xor x t (p + 1)))) (xor (evolG xor x t (p - 1)) (evolG xor x t p))
  cases evolG xor x t (p - 1) <;> cases evolG xor x t p <;> cases evolG xor x t (p + 1) <;> rfl


end Ruliology.CellularAutomata.Rule30PeriodThreeBackwardPreimage
