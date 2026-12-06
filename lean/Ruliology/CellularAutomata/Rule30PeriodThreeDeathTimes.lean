module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundarySmall

/-!
# Period-3 zero-boundary survival witnesses (`w = 22, 36, 37, 39, 40`) and cross-period separation

Establishes exact lower-bound witnesses for phase-0 period-3 zero-boundary survival (`zrow x (3 * s) 1`),
including the width-22 record holder `w22 = 0x3f7ea7` surviving through tick `84` and dying at tick `87`
(`width22_lower`), witnesses at widths `36, 37, 39, 40`, and `cross_period_separation` separating
long-lived period-3 and period-2 starts (`w22` dies for `QP 2` at `t = 2`; `w52_p2` dies for `QP 3` at `t = 3`).
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeDeathTimes

open Rule30ZeroBoundary Rule30ZeroBoundarySmall

def w22 : Nat := 0x3f7ea7
def w33 : Nat := 0x1193bf6a7
def w36 : Nat := 0x99a10fec1
def w37 : Nat := 0x1a8a709037
def w39 : Nat := 0x585f1ccb07
def w40 : Nat := 0x93536deba7
def w52_p2 : Nat := 0x7dc2ff6fcc4fd

theorem w22_lt : w22 < 2 ^ 22 := by decide
theorem w33_lt : w33 < 2 ^ 33 := by decide
theorem w36_lt : w36 < 2 ^ 36 := by decide
theorem w37_lt : w37 < 2 ^ 37 := by decide
theorem w39_lt : w39 < 2 ^ 39 := by decide
theorem w40_lt : w40 < 2 ^ 40 := by decide

theorem toFun_width {r W : Nat} (h : r < 2 ^ W) (k : Nat) (hk : W < k) : toFun r k = false := by
  unfold toFun
  have h1 : k ≠ 0 := by omega
  simp only [h1, ite_false]
  exact testBit_ge_of_lt h (by omega)

theorem zrow_packed (r t : Nat) : zrow (toFun r) t 1 = (prun r t).testBit 0 := by
  rw [run_toFun]; rfl

theorem w22_black : ∀ s, s < 29 → (prun w22 (3 * s)).testBit 0 = true := by decide +kernel
theorem w22_white : (prun w22 87).testBit 0 = false := by decide +kernel
theorem w22_dies_p2 : (prun w22 2).testBit 0 = false := by decide +kernel
theorem w52_p2_dies_p3 : (prun w52_p2 3).testBit 0 = false := by decide +kernel

theorem w36_black : ∀ s, s < 30 → (prun w36 (3 * s)).testBit 0 = true := by decide +kernel
theorem w36_white : (prun w36 90).testBit 0 = false := by decide +kernel

theorem w37_black : ∀ s, s < 31 → (prun w37 (3 * s)).testBit 0 = true := by decide +kernel
theorem w37_white : (prun w37 93).testBit 0 = false := by decide +kernel

theorem w39_black : ∀ s, s < 34 → (prun w39 (3 * s)).testBit 0 = true := by decide +kernel
theorem w39_white : (prun w39 102).testBit 0 = false := by decide +kernel

theorem w40_black : ∀ s, s < 35 → (prun w40 (3 * s)).testBit 0 = true := by decide +kernel
theorem w40_white : (prun w40 105).testBit 0 = false := by decide +kernel

theorem survives3_of_black {r D : Nat}
    (hb : ∀ s, s < D / 3 → (prun r (3 * s)).testBit 0 = true) (hD : D % 3 = 0) :
    ∀ t, t < D → t % 3 = 0 → zrow (toFun r) t 1 = true := by
  intro t ht he
  rw [zrow_packed]
  obtain ⟨s, rfl⟩ : ∃ s, t = 3 * s := ⟨t / 3, by omega⟩
  exact hb s (by omega)

theorem w22_survives : ∀ t, t < 87 → t % 3 = 0 → zrow (toFun w22) t 1 = true :=
  survives3_of_black w22_black rfl

theorem w22_dies : zrow (toFun w22) 87 1 = false := by
  rw [zrow_packed]; exact w22_white

theorem width22_lower :
    ∃ x : Nat → Bool, (∀ k, 22 < k → x k = false) ∧
      (∀ t, t < 87 → t % 3 = 0 → zrow x t 1 = true) ∧ zrow x 87 1 = false :=
  ⟨toFun w22, toFun_width w22_lt, w22_survives, w22_dies⟩

theorem width36_lower :
    ∃ x : Nat → Bool, (∀ k, 36 < k → x k = false) ∧
      (∀ t, t < 90 → t % 3 = 0 → zrow x t 1 = true) ∧ zrow x 90 1 = false :=
  ⟨toFun w36, toFun_width w36_lt, survives3_of_black w36_black rfl, by rw [zrow_packed]; exact w36_white⟩

theorem width37_lower :
    ∃ x : Nat → Bool, (∀ k, 37 < k → x k = false) ∧
      (∀ t, t < 93 → t % 3 = 0 → zrow x t 1 = true) ∧ zrow x 93 1 = false :=
  ⟨toFun w37, toFun_width w37_lt, survives3_of_black w37_black rfl, by rw [zrow_packed]; exact w37_white⟩

theorem width39_lower :
    ∃ x : Nat → Bool, (∀ k, 39 < k → x k = false) ∧
      (∀ t, t < 102 → t % 3 = 0 → zrow x t 1 = true) ∧ zrow x 102 1 = false :=
  ⟨toFun w39, toFun_width w39_lt, survives3_of_black w39_black rfl, by rw [zrow_packed]; exact w39_white⟩

theorem width40_lower :
    ∃ x : Nat → Bool, (∀ k, 40 < k → x k = false) ∧
      (∀ t, t < 105 → t % 3 = 0 → zrow x t 1 = true) ∧ zrow x 105 1 = false :=
  ⟨toFun w40, toFun_width w40_lt, survives3_of_black w40_black rfl, by rw [zrow_packed]; exact w40_white⟩

theorem cross_period_separation :
    (zrow (toFun w22) 2 1 = false ∧ ∀ t, t < 87 → t % 3 = 0 → zrow (toFun w22) t 1 = true) ∧
    zrow (toFun w52_p2) 3 1 = false :=
  ⟨⟨by rw [zrow_packed]; exact w22_dies_p2, w22_survives⟩,
   by rw [zrow_packed]; exact w52_p2_dies_p3⟩

end Ruliology.CellularAutomata.Rule30PeriodThreeDeathTimes
