module

public import Ruliology.CellularAutomata.Rule30Certificates.OddDeficit
public import Ruliology.CellularAutomata.Rule30Certificates.EvenDeficit

/-! A logarithmic lower bound on the number of ticks missing from a whole
candidate period after an eastern white run has paid its distance to zero. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EasternDeficits
open Rule30ArbitraryWhitePadding Rule30Certificates Rule30Certificates.PeriodBudget

private theorem block_bound (n : Nat) : n+paddingThreshold n ≤ 2^(40*n+7) := by
  have pad := SurplusDeficit.padding_size n
  have size : 40*n+6 < 2^(40*n+6) := Nat.lt_two_pow_self
  rw [show 40*n+7=(40*n+6)+1 by omega, Nat.pow_succ]
  omega

/-- Explicit absolute intercept in the parity-independent estimate. -/
def intercept : Nat := 40 * EvenDeficit.affineBox 0 + 7

/-- The same exponential test works at every eastern offset, including zero. -/
theorem near_period {a j L T p K : Nat} (hp : 0<p) (per : PeriodFrom T p)
    (late : T≤a) (w : WhiteRun a j L) (near : j+p≤L+K) :
    p < 2^(1560*K+intercept) := by
  have width := EvenDeficit.affine_box_formula K
  have base := EvenDeficit.affine_box_formula 0
  by_cases even : j%2=0
  · have h := EvenDeficit.even_single_exponential per late even w near
    have cap := Nat.lt_of_lt_of_le h (block_bound (EvenDeficit.affineBox K))
    exact (show 40*EvenDeficit.affineBox K+7=1560*K+intercept by unfold intercept; omega) ▸ cap
  · have h := OddDeficit.odd_near_period hp per late (show j%2=1 by omega) w near
    have cap := Nat.lt_of_lt_of_le h (block_bound (10*K+8))
    exact Nat.lt_of_lt_of_le cap (Nat.pow_le_pow_right (by decide)
      (show 40*(10*K+8)+7≤1560*K+intercept by unfold intercept; omega))

/-- A witness of surplus L-j falls at least logarithmically short of one
period (up to an explicit absolute additive constant). -/
theorem logarithmic_deficit {a j L T p : Nat} (hp : 0<p) (per : PeriodFrom T p)
    (late : T≤a) (w : WhiteRun a j L) :
    p.log2 < 1560*(j+p-L)+intercept :=
  (Nat.log2_lt (by omega)).2 (near_period (K:=j+p-L) hp per late w (by omega))

/-- A fixed allowance K eventually fails for every white run in the tail. -/
theorem growing_deficit {a j L T p : Nat} (K : Nat) (hp : 0<p) (per : PeriodFrom T p)
    (large : 2^(1560*K+intercept)≤p) (late : T≤a) (w : WhiteRun a j L) :
    L+K<j+p := by
  apply Nat.lt_of_not_ge
  intro near
  exact Nat.not_lt_of_ge large (near_period hp per late w near)

end Ruliology.CellularAutomata.Rule30EasternDeficits
