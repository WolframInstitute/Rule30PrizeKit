module

public import Ruliology.CellularAutomata.Rule30FiniteStrips

/-! Western-end indexing of the kit's generic physical strip. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TemporalPairs

namespace GenericStrip

open Rule30Realization Rule30StripCertificates

def row (x : Int → Bool) (w t : Nat) (i : Int) : Fin (2^w) :=
  ⟨Rule30FiniteStrips.encRow x t (i-1) w, (Rule30FiniteStrips.enc_encRow w t (i-1)).1⟩

theorem row_bit (x : Int → Bool) (w t : Nat) (i : Int) (j : Nat) (hj : j<w) :
    (row x w t i).val.testBit j = evol x t (i+j) := by
  simpa only [row,Int.sub_add_cancel] using
    (Rule30FiniteStrips.enc_encRow (x:=x) w t (i-1)).2 j hj

theorem row_step (x : Int → Bool) (w t : Nat) (i : Int) :
    (row x w (t+1) i).val = stripStep w (evol x t (i-1)) (evol x t (i+w)) (row x w t i).val := by
  have next := Rule30FiniteStrips.enc_step (Rule30FiniteStrips.enc_encRow (x:=x) w t (i-1))
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k<w
  · rw [row_bit _ _ _ _ _ hk]
    simpa only [Int.sub_add_cancel,row] using (next.2 k hk).symm
  · have lower : 2^w ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w≤k)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (row x w (t+1) i).isLt lower)]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (stripStep_lt ..) lower)).symm

end GenericStrip

end Ruliology.CellularAutomata.Rule30TemporalPairs
