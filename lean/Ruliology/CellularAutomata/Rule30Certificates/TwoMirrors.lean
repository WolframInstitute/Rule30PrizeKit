module
public import Ruliology.CellularAutomata.Rule30Certificates.TwoMirrorsCheck0
public import Ruliology.CellularAutomata.Rule30Certificates.TwoMirrorsCheck1
public import Ruliology.CellularAutomata.Rule30Certificates.TwoMirrorsCheck2
public import Ruliology.CellularAutomata.Rule30Certificates.TwoMirrorsCheck3

/-! The full observer certificate combines all four independently checked answer pairs. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TwoMirrors
theorem table_ok : allFrom group 0 256 = true := by
  have per (i : Nat) (hi : i < 256) : group i = true := by
    unfold group bothB
    simp only [Bool.and_eq_true]
    exact ⟨⟨verifyNetwork0 i hi, verifyNetwork1 i hi⟩, ⟨verifyNetwork2 i hi, verifyNetwork3 i hi⟩⟩
  have lift (n : Nat) (hn : n ≤ 256) : allFrom group 0 n = true := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [allFrom, Nat.zero_add, per n (by omega), ih (by omega)]
      rfl
  exact lift 256 (by decide)

end Ruliology.CellularAutomata.Rule30TwoMirrors
end
