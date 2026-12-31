module

public import Ruliology.CellularAutomata.Rule30Certificates.ThreeWords

/-! # The tree of the word `000` for `Rule30ThreeWords`, checked in two parts to use less memory -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ThreeWords

open Rule30StripCertificates (fullSet)

set_option Elab.async false

theorem c000_first : allClose 16 3 0 207 ((front 16 3 0 74 0 true (fullSet 16) 3).take 5) = true := by decide +kernel
theorem c000_rest : allClose 16 3 0 207 ((front 16 3 0 74 0 true (fullSet 16) 3).drop 5) = true := by decide +kernel

theorem c000 : closes 16 3 0 281 0 true (fullSet 16) 3 = true :=
  closes_of_parts (n := 207) (m := 74) 5 c000_first c000_rest

end Ruliology.CellularAutomata.Rule30ThreeWords
