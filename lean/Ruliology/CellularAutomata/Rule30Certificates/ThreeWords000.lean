module

public import Ruliology.CellularAutomata.Rule30Certificates.ThreeWords

/-! # The tree of the word `000` for `Rule30ThreeWords` -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ThreeWords

open Rule30StripCertificates (fullSet)

theorem c000 : closes 16 3 0 281 0 true (fullSet 16) 3 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30ThreeWords
