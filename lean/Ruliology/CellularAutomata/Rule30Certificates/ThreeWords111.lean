module

public import Ruliology.CellularAutomata.Rule30Certificates.ThreeWords

/-! # The tree of the word `111` for `Rule30ThreeWords` -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ThreeWords

open Rule30StripCertificates (fullSet)

theorem c111 : closes 17 3 7 212 0 true (fullSet 17) 3 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30ThreeWords
