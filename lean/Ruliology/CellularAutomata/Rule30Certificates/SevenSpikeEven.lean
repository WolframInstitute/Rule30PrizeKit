module

public import Ruliology.CellularAutomata.Rule30Certificates.SevenSpikeMassUpper

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SevenSpacedSpike

namespace SevenSpikeEven

open Ruliology.CellularAutomata Rule30MassCounterexamples Rule30PeriodTwoMass
open SevenSpikeWindows SevenSpikeMassUpper SevenSpacedCutoffs

/-- At every positive even spike count, deleting the next reference spike
makes the full wall test fail exactly at the cut, whatever follows it. -/
theorem even_cut (n q : Nat) (hn : 0<n) (even : n%2=0) (white : q%2=0) :
    gstep (tr (Suffix.row n q)) (cut n)=false := by
  have same := cylinder false n q 0 1 0 hn (by decide) white
  change gstep (tr (Suffix.row n q)) (cut n+0)=_ at same
  simp only [Nat.add_zero] at same
  refine same.trans ?_
  change gstep (tr (Suffix.row n 0)) (cut n)=false
  by_cases small : n<3
  · have : n=2 := by omega
    subst n
    decide +kernel
  · let r := 3+(n-3)%8
    have rset : r=4 ∨ r=6 ∨ r=8 ∨ r=10 := by dsimp [r]; omega
    have bad : localG r (window r 0 1) 0=false := by
      rcases rset with h|h|h|h <;> rw [h] <;> decide +kernel
    have certified := residue_G r 0 1 8 0 (by dsimp [r]; omega) (by decide)
      (by decide) (by decide) (by decide +kernel) bad ((n-3)/8)
    have recover : r+(n-3)/8*8=n := by dsimp [r]; omega
    simpa only [recover,Nat.add_zero] using certified

/-- With an even horizon, the sharp bound at 23 improves to 22. If the
spike count is odd, parity removes equality. If it is even and the new
spike is beyond the cut, the cut itself fails. -/
theorem even_upper_of_upper (n k H : Nat) (hn : 0<n) (evenH : H%2=0)
    (fits : Suffix.row n (2^k)<2^H) (ok : GWord (tr (Suffix.row n (2^k))) H)
    (upper : H≤7*wt H (Suffix.row n (2^k))+23) :
    H≤7*wt H (Suffix.row n (2^k))+22 := by
  rw [weight_of_fits _ _ _ hn fits] at upper ⊢
  by_cases odd : n%2=1
  · omega
  · by_cases atCut : k=0
    · subst k
      obtain ⟨d,short,fail⟩ := next_ordinary n hn
      have limit := horizon_le ok fail
      unfold cut at limit
      omega
    · have white := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega : 1≤k))
      have limit := horizon_le ok (even_cut n _ hn (by omega) white)
      unfold cut at limit
      omega

end SevenSpikeEven

end Ruliology.CellularAutomata.Rule30SevenSpacedSpike
