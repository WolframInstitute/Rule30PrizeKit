module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 4). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_48 : allRange20 prefixBlockOK20 24576 512 = true := by decide +kernel
theorem chunk20_49 : allRange20 prefixBlockOK20 25088 512 = true := by decide +kernel
theorem chunk20_50 : allRange20 prefixBlockOK20 25600 512 = true := by decide +kernel
theorem chunk20_51 : allRange20 prefixBlockOK20 26112 512 = true := by decide +kernel
theorem chunk20_52 : allRange20 prefixBlockOK20 26624 512 = true := by decide +kernel
theorem chunk20_53 : allRange20 prefixBlockOK20 27136 512 = true := by decide +kernel
theorem chunk20_54 : allRange20 prefixBlockOK20 27648 512 = true := by decide +kernel
theorem chunk20_55 : allRange20 prefixBlockOK20 28160 512 = true := by decide +kernel
theorem chunk20_56 : allRange20 prefixBlockOK20 28672 512 = true := by decide +kernel
theorem chunk20_57 : allRange20 prefixBlockOK20 29184 512 = true := by decide +kernel
theorem chunk20_58 : allRange20 prefixBlockOK20 29696 512 = true := by decide +kernel
theorem chunk20_59 : allRange20 prefixBlockOK20 30208 512 = true := by decide +kernel
theorem chunk20_60 : allRange20 prefixBlockOK20 30720 512 = true := by decide +kernel
theorem chunk20_61 : allRange20 prefixBlockOK20 31232 512 = true := by decide +kernel
theorem chunk20_62 : allRange20 prefixBlockOK20 31744 512 = true := by decide +kernel
theorem chunk20_63 : allRange20 prefixBlockOK20 32256 512 = true := by decide +kernel

theorem shard20_3 {p : Nat} (hlo : 24576 ≤ p) (hhi : p < 32768) : prefixBlockOK20 p = true := by
  if h : p < 28672 then
    if h : p < 26624 then
      if h : p < 25600 then
        if h : p < 25088 then
          exact allRange20_at (by omega) chunk20_48 (by omega)
        else
          exact allRange20_at (by omega) chunk20_49 (by omega)
      else
        if h : p < 26112 then
          exact allRange20_at (by omega) chunk20_50 (by omega)
        else
          exact allRange20_at (by omega) chunk20_51 (by omega)
    else
      if h : p < 27648 then
        if h : p < 27136 then
          exact allRange20_at (by omega) chunk20_52 (by omega)
        else
          exact allRange20_at (by omega) chunk20_53 (by omega)
      else
        if h : p < 28160 then
          exact allRange20_at (by omega) chunk20_54 (by omega)
        else
          exact allRange20_at (by omega) chunk20_55 (by omega)
  else
    if h : p < 30720 then
      if h : p < 29696 then
        if h : p < 29184 then
          exact allRange20_at (by omega) chunk20_56 (by omega)
        else
          exact allRange20_at (by omega) chunk20_57 (by omega)
      else
        if h : p < 30208 then
          exact allRange20_at (by omega) chunk20_58 (by omega)
        else
          exact allRange20_at (by omega) chunk20_59 (by omega)
    else
      if h : p < 31744 then
        if h : p < 31232 then
          exact allRange20_at (by omega) chunk20_60 (by omega)
        else
          exact allRange20_at (by omega) chunk20_61 (by omega)
      else
        if h : p < 32256 then
          exact allRange20_at (by omega) chunk20_62 (by omega)
        else
          exact allRange20_at (by omega) chunk20_63 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
