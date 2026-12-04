module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 7). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_96 : allRange20 prefixBlockOK20 49152 512 = true := by decide +kernel
theorem chunk20_97 : allRange20 prefixBlockOK20 49664 512 = true := by decide +kernel
theorem chunk20_98 : allRange20 prefixBlockOK20 50176 512 = true := by decide +kernel
theorem chunk20_99 : allRange20 prefixBlockOK20 50688 512 = true := by decide +kernel
theorem chunk20_100 : allRange20 prefixBlockOK20 51200 512 = true := by decide +kernel
theorem chunk20_101 : allRange20 prefixBlockOK20 51712 512 = true := by decide +kernel
theorem chunk20_102 : allRange20 prefixBlockOK20 52224 512 = true := by decide +kernel
theorem chunk20_103 : allRange20 prefixBlockOK20 52736 512 = true := by decide +kernel
theorem chunk20_104 : allRange20 prefixBlockOK20 53248 512 = true := by decide +kernel
theorem chunk20_105 : allRange20 prefixBlockOK20 53760 512 = true := by decide +kernel
theorem chunk20_106 : allRange20 prefixBlockOK20 54272 512 = true := by decide +kernel
theorem chunk20_107 : allRange20 prefixBlockOK20 54784 512 = true := by decide +kernel
theorem chunk20_108 : allRange20 prefixBlockOK20 55296 512 = true := by decide +kernel
theorem chunk20_109 : allRange20 prefixBlockOK20 55808 512 = true := by decide +kernel
theorem chunk20_110 : allRange20 prefixBlockOK20 56320 512 = true := by decide +kernel
theorem chunk20_111 : allRange20 prefixBlockOK20 56832 512 = true := by decide +kernel

theorem shard20_6 {p : Nat} (hlo : 49152 ≤ p) (hhi : p < 57344) : prefixBlockOK20 p = true := by
  if h : p < 53248 then
    if h : p < 51200 then
      if h : p < 50176 then
        if h : p < 49664 then
          exact allRange20_at (by omega) chunk20_96 (by omega)
        else
          exact allRange20_at (by omega) chunk20_97 (by omega)
      else
        if h : p < 50688 then
          exact allRange20_at (by omega) chunk20_98 (by omega)
        else
          exact allRange20_at (by omega) chunk20_99 (by omega)
    else
      if h : p < 52224 then
        if h : p < 51712 then
          exact allRange20_at (by omega) chunk20_100 (by omega)
        else
          exact allRange20_at (by omega) chunk20_101 (by omega)
      else
        if h : p < 52736 then
          exact allRange20_at (by omega) chunk20_102 (by omega)
        else
          exact allRange20_at (by omega) chunk20_103 (by omega)
  else
    if h : p < 55296 then
      if h : p < 54272 then
        if h : p < 53760 then
          exact allRange20_at (by omega) chunk20_104 (by omega)
        else
          exact allRange20_at (by omega) chunk20_105 (by omega)
      else
        if h : p < 54784 then
          exact allRange20_at (by omega) chunk20_106 (by omega)
        else
          exact allRange20_at (by omega) chunk20_107 (by omega)
    else
      if h : p < 56320 then
        if h : p < 55808 then
          exact allRange20_at (by omega) chunk20_108 (by omega)
        else
          exact allRange20_at (by omega) chunk20_109 (by omega)
      else
        if h : p < 56832 then
          exact allRange20_at (by omega) chunk20_110 (by omega)
        else
          exact allRange20_at (by omega) chunk20_111 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
