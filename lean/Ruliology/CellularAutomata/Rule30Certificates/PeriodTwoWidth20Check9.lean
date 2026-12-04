module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 10). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_144 : allRange20 prefixBlockOK20 73728 512 = true := by decide +kernel
theorem chunk20_145 : allRange20 prefixBlockOK20 74240 512 = true := by decide +kernel
theorem chunk20_146 : allRange20 prefixBlockOK20 74752 512 = true := by decide +kernel
theorem chunk20_147 : allRange20 prefixBlockOK20 75264 512 = true := by decide +kernel
theorem chunk20_148 : allRange20 prefixBlockOK20 75776 512 = true := by decide +kernel
theorem chunk20_149 : allRange20 prefixBlockOK20 76288 512 = true := by decide +kernel
theorem chunk20_150 : allRange20 prefixBlockOK20 76800 512 = true := by decide +kernel
theorem chunk20_151 : allRange20 prefixBlockOK20 77312 512 = true := by decide +kernel
theorem chunk20_152 : allRange20 prefixBlockOK20 77824 512 = true := by decide +kernel
theorem chunk20_153 : allRange20 prefixBlockOK20 78336 512 = true := by decide +kernel
theorem chunk20_154 : allRange20 prefixBlockOK20 78848 512 = true := by decide +kernel
theorem chunk20_155 : allRange20 prefixBlockOK20 79360 512 = true := by decide +kernel
theorem chunk20_156 : allRange20 prefixBlockOK20 79872 512 = true := by decide +kernel
theorem chunk20_157 : allRange20 prefixBlockOK20 80384 512 = true := by decide +kernel
theorem chunk20_158 : allRange20 prefixBlockOK20 80896 512 = true := by decide +kernel
theorem chunk20_159 : allRange20 prefixBlockOK20 81408 512 = true := by decide +kernel

theorem shard20_9 {p : Nat} (hlo : 73728 ≤ p) (hhi : p < 81920) : prefixBlockOK20 p = true := by
  if h : p < 77824 then
    if h : p < 75776 then
      if h : p < 74752 then
        if h : p < 74240 then
          exact allRange20_at (by omega) chunk20_144 (by omega)
        else
          exact allRange20_at (by omega) chunk20_145 (by omega)
      else
        if h : p < 75264 then
          exact allRange20_at (by omega) chunk20_146 (by omega)
        else
          exact allRange20_at (by omega) chunk20_147 (by omega)
    else
      if h : p < 76800 then
        if h : p < 76288 then
          exact allRange20_at (by omega) chunk20_148 (by omega)
        else
          exact allRange20_at (by omega) chunk20_149 (by omega)
      else
        if h : p < 77312 then
          exact allRange20_at (by omega) chunk20_150 (by omega)
        else
          exact allRange20_at (by omega) chunk20_151 (by omega)
  else
    if h : p < 79872 then
      if h : p < 78848 then
        if h : p < 78336 then
          exact allRange20_at (by omega) chunk20_152 (by omega)
        else
          exact allRange20_at (by omega) chunk20_153 (by omega)
      else
        if h : p < 79360 then
          exact allRange20_at (by omega) chunk20_154 (by omega)
        else
          exact allRange20_at (by omega) chunk20_155 (by omega)
    else
      if h : p < 80896 then
        if h : p < 80384 then
          exact allRange20_at (by omega) chunk20_156 (by omega)
        else
          exact allRange20_at (by omega) chunk20_157 (by omega)
      else
        if h : p < 81408 then
          exact allRange20_at (by omega) chunk20_158 (by omega)
        else
          exact allRange20_at (by omega) chunk20_159 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
