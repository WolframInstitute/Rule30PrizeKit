module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 9). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_128 : allRange20 prefixBlockOK20 65536 512 = true := by decide +kernel
theorem chunk20_129 : allRange20 prefixBlockOK20 66048 512 = true := by decide +kernel
theorem chunk20_130 : allRange20 prefixBlockOK20 66560 512 = true := by decide +kernel
theorem chunk20_131 : allRange20 prefixBlockOK20 67072 512 = true := by decide +kernel
theorem chunk20_132 : allRange20 prefixBlockOK20 67584 512 = true := by decide +kernel
theorem chunk20_133 : allRange20 prefixBlockOK20 68096 512 = true := by decide +kernel
theorem chunk20_134 : allRange20 prefixBlockOK20 68608 512 = true := by decide +kernel
theorem chunk20_135 : allRange20 prefixBlockOK20 69120 512 = true := by decide +kernel
theorem chunk20_136 : allRange20 prefixBlockOK20 69632 512 = true := by decide +kernel
theorem chunk20_137 : allRange20 prefixBlockOK20 70144 512 = true := by decide +kernel
theorem chunk20_138 : allRange20 prefixBlockOK20 70656 512 = true := by decide +kernel
theorem chunk20_139 : allRange20 prefixBlockOK20 71168 512 = true := by decide +kernel
theorem chunk20_140 : allRange20 prefixBlockOK20 71680 512 = true := by decide +kernel
theorem chunk20_141 : allRange20 prefixBlockOK20 72192 512 = true := by decide +kernel
theorem chunk20_142 : allRange20 prefixBlockOK20 72704 512 = true := by decide +kernel
theorem chunk20_143 : allRange20 prefixBlockOK20 73216 512 = true := by decide +kernel

theorem shard20_8 {p : Nat} (hlo : 65536 ≤ p) (hhi : p < 73728) : prefixBlockOK20 p = true := by
  if h : p < 69632 then
    if h : p < 67584 then
      if h : p < 66560 then
        if h : p < 66048 then
          exact allRange20_at (by omega) chunk20_128 (by omega)
        else
          exact allRange20_at (by omega) chunk20_129 (by omega)
      else
        if h : p < 67072 then
          exact allRange20_at (by omega) chunk20_130 (by omega)
        else
          exact allRange20_at (by omega) chunk20_131 (by omega)
    else
      if h : p < 68608 then
        if h : p < 68096 then
          exact allRange20_at (by omega) chunk20_132 (by omega)
        else
          exact allRange20_at (by omega) chunk20_133 (by omega)
      else
        if h : p < 69120 then
          exact allRange20_at (by omega) chunk20_134 (by omega)
        else
          exact allRange20_at (by omega) chunk20_135 (by omega)
  else
    if h : p < 71680 then
      if h : p < 70656 then
        if h : p < 70144 then
          exact allRange20_at (by omega) chunk20_136 (by omega)
        else
          exact allRange20_at (by omega) chunk20_137 (by omega)
      else
        if h : p < 71168 then
          exact allRange20_at (by omega) chunk20_138 (by omega)
        else
          exact allRange20_at (by omega) chunk20_139 (by omega)
    else
      if h : p < 72704 then
        if h : p < 72192 then
          exact allRange20_at (by omega) chunk20_140 (by omega)
        else
          exact allRange20_at (by omega) chunk20_141 (by omega)
      else
        if h : p < 73216 then
          exact allRange20_at (by omega) chunk20_142 (by omega)
        else
          exact allRange20_at (by omega) chunk20_143 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
