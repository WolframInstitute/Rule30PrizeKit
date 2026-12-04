module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 8). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_112 : allRange20 prefixBlockOK20 57344 512 = true := by decide +kernel
theorem chunk20_113 : allRange20 prefixBlockOK20 57856 512 = true := by decide +kernel
theorem chunk20_114 : allRange20 prefixBlockOK20 58368 512 = true := by decide +kernel
theorem chunk20_115 : allRange20 prefixBlockOK20 58880 512 = true := by decide +kernel
theorem chunk20_116 : allRange20 prefixBlockOK20 59392 512 = true := by decide +kernel
theorem chunk20_117 : allRange20 prefixBlockOK20 59904 512 = true := by decide +kernel
theorem chunk20_118 : allRange20 prefixBlockOK20 60416 512 = true := by decide +kernel
theorem chunk20_119 : allRange20 prefixBlockOK20 60928 512 = true := by decide +kernel
theorem chunk20_120 : allRange20 prefixBlockOK20 61440 512 = true := by decide +kernel
theorem chunk20_121 : allRange20 prefixBlockOK20 61952 512 = true := by decide +kernel
theorem chunk20_122 : allRange20 prefixBlockOK20 62464 512 = true := by decide +kernel
theorem chunk20_123 : allRange20 prefixBlockOK20 62976 512 = true := by decide +kernel
theorem chunk20_124 : allRange20 prefixBlockOK20 63488 512 = true := by decide +kernel
theorem chunk20_125 : allRange20 prefixBlockOK20 64000 512 = true := by decide +kernel
theorem chunk20_126 : allRange20 prefixBlockOK20 64512 512 = true := by decide +kernel
theorem chunk20_127 : allRange20 prefixBlockOK20 65024 512 = true := by decide +kernel

theorem shard20_7 {p : Nat} (hlo : 57344 ≤ p) (hhi : p < 65536) : prefixBlockOK20 p = true := by
  if h : p < 61440 then
    if h : p < 59392 then
      if h : p < 58368 then
        if h : p < 57856 then
          exact allRange20_at (by omega) chunk20_112 (by omega)
        else
          exact allRange20_at (by omega) chunk20_113 (by omega)
      else
        if h : p < 58880 then
          exact allRange20_at (by omega) chunk20_114 (by omega)
        else
          exact allRange20_at (by omega) chunk20_115 (by omega)
    else
      if h : p < 60416 then
        if h : p < 59904 then
          exact allRange20_at (by omega) chunk20_116 (by omega)
        else
          exact allRange20_at (by omega) chunk20_117 (by omega)
      else
        if h : p < 60928 then
          exact allRange20_at (by omega) chunk20_118 (by omega)
        else
          exact allRange20_at (by omega) chunk20_119 (by omega)
  else
    if h : p < 63488 then
      if h : p < 62464 then
        if h : p < 61952 then
          exact allRange20_at (by omega) chunk20_120 (by omega)
        else
          exact allRange20_at (by omega) chunk20_121 (by omega)
      else
        if h : p < 62976 then
          exact allRange20_at (by omega) chunk20_122 (by omega)
        else
          exact allRange20_at (by omega) chunk20_123 (by omega)
    else
      if h : p < 64512 then
        if h : p < 64000 then
          exact allRange20_at (by omega) chunk20_124 (by omega)
        else
          exact allRange20_at (by omega) chunk20_125 (by omega)
      else
        if h : p < 65024 then
          exact allRange20_at (by omega) chunk20_126 (by omega)
        else
          exact allRange20_at (by omega) chunk20_127 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
