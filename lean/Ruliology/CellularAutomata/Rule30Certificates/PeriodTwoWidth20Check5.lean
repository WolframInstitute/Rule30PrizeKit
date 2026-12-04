module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 6). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_80 : allRange20 prefixBlockOK20 40960 512 = true := by decide +kernel
theorem chunk20_81 : allRange20 prefixBlockOK20 41472 512 = true := by decide +kernel
theorem chunk20_82 : allRange20 prefixBlockOK20 41984 512 = true := by decide +kernel
theorem chunk20_83 : allRange20 prefixBlockOK20 42496 512 = true := by decide +kernel
theorem chunk20_84 : allRange20 prefixBlockOK20 43008 512 = true := by decide +kernel
theorem chunk20_85 : allRange20 prefixBlockOK20 43520 512 = true := by decide +kernel
theorem chunk20_86 : allRange20 prefixBlockOK20 44032 512 = true := by decide +kernel
theorem chunk20_87 : allRange20 prefixBlockOK20 44544 512 = true := by decide +kernel
theorem chunk20_88 : allRange20 prefixBlockOK20 45056 512 = true := by decide +kernel
theorem chunk20_89 : allRange20 prefixBlockOK20 45568 512 = true := by decide +kernel
theorem chunk20_90 : allRange20 prefixBlockOK20 46080 512 = true := by decide +kernel
theorem chunk20_91 : allRange20 prefixBlockOK20 46592 512 = true := by decide +kernel
theorem chunk20_92 : allRange20 prefixBlockOK20 47104 512 = true := by decide +kernel
theorem chunk20_93 : allRange20 prefixBlockOK20 47616 512 = true := by decide +kernel
theorem chunk20_94 : allRange20 prefixBlockOK20 48128 512 = true := by decide +kernel
theorem chunk20_95 : allRange20 prefixBlockOK20 48640 512 = true := by decide +kernel

theorem shard20_5 {p : Nat} (hlo : 40960 ≤ p) (hhi : p < 49152) : prefixBlockOK20 p = true := by
  if h : p < 45056 then
    if h : p < 43008 then
      if h : p < 41984 then
        if h : p < 41472 then
          exact allRange20_at (by omega) chunk20_80 (by omega)
        else
          exact allRange20_at (by omega) chunk20_81 (by omega)
      else
        if h : p < 42496 then
          exact allRange20_at (by omega) chunk20_82 (by omega)
        else
          exact allRange20_at (by omega) chunk20_83 (by omega)
    else
      if h : p < 44032 then
        if h : p < 43520 then
          exact allRange20_at (by omega) chunk20_84 (by omega)
        else
          exact allRange20_at (by omega) chunk20_85 (by omega)
      else
        if h : p < 44544 then
          exact allRange20_at (by omega) chunk20_86 (by omega)
        else
          exact allRange20_at (by omega) chunk20_87 (by omega)
  else
    if h : p < 47104 then
      if h : p < 46080 then
        if h : p < 45568 then
          exact allRange20_at (by omega) chunk20_88 (by omega)
        else
          exact allRange20_at (by omega) chunk20_89 (by omega)
      else
        if h : p < 46592 then
          exact allRange20_at (by omega) chunk20_90 (by omega)
        else
          exact allRange20_at (by omega) chunk20_91 (by omega)
    else
      if h : p < 48128 then
        if h : p < 47616 then
          exact allRange20_at (by omega) chunk20_92 (by omega)
        else
          exact allRange20_at (by omega) chunk20_93 (by omega)
      else
        if h : p < 48640 then
          exact allRange20_at (by omega) chunk20_94 (by omega)
        else
          exact allRange20_at (by omega) chunk20_95 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
