module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 20). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_304 : allRange20 prefixBlockOK20 155648 512 = true := by decide +kernel
theorem chunk20_305 : allRange20 prefixBlockOK20 156160 512 = true := by decide +kernel
theorem chunk20_306 : allRange20 prefixBlockOK20 156672 512 = true := by decide +kernel
theorem chunk20_307 : allRange20 prefixBlockOK20 157184 512 = true := by decide +kernel
theorem chunk20_308 : allRange20 prefixBlockOK20 157696 512 = true := by decide +kernel
theorem chunk20_309 : allRange20 prefixBlockOK20 158208 512 = true := by decide +kernel
theorem chunk20_310 : allRange20 prefixBlockOK20 158720 512 = true := by decide +kernel
theorem chunk20_311 : allRange20 prefixBlockOK20 159232 512 = true := by decide +kernel
theorem chunk20_312 : allRange20 prefixBlockOK20 159744 512 = true := by decide +kernel
theorem chunk20_313 : allRange20 prefixBlockOK20 160256 512 = true := by decide +kernel
theorem chunk20_314 : allRange20 prefixBlockOK20 160768 512 = true := by decide +kernel
theorem chunk20_315 : allRange20 prefixBlockOK20 161280 512 = true := by decide +kernel
theorem chunk20_316 : allRange20 prefixBlockOK20 161792 512 = true := by decide +kernel
theorem chunk20_317 : allRange20 prefixBlockOK20 162304 512 = true := by decide +kernel
theorem chunk20_318 : allRange20 prefixBlockOK20 162816 512 = true := by decide +kernel
theorem chunk20_319 : allRange20 prefixBlockOK20 163328 512 = true := by decide +kernel

theorem shard20_19 {p : Nat} (hlo : 155648 ≤ p) (hhi : p < 163840) : prefixBlockOK20 p = true := by
  if h : p < 159744 then
    if h : p < 157696 then
      if h : p < 156672 then
        if h : p < 156160 then
          exact allRange20_at (by omega) chunk20_304 (by omega)
        else
          exact allRange20_at (by omega) chunk20_305 (by omega)
      else
        if h : p < 157184 then
          exact allRange20_at (by omega) chunk20_306 (by omega)
        else
          exact allRange20_at (by omega) chunk20_307 (by omega)
    else
      if h : p < 158720 then
        if h : p < 158208 then
          exact allRange20_at (by omega) chunk20_308 (by omega)
        else
          exact allRange20_at (by omega) chunk20_309 (by omega)
      else
        if h : p < 159232 then
          exact allRange20_at (by omega) chunk20_310 (by omega)
        else
          exact allRange20_at (by omega) chunk20_311 (by omega)
  else
    if h : p < 161792 then
      if h : p < 160768 then
        if h : p < 160256 then
          exact allRange20_at (by omega) chunk20_312 (by omega)
        else
          exact allRange20_at (by omega) chunk20_313 (by omega)
      else
        if h : p < 161280 then
          exact allRange20_at (by omega) chunk20_314 (by omega)
        else
          exact allRange20_at (by omega) chunk20_315 (by omega)
    else
      if h : p < 162816 then
        if h : p < 162304 then
          exact allRange20_at (by omega) chunk20_316 (by omega)
        else
          exact allRange20_at (by omega) chunk20_317 (by omega)
      else
        if h : p < 163328 then
          exact allRange20_at (by omega) chunk20_318 (by omega)
        else
          exact allRange20_at (by omega) chunk20_319 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
