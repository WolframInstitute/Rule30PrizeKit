module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 18). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_272 : allRange20 prefixBlockOK20 139264 512 = true := by decide +kernel
theorem chunk20_273 : allRange20 prefixBlockOK20 139776 512 = true := by decide +kernel
theorem chunk20_274 : allRange20 prefixBlockOK20 140288 512 = true := by decide +kernel
theorem chunk20_275 : allRange20 prefixBlockOK20 140800 512 = true := by decide +kernel
theorem chunk20_276 : allRange20 prefixBlockOK20 141312 512 = true := by decide +kernel
theorem chunk20_277 : allRange20 prefixBlockOK20 141824 512 = true := by decide +kernel
theorem chunk20_278 : allRange20 prefixBlockOK20 142336 512 = true := by decide +kernel
theorem chunk20_279 : allRange20 prefixBlockOK20 142848 512 = true := by decide +kernel
theorem chunk20_280 : allRange20 prefixBlockOK20 143360 512 = true := by decide +kernel
theorem chunk20_281 : allRange20 prefixBlockOK20 143872 512 = true := by decide +kernel
theorem chunk20_282 : allRange20 prefixBlockOK20 144384 512 = true := by decide +kernel
theorem chunk20_283 : allRange20 prefixBlockOK20 144896 512 = true := by decide +kernel
theorem chunk20_284 : allRange20 prefixBlockOK20 145408 512 = true := by decide +kernel
theorem chunk20_285 : allRange20 prefixBlockOK20 145920 512 = true := by decide +kernel
theorem chunk20_286 : allRange20 prefixBlockOK20 146432 512 = true := by decide +kernel
theorem chunk20_287 : allRange20 prefixBlockOK20 146944 512 = true := by decide +kernel

theorem shard20_17 {p : Nat} (hlo : 139264 ≤ p) (hhi : p < 147456) : prefixBlockOK20 p = true := by
  if h : p < 143360 then
    if h : p < 141312 then
      if h : p < 140288 then
        if h : p < 139776 then
          exact allRange20_at (by omega) chunk20_272 (by omega)
        else
          exact allRange20_at (by omega) chunk20_273 (by omega)
      else
        if h : p < 140800 then
          exact allRange20_at (by omega) chunk20_274 (by omega)
        else
          exact allRange20_at (by omega) chunk20_275 (by omega)
    else
      if h : p < 142336 then
        if h : p < 141824 then
          exact allRange20_at (by omega) chunk20_276 (by omega)
        else
          exact allRange20_at (by omega) chunk20_277 (by omega)
      else
        if h : p < 142848 then
          exact allRange20_at (by omega) chunk20_278 (by omega)
        else
          exact allRange20_at (by omega) chunk20_279 (by omega)
  else
    if h : p < 145408 then
      if h : p < 144384 then
        if h : p < 143872 then
          exact allRange20_at (by omega) chunk20_280 (by omega)
        else
          exact allRange20_at (by omega) chunk20_281 (by omega)
      else
        if h : p < 144896 then
          exact allRange20_at (by omega) chunk20_282 (by omega)
        else
          exact allRange20_at (by omega) chunk20_283 (by omega)
    else
      if h : p < 146432 then
        if h : p < 145920 then
          exact allRange20_at (by omega) chunk20_284 (by omega)
        else
          exact allRange20_at (by omega) chunk20_285 (by omega)
      else
        if h : p < 146944 then
          exact allRange20_at (by omega) chunk20_286 (by omega)
        else
          exact allRange20_at (by omega) chunk20_287 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
