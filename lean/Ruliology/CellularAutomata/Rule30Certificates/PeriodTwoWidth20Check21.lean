module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 22). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_336 : allRange20 prefixBlockOK20 172032 512 = true := by decide +kernel
theorem chunk20_337 : allRange20 prefixBlockOK20 172544 512 = true := by decide +kernel
theorem chunk20_338 : allRange20 prefixBlockOK20 173056 512 = true := by decide +kernel
theorem chunk20_339 : allRange20 prefixBlockOK20 173568 512 = true := by decide +kernel
theorem chunk20_340 : allRange20 prefixBlockOK20 174080 512 = true := by decide +kernel
theorem chunk20_341 : allRange20 prefixBlockOK20 174592 512 = true := by decide +kernel
theorem chunk20_342 : allRange20 prefixBlockOK20 175104 512 = true := by decide +kernel
theorem chunk20_343 : allRange20 prefixBlockOK20 175616 512 = true := by decide +kernel
theorem chunk20_344 : allRange20 prefixBlockOK20 176128 512 = true := by decide +kernel
theorem chunk20_345 : allRange20 prefixBlockOK20 176640 512 = true := by decide +kernel
theorem chunk20_346 : allRange20 prefixBlockOK20 177152 512 = true := by decide +kernel
theorem chunk20_347 : allRange20 prefixBlockOK20 177664 512 = true := by decide +kernel
theorem chunk20_348 : allRange20 prefixBlockOK20 178176 512 = true := by decide +kernel
theorem chunk20_349 : allRange20 prefixBlockOK20 178688 512 = true := by decide +kernel
theorem chunk20_350 : allRange20 prefixBlockOK20 179200 512 = true := by decide +kernel
theorem chunk20_351 : allRange20 prefixBlockOK20 179712 512 = true := by decide +kernel

theorem shard20_21 {p : Nat} (hlo : 172032 ≤ p) (hhi : p < 180224) : prefixBlockOK20 p = true := by
  if h : p < 176128 then
    if h : p < 174080 then
      if h : p < 173056 then
        if h : p < 172544 then
          exact allRange20_at (by omega) chunk20_336 (by omega)
        else
          exact allRange20_at (by omega) chunk20_337 (by omega)
      else
        if h : p < 173568 then
          exact allRange20_at (by omega) chunk20_338 (by omega)
        else
          exact allRange20_at (by omega) chunk20_339 (by omega)
    else
      if h : p < 175104 then
        if h : p < 174592 then
          exact allRange20_at (by omega) chunk20_340 (by omega)
        else
          exact allRange20_at (by omega) chunk20_341 (by omega)
      else
        if h : p < 175616 then
          exact allRange20_at (by omega) chunk20_342 (by omega)
        else
          exact allRange20_at (by omega) chunk20_343 (by omega)
  else
    if h : p < 178176 then
      if h : p < 177152 then
        if h : p < 176640 then
          exact allRange20_at (by omega) chunk20_344 (by omega)
        else
          exact allRange20_at (by omega) chunk20_345 (by omega)
      else
        if h : p < 177664 then
          exact allRange20_at (by omega) chunk20_346 (by omega)
        else
          exact allRange20_at (by omega) chunk20_347 (by omega)
    else
      if h : p < 179200 then
        if h : p < 178688 then
          exact allRange20_at (by omega) chunk20_348 (by omega)
        else
          exact allRange20_at (by omega) chunk20_349 (by omega)
      else
        if h : p < 179712 then
          exact allRange20_at (by omega) chunk20_350 (by omega)
        else
          exact allRange20_at (by omega) chunk20_351 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
