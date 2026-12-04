module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 23). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_352 : allRange20 prefixBlockOK20 180224 512 = true := by decide +kernel
theorem chunk20_353 : allRange20 prefixBlockOK20 180736 512 = true := by decide +kernel
theorem chunk20_354 : allRange20 prefixBlockOK20 181248 512 = true := by decide +kernel
theorem chunk20_355 : allRange20 prefixBlockOK20 181760 512 = true := by decide +kernel
theorem chunk20_356 : allRange20 prefixBlockOK20 182272 512 = true := by decide +kernel
theorem chunk20_357 : allRange20 prefixBlockOK20 182784 512 = true := by decide +kernel
theorem chunk20_358 : allRange20 prefixBlockOK20 183296 512 = true := by decide +kernel
theorem chunk20_359 : allRange20 prefixBlockOK20 183808 512 = true := by decide +kernel
theorem chunk20_360 : allRange20 prefixBlockOK20 184320 512 = true := by decide +kernel
theorem chunk20_361 : allRange20 prefixBlockOK20 184832 512 = true := by decide +kernel
theorem chunk20_362 : allRange20 prefixBlockOK20 185344 512 = true := by decide +kernel
theorem chunk20_363 : allRange20 prefixBlockOK20 185856 512 = true := by decide +kernel
theorem chunk20_364 : allRange20 prefixBlockOK20 186368 512 = true := by decide +kernel
theorem chunk20_365 : allRange20 prefixBlockOK20 186880 512 = true := by decide +kernel
theorem chunk20_366 : allRange20 prefixBlockOK20 187392 512 = true := by decide +kernel
theorem chunk20_367 : allRange20 prefixBlockOK20 187904 512 = true := by decide +kernel

theorem shard20_22 {p : Nat} (hlo : 180224 ≤ p) (hhi : p < 188416) : prefixBlockOK20 p = true := by
  if h : p < 184320 then
    if h : p < 182272 then
      if h : p < 181248 then
        if h : p < 180736 then
          exact allRange20_at (by omega) chunk20_352 (by omega)
        else
          exact allRange20_at (by omega) chunk20_353 (by omega)
      else
        if h : p < 181760 then
          exact allRange20_at (by omega) chunk20_354 (by omega)
        else
          exact allRange20_at (by omega) chunk20_355 (by omega)
    else
      if h : p < 183296 then
        if h : p < 182784 then
          exact allRange20_at (by omega) chunk20_356 (by omega)
        else
          exact allRange20_at (by omega) chunk20_357 (by omega)
      else
        if h : p < 183808 then
          exact allRange20_at (by omega) chunk20_358 (by omega)
        else
          exact allRange20_at (by omega) chunk20_359 (by omega)
  else
    if h : p < 186368 then
      if h : p < 185344 then
        if h : p < 184832 then
          exact allRange20_at (by omega) chunk20_360 (by omega)
        else
          exact allRange20_at (by omega) chunk20_361 (by omega)
      else
        if h : p < 185856 then
          exact allRange20_at (by omega) chunk20_362 (by omega)
        else
          exact allRange20_at (by omega) chunk20_363 (by omega)
    else
      if h : p < 187392 then
        if h : p < 186880 then
          exact allRange20_at (by omega) chunk20_364 (by omega)
        else
          exact allRange20_at (by omega) chunk20_365 (by omega)
      else
        if h : p < 187904 then
          exact allRange20_at (by omega) chunk20_366 (by omega)
        else
          exact allRange20_at (by omega) chunk20_367 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
