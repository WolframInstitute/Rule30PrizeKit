module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 26). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_400 : allRange20 prefixBlockOK20 204800 512 = true := by decide +kernel
theorem chunk20_401 : allRange20 prefixBlockOK20 205312 512 = true := by decide +kernel
theorem chunk20_402 : allRange20 prefixBlockOK20 205824 512 = true := by decide +kernel
theorem chunk20_403 : allRange20 prefixBlockOK20 206336 512 = true := by decide +kernel
theorem chunk20_404 : allRange20 prefixBlockOK20 206848 512 = true := by decide +kernel
theorem chunk20_405 : allRange20 prefixBlockOK20 207360 512 = true := by decide +kernel
theorem chunk20_406 : allRange20 prefixBlockOK20 207872 512 = true := by decide +kernel
theorem chunk20_407 : allRange20 prefixBlockOK20 208384 512 = true := by decide +kernel
theorem chunk20_408 : allRange20 prefixBlockOK20 208896 512 = true := by decide +kernel
theorem chunk20_409 : allRange20 prefixBlockOK20 209408 512 = true := by decide +kernel
theorem chunk20_410 : allRange20 prefixBlockOK20 209920 512 = true := by decide +kernel
theorem chunk20_411 : allRange20 prefixBlockOK20 210432 512 = true := by decide +kernel
theorem chunk20_412 : allRange20 prefixBlockOK20 210944 512 = true := by decide +kernel
theorem chunk20_413 : allRange20 prefixBlockOK20 211456 512 = true := by decide +kernel
theorem chunk20_414 : allRange20 prefixBlockOK20 211968 512 = true := by decide +kernel
theorem chunk20_415 : allRange20 prefixBlockOK20 212480 512 = true := by decide +kernel

theorem shard20_25 {p : Nat} (hlo : 204800 ≤ p) (hhi : p < 212992) : prefixBlockOK20 p = true := by
  if h : p < 208896 then
    if h : p < 206848 then
      if h : p < 205824 then
        if h : p < 205312 then
          exact allRange20_at (by omega) chunk20_400 (by omega)
        else
          exact allRange20_at (by omega) chunk20_401 (by omega)
      else
        if h : p < 206336 then
          exact allRange20_at (by omega) chunk20_402 (by omega)
        else
          exact allRange20_at (by omega) chunk20_403 (by omega)
    else
      if h : p < 207872 then
        if h : p < 207360 then
          exact allRange20_at (by omega) chunk20_404 (by omega)
        else
          exact allRange20_at (by omega) chunk20_405 (by omega)
      else
        if h : p < 208384 then
          exact allRange20_at (by omega) chunk20_406 (by omega)
        else
          exact allRange20_at (by omega) chunk20_407 (by omega)
  else
    if h : p < 210944 then
      if h : p < 209920 then
        if h : p < 209408 then
          exact allRange20_at (by omega) chunk20_408 (by omega)
        else
          exact allRange20_at (by omega) chunk20_409 (by omega)
      else
        if h : p < 210432 then
          exact allRange20_at (by omega) chunk20_410 (by omega)
        else
          exact allRange20_at (by omega) chunk20_411 (by omega)
    else
      if h : p < 211968 then
        if h : p < 211456 then
          exact allRange20_at (by omega) chunk20_412 (by omega)
        else
          exact allRange20_at (by omega) chunk20_413 (by omega)
      else
        if h : p < 212480 then
          exact allRange20_at (by omega) chunk20_414 (by omega)
        else
          exact allRange20_at (by omega) chunk20_415 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
