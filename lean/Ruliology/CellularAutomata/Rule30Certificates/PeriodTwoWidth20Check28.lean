module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 29). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_448 : allRange20 prefixBlockOK20 229376 512 = true := by decide +kernel
theorem chunk20_449 : allRange20 prefixBlockOK20 229888 512 = true := by decide +kernel
theorem chunk20_450 : allRange20 prefixBlockOK20 230400 512 = true := by decide +kernel
theorem chunk20_451 : allRange20 prefixBlockOK20 230912 512 = true := by decide +kernel
theorem chunk20_452 : allRange20 prefixBlockOK20 231424 512 = true := by decide +kernel
theorem chunk20_453 : allRange20 prefixBlockOK20 231936 512 = true := by decide +kernel
theorem chunk20_454 : allRange20 prefixBlockOK20 232448 512 = true := by decide +kernel
theorem chunk20_455 : allRange20 prefixBlockOK20 232960 512 = true := by decide +kernel
theorem chunk20_456 : allRange20 prefixBlockOK20 233472 512 = true := by decide +kernel
theorem chunk20_457 : allRange20 prefixBlockOK20 233984 512 = true := by decide +kernel
theorem chunk20_458 : allRange20 prefixBlockOK20 234496 512 = true := by decide +kernel
theorem chunk20_459 : allRange20 prefixBlockOK20 235008 512 = true := by decide +kernel
theorem chunk20_460 : allRange20 prefixBlockOK20 235520 512 = true := by decide +kernel
theorem chunk20_461 : allRange20 prefixBlockOK20 236032 512 = true := by decide +kernel
theorem chunk20_462 : allRange20 prefixBlockOK20 236544 512 = true := by decide +kernel
theorem chunk20_463 : allRange20 prefixBlockOK20 237056 512 = true := by decide +kernel

theorem shard20_28 {p : Nat} (hlo : 229376 ≤ p) (hhi : p < 237568) : prefixBlockOK20 p = true := by
  if h : p < 233472 then
    if h : p < 231424 then
      if h : p < 230400 then
        if h : p < 229888 then
          exact allRange20_at (by omega) chunk20_448 (by omega)
        else
          exact allRange20_at (by omega) chunk20_449 (by omega)
      else
        if h : p < 230912 then
          exact allRange20_at (by omega) chunk20_450 (by omega)
        else
          exact allRange20_at (by omega) chunk20_451 (by omega)
    else
      if h : p < 232448 then
        if h : p < 231936 then
          exact allRange20_at (by omega) chunk20_452 (by omega)
        else
          exact allRange20_at (by omega) chunk20_453 (by omega)
      else
        if h : p < 232960 then
          exact allRange20_at (by omega) chunk20_454 (by omega)
        else
          exact allRange20_at (by omega) chunk20_455 (by omega)
  else
    if h : p < 235520 then
      if h : p < 234496 then
        if h : p < 233984 then
          exact allRange20_at (by omega) chunk20_456 (by omega)
        else
          exact allRange20_at (by omega) chunk20_457 (by omega)
      else
        if h : p < 235008 then
          exact allRange20_at (by omega) chunk20_458 (by omega)
        else
          exact allRange20_at (by omega) chunk20_459 (by omega)
    else
      if h : p < 236544 then
        if h : p < 236032 then
          exact allRange20_at (by omega) chunk20_460 (by omega)
        else
          exact allRange20_at (by omega) chunk20_461 (by omega)
      else
        if h : p < 237056 then
          exact allRange20_at (by omega) chunk20_462 (by omega)
        else
          exact allRange20_at (by omega) chunk20_463 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
