module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 30). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_464 : allRange20 prefixBlockOK20 237568 512 = true := by decide +kernel
theorem chunk20_465 : allRange20 prefixBlockOK20 238080 512 = true := by decide +kernel
theorem chunk20_466 : allRange20 prefixBlockOK20 238592 512 = true := by decide +kernel
theorem chunk20_467 : allRange20 prefixBlockOK20 239104 512 = true := by decide +kernel
theorem chunk20_468 : allRange20 prefixBlockOK20 239616 512 = true := by decide +kernel
theorem chunk20_469 : allRange20 prefixBlockOK20 240128 512 = true := by decide +kernel
theorem chunk20_470 : allRange20 prefixBlockOK20 240640 512 = true := by decide +kernel
theorem chunk20_471 : allRange20 prefixBlockOK20 241152 512 = true := by decide +kernel
theorem chunk20_472 : allRange20 prefixBlockOK20 241664 512 = true := by decide +kernel
theorem chunk20_473 : allRange20 prefixBlockOK20 242176 512 = true := by decide +kernel
theorem chunk20_474 : allRange20 prefixBlockOK20 242688 512 = true := by decide +kernel
theorem chunk20_475 : allRange20 prefixBlockOK20 243200 512 = true := by decide +kernel
theorem chunk20_476 : allRange20 prefixBlockOK20 243712 512 = true := by decide +kernel
theorem chunk20_477 : allRange20 prefixBlockOK20 244224 512 = true := by decide +kernel
theorem chunk20_478 : allRange20 prefixBlockOK20 244736 512 = true := by decide +kernel
theorem chunk20_479 : allRange20 prefixBlockOK20 245248 512 = true := by decide +kernel

theorem shard20_29 {p : Nat} (hlo : 237568 ≤ p) (hhi : p < 245760) : prefixBlockOK20 p = true := by
  if h : p < 241664 then
    if h : p < 239616 then
      if h : p < 238592 then
        if h : p < 238080 then
          exact allRange20_at (by omega) chunk20_464 (by omega)
        else
          exact allRange20_at (by omega) chunk20_465 (by omega)
      else
        if h : p < 239104 then
          exact allRange20_at (by omega) chunk20_466 (by omega)
        else
          exact allRange20_at (by omega) chunk20_467 (by omega)
    else
      if h : p < 240640 then
        if h : p < 240128 then
          exact allRange20_at (by omega) chunk20_468 (by omega)
        else
          exact allRange20_at (by omega) chunk20_469 (by omega)
      else
        if h : p < 241152 then
          exact allRange20_at (by omega) chunk20_470 (by omega)
        else
          exact allRange20_at (by omega) chunk20_471 (by omega)
  else
    if h : p < 243712 then
      if h : p < 242688 then
        if h : p < 242176 then
          exact allRange20_at (by omega) chunk20_472 (by omega)
        else
          exact allRange20_at (by omega) chunk20_473 (by omega)
      else
        if h : p < 243200 then
          exact allRange20_at (by omega) chunk20_474 (by omega)
        else
          exact allRange20_at (by omega) chunk20_475 (by omega)
    else
      if h : p < 244736 then
        if h : p < 244224 then
          exact allRange20_at (by omega) chunk20_476 (by omega)
        else
          exact allRange20_at (by omega) chunk20_477 (by omega)
      else
        if h : p < 245248 then
          exact allRange20_at (by omega) chunk20_478 (by omega)
        else
          exact allRange20_at (by omega) chunk20_479 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
