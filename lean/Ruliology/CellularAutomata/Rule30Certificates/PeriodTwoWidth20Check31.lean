module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 32). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_496 : allRange20 prefixBlockOK20 253952 512 = true := by decide +kernel
theorem chunk20_497 : allRange20 prefixBlockOK20 254464 512 = true := by decide +kernel
theorem chunk20_498 : allRange20 prefixBlockOK20 254976 512 = true := by decide +kernel
theorem chunk20_499 : allRange20 prefixBlockOK20 255488 512 = true := by decide +kernel
theorem chunk20_500 : allRange20 prefixBlockOK20 256000 512 = true := by decide +kernel
theorem chunk20_501 : allRange20 prefixBlockOK20 256512 512 = true := by decide +kernel
theorem chunk20_502 : allRange20 prefixBlockOK20 257024 512 = true := by decide +kernel
theorem chunk20_503 : allRange20 prefixBlockOK20 257536 512 = true := by decide +kernel
theorem chunk20_504 : allRange20 prefixBlockOK20 258048 512 = true := by decide +kernel
theorem chunk20_505 : allRange20 prefixBlockOK20 258560 512 = true := by decide +kernel
theorem chunk20_506 : allRange20 prefixBlockOK20 259072 512 = true := by decide +kernel
theorem chunk20_507 : allRange20 prefixBlockOK20 259584 512 = true := by decide +kernel
theorem chunk20_508 : allRange20 prefixBlockOK20 260096 512 = true := by decide +kernel
theorem chunk20_509 : allRange20 prefixBlockOK20 260608 512 = true := by decide +kernel
theorem chunk20_510 : allRange20 prefixBlockOK20 261120 512 = true := by decide +kernel
theorem chunk20_511 : allRange20 prefixBlockOK20 261632 512 = true := by decide +kernel

theorem shard20_31 {p : Nat} (hlo : 253952 ≤ p) (hhi : p < 262144) : prefixBlockOK20 p = true := by
  if h : p < 258048 then
    if h : p < 256000 then
      if h : p < 254976 then
        if h : p < 254464 then
          exact allRange20_at (by omega) chunk20_496 (by omega)
        else
          exact allRange20_at (by omega) chunk20_497 (by omega)
      else
        if h : p < 255488 then
          exact allRange20_at (by omega) chunk20_498 (by omega)
        else
          exact allRange20_at (by omega) chunk20_499 (by omega)
    else
      if h : p < 257024 then
        if h : p < 256512 then
          exact allRange20_at (by omega) chunk20_500 (by omega)
        else
          exact allRange20_at (by omega) chunk20_501 (by omega)
      else
        if h : p < 257536 then
          exact allRange20_at (by omega) chunk20_502 (by omega)
        else
          exact allRange20_at (by omega) chunk20_503 (by omega)
  else
    if h : p < 260096 then
      if h : p < 259072 then
        if h : p < 258560 then
          exact allRange20_at (by omega) chunk20_504 (by omega)
        else
          exact allRange20_at (by omega) chunk20_505 (by omega)
      else
        if h : p < 259584 then
          exact allRange20_at (by omega) chunk20_506 (by omega)
        else
          exact allRange20_at (by omega) chunk20_507 (by omega)
    else
      if h : p < 261120 then
        if h : p < 260608 then
          exact allRange20_at (by omega) chunk20_508 (by omega)
        else
          exact allRange20_at (by omega) chunk20_509 (by omega)
      else
        if h : p < 261632 then
          exact allRange20_at (by omega) chunk20_510 (by omega)
        else
          exact allRange20_at (by omega) chunk20_511 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
