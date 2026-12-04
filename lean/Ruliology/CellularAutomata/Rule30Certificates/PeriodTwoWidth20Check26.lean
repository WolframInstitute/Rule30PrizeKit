module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 27). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_416 : allRange20 prefixBlockOK20 212992 512 = true := by decide +kernel
theorem chunk20_417 : allRange20 prefixBlockOK20 213504 512 = true := by decide +kernel
theorem chunk20_418 : allRange20 prefixBlockOK20 214016 512 = true := by decide +kernel
theorem chunk20_419 : allRange20 prefixBlockOK20 214528 512 = true := by decide +kernel
theorem chunk20_420 : allRange20 prefixBlockOK20 215040 512 = true := by decide +kernel
theorem chunk20_421 : allRange20 prefixBlockOK20 215552 512 = true := by decide +kernel
theorem chunk20_422 : allRange20 prefixBlockOK20 216064 512 = true := by decide +kernel
theorem chunk20_423 : allRange20 prefixBlockOK20 216576 512 = true := by decide +kernel
theorem chunk20_424 : allRange20 prefixBlockOK20 217088 512 = true := by decide +kernel
theorem chunk20_425 : allRange20 prefixBlockOK20 217600 512 = true := by decide +kernel
theorem chunk20_426 : allRange20 prefixBlockOK20 218112 512 = true := by decide +kernel
theorem chunk20_427 : allRange20 prefixBlockOK20 218624 512 = true := by decide +kernel
theorem chunk20_428 : allRange20 prefixBlockOK20 219136 512 = true := by decide +kernel
theorem chunk20_429 : allRange20 prefixBlockOK20 219648 512 = true := by decide +kernel
theorem chunk20_430 : allRange20 prefixBlockOK20 220160 512 = true := by decide +kernel
theorem chunk20_431 : allRange20 prefixBlockOK20 220672 512 = true := by decide +kernel

theorem shard20_26 {p : Nat} (hlo : 212992 ≤ p) (hhi : p < 221184) : prefixBlockOK20 p = true := by
  if h : p < 217088 then
    if h : p < 215040 then
      if h : p < 214016 then
        if h : p < 213504 then
          exact allRange20_at (by omega) chunk20_416 (by omega)
        else
          exact allRange20_at (by omega) chunk20_417 (by omega)
      else
        if h : p < 214528 then
          exact allRange20_at (by omega) chunk20_418 (by omega)
        else
          exact allRange20_at (by omega) chunk20_419 (by omega)
    else
      if h : p < 216064 then
        if h : p < 215552 then
          exact allRange20_at (by omega) chunk20_420 (by omega)
        else
          exact allRange20_at (by omega) chunk20_421 (by omega)
      else
        if h : p < 216576 then
          exact allRange20_at (by omega) chunk20_422 (by omega)
        else
          exact allRange20_at (by omega) chunk20_423 (by omega)
  else
    if h : p < 219136 then
      if h : p < 218112 then
        if h : p < 217600 then
          exact allRange20_at (by omega) chunk20_424 (by omega)
        else
          exact allRange20_at (by omega) chunk20_425 (by omega)
      else
        if h : p < 218624 then
          exact allRange20_at (by omega) chunk20_426 (by omega)
        else
          exact allRange20_at (by omega) chunk20_427 (by omega)
    else
      if h : p < 220160 then
        if h : p < 219648 then
          exact allRange20_at (by omega) chunk20_428 (by omega)
        else
          exact allRange20_at (by omega) chunk20_429 (by omega)
      else
        if h : p < 220672 then
          exact allRange20_at (by omega) chunk20_430 (by omega)
        else
          exact allRange20_at (by omega) chunk20_431 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
