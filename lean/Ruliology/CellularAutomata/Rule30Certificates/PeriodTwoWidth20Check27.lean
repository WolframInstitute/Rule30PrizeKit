module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 28). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_432 : allRange20 prefixBlockOK20 221184 512 = true := by decide +kernel
theorem chunk20_433 : allRange20 prefixBlockOK20 221696 512 = true := by decide +kernel
theorem chunk20_434 : allRange20 prefixBlockOK20 222208 512 = true := by decide +kernel
theorem chunk20_435 : allRange20 prefixBlockOK20 222720 512 = true := by decide +kernel
theorem chunk20_436 : allRange20 prefixBlockOK20 223232 512 = true := by decide +kernel
theorem chunk20_437 : allRange20 prefixBlockOK20 223744 512 = true := by decide +kernel
theorem chunk20_438 : allRange20 prefixBlockOK20 224256 512 = true := by decide +kernel
theorem chunk20_439 : allRange20 prefixBlockOK20 224768 512 = true := by decide +kernel
theorem chunk20_440 : allRange20 prefixBlockOK20 225280 512 = true := by decide +kernel
theorem chunk20_441 : allRange20 prefixBlockOK20 225792 512 = true := by decide +kernel
theorem chunk20_442 : allRange20 prefixBlockOK20 226304 512 = true := by decide +kernel
theorem chunk20_443 : allRange20 prefixBlockOK20 226816 512 = true := by decide +kernel
theorem chunk20_444 : allRange20 prefixBlockOK20 227328 512 = true := by decide +kernel
theorem chunk20_445 : allRange20 prefixBlockOK20 227840 512 = true := by decide +kernel
theorem chunk20_446 : allRange20 prefixBlockOK20 228352 512 = true := by decide +kernel
theorem chunk20_447 : allRange20 prefixBlockOK20 228864 512 = true := by decide +kernel

theorem shard20_27 {p : Nat} (hlo : 221184 ≤ p) (hhi : p < 229376) : prefixBlockOK20 p = true := by
  if h : p < 225280 then
    if h : p < 223232 then
      if h : p < 222208 then
        if h : p < 221696 then
          exact allRange20_at (by omega) chunk20_432 (by omega)
        else
          exact allRange20_at (by omega) chunk20_433 (by omega)
      else
        if h : p < 222720 then
          exact allRange20_at (by omega) chunk20_434 (by omega)
        else
          exact allRange20_at (by omega) chunk20_435 (by omega)
    else
      if h : p < 224256 then
        if h : p < 223744 then
          exact allRange20_at (by omega) chunk20_436 (by omega)
        else
          exact allRange20_at (by omega) chunk20_437 (by omega)
      else
        if h : p < 224768 then
          exact allRange20_at (by omega) chunk20_438 (by omega)
        else
          exact allRange20_at (by omega) chunk20_439 (by omega)
  else
    if h : p < 227328 then
      if h : p < 226304 then
        if h : p < 225792 then
          exact allRange20_at (by omega) chunk20_440 (by omega)
        else
          exact allRange20_at (by omega) chunk20_441 (by omega)
      else
        if h : p < 226816 then
          exact allRange20_at (by omega) chunk20_442 (by omega)
        else
          exact allRange20_at (by omega) chunk20_443 (by omega)
    else
      if h : p < 228352 then
        if h : p < 227840 then
          exact allRange20_at (by omega) chunk20_444 (by omega)
        else
          exact allRange20_at (by omega) chunk20_445 (by omega)
      else
        if h : p < 228864 then
          exact allRange20_at (by omega) chunk20_446 (by omega)
        else
          exact allRange20_at (by omega) chunk20_447 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
