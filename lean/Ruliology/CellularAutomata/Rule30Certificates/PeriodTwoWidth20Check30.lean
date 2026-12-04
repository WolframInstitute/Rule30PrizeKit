module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 31). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_480 : allRange20 prefixBlockOK20 245760 512 = true := by decide +kernel
theorem chunk20_481 : allRange20 prefixBlockOK20 246272 512 = true := by decide +kernel
theorem chunk20_482 : allRange20 prefixBlockOK20 246784 512 = true := by decide +kernel
theorem chunk20_483 : allRange20 prefixBlockOK20 247296 512 = true := by decide +kernel
theorem chunk20_484 : allRange20 prefixBlockOK20 247808 512 = true := by decide +kernel
theorem chunk20_485 : allRange20 prefixBlockOK20 248320 512 = true := by decide +kernel
theorem chunk20_486 : allRange20 prefixBlockOK20 248832 512 = true := by decide +kernel
theorem chunk20_487 : allRange20 prefixBlockOK20 249344 512 = true := by decide +kernel
theorem chunk20_488 : allRange20 prefixBlockOK20 249856 512 = true := by decide +kernel
theorem chunk20_489 : allRange20 prefixBlockOK20 250368 512 = true := by decide +kernel
theorem chunk20_490 : allRange20 prefixBlockOK20 250880 512 = true := by decide +kernel
theorem chunk20_491 : allRange20 prefixBlockOK20 251392 512 = true := by decide +kernel
theorem chunk20_492 : allRange20 prefixBlockOK20 251904 512 = true := by decide +kernel
theorem chunk20_493 : allRange20 prefixBlockOK20 252416 512 = true := by decide +kernel
theorem chunk20_494 : allRange20 prefixBlockOK20 252928 512 = true := by decide +kernel
theorem chunk20_495 : allRange20 prefixBlockOK20 253440 512 = true := by decide +kernel

theorem shard20_30 {p : Nat} (hlo : 245760 ≤ p) (hhi : p < 253952) : prefixBlockOK20 p = true := by
  if h : p < 249856 then
    if h : p < 247808 then
      if h : p < 246784 then
        if h : p < 246272 then
          exact allRange20_at (by omega) chunk20_480 (by omega)
        else
          exact allRange20_at (by omega) chunk20_481 (by omega)
      else
        if h : p < 247296 then
          exact allRange20_at (by omega) chunk20_482 (by omega)
        else
          exact allRange20_at (by omega) chunk20_483 (by omega)
    else
      if h : p < 248832 then
        if h : p < 248320 then
          exact allRange20_at (by omega) chunk20_484 (by omega)
        else
          exact allRange20_at (by omega) chunk20_485 (by omega)
      else
        if h : p < 249344 then
          exact allRange20_at (by omega) chunk20_486 (by omega)
        else
          exact allRange20_at (by omega) chunk20_487 (by omega)
  else
    if h : p < 251904 then
      if h : p < 250880 then
        if h : p < 250368 then
          exact allRange20_at (by omega) chunk20_488 (by omega)
        else
          exact allRange20_at (by omega) chunk20_489 (by omega)
      else
        if h : p < 251392 then
          exact allRange20_at (by omega) chunk20_490 (by omega)
        else
          exact allRange20_at (by omega) chunk20_491 (by omega)
    else
      if h : p < 252928 then
        if h : p < 252416 then
          exact allRange20_at (by omega) chunk20_492 (by omega)
        else
          exact allRange20_at (by omega) chunk20_493 (by omega)
      else
        if h : p < 253440 then
          exact allRange20_at (by omega) chunk20_494 (by omega)
        else
          exact allRange20_at (by omega) chunk20_495 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
