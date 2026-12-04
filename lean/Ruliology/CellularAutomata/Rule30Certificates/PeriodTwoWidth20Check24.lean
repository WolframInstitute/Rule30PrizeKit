module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 25). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_384 : allRange20 prefixBlockOK20 196608 512 = true := by decide +kernel
theorem chunk20_385 : allRange20 prefixBlockOK20 197120 512 = true := by decide +kernel
theorem chunk20_386 : allRange20 prefixBlockOK20 197632 512 = true := by decide +kernel
theorem chunk20_387 : allRange20 prefixBlockOK20 198144 512 = true := by decide +kernel
theorem chunk20_388 : allRange20 prefixBlockOK20 198656 512 = true := by decide +kernel
theorem chunk20_389 : allRange20 prefixBlockOK20 199168 512 = true := by decide +kernel
theorem chunk20_390 : allRange20 prefixBlockOK20 199680 512 = true := by decide +kernel
theorem chunk20_391 : allRange20 prefixBlockOK20 200192 512 = true := by decide +kernel
theorem chunk20_392 : allRange20 prefixBlockOK20 200704 512 = true := by decide +kernel
theorem chunk20_393 : allRange20 prefixBlockOK20 201216 512 = true := by decide +kernel
theorem chunk20_394 : allRange20 prefixBlockOK20 201728 512 = true := by decide +kernel
theorem chunk20_395 : allRange20 prefixBlockOK20 202240 512 = true := by decide +kernel
theorem chunk20_396 : allRange20 prefixBlockOK20 202752 512 = true := by decide +kernel
theorem chunk20_397 : allRange20 prefixBlockOK20 203264 512 = true := by decide +kernel
theorem chunk20_398 : allRange20 prefixBlockOK20 203776 512 = true := by decide +kernel
theorem chunk20_399 : allRange20 prefixBlockOK20 204288 512 = true := by decide +kernel

theorem shard20_24 {p : Nat} (hlo : 196608 ≤ p) (hhi : p < 204800) : prefixBlockOK20 p = true := by
  if h : p < 200704 then
    if h : p < 198656 then
      if h : p < 197632 then
        if h : p < 197120 then
          exact allRange20_at (by omega) chunk20_384 (by omega)
        else
          exact allRange20_at (by omega) chunk20_385 (by omega)
      else
        if h : p < 198144 then
          exact allRange20_at (by omega) chunk20_386 (by omega)
        else
          exact allRange20_at (by omega) chunk20_387 (by omega)
    else
      if h : p < 199680 then
        if h : p < 199168 then
          exact allRange20_at (by omega) chunk20_388 (by omega)
        else
          exact allRange20_at (by omega) chunk20_389 (by omega)
      else
        if h : p < 200192 then
          exact allRange20_at (by omega) chunk20_390 (by omega)
        else
          exact allRange20_at (by omega) chunk20_391 (by omega)
  else
    if h : p < 202752 then
      if h : p < 201728 then
        if h : p < 201216 then
          exact allRange20_at (by omega) chunk20_392 (by omega)
        else
          exact allRange20_at (by omega) chunk20_393 (by omega)
      else
        if h : p < 202240 then
          exact allRange20_at (by omega) chunk20_394 (by omega)
        else
          exact allRange20_at (by omega) chunk20_395 (by omega)
    else
      if h : p < 203776 then
        if h : p < 203264 then
          exact allRange20_at (by omega) chunk20_396 (by omega)
        else
          exact allRange20_at (by omega) chunk20_397 (by omega)
      else
        if h : p < 204288 then
          exact allRange20_at (by omega) chunk20_398 (by omega)
        else
          exact allRange20_at (by omega) chunk20_399 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
