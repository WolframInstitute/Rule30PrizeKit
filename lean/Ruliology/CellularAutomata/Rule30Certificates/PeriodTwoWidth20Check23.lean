module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 24). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_368 : allRange20 prefixBlockOK20 188416 512 = true := by decide +kernel
theorem chunk20_369 : allRange20 prefixBlockOK20 188928 512 = true := by decide +kernel
theorem chunk20_370 : allRange20 prefixBlockOK20 189440 512 = true := by decide +kernel
theorem chunk20_371 : allRange20 prefixBlockOK20 189952 512 = true := by decide +kernel
theorem chunk20_372 : allRange20 prefixBlockOK20 190464 512 = true := by decide +kernel
theorem chunk20_373 : allRange20 prefixBlockOK20 190976 512 = true := by decide +kernel
theorem chunk20_374 : allRange20 prefixBlockOK20 191488 512 = true := by decide +kernel
theorem chunk20_375 : allRange20 prefixBlockOK20 192000 512 = true := by decide +kernel
theorem chunk20_376 : allRange20 prefixBlockOK20 192512 512 = true := by decide +kernel
theorem chunk20_377 : allRange20 prefixBlockOK20 193024 512 = true := by decide +kernel
theorem chunk20_378 : allRange20 prefixBlockOK20 193536 512 = true := by decide +kernel
theorem chunk20_379 : allRange20 prefixBlockOK20 194048 512 = true := by decide +kernel
theorem chunk20_380 : allRange20 prefixBlockOK20 194560 512 = true := by decide +kernel
theorem chunk20_381 : allRange20 prefixBlockOK20 195072 512 = true := by decide +kernel
theorem chunk20_382 : allRange20 prefixBlockOK20 195584 512 = true := by decide +kernel
theorem chunk20_383 : allRange20 prefixBlockOK20 196096 512 = true := by decide +kernel

theorem shard20_23 {p : Nat} (hlo : 188416 ≤ p) (hhi : p < 196608) : prefixBlockOK20 p = true := by
  if h : p < 192512 then
    if h : p < 190464 then
      if h : p < 189440 then
        if h : p < 188928 then
          exact allRange20_at (by omega) chunk20_368 (by omega)
        else
          exact allRange20_at (by omega) chunk20_369 (by omega)
      else
        if h : p < 189952 then
          exact allRange20_at (by omega) chunk20_370 (by omega)
        else
          exact allRange20_at (by omega) chunk20_371 (by omega)
    else
      if h : p < 191488 then
        if h : p < 190976 then
          exact allRange20_at (by omega) chunk20_372 (by omega)
        else
          exact allRange20_at (by omega) chunk20_373 (by omega)
      else
        if h : p < 192000 then
          exact allRange20_at (by omega) chunk20_374 (by omega)
        else
          exact allRange20_at (by omega) chunk20_375 (by omega)
  else
    if h : p < 194560 then
      if h : p < 193536 then
        if h : p < 193024 then
          exact allRange20_at (by omega) chunk20_376 (by omega)
        else
          exact allRange20_at (by omega) chunk20_377 (by omega)
      else
        if h : p < 194048 then
          exact allRange20_at (by omega) chunk20_378 (by omega)
        else
          exact allRange20_at (by omega) chunk20_379 (by omega)
    else
      if h : p < 195584 then
        if h : p < 195072 then
          exact allRange20_at (by omega) chunk20_380 (by omega)
        else
          exact allRange20_at (by omega) chunk20_381 (by omega)
      else
        if h : p < 196096 then
          exact allRange20_at (by omega) chunk20_382 (by omega)
        else
          exact allRange20_at (by omega) chunk20_383 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
