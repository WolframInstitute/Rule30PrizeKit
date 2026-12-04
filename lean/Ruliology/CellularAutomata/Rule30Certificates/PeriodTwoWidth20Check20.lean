module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 21). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_320 : allRange20 prefixBlockOK20 163840 512 = true := by decide +kernel
theorem chunk20_321 : allRange20 prefixBlockOK20 164352 512 = true := by decide +kernel
theorem chunk20_322 : allRange20 prefixBlockOK20 164864 512 = true := by decide +kernel
theorem chunk20_323 : allRange20 prefixBlockOK20 165376 512 = true := by decide +kernel
theorem chunk20_324 : allRange20 prefixBlockOK20 165888 512 = true := by decide +kernel
theorem chunk20_325 : allRange20 prefixBlockOK20 166400 512 = true := by decide +kernel
theorem chunk20_326 : allRange20 prefixBlockOK20 166912 512 = true := by decide +kernel
theorem chunk20_327 : allRange20 prefixBlockOK20 167424 512 = true := by decide +kernel
theorem chunk20_328 : allRange20 prefixBlockOK20 167936 512 = true := by decide +kernel
theorem chunk20_329 : allRange20 prefixBlockOK20 168448 512 = true := by decide +kernel
theorem chunk20_330 : allRange20 prefixBlockOK20 168960 512 = true := by decide +kernel
theorem chunk20_331 : allRange20 prefixBlockOK20 169472 512 = true := by decide +kernel
theorem chunk20_332 : allRange20 prefixBlockOK20 169984 512 = true := by decide +kernel
theorem chunk20_333 : allRange20 prefixBlockOK20 170496 512 = true := by decide +kernel
theorem chunk20_334 : allRange20 prefixBlockOK20 171008 512 = true := by decide +kernel
theorem chunk20_335 : allRange20 prefixBlockOK20 171520 512 = true := by decide +kernel

theorem shard20_20 {p : Nat} (hlo : 163840 ≤ p) (hhi : p < 172032) : prefixBlockOK20 p = true := by
  if h : p < 167936 then
    if h : p < 165888 then
      if h : p < 164864 then
        if h : p < 164352 then
          exact allRange20_at (by omega) chunk20_320 (by omega)
        else
          exact allRange20_at (by omega) chunk20_321 (by omega)
      else
        if h : p < 165376 then
          exact allRange20_at (by omega) chunk20_322 (by omega)
        else
          exact allRange20_at (by omega) chunk20_323 (by omega)
    else
      if h : p < 166912 then
        if h : p < 166400 then
          exact allRange20_at (by omega) chunk20_324 (by omega)
        else
          exact allRange20_at (by omega) chunk20_325 (by omega)
      else
        if h : p < 167424 then
          exact allRange20_at (by omega) chunk20_326 (by omega)
        else
          exact allRange20_at (by omega) chunk20_327 (by omega)
  else
    if h : p < 169984 then
      if h : p < 168960 then
        if h : p < 168448 then
          exact allRange20_at (by omega) chunk20_328 (by omega)
        else
          exact allRange20_at (by omega) chunk20_329 (by omega)
      else
        if h : p < 169472 then
          exact allRange20_at (by omega) chunk20_330 (by omega)
        else
          exact allRange20_at (by omega) chunk20_331 (by omega)
    else
      if h : p < 171008 then
        if h : p < 170496 then
          exact allRange20_at (by omega) chunk20_332 (by omega)
        else
          exact allRange20_at (by omega) chunk20_333 (by omega)
      else
        if h : p < 171520 then
          exact allRange20_at (by omega) chunk20_334 (by omega)
        else
          exact allRange20_at (by omega) chunk20_335 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
