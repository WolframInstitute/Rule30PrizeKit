module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 19). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_288 : allRange20 prefixBlockOK20 147456 512 = true := by decide +kernel
theorem chunk20_289 : allRange20 prefixBlockOK20 147968 512 = true := by decide +kernel
theorem chunk20_290 : allRange20 prefixBlockOK20 148480 512 = true := by decide +kernel
theorem chunk20_291 : allRange20 prefixBlockOK20 148992 512 = true := by decide +kernel
theorem chunk20_292 : allRange20 prefixBlockOK20 149504 512 = true := by decide +kernel
theorem chunk20_293 : allRange20 prefixBlockOK20 150016 512 = true := by decide +kernel
theorem chunk20_294 : allRange20 prefixBlockOK20 150528 512 = true := by decide +kernel
theorem chunk20_295 : allRange20 prefixBlockOK20 151040 512 = true := by decide +kernel
theorem chunk20_296 : allRange20 prefixBlockOK20 151552 512 = true := by decide +kernel
theorem chunk20_297 : allRange20 prefixBlockOK20 152064 512 = true := by decide +kernel
theorem chunk20_298 : allRange20 prefixBlockOK20 152576 512 = true := by decide +kernel
theorem chunk20_299 : allRange20 prefixBlockOK20 153088 512 = true := by decide +kernel
theorem chunk20_300 : allRange20 prefixBlockOK20 153600 512 = true := by decide +kernel
theorem chunk20_301 : allRange20 prefixBlockOK20 154112 512 = true := by decide +kernel
theorem chunk20_302 : allRange20 prefixBlockOK20 154624 512 = true := by decide +kernel
theorem chunk20_303 : allRange20 prefixBlockOK20 155136 512 = true := by decide +kernel

theorem shard20_18 {p : Nat} (hlo : 147456 ≤ p) (hhi : p < 155648) : prefixBlockOK20 p = true := by
  if h : p < 151552 then
    if h : p < 149504 then
      if h : p < 148480 then
        if h : p < 147968 then
          exact allRange20_at (by omega) chunk20_288 (by omega)
        else
          exact allRange20_at (by omega) chunk20_289 (by omega)
      else
        if h : p < 148992 then
          exact allRange20_at (by omega) chunk20_290 (by omega)
        else
          exact allRange20_at (by omega) chunk20_291 (by omega)
    else
      if h : p < 150528 then
        if h : p < 150016 then
          exact allRange20_at (by omega) chunk20_292 (by omega)
        else
          exact allRange20_at (by omega) chunk20_293 (by omega)
      else
        if h : p < 151040 then
          exact allRange20_at (by omega) chunk20_294 (by omega)
        else
          exact allRange20_at (by omega) chunk20_295 (by omega)
  else
    if h : p < 153600 then
      if h : p < 152576 then
        if h : p < 152064 then
          exact allRange20_at (by omega) chunk20_296 (by omega)
        else
          exact allRange20_at (by omega) chunk20_297 (by omega)
      else
        if h : p < 153088 then
          exact allRange20_at (by omega) chunk20_298 (by omega)
        else
          exact allRange20_at (by omega) chunk20_299 (by omega)
    else
      if h : p < 154624 then
        if h : p < 154112 then
          exact allRange20_at (by omega) chunk20_300 (by omega)
        else
          exact allRange20_at (by omega) chunk20_301 (by omega)
      else
        if h : p < 155136 then
          exact allRange20_at (by omega) chunk20_302 (by omega)
        else
          exact allRange20_at (by omega) chunk20_303 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
