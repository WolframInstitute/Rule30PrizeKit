module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 15). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_224 : allRange20 prefixBlockOK20 114688 512 = true := by decide +kernel
theorem chunk20_225 : allRange20 prefixBlockOK20 115200 512 = true := by decide +kernel
theorem chunk20_226 : allRange20 prefixBlockOK20 115712 512 = true := by decide +kernel
theorem chunk20_227 : allRange20 prefixBlockOK20 116224 512 = true := by decide +kernel
theorem chunk20_228 : allRange20 prefixBlockOK20 116736 512 = true := by decide +kernel
theorem chunk20_229 : allRange20 prefixBlockOK20 117248 512 = true := by decide +kernel
theorem chunk20_230 : allRange20 prefixBlockOK20 117760 512 = true := by decide +kernel
theorem chunk20_231 : allRange20 prefixBlockOK20 118272 512 = true := by decide +kernel
theorem chunk20_232 : allRange20 prefixBlockOK20 118784 512 = true := by decide +kernel
theorem chunk20_233 : allRange20 prefixBlockOK20 119296 512 = true := by decide +kernel
theorem chunk20_234 : allRange20 prefixBlockOK20 119808 512 = true := by decide +kernel
theorem chunk20_235 : allRange20 prefixBlockOK20 120320 512 = true := by decide +kernel
theorem chunk20_236 : allRange20 prefixBlockOK20 120832 512 = true := by decide +kernel
theorem chunk20_237 : allRange20 prefixBlockOK20 121344 512 = true := by decide +kernel
theorem chunk20_238 : allRange20 prefixBlockOK20 121856 512 = true := by decide +kernel
theorem chunk20_239 : allRange20 prefixBlockOK20 122368 512 = true := by decide +kernel

theorem shard20_14 {p : Nat} (hlo : 114688 ≤ p) (hhi : p < 122880) : prefixBlockOK20 p = true := by
  if h : p < 118784 then
    if h : p < 116736 then
      if h : p < 115712 then
        if h : p < 115200 then
          exact allRange20_at (by omega) chunk20_224 (by omega)
        else
          exact allRange20_at (by omega) chunk20_225 (by omega)
      else
        if h : p < 116224 then
          exact allRange20_at (by omega) chunk20_226 (by omega)
        else
          exact allRange20_at (by omega) chunk20_227 (by omega)
    else
      if h : p < 117760 then
        if h : p < 117248 then
          exact allRange20_at (by omega) chunk20_228 (by omega)
        else
          exact allRange20_at (by omega) chunk20_229 (by omega)
      else
        if h : p < 118272 then
          exact allRange20_at (by omega) chunk20_230 (by omega)
        else
          exact allRange20_at (by omega) chunk20_231 (by omega)
  else
    if h : p < 120832 then
      if h : p < 119808 then
        if h : p < 119296 then
          exact allRange20_at (by omega) chunk20_232 (by omega)
        else
          exact allRange20_at (by omega) chunk20_233 (by omega)
      else
        if h : p < 120320 then
          exact allRange20_at (by omega) chunk20_234 (by omega)
        else
          exact allRange20_at (by omega) chunk20_235 (by omega)
    else
      if h : p < 121856 then
        if h : p < 121344 then
          exact allRange20_at (by omega) chunk20_236 (by omega)
        else
          exact allRange20_at (by omega) chunk20_237 (by omega)
      else
        if h : p < 122368 then
          exact allRange20_at (by omega) chunk20_238 (by omega)
        else
          exact allRange20_at (by omega) chunk20_239 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
