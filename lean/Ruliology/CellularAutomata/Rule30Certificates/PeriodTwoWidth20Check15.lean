module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 16). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_240 : allRange20 prefixBlockOK20 122880 512 = true := by decide +kernel
theorem chunk20_241 : allRange20 prefixBlockOK20 123392 512 = true := by decide +kernel
theorem chunk20_242 : allRange20 prefixBlockOK20 123904 512 = true := by decide +kernel
theorem chunk20_243 : allRange20 prefixBlockOK20 124416 512 = true := by decide +kernel
theorem chunk20_244 : allRange20 prefixBlockOK20 124928 512 = true := by decide +kernel
theorem chunk20_245 : allRange20 prefixBlockOK20 125440 512 = true := by decide +kernel
theorem chunk20_246 : allRange20 prefixBlockOK20 125952 512 = true := by decide +kernel
theorem chunk20_247 : allRange20 prefixBlockOK20 126464 512 = true := by decide +kernel
theorem chunk20_248 : allRange20 prefixBlockOK20 126976 512 = true := by decide +kernel
theorem chunk20_249 : allRange20 prefixBlockOK20 127488 512 = true := by decide +kernel
theorem chunk20_250 : allRange20 prefixBlockOK20 128000 512 = true := by decide +kernel
theorem chunk20_251 : allRange20 prefixBlockOK20 128512 512 = true := by decide +kernel
theorem chunk20_252 : allRange20 prefixBlockOK20 129024 512 = true := by decide +kernel
theorem chunk20_253 : allRange20 prefixBlockOK20 129536 512 = true := by decide +kernel
theorem chunk20_254 : allRange20 prefixBlockOK20 130048 512 = true := by decide +kernel
theorem chunk20_255 : allRange20 prefixBlockOK20 130560 512 = true := by decide +kernel

theorem shard20_15 {p : Nat} (hlo : 122880 ≤ p) (hhi : p < 131072) : prefixBlockOK20 p = true := by
  if h : p < 126976 then
    if h : p < 124928 then
      if h : p < 123904 then
        if h : p < 123392 then
          exact allRange20_at (by omega) chunk20_240 (by omega)
        else
          exact allRange20_at (by omega) chunk20_241 (by omega)
      else
        if h : p < 124416 then
          exact allRange20_at (by omega) chunk20_242 (by omega)
        else
          exact allRange20_at (by omega) chunk20_243 (by omega)
    else
      if h : p < 125952 then
        if h : p < 125440 then
          exact allRange20_at (by omega) chunk20_244 (by omega)
        else
          exact allRange20_at (by omega) chunk20_245 (by omega)
      else
        if h : p < 126464 then
          exact allRange20_at (by omega) chunk20_246 (by omega)
        else
          exact allRange20_at (by omega) chunk20_247 (by omega)
  else
    if h : p < 129024 then
      if h : p < 128000 then
        if h : p < 127488 then
          exact allRange20_at (by omega) chunk20_248 (by omega)
        else
          exact allRange20_at (by omega) chunk20_249 (by omega)
      else
        if h : p < 128512 then
          exact allRange20_at (by omega) chunk20_250 (by omega)
        else
          exact allRange20_at (by omega) chunk20_251 (by omega)
    else
      if h : p < 130048 then
        if h : p < 129536 then
          exact allRange20_at (by omega) chunk20_252 (by omega)
        else
          exact allRange20_at (by omega) chunk20_253 (by omega)
      else
        if h : p < 130560 then
          exact allRange20_at (by omega) chunk20_254 (by omega)
        else
          exact allRange20_at (by omega) chunk20_255 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
