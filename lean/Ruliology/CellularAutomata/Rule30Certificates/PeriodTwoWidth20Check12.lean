module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 13). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_192 : allRange20 prefixBlockOK20 98304 512 = true := by decide +kernel
theorem chunk20_193 : allRange20 prefixBlockOK20 98816 512 = true := by decide +kernel
theorem chunk20_194 : allRange20 prefixBlockOK20 99328 512 = true := by decide +kernel
theorem chunk20_195 : allRange20 prefixBlockOK20 99840 512 = true := by decide +kernel
theorem chunk20_196 : allRange20 prefixBlockOK20 100352 512 = true := by decide +kernel
theorem chunk20_197 : allRange20 prefixBlockOK20 100864 512 = true := by decide +kernel
theorem chunk20_198 : allRange20 prefixBlockOK20 101376 512 = true := by decide +kernel
theorem chunk20_199 : allRange20 prefixBlockOK20 101888 512 = true := by decide +kernel
theorem chunk20_200 : allRange20 prefixBlockOK20 102400 512 = true := by decide +kernel
theorem chunk20_201 : allRange20 prefixBlockOK20 102912 512 = true := by decide +kernel
theorem chunk20_202 : allRange20 prefixBlockOK20 103424 512 = true := by decide +kernel
theorem chunk20_203 : allRange20 prefixBlockOK20 103936 512 = true := by decide +kernel
theorem chunk20_204 : allRange20 prefixBlockOK20 104448 512 = true := by decide +kernel
theorem chunk20_205 : allRange20 prefixBlockOK20 104960 512 = true := by decide +kernel
theorem chunk20_206 : allRange20 prefixBlockOK20 105472 512 = true := by decide +kernel
theorem chunk20_207 : allRange20 prefixBlockOK20 105984 512 = true := by decide +kernel

theorem shard20_12 {p : Nat} (hlo : 98304 ≤ p) (hhi : p < 106496) : prefixBlockOK20 p = true := by
  if h : p < 102400 then
    if h : p < 100352 then
      if h : p < 99328 then
        if h : p < 98816 then
          exact allRange20_at (by omega) chunk20_192 (by omega)
        else
          exact allRange20_at (by omega) chunk20_193 (by omega)
      else
        if h : p < 99840 then
          exact allRange20_at (by omega) chunk20_194 (by omega)
        else
          exact allRange20_at (by omega) chunk20_195 (by omega)
    else
      if h : p < 101376 then
        if h : p < 100864 then
          exact allRange20_at (by omega) chunk20_196 (by omega)
        else
          exact allRange20_at (by omega) chunk20_197 (by omega)
      else
        if h : p < 101888 then
          exact allRange20_at (by omega) chunk20_198 (by omega)
        else
          exact allRange20_at (by omega) chunk20_199 (by omega)
  else
    if h : p < 104448 then
      if h : p < 103424 then
        if h : p < 102912 then
          exact allRange20_at (by omega) chunk20_200 (by omega)
        else
          exact allRange20_at (by omega) chunk20_201 (by omega)
      else
        if h : p < 103936 then
          exact allRange20_at (by omega) chunk20_202 (by omega)
        else
          exact allRange20_at (by omega) chunk20_203 (by omega)
    else
      if h : p < 105472 then
        if h : p < 104960 then
          exact allRange20_at (by omega) chunk20_204 (by omega)
        else
          exact allRange20_at (by omega) chunk20_205 (by omega)
      else
        if h : p < 105984 then
          exact allRange20_at (by omega) chunk20_206 (by omega)
        else
          exact allRange20_at (by omega) chunk20_207 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
