module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 14). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_208 : allRange20 prefixBlockOK20 106496 512 = true := by decide +kernel
theorem chunk20_209 : allRange20 prefixBlockOK20 107008 512 = true := by decide +kernel
theorem chunk20_210 : allRange20 prefixBlockOK20 107520 512 = true := by decide +kernel
theorem chunk20_211 : allRange20 prefixBlockOK20 108032 512 = true := by decide +kernel
theorem chunk20_212 : allRange20 prefixBlockOK20 108544 512 = true := by decide +kernel
theorem chunk20_213 : allRange20 prefixBlockOK20 109056 512 = true := by decide +kernel
theorem chunk20_214 : allRange20 prefixBlockOK20 109568 512 = true := by decide +kernel
theorem chunk20_215 : allRange20 prefixBlockOK20 110080 512 = true := by decide +kernel
theorem chunk20_216 : allRange20 prefixBlockOK20 110592 512 = true := by decide +kernel
theorem chunk20_217 : allRange20 prefixBlockOK20 111104 512 = true := by decide +kernel
theorem chunk20_218 : allRange20 prefixBlockOK20 111616 512 = true := by decide +kernel
theorem chunk20_219 : allRange20 prefixBlockOK20 112128 512 = true := by decide +kernel
theorem chunk20_220 : allRange20 prefixBlockOK20 112640 512 = true := by decide +kernel
theorem chunk20_221 : allRange20 prefixBlockOK20 113152 512 = true := by decide +kernel
theorem chunk20_222 : allRange20 prefixBlockOK20 113664 512 = true := by decide +kernel
theorem chunk20_223 : allRange20 prefixBlockOK20 114176 512 = true := by decide +kernel

theorem shard20_13 {p : Nat} (hlo : 106496 ≤ p) (hhi : p < 114688) : prefixBlockOK20 p = true := by
  if h : p < 110592 then
    if h : p < 108544 then
      if h : p < 107520 then
        if h : p < 107008 then
          exact allRange20_at (by omega) chunk20_208 (by omega)
        else
          exact allRange20_at (by omega) chunk20_209 (by omega)
      else
        if h : p < 108032 then
          exact allRange20_at (by omega) chunk20_210 (by omega)
        else
          exact allRange20_at (by omega) chunk20_211 (by omega)
    else
      if h : p < 109568 then
        if h : p < 109056 then
          exact allRange20_at (by omega) chunk20_212 (by omega)
        else
          exact allRange20_at (by omega) chunk20_213 (by omega)
      else
        if h : p < 110080 then
          exact allRange20_at (by omega) chunk20_214 (by omega)
        else
          exact allRange20_at (by omega) chunk20_215 (by omega)
  else
    if h : p < 112640 then
      if h : p < 111616 then
        if h : p < 111104 then
          exact allRange20_at (by omega) chunk20_216 (by omega)
        else
          exact allRange20_at (by omega) chunk20_217 (by omega)
      else
        if h : p < 112128 then
          exact allRange20_at (by omega) chunk20_218 (by omega)
        else
          exact allRange20_at (by omega) chunk20_219 (by omega)
    else
      if h : p < 113664 then
        if h : p < 113152 then
          exact allRange20_at (by omega) chunk20_220 (by omega)
        else
          exact allRange20_at (by omega) chunk20_221 (by omega)
      else
        if h : p < 114176 then
          exact allRange20_at (by omega) chunk20_222 (by omega)
        else
          exact allRange20_at (by omega) chunk20_223 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
