module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 12). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_176 : allRange20 prefixBlockOK20 90112 512 = true := by decide +kernel
theorem chunk20_177 : allRange20 prefixBlockOK20 90624 512 = true := by decide +kernel
theorem chunk20_178 : allRange20 prefixBlockOK20 91136 512 = true := by decide +kernel
theorem chunk20_179 : allRange20 prefixBlockOK20 91648 512 = true := by decide +kernel
theorem chunk20_180 : allRange20 prefixBlockOK20 92160 512 = true := by decide +kernel
theorem chunk20_181 : allRange20 prefixBlockOK20 92672 512 = true := by decide +kernel
theorem chunk20_182 : allRange20 prefixBlockOK20 93184 512 = true := by decide +kernel
theorem chunk20_183 : allRange20 prefixBlockOK20 93696 512 = true := by decide +kernel
theorem chunk20_184 : allRange20 prefixBlockOK20 94208 512 = true := by decide +kernel
theorem chunk20_185 : allRange20 prefixBlockOK20 94720 512 = true := by decide +kernel
theorem chunk20_186 : allRange20 prefixBlockOK20 95232 512 = true := by decide +kernel
theorem chunk20_187 : allRange20 prefixBlockOK20 95744 512 = true := by decide +kernel
theorem chunk20_188 : allRange20 prefixBlockOK20 96256 512 = true := by decide +kernel
theorem chunk20_189 : allRange20 prefixBlockOK20 96768 512 = true := by decide +kernel
theorem chunk20_190 : allRange20 prefixBlockOK20 97280 512 = true := by decide +kernel
theorem chunk20_191 : allRange20 prefixBlockOK20 97792 512 = true := by decide +kernel

theorem shard20_11 {p : Nat} (hlo : 90112 ≤ p) (hhi : p < 98304) : prefixBlockOK20 p = true := by
  if h : p < 94208 then
    if h : p < 92160 then
      if h : p < 91136 then
        if h : p < 90624 then
          exact allRange20_at (by omega) chunk20_176 (by omega)
        else
          exact allRange20_at (by omega) chunk20_177 (by omega)
      else
        if h : p < 91648 then
          exact allRange20_at (by omega) chunk20_178 (by omega)
        else
          exact allRange20_at (by omega) chunk20_179 (by omega)
    else
      if h : p < 93184 then
        if h : p < 92672 then
          exact allRange20_at (by omega) chunk20_180 (by omega)
        else
          exact allRange20_at (by omega) chunk20_181 (by omega)
      else
        if h : p < 93696 then
          exact allRange20_at (by omega) chunk20_182 (by omega)
        else
          exact allRange20_at (by omega) chunk20_183 (by omega)
  else
    if h : p < 96256 then
      if h : p < 95232 then
        if h : p < 94720 then
          exact allRange20_at (by omega) chunk20_184 (by omega)
        else
          exact allRange20_at (by omega) chunk20_185 (by omega)
      else
        if h : p < 95744 then
          exact allRange20_at (by omega) chunk20_186 (by omega)
        else
          exact allRange20_at (by omega) chunk20_187 (by omega)
    else
      if h : p < 97280 then
        if h : p < 96768 then
          exact allRange20_at (by omega) chunk20_188 (by omega)
        else
          exact allRange20_at (by omega) chunk20_189 (by omega)
      else
        if h : p < 97792 then
          exact allRange20_at (by omega) chunk20_190 (by omega)
        else
          exact allRange20_at (by omega) chunk20_191 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
