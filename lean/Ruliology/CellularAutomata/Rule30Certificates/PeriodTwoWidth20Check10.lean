module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 11). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_160 : allRange20 prefixBlockOK20 81920 512 = true := by decide +kernel
theorem chunk20_161 : allRange20 prefixBlockOK20 82432 512 = true := by decide +kernel
theorem chunk20_162 : allRange20 prefixBlockOK20 82944 512 = true := by decide +kernel
theorem chunk20_163 : allRange20 prefixBlockOK20 83456 512 = true := by decide +kernel
theorem chunk20_164 : allRange20 prefixBlockOK20 83968 512 = true := by decide +kernel
theorem chunk20_165 : allRange20 prefixBlockOK20 84480 512 = true := by decide +kernel
theorem chunk20_166 : allRange20 prefixBlockOK20 84992 512 = true := by decide +kernel
theorem chunk20_167 : allRange20 prefixBlockOK20 85504 512 = true := by decide +kernel
theorem chunk20_168 : allRange20 prefixBlockOK20 86016 512 = true := by decide +kernel
theorem chunk20_169 : allRange20 prefixBlockOK20 86528 512 = true := by decide +kernel
theorem chunk20_170 : allRange20 prefixBlockOK20 87040 512 = true := by decide +kernel
theorem chunk20_171 : allRange20 prefixBlockOK20 87552 512 = true := by decide +kernel
theorem chunk20_172 : allRange20 prefixBlockOK20 88064 512 = true := by decide +kernel
theorem chunk20_173 : allRange20 prefixBlockOK20 88576 512 = true := by decide +kernel
theorem chunk20_174 : allRange20 prefixBlockOK20 89088 512 = true := by decide +kernel
theorem chunk20_175 : allRange20 prefixBlockOK20 89600 512 = true := by decide +kernel

theorem shard20_10 {p : Nat} (hlo : 81920 ≤ p) (hhi : p < 90112) : prefixBlockOK20 p = true := by
  if h : p < 86016 then
    if h : p < 83968 then
      if h : p < 82944 then
        if h : p < 82432 then
          exact allRange20_at (by omega) chunk20_160 (by omega)
        else
          exact allRange20_at (by omega) chunk20_161 (by omega)
      else
        if h : p < 83456 then
          exact allRange20_at (by omega) chunk20_162 (by omega)
        else
          exact allRange20_at (by omega) chunk20_163 (by omega)
    else
      if h : p < 84992 then
        if h : p < 84480 then
          exact allRange20_at (by omega) chunk20_164 (by omega)
        else
          exact allRange20_at (by omega) chunk20_165 (by omega)
      else
        if h : p < 85504 then
          exact allRange20_at (by omega) chunk20_166 (by omega)
        else
          exact allRange20_at (by omega) chunk20_167 (by omega)
  else
    if h : p < 88064 then
      if h : p < 87040 then
        if h : p < 86528 then
          exact allRange20_at (by omega) chunk20_168 (by omega)
        else
          exact allRange20_at (by omega) chunk20_169 (by omega)
      else
        if h : p < 87552 then
          exact allRange20_at (by omega) chunk20_170 (by omega)
        else
          exact allRange20_at (by omega) chunk20_171 (by omega)
    else
      if h : p < 89088 then
        if h : p < 88576 then
          exact allRange20_at (by omega) chunk20_172 (by omega)
        else
          exact allRange20_at (by omega) chunk20_173 (by omega)
      else
        if h : p < 89600 then
          exact allRange20_at (by omega) chunk20_174 (by omega)
        else
          exact allRange20_at (by omega) chunk20_175 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
