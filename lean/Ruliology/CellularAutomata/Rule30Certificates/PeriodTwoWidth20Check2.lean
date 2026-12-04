module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 3). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_32 : allRange20 prefixBlockOK20 16384 512 = true := by decide +kernel
theorem chunk20_33 : allRange20 prefixBlockOK20 16896 512 = true := by decide +kernel
theorem chunk20_34 : allRange20 prefixBlockOK20 17408 512 = true := by decide +kernel
theorem chunk20_35 : allRange20 prefixBlockOK20 17920 512 = true := by decide +kernel
theorem chunk20_36 : allRange20 prefixBlockOK20 18432 512 = true := by decide +kernel
theorem chunk20_37 : allRange20 prefixBlockOK20 18944 512 = true := by decide +kernel
theorem chunk20_38 : allRange20 prefixBlockOK20 19456 512 = true := by decide +kernel
theorem chunk20_39 : allRange20 prefixBlockOK20 19968 512 = true := by decide +kernel
theorem chunk20_40 : allRange20 prefixBlockOK20 20480 512 = true := by decide +kernel
theorem chunk20_41 : allRange20 prefixBlockOK20 20992 512 = true := by decide +kernel
theorem chunk20_42 : allRange20 prefixBlockOK20 21504 512 = true := by decide +kernel
theorem chunk20_43 : allRange20 prefixBlockOK20 22016 512 = true := by decide +kernel
theorem chunk20_44 : allRange20 prefixBlockOK20 22528 512 = true := by decide +kernel
theorem chunk20_45 : allRange20 prefixBlockOK20 23040 512 = true := by decide +kernel
theorem chunk20_46 : allRange20 prefixBlockOK20 23552 512 = true := by decide +kernel
theorem chunk20_47 : allRange20 prefixBlockOK20 24064 512 = true := by decide +kernel

theorem shard20_2 {p : Nat} (hlo : 16384 ≤ p) (hhi : p < 24576) : prefixBlockOK20 p = true := by
  if h : p < 20480 then
    if h : p < 18432 then
      if h : p < 17408 then
        if h : p < 16896 then
          exact allRange20_at (by omega) chunk20_32 (by omega)
        else
          exact allRange20_at (by omega) chunk20_33 (by omega)
      else
        if h : p < 17920 then
          exact allRange20_at (by omega) chunk20_34 (by omega)
        else
          exact allRange20_at (by omega) chunk20_35 (by omega)
    else
      if h : p < 19456 then
        if h : p < 18944 then
          exact allRange20_at (by omega) chunk20_36 (by omega)
        else
          exact allRange20_at (by omega) chunk20_37 (by omega)
      else
        if h : p < 19968 then
          exact allRange20_at (by omega) chunk20_38 (by omega)
        else
          exact allRange20_at (by omega) chunk20_39 (by omega)
  else
    if h : p < 22528 then
      if h : p < 21504 then
        if h : p < 20992 then
          exact allRange20_at (by omega) chunk20_40 (by omega)
        else
          exact allRange20_at (by omega) chunk20_41 (by omega)
      else
        if h : p < 22016 then
          exact allRange20_at (by omega) chunk20_42 (by omega)
        else
          exact allRange20_at (by omega) chunk20_43 (by omega)
    else
      if h : p < 23552 then
        if h : p < 23040 then
          exact allRange20_at (by omega) chunk20_44 (by omega)
        else
          exact allRange20_at (by omega) chunk20_45 (by omega)
      else
        if h : p < 24064 then
          exact allRange20_at (by omega) chunk20_46 (by omega)
        else
          exact allRange20_at (by omega) chunk20_47 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
