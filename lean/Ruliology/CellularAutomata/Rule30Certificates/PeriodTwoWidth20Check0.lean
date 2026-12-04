module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 1). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_0 : allRange20 prefixBlockOK20 0 512 = true := by decide +kernel
theorem chunk20_1 : allRange20 prefixBlockOK20 512 512 = true := by decide +kernel
theorem chunk20_2 : allRange20 prefixBlockOK20 1024 512 = true := by decide +kernel
theorem chunk20_3 : allRange20 prefixBlockOK20 1536 512 = true := by decide +kernel
theorem chunk20_4 : allRange20 prefixBlockOK20 2048 512 = true := by decide +kernel
theorem chunk20_5 : allRange20 prefixBlockOK20 2560 512 = true := by decide +kernel
theorem chunk20_6 : allRange20 prefixBlockOK20 3072 512 = true := by decide +kernel
theorem chunk20_7 : allRange20 prefixBlockOK20 3584 512 = true := by decide +kernel
theorem chunk20_8 : allRange20 prefixBlockOK20 4096 512 = true := by decide +kernel
theorem chunk20_9 : allRange20 prefixBlockOK20 4608 512 = true := by decide +kernel
theorem chunk20_10 : allRange20 prefixBlockOK20 5120 512 = true := by decide +kernel
theorem chunk20_11 : allRange20 prefixBlockOK20 5632 512 = true := by decide +kernel
theorem chunk20_12 : allRange20 prefixBlockOK20 6144 512 = true := by decide +kernel
theorem chunk20_13 : allRange20 prefixBlockOK20 6656 512 = true := by decide +kernel
theorem chunk20_14 : allRange20 prefixBlockOK20 7168 512 = true := by decide +kernel
theorem chunk20_15 : allRange20 prefixBlockOK20 7680 512 = true := by decide +kernel

theorem shard20_0 {p : Nat} (hlo : 0 ≤ p) (hhi : p < 8192) : prefixBlockOK20 p = true := by
  if h : p < 4096 then
    if h : p < 2048 then
      if h : p < 1024 then
        if h : p < 512 then
          exact allRange20_at (by omega) chunk20_0 (by omega)
        else
          exact allRange20_at (by omega) chunk20_1 (by omega)
      else
        if h : p < 1536 then
          exact allRange20_at (by omega) chunk20_2 (by omega)
        else
          exact allRange20_at (by omega) chunk20_3 (by omega)
    else
      if h : p < 3072 then
        if h : p < 2560 then
          exact allRange20_at (by omega) chunk20_4 (by omega)
        else
          exact allRange20_at (by omega) chunk20_5 (by omega)
      else
        if h : p < 3584 then
          exact allRange20_at (by omega) chunk20_6 (by omega)
        else
          exact allRange20_at (by omega) chunk20_7 (by omega)
  else
    if h : p < 6144 then
      if h : p < 5120 then
        if h : p < 4608 then
          exact allRange20_at (by omega) chunk20_8 (by omega)
        else
          exact allRange20_at (by omega) chunk20_9 (by omega)
      else
        if h : p < 5632 then
          exact allRange20_at (by omega) chunk20_10 (by omega)
        else
          exact allRange20_at (by omega) chunk20_11 (by omega)
    else
      if h : p < 7168 then
        if h : p < 6656 then
          exact allRange20_at (by omega) chunk20_12 (by omega)
        else
          exact allRange20_at (by omega) chunk20_13 (by omega)
      else
        if h : p < 7680 then
          exact allRange20_at (by omega) chunk20_14 (by omega)
        else
          exact allRange20_at (by omega) chunk20_15 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
