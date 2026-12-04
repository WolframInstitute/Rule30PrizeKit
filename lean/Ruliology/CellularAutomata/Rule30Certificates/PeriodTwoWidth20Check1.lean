module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 2). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_16 : allRange20 prefixBlockOK20 8192 512 = true := by decide +kernel
theorem chunk20_17 : allRange20 prefixBlockOK20 8704 512 = true := by decide +kernel
theorem chunk20_18 : allRange20 prefixBlockOK20 9216 512 = true := by decide +kernel
theorem chunk20_19 : allRange20 prefixBlockOK20 9728 512 = true := by decide +kernel
theorem chunk20_20 : allRange20 prefixBlockOK20 10240 512 = true := by decide +kernel
theorem chunk20_21 : allRange20 prefixBlockOK20 10752 512 = true := by decide +kernel
theorem chunk20_22 : allRange20 prefixBlockOK20 11264 512 = true := by decide +kernel
theorem chunk20_23 : allRange20 prefixBlockOK20 11776 512 = true := by decide +kernel
theorem chunk20_24 : allRange20 prefixBlockOK20 12288 512 = true := by decide +kernel
theorem chunk20_25 : allRange20 prefixBlockOK20 12800 512 = true := by decide +kernel
theorem chunk20_26 : allRange20 prefixBlockOK20 13312 512 = true := by decide +kernel
theorem chunk20_27 : allRange20 prefixBlockOK20 13824 512 = true := by decide +kernel
theorem chunk20_28 : allRange20 prefixBlockOK20 14336 512 = true := by decide +kernel
theorem chunk20_29 : allRange20 prefixBlockOK20 14848 512 = true := by decide +kernel
theorem chunk20_30 : allRange20 prefixBlockOK20 15360 512 = true := by decide +kernel
theorem chunk20_31 : allRange20 prefixBlockOK20 15872 512 = true := by decide +kernel

theorem shard20_1 {p : Nat} (hlo : 8192 ≤ p) (hhi : p < 16384) : prefixBlockOK20 p = true := by
  if h : p < 12288 then
    if h : p < 10240 then
      if h : p < 9216 then
        if h : p < 8704 then
          exact allRange20_at (by omega) chunk20_16 (by omega)
        else
          exact allRange20_at (by omega) chunk20_17 (by omega)
      else
        if h : p < 9728 then
          exact allRange20_at (by omega) chunk20_18 (by omega)
        else
          exact allRange20_at (by omega) chunk20_19 (by omega)
    else
      if h : p < 11264 then
        if h : p < 10752 then
          exact allRange20_at (by omega) chunk20_20 (by omega)
        else
          exact allRange20_at (by omega) chunk20_21 (by omega)
      else
        if h : p < 11776 then
          exact allRange20_at (by omega) chunk20_22 (by omega)
        else
          exact allRange20_at (by omega) chunk20_23 (by omega)
  else
    if h : p < 14336 then
      if h : p < 13312 then
        if h : p < 12800 then
          exact allRange20_at (by omega) chunk20_24 (by omega)
        else
          exact allRange20_at (by omega) chunk20_25 (by omega)
      else
        if h : p < 13824 then
          exact allRange20_at (by omega) chunk20_26 (by omega)
        else
          exact allRange20_at (by omega) chunk20_27 (by omega)
    else
      if h : p < 15360 then
        if h : p < 14848 then
          exact allRange20_at (by omega) chunk20_28 (by omega)
        else
          exact allRange20_at (by omega) chunk20_29 (by omega)
      else
        if h : p < 15872 then
          exact allRange20_at (by omega) chunk20_30 (by omega)
        else
          exact allRange20_at (by omega) chunk20_31 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
