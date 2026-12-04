module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 5). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_64 : allRange20 prefixBlockOK20 32768 512 = true := by decide +kernel
theorem chunk20_65 : allRange20 prefixBlockOK20 33280 512 = true := by decide +kernel
theorem chunk20_66 : allRange20 prefixBlockOK20 33792 512 = true := by decide +kernel
theorem chunk20_67 : allRange20 prefixBlockOK20 34304 512 = true := by decide +kernel
theorem chunk20_68 : allRange20 prefixBlockOK20 34816 512 = true := by decide +kernel
theorem chunk20_69 : allRange20 prefixBlockOK20 35328 512 = true := by decide +kernel
theorem chunk20_70 : allRange20 prefixBlockOK20 35840 512 = true := by decide +kernel
theorem chunk20_71 : allRange20 prefixBlockOK20 36352 512 = true := by decide +kernel
theorem chunk20_72 : allRange20 prefixBlockOK20 36864 512 = true := by decide +kernel
theorem chunk20_73 : allRange20 prefixBlockOK20 37376 512 = true := by decide +kernel
theorem chunk20_74 : allRange20 prefixBlockOK20 37888 512 = true := by decide +kernel
theorem chunk20_75 : allRange20 prefixBlockOK20 38400 512 = true := by decide +kernel
theorem chunk20_76 : allRange20 prefixBlockOK20 38912 512 = true := by decide +kernel
theorem chunk20_77 : allRange20 prefixBlockOK20 39424 512 = true := by decide +kernel
theorem chunk20_78 : allRange20 prefixBlockOK20 39936 512 = true := by decide +kernel
theorem chunk20_79 : allRange20 prefixBlockOK20 40448 512 = true := by decide +kernel

theorem shard20_4 {p : Nat} (hlo : 32768 ≤ p) (hhi : p < 40960) : prefixBlockOK20 p = true := by
  if h : p < 36864 then
    if h : p < 34816 then
      if h : p < 33792 then
        if h : p < 33280 then
          exact allRange20_at (by omega) chunk20_64 (by omega)
        else
          exact allRange20_at (by omega) chunk20_65 (by omega)
      else
        if h : p < 34304 then
          exact allRange20_at (by omega) chunk20_66 (by omega)
        else
          exact allRange20_at (by omega) chunk20_67 (by omega)
    else
      if h : p < 35840 then
        if h : p < 35328 then
          exact allRange20_at (by omega) chunk20_68 (by omega)
        else
          exact allRange20_at (by omega) chunk20_69 (by omega)
      else
        if h : p < 36352 then
          exact allRange20_at (by omega) chunk20_70 (by omega)
        else
          exact allRange20_at (by omega) chunk20_71 (by omega)
  else
    if h : p < 38912 then
      if h : p < 37888 then
        if h : p < 37376 then
          exact allRange20_at (by omega) chunk20_72 (by omega)
        else
          exact allRange20_at (by omega) chunk20_73 (by omega)
      else
        if h : p < 38400 then
          exact allRange20_at (by omega) chunk20_74 (by omega)
        else
          exact allRange20_at (by omega) chunk20_75 (by omega)
    else
      if h : p < 39936 then
        if h : p < 39424 then
          exact allRange20_at (by omega) chunk20_76 (by omega)
        else
          exact allRange20_at (by omega) chunk20_77 (by omega)
      else
        if h : p < 40448 then
          exact allRange20_at (by omega) chunk20_78 (by omega)
        else
          exact allRange20_at (by omega) chunk20_79 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
