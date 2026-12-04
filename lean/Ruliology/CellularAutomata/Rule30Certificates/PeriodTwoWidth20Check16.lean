module
public import Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20Base

/-! Width-20 strip condensation kernel checks (part 17). -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20

theorem chunk20_256 : allRange20 prefixBlockOK20 131072 512 = true := by decide +kernel
theorem chunk20_257 : allRange20 prefixBlockOK20 131584 512 = true := by decide +kernel
theorem chunk20_258 : allRange20 prefixBlockOK20 132096 512 = true := by decide +kernel
theorem chunk20_259 : allRange20 prefixBlockOK20 132608 512 = true := by decide +kernel
theorem chunk20_260 : allRange20 prefixBlockOK20 133120 512 = true := by decide +kernel
theorem chunk20_261 : allRange20 prefixBlockOK20 133632 512 = true := by decide +kernel
theorem chunk20_262 : allRange20 prefixBlockOK20 134144 512 = true := by decide +kernel
theorem chunk20_263 : allRange20 prefixBlockOK20 134656 512 = true := by decide +kernel
theorem chunk20_264 : allRange20 prefixBlockOK20 135168 512 = true := by decide +kernel
theorem chunk20_265 : allRange20 prefixBlockOK20 135680 512 = true := by decide +kernel
theorem chunk20_266 : allRange20 prefixBlockOK20 136192 512 = true := by decide +kernel
theorem chunk20_267 : allRange20 prefixBlockOK20 136704 512 = true := by decide +kernel
theorem chunk20_268 : allRange20 prefixBlockOK20 137216 512 = true := by decide +kernel
theorem chunk20_269 : allRange20 prefixBlockOK20 137728 512 = true := by decide +kernel
theorem chunk20_270 : allRange20 prefixBlockOK20 138240 512 = true := by decide +kernel
theorem chunk20_271 : allRange20 prefixBlockOK20 138752 512 = true := by decide +kernel

theorem shard20_16 {p : Nat} (hlo : 131072 ≤ p) (hhi : p < 139264) : prefixBlockOK20 p = true := by
  if h : p < 135168 then
    if h : p < 133120 then
      if h : p < 132096 then
        if h : p < 131584 then
          exact allRange20_at (by omega) chunk20_256 (by omega)
        else
          exact allRange20_at (by omega) chunk20_257 (by omega)
      else
        if h : p < 132608 then
          exact allRange20_at (by omega) chunk20_258 (by omega)
        else
          exact allRange20_at (by omega) chunk20_259 (by omega)
    else
      if h : p < 134144 then
        if h : p < 133632 then
          exact allRange20_at (by omega) chunk20_260 (by omega)
        else
          exact allRange20_at (by omega) chunk20_261 (by omega)
      else
        if h : p < 134656 then
          exact allRange20_at (by omega) chunk20_262 (by omega)
        else
          exact allRange20_at (by omega) chunk20_263 (by omega)
  else
    if h : p < 137216 then
      if h : p < 136192 then
        if h : p < 135680 then
          exact allRange20_at (by omega) chunk20_264 (by omega)
        else
          exact allRange20_at (by omega) chunk20_265 (by omega)
      else
        if h : p < 136704 then
          exact allRange20_at (by omega) chunk20_266 (by omega)
        else
          exact allRange20_at (by omega) chunk20_267 (by omega)
    else
      if h : p < 138240 then
        if h : p < 137728 then
          exact allRange20_at (by omega) chunk20_268 (by omega)
        else
          exact allRange20_at (by omega) chunk20_269 (by omega)
      else
        if h : p < 138752 then
          exact allRange20_at (by omega) chunk20_270 (by omega)
        else
          exact allRange20_at (by omega) chunk20_271 (by omega)

end Ruliology.CellularAutomata.Rule30Certificates.PeriodTwoWidth20
