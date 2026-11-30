module

public import Ruliology.CellularAutomata.Rule30ParametricStripCertificates

/-!
# Padded pure black tails: the kernel checks

Data for `Rule30PaddedWords`. The words are `0^r 1^k`, a white run followed by a black run, for
`k = 5, 6, 7, 8`. Three parametric strip certificates
(`Rule30ParametricStripCertificates.paramStripCert`, white padding) cover every `r` from a
threshold on, and four bitmask strip certificates (`Rule30StripCertificates.stripCert`) cover single
words below those thresholds:

* `1^5`: every `r ≥ 15` at width 10, and `r = 13`, `r = 14` at widths 10 and 11;
* `1^6`: every `r ≥ 15` at width 8, and `r = 14` at width 10;
* `1^7`: `r = 16` at width 11;
* `1^8`: every `r ≥ 16` at width 8.

Each is decided by the kernel (`decide +kernel`), one declaration per certificate. The controls
show that the two width-8 parametric checks fail one step lower, so they are not vacuous. The
widths and warm-up counts were found by a search; only the certificates are checked here.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30PaddedWords

open Rule30StripCertificates Rule30ParametricStripCertificates

theorem param_black5 : paramStripCert false 15 (List.replicate 5 true) 10 4 = true := by
  decide +kernel

theorem param_black6 : paramStripCert false 15 (List.replicate 6 true) 8 3 = true := by
  decide +kernel

theorem param_black8 : paramStripCert false 16 (List.replicate 8 true) 8 2 = true := by
  decide +kernel

theorem strip_13_black5 :
    stripCert (List.replicate 13 false ++ List.replicate 5 true) 10 5 = true := by decide +kernel

theorem strip_14_black5 :
    stripCert (List.replicate 14 false ++ List.replicate 5 true) 11 3 = true := by decide +kernel

theorem strip_14_black6 :
    stripCert (List.replicate 14 false ++ List.replicate 6 true) 10 3 = true := by decide +kernel

theorem strip_16_black7 :
    stripCert (List.replicate 16 false ++ List.replicate 7 true) 11 4 = true := by decide +kernel

/-- The width-8 check for `1^6` fails at threshold 14. -/
theorem control_black6 : paramStripCert false 14 (List.replicate 6 true) 8 3 = false := by
  decide +kernel

/-- The width-8 check for `1^8` fails at threshold 15. -/
theorem control_black8 : paramStripCert false 15 (List.replicate 8 true) 8 2 = false := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30PaddedWords
