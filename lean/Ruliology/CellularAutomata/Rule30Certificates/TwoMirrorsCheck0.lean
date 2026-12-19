module
public import Ruliology.CellularAutomata.Rule30Certificates.TwoMirrorsData

/-! Kernel verification for one pair of simultaneous answers. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TwoMirrors
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 0

private theorem check0 : allFrom (groupAt false false) 0 8 = true := by decide +kernel
private theorem check8 : allFrom (groupAt false false) 8 8 = true := by decide +kernel
private theorem check16 : allFrom (groupAt false false) 16 8 = true := by decide +kernel
private theorem check24 : allFrom (groupAt false false) 24 8 = true := by decide +kernel
private theorem check32 : allFrom (groupAt false false) 32 8 = true := by decide +kernel
private theorem check40 : allFrom (groupAt false false) 40 8 = true := by decide +kernel
private theorem check48 : allFrom (groupAt false false) 48 8 = true := by decide +kernel
private theorem check56 : allFrom (groupAt false false) 56 8 = true := by decide +kernel
private theorem check64 : allFrom (groupAt false false) 64 8 = true := by decide +kernel
private theorem check72 : allFrom (groupAt false false) 72 8 = true := by decide +kernel
private theorem check80 : allFrom (groupAt false false) 80 8 = true := by decide +kernel
private theorem check88 : allFrom (groupAt false false) 88 8 = true := by decide +kernel
private theorem check96 : allFrom (groupAt false false) 96 8 = true := by decide +kernel
private theorem check104 : allFrom (groupAt false false) 104 8 = true := by decide +kernel
private theorem check112 : allFrom (groupAt false false) 112 8 = true := by decide +kernel
private theorem check120 : allFrom (groupAt false false) 120 8 = true := by decide +kernel
private theorem check128 : allFrom (groupAt false false) 128 8 = true := by decide +kernel
private theorem check136 : allFrom (groupAt false false) 136 8 = true := by decide +kernel
private theorem check144 : allFrom (groupAt false false) 144 8 = true := by decide +kernel
private theorem check152 : allFrom (groupAt false false) 152 8 = true := by decide +kernel
private theorem check160 : allFrom (groupAt false false) 160 8 = true := by decide +kernel
private theorem check168 : allFrom (groupAt false false) 168 8 = true := by decide +kernel
private theorem check176 : allFrom (groupAt false false) 176 8 = true := by decide +kernel
private theorem check184 : allFrom (groupAt false false) 184 8 = true := by decide +kernel
private theorem check192 : allFrom (groupAt false false) 192 8 = true := by decide +kernel
private theorem check200 : allFrom (groupAt false false) 200 8 = true := by decide +kernel
private theorem check208 : allFrom (groupAt false false) 208 8 = true := by decide +kernel
private theorem check216 : allFrom (groupAt false false) 216 8 = true := by decide +kernel
private theorem check224 : allFrom (groupAt false false) 224 8 = true := by decide +kernel
private theorem check232 : allFrom (groupAt false false) 232 8 = true := by decide +kernel
private theorem check240 : allFrom (groupAt false false) 240 8 = true := by decide +kernel
private theorem check248 : allFrom (groupAt false false) 248 8 = true := by decide +kernel
theorem verifyNetwork0 (i : Nat) (hi : i < 256) : groupAt false false i = true := by
  by_cases h0 : i < 8
  · exact certificate_getAll check0 (by omega) h0
  by_cases h8 : i < 16
  · exact certificate_getAll check8 (by omega) h8
  by_cases h16 : i < 24
  · exact certificate_getAll check16 (by omega) h16
  by_cases h24 : i < 32
  · exact certificate_getAll check24 (by omega) h24
  by_cases h32 : i < 40
  · exact certificate_getAll check32 (by omega) h32
  by_cases h40 : i < 48
  · exact certificate_getAll check40 (by omega) h40
  by_cases h48 : i < 56
  · exact certificate_getAll check48 (by omega) h48
  by_cases h56 : i < 64
  · exact certificate_getAll check56 (by omega) h56
  by_cases h64 : i < 72
  · exact certificate_getAll check64 (by omega) h64
  by_cases h72 : i < 80
  · exact certificate_getAll check72 (by omega) h72
  by_cases h80 : i < 88
  · exact certificate_getAll check80 (by omega) h80
  by_cases h88 : i < 96
  · exact certificate_getAll check88 (by omega) h88
  by_cases h96 : i < 104
  · exact certificate_getAll check96 (by omega) h96
  by_cases h104 : i < 112
  · exact certificate_getAll check104 (by omega) h104
  by_cases h112 : i < 120
  · exact certificate_getAll check112 (by omega) h112
  by_cases h120 : i < 128
  · exact certificate_getAll check120 (by omega) h120
  by_cases h128 : i < 136
  · exact certificate_getAll check128 (by omega) h128
  by_cases h136 : i < 144
  · exact certificate_getAll check136 (by omega) h136
  by_cases h144 : i < 152
  · exact certificate_getAll check144 (by omega) h144
  by_cases h152 : i < 160
  · exact certificate_getAll check152 (by omega) h152
  by_cases h160 : i < 168
  · exact certificate_getAll check160 (by omega) h160
  by_cases h168 : i < 176
  · exact certificate_getAll check168 (by omega) h168
  by_cases h176 : i < 184
  · exact certificate_getAll check176 (by omega) h176
  by_cases h184 : i < 192
  · exact certificate_getAll check184 (by omega) h184
  by_cases h192 : i < 200
  · exact certificate_getAll check192 (by omega) h192
  by_cases h200 : i < 208
  · exact certificate_getAll check200 (by omega) h200
  by_cases h208 : i < 216
  · exact certificate_getAll check208 (by omega) h208
  by_cases h216 : i < 224
  · exact certificate_getAll check216 (by omega) h216
  by_cases h224 : i < 232
  · exact certificate_getAll check224 (by omega) h224
  by_cases h232 : i < 240
  · exact certificate_getAll check232 (by omega) h232
  by_cases h240 : i < 248
  · exact certificate_getAll check240 (by omega) h240
  exact certificate_getAll check248 (by omega) hi

end Ruliology.CellularAutomata.Rule30TwoMirrors
end
