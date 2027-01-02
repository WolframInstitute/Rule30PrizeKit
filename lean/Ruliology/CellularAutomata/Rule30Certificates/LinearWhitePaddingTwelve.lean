module

public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePaddingChecks

/-! The checks for endings of at most `12` cells with `75` white ticks: the neighbor is black for `15`, then `39`, then `43` ticks before every block.
The pairs and triples choose the strips. -/

set_option Elab.async false

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
open Rule30FastImage Rule30StripCertificates

def start12 (l : Nat) : Nat × Nat × Nat :=
  if l = 10 then (16, 74, 1) else if l = 11 then (15, 75, 0) else if l = 8 then (14, 75, 0) else if l = 4 then (16, 75, 0) else (12, 75, 0)

set_option maxRecDepth 100000 in
private theorem start12_rest : ∀ l, l < 10 → clear 60 l (start12 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part10_0 : clearPart 60 10 (start12 10) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part10_1 : clearPart 60 10 (start12 10) 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part10_2 : clearPart 60 10 (start12 10) 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part10_3 : clearPart 60 10 (start12 10) 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part10_4 : clearPart 60 10 (start12 10) 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part10_5 : clearPart 60 10 (start12 10) 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part10_6 : clearPart 60 10 (start12 10) 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part10_7 : clearPart 60 10 (start12 10) 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part11_0 : clearPart 60 11 (start12 11) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part11_1 : clearPart 60 11 (start12 11) 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part11_2 : clearPart 60 11 (start12 11) 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part11_3 : clearPart 60 11 (start12 11) 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part11_4 : clearPart 60 11 (start12 11) 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part11_5 : clearPart 60 11 (start12 11) 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part11_6 : clearPart 60 11 (start12 11) 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem part11_7 : clearPart 60 11 (start12 11) 7 = true := by decide +kernel

theorem start12_ok : ∀ l, l < 12 → clear 60 l (start12 l) = true ∨ ∀ q, q < 8 → clearPart 60 l (start12 l) q = true
  | 10, _ => .inr fun | 0, _ => part10_0 | 1, _ => part10_1 | 2, _ => part10_2 | 3, _ => part10_3 | 4, _ => part10_4 | 5, _ => part10_5 | 6, _ => part10_6 | 7, _ => part10_7 | _+8, h => absurd h (by omega)
  | 11, _ => .inr fun | 0, _ => part11_0 | 1, _ => part11_1 | 2, _ => part11_2 | 3, _ => part11_3 | 4, _ => part11_4 | 5, _ => part11_5 | 6, _ => part11_6 | 7, _ => part11_7 | _+8, h => absurd h (by omega)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => .inl (start12_rest _ (by decide))
  | _+12, h => absurd h (by omega)

def step12_15 (l : Nat) : Nat × Nat := if l = 10 then (15, 0) else if l = 4 ∨ l = 6 ∨ l = 8 ∨ l = 11 then (14, 0) else (12, 0)

set_option maxRecDepth 100000 in
private theorem step12_15_rest : ∀ l, l < 10 → clean 75 15 36 l (step12_15 l) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem step12_15_10 : clean 75 15 36 10 (step12_15 10) = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem step12_15_11 : clean 75 15 36 11 (step12_15 11) = true := by decide +kernel

theorem step12_15_ok : ∀ l, l < 12 → clean 75 15 36 l (step12_15 l) = true
  | 10, _ => step12_15_10
  | 11, _ => step12_15_11
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => step12_15_rest _ (by decide)
  | _+12, h => absurd h (by omega)

def step12_39 (l : Nat) : Nat × Nat := if l = 8 ∨ l = 10 then (12, 0) else (8, 0)

set_option maxRecDepth 100000 in
theorem step12_39_ok : ∀ l, l < 12 → clean 75 39 32 l (step12_39 l) = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
