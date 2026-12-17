module

public import Ruliology.CellularAutomata.Rule30Jen

/-! The nine-site band of `Rule30NegabinaryTripling`. On an eleven-cell strip with arbitrary exterior cells, a
step that avoids a horizontal `101` on both rows lowers a ten-bit rank (`ranks`) or keeps it and lets the first ten
cells force their next values (`predict`). `verified` checks this law by `decide +kernel` over all 8192 inputs of
the strip and its two exterior cells; `nine` then excludes permanent avoidance with `Rule30Jen`. -/

@[expose] public section

/-! A width-eleven strip has nine possible centres
of 101. Its exterior cells at each step can be arbitrary.
The kernel checks all 8192 assignments of the thirteen input bits.
The certificate gives each allowed vertex a ten-bit rank. A step either
lowers rank, or forces the next ten leftmost bits from the current ten.
No graph algorithm or generator is trusted. -/
namespace Ruliology.CellularAutomata.Rule30NegabinaryTripling.Nine
open Ruliology.CellularAutomata.Rule30Jen

def hole (a b c : Bool) : Bool := a && !b && c

def clean (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bool) : Bool :=
    !(hole a0 a1 a2) &&
    !(hole a1 a2 a3) &&
    !(hole a2 a3 a4) &&
    !(hole a3 a4 a5) &&
    !(hole a4 a5 a6) &&
    !(hole a5 a6 a7) &&
    !(hole a6 a7 a8) &&
    !(hole a7 a8 a9) &&
    !(hole a8 a9 a10)

def proj (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 _a10 : Bool) : List Bool := [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9]

def ranks : Nat := 0x83a0d00214000006d9b50000000000781df819ee000000000000000000004554c001004f6184e52e00000000000000000000000000000000000000002d0a4000e3000001a4621ecdb00078354d5304be000000000000000000000000000000000000000000000000000000000000000000000000000000002b8ad000bb00000689a1000000000049a572308b7ec200016f000000641872565001cb0dc365715700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002392800071000002f0b00000000000415043b0eb000000000000000000003483900256096550881c796220014f000006b5ac000000000051654509416759c00008000007c1e27056c001be39627374d7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d51e000d4000002007e00000000002f0bc244900000000000000000000028a530009f1805f4cc670000000000000000000000000000000000000000711c3001610000094a510bc2e002505464f5254715937000530000025895000000000044d123f4fc00000000000000000000338c40024e10a4d0fc3e3c8f100109000006017f00000000004ea4c461176cdb200004000007a9e86a00b001a55c61159d5f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006424b0003800000729cb00000000000864a06c1a000000000000000000002f159000af1c06f49c8d00000000000000000000000000000000000000002e04e002490000011c4621e4800084324c848d22000000000000000000000000000000000000000000000000000000000000000000000000000000007be47001e10000066d9a000000000091a45912436f5bc0016b0000090a41898e4002403723f358c262525000cb00000228890000000000140ba12c4a000000000000000000002723e0009916c5a4c064000000000000000000000000000000000000000071dc600164000008f63c0d4340023b56e3a559551a134000610000028ca000000000004390d3dcf600000000000000000000354d500239302382f4923fcfe00114000005e97900000000004e2374b52c6098100001000007b5ec5d405001b4032135c9688320b00212000006a5a60000000000779dd815eb000000000000000000004294b000f34f2174e91900000000000000000000000000000000000000002cc97000e20000015c541e8da00077314cf10c40000000000000000000000000000000000000000000000000000000000000000000000000000000002b0ab000bc000006819f000000000047e36208817e81f0016e0000005c1672162001c50c4305494a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001cd1a0006c0000029ca6000000000040d023a8e90000000000000000000034428002340923304410792210014e000006adaa0000000000512325013f65d960000700000771db70169001b937e2503c0e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c51d000d5000001f0790000000000294b51ac6a00000000000000000000286300009e1785d4c86600000000000000000000000000000000000000006e1b700160000008be2e0b42c0022d5362c4f93b155360005200000250930000000000445103ecfa00000000000000000000334c30022b1062a0f43c3b8ed00106000005f97d00000000004a6293a0e76bdae0000300000799e369c090019e5b610398de755d40022800000709bf0000000000765d87c5f0000000000000000000008915000223522205194300000000000000000000000000000000000000002d8bc000e00000023c721fcd80007d0e8d309823000000000000000000000000000000000000000000000000000000000000000000000000000000002a4a8000b10000087e1e000000000046e1d1d4747d41d0021c0000004c126521b001920a8297dd8e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008693a0021900000459010000000000421073c0ef0000000000000000000085a150020f82a09822077a604001e7000006c5b0000000000080e0280600691a30000a000007fdfe7f570001fc599f95795d63df80002b00000655930000000000079f605414000000000000000000002c958000aa1b86d4707600000000000000000000000000000000000000002dc4d001f40000011444219f30008331cc648520000000000000000000000000000000000000000000000000000000000000000000000000000000007c1f2001da0000066598000000000075dd674dd26edba0016a00000745d073ce1001ce365cd0ec2762124000ca0000022085000000000013cb9124480000000000000000000026dcc00098164584bc63000000000000000000000000000000000000000072dcb00163000006458d0cc320018c5698b55153195310005c000002749a00000000004310b3d4f400000000000000000000340cc0018a2fd871444c3e4f80010f000005e17700000000004d5864ad2a5f17b0000000000615845d002001830197603573

def level (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : Bool) : Nat :=
  (ranks >>> (10 * (1024 * a0.toNat + 512 * a1.toNat + 256 * a2.toNat + 128 * a3.toNat + 64 * a4.toNat + 32 * a5.toNat + 16 * a6.toNat + 8 * a7.toNat + 4 * a8.toNat + 2 * a9.toNat + 1 * a10.toNat))) % 1024

def predict : List Bool → List Bool
  | [false, false, false, false, false, false, false, false, false, false] => [false, false, false, false, false, false, false, false, false, false]
  | [false, false, false, false, true, false, false, true, true, true] => [true, false, false, true, true, true, true, true, false, false]
  | [false, false, false, true, false, false, true, true, true, true] => [false, false, true, true, true, true, true, false, false, false]
  | [false, false, true, false, false, true, true, true, true, true] => [false, true, true, true, true, true, false, false, false, false]
  | [false, false, true, true, true, false, false, true, true, true] => [true, true, true, false, false, true, true, true, false, false]
  | [false, false, true, true, true, true, true, false, false, false] => [true, true, true, false, false, false, false, true, false, false]
  | [false, true, false, false, true, true, true, true, true, false] => [true, true, true, true, true, false, false, false, false, true]
  | [false, true, true, true, false, false, true, true, true, false] => [true, true, false, false, true, true, true, false, false, true]
  | [false, true, true, true, true, true, false, false, false, false] => [true, true, false, false, false, false, true, false, false, true]
  | [true, false, false, false, false, true, false, false, true, true] => [false, true, false, false, true, true, true, true, true, false]
  | [true, false, false, true, true, true, false, false, true, true] => [false, true, true, true, false, false, true, true, true, false]
  | [true, false, false, true, true, true, true, true, false, false] => [true, true, true, true, false, false, false, false, true, false]
  | [true, true, false, false, false, false, true, false, false, true] => [false, false, true, false, false, true, true, true, true, true]
  | [true, true, false, false, true, true, true, false, false, true] => [false, false, true, true, true, false, false, true, true, true]
  | [true, true, true, false, false, false, false, true, false, false] => [false, false, false, true, false, false, true, true, true, true]
  | [true, true, true, false, false, true, true, true, false, false] => [true, false, false, true, true, true, false, false, true, true]
  | [true, true, true, true, false, false, false, false, true, false] => [false, false, false, false, true, false, false, true, true, true]
  | [true, true, true, true, true, false, false, false, false, true] => [true, false, false, false, false, true, false, false, true, true]
  | _ => []

def law (l a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 r : Bool) : Bool :=
  !(clean a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 && clean (rule l a0 a1) (rule a0 a1 a2) (rule a1 a2 a3) (rule a2 a3 a4) (rule a3 a4 a5) (rule a4 a5 a6) (rule a5 a6 a7) (rule a6 a7 a8) (rule a7 a8 a9) (rule a8 a9 a10) (rule a9 a10 r)) ||
  (decide (level (rule l a0 a1) (rule a0 a1 a2) (rule a1 a2 a3) (rule a2 a3 a4) (rule a3 a4 a5) (rule a4 a5 a6) (rule a5 a6 a7) (rule a6 a7 a8) (rule a7 a8 a9) (rule a8 a9 a10) (rule a9 a10 r) < level a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) ||
    (decide (level (rule l a0 a1) (rule a0 a1 a2) (rule a1 a2 a3) (rule a2 a3 a4) (rule a3 a4 a5) (rule a4 a5 a6) (rule a5 a6 a7) (rule a6 a7 a8) (rule a7 a8 a9) (rule a8 a9 a10) (rule a9 a10 r) = level a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) &&
     decide (predict (proj a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) = proj (rule l a0 a1) (rule a0 a1 a2) (rule a1 a2 a3) (rule a2 a3 a4) (rule a3 a4 a5) (rule a4 a5 a6) (rule a5 a6 a7) (rule a6 a7 a8) (rule a7 a8 a9) (rule a8 a9 a10) (rule a9 a10 r))))

def both (p : Bool → Bool) : Bool := p false && p true

theorem passed {p : Bool → Bool} (h : both p = true) (x : Bool) : p x = true := by
  cases x
  · exact (Bool.and_eq_true_iff.mp h).1
  · exact (Bool.and_eq_true_iff.mp h).2

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem verified : (both fun l => both fun a0 => both fun a1 => both fun a2 => both fun a3 => both fun a4 => both fun a5 => both fun a6 => both fun a7 => both fun a8 => both fun a9 => both fun a10 => both fun r => law l a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 r) = true := by decide +kernel

theorem tested (l a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 r : Bool) : law l a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 r = true :=
  (passed (passed (passed (passed (passed (passed (passed (passed (passed (passed (passed (passed (passed verified l) a0) a1) a2) a3) a4) a5) a6) a7) a8) a9) a10) r)

def clear (x : Int) (t : Nat) := clean (cell t (x + 0)) (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3)) (cell t (x + 4)) (cell t (x + 5)) (cell t (x + 6)) (cell t (x + 7)) (cell t (x + 8)) (cell t (x + 9)) (cell t (x + 10))
def rank (x : Int) (t : Nat) := level (cell t (x + 0)) (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3)) (cell t (x + 4)) (cell t (x + 5)) (cell t (x + 6)) (cell t (x + 7)) (cell t (x + 8)) (cell t (x + 9)) (cell t (x + 10))
def face (x : Int) (t : Nat) := proj (cell t (x + 0)) (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3)) (cell t (x + 4)) (cell t (x + 5)) (cell t (x + 6)) (cell t (x + 7)) (cell t (x + 8)) (cell t (x + 9)) (cell t (x + 10))

theorem edge (x : Int) (t : Nat) (u : clear x t = true) (v : clear x (t+1) = true) :
    rank x (t+1) < rank x t ∨
    (rank x (t+1) = rank x t ∧ predict (face x t) = face x (t+1)) := by
  have h0 : (cell (t+1) (x + 0)) = rule (cell t (x - 1)) (cell t (x + 0)) (cell t (x + 1)) := by
    rw [cell, show x + 0 - 1 = x - 1 by omega,
        show x + 0 + 1 = x + 1 by omega]
  have h1 : (cell (t+1) (x + 1)) = rule (cell t (x + 0)) (cell t (x + 1)) (cell t (x + 2)) := by
    rw [cell, show x + 1 - 1 = x + 0 by omega,
        show x + 1 + 1 = x + 2 by omega]
  have h2 : (cell (t+1) (x + 2)) = rule (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3)) := by
    rw [cell, show x + 2 - 1 = x + 1 by omega,
        show x + 2 + 1 = x + 3 by omega]
  have h3 : (cell (t+1) (x + 3)) = rule (cell t (x + 2)) (cell t (x + 3)) (cell t (x + 4)) := by
    rw [cell, show x + 3 - 1 = x + 2 by omega,
        show x + 3 + 1 = x + 4 by omega]
  have h4 : (cell (t+1) (x + 4)) = rule (cell t (x + 3)) (cell t (x + 4)) (cell t (x + 5)) := by
    rw [cell, show x + 4 - 1 = x + 3 by omega,
        show x + 4 + 1 = x + 5 by omega]
  have h5 : (cell (t+1) (x + 5)) = rule (cell t (x + 4)) (cell t (x + 5)) (cell t (x + 6)) := by
    rw [cell, show x + 5 - 1 = x + 4 by omega,
        show x + 5 + 1 = x + 6 by omega]
  have h6 : (cell (t+1) (x + 6)) = rule (cell t (x + 5)) (cell t (x + 6)) (cell t (x + 7)) := by
    rw [cell, show x + 6 - 1 = x + 5 by omega,
        show x + 6 + 1 = x + 7 by omega]
  have h7 : (cell (t+1) (x + 7)) = rule (cell t (x + 6)) (cell t (x + 7)) (cell t (x + 8)) := by
    rw [cell, show x + 7 - 1 = x + 6 by omega,
        show x + 7 + 1 = x + 8 by omega]
  have h8 : (cell (t+1) (x + 8)) = rule (cell t (x + 7)) (cell t (x + 8)) (cell t (x + 9)) := by
    rw [cell, show x + 8 - 1 = x + 7 by omega,
        show x + 8 + 1 = x + 9 by omega]
  have h9 : (cell (t+1) (x + 9)) = rule (cell t (x + 8)) (cell t (x + 9)) (cell t (x + 10)) := by
    rw [cell, show x + 9 - 1 = x + 8 by omega,
        show x + 9 + 1 = x + 10 by omega]
  have h10 : (cell (t+1) (x + 10)) = rule (cell t (x + 9)) (cell t (x + 10)) (cell t (x + 11)) := by
    rw [cell, show x + 10 - 1 = x + 9 by omega,
        show x + 10 + 1 = x + 11 by omega]
  unfold clear at u v
  unfold rank face
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] at v ⊢
  have h := tested (cell t (x - 1)) (cell t (x + 0)) (cell t (x + 1)) (cell t (x + 2)) (cell t (x + 3)) (cell t (x + 4)) (cell t (x + 5)) (cell t (x + 6)) (cell t (x + 7)) (cell t (x + 8)) (cell t (x + 9)) (cell t (x + 10)) (cell t (x + 11))
  simp only [law, u, v, Bool.and_true, Bool.not_true, Bool.false_or,
             Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem stable (r : Nat → Nat) (N : Nat) (step : ∀ t, N ≤ t → r (t+1) ≤ r t) :
    ∃ S, N ≤ S ∧ ∀ t, S ≤ t → r t = r S := by
  suffices aux : ∀ k s, N ≤ s → r s = k → ∃ S, N ≤ S ∧ ∀ t, S ≤ t → r t = r S from
    aux (r N) N (Nat.le_refl _) rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro s hs e
    by_cases h : ∀ t, s ≤ t → r t = r s
    · exact ⟨s, hs, h⟩
    apply Classical.byContradiction
    intro hn
    apply h
    intro t ht
    have d : r t ≤ r s := by
      induction ht with
      | refl => exact Nat.le_refl _
      | @step i hi h' => exact Nat.le_trans (step i (Nat.le_trans hs hi)) h'
    by_cases z : r t = r s
    · exact z
    · exact False.elim (hn (ih (r t) (by omega) t (by omega) rfl))

theorem forced (x : Int) (N : Nat) (h : ∀ t, N ≤ t → clear x t = true) : False := by
  have f (t) (ht : N ≤ t) := edge x t (h t ht) (h (t+1) (by omega))
  obtain ⟨s, hs, c⟩ := stable (rank x) N (by
    intro t ht
    rcases f t ht with e | e
    · exact Nat.le_of_lt e
    · exact Nat.le_of_eq e.1)
  have fixed (t) (ht : s ≤ t) : face x (t+1) = predict (face x t) := by
    rcases f t (by omega) with e | e
    · rw [c t ht, c (t+1) (by omega)] at e
      exact False.elim (Nat.lt_irrefl _ e)
    · exact e.2.symm
  obtain ⟨i, j, lt, _, eq⟩ := pigeonhole 10 (fun m => face x (s+m)) (fun _ => rfl)
  have agree (t : Nat) (ht : s+i ≤ t) : face x (t + (j-i)) = face x t := by
    induction ht with
    | refl => rw [show s+i+(j-i) = s+j by omega]; exact eq.symm
    | @step t ht ih =>
      rw [show t+1+(j-i) = t+(j-i)+1 by omega, fixed _ (Nat.le_trans (Nat.le_add_right s i) (Nat.le_trans ht (Nat.le_add_right _ _))),
          fixed t (Nat.le_trans (Nat.le_add_right s i) ht), ih]
  have pair (t : Nat) (ht : s+i ≤ t) :
      cell (t+(j-i)) x = cell t x ∧ cell (t+(j-i)) (x+1) = cell t (x+1) := by
    have a := agree t ht
    simp only [face, proj, Int.add_zero, List.cons.injEq] at a
    exact ⟨a.1, a.2.1⟩
  exact not_adjacent x ⟨s+i, j-i, by omega, fun t ht => (pair t ht).1⟩
    ⟨s+i, j-i, by omega, fun t ht => (pair t ht).2⟩

/-- Every nine consecutive sites contain the centre of a spatial 101 arbitrarily late. -/
theorem nine (start : Int) (N : Nat) :
    ∃ t : Nat, N ≤ t ∧ ∃ i : Int, start ≤ i ∧ i ≤ start+8 ∧
      cell t (i-1) = true ∧ cell t i = false ∧ cell t (i+1) = true := by
  apply Classical.byContradiction
  intro no
  have avoid (t : Nat) (ht : N ≤ t) (i : Int) (hi : start ≤ i) (hj : i ≤ start+8) :
      hole (cell t (i-1)) (cell t i) (cell t (i+1)) = false := by
    cases h₁ : cell t (i-1) <;> cases h₂ : cell t i <;> cases h₃ : cell t (i+1)
      <;> first | rfl | exact False.elim (no ⟨t, ht, i, hi, hj, h₁, h₂, h₃⟩)
  let x := start - 1
  apply forced x N
  intro t ht
  have aux (x : Int) (e : x = start - 1) : clear x t = true := by
    have q1 := avoid t ht (x+1) (by omega) (by omega)
    rw [show x + 1 - 1 = x + 0 by omega, show x + 1 + 1 = x + 2 by omega] at q1
    have q2 := avoid t ht (x+2) (by omega) (by omega)
    rw [show x + 2 - 1 = x + 1 by omega, show x + 2 + 1 = x + 3 by omega] at q2
    have q3 := avoid t ht (x+3) (by omega) (by omega)
    rw [show x + 3 - 1 = x + 2 by omega, show x + 3 + 1 = x + 4 by omega] at q3
    have q4 := avoid t ht (x+4) (by omega) (by omega)
    rw [show x + 4 - 1 = x + 3 by omega, show x + 4 + 1 = x + 5 by omega] at q4
    have q5 := avoid t ht (x+5) (by omega) (by omega)
    rw [show x + 5 - 1 = x + 4 by omega, show x + 5 + 1 = x + 6 by omega] at q5
    have q6 := avoid t ht (x+6) (by omega) (by omega)
    rw [show x + 6 - 1 = x + 5 by omega, show x + 6 + 1 = x + 7 by omega] at q6
    have q7 := avoid t ht (x+7) (by omega) (by omega)
    rw [show x + 7 - 1 = x + 6 by omega, show x + 7 + 1 = x + 8 by omega] at q7
    have q8 := avoid t ht (x+8) (by omega) (by omega)
    rw [show x + 8 - 1 = x + 7 by omega, show x + 8 + 1 = x + 9 by omega] at q8
    have q9 := avoid t ht (x+9) (by omega) (by omega)
    rw [show x + 9 - 1 = x + 8 by omega, show x + 9 + 1 = x + 10 by omega] at q9
    simp only [clear, clean, q1, q2, q3, q4, q5, q6, q7, q8, q9, Bool.not_false, Bool.and_true]
  exact aux x rfl

end Ruliology.CellularAutomata.Rule30NegabinaryTripling.Nine
