module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30PeriodTwoSideways
public import Ruliology.CellularAutomata.Rule30DrivenPrefix
public import Ruliology.CellularAutomata.Rule30StripCertificates
public import Ruliology.CellularAutomata.Rule30PeriodTwoLadder
public import Ruliology.CellularAutomata.Rule30Ether

/-!
# Odd parity and 18-cell pre-deviation laws for Period-2 white-gate mismatches

Proves that every positive first deviation of the white-step Period-2 gate `u R` from `[i % 2 = 1]`
occurs at an odd sample `s` (`first_deviation_odd`, `least_deviation_zero_or_odd`,
`extend_even_cut`), and that every odd first deviation `s = 2 * m + 1 ≥ 7` fixes all `18` cells
across the three preceding six-cell rows `37, 60, 6` at ticks `4 * m, 4 * m + 1, 4 * m + 2`
(`pre_deviation_patterns`, `fixed_neighborhood`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EtherFirstDeviationLaws

open Rule30Jen Rule30Ether Rule30PeriodTwoCoupled Rule30PeriodTwoSideways
open Rule30DrivenPrefix (step)
open Rule30StripCertificates (allBelow allBelow_spec)
open Rule30PeriodTwoLadder (enc enc_lt testBit_enc)

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

/-- The Period-2 white-step gate `u R i` matches the alternating target `[i % 2 = 1]` for all `i < s`. -/
def GoodBefore (R : Nat → Bool) (s : Nat) : Prop :=
  ∀ i < s, u R i = decide (i%2=1)

theorem deviation_at_zero (R : Nat → Bool) : u R 0 = true ↔ R 1 = false ∧ R 2 = false := by
  change rule true (R 1) (R 2) = true ↔ _
  cases R 1 <;> cases R 2 <;> decide

theorem first_deviation_odd (R : Nat → Bool) (s : Nat) (pos : 0 < s) (even : s%2=0)
    (h : ∀ i < s, u R i = decide (i%2=1)) : u R s = decide (s%2=1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  have a : drv altCol R (2*i+1) 1 = true := (h i (by omega)).trans (decide_eq_true (by omega))
  have b : drv altCol R (2*i+2) 1 = true := by
    rw [drv,drv_col0,a]
    simp [rule,altCol,show (2*i+1)%2=1 by omega]
  rw [u,show 2*i.succ+1=2*i+2+1 by omega,drv,drv_col0,b]
  simp [rule,altCol,even,show (2*i+2)%2=0 by omega]

theorem least_deviation_zero_or_odd {R s} (h : GoodBefore R s)
    (bad : u R s ≠ decide (s%2=1)) : s=0 ∨ s%2=1 := by
  by_cases hz : s=0
  · exact Or.inl hz
  by_cases ho : s%2=1
  · exact Or.inr ho
  exact (bad (first_deviation_odd R s (by omega) (by omega) h)).elim

theorem extend_even_cut {R s} (h : GoodBefore R s) (pos : 0 < s) (even : s%2=0) :
    GoodBefore R (s+1) := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (show i ≤ s by omega) with lt|rfl
  · exact h i lt
  · exact first_deviation_odd R i pos even h

/-- Packed `n`-bit integer encoding columns `1 .. n` of `drv altCol R t`. -/
def prefixAt (R : Nat → Bool) (t n : Nat) := enc (fun i => drv altCol R t (i+1)) n

theorem prefix_bit (R : Nat → Bool) (t n i : Nat) (hi : i < n) :
    (prefixAt R t n).testBit i = drv altCol R t (i+1) := by
  rw [prefixAt,testBit_enc,decide_eq_true hi,Bool.true_and]

private theorem cut (R : Nat → Bool) (t a n : Nat) (h : n ≤ a) :
    prefixAt R t n = prefixAt R t a % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i<n
  · rw [prefix_bit _ _ _ _ hi,prefix_bit _ _ _ _ (by omega),decide_eq_true hi,Bool.true_and]
  · simp only [prefixAt,testBit_enc,decide_eq_false hi,Bool.false_and]

private theorem next (R : Nat → Bool) (t n : Nat) :
    prefixAt R (t+1) n = step (altCol t) (prefixAt R t (n+1)) % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i<n
  · rw [decide_eq_true hi,Bool.true_and,Rule30DrivenPrefix.step_bit,
      prefix_bit _ _ _ _ hi,prefix_bit _ _ _ _ (by omega),prefix_bit _ _ _ _ (by omega),
      prefix_bit _ _ _ _ (by omega)]
    cases i <;> simp [drv,rule,drv_col0,Nat.add_assoc]
  · simp only [prefixAt,testBit_enc,decide_eq_false hi,Bool.false_and]

private def allowed : Nat → Nat
  | 0 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 1 => 0x222822008208208020a8020082202080220022808028000020a802000220208
  | 2 => 0x802000008200020080200000020000000020000080000200802000000200
  | _ => 0x802000008000000080200000000000000020000080000000802000000000

/-- Admissible `12`-bit packed triples of four-cell prefixes across ticks `4 * m, 4 * m + 1, 4 * m + 2` immediately before a first odd gate deviation at `2 * m + 1`. -/
def patterns : Nat → List Nat
  | 0 => [0x362,0x3e2,0x3e9,0x643,0x645,0x64d,0x6c3,0x6c5,0x721,0x72e,
          0xb62,0xba1,0xba6,0xbaa,0xe43,0xe4d,0xf21,0xf26,0xf2e]
  | 1 => [0x3e9,0x643,0x645,0x6c3,0x6c5,0xba1,0xe43]
  | 2 => [0x3e9,0x6c5]
  | _ => [0x6c5]

/-- Packs the low four bits of three consecutive row prefixes `x, y, z` into a `12`-bit integer. -/
def threeRows (x y z : Nat) := x%16 + 16*(y%16) + 256*(z%16)

private def transfer (m x : Nat) :=
  let y := step true x % 2048
  let z := step false y % 1024
  let w := step true z % 512
  !(allowed m).testBit (x%256) || y.testBit 0 ||
    (bif w.testBit 0 then (allowed (m+1)).testBit (step false w % 256)
     else (patterns m).contains (threeRows x y z) &&
       (decide (m<3) || (x%64==37 && y%64==60 && z%64==6)))

private theorem checked (m : Nat) : allBelow (transfer m) 4096 = true := by
  match m with
  | 0 | 1 | 2 => decide +kernel
  | _+3 =>
    change allBelow (transfer 3) 4096 = true
    decide +kernel

private theorem block_step {R : Nat → Bool} {m : Nat}
    (mem : (allowed m).testBit (prefixAt R (4*m) 8) = true)
    (gate : u R (2*m) = false) :
    (u R (2*m+1) = true →
      (allowed (m+1)).testBit (prefixAt R (4*(m+1)) 8) = true) ∧
    (u R (2*m+1) = false →
      threeRows (prefixAt R (4*m) 12) (prefixAt R (4*m+1) 11) (prefixAt R (4*m+2) 10)
        ∈ patterns m ∧
      (3 ≤ m → prefixAt R (4*m) 6 = 37 ∧ prefixAt R (4*m+1) 6 = 60 ∧
        prefixAt R (4*m+2) 6 = 6)) := by
  have h := allBelow_spec (checked m) (prefixAt R (4*m) 12) (enc_lt _ _)
  have ev : altCol (4*m) = true := by simp [altCol]; omega
  have od : altCol (4*m+1) = false := by simp [altCol]; omega
  have ev' : altCol (4*m+2) = true := by simp [altCol]; omega
  have od' : altCol (4*m+3) = false := by simp [altCol]; omega
  have g : (prefixAt R (4*m+1) 11).testBit 0 = false := by
    rw [prefix_bit _ _ _ _ (by decide),show 4*m+1=2*(2*m)+1 by omega]
    exact gate
  have g' : (prefixAt R (4*m+3) 9).testBit 0 = u R (2*m+1) := by
    rw [prefix_bit _ _ _ _ (by decide),show 4*m+3=2*(2*m+1)+1 by omega]; rfl
  have a := next R (4*m) 11
  have b := next R (4*m+1) 10
  have c := next R (4*m+2) 9
  have d := next R (4*m+3) 8
  rw [ev] at a
  rw [od] at b
  rw [ev'] at c
  rw [od'] at d
  rw [cut R (4*m) 12 8 (by decide)] at mem
  simp only [transfer,← a,← b,← c,← d,mem,g,g',Bool.not_true,Bool.false_or] at h
  rw [show 4*(m+1)=4*m+4 by omega,cut R (4*m) 12 6 (by decide),
    cut R (4*m+1) 11 6 (by decide),cut R (4*m+2) 10 6 (by decide)]
  cases hv : u R (2*m+1) <;> simp [hv] at h ⊢
  · exact ⟨h.1,fun hm => and_assoc.mp (h.2.resolve_left (by omega))⟩
  · exact h

private theorem retained {R m} (h : GoodBefore R (2*m)) :
    (allowed m).testBit (prefixAt R (4*m) 8) = true := by
  induction m with
  | zero =>
    have e : allBelow (allowed 0).testBit 256 = true := by decide +kernel
    exact allBelow_spec e _ (enc_lt _ 8)
  | succ m ih =>
    have pre : GoodBefore R (2*m) := fun i hi => h i (by omega)
    apply (block_step (ih pre) ((h _ (by omega)).trans (decide_eq_false (by omega)))).1
    exact (h _ (by omega)).trans (decide_eq_true (by omega))

theorem pre_deviation_patterns {R m} (h : GoodBefore R (2*m+1)) (bad : u R (2*m+1) = false) :
    threeRows (prefixAt R (4*m) 12) (prefixAt R (4*m+1) 11) (prefixAt R (4*m+2) 10)
        ∈ patterns m ∧
      (3 ≤ m → prefixAt R (4*m) 6 = 37 ∧ prefixAt R (4*m+1) 6 = 60 ∧
        prefixAt R (4*m+2) 6 = 6) := by
  have pre : GoodBefore R (2*m) := fun i hi => h i (by omega)
  exact (block_step (retained pre) ((h _ (by omega)).trans (decide_eq_false (by omega)))).2 bad

theorem fixed_neighborhood {R m} (h : GoodBefore R (2*m+1)) (bad : u R (2*m+1) = false)
    (hm : 3 ≤ m) (i : Nat) (hi : i < 6) :
    drv altCol R (4*m) (i+1) = (37 : Nat).testBit i ∧
    drv altCol R (4*m+1) (i+1) = (60 : Nat).testBit i ∧
    drv altCol R (4*m+2) (i+1) = (6 : Nat).testBit i := by
  obtain ⟨a,b,c⟩ := (pre_deviation_patterns h bad).2 hm
  rw [← c,← b,← a,prefix_bit _ _ _ _ hi,prefix_bit _ _ _ _ hi,prefix_bit _ _ _ _ hi]
  exact ⟨rfl,rfl,rfl⟩

end Ruliology.CellularAutomata.Rule30EtherFirstDeviationLaws
