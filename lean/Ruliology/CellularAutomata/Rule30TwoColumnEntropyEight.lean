module

public import Ruliology.CellularAutomata.Rule30Certificates.TwoColumnEntropyEight
public import Ruliology.CellularAutomata.Rule30TwoColumnEntropy

/-!
# Rule 30 two-column word growth: `O((5235 / 2321) ^ n)` via a 32,615-state strip eigenvector

Every realizable length-`(m + 1)` two-column word `(evol x t a, evol x t (a + 1))` (`0 ≤ t ≤ m`,
`x : Int → Bool`) is reconstructed from the shifted center trace `b_t = evol x t (a + 1)` (`t < m`),
the compatible OR trace `o_t = evol x t (a + 1) || evol x t (a + 2)` (`t < m`), and the two final
bits `(evol x m a, evol x m (a + 1))`, reusing `Rule30TwoColumnEntropy.decodeTwoCol`.

Using the minimized 32,615-state width-8 eastern-strip subset automaton and 24-bit integer
super-eigenvector in `Rule30Certificates.TwoColumnEntropyEight`, this module proves:
* `twoColCount_succ_le_eight`: `2321 ^ m * twoColCount a (m + 1) ≤ 97 * 5235 ^ m`
* `twoColCount_le_eight`: `twoColCount a n ≤ 43 * 5235 ^ n / 2321 ^ n`
* `twoColCount_le_203_90`: `twoColCount a n ≤ 43 * 203 ^ n / 90 ^ n`
* `rate_eight_lt_seven`: `5235 * 65 < 148 * 2321` (strictly sharper than `Rule30TwoColumnEntropy`)
* `rate_lt_20_17`: `5235 ^ 17 < 2 ^ 20 * 2321 ^ 17` (`log₂(5235/2321) < 20/17`)
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoColumnEntropyEight

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30LeftRichnessStripCert
open Rule30TwoColumnEntropy Rule30Certificates.TwoColumnEntropyEight

/-! ### Width-8 Strip Soundness -/

private theorem ite_bool_le (b : Bool) (k : Nat) : (if b then k else 0) ≤ k := by
  cases b <;> simp

private theorem ite_eq_toNat_mul (b : Bool) (k : Nat) :
    (if b then k else 0) = b.toNat * k := by
  cases b <;> simp

private theorem testBit_toNat_add_mul (b : Bool) (m : Nat) : ∀ k : Nat,
    (b.toNat + 2 * m).testBit k = match k with | 0 => b | k + 1 => m.testBit k
  | 0 => by cases b <;> simp [Nat.testBit_zero] <;> omega
  | k + 1 => by
    rw [Nat.testBit_succ]
    have hdiv : (b.toNat + 2 * m) / 2 = m := by cases b <;> simp [Bool.toNat] <;> omega
    rw [hdiv]

private theorem code7_lt (f : Nat → Bool) : code7 f < 128 := by
  unfold code7
  have h0 := ite_bool_le (f 0) 1
  have h1 := ite_bool_le (f 1) 2
  have h2 := ite_bool_le (f 2) 4
  have h3 := ite_bool_le (f 3) 8
  have h4 := ite_bool_le (f 4) 16
  have h5 := ite_bool_le (f 5) 32
  have h6 := ite_bool_le (f 6) 64
  omega

private theorem code7_testBit (f : Nat → Bool) (j : Nat) (hj : j < 7) :
    (code7 f).testBit j = f j := by
  have hval : code7 f =
      (f 0).toNat + 2 * ((f 1).toNat + 2 * ((f 2).toNat + 2 * ((f 3).toNat +
      2 * ((f 4).toNat + 2 * ((f 5).toNat + 2 * ((f 6).toNat + 2 * 0)))))) := by
    unfold code7
    simp only [ite_eq_toNat_mul]
    omega
  rw [hval]
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [testBit_toNat_add_mul]

private theorem code7_congr {f g : Nat → Bool} (h : ∀ j, j < 7 → f j = g j) :
    code7 f = code7 g := by
  unfold code7
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide)]

private def rStrip7 (x : Int → Bool) (t : Nat) : Nat :=
  code7 (fun j => evol x t ((j : Int) + 1))

private theorem rStrip7_succ (x : Int → Bool) (t : Nat) :
    rStrip7 x (t + 1) = nextCode7 (evol x t 0) (rStrip7 x t) (evol x t 8) := by
  unfold rStrip7 nextCode7
  apply code7_congr
  intro j hj
  change rule (evol x t ((j : Int) + 1 - 1)) (evol x t ((j : Int) + 1))
    (evol x t ((j : Int) + 1 + 1)) = _
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [code7_testBit _ 0 (by decide), code7_testBit _ 1 (by decide)]; congr 1
  · rw [code7_testBit _ 0 (by decide), code7_testBit _ 1 (by decide), code7_testBit _ 2 (by decide)]
    congr 1
  · rw [code7_testBit _ 1 (by decide), code7_testBit _ 2 (by decide), code7_testBit _ 3 (by decide)]
    congr 1
  · rw [code7_testBit _ 2 (by decide), code7_testBit _ 3 (by decide), code7_testBit _ 4 (by decide)]
    congr 1
  · rw [code7_testBit _ 3 (by decide), code7_testBit _ 4 (by decide), code7_testBit _ 5 (by decide)]
    congr 1
  · rw [code7_testBit _ 4 (by decide), code7_testBit _ 5 (by decide), code7_testBit _ 6 (by decide)]
    congr 1
  · rw [code7_testBit _ 5 (by decide), code7_testBit _ 6 (by decide)]; congr 1

private def Submask (a b : Nat) : Prop :=
  ∀ k : Nat, a.testBit k = true → b.testBit k = true

private theorem submask_land {a b : Nat} (m : Nat) (h : Submask a b) :
    Submask (Nat.land a m) (Nat.land b m) := by
  intro k hk
  rw [testBit_land', Bool.and_eq_true] at hk ⊢
  exact ⟨h k hk.1, hk.2⟩

private theorem submask_lor {a1 a2 b1 b2 : Nat} (h1 : Submask a1 b1) (h2 : Submask a2 b2) :
    Submask (Nat.lor a1 a2) (Nat.lor b1 b2) := by
  intro k hk
  rw [testBit_lor', Bool.or_eq_true] at hk ⊢
  exact hk.elim (fun h => Or.inl (h1 k h)) (fun h => Or.inr (h2 k h))

private theorem submask_shl {a b : Nat} (n : Nat) (h : Submask a b) :
    Submask (Nat.shiftLeft a n) (Nat.shiftLeft b n) := by
  intro k hk
  rw [testBit_shl', Bool.and_eq_true] at hk ⊢
  exact ⟨hk.1, h (k - n) hk.2⟩

private theorem submask_shr {a b : Nat} (n : Nat) (h : Submask a b) :
    Submask (Nat.shiftRight a n) (Nat.shiftRight b n) := by
  intro k hk
  rw [testBit_shr'] at hk ⊢
  exact h (n + k) hk

private theorem submask_single {m s : Nat} (hms : m.testBit s = true) :
    Submask (Nat.shiftLeft 1 s) m := by
  intro k hk
  rw [testBit_shl', Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨hle, h1⟩ := hk
  have hks : k - s = 0 := by
    cases hdiff : k - s with
    | zero => rfl
    | succ d =>
      rw [hdiff] at h1
      have hlt : 1 < 2 ^ (d + 1) := by
        have hp : 2 ^ 1 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega
      rw [Nat.testBit_lt_two_pow hlt] at h1
      cases h1
  have heq : k = s := by omega
  rwa [heq]

private theorem dilate128_mono {a b : Nat} (h : Submask a b) :
    Submask (dilate128 a) (dilate128 b) := by
  unfold dilate128
  have h1 := submask_land d64 (submask_lor h (submask_shl 64 h))
  have h2 := submask_land d32 (submask_lor h1 (submask_shl 32 h1))
  have h3 := submask_land d16 (submask_lor h2 (submask_shl 16 h2))
  have h4 := submask_land d8 (submask_lor h3 (submask_shl 8 h3))
  have h5 := submask_land d4 (submask_lor h4 (submask_shl 4 h4))
  have h6 := submask_land d2 (submask_lor h5 (submask_shl 2 h5))
  exact submask_land d1 (submask_lor h6 (submask_shl 1 h6))

private theorem swapStage_mono {a b : Nat} (k l r : Nat) (sh : Nat) (h : Submask a b) :
    Submask
      (Nat.lor (Nat.lor (Nat.land a k) (Nat.shiftLeft (Nat.land a l) sh))
               (Nat.shiftRight (Nat.land a r) sh))
      (Nat.lor (Nat.lor (Nat.land b k) (Nat.shiftLeft (Nat.land b l) sh))
               (Nat.shiftRight (Nat.land b r) sh)) :=
  submask_lor (submask_lor (submask_land k h) (submask_shl sh (submask_land l h)))
              (submask_shr sh (submask_land r h))

private theorem runSwaps_mono {a b : Nat} (h : Submask a b) :
    Submask (runSwaps a) (runSwaps b) := by
  unfold runSwaps
  have h1 := swapStage_mono keep0 loSw0 hiSw0 1 h
  have h2 := swapStage_mono keep1 loSw1 hiSw1 2 h1
  have h3 := swapStage_mono keep2 loSw2 hiSw2 4 h2
  have h4 := swapStage_mono keep3 loSw3 hiSw3 8 h3
  have h5 := swapStage_mono keep4 loSw4 hiSw4 16 h4
  have h6 := swapStage_mono keep5 loSw5 hiSw5 32 h5
  have hlo := submask_land all128 h6
  have hu := submask_lor hlo (submask_shr 128 h6)
  exact submask_lor hlo (submask_lor (submask_shl 64 (submask_land lo64 hu)) (submask_shr 64 hu))

private theorem step00_sound {m s : Nat} (hs : s < 128) (hms : m.testBit s = true)
    (hs0 : s.testBit 0 = false) (ext : Bool) :
    (step00 m).testBit (nextCode7 false s ext) = true := by
  have hc := allPow2_spec chkSingleAt 7 0 s hs step_single_ok
  rw [Nat.zero_add] at hc
  unfold chkSingleAt at hc
  dsimp only at hc
  have h00 := (Bool.and_eq_true _ _).mp hc |>.1
  rw [hs0] at h00
  obtain ⟨e0, e1⟩ := (Bool.and_eq_true _ _).mp h00
  have hmono : Submask (step00 (Nat.shiftLeft 1 s)) (step00 m) :=
    runSwaps_mono (dilate128_mono (submask_land even128 (submask_single hms)))
  cases ext
  · exact hmono _ e0
  · exact hmono _ e1

private theorem step01_sound {m s : Nat} (hs : s < 128) (hms : m.testBit s = true)
    (hs0 : s.testBit 0 = true) (ext : Bool) :
    (step01 m).testBit (nextCode7 false s ext) = true := by
  have hc := allPow2_spec chkSingleAt 7 0 s hs step_single_ok
  rw [Nat.zero_add] at hc
  unfold chkSingleAt at hc
  dsimp only at hc
  have h01 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).2 |>.1
  rw [hs0] at h01; dsimp only at h01
  obtain ⟨e0, e1⟩ := (Bool.and_eq_true _ _).mp h01
  have hmono : Submask (step01 (Nat.shiftLeft 1 s)) (step01 m) :=
    runSwaps_mono (dilate128_mono (submask_land odd128 (submask_single hms)))
  cases ext
  · exact hmono _ e0
  · exact hmono _ e1

private theorem step11_sound {m s : Nat} (hs : s < 128) (hms : m.testBit s = true) (ext : Bool) :
    (step11 m).testBit (nextCode7 true s ext) = true := by
  have hc := allPow2_spec chkSingleAt 7 0 s hs step_single_ok
  rw [Nat.zero_add] at hc
  unfold chkSingleAt at hc
  dsimp only at hc
  have h11 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).2 |>.2
  obtain ⟨e0, e1⟩ := (Bool.and_eq_true _ _).mp h11
  have hmono : Submask (step11 (Nat.shiftLeft 1 s)) (step11 m) :=
    runSwaps_mono (submask_shl 1 (dilate128_mono (submask_single hms)))
  cases ext
  · exact hmono _ e0
  · exact hmono _ e1

private theorem wWf8_eq (q : Nat) : wWf8 q = if q < kM8 then wRaw8 q else 0 := by
  unfold wWf8
  cases h : Nat.ble (Nat.add q 1) kM8 <;> dsimp only
  · have hge : ¬ q < kM8 := by
      intro hlt
      have hb : Nat.ble (Nat.add q 1) kM8 = true := Nat.ble_eq_true_of_le (by rw [Nat.add_eq]; omega)
      rw [h] at hb; cases hb
    simp [hge]
  · have hlt : q < kM8 := by
      have hle := Nat.le_of_ble_eq_true h
      rw [Nat.add_eq] at hle
      omega
    simp [hlt]

private theorem chkEdge8_spec {sm q' s' : Nat} (h : chkEdge8 sm q' = true)
    (hs' : s' < 128) (hbit : sm.testBit s' = true) :
    q' < kM8 ∧ (maskOf8 q').testBit s' = true := by
  unfold chkEdge8 at h
  cases hble : Nat.ble (Nat.add q' 1) kM8 <;> rw [hble] at h <;> dsimp only at h
  · have hzero : sm = 0 := Nat.eq_of_beq_eq_true h
    subst hzero; simp at hbit
  · have hlt : q' < kM8 := by
      have hle := Nat.le_of_ble_eq_true hble
      rw [Nat.add_eq] at hle
      omega
    have hland : Nat.land sm (Nat.xor all128 (maskOf8 q')) = 0 := Nat.eq_of_beq_eq_true h
    have hb := congrArg (fun z => z.testBit s') hland
    simp only [testBit_land', Nat.zero_testBit, testBit_xor'] at hb
    have hall : all128.testBit s' = true := by
      rw [show all128 = 2 ^ 128 - 1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hs'
    rw [hbit, hall] at hb
    refine ⟨hlt, ?_⟩
    cases hm_bit : (maskOf8 q').testBit s' <;> rw [hm_bit] at hb <;> revert hb <;> decide

private theorem cert8_facts :
    maskOf8 0 = all128 ∧ wWf8 0 = w0_8 ∧
    ∀ q, q < kM8 →
      wMin8 ≤ wWf8 q ∧
      eigQ8 * (wWf8 (e00_8 q) + wWf8 (e01_8 q) + wWf8 (e11_8 q)) ≤ eigP8 * wWf8 q ∧
      chkEdge8 (step00 (maskOf8 q)) (e00_8 q) = true ∧
      chkEdge8 (step01 (maskOf8 q)) (e01_8 q) = true ∧
      chkEdge8 (step11 (maskOf8 q)) (e11_8 q) = true := by
  obtain ⟨hm0, hw0⟩ := (Bool.and_eq_true _ _).mp init8_ok
  refine ⟨Nat.eq_of_beq_eq_true hm0, ?_, fun q hq => ?_⟩
  · rw [wWf8_eq 0, ite_eq_left (by decide : 0 < kM8)]
    exact Nat.eq_of_beq_eq_true hw0
  · have hlt15 : q < 2 ^ 15 := Nat.lt_trans hq (by decide : kM8 < 2 ^ 15)
    have hc := allPow2_spec chkNode8 15 0 q hlt15 cert8_ok
    rw [Nat.zero_add] at hc
    unfold chkNode8 at hc
    have hb : Nat.ble (Nat.add q 1) kM8 = true := Nat.ble_eq_true_of_le (by rw [Nat.add_eq]; omega)
    rw [hb] at hc; dsimp only at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨⟨hwmin, hstep⟩, _⟩, ⟨hc0, hc1⟩, hc2⟩
    rw [wWf8_eq q, ite_eq_left hq]
    exact ⟨Nat.le_of_ble_eq_true hwmin, Nat.le_of_ble_eq_true hstep, hc0, hc1, hc2⟩

/-! ### Minimized Width-8 Strip Language and Weight Bound -/

/-- OR-trace words accepted from minimized width-8 strip state `q` along center trace `b`. -/
noncomputable def dfaWords8 : Nat → List Bool → List (List Bool)
  | q, [] => if q < kM8 then [[]] else []
  | q, false :: cs =>
    if q < kM8 then
      (dfaWords8 (e00_8 q) cs).map (false :: ·) ++ (dfaWords8 (e01_8 q) cs).map (true :: ·)
    else []
  | q, true :: cs =>
    if q < kM8 then (dfaWords8 (e11_8 q) cs).map (true :: ·) else []

private theorem strip7_or_words_mem_aux (x : Int → Bool) : ∀ n t q, q < kM8 →
    (maskOf8 q).testBit (rStrip7 x t) = true →
    segment (fun i => evol x i 0 || evol x i 1) t n ∈
      dfaWords8 q (segment (fun i => evol x i 0) t n)
  | 0, _, q, hq, _ => by simp [segment, dfaWords8, hq]
  | n + 1, t, q, hq, hm => by
    obtain ⟨_, _, hfacts⟩ := cert8_facts
    obtain ⟨_, _, hc0, hc1, hc2⟩ := hfacts q hq
    have hs_lt : rStrip7 x t < 128 := code7_lt _
    have hs0 : (rStrip7 x t).testBit 0 = evol x t 1 := code7_testBit _ 0 (by decide)
    have hs'_lt : rStrip7 x (t + 1) < 128 := code7_lt _
    simp only [segment]
    cases hc_val : evol x t 0
    · simp only [dfaWords8, hq, ↓reduceIte, Bool.false_or]
      cases h1_val : evol x t 1
      · have hsm := step00_sound hs_lt hm (by rw [hs0, h1_val]) (evol x t 8)
        have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc; rw [← hsucc] at hsm
        obtain ⟨hq', hm'⟩ := chkEdge8_spec hc0 hs'_lt hsm
        exact List.mem_append_left _
          (List.mem_map.mpr ⟨_, strip7_or_words_mem_aux x n (t + 1) (e00_8 q) hq' hm', rfl⟩)
      · have hsm := step01_sound hs_lt hm (by rw [hs0, h1_val]) (evol x t 8)
        have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc; rw [← hsucc] at hsm
        obtain ⟨hq', hm'⟩ := chkEdge8_spec hc1 hs'_lt hsm
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨_, strip7_or_words_mem_aux x n (t + 1) (e01_8 q) hq' hm', rfl⟩)
    · simp only [dfaWords8, hq, ↓reduceIte, Bool.true_or]
      have hsm := step11_sound hs_lt hm (evol x t 8)
      have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc; rw [← hsucc] at hsm
      obtain ⟨hq', hm'⟩ := chkEdge8_spec hc2 hs'_lt hsm
      exact List.mem_map.mpr ⟨_, strip7_or_words_mem_aux x n (t + 1) (e11_8 q) hq' hm', rfl⟩

/-- Every length-`n` OR trace `evol x · 0 || evol x · 1` is accepted by the minimized width-8
strip automaton from start state `0` on the matching center trace `evol x · 0`. -/
theorem strip7_or_words_mem (x : Int → Bool) (t n : Nat) :
    segment (fun i => evol x i 0 || evol x i 1) t n ∈
      dfaWords8 0 (segment (fun i => evol x i 0) t n) := by
  obtain ⟨hm0, _, _⟩ := cert8_facts
  apply strip7_or_words_mem_aux x n t 0 (by decide)
  rw [hm0, show all128 = 2 ^ 128 - 1 by decide, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (code7_lt _)

private noncomputable def dfaPairList8 : Nat → Nat → List (List Bool × List Bool)
  | q, 0 => if q < kM8 then [([], [])] else []
  | q, m + 1 =>
    if q < kM8 then
      ((dfaPairList8 (e00_8 q) m).map (fun p => (false :: p.1, false :: p.2)) ++
       (dfaPairList8 (e01_8 q) m).map (fun p => (false :: p.1, true :: p.2))) ++
      (dfaPairList8 (e11_8 q) m).map (fun p => (true :: p.1, true :: p.2))
    else []

private theorem mem_dfaPairList8 : ∀ (b : List Bool) (q : Nat) (o : List Bool),
    o ∈ dfaWords8 q b → (b, o) ∈ dfaPairList8 q b.length
  | [], q, o, ho => by
    by_cases hq : q < kM8
    · simp only [dfaWords8, hq, ↓reduceIte, List.mem_singleton] at ho
      subst ho; simp [dfaPairList8, hq]
    · simp [dfaWords8, hq] at ho
  | false :: cs, q, o, ho => by
    by_cases hq : q < kM8
    · simp only [dfaWords8, hq, ↓reduceIte, List.mem_append, List.mem_map] at ho
      simp only [List.length_cons, dfaPairList8, hq, ↓reduceIte]
      rcases ho with ⟨os, hos, rfl⟩ | ⟨os, hos, rfl⟩
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList8 cs (e00_8 q) os hos, rfl⟩))
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList8 cs (e01_8 q) os hos, rfl⟩))
    · simp [dfaWords8, hq] at ho
  | true :: cs, q, o, ho => by
    by_cases hq : q < kM8
    · simp only [dfaWords8, hq, ↓reduceIte, List.mem_map] at ho
      obtain ⟨os, hos, rfl⟩ := ho
      simp only [List.length_cons, dfaPairList8, hq, ↓reduceIte]
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨(cs, os), mem_dfaPairList8 cs (e11_8 q) os hos, rfl⟩)
    · simp [dfaWords8, hq] at ho

private theorem dfaPairList8_weight_bound : ∀ (m q : Nat),
    eigQ8 ^ m * wMin8 * (dfaPairList8 q m).length ≤ eigP8 ^ m * wWf8 q
  | 0, q => by
    obtain ⟨_, _, hfacts⟩ := cert8_facts
    by_cases hq : q < kM8
    · have hmin := (hfacts q hq).1
      simp only [dfaPairList8, hq, ↓reduceIte, List.length_singleton,
        Nat.pow_zero, Nat.one_mul, Nat.mul_one]
      exact hmin
    · simp [dfaPairList8, hq]
  | m + 1, q => by
    obtain ⟨_, _, hfacts⟩ := cert8_facts
    by_cases hq : q < kM8
    · obtain ⟨_, hstep, _⟩ := hfacts q hq
      have ih0 := dfaPairList8_weight_bound m (e00_8 q)
      have ih1 := dfaPairList8_weight_bound m (e01_8 q)
      have ih2 := dfaPairList8_weight_bound m (e11_8 q)
      simp only [dfaPairList8, hq, ↓reduceIte, List.length_append, List.length_map]
      let L0 := (dfaPairList8 (e00_8 q) m).length
      let L1 := (dfaPairList8 (e01_8 q) m).length
      let L2 := (dfaPairList8 (e11_8 q) m).length
      change eigQ8 ^ (m + 1) * wMin8 * (L0 + L1 + L2) ≤ eigP8 ^ (m + 1) * wWf8 q
      calc eigQ8 ^ (m + 1) * wMin8 * (L0 + L1 + L2)
          = eigQ8 * (eigQ8 ^ m * wMin8 * L0 + eigQ8 ^ m * wMin8 * L1 + eigQ8 ^ m * wMin8 * L2) := by
              rw [Nat.pow_succ]; simp only [Nat.mul_add]; ac_rfl
        _ ≤ eigQ8 * (eigP8 ^ m * wWf8 (e00_8 q) + eigP8 ^ m * wWf8 (e01_8 q) +
              eigP8 ^ m * wWf8 (e11_8 q)) :=
              Nat.mul_le_mul_left eigQ8 (Nat.add_le_add (Nat.add_le_add ih0 ih1) ih2)
        _ = eigP8 ^ m * (eigQ8 * (wWf8 (e00_8 q) + wWf8 (e01_8 q) + wWf8 (e11_8 q))) := by
              simp only [Nat.mul_add]; ac_rfl
        _ ≤ eigP8 ^ m * (eigP8 * wWf8 q) := Nat.mul_le_mul_left _ hstep
        _ = eigP8 ^ (m + 1) * wWf8 q := by rw [Nat.pow_succ]; ac_rfl
    · simp [dfaPairList8, hq]

private noncomputable def twoColCover8 (m : Nat) : List (List (Bool × Bool)) :=
  let ps := dfaPairList8 0 m
  ((ps.map fun p => decodeTwoCol false false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol false true p.1 p.2)) ++
  ((ps.map fun p => decodeTwoCol true false p.1 p.2) ++
   (ps.map fun p => decodeTwoCol true true p.1 p.2))

private theorem twoColWord_mem_cover8 (a : Int) (m : Nat) (x : Int → Bool) :
    twoColWord a (m + 1) x ∈ twoColCover8 m := by
  let y : Int → Bool := fun q => x (q + (a + 1))
  let b := segment (fun i => evol y i 0) 0 m
  let o := segment (fun i => evol y i 0 || evol y i 1) 0 m
  have hmem : o ∈ dfaWords8 0 b := strip7_or_words_mem y 0 m
  have hblen : b.length = m := segment_length _ 0 m
  have hp : (b, o) ∈ dfaPairList8 0 m := by
    rw [← hblen]
    exact mem_dfaPairList8 b 0 o hmem
  have hrec : twoColWord a (m + 1) x = decodeTwoCol (evol y m (-1)) (evol y m 0) b o := by
    rw [twoColWord_eq_segNeg1]
    simpa [y, b, o] using (decodeTwoCol_evol y m 0).symm
  rw [hrec]
  unfold twoColCover8
  cases evol y m (-1) <;> cases evol y m 0
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(b, o), hp, rfl⟩))

private theorem twoColCover8_length (m : Nat) :
    (twoColCover8 m).length = 4 * (dfaPairList8 0 m).length := by
  unfold twoColCover8
  simp only [List.length_append, List.length_map]
  omega

/-! ### Headline Bounds -/

/-- Raw scaled upper bound from the width-8 super-eigenvector at length `m + 1`. -/
theorem twoColCount_scaled_succ_eight (a : Int) (m : Nat) :
    694114 * 2321 ^ m * twoColCount a (m + 1) ≤ 4 * 16776192 * 5235 ^ m := by
  have hcov : twoColCount a (m + 1) ≤ 4 * (dfaPairList8 0 m).length := by
    rw [← twoColCover8_length m]
    exact twoColCount_le_cover (twoColWord_mem_cover8 a m)
  have hw := dfaPairList8_weight_bound m 0
  rw [cert8_facts.2.1] at hw
  dsimp only [eigQ8, eigP8, wMin8, w0_8] at hw
  calc 694114 * 2321 ^ m * twoColCount a (m + 1)
      ≤ 694114 * 2321 ^ m * (4 * (dfaPairList8 0 m).length) := Nat.mul_le_mul_left _ hcov
    _ = 4 * (2321 ^ m * 694114 * (dfaPairList8 0 m).length) := by ac_rfl
    _ ≤ 4 * (5235 ^ m * 16776192) := Nat.mul_le_mul_left 4 hw
    _ = 4 * 16776192 * 5235 ^ m := by ac_rfl

/-- Cleared-denominator upper bound on length-`(m + 1)` two-column words. -/
theorem twoColCount_succ_le_eight (a : Int) (m : Nat) :
    2321 ^ m * twoColCount a (m + 1) ≤ 97 * 5235 ^ m := by
  have h := twoColCount_scaled_succ_eight a m
  have hc : 4 * 16776192 * 5235 ^ m ≤ 694114 * (97 * 5235 ^ m) := by
    rw [← Nat.mul_assoc 694114 97]
    exact Nat.mul_le_mul_right (5235 ^ m) (by decide : 4 * 16776192 ≤ 694114 * 97)
  have h' : 694114 * (2321 ^ m * twoColCount a (m + 1)) ≤ 694114 * (97 * 5235 ^ m) := by
    rw [← Nat.mul_assoc]
    exact Nat.le_trans h hc
  exact Nat.le_of_mul_le_mul_left h' (by decide : 0 < 694114)

/-- Cleared-denominator upper bound on length-`n` two-column words for all `n`. -/
theorem twoColCount_mul_le_eight (a : Int) : ∀ n : Nat,
    2321 ^ n * twoColCount a n ≤ 43 * 5235 ^ n
  | 0 => by rw [twoColCount_zero]; decide
  | m + 1 => by
    have h := twoColCount_scaled_succ_eight a m
    have hc : 2321 * (4 * 16776192 * 5235 ^ m) ≤ 694114 * (43 * 5235 ^ (m + 1)) := by
      rw [Nat.pow_succ]
      calc 2321 * (4 * 16776192 * 5235 ^ m)
          = (2321 * 4 * 16776192) * 5235 ^ m := by ac_rfl
        _ ≤ (694114 * 43 * 5235) * 5235 ^ m :=
            Nat.mul_le_mul_right (5235 ^ m) (by decide : 2321 * 4 * 16776192 ≤ 694114 * 43 * 5235)
        _ = 694114 * (43 * (5235 ^ m * 5235)) := by ac_rfl
    have h' : 694114 * (2321 ^ (m + 1) * twoColCount a (m + 1)) ≤
        694114 * (43 * 5235 ^ (m + 1)) := calc
      694114 * (2321 ^ (m + 1) * twoColCount a (m + 1))
          = 2321 * (694114 * 2321 ^ m * twoColCount a (m + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ 2321 * (4 * 16776192 * 5235 ^ m) := Nat.mul_le_mul_left 2321 h
        _ ≤ 694114 * (43 * 5235 ^ (m + 1)) := hc
    exact Nat.le_of_mul_le_mul_left h' (by decide : 0 < 694114)

/-- Upper bound `twoColCount a n ≤ 43 * 5235 ^ n / 2321 ^ n` for all `a` and `n`. -/
theorem twoColCount_le_eight (a : Int) (n : Nat) :
    twoColCount a n ≤ 43 * 5235 ^ n / 2321 ^ n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 2321))).mpr
  rw [Nat.mul_comm]
  exact twoColCount_mul_le_eight a n

/-- Any list of configurations with pairwise distinct length-`n` two-column words has length at
most `43 * 5235 ^ n / 2321 ^ n`. -/
theorem nodup_twoColWords_le_eight (a : Int) (n : Nat) (xs : List (Int → Bool))
    (hnd : (xs.map (twoColWord a n)).Nodup) :
    xs.length ≤ 43 * 5235 ^ n / 2321 ^ n := by
  have hsub : xs.map (twoColWord a n) ⊆ twoColLanguage a n := by
    intro w hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact mem_twoColLanguage.mpr ⟨x, rfl⟩
  have hlen : xs.length ≤ twoColCount a n := by
    simpa [twoColCount] using hnd.length_le_of_subset hsub
  exact Nat.le_trans hlen (twoColCount_le_eight a n)

/-- Compact rational-base corollary `twoColCount a n ≤ 43 * 203 ^ n / 90 ^ n`. -/
theorem twoColCount_le_203_90 (a : Int) (n : Nat) :
    twoColCount a n ≤ 43 * 203 ^ n / 90 ^ n := by
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 90))).mpr
  have hfrac : 5235 * 90 ≤ 203 * 2321 := by decide
  have hpow : 5235 ^ n * 90 ^ n ≤ 203 ^ n * 2321 ^ n := by
    rw [← Nat.mul_pow, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hfrac n
  have hmul := twoColCount_mul_le_eight a n
  have hscaled : 2321 ^ n * (twoColCount a n * 90 ^ n) ≤ 2321 ^ n * (43 * 203 ^ n) := calc
    2321 ^ n * (twoColCount a n * 90 ^ n)
        = (2321 ^ n * twoColCount a n) * 90 ^ n := by ac_rfl
      _ ≤ (43 * 5235 ^ n) * 90 ^ n := Nat.mul_le_mul_right _ hmul
      _ = 43 * (5235 ^ n * 90 ^ n) := by ac_rfl
      _ ≤ 43 * (203 ^ n * 2321 ^ n) := Nat.mul_le_mul_left 43 hpow
      _ = 2321 ^ n * (43 * 203 ^ n) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hscaled (Nat.pow_pos (by decide : 0 < 2321))

/-- The width-8 growth ratio `5235 / 2321` is strictly smaller than the width-7 ratio `148 / 65`. -/
theorem rate_eight_lt_seven : 5235 * 65 < 148 * 2321 := by decide

set_option exponentiation.threshold 512 in
/-- The width-8 growth rate satisfies `log₂(5235 / 2321) < 20 / 17`. -/
theorem rate_lt_20_17 : 5235 ^ 17 < 2 ^ 20 * 2321 ^ 17 := by decide

end Ruliology.CellularAutomata.Rule30TwoColumnEntropyEight
