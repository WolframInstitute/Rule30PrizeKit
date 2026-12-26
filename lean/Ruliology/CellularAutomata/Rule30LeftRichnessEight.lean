module

public import Ruliology.CellularAutomata.Rule30Certificates.LeftRichnessEight
public import Ruliology.CellularAutomata.Rule30HearingSixAndBarriers

/-!
# Rule 30: width-8 periodic-center left-richness and terminal-hearing bounds

Extends `Rule30LeftRichness` and `Rule30HearingSixAndBarriers` using the refined 7,736-state
width-8 eastern-strip cover automaton and 12-step `48 / 5` integer super-eigenvector in
`Rule30Certificates.LeftRichnessEight`.

For every bi-infinite evolution `x : Int → Bool`, `strip8_or_words_mem` places the OR trace
`evol x · 0 || evol x · 1` in the language `dfaWords8Rich 0` of the matching center trace, and
`strip8_or_word_count` bounds the accepted OR words for every length-`12 * m` center word by
`(1024 / 105) * (48 / 5) ^ m`, lowering the periodic-center left-word ceiling from
`log₂(21 / 2) / 12 ≈ 0.2827` to `log₂(48 / 5) / 12 ≈ 0.2719` bits per cell (`rate_lt_3_11`).

The module proves:
* `strip8_or_word_count` and `strip8_or_word_count_any` (all-length OR-word bounds)
* `length_le_of_periodic_strip_eight` and `problem1_of_strip_eight_rich_left`
* `eight_cell_horizontal_count`, `problem1_of_eight_cell_pairs`, and `three_in_twenty_two`
  (`PairDensity 3 22 → Rule30Prize.Problem1`, sharpening `1 / 7` and `14 / 99`)
* `rate_eight_lt_seven_richness` (`48 * 2 < 21 * 5`) and `rate_lt_3_11`
  (`48 ^ 11 < 2 ^ 36 * 5 ^ 11`).

Problem 1 and the richness and pair-density hypotheses remain open.
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LeftRichnessEight

open Rule30Jen Rule30MaskedJen Rule30Realization Rule30LeftRichness
open Rule30LeftRichnessStripCert hiding mp0 mp1 mp2 mp3 mp4 mp5 mp6 mp7 mp8 mp9 mp10 mp11 mp12
  al0 al1 al2 al3 al4 al5 al6 al7 al8 al9 al10 al11 al12 leftWord
open Rule30HorizontalDiversity Rule30TerminalHearing Rule30HearingSixAndBarriers
open Rule30TwoColumnEntropy
open Rule30Certificates.LeftRichnessEight

/-! ### Bitwise, Tree, and Width-8 Strip Soundness -/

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
  have hc := allPow2_spec chkSingleAt8R 7 0 s hs step_single8R_ok
  rw [Nat.zero_add] at hc
  unfold chkSingleAt8R at hc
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
  have hc := allPow2_spec chkSingleAt8R 7 0 s hs step_single8R_ok
  rw [Nat.zero_add] at hc
  unfold chkSingleAt8R at hc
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
  have hc := allPow2_spec chkSingleAt8R 7 0 s hs step_single8R_ok
  rw [Nat.zero_add] at hc
  unfold chkSingleAt8R at hc
  dsimp only at hc
  have h11 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).2 |>.2
  obtain ⟨e0, e1⟩ := (Bool.and_eq_true _ _).mp h11
  have hmono : Submask (step11 (Nat.shiftLeft 1 s)) (step11 m) :=
    runSwaps_mono (submask_shl 1 (dilate128_mono (submask_single hms)))
  cases ext
  · exact hmono _ e0
  · exact hmono _ e1

private theorem fg1_mp1 (f : Nat → Nat) (r : S1) (i : Nat) :
    fg1 (mp1 f r) i = mp0 f (fg1 r i) := by
  unfold fg1 mp1; cases Nat.beq (Nat.land i 1) 0 <;> rfl
private theorem fg2_mp2 (f : Nat → Nat) (r : S2) (i : Nat) :
    fg2 (mp2 f r) i = mp0 f (fg2 r i) := by
  unfold fg2 mp2; cases Nat.beq (Nat.land i 2) 0 <;> simp [fg1_mp1]
private theorem fg3_mp3 (f : Nat → Nat) (r : S3) (i : Nat) :
    fg3 (mp3 f r) i = mp0 f (fg3 r i) := by
  unfold fg3 mp3; cases Nat.beq (Nat.land i 4) 0 <;> simp [fg2_mp2]
private theorem fg4_mp4 (f : Nat → Nat) (r : S4) (i : Nat) :
    fg4 (mp4 f r) i = mp0 f (fg4 r i) := by
  unfold fg4 mp4; cases Nat.beq (Nat.land i 8) 0 <;> simp [fg3_mp3]
private theorem fg5_mp5 (f : Nat → Nat) (r : S5) (i : Nat) :
    fg5 (mp5 f r) i = mp0 f (fg5 r i) := by
  unfold fg5 mp5; cases Nat.beq (Nat.land i 16) 0 <;> simp [fg4_mp4]
private theorem fg6_mp6 (f : Nat → Nat) (r : S6) (i : Nat) :
    fg6 (mp6 f r) i = mp0 f (fg6 r i) := by
  unfold fg6 mp6; cases Nat.beq (Nat.land i 32) 0 <;> simp [fg5_mp5]
private theorem fg7_mp7 (f : Nat → Nat) (r : S7) (i : Nat) :
    fg7 (mp7 f r) i = mp0 f (fg7 r i) := by
  unfold fg7 mp7; cases Nat.beq (Nat.land i 64) 0 <;> simp [fg6_mp6]
private theorem fg8_mp8 (f : Nat → Nat) (r : S8) (i : Nat) :
    fg8 (mp8 f r) i = mp0 f (fg8 r i) := by
  unfold fg8 mp8; cases Nat.beq (Nat.land i 128) 0 <;> simp [fg7_mp7]
private theorem fg9_mp9 (f : Nat → Nat) (r : S9) (i : Nat) :
    fg9 (mp9 f r) i = mp0 f (fg9 r i) := by
  unfold fg9 mp9; cases Nat.beq (Nat.land i 256) 0 <;> simp [fg8_mp8]
private theorem fg10_mp10 (f : Nat → Nat) (r : S10) (i : Nat) :
    fg10 (mp10 f r) i = mp0 f (fg10 r i) := by
  unfold fg10 mp10; cases Nat.beq (Nat.land i 512) 0 <;> simp [fg9_mp9]
private theorem fg11_mp11 (f : Nat → Nat) (r : S11) (i : Nat) :
    fg11 (mp11 f r) i = mp0 f (fg11 r i) := by
  unfold fg11 mp11; cases Nat.beq (Nat.land i 1024) 0 <;> simp [fg10_mp10]
private theorem fg12_mp12 (f : Nat → Nat) (r : S12) (i : Nat) :
    fg12 (mp12 f r) i = mp0 f (fg12 r i) := by
  unfold fg12 mp12; cases Nat.beq (Nat.land i 2048) 0 <;> simp [fg11_mp11]
private theorem fg13_mp13 (f : Nat → Nat) (r : S13) (i : Nat) :
    fg13 (mp13 f r) i = mp0 f (fg13 r i) := by
  unfold fg13 mp13; cases Nat.beq (Nat.land i 4096) 0 <;> simp [fg12_mp12]

private theorem al1_spec (f : Nat → Nat → Bool) (r v : S1) (h : al1 f r v = true) (i : Nat) :
    al0 f (fg1 r i) (fg1 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg1; cases Nat.beq (Nat.land i 1) 0 <;> assumption
private theorem al2_spec (f : Nat → Nat → Bool) (r v : S2) (h : al2 f r v = true) (i : Nat) :
    al0 f (fg2 r i) (fg2 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg2; cases Nat.beq (Nat.land i 2) 0
  · exact al1_spec f r.b v.b hb i
  · exact al1_spec f r.a v.a ha i
private theorem al3_spec (f : Nat → Nat → Bool) (r v : S3) (h : al3 f r v = true) (i : Nat) :
    al0 f (fg3 r i) (fg3 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg3; cases Nat.beq (Nat.land i 4) 0
  · exact al2_spec f r.b v.b hb i
  · exact al2_spec f r.a v.a ha i
private theorem al4_spec (f : Nat → Nat → Bool) (r v : S4) (h : al4 f r v = true) (i : Nat) :
    al0 f (fg4 r i) (fg4 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg4; cases Nat.beq (Nat.land i 8) 0
  · exact al3_spec f r.b v.b hb i
  · exact al3_spec f r.a v.a ha i
private theorem al5_spec (f : Nat → Nat → Bool) (r v : S5) (h : al5 f r v = true) (i : Nat) :
    al0 f (fg5 r i) (fg5 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg5; cases Nat.beq (Nat.land i 16) 0
  · exact al4_spec f r.b v.b hb i
  · exact al4_spec f r.a v.a ha i
private theorem al6_spec (f : Nat → Nat → Bool) (r v : S6) (h : al6 f r v = true) (i : Nat) :
    al0 f (fg6 r i) (fg6 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg6; cases Nat.beq (Nat.land i 32) 0
  · exact al5_spec f r.b v.b hb i
  · exact al5_spec f r.a v.a ha i
private theorem al7_spec (f : Nat → Nat → Bool) (r v : S7) (h : al7 f r v = true) (i : Nat) :
    al0 f (fg7 r i) (fg7 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg7; cases Nat.beq (Nat.land i 64) 0
  · exact al6_spec f r.b v.b hb i
  · exact al6_spec f r.a v.a ha i
private theorem al8_spec (f : Nat → Nat → Bool) (r v : S8) (h : al8 f r v = true) (i : Nat) :
    al0 f (fg8 r i) (fg8 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg8; cases Nat.beq (Nat.land i 128) 0
  · exact al7_spec f r.b v.b hb i
  · exact al7_spec f r.a v.a ha i
private theorem al9_spec (f : Nat → Nat → Bool) (r v : S9) (h : al9 f r v = true) (i : Nat) :
    al0 f (fg9 r i) (fg9 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg9; cases Nat.beq (Nat.land i 256) 0
  · exact al8_spec f r.b v.b hb i
  · exact al8_spec f r.a v.a ha i
private theorem al10_spec (f : Nat → Nat → Bool) (r v : S10) (h : al10 f r v = true) (i : Nat) :
    al0 f (fg10 r i) (fg10 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg10; cases Nat.beq (Nat.land i 512) 0
  · exact al9_spec f r.b v.b hb i
  · exact al9_spec f r.a v.a ha i
private theorem al11_spec (f : Nat → Nat → Bool) (r v : S11) (h : al11 f r v = true) (i : Nat) :
    al0 f (fg11 r i) (fg11 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg11; cases Nat.beq (Nat.land i 1024) 0
  · exact al10_spec f r.b v.b hb i
  · exact al10_spec f r.a v.a ha i
private theorem al12_spec (f : Nat → Nat → Bool) (r v : S12) (h : al12 f r v = true) (i : Nat) :
    al0 f (fg12 r i) (fg12 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg12; cases Nat.beq (Nat.land i 2048) 0
  · exact al11_spec f r.b v.b hb i
  · exact al11_spec f r.a v.a ha i
private theorem al13_spec (f : Nat → Nat → Bool) (r v : S13) (h : al13 f r v = true) (i : Nat) :
    al0 f (fg13 r i) (fg13 v i) = true := by
  obtain ⟨ha, hb⟩ := bool_rec_false_eq h; unfold fg13; cases Nat.beq (Nat.land i 4096) 0
  · exact al12_spec f r.b v.b hb i
  · exact al12_spec f r.a v.a ha i

private theorem beq_zero_false_of_ne {x : Nat} (h : x ≠ 0) : Nat.beq x 0 = false := by
  cases hb : Nat.beq x 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private theorem wWf8R_eq (q : Nat) : wWf8R q = if q < kM8R then wRaw8R q else 0 := by
  unfold wWf8R
  cases h : Nat.ble (Nat.add q 1) kM8R <;> dsimp only
  · have hge : ¬ q < kM8R := by
      intro hlt
      have hb : Nat.ble (Nat.add q 1) kM8R = true :=
        Nat.ble_eq_true_of_le (by rw [Nat.add_eq]; omega)
      rw [h] at hb; cases hb
    simp [hge]
  · have hlt : q < kM8R := by
      have hle := Nat.le_of_ble_eq_true h
      rw [Nat.add_eq] at hle
      omega
    simp [hlt]

private theorem chkEdge8R_spec {sm q' s' : Nat} (h : chkEdge8R sm q' = true)
    (hs' : s' < 128) (hbit : sm.testBit s' = true) :
    q' < kM8R ∧ (maskOf8R q').testBit s' = true := by
  unfold chkEdge8R at h
  cases hble : Nat.ble (Nat.add q' 1) kM8R <;> rw [hble] at h <;> dsimp only at h
  · have hzero : sm = 0 := Nat.eq_of_beq_eq_true h
    subst hzero; simp at hbit
  · have hlt : q' < kM8R := by
      have hle := Nat.le_of_ble_eq_true hble
      rw [Nat.add_eq] at hle
      omega
    have hland : Nat.land sm (Nat.xor all128 (maskOf8R q')) = 0 := Nat.eq_of_beq_eq_true h
    have hb := congrArg (fun z => z.testBit s') hland
    simp only [testBit_land', Nat.zero_testBit, testBit_xor'] at hb
    have hall : all128.testBit s' = true := by
      rw [show all128 = 2 ^ 128 - 1 by decide, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hs'
    rw [hbit, hall] at hb
    refine ⟨hlt, ?_⟩
    cases hm_bit : (maskOf8R q').testBit s' <;> rw [hm_bit] at hb <;> revert hb <;> decide

private theorem cover8R_facts :
    maskOf8R 0 = all128 ∧ wRaw8R 0 = w0_8R ∧
    (∀ q, q < 8192 → kM8R ≤ q → recOf8R q = 0) ∧
    (∀ q, q < kM8R →
      recOf8R q ≠ 0 ∧ wMin8R ≤ wRaw8R q ∧ wRaw8R q ≤ wMax8R ∧
      e00_8R q ≤ kM8R ∧ e01_8R q ≤ kM8R ∧ e11_8R q ≤ kM8R ∧
      chkEdge8R (step00 (maskOf8R q)) (e00_8R q) = true ∧
      chkEdge8R (step01 (maskOf8R q)) (e01_8R q) = true ∧
      chkEdge8R (step11 (maskOf8R q)) (e11_8R q) = true) := by
  have h := cover8R_ok
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hm0, hw0⟩, hall⟩
  refine ⟨Nat.eq_of_beq_eq_true hm0, Nat.eq_of_beq_eq_true hw0, ?_, ?_⟩
  · intro q hq hge
    have hc := allPow2_spec chkCoverNode8R 13 0 q (by simpa using hq) hall
    rw [Nat.zero_add] at hc
    unfold chkCoverNode8R at hc
    have hb : Nat.ble (Nat.add q 1) kM8R = false := by
      cases hbl : Nat.ble (Nat.add q 1) kM8R
      · rfl
      · have hle := Nat.le_of_ble_eq_true hbl; rw [Nat.add_eq] at hle; omega
    rw [hb] at hc; dsimp only at hc
    exact Nat.eq_of_beq_eq_true hc
  · intro q hq
    have hlt13 : q < 2 ^ 13 := Nat.lt_trans hq (by decide : kM8R < 2 ^ 13)
    have hc := allPow2_spec chkCoverNode8R 13 0 q hlt13 hall
    rw [Nat.zero_add] at hc
    unfold chkCoverNode8R at hc
    have hb : Nat.ble (Nat.add q 1) kM8R = true :=
      Nat.ble_eq_true_of_le (by rw [Nat.add_eq]; omega)
    rw [hb] at hc; dsimp only at hc
    simp only [Bool.and_eq_true] at hc
    rcases hc with ⟨⟨hrnz, ⟨hwmin, hwmax⟩, ⟨he0, he1⟩, he2⟩, ⟨hc0, hc1⟩, hc2⟩
    have hne : recOf8R q ≠ 0 := by
      intro hz
      have : Nat.beq (recOf8R q) 0 = true := by rw [hz]; rfl
      rw [this] at hrnz; cases hrnz
    exact ⟨hne, Nat.le_of_ble_eq_true hwmin, Nat.le_of_ble_eq_true hwmax,
      Nat.le_of_ble_eq_true he0, Nat.le_of_ble_eq_true he1, Nat.le_of_ble_eq_true he2,
      hc0, hc1, hc2⟩

/-! ### Automaton Language and OR-Trace Coverage -/

/-- OR-trace words accepted from state `q` of the refined width-8 strip cover automaton along
center trace `c`. -/
noncomputable def dfaWords8Rich : Nat → List Bool → List (List Bool)
  | q, [] => if q < kM8R then [[]] else []
  | q, false :: cs =>
    if q < kM8R then
      (dfaWords8Rich (e00_8R q) cs).map (false :: ·) ++
      (dfaWords8Rich (e01_8R q) cs).map (true :: ·)
    else []
  | q, true :: cs =>
    if q < kM8R then (dfaWords8Rich (e11_8R q) cs).map (true :: ·) else []

private theorem strip8_or_words_mem_aux (x : Int → Bool) : ∀ n t q, q < kM8R →
    (maskOf8R q).testBit (rStrip7 x t) = true →
    segment (fun i => evol x i 0 || evol x i 1) t n ∈
      dfaWords8Rich q (segment (fun i => evol x i 0) t n)
  | 0, _, q, hq, _ => by simp [segment, dfaWords8Rich, hq]
  | n + 1, t, q, hq, hm => by
    obtain ⟨_, _, _, hcov⟩ := cover8R_facts
    obtain ⟨_, _, _, _, _, _, hc0, hc1, hc2⟩ := hcov q hq
    have hs_lt : rStrip7 x t < 128 := code7_lt _
    have hs0 : (rStrip7 x t).testBit 0 = evol x t 1 := code7_testBit _ 0 (by decide)
    have hs'_lt : rStrip7 x (t + 1) < 128 := code7_lt _
    simp only [segment]
    cases hc_val : evol x t 0
    · simp only [dfaWords8Rich, hq, ↓reduceIte, Bool.false_or]
      cases h1_val : evol x t 1
      · have hsm := step00_sound hs_lt hm (by rw [hs0, h1_val]) (evol x t 8)
        have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc; rw [← hsucc] at hsm
        obtain ⟨hq', hm'⟩ := chkEdge8R_spec hc0 hs'_lt hsm
        exact List.mem_append_left _
          (List.mem_map.mpr ⟨_, strip8_or_words_mem_aux x n (t + 1) (e00_8R q) hq' hm', rfl⟩)
      · have hsm := step01_sound hs_lt hm (by rw [hs0, h1_val]) (evol x t 8)
        have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc; rw [← hsucc] at hsm
        obtain ⟨hq', hm'⟩ := chkEdge8R_spec hc1 hs'_lt hsm
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨_, strip8_or_words_mem_aux x n (t + 1) (e01_8R q) hq' hm', rfl⟩)
    · simp only [dfaWords8Rich, hq, ↓reduceIte, Bool.true_or]
      have hsm := step11_sound hs_lt hm (evol x t 8)
      have hsucc := rStrip7_succ x t; rw [hc_val] at hsucc; rw [← hsucc] at hsm
      obtain ⟨hq', hm'⟩ := chkEdge8R_spec hc2 hs'_lt hsm
      exact List.mem_map.mpr ⟨_, strip8_or_words_mem_aux x n (t + 1) (e11_8R q) hq' hm', rfl⟩

/-- Every length-`n` OR trace `evol x · 0 || evol x · 1` belongs to `dfaWords8Rich 0` on the
matching center trace `evol x · 0`. -/
theorem strip8_or_words_mem (x : Int → Bool) (t n : Nat) :
    segment (fun i => evol x i 0 || evol x i 1) t n ∈
      dfaWords8Rich 0 (segment (fun i => evol x i 0) t n) := by
  obtain ⟨hm0, _, _, _⟩ := cover8R_facts
  apply strip8_or_words_mem_aux x n t 0 (by decide)
  rw [hm0, show all128 = 2 ^ 128 - 1 by decide, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (code7_lt _)

/-! ### 28-Bit Lane SIMD Soundness and 12-Step 48/5 Bound -/

private noncomputable def dfaWeight8R : List Bool → Nat → Nat
  | [], q => wWf8R q
  | false :: cs, q => if q < kM8R then dfaWeight8R cs (e00_8R q) + dfaWeight8R cs (e01_8R q) else 0
  | true :: cs, q => if q < kM8R then dfaWeight8R cs (e11_8R q) else 0

private theorem dfaWeight8R_dead (c : List Bool) {q : Nat} (hq : ¬ q < kM8R) :
    dfaWeight8R c q = 0 := by
  cases c with
  | nil => simp [dfaWeight8R, wWf8R_eq, hq]
  | cons b cs => cases b <;> simp [dfaWeight8R, hq]

private theorem dfaWeight8R_le_pow : ∀ (c : List Bool) (q : Nat),
    dfaWeight8R c q ≤ 2 ^ c.length * wMax8R
  | [], q => by
    obtain ⟨_, _, _, hcov⟩ := cover8R_facts
    by_cases hq : q < kM8R
    · simp only [dfaWeight8R, wWf8R_eq, hq, ↓reduceIte, List.length_nil, Nat.pow_zero, Nat.one_mul]
      exact (hcov q hq).2.2.1
    · simp [dfaWeight8R, wWf8R_eq, hq]
  | false :: cs, q => by
    by_cases hq : q < kM8R
    · simp only [dfaWeight8R, hq, ↓reduceIte, List.length_cons, Nat.pow_succ]
      have h0 := dfaWeight8R_le_pow cs (e00_8R q)
      have h1 := dfaWeight8R_le_pow cs (e01_8R q)
      calc dfaWeight8R cs (e00_8R q) + dfaWeight8R cs (e01_8R q)
          ≤ 2 ^ cs.length * wMax8R + 2 ^ cs.length * wMax8R := Nat.add_le_add h0 h1
        _ = 2 ^ cs.length * 2 * wMax8R := by rw [← Nat.two_mul]; ac_rfl
    · simp [dfaWeight8R, hq]
  | true :: cs, q => by
    by_cases hq : q < kM8R
    · simp only [dfaWeight8R, hq, ↓reduceIte, List.length_cons, Nat.pow_succ]
      have h2 := dfaWeight8R_le_pow cs (e11_8R q)
      have hle : 2 ^ cs.length * wMax8R ≤ 2 ^ cs.length * 2 * wMax8R := by
        apply Nat.mul_le_mul_right; omega
      exact Nat.le_trans h2 hle
    · simp [dfaWeight8R, hq]

private def digit28 (v k : Nat) : Nat := (v / 268435456 ^ k) % 268435456

private theorem digit28_zero (v : Nat) : digit28 v 0 = v % 268435456 := by simp [digit28]

private theorem digit28_succ (v k : Nat) : digit28 v (k + 1) = digit28 (v / 268435456) k := by
  simp only [digit28, Nat.pow_succ', Nat.div_div_eq_div_mul]

private theorem digit28_lt (v k : Nat) : digit28 v k < 268435456 := Nat.mod_lt _ (by decide)

private theorem digit28_add : ∀ k a b, (∀ j, j ≤ k → digit28 a j + digit28 b j < 268435456) →
    digit28 (a + b) k = digit28 a k + digit28 b k ∧
    (a + b) / 268435456 ^ (k + 1) = a / 268435456 ^ (k + 1) + b / 268435456 ^ (k + 1)
  | 0, a, b, h => by
    have h0 := h 0 (Nat.le_refl 0)
    simp only [digit28, Nat.pow_zero, Nat.div_one] at h0 ⊢; omega
  | k + 1, a, b, h => by
    have h0 := h 0 (Nat.zero_le _); simp only [digit28_zero] at h0
    have hdiv : (a + b) / 268435456 = a / 268435456 + b / 268435456 := by omega
    have ih := digit28_add k (a / 268435456) (b / 268435456)
      (fun j hj => by simpa [digit28_succ] using h (j + 1) (by omega))
    rw [digit28_succ, digit28_succ, digit28_succ, hdiv]
    refine ⟨ih.1, ?_⟩
    have hp : 268435456 ^ (k + 1 + 1) = 268435456 * 268435456 ^ (k + 1) := Nat.pow_succ'
    rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      hdiv, ih.2]

private theorem testBit_digit28 (v k r : Nat) (hr : r < 28) :
    (digit28 v k).testBit r = v.testBit (28 * k + r) := by
  unfold digit28
  rw [show 268435456 = 2 ^ 28 by rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow,
    decide_eq_true hr, Bool.true_and, Nat.testBit_div_two_pow]
  congr 1; omega

private def rep28 : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + 268435456 * rep28 n

private theorem digit28_mul_rep28 : ∀ n c k, c < 268435456 → k < n →
    digit28 (c * rep28 n) k = c
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, c, 0, hc, _ => by
    unfold rep28
    rw [digit28_zero, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm c 268435456,
      Nat.mul_assoc]
    omega
  | n + 1, c, k + 1, hc, hk => by
    unfold rep28
    rw [digit28_succ, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm c 268435456,
      Nat.mul_assoc]
    have hdiv : (c + 268435456 * (c * rep28 n)) / 268435456 = c * rep28 n := by omega
    rw [hdiv]; exact digit28_mul_rep28 n c k hc (by omega)

private theorem repL8R_eq : repL8R = rep28 1024 := by decide +kernel
private theorem msbL8R_eq : msbL8R = 134217728 * rep28 1024 := by decide +kernel

private theorem bitBounded28_iff_div_zero (L x : Nat) :
    BitBounded (28 * L) x ↔ x / 268435456 ^ L = 0 := by
  rw [show 268435456 = 2 ^ 28 by rfl, ← Nat.pow_mul]
  constructor
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two_pow, Nat.zero_testBit]; exact h _ (by omega)
  · intro h j hj
    have hb := congrArg (fun z => z.testBit (j - 28 * L)) h
    rw [Nat.testBit_div_two_pow, Nat.zero_testBit, show j - 28 * L + 28 * L = j by omega] at hb
    exact hb

private theorem digit28_lor_shift {L a b : Nat} (ha : BitBounded (28 * L) a) (k : Nat) :
    digit28 (Nat.lor a (Nat.shiftLeft b (28 * L))) k =
      if k < L then digit28 a k else digit28 b (k - L) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 28
  · rw [testBit_digit28 _ _ _ hr, testBit_lor', testBit_shl']
    by_cases hk : k < L
    · have hlt : ¬ (28 * L ≤ 28 * k + r) := by omega
      simp [hk, testBit_digit28 _ _ _ hr, hlt]
    · have hge : 28 * L ≤ 28 * k + r := by omega
      rw [ha (28 * k + r) hge, Bool.false_or]
      simp [hk, testBit_digit28 _ _ _ hr, hge]
      congr 1; omega
  · have h1 : digit28 (Nat.lor a (Nat.shiftLeft b (28 * L))) k < 2 ^ r :=
      Nat.lt_of_lt_of_le (digit28_lt _ _)
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 28 ≤ r))
    have h2 : (if k < L then digit28 a k else digit28 b (k - L)) < 2 ^ r := by
      split
      · exact Nat.lt_of_lt_of_le (digit28_lt _ _)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 28 ≤ r))
      · exact Nat.lt_of_lt_of_le (digit28_lt _ _)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 28 ≤ r))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem lt_134217728_of_bit27 {u : Nat} (hu : u < 268435456)
    (h27 : u.testBit 27 = false) : u < 134217728 := by
  have d27 : (u / 2 ^ 27).testBit 0 = false := by rw [Nat.testBit_div_two_pow]; exact h27
  rw [Nat.testBit_zero] at d27; simp at d27; omega

private theorem digit28_mul5 {x k : Nat} (h : ∀ j, j ≤ k → digit28 x j < 53687091) :
    digit28 (mul5 x) k = 5 * digit28 x k := by
  unfold mul5
  have h2 : ∀ j, j ≤ k → digit28 (Nat.add x x) j = digit28 x j + digit28 x j := by
    intro j hj
    rw [Nat.add_eq]
    exact (digit28_add j x x (fun i hi => by have := h i (by omega); omega)).1
  have h4 : ∀ j, j ≤ k → digit28 (Nat.add (Nat.add x x) (Nat.add x x)) j = 4 * digit28 x j := by
    intro j hj
    rw [Nat.add_eq]
    have ha := (digit28_add j (Nat.add x x) (Nat.add x x)
      (fun i hi => by rw [h2 i (by omega)]; have := h i (by omega); omega)).1
    rw [ha, h2 j hj]; omega
  rw [Nat.add_eq]
  have ha := (digit28_add k (Nat.add (Nat.add x x) (Nat.add x x)) x
    (fun i hi => by rw [h4 i (by omega)]; have := h i (by omega); omega)).1
  rw [ha, h4 k (Nat.le_refl k)]; omega

private def TreeInv8R (L : Nat) (f : Nat → Nat → Nat) (tr : S13) : Prop :=
  (∀ q, q < 8192 → kM8R ≤ q → fg13 tr q = 0) ∧
  (∀ q, q < kM8R → BitBounded (28 * L) (fg13 tr q)) ∧
  (∀ q, q < kM8R → ∀ k, k < L → digit28 (fg13 tr q) k = f k q)

private theorem tr0_inv8R :
    TreeInv8R 1 (fun k q => dfaWeight8R (wordOf 0 k) q)
      (mp13 (fun r => Nat.land (Nat.shiftRight r 48) mask16) rsTree8R) := by
  obtain ⟨_, _, hdead, hcov⟩ := cover8R_facts
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hge
    rw [fg13_mp13]
    change mp0 _ (recOf8R q) = 0
    rw [hdead q hq hge]; rfl
  · intro q hq
    have ⟨hne, _, hwmax, _⟩ := hcov q hq
    rw [fg13_mp13]
    change Bool.rec (wRaw8R q) 0 (Nat.beq (recOf8R q) 0) |> BitBounded (28 * 1)
    rw [beq_zero_false_of_ne hne]; dsimp only
    have hw_lt : wRaw8R q < 2 ^ (28 * 1) := by
      have : wMax8R < 2 ^ (28 * 1) := by decide
      omega
    intro j hj
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hw_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hj))
  · intro q hq k hk
    have hk0 : k = 0 := by omega
    subst hk0
    have ⟨hne, _, hwmax, _⟩ := hcov q hq
    rw [fg13_mp13]
    change digit28 (Bool.rec (wRaw8R q) 0 (Nat.beq (recOf8R q) 0)) 0 = dfaWeight8R [] q
    rw [beq_zero_false_of_ne hne]; dsimp only
    have hw_lt : wRaw8R q < 268435456 := by
      have : wMax8R < 268435456 := by decide
      omega
    rw [digit28_zero, Nat.mod_eq_of_lt hw_lt]
    simp [dfaWeight8R, wWf8R_eq, hq]

private theorem stepStr8R_inv {d : Nat} {tr : S13} (hd : d < 10)
    (hinv : TreeInv8R (2 ^ d) (fun k q => dfaWeight8R (wordOf d k) q) tr) :
    TreeInv8R (2 ^ (d + 1)) (fun k q => dfaWeight8R (wordOf (d + 1) k) q)
      (stepStr8R rsTree8R tr (28 * 2 ^ d)) := by
  obtain ⟨_, _, hdead, hcov⟩ := cover8R_facts
  obtain ⟨htrDead, hbdd, hdig⟩ := hinv
  have hwt_lt : ∀ w : List Bool, w.length = d → ∀ q, dfaWeight8R w q < 134217728 := by
    intro w hw q
    have hle := dfaWeight8R_le_pow w q
    rw [hw] at hle
    have hp : 2 ^ d ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hmax : 2 ^ 9 * wMax8R < 134217728 := by decide
    have := Nat.mul_le_mul_right wMax8R hp
    omega
  have hdig_lt : ∀ q, q < 8192 → ∀ j, j < 2 ^ d → digit28 (fg13 tr q) j < 134217728 := by
    intro q hq j hj
    by_cases hqm : q < kM8R
    · rw [hdig q hqm j hj]
      exact hwt_lt (wordOf d j) (by
        have hlen : ∀ n k, (wordOf n k).length = n := by
          intro n; induction n with
          | zero => intro _; rfl
          | succ n ih => intro _; simp [wordOf, ih]
        exact hlen d j) q
    · rw [htrDead q hq (by omega)]; simp [digit28]
  have hbdd_all : ∀ q, q < 8192 → BitBounded (28 * 2 ^ d) (fg13 tr q) := by
    intro q hq
    by_cases hqm : q < kM8R
    · exact hbdd q hqm
    · rw [htrDead q hq (by omega)]; intro j _; exact Nat.zero_testBit j
  have hsum_step : ∀ q, q < kM8R →
      let v00 := fg13 tr (e00_8R q)
      let v01 := fg13 tr (e01_8R q)
      BitBounded (28 * 2 ^ d) (Nat.add v00 v01) ∧
      ∀ j, j < 2 ^ d → digit28 (Nat.add v00 v01) j = digit28 v00 j + digit28 v01 j := by
    intro q hq
    obtain ⟨_, _, _, he0, he1, _, _⟩ := hcov q hq
    have he0' : e00_8R q < 8192 := Nat.lt_of_le_of_lt he0 (by decide : kM8R < 8192)
    have he1' : e01_8R q < 8192 := Nat.lt_of_le_of_lt he1 (by decide : kM8R < 8192)
    have hno : ∀ j, j < 2 ^ d →
        digit28 (fg13 tr (e00_8R q)) j + digit28 (fg13 tr (e01_8R q)) j < 268435456 := by
      intro j hj
      have l0 := hdig_lt _ he0' j hj
      have l1 := hdig_lt _ he1' j hj
      omega
    have hdiv0 : (fg13 tr (e00_8R q) + fg13 tr (e01_8R q)) / 268435456 ^ (2 ^ d) = 0 := by
      have hp := Nat.two_pow_pos d
      have hda := (digit28_add (2 ^ d - 1) (fg13 tr (e00_8R q)) (fg13 tr (e01_8R q))
        (fun j hj => hno j (by omega))).2
      rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega] at hda
      rw [hda,
        (bitBounded28_iff_div_zero _ _).mp (hbdd_all _ he0'),
        (bitBounded28_iff_div_zero _ _).mp (hbdd_all _ he1')]
    refine ⟨(bitBounded28_iff_div_zero _ _).mpr hdiv0, fun j hj => ?_⟩
    rw [Nat.add_eq]
    exact (digit28_add j _ _ (fun i hi => hno i (by omega))).1
  unfold stepStr8R
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hge
    rw [fg13_mp13]; change mp0 _ (recOf8R q) = 0; rw [hdead q hq hge]; rfl
  · intro q hq
    obtain ⟨hne, _, _, _, _, he2, _⟩ := hcov q hq
    have he2' : e11_8R q < 8192 := Nat.lt_of_le_of_lt he2 (by decide : kM8R < 8192)
    rw [fg13_mp13]
    change BitBounded _ (Bool.rec _ 0 (Nat.beq (recOf8R q) 0))
    rw [beq_zero_false_of_ne hne]; dsimp only
    change BitBounded (28 * 2 ^ (d + 1))
      (Nat.lor (Nat.add (fg13 tr (e00_8R q)) (fg13 tr (e01_8R q)))
        (Nat.shiftLeft (fg13 tr (e11_8R q)) (28 * 2 ^ d)))
    rw [Nat.pow_succ, show 28 * (2 ^ d * 2) = 2 * (28 * 2 ^ d) by omega]
    exact lor_shift_bounded (hsum_step q hq).1 (hbdd_all _ he2')
  · intro q hq k hk
    obtain ⟨hne, _, _, he0, he1, he2, _⟩ := hcov q hq
    rw [fg13_mp13]
    change digit28 (Bool.rec _ 0 (Nat.beq (recOf8R q) 0)) k = _
    rw [beq_zero_false_of_ne hne]; dsimp only
    change digit28
      (Nat.lor (Nat.add (fg13 tr (e00_8R q)) (fg13 tr (e01_8R q)))
        (Nat.shiftLeft (fg13 tr (e11_8R q)) (28 * 2 ^ d))) k = _
    rw [digit28_lor_shift (hsum_step q hq).1 k]
    by_cases hkd : k < 2 ^ d
    · simp only [hkd, ↓reduceIte, wordOf, dfaWeight8R, hq]
      rw [(hsum_step q hq).2 k hkd]
      have h0 : digit28 (fg13 tr (e00_8R q)) k = dfaWeight8R (wordOf d k) (e00_8R q) := by
        by_cases hm0 : e00_8R q < kM8R
        · exact hdig _ hm0 k hkd
        · rw [htrDead _ (Nat.lt_of_le_of_lt he0 (by decide)) (by omega),
            dfaWeight8R_dead _ hm0]; simp [digit28]
      have h1 : digit28 (fg13 tr (e01_8R q)) k = dfaWeight8R (wordOf d k) (e01_8R q) := by
        by_cases hm1 : e01_8R q < kM8R
        · exact hdig _ hm1 k hkd
        · rw [htrDead _ (Nat.lt_of_le_of_lt he1 (by decide)) (by omega),
            dfaWeight8R_dead _ hm1]; simp [digit28]
      rw [h0, h1]
    · have hk2 : k - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hk; omega
      simp only [hkd, ↓reduceIte, wordOf, dfaWeight8R, hq]
      by_cases hm2 : e11_8R q < kM8R
      · exact hdig _ hm2 (k - 2 ^ d) hk2
      · rw [htrDead _ (Nat.lt_of_le_of_lt he2 (by decide)) (by omega),
          dfaWeight8R_dead _ hm2]; simp [digit28]

private def shFrom8R : Nat → Nat → List Nat
  | _, 0 => []
  | d, m + 1 => (28 * 2 ^ d) :: shFrom8R (d + 1) m

private theorem shList8R_eq : shList8R = shFrom8R 0 10 := by decide +kernel

private theorem runSuf8R_inv : ∀ m d tr, d + m ≤ 10 →
    TreeInv8R (2 ^ d) (fun k q => dfaWeight8R (wordOf d k) q) tr →
    TreeInv8R (2 ^ (d + m)) (fun k q => dfaWeight8R (wordOf (d + m) k) q)
      (runSuf8R rsTree8R (shFrom8R d m) tr)
  | 0, _, _, _, hinv => by simpa [shFrom8R, runSuf8R] using hinv
  | m + 1, d, tr, hdm, hinv => by
    have hinv' := stepStr8R_inv (by omega) hinv
    have hrec := runSuf8R_inv m (d + 1) _ (by omega) hinv'
    simpa [shFrom8R, runSuf8R, show d + 1 + m = d + (m + 1) by omega] using hrec

private theorem stepLtr8R_inv {pref : List Bool} {tr : S13} (hplen : pref.length ≤ 1)
    (hinv : TreeInv8R 1024 (fun k q => dfaWeight8R (pref ++ wordOf 10 k) q) tr) :
    TreeInv8R 1024 (fun k q => dfaWeight8R ((false :: pref) ++ wordOf 10 k) q)
      (stepLtr8R rsTree8R tr) := by
  obtain ⟨_, _, hdead, hcov⟩ := cover8R_facts
  obtain ⟨htrDead, hbdd, hdig⟩ := hinv
  have hword_len : ∀ n k, (wordOf n k).length = n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro _; simp [wordOf, ih]
  have hdig_lt : ∀ q, q < 8192 → ∀ j, j < 1024 → digit28 (fg13 tr q) j < 134217728 := by
    intro q hq j hj
    by_cases hqm : q < kM8R
    · rw [hdig q hqm j hj]; dsimp only
      have hle := dfaWeight8R_le_pow (pref ++ wordOf 10 j) q
      rw [List.length_append, hword_len] at hle
      have hp : 2 ^ (pref.length + 10) ≤ 2 ^ 11 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hmax : 2 ^ 11 * wMax8R < 134217728 := by decide
      have := Nat.mul_le_mul_right wMax8R hp
      omega
    · rw [htrDead q hq (by omega)]; simp [digit28]
  have hbdd_all : ∀ q, q < 8192 → BitBounded (28 * 1024) (fg13 tr q) := by
    intro q hq
    by_cases hqm : q < kM8R
    · exact hbdd q hqm
    · rw [htrDead q hq (by omega)]; intro j _; exact Nat.zero_testBit j
  unfold stepLtr8R
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hge
    rw [fg13_mp13]; change mp0 _ (recOf8R q) = 0; rw [hdead q hq hge]; rfl
  · intro q hq
    obtain ⟨hne, _, _, he0, he1, _, _⟩ := hcov q hq
    have he0' : e00_8R q < 8192 := Nat.lt_of_le_of_lt he0 (by decide : kM8R < 8192)
    have he1' : e01_8R q < 8192 := Nat.lt_of_le_of_lt he1 (by decide : kM8R < 8192)
    rw [fg13_mp13]
    change BitBounded (28 * 1024) (Bool.rec _ 0 (Nat.beq (recOf8R q) 0))
    rw [beq_zero_false_of_ne hne]; dsimp only
    change BitBounded (28 * 1024) (Nat.add (fg13 tr (e00_8R q)) (fg13 tr (e01_8R q)))
    have hno : ∀ j, j ≤ 1023 →
        digit28 (fg13 tr (e00_8R q)) j + digit28 (fg13 tr (e01_8R q)) j < 268435456 := by
      intro j hj
      have l0 := hdig_lt _ he0' j (by omega)
      have l1 := hdig_lt _ he1' j (by omega)
      omega
    have hdiv0 : BitBounded (28 * 1024)
        (Nat.add (fg13 tr (e00_8R q)) (fg13 tr (e01_8R q))) := by
      have haux : ∀ (n : Nat) (a b : Nat),
          BitBounded (28 * (n + 1)) a → BitBounded (28 * (n + 1)) b →
          (∀ j, j ≤ n → digit28 a j + digit28 b j < 268435456) →
          BitBounded (28 * (n + 1)) (Nat.add a b) := by
        intro n a b ha hb hlt
        apply (bitBounded28_iff_div_zero _ _).mpr
        rw [Nat.add_eq, (digit28_add n a b hlt).2,
          (bitBounded28_iff_div_zero _ _).mp ha,
          (bitBounded28_iff_div_zero _ _).mp hb]
      exact haux 1023 _ _ (hbdd_all _ he0') (hbdd_all _ he1') hno
    exact hdiv0
  · intro q hq k hk
    obtain ⟨hne, _, _, he0, he1, _, _⟩ := hcov q hq
    have he0' : e00_8R q < 8192 := Nat.lt_of_le_of_lt he0 (by decide : kM8R < 8192)
    have he1' : e01_8R q < 8192 := Nat.lt_of_le_of_lt he1 (by decide : kM8R < 8192)
    rw [fg13_mp13]
    change digit28 (Bool.rec _ 0 (Nat.beq (recOf8R q) 0)) k = _
    rw [beq_zero_false_of_ne hne]; dsimp only
    change digit28 (Nat.add (fg13 tr (e00_8R q)) (fg13 tr (e01_8R q))) k = _
    rw [Nat.add_eq, (digit28_add k _ _ (fun j hj => by
      have l0 := hdig_lt _ he0' j (by omega)
      have l1 := hdig_lt _ he1' j (by omega)
      omega)).1]
    have h0 : digit28 (fg13 tr (e00_8R q)) k =
        dfaWeight8R (pref ++ wordOf 10 k) (e00_8R q) := by
      by_cases hm0 : e00_8R q < kM8R
      · exact hdig _ hm0 k hk
      · rw [htrDead _ he0' (by omega), dfaWeight8R_dead _ hm0]; simp [digit28]
    have h1 : digit28 (fg13 tr (e01_8R q)) k =
        dfaWeight8R (pref ++ wordOf 10 k) (e01_8R q) := by
      by_cases hm1 : e01_8R q < kM8R
      · exact hdig _ hm1 k hk
      · rw [htrDead _ he1' (by omega), dfaWeight8R_dead _ hm1]; simp [digit28]
    rw [h0, h1]
    simp [dfaWeight8R, hq]

private theorem stepRtr8R_inv {pref : List Bool} {tr : S13}
    (hinv : TreeInv8R 1024 (fun k q => dfaWeight8R (pref ++ wordOf 10 k) q) tr) :
    TreeInv8R 1024 (fun k q => dfaWeight8R ((true :: pref) ++ wordOf 10 k) q)
      (stepRtr8R rsTree8R tr) := by
  obtain ⟨_, _, hdead, hcov⟩ := cover8R_facts
  obtain ⟨htrDead, hbdd, hdig⟩ := hinv
  unfold stepRtr8R
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hge
    rw [fg13_mp13]; change mp0 _ (recOf8R q) = 0; rw [hdead q hq hge]; rfl
  · intro q hq
    obtain ⟨hne, _, _, _, _, he2, _⟩ := hcov q hq
    rw [fg13_mp13]
    change BitBounded (28 * 1024) (Bool.rec _ 0 (Nat.beq (recOf8R q) 0))
    rw [beq_zero_false_of_ne hne]; dsimp only
    change BitBounded (28 * 1024) (fg13 tr (e11_8R q))
    by_cases hm2 : e11_8R q < kM8R
    · exact hbdd _ hm2
    · rw [htrDead _ (Nat.lt_of_le_of_lt he2 (by decide)) (by omega)]
      intro j _; exact Nat.zero_testBit j
  · intro q hq k hk
    obtain ⟨hne, _, _, _, _, he2, _⟩ := hcov q hq
    rw [fg13_mp13]
    change digit28 (Bool.rec _ 0 (Nat.beq (recOf8R q) 0)) k = _
    rw [beq_zero_false_of_ne hne]; dsimp only
    change digit28 (fg13 tr (e11_8R q)) k = _
    by_cases hm2 : e11_8R q < kM8R
    · rw [hdig _ hm2 k hk]; simp [dfaWeight8R, hq]
    · rw [htrDead _ (Nat.lt_of_le_of_lt he2 (by decide)) (by omega)]
      simp [dfaWeight8R, hq, dfaWeight8R_dead _ hm2, digit28]

private theorem chkV8R_spec {pref : List Bool} {tr : S13} (hplen : pref.length = 2)
    (hinv : TreeInv8R 1024 (fun k q => dfaWeight8R (pref ++ wordOf 10 k) q) tr)
    (hchk : chkV8R rsTree8R tr = true) :
    ∀ q k, k < 1024 → 5 * dfaWeight8R (pref ++ wordOf 10 k) q ≤ 48 * wWf8R q := by
  obtain ⟨_, _, _, hcov⟩ := cover8R_facts
  obtain ⟨_, _, hdig⟩ := hinv
  have hword_len : ∀ n k, (wordOf n k).length = n := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro _; simp [wordOf, ih]
  intro q k hk
  by_cases hqm : q < kM8R
  · obtain ⟨hne, _, hwmax, _⟩ := hcov q hqm
    have hal := al13_spec _ rsTree8R tr hchk q
    unfold al0 at hal
    change Bool.rec _ true (Nat.beq (recOf8R q) 0) = true at hal
    rw [beq_zero_false_of_ne hne] at hal; dsimp only at hal
    let vi := fg13 tr q
    let pad := Nat.sub lim27 (Nat.mul eigP8R (wRaw8R q))
    have hland : Nat.land (Nat.add (Nat.mul pad repL8R) (mul5 vi)) msbL8R = 0 :=
      Nat.eq_of_beq_eq_true hal
    have hpad_lt : 48 * wRaw8R q ≤ 134217727 := by
      have : 48 * wMax8R ≤ 134217727 := by decide
      have := Nat.mul_le_mul_left 48 hwmax
      omega
    have hd_pad : ∀ j, j < 1024 → digit28 (Nat.mul pad repL8R) j = 134217727 - 48 * wRaw8R q := by
      intro j hj
      rw [Nat.mul_eq, repL8R_eq]
      exact digit28_mul_rep28 1024 _ j (by dsimp [pad, lim27]; omega) hj
    have hd_vi : ∀ j, j ≤ k → digit28 vi j < 26843545 := by
      intro j hj
      rw [hdig q hqm j (by omega)]; dsimp only
      have hle := dfaWeight8R_le_pow (pref ++ wordOf 10 j) q
      rw [List.length_append, hplen, hword_len] at hle
      have hmax : 2 ^ (2 + 10) * wMax8R < 26843545 := by decide
      omega
    have hsum_lt : ∀ j, j ≤ k →
        digit28 (Nat.mul pad repL8R) j + digit28 (mul5 vi) j < 268435456 := by
      intro j hj
      rw [hd_pad j (by omega), digit28_mul5 (fun i hi => by have := hd_vi i (by omega); omega)]
      have := hd_vi j hj
      omega
    have hd_tot : digit28 (Nat.add (Nat.mul pad repL8R) (mul5 vi)) k =
        (134217727 - 48 * wRaw8R q) + 5 * digit28 vi k := by
      rw [Nat.add_eq, (digit28_add k _ _ hsum_lt).1, hd_pad k hk,
        digit28_mul5 (fun i hi => by have := hd_vi i hi; omega)]
    have hd_msb : digit28 msbL8R k = 134217728 := by
      rw [msbL8R_eq]; exact digit28_mul_rep28 1024 134217728 k (by decide) hk
    have hb27 := congrArg (fun z => z.testBit (28 * k + 27)) hland
    rw [testBit_land', Nat.zero_testBit, ← testBit_digit28 _ _ 27 (by decide),
      ← testBit_digit28 _ _ 27 (by decide), hd_msb] at hb27
    have ht : (134217728 : Nat).testBit 27 = true := by decide
    rw [ht, Bool.and_true] at hb27
    have htot_lt := lt_134217728_of_bit27 (digit28_lt _ _) hb27
    rw [hd_tot, hdig q hqm k hk] at htot_lt
    dsimp only at htot_lt
    rw [wWf8R_eq, ite_eq_left hqm]
    omega
  · rw [dfaWeight8R_dead _ hqm]; simp [wWf8R_eq, hqm]

private theorem walkHi8R_spec : ∀ h pref tr, pref.length + h = 2 →
    TreeInv8R 1024 (fun k q => dfaWeight8R (pref ++ wordOf 10 k) q) tr →
    walkHi8R rsTree8R h tr = true →
    ∀ u : List Bool, u.length = h → ∀ q k, k < 1024 →
      5 * dfaWeight8R (u.reverse ++ pref ++ wordOf 10 k) q ≤ 48 * wWf8R q
  | 0, pref, tr, hlen, hinv, hw, u, hu, q, k, hk => by
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
    subst hu0
    simpa using chkV8R_spec (by omega) hinv hw q k hk
  | h + 1, pref, tr, hlen, hinv, hw, u, hu, q, k, hk => by
    change Bool.rec false
      (walkHi8R rsTree8R h (stepRtr8R rsTree8R tr))
      (walkHi8R rsTree8R h (stepLtr8R rsTree8R tr)) = true at hw
    obtain ⟨hwL, hwR⟩ := bool_rec_false_eq hw
    match u, hu with
    | false :: us, hu' =>
      have ih := walkHi8R_spec h (false :: pref) _ (by simp; omega)
        (stepLtr8R_inv (by omega) hinv) hwL us (by simpa using hu') q k hk
      simpa [List.reverse_cons, List.append_assoc] using ih
    | true :: us, hu' =>
      have ih := walkHi8R_spec h (true :: pref) _ (by simp; omega)
        (stepRtr8R_inv hinv) hwR us (by simpa using hu') q k hk
      simpa [List.reverse_cons, List.append_assoc] using ih

private theorem block12_bound_one (c : List Bool) (hc : c.length = 12) (q : Nat) :
    5 * dfaWeight8R c q ≤ 48 * wWf8R q := by
  have h := block12_8R_ok
  unfold checkBlock12_8R at h
  rw [shList8R_eq] at h
  have hinv_s := runSuf8R_inv 10 0 _ (by omega) tr0_inv8R
  rw [Nat.zero_add] at hinv_s
  let u := (c.take 2).reverse
  let suf := c.drop 2
  have hu_len : u.length = 2 := by simp [u, hc]
  have hsuf_len : suf.length = 10 := by simp [suf, hc]
  have hk : codeList suf < 1024 := by
    have := codeList_lt suf
    rw [hsuf_len] at this
    exact this
  have hres := walkHi8R_spec 2 [] _ (by simp) (by simpa using hinv_s) h u hu_len q (codeList suf) hk
  have hword : wordOf 10 (codeList suf) = suf := by rw [← hsuf_len]; exact wordOf_codeList suf
  have hcat : u.reverse ++ [] ++ wordOf 10 (codeList suf) = c := by
    simp [u, suf, hword, List.take_append_drop]
  rwa [hcat] at hres

private theorem dfaWeight8R_append_le : ∀ (u v : List Bool) {a b : Nat},
    (∀ q, a * dfaWeight8R v q ≤ b * wWf8R q) →
    ∀ q, a * dfaWeight8R (u ++ v) q ≤ b * dfaWeight8R u q
  | [], _, _, _, hv, q => hv q
  | false :: us, v, a, b, hv, q => by
    by_cases hq : q < kM8R
    · simp only [List.cons_append, dfaWeight8R, hq, ↓reduceIte, Nat.mul_add]
      exact Nat.add_le_add
        (dfaWeight8R_append_le us v hv (e00_8R q))
        (dfaWeight8R_append_le us v hv (e01_8R q))
    · simp [dfaWeight8R, hq]
  | true :: us, v, a, b, hv, q => by
    by_cases hq : q < kM8R
    · simp only [List.cons_append, dfaWeight8R, hq, ↓reduceIte]
      exact dfaWeight8R_append_le us v hv (e11_8R q)
    · simp [dfaWeight8R, hq]

private theorem dfaWeight8R_blocks : ∀ m (c : List Bool), c.length = 12 * m → ∀ q,
    5 ^ m * dfaWeight8R c q ≤ 48 ^ m * wWf8R q
  | 0, c, hc, q => by
    have : c = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
    subst this; simp [dfaWeight8R]
  | m + 1, c, hc, q => by
    let pre := c.take (12 * m)
    let last := c.drop (12 * m)
    have hpre : pre.length = 12 * m := by simp [pre, hc]
    have hlast : last.length = 12 := by simp [last, hc]; omega
    have hcat : c = pre ++ last := (List.take_append_drop _ _).symm
    rw [hcat, Nat.pow_succ, Nat.pow_succ]
    calc (5 ^ m * 5) * dfaWeight8R (pre ++ last) q
        = 5 ^ m * (5 * dfaWeight8R (pre ++ last) q) := by rw [Nat.mul_assoc]
      _ ≤ 5 ^ m * (48 * dfaWeight8R pre q) :=
          Nat.mul_le_mul_left _ (dfaWeight8R_append_le pre last (block12_bound_one last hlast) q)
      _ = 48 * (5 ^ m * dfaWeight8R pre q) := by ac_rfl
      _ ≤ 48 * (48 ^ m * wWf8R q) := Nat.mul_le_mul_left _ (dfaWeight8R_blocks m pre hpre q)
      _ = (48 ^ m * 48) * wWf8R q := by ac_rfl

private theorem dfaWords8Rich_length_le_weight : ∀ (c : List Bool) (q : Nat),
    wMin8R * (dfaWords8Rich q c).length ≤ dfaWeight8R c q
  | [], q => by
    obtain ⟨_, _, _, hcov⟩ := cover8R_facts
    by_cases hq : q < kM8R
    · have hw := (hcov q hq).2.1
      simp only [dfaWords8Rich, dfaWeight8R, wWf8R_eq, hq, ↓reduceIte,
        List.length_singleton, Nat.mul_one]
      exact hw
    · simp [dfaWords8Rich, dfaWeight8R, wWf8R_eq, hq]
  | false :: cs, q => by
    by_cases hq : q < kM8R
    · simp only [dfaWords8Rich, dfaWeight8R, hq, ↓reduceIte, List.length_append, List.length_map,
        Nat.mul_add]
      exact Nat.add_le_add
        (dfaWords8Rich_length_le_weight cs (e00_8R q))
        (dfaWords8Rich_length_le_weight cs (e01_8R q))
    · simp [dfaWords8Rich, dfaWeight8R, hq]
  | true :: cs, q => by
    by_cases hq : q < kM8R
    · simp only [dfaWords8Rich, dfaWeight8R, hq, ↓reduceIte, List.length_map]
      exact dfaWords8Rich_length_le_weight cs (e11_8R q)
    · simp [dfaWords8Rich, dfaWeight8R, hq]

private theorem dfaWords8Rich_len_pow : ∀ (c : List Bool) (q : Nat),
    (dfaWords8Rich q c).length ≤ 2 ^ c.length
  | [], q => by by_cases hq : q < kM8R <;> simp [dfaWords8Rich, hq]
  | false :: cs, q => by
    have h1 := dfaWords8Rich_len_pow cs (e00_8R q)
    have h2 := dfaWords8Rich_len_pow cs (e01_8R q)
    by_cases hq : q < kM8R
    · simp only [dfaWords8Rich, hq, ↓reduceIte, List.length_append, List.length_map,
        List.length_cons, Nat.pow_succ]; omega
    · simp [dfaWords8Rich, hq]
  | true :: cs, q => by
    have h1 := dfaWords8Rich_len_pow cs (e11_8R q)
    by_cases hq : q < kM8R
    · simp only [dfaWords8Rich, hq, ↓reduceIte, List.length_map, List.length_cons, Nat.pow_succ]
      omega
    · simp [dfaWords8Rich, hq]

private theorem dfaWords8Rich_append_le : ∀ (u v : List Bool) (q : Nat),
    (dfaWords8Rich q (u ++ v)).length ≤ (dfaWords8Rich q u).length * 2 ^ v.length
  | [], v, q => by
    by_cases hq : q < kM8R
    · simp only [List.nil_append, dfaWords8Rich, hq, ↓reduceIte, List.length_singleton, Nat.one_mul]
      exact dfaWords8Rich_len_pow v q
    · have hz : ∀ w, dfaWords8Rich q w = [] := by
        intro w; cases w with | nil => simp [dfaWords8Rich, hq] | cons b _ => cases b <;> simp [dfaWords8Rich, hq]
      simp [hz]
  | false :: us, v, q => by
    by_cases hq : q < kM8R
    · simp only [List.cons_append, dfaWords8Rich, hq, ↓reduceIte, List.length_append,
        List.length_map, Nat.add_mul]
      exact Nat.add_le_add
        (dfaWords8Rich_append_le us v (e00_8R q))
        (dfaWords8Rich_append_le us v (e01_8R q))
    · simp [dfaWords8Rich, hq]
  | true :: us, v, q => by
    by_cases hq : q < kM8R
    · simp only [List.cons_append, dfaWords8Rich, hq, ↓reduceIte, List.length_map]
      exact dfaWords8Rich_append_le us v (e11_8R q)
    · simp [dfaWords8Rich, hq]

/-! ### Headline Left-Richness, Horizontal Diversity, and Terminal-Hearing Bounds -/

/-- Every center word of length `12 * m` admits at most `(1024 / 105) * (48 / 5) ^ m` OR words
in `dfaWords8Rich 0`. -/
theorem strip8_or_word_count (m : Nat) (c : List Bool) (hc : c.length = 12 * m) :
    105 * 5 ^ m * (dfaWords8Rich 0 c).length ≤ 1024 * 48 ^ m := by
  obtain ⟨_, hw0, _, _⟩ := cover8R_facts
  have h1 := dfaWords8Rich_length_le_weight c 0
  have h2 := dfaWeight8R_blocks m c hc 0
  have hw0' : wWf8R 0 = w0_8R := by simp [wWf8R_eq, (by decide : 0 < kM8R), hw0]
  rw [hw0'] at h2
  have h3 : (wMin8R * 5 ^ m) * (dfaWords8Rich 0 c).length ≤ 48 ^ m * w0_8R := calc
    (wMin8R * 5 ^ m) * (dfaWords8Rich 0 c).length
        = 5 ^ m * (wMin8R * (dfaWords8Rich 0 c).length) := by ac_rfl
    _ ≤ 5 ^ m * dfaWeight8R c 0 := Nat.mul_le_mul_left _ h1
    _ ≤ 48 ^ m * w0_8R := h2
  have hwm : wMin8R = 2 * 105 := by decide
  have hw0v : w0_8R = 2 * 1024 := by decide
  rw [hwm, hw0v] at h3
  have h' : 2 * (105 * 5 ^ m * (dfaWords8Rich 0 c).length) ≤ 2 * (1024 * 48 ^ m) := calc
    2 * (105 * 5 ^ m * (dfaWords8Rich 0 c).length)
        = (2 * 105 * 5 ^ m) * (dfaWords8Rich 0 c).length := by ac_rfl
    _ ≤ 48 ^ m * (2 * 1024) := h3
    _ = 2 * (1024 * 48 ^ m) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h' (by decide : 0 < 2)

/-- All-length OR-word bound obtained by splitting `c` into `c.length / 12` blocks of length 12
and a remainder of length `c.length % 12`. -/
theorem strip8_or_word_count_any (c : List Bool) :
    105 * 5 ^ (c.length / 12) * (dfaWords8Rich 0 c).length ≤
      1024 * 2 ^ (c.length % 12) * 48 ^ (c.length / 12) := by
  let m := c.length / 12
  let pre := c.take (12 * m)
  let suf := c.drop (12 * m)
  have hpre : pre.length = 12 * m := by simp [pre, m]; omega
  have hsuf : suf.length = c.length % 12 := by simp [suf, m]; omega
  have hcat : c = pre ++ suf := (List.take_append_drop _ _).symm
  have hsp := dfaWords8Rich_append_le pre suf 0
  rw [← hcat, hsuf] at hsp
  have hblk := strip8_or_word_count m pre hpre
  calc 105 * 5 ^ m * (dfaWords8Rich 0 c).length
      ≤ 105 * 5 ^ m * ((dfaWords8Rich 0 pre).length * 2 ^ (c.length % 12)) :=
          Nat.mul_le_mul_left _ hsp
    _ = (105 * 5 ^ m * (dfaWords8Rich 0 pre).length) * 2 ^ (c.length % 12) := by ac_rfl
    _ ≤ (1024 * 48 ^ m) * 2 ^ (c.length % 12) := Nat.mul_le_mul_right _ hblk
    _ = 1024 * 2 ^ (c.length % 12) * 48 ^ m := by ac_rfl

private def keyStrip8 (T P m t : Nat) : Nat × List Bool :=
  if t < T then (t, []) else (T + (t - T) % P, segment (orCol 0) t (12 * m))

private theorem leftWord_of_keyStrip8 {T P m : Nat}
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) {a b : Nat}
    (h : keyStrip8 T P m a = keyStrip8 T P m b) : leftWord a (12 * m) = leftWord b (12 * m) := by
  unfold keyStrip8 at h
  by_cases ha : a < T <;> by_cases hb : b < T <;> simp only [ha, hb, ↓reduceIte] at h
  · rw [(Prod.mk.inj h).1]
  · have := (Prod.mk.inj h).1; omega
  · have := (Prod.mk.inj h).1; omega
  · obtain ⟨hphase, hor⟩ := Prod.mk.inj h
    apply Rule30LeftRichness.leftWord_eq
    · intro k _
      rw [Rule30LeftRichness.center_phase per (a + k) (by omega),
        Rule30LeftRichness.center_phase per (b + k) (by omega)]
      congr 2
      have h1 : (a + k - T) % P = ((a - T) % P + k % P) % P := by
        rw [show a + k - T = (a - T) + k by omega, Nat.add_mod]
      have h2 : (b + k - T) % P = ((b - T) % P + k % P) % P := by
        rw [show b + k - T = (b - T) + k by omega, Nat.add_mod]
      rw [h1, h2, show (a - T) % P = (b - T) % P by omega]
    · exact fun k hk => Rule30LeftRichnessStripCert.segment_at hor k hk

private noncomputable def keyListStrip8 (T P m : Nat) : List (Nat × List Bool) :=
  (List.range T).map (fun t => (t, [])) ++
    (List.range P).flatMap (fun p =>
      (dfaWords8Rich 0 (segment (fun i => cell i 0) (T + p) (12 * m))).map (fun w => (T + p, w)))

private theorem keyStrip8_mem {T P m : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (t : Nat) :
    keyStrip8 T P m t ∈ keyListStrip8 T P m := by
  unfold keyStrip8 keyListStrip8
  by_cases ht : t < T
  · simp only [ht, ↓reduceIte]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  · simp only [ht, ↓reduceIte]
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(t - T) % P, List.mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
    refine List.mem_map.mpr ⟨segment (orCol 0) t (12 * m), ?_, rfl⟩
    have obs := strip8_or_words_mem seed t (12 * m)
    have e1 : segment (fun i => evol seed i 0 || evol seed i 1) t (12 * m) =
        segment (orCol 0) t (12 * m) := by
      apply Rule30LeftRichnessStripCert.segment_congr; intro k _; simp [orCol, evol_seed]
    have e2 : segment (fun i => evol seed i 0) t (12 * m) =
        segment (fun i => cell i 0) (T + (t - T) % P) (12 * m) := by
      apply Rule30LeftRichnessStripCert.segment_congr; intro k _
      rw [evol_seed,
        Rule30LeftRichness.center_phase per (t + k) (by omega),
        Rule30LeftRichness.center_phase per (T + (t - T) % P + k) (by omega)]
      congr 2
      rw [show t + k - T = (t - T) + k by omega,
        show T + (t - T) % P + k - T = (t - T) % P + k by omega, Nat.mod_add_mod]
    rw [e1, e2] at obs; exact obs

/-- Under an eventual center period `P > 0` from `T` onward, pairwise distinct left words of width
`12 * m` satisfy `105 * 5 ^ m * ts.length ≤ 105 * 5 ^ m * T + 1024 * P * 48 ^ m`. -/
theorem length_le_of_periodic_strip_eight {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (m : Nat) (ts : List Nat)
    (hnd : (ts.map (fun t => leftWord t (12 * m))).Nodup) :
    105 * 5 ^ m * ts.length ≤ 105 * 5 ^ m * T + 1024 * P * 48 ^ m := by
  have hk : (ts.map (keyStrip8 T P m)).Nodup := by
    rw [List.Nodup, List.pairwise_map] at hnd ⊢
    exact hnd.imp (fun hne heq => hne (leftWord_of_keyStrip8 per heq))
  have hsub : ts.map (keyStrip8 T P m) ⊆ keyListStrip8 T P m := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    exact keyStrip8_mem hp per t
  have hlen : ts.length ≤ (keyListStrip8 T P m).length := by
    calc ts.length = (ts.map (keyStrip8 T P m)).length := (List.length_map _).symm
      _ ≤ (keyListStrip8 T P m).length := hk.length_le_of_subset hsub
  have hkl : 105 * 5 ^ m * (keyListStrip8 T P m).length ≤
      105 * 5 ^ m * T + P * (1024 * 48 ^ m) := by
    unfold keyListStrip8
    rw [List.length_append, List.length_map, List.length_range, Nat.mul_add]
    have hfm := flatMap_scaled_length_le (105 * 5 ^ m) (1024 * 48 ^ m) (List.range P)
      (fun p => (dfaWords8Rich 0 (segment (fun i => cell i 0) (T + p) (12 * m))).map
        (fun w => (T + p, w)))
      (fun p _ => by rw [List.length_map]; exact strip8_or_word_count m _ (segment_length _ _ _))
    rw [List.length_range] at hfm
    omega
  have hmul := Nat.mul_le_mul_left (105 * 5 ^ m) hlen
  have hcomm : 1024 * P * 48 ^ m = P * (1024 * 48 ^ m) := by ac_rfl
  rw [hcomm]; omega

/-- Problem 1 from width-8 strip left-word richness (`48 / 5` bound per 12 cells). -/
theorem problem1_of_strip_eight_rich_left
    (h : ∀ T P : Nat, 0 < P → ∃ m : Nat, ∃ ts : List Nat,
      (ts.map (fun t => leftWord t (12 * m))).Nodup ∧
      105 * 5 ^ m * T + 1024 * P * 48 ^ m < 105 * 5 ^ m * ts.length) :
    Rule30Prize.Problem1 := by
  rintro ⟨T, P, hp, per⟩
  obtain ⟨m, ts, hnd, hlt⟩ := h T P hp
  have hb := length_le_of_periodic_strip_eight hp
    (fun t ht => by simpa [Rule30Prize.center] using per t ht) m ts hnd
  omega

private theorem eight_covers : Rule30HorizontalDiversity.Covers (dfaWords8Rich 0) := by
  intro x t n
  rw [seg_eq, seg_eq]
  exact strip8_or_words_mem x t n

private def eightBudget (n : Nat) : Nat :=
  if n % 12 = 0 then 1024 * 48 ^ (n / 12) / (105 * 5 ^ (n / 12)) else 2 ^ n

private theorem eight_bound (c : List Bool) :
    (dfaWords8Rich 0 c).length ≤ eightBudget c.length := by
  by_cases h : c.length % 12 = 0
  · simp only [eightBudget, h, ↓reduceIte]
    have hc : c.length = 12 * (c.length / 12) := by omega
    have h' := strip8_or_word_count (c.length / 12) c hc
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))).mpr
    rw [Nat.mul_comm]
    exact h'
  · simp only [eightBudget, h, ↓reduceIte]
    exact dfaWords8Rich_len_pow c 0

/-- Horizontal vocabulary cap `105 * 5 ^ m * H (12 * m) ≤ 105 * 5 ^ m * T + P * (1024 * 48 ^ m)`
under an eventual center period `P > 0` from `T` onward. -/
theorem eight_cell_horizontal_count {T P : Nat} (hp : 0 < P)
    (per : ∀ t, T ≤ t → cell (t + P) 0 = cell t 0) (m : Nat) :
    105 * 5 ^ m * H (12 * m) ≤ 105 * 5 ^ m * T + P * (1024 * 48 ^ m) := by
  have h := horizontal_count_of_channel (dfaWords8Rich 0) (budget := eightBudget)
    eight_bound eight_covers hp per (12 * m)
  have hb : eightBudget (12 * m) = 1024 * 48 ^ m / (105 * 5 ^ m) := by
    simp [eightBudget, Nat.mul_mod_right, Nat.mul_div_cancel_left m (by decide : 0 < 12)]
  rw [hb] at h
  calc 105 * 5 ^ m * H (12 * m)
      ≤ 105 * 5 ^ m * (T + P * (1024 * 48 ^ m / (105 * 5 ^ m))) := Nat.mul_le_mul_left _ h
    _ = 105 * 5 ^ m * T + P * ((1024 * 48 ^ m / (105 * 5 ^ m)) * (105 * 5 ^ m)) := by
        rw [Nat.mul_add]; ac_rfl
    _ ≤ 105 * 5 ^ m * T + P * (1024 * 48 ^ m) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) _

/-- Terminal-hearing bridge from the width-8 `48 / 5` strip bound: any pair density `a / b` with
`48 ^ b < 2 ^ (24 * a) * 5 ^ b` implies `Rule30Prize.Problem1`. -/
theorem problem1_of_eight_cell_pairs {a b : Nat} (gap : 48 ^ b < 2 ^ (24 * a) * 5 ^ b)
    (ab : PairDensity a b) : Rule30Prize.Problem1 := by
  rintro ⟨T, P, hP, per⟩
  obtain ⟨L, hL⟩ := Rule30HearingSixAndBarriers.growth_gap (48 ^ b) (2 ^ (24 * a) * 5 ^ b)
    (2 ^ (24 * a) * (105 * T + 1024 * P) ^ b)
    (Nat.pow_pos (by decide)) gap
  obtain ⟨s, hs, N, hN, c, hm⟩ := ab (12 * L)
  have hv := rate_bound_of_budget hN (Rule30TerminalCensus.vocabulary_budget c) hm
  have hcap := eight_cell_horizontal_count hP per (s / 12 + 1)
  generalize hk : s / 12 = k at hcap
  have hks : 12 * k ≤ s := by omega
  have hkL : L ≤ k + 1 := by omega
  have hsm : s ≤ 12 * (k + 1) := by omega
  have hpow : 5 ^ (k + 1) ≤ 48 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
  have h1 : H (12 * (k + 1)) * 5 ^ (k + 1) ≤ (105 * T + 1024 * P) * 48 ^ (k + 1) := calc
    H (12 * (k + 1)) * 5 ^ (k + 1)
        = 5 ^ (k + 1) * H (12 * (k + 1)) := Nat.mul_comm _ _
    _ ≤ 105 * (5 ^ (k + 1) * H (12 * (k + 1))) := Nat.le_mul_of_pos_left _ (by decide)
    _ = 105 * 5 ^ (k + 1) * H (12 * (k + 1)) := (Nat.mul_assoc ..).symm
    _ ≤ 105 * 5 ^ (k + 1) * T + P * (1024 * 48 ^ (k + 1)) := hcap
    _ ≤ 105 * 48 ^ (k + 1) * T + P * (1024 * 48 ^ (k + 1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)) _
    _ = (105 * T + 1024 * P) * 48 ^ (k + 1) := by rw [Nat.add_mul]; ac_rfl
  have h2 : (H (12 * (k + 1))) ^ b * (5 ^ b) ^ (k + 1) ≤
      (105 * T + 1024 * P) ^ b * (48 ^ b) ^ (k + 1) := by
    have := Nat.pow_le_pow_left h1 b
    rwa [Nat.mul_pow, Nat.mul_pow, Nat.pow_right_comm 5, Nat.pow_right_comm 48] at this
  have h3 : (4 ^ a) ^ (12 * k) ≤ (H (12 * (k + 1))) ^ b :=
    Nat.le_trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hks)
      (Nat.le_trans hv (Nat.pow_le_pow_left (H_mono hsm) b))
  have e : (2 ^ (24 * a) * 5 ^ b) ^ (k + 1) =
      2 ^ (24 * a) * ((4 ^ a) ^ (12 * k) * (5 ^ b) ^ (k + 1)) := by
    rw [Nat.pow_mul (4 ^ a) 12 k, four_pow_twelve,
      Nat.mul_pow (2 ^ (24 * a)) (5 ^ b) (k + 1), Nat.pow_succ (2 ^ (24 * a)) k]
    ac_rfl
  have h4 : (2 ^ (24 * a) * 5 ^ b) ^ (k + 1) ≤
      2 ^ (24 * a) * (105 * T + 1024 * P) ^ b * (48 ^ b) ^ (k + 1) := by
    rw [e, Nat.mul_assoc (2 ^ (24 * a))]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ h3) h2)
  exact Nat.not_lt_of_ge h4 (hL (k + 1) hkL)

/-- Three terminal-census pairs per twenty-two positions suffice for Problem 1 under the width-8
`48 / 5` strip bound, improving `1 / 7` and `14 / 99`. -/
theorem three_in_twenty_two (h : PairDensity 3 22) : Rule30Prize.Problem1 :=
  problem1_of_eight_cell_pairs (by decide) h

/-- The width-8 12-step ratio `48 / 5` is strictly smaller than the width-7 ratio `21 / 2`. -/
theorem rate_eight_lt_seven_richness : 48 * 2 < 21 * 5 := by decide

set_option exponentiation.threshold 512 in
/-- The width-8 growth rate satisfies `log₂(48 / 5) / 12 < 3 / 11`. -/
theorem rate_lt_3_11 : 48 ^ 11 < 2 ^ 36 * 5 ^ 11 := by decide

end Ruliology.CellularAutomata.Rule30LeftRichnessEight
