module

public import Ruliology.CellularAutomata.Rule30TwoColumnEntropy

/-!
# Shared width-8 eastern-strip Rule 30 butterfly operator and subset soundness

Provides the table-free 256-bit reversible Rule 30 butterfly operator (`dilate128`, `runSwaps`,
`step00`, `step01`, `step11`) for seven-cell tail subsets encoded by `code7` / `nextCode7`,
the shared binary-tree getters `fg1` through `fg12` over `Rule30LeftRichnessStripCert.S1`..`S12`,
the kernel-checked singleton transition theorem `step_single_ok`, and the bitwise monotonicity
and strip-evolution soundness lemmas reused by `Rule30Certificates.TwoColumnEntropyEight`,
`Rule30TwoColumnEntropyEight`, `Rule30Certificates.LeftRichnessEight`, and
`Rule30LeftRichnessEight`.
-/

set_option Elab.async false

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.StripButterfly

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30LeftRichness Rule30LeftRichnessStripCert
open Rule30TwoColumnEntropy

/-! ### Shared Bitmasks and Butterfly Constants -/

def all128 : Nat := 0xffffffffffffffffffffffffffffffff
def lo64 : Nat := 0xffffffffffffffff
def even128 : Nat := 0x55555555555555555555555555555555
def odd128 : Nat := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
def mask16 : Nat := 0xffff
def d64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
def d32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
def d16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
def d8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
def d4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def d2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
def d1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
def keep0 : Nat := 0x303030303030303030303030303030303030303030303030303030303030303
def loSw0 : Nat := 0x5454545454545454545454545454545454545454545454545454545454545454
def hiSw0 : Nat := 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8
def keep1 : Nat := 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f
def loSw1 : Nat := 0x3330333033303330333033303330333033303330333033303330333033303330
def hiSw1 : Nat := 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
def keep2 : Nat := 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff
def loSw2 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f00
def hiSw2 : Nat := 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000f0f0f000
def keep3 : Nat := 0xffff000000000000ffff000000000000ffff000000000000ffff
def loSw3 : Nat := 0xff00ff00ff000000ff00ff00ff000000ff00ff00ff000000ff00ff00ff0000
def hiSw3 : Nat := 0xff00ff00ff000000ff00ff00ff000000ff00ff00ff000000ff00ff00ff000000
def keep4 : Nat := 0xffffffff000000000000000000000000ffffffff
def loSw4 : Nat := 0xffff0000ffff0000ffff000000000000ffff0000ffff0000ffff00000000
def hiSw4 : Nat := 0xffff0000ffff0000ffff000000000000ffff0000ffff0000ffff000000000000
def keep5 : Nat := 0xffffffffffffffff
def loSw5 : Nat := 0xffffffff00000000ffffffff00000000ffffffff0000000000000000
def hiSw5 : Nat := 0xffffffff00000000ffffffff00000000ffffffff000000000000000000000000

/-! ### Seven-Cell Tail Encoding and Butterfly Operator -/

/-- Pack seven Boolean tail bits `f 0 .. f 6` into a 7-bit natural number. -/
def code7 (f : Nat → Bool) : Nat :=
  (if f 0 then 1 else 0) + (if f 1 then 2 else 0) + (if f 2 then 4 else 0) +
  (if f 3 then 8 else 0) + (if f 4 then 16 else 0) + (if f 5 then 32 else 0) +
  (if f 6 then 64 else 0)

/-- One Rule 30 step on a 7-bit tail state `s` with left boundary `c0` and right bit `ext`. -/
def nextCode7 (c0 : Bool) (s : Nat) (ext : Bool) : Nat :=
  code7 fun j =>
    if j = 0 then rule c0 (s.testBit 0) (s.testBit 1)
    else if j = 1 then rule (s.testBit 0) (s.testBit 1) (s.testBit 2)
    else if j = 2 then rule (s.testBit 1) (s.testBit 2) (s.testBit 3)
    else if j = 3 then rule (s.testBit 2) (s.testBit 3) (s.testBit 4)
    else if j = 4 then rule (s.testBit 3) (s.testBit 4) (s.testBit 5)
    else if j = 5 then rule (s.testBit 4) (s.testBit 5) (s.testBit 6)
    else rule (s.testBit 5) (s.testBit 6) ext

/-- Spread bits `0 .. 127` into the even bit positions `0, 2, ..., 254`. -/
noncomputable def dilate128 (x : Nat) : Nat :=
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 64)) d64
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 32)) d32
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 16)) d16
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 8)) d8
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 4)) d4
  let x := Nat.land (Nat.lor x (Nat.shiftLeft x 2)) d2
  Nat.land (Nat.lor x (Nat.shiftLeft x 1)) d1

/-- Reversible 256-bit butterfly applying Rule 30 transitions across a dilated tail mask. -/
noncomputable def runSwaps (v : Nat) : Nat :=
  let v := Nat.lor (Nat.lor (Nat.land v keep0) (Nat.shiftLeft (Nat.land v loSw0) 1)) (Nat.shiftRight (Nat.land v hiSw0) 1)
  let v := Nat.lor (Nat.lor (Nat.land v keep1) (Nat.shiftLeft (Nat.land v loSw1) 2)) (Nat.shiftRight (Nat.land v hiSw1) 2)
  let v := Nat.lor (Nat.lor (Nat.land v keep2) (Nat.shiftLeft (Nat.land v loSw2) 4)) (Nat.shiftRight (Nat.land v hiSw2) 4)
  let v := Nat.lor (Nat.lor (Nat.land v keep3) (Nat.shiftLeft (Nat.land v loSw3) 8)) (Nat.shiftRight (Nat.land v hiSw3) 8)
  let v := Nat.lor (Nat.lor (Nat.land v keep4) (Nat.shiftLeft (Nat.land v loSw4) 16)) (Nat.shiftRight (Nat.land v hiSw4) 16)
  let v := Nat.lor (Nat.lor (Nat.land v keep5) (Nat.shiftLeft (Nat.land v loSw5) 32)) (Nat.shiftRight (Nat.land v hiSw5) 32)
  let lo := Nat.land v all128
  let u := Nat.lor lo (Nat.shiftRight v 128)
  Nat.lor lo (Nat.lor (Nat.shiftLeft (Nat.land u lo64) 64) (Nat.shiftRight u 64))

/-- Successor 128-bit tail mask under center-OR symbol `(0, 0)`. -/
noncomputable def step00 (mq : Nat) : Nat := runSwaps (dilate128 (Nat.land mq even128))
/-- Successor 128-bit tail mask under center-OR symbol `(0, 1)`. -/
noncomputable def step01 (mq : Nat) : Nat := runSwaps (dilate128 (Nat.land mq odd128))
/-- Successor 128-bit tail mask under center-OR symbol `(1, 1)`. -/
noncomputable def step11 (mq : Nat) : Nat := runSwaps (Nat.shiftLeft (dilate128 mq) 1)

/-! ### Shared Binary-Tree Getters (`fg1`–`fg12`) -/

noncomputable def fg1 (t : S1) (i : Nat) : Nat := Bool.rec t.b t.a (Nat.beq (Nat.land i 1) 0)
noncomputable def fg2 (t : S2) (i : Nat) : Nat := Bool.rec (fg1 t.b i) (fg1 t.a i) (Nat.beq (Nat.land i 2) 0)
noncomputable def fg3 (t : S3) (i : Nat) : Nat := Bool.rec (fg2 t.b i) (fg2 t.a i) (Nat.beq (Nat.land i 4) 0)
noncomputable def fg4 (t : S4) (i : Nat) : Nat := Bool.rec (fg3 t.b i) (fg3 t.a i) (Nat.beq (Nat.land i 8) 0)
noncomputable def fg5 (t : S5) (i : Nat) : Nat := Bool.rec (fg4 t.b i) (fg4 t.a i) (Nat.beq (Nat.land i 16) 0)
noncomputable def fg6 (t : S6) (i : Nat) : Nat := Bool.rec (fg5 t.b i) (fg5 t.a i) (Nat.beq (Nat.land i 32) 0)
noncomputable def fg7 (t : S7) (i : Nat) : Nat := Bool.rec (fg6 t.b i) (fg6 t.a i) (Nat.beq (Nat.land i 64) 0)
noncomputable def fg8 (t : S8) (i : Nat) : Nat := Bool.rec (fg7 t.b i) (fg7 t.a i) (Nat.beq (Nat.land i 128) 0)
noncomputable def fg9 (t : S9) (i : Nat) : Nat := Bool.rec (fg8 t.b i) (fg8 t.a i) (Nat.beq (Nat.land i 256) 0)
noncomputable def fg10 (t : S10) (i : Nat) : Nat := Bool.rec (fg9 t.b i) (fg9 t.a i) (Nat.beq (Nat.land i 512) 0)
noncomputable def fg11 (t : S11) (i : Nat) : Nat := Bool.rec (fg10 t.b i) (fg10 t.a i) (Nat.beq (Nat.land i 1024) 0)
noncomputable def fg12 (t : S12) (i : Nat) : Nat := Bool.rec (fg11 t.b i) (fg11 t.a i) (Nat.beq (Nat.land i 2048) 0)

/-! ### Singleton Transition Check -/

/-- Check `step00`, `step01`, and `step11` against `nextCode7` on singleton mask `1 <<< s`. -/
noncomputable def chkSingleAt (s : Nat) : Bool :=
  let bit := Nat.shiftLeft 1 s
  let ok00 := Bool.rec true
    (Bool.and ((step00 bit).testBit (nextCode7 false s false))
              ((step00 bit).testBit (nextCode7 false s true)))
    (Bool.not (s.testBit 0))
  let ok01 := Bool.rec true
    (Bool.and ((step01 bit).testBit (nextCode7 false s false))
              ((step01 bit).testBit (nextCode7 false s true)))
    (s.testBit 0)
  let ok11 := Bool.and ((step11 bit).testBit (nextCode7 true s false))
                       ((step11 bit).testBit (nextCode7 true s true))
  Bool.and ok00 (Bool.and ok01 ok11)

/-- All 128 singleton 7-bit tail states pass the butterfly transition check. -/
theorem step_single_ok : allPow2 chkSingleAt 7 0 = true := by decide +kernel

/-! ### Tail Encoding and Bitwise Monotonicity Soundness -/

theorem ite_bool_le (b : Bool) (k : Nat) : (if b then k else 0) ≤ k := by
  cases b <;> simp

theorem ite_eq_toNat_mul (b : Bool) (k : Nat) :
    (if b then k else 0) = b.toNat * k := by
  cases b <;> simp

theorem testBit_toNat_add_mul (b : Bool) (m : Nat) : ∀ k : Nat,
    (b.toNat + 2 * m).testBit k = match k with | 0 => b | k + 1 => m.testBit k
  | 0 => by cases b <;> simp [Nat.testBit_zero] <;> omega
  | k + 1 => by
    rw [Nat.testBit_succ]
    have hdiv : (b.toNat + 2 * m) / 2 = m := by cases b <;> simp [Bool.toNat] <;> omega
    rw [hdiv]

theorem code7_lt (f : Nat → Bool) : code7 f < 128 := by
  unfold code7
  have h0 := ite_bool_le (f 0) 1
  have h1 := ite_bool_le (f 1) 2
  have h2 := ite_bool_le (f 2) 4
  have h3 := ite_bool_le (f 3) 8
  have h4 := ite_bool_le (f 4) 16
  have h5 := ite_bool_le (f 5) 32
  have h6 := ite_bool_le (f 6) 64
  omega

theorem code7_testBit (f : Nat → Bool) (j : Nat) (hj : j < 7) :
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

theorem code7_congr {f g : Nat → Bool} (h : ∀ j, j < 7 → f j = g j) :
    code7 f = code7 g := by
  unfold code7
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide)]

/-- Seven-cell eastern tail state `evol x t 1 .. evol x t 7` packed by `code7`. -/
def rStrip7 (x : Int → Bool) (t : Nat) : Nat :=
  code7 (fun j => evol x t ((j : Int) + 1))

/-- One Rule 30 tick advances `rStrip7` according to `nextCode7`. -/
theorem rStrip7_succ (x : Int → Bool) (t : Nat) :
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

/-- Bitwise inclusion on natural numbers viewed as sets of bit positions. -/
def Submask (a b : Nat) : Prop :=
  ∀ k : Nat, a.testBit k = true → b.testBit k = true

theorem submask_land {a b : Nat} (m : Nat) (h : Submask a b) :
    Submask (Nat.land a m) (Nat.land b m) := by
  intro k hk
  rw [testBit_land', Bool.and_eq_true] at hk ⊢
  exact ⟨h k hk.1, hk.2⟩

theorem submask_lor {a1 a2 b1 b2 : Nat} (h1 : Submask a1 b1) (h2 : Submask a2 b2) :
    Submask (Nat.lor a1 a2) (Nat.lor b1 b2) := by
  intro k hk
  rw [testBit_lor', Bool.or_eq_true] at hk ⊢
  exact hk.elim (fun h => Or.inl (h1 k h)) (fun h => Or.inr (h2 k h))

theorem submask_shl {a b : Nat} (n : Nat) (h : Submask a b) :
    Submask (Nat.shiftLeft a n) (Nat.shiftLeft b n) := by
  intro k hk
  rw [testBit_shl', Bool.and_eq_true] at hk ⊢
  exact ⟨hk.1, h (k - n) hk.2⟩

theorem submask_shr {a b : Nat} (n : Nat) (h : Submask a b) :
    Submask (Nat.shiftRight a n) (Nat.shiftRight b n) := by
  intro k hk
  rw [testBit_shr'] at hk ⊢
  exact h (n + k) hk

theorem submask_single {m s : Nat} (hms : m.testBit s = true) :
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

theorem dilate128_mono {a b : Nat} (h : Submask a b) :
    Submask (dilate128 a) (dilate128 b) := by
  unfold dilate128
  have h1 := submask_land d64 (submask_lor h (submask_shl 64 h))
  have h2 := submask_land d32 (submask_lor h1 (submask_shl 32 h1))
  have h3 := submask_land d16 (submask_lor h2 (submask_shl 16 h2))
  have h4 := submask_land d8 (submask_lor h3 (submask_shl 8 h3))
  have h5 := submask_land d4 (submask_lor h4 (submask_shl 4 h4))
  have h6 := submask_land d2 (submask_lor h5 (submask_shl 2 h5))
  exact submask_land d1 (submask_lor h6 (submask_shl 1 h6))

theorem swapStage_mono {a b : Nat} (k l r : Nat) (sh : Nat) (h : Submask a b) :
    Submask
      (Nat.lor (Nat.lor (Nat.land a k) (Nat.shiftLeft (Nat.land a l) sh))
               (Nat.shiftRight (Nat.land a r) sh))
      (Nat.lor (Nat.lor (Nat.land b k) (Nat.shiftLeft (Nat.land b l) sh))
               (Nat.shiftRight (Nat.land b r) sh)) :=
  submask_lor (submask_lor (submask_land k h) (submask_shl sh (submask_land l h)))
              (submask_shr sh (submask_land r h))

theorem runSwaps_mono {a b : Nat} (h : Submask a b) :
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

/-- Soundness of `step00` for any subset mask containing `s` with `s.testBit 0 = false`. -/
theorem step00_sound {m s : Nat} (hs : s < 128) (hms : m.testBit s = true)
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

/-- Soundness of `step01` for any subset mask containing `s` with `s.testBit 0 = true`. -/
theorem step01_sound {m s : Nat} (hs : s < 128) (hms : m.testBit s = true)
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

/-- Soundness of `step11` for any subset mask containing `s`. -/
theorem step11_sound {m s : Nat} (hs : s < 128) (hms : m.testBit s = true) (ext : Bool) :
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

end Ruliology.CellularAutomata.Rule30Certificates.StripButterfly
