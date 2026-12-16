module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30, driver `0001`: the defect of `n` prepended ether blocks

Read the cells right of the center as a natural number, the cell next to the center as bit `0`.
One step with center cell `c ∈ {0, 1}` is `E c r = (r <<< 1) ^^^ c ^^^ (r ||| (r >>> 1))`, and one
period of the driver `0001` is `F r = E 1 (E 0 (E 0 (E 0 r)))`. Prepending the seven cells
`0 0 1 0 0 0 0` (read from the center outward) is `phi r = 4 + 128 r`, and `iterPhi n` prepends `n`
such blocks. The defect of `n` blocks is `D n r = F (iterPhi n r) ^^^ iterPhi n (F r)`: how far one
period after prepending differs from prepending after one period.

* `iterated_defect`: for every `n` and every `r`, `D (n + 1) r = 128 ^ n * D1 (r % 64)`. The defect
  of any number of blocks is the defect of one block, carried `7` cells outward per further block,
  and it depends only on the six lowest bits of `r`.
* `commute`: for every `r ≡ 4 (mod 16)`, `F (phi r) = phi (F r)`. A prepended block already sits on
  this class, so every block after the first passes one period without defect.
* `defect_mod64`, `D1_lt`: `D1 r = D1 (r % 64)` and `D1 r < 1024` for every `r`.
* `defect_zero`, `defect_448`: `D (n + 1) r = 0` for `r ≡ 4 (mod 16)`, and
  `D (n + 1) r = 448 * 128 ^ n` for `r ≡ 14 (mod 16)`, for every `n`.

**Method.** Bit `i` of `E c r` depends only on bits `i - 1`, `i`, `i + 1` of `r`. So bits `≥ 11` of
`F (phi r)` are bits `≥ 4` of `F r`, shifted by seven (`F_phi_tail`), and `D1 r < 2 ^ 11`; the low
eleven bits depend only on `r % 256` (`D1_mod256`). One kernel check on the `256` residues
(`table`) gives both the dependence on `r % 64` and the commutation on the class `4 (mod 16)`. With
`phi x ^^^ phi y = 128 * (x ^^^ y)` (`phi_xor`) and `iterPhi (n + 1) r ≡ 4 (mod 16)`, induction on
`n` gives `D (n + 2) r = 128 * D (n + 1) r`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EtherBlockDefect

/-- One step of the right half next to a center cell `c ∈ {0, 1}`; bit `0` is the cell next to
the center. -/
def E (c r : Nat) : Nat := (r <<< 1) ^^^ c ^^^ (r ||| (r >>> 1))

/-- One period of the driver `0001`. -/
def F (r : Nat) : Nat := E 1 (E 0 (E 0 (E 0 r)))

/-- Prepend one ether block `0 0 1 0 0 0 0`. -/
def phi (r : Nat) : Nat := 128 * r + 4

/-- Prepend `n` ether blocks. -/
def iterPhi : Nat → Nat → Nat
  | 0, r => r
  | n + 1, r => phi (iterPhi n r)

/-- The defect of `n` prepended blocks over one period. -/
def D (n r : Nat) : Nat := F (iterPhi n r) ^^^ iterPhi n (F r)

/-- The defect of one prepended block. -/
def D1 (r : Nat) : Nat := F (phi r) ^^^ phi (F r)

theorem phi_bit (r i : Nat) :
    (phi r).testBit i = if i < 7 then (4 : Nat).testBit i else r.testBit (i - 7) := by
  have h := Nat.testBit_two_pow_mul_add r (i := 7) (b := 4) (by decide) i
  have e : phi r = 2 ^ 7 * r + 4 := by simp [phi]
  rw [e, h]

theorem E_low {x y : Nat} (c m : Nat) (h : ∀ i, i < m + 1 → x.testBit i = y.testBit i) :
    ∀ i, i < m → (E c x).testBit i = (E c y).testBit i := by
  intro i hi
  simp only [E, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  rw [h i (by omega), h (1 + i) (by omega)]
  by_cases h1 : i ≥ 1
  · rw [h (i - 1) (by omega)]
  · simp [h1]

theorem F_low {x y : Nat} (m : Nat) (h : ∀ i, i < m + 4 → x.testBit i = y.testBit i) :
    ∀ i, i < m → (F x).testBit i = (F y).testBit i := by
  unfold F
  apply E_low 1 m
  apply E_low 0 (m + 1)
  apply E_low 0 (m + 2)
  apply E_low 0 (m + 3)
  intro i hi
  exact h i (by omega)

theorem cbit (c i : Nat) (hc : c < 2) (hi : 1 ≤ i) : c.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  have hp : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have : (2 : Nat) ^ 1 = 2 := by decide
  omega

theorem E_tail {x y : Nat} (c k : Nat) (hc : c < 2)
    (h : ∀ i, k ≤ i → x.testBit (i + 7) = y.testBit i) :
    ∀ i, k + 1 ≤ i → (E c x).testBit (i + 7) = (E c y).testBit i := by
  intro i hi
  have hi1 : 1 ≤ i := by omega
  simp only [E, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  rw [cbit c (i + 7) hc (by omega), cbit c i hc hi1]
  have ha : i + 7 - 1 = (i - 1) + 7 := by omega
  have hb : 1 + (i + 7) = (1 + i) + 7 := by omega
  rw [ha, hb, h (i - 1) (by omega), h i (by omega), h (1 + i) (by omega)]
  have d1 : decide (i + 7 ≥ 1) = true := by simp
  have d2 : decide (i ≥ 1) = true := by simp; omega
  simp only [d1, d2]

theorem F_phi_tail (r i : Nat) (hi : 4 ≤ i) : (F (phi r)).testBit (i + 7) = (F r).testBit i := by
  have h : ∀ j : Nat, 0 ≤ j → (phi r).testBit (j + 7) = r.testBit j := by
    intro j _
    rw [phi_bit]
    simp [show ¬ j + 7 < 7 by omega]
  unfold F
  exact E_tail 1 3 (by decide)
    (E_tail 0 2 (by decide) (E_tail 0 1 (by decide) (E_tail 0 0 (by decide) h))) i hi

theorem D1_high (r i : Nat) (hi : 11 ≤ i) : (D1 r).testBit i = false := by
  have hh := F_phi_tail r (i - 7) (by omega)
  rw [show i - 7 + 7 = i by omega] at hh
  simp only [D1, Nat.testBit_xor, phi_bit, show ¬ i < 7 by omega, ↓reduceIte, hh]
  cases (F r).testBit (i - 7) <;> rfl

theorem low_mod256 (r : Nat) : ∀ i, i < 8 → r.testBit i = (r % 256).testBit i := by
  intro i hi
  have e : (256 : Nat) = 2 ^ 8 := by decide
  rw [e, Nat.testBit_mod_two_pow]
  simp [hi]

theorem D1_mod256 (r : Nat) : D1 r = D1 (r % 256) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 11
  · have hphi : ∀ j, j < 11 + 4 → (phi r).testBit j = (phi (r % 256)).testBit j := by
      intro j hj
      simp only [phi_bit]
      split
      · rfl
      · exact low_mod256 r (j - 7) (by omega)
    have hf := F_low 11 hphi i hi
    have hF : ∀ j, j < 4 → (F r).testBit j = (F (r % 256)).testBit j :=
      F_low 4 (fun j hj => low_mod256 r j (by omega))
    have hp : (phi (F r)).testBit i = (phi (F (r % 256))).testBit i := by
      simp only [phi_bit]
      split
      · rfl
      · exact hF (i - 7) (by omega)
    simp only [D1, Nat.testBit_xor, hf, hp]
  · rw [D1_high r i (by omega), D1_high (r % 256) i (by omega)]

/-- The one kernel check: on the `256` residues, the defect depends only on the residue modulo
`64`, vanishes on the class `4 (mod 16)`, and stays below `1024`. -/
theorem table : ∀ i, i < 256 →
    D1 i = D1 (i % 64) ∧ (i % 16 = 4 → D1 i = 0) ∧ D1 i < 1024 := by
  decide +kernel

theorem defect_mod64 (r : Nat) : D1 r = D1 (r % 64) := by
  have h := (table (r % 256) (Nat.mod_lt _ (by decide))).1
  rw [show r % 256 % 64 = r % 64 by omega] at h
  exact (D1_mod256 r).trans h

theorem D1_lt (r : Nat) : D1 r < 1024 := by
  rw [D1_mod256 r]
  exact (table (r % 256) (Nat.mod_lt _ (by decide))).2.2

theorem commute (r : Nat) (hr : r % 16 = 4) : F (phi r) = phi (F r) := by
  have h := (table (r % 256) (Nat.mod_lt _ (by decide))).2.1 (by omega)
  have hz : D1 r = 0 := (D1_mod256 r).trans h
  apply Nat.eq_of_testBit_eq
  intro i
  have hb := congrArg (fun a : Nat => a.testBit i) hz
  simp only [D1, Nat.testBit_xor, Nat.zero_testBit] at hb
  cases hx : (F (phi r)).testBit i <;> cases hy : (phi (F r)).testBit i <;> simp_all

theorem phi_xor (x y : Nat) : phi x ^^^ phi y = 128 * (x ^^^ y) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e : (128 : Nat) = 2 ^ 7 := by decide
  rw [e, Nat.testBit_two_pow_mul, Nat.testBit_xor, phi_bit, phi_bit, Nat.testBit_xor]
  by_cases hi : i < 7
  · simp [hi, show ¬ 7 ≤ i by omega]
  · simp [hi, show 7 ≤ i by omega]

theorem iter_mod16 (n r : Nat) : iterPhi (n + 1) r % 16 = 4 := by
  simp only [iterPhi, phi]
  omega

theorem D_succ (n r : Nat) : D (n + 2) r = 128 * D (n + 1) r := by
  show F (phi (iterPhi (n + 1) r)) ^^^ phi (iterPhi (n + 1) (F r)) = _
  rw [commute _ (iter_mod16 n r), phi_xor]
  rfl

/-- Prepending `n + 1` blocks gives the one-block defect, carried `7 n` cells outward. -/
theorem iterated_defect (n r : Nat) : D (n + 1) r = 128 ^ n * D1 (r % 64) := by
  induction n with
  | zero =>
    show F (phi r) ^^^ phi (F r) = _
    rw [Nat.pow_zero, Nat.one_mul]
    exact defect_mod64 r
  | succ n ih =>
    rw [D_succ n r, ih, Nat.pow_succ]
    rw [Nat.mul_comm (128 ^ n) 128, Nat.mul_assoc]

theorem defect_zero (n r : Nat) (hr : r % 16 = 4) : D (n + 1) r = 0 := by
  rw [iterated_defect, (table (r % 64) (by omega)).2.1 (by omega), Nat.mul_zero]

theorem low448 : ∀ i, i < 64 → i % 16 = 14 → D1 i = 448 := by
  decide +kernel

theorem defect_448 (n r : Nat) (hr : r % 16 = 14) : D (n + 1) r = 448 * 128 ^ n := by
  rw [iterated_defect, low448 (r % 64) (by omega) (by omega), Nat.mul_comm]

end Rule30EtherBlockDefect
end Ruliology.CellularAutomata
