module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30, driver `0001`: a constant defect when one ether block is prepended

Read the cells right of the center as a natural number, the cell next to the center as bit `0`.
One step with center cell `c ∈ {0, 1}` is `E c r = (r <<< 1) ^^^ c ^^^ (r ||| (r >>> 1))`, and one
period of the driver `0001` is `F r = E 1 (E 0 (E 0 (E 0 r)))`. Prepending the seven cells
`0 0 1 0 0 0 0` (read from the center outward) is `Φ r = 4 + 128 r`.

* `defect448`: for every `r ≡ 14 (mod 16)`, `F (Φ r) = 68 + 128 (F r ^^^ 3)`. Equivalently
  `F (Φ r) ^^^ Φ (F r) = 448 = 2^6 + 2^7 + 2^8`: one period after one block is prepended, the result
  differs from prepending the block to the period's result by the same three cells, whatever the
  upper bits of `r`.

**Method.** Bit `i` of `E c r` depends only on bits `i - 1`, `i`, `i + 1` of `r` (`testBit_E`). So
equal residues modulo `2 ^ (n + 1)` stay equal modulo `2 ^ n` (`E_mod`), and a shift by seven
cells is carried one cell further per step (`E_shift`). After four steps the bits from `11` on are
the shifted bits of `F r`; the eleven lower bits depend only on `r % 256`, which takes sixteen values
on the class, and are checked by `decide` (`low_check`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EtherDefect448

/-- One step of the right half next to a center cell `c ∈ {0, 1}`; bit `0` is the cell next to
the center. -/
def E (c r : Nat) : Nat := (r <<< 1) ^^^ c ^^^ (r ||| (r >>> 1))

/-- One period of the driver `0001`. -/
def F (r : Nat) : Nat := E 1 (E 0 (E 0 (E 0 r)))

theorem testBit_E (c r i : Nat) :
    Nat.testBit (E c r) i =
      ((decide (i ≥ 1) && Nat.testBit r (i - 1)) ^^ Nat.testBit c i ^^
        (Nat.testBit r i || Nat.testBit r (1 + i))) := by
  simp [E, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]

theorem testBit_small (c j : Nat) (hc : c < 2) (hj : 1 ≤ j) : Nat.testBit c j = false := by
  apply Nat.testBit_lt_two_pow
  have h2 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  have : (2 : Nat) ^ 1 = 2 := by decide
  omega

theorem testBit_of_mod_eq {x y n j : Nat} (h : x % 2 ^ n = y % 2 ^ n) (hj : j < n) :
    Nat.testBit x j = Nat.testBit y j := by
  have := congrArg (fun z => Nat.testBit z j) h
  simp only [Nat.testBit_mod_two_pow] at this
  simpa [hj] using this

/-- Low-bit locality: the first `n` bits of `E c r` depend on the first `n + 1` bits of `r`. -/
theorem E_mod (c y y' n : Nat) (h : y % 2 ^ (n + 1) = y' % 2 ^ (n + 1)) :
    E c y % 2 ^ n = E c y' % 2 ^ n := by
  have hb : ∀ j, j < n + 1 → Nat.testBit y j = Nat.testBit y' j := by
    intro j hj
    have := congrArg (fun x => Nat.testBit x j) h
    simpa [Nat.testBit_mod_two_pow, hj] using this
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · simp only [hi, decide_true, Bool.true_and, testBit_E]
    rw [hb (1 + i) (by omega), hb i (by omega)]
    by_cases h1 : i ≥ 1
    · rw [hb (i - 1) (by omega)]
    · simp [h1]
  · simp [hi]

theorem F_mod (y y' n : Nat) (h : y % 2 ^ (n + 4) = y' % 2 ^ (n + 4)) :
    F y % 2 ^ n = F y' % 2 ^ n := by
  unfold F
  apply E_mod; apply E_mod; apply E_mod; apply E_mod
  simpa [Nat.add_assoc] using h

/-- A shift by seven cells is carried one cell further per step, for any center cells. -/
theorem E_shift (c c' x y a : Nat) (hc : c < 2) (hc' : c' < 2) (ha : 7 ≤ a)
    (h : ∀ j, a ≤ j → Nat.testBit x j = Nat.testBit y (j - 7)) :
    ∀ j, a + 1 ≤ j → Nat.testBit (E c x) j = Nat.testBit (E c' y) (j - 7) := by
  intro j hj
  rw [testBit_E, testBit_E, testBit_small c j hc (by omega), testBit_small c' (j - 7) hc' (by omega),
    h (j - 1) (by omega), h j (by omega), h (1 + j) (by omega)]
  have e1 : j - 1 - 7 = j - 7 - 1 := by omega
  have e2 : 1 + j - 7 = 1 + (j - 7) := by omega
  have d1 : decide (j ≥ 1) = true := by simp; omega
  have d2 : decide (j - 7 ≥ 1) = true := by simp; omega
  rw [e1, e2, d1, d2]

theorem F_shift (x y : Nat) (h : ∀ j, 7 ≤ j → Nat.testBit x j = Nat.testBit y (j - 7)) :
    ∀ j, 11 ≤ j → Nat.testBit (F x) j = Nat.testBit (F y) (j - 7) := by
  intro j hj
  unfold F
  apply E_shift 1 1 _ _ 10 (by decide) (by decide) (by decide) _ j hj
  apply E_shift 0 0 _ _ 9 (by decide) (by decide) (by decide)
  apply E_shift 0 0 _ _ 8 (by decide) (by decide) (by decide)
  apply E_shift 0 0 _ _ 7 (by decide) (by decide) (by decide) h

theorem bits128 (k r j : Nat) (hr : r < 128) :
    Nat.testBit (r + 128 * k) j = if j < 7 then Nat.testBit r j else Nat.testBit k (j - 7) := by
  have h := Nat.testBit_two_pow_mul_add k (i := 7) (b := r) (by simpa using hr) j
  have e : r + 128 * k = 2 ^ 7 * k + r := by omega
  rw [e]
  simpa using h

/-- The eleven low bits, on the sixteen residues of the class modulo `256`. -/
theorem low_check : ∀ m, m < 16 →
    F (4 + 128 * (16 * m + 14)) % 2 ^ 11 = (68 + 128 * (F (16 * m + 14) ^^^ 3)) % 2 ^ 11 := by
  decide

theorem defect448 (k : Nat) :
    F (4 + 128 * (16 * k + 14)) = 68 + 128 * (F (16 * k + 14) ^^^ 3) := by
  let r := 16 * k + 14
  let r' := 16 * (k % 16) + 14
  have hm : k % 16 < 16 := Nat.mod_lt _ (by decide)
  -- the low residues agree
  have hx : (4 + 128 * r) % 2 ^ (11 + 4) = (4 + 128 * r') % 2 ^ (11 + 4) := by
    show (4 + 128 * (16 * k + 14)) % 32768 = (4 + 128 * (16 * (k % 16) + 14)) % 32768
    omega
  have hr : r % 2 ^ (4 + 4) = r' % 2 ^ (4 + 4) := by
    show (16 * k + 14) % 256 = (16 * (k % 16) + 14) % 256
    omega
  have lowL := F_mod _ _ 11 hx
  have lowF := F_mod _ _ 4 hr
  have lc := low_check (k % 16) hm
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : 11 ≤ j
  · -- high bits: both sides are the shifted bits of `F r`
    have hs := F_shift (4 + 128 * r) r (by
      intro i hi
      rw [bits128 r 4 i (by decide)]
      simp [show ¬ i < 7 by omega]) j hj
    rw [hs, bits128 (F r ^^^ 3) 68 j (by decide)]
    simp only [show ¬ j < 7 by omega, ite_false, Nat.testBit_xor]
    have h3 : Nat.testBit 3 (j - 7) = false := by
      apply Nat.testBit_lt_two_pow
      have h2 : 2 ^ 4 ≤ 2 ^ (j - 7) := Nat.pow_le_pow_right (by decide) (by omega)
      have : (2 : Nat) ^ 4 = 16 := by decide
      omega
    simp [h3]
  · have hj' : j < 11 := by omega
    -- left side, through `r'`
    have eL : Nat.testBit (F (4 + 128 * r)) j = Nat.testBit (F (4 + 128 * r')) j :=
      testBit_of_mod_eq lowL hj'
    -- right side, through `r'`
    have eR : Nat.testBit (68 + 128 * (F r ^^^ 3)) j =
        Nat.testBit (68 + 128 * (F r' ^^^ 3)) j := by
      rw [bits128 _ 68 j (by decide), bits128 _ 68 j (by decide)]
      by_cases h7 : j < 7
      · simp [h7]
      · simp only [h7, ite_false, Nat.testBit_xor]
        rw [testBit_of_mod_eq lowF (by omega : j - 7 < 4)]
    have eC : Nat.testBit (F (4 + 128 * r')) j = Nat.testBit (68 + 128 * (F r' ^^^ 3)) j :=
      testBit_of_mod_eq lc hj'
    show Nat.testBit (F (4 + 128 * r)) j = Nat.testBit (68 + 128 * (F r ^^^ 3)) j
    rw [eL, eC, ← eR]

end Rule30EtherDefect448
end Ruliology.CellularAutomata
