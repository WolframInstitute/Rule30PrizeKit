module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30: two merger identities of the zero-wall west step

Write the zero-wall west step of Rule 30 on a row read as a natural number (lowest bit next to the
wall) as `F y = (y >>> 1) ^^^ (y ||| (y <<< 1))`, and `F4 = F ∘ F ∘ F ∘ F`.

* `F_merge`: `F (16 k + 12) = F (16 k + 11)` for every `k`. Two rows that differ only in their low
  four bits, `1100` and `1011` read from the wall, have the same successor, whatever their upper
  part.
* `F4_merge`: `F4 (128 k + 42) = F4 (128 k + 50)` for every `k`: a merger after four steps.
* `two_blocks_iff`: `w % 8 = 2 ∧ F4 w % 8 = 2 ↔ w % 128 = 42 ∨ w % 128 = 50`.

**Method.** `F` changes bit `i` only through bits `i - 1`, `i`, `i + 1` (`testBit_F`), so equal
residues modulo `2 ^ (n + 1)` stay equal modulo `2 ^ n` (`F_mod`), and equal upper parts stay
equal (`F_high`). The low parts are a finite check by `decide`.

These are one-step and four-step mergers of short prefixes for every upper part, next to the
two-step seven-cell merger of `Rule30PrefixMerger`.
-/
set_option linter.unusedSimpArgs false

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30MergeIdentity

def F (y : Nat) : Nat := (y >>> 1) ^^^ (y ||| (y <<< 1))

theorem bits16 (k r j : Nat) (hr : r < 16) :
    Nat.testBit (16 * k + r) j = if j < 4 then Nat.testBit r j else Nat.testBit k (j - 4) := by
  have h := Nat.testBit_two_pow_mul_add k (i := 4) (b := r) (by simpa using hr) j
  simpa using h

theorem tb11_0 : Nat.testBit 11 0 = true := by decide
theorem tb11_1 : Nat.testBit 11 1 = true := by decide
theorem tb11_2 : Nat.testBit 11 2 = false := by decide
theorem tb11_3 : Nat.testBit 11 3 = true := by decide
theorem tb12_0 : Nat.testBit 12 0 = false := by decide
theorem tb12_1 : Nat.testBit 12 1 = false := by decide
theorem tb12_2 : Nat.testBit 12 2 = true := by decide
theorem tb12_3 : Nat.testBit 12 3 = true := by decide

theorem F_merge (k : Nat) : F (16 * k + 12) = F (16 * k + 11) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [F, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    bits16 k 12 _ (by decide), bits16 k 11 _ (by decide)]
  rcases i with _ | _ | _ | _ | _ | i
  · simp [tb11_0, tb11_1, tb12_0, tb12_1]
  · simp [tb11_1, tb11_2, tb11_0, tb12_1, tb12_2, tb12_0]
  · simp [tb11_2, tb11_3, tb11_1, tb12_2, tb12_3, tb12_1]
  · simp [tb11_3, tb11_2, tb12_3, tb12_2]
  · simp [tb11_3, tb12_3]
  · have h1 : ¬ (1 + (i + 5) < 4) := by omega
    have h2 : ¬ (i + 5 < 4) := by omega
    have h3 : ¬ (i + 5 - 1 < 4) := by omega
    have h4 : ¬ (i + 4 < 4) := by omega
    simp [h1, h2, h3, h4]



theorem testBit_F (y i : Nat) :
    Nat.testBit (F y) i =
      (Nat.testBit y (1 + i) ^^ (Nat.testBit y i || (decide (i ≥ 1) && Nat.testBit y (i - 1)))) := by
  simp [F]

/-- Alt bit yerelligi: F y'nin ilk n biti, y'nin ilk n+1 bitine baglidir. -/
theorem F_mod (y y' n : Nat) (h : y % 2 ^ (n + 1) = y' % 2 ^ (n + 1)) :
    F y % 2 ^ n = F y' % 2 ^ n := by
  have hb : ∀ j, j < n + 1 → Nat.testBit y j = Nat.testBit y' j := by
    intro j hj
    have := congrArg (fun x => Nat.testBit x j) h
    simpa [Nat.testBit_mod_two_pow, hj] using this
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · simp only [hi, decide_true, Bool.true_and, testBit_F]
    rw [hb (1 + i) (by omega), hb i (by omega)]
    by_cases h1 : i ≥ 1
    · rw [hb (i - 1) (by omega)]
    · simp [h1]
  · simp [hi]

/-- Ust bit yerelligi. -/
theorem F_high (y y' a : Nat) (h : ∀ j, a ≤ j → Nat.testBit y j = Nat.testBit y' j) :
    ∀ j, a + 1 ≤ j → Nat.testBit (F y) j = Nat.testBit (F y') j := by
  intro j hj
  rw [testBit_F, testBit_F, h (1 + j) (by omega), h j (by omega)]
  have h1 : j ≥ 1 := by omega
  rw [h (j - 1) (by omega)]

def F4 (y : Nat) : Nat := F (F (F (F y)))

theorem F4_mod (y y' n : Nat) (h : y % 2 ^ (n + 4) = y' % 2 ^ (n + 4)) :
    F4 y % 2 ^ n = F4 y' % 2 ^ n := by
  unfold F4
  apply F_mod; apply F_mod; apply F_mod; apply F_mod
  simpa [Nat.add_assoc] using h

theorem F4_high (y y' a : Nat) (h : ∀ j, a ≤ j → Nat.testBit y j = Nat.testBit y' j) :
    ∀ j, a + 4 ≤ j → Nat.testBit (F4 y) j = Nat.testBit (F4 y') j := by
  intro j hj
  unfold F4
  apply F_high _ _ (a + 3) _ j (by omega)
  apply F_high _ _ (a + 2)
  apply F_high _ _ (a + 1)
  apply F_high _ _ a h

theorem bits128 (k r j : Nat) (hr : r < 128) :
    Nat.testBit (128 * k + r) j = if j < 7 then Nat.testBit r j else Nat.testBit k (j - 7) := by
  have h := Nat.testBit_two_pow_mul_add k (i := 7) (b := r) (by simpa using hr) j
  simpa using h

/-- Sonlu kisim: 2^13 modulunda 64 durum. -/
theorem low_check : ∀ m, m < 64 → F4 (128 * m + 42) % 512 = F4 (128 * m + 50) % 512 := by
  decide

theorem F4_merge (k : Nat) : F4 (128 * k + 42) = F4 (128 * k + 50) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 9
  · -- alt 9 bit: y mod 2^13 = 128 (k mod 64) + r
    have e1 : (128 * k + 42) % 2 ^ (9 + 4) = (128 * (k % 64) + 42) % 2 ^ (9 + 4) := by omega
    have e2 : (128 * k + 50) % 2 ^ (9 + 4) = (128 * (k % 64) + 50) % 2 ^ (9 + 4) := by omega
    have m1 := F4_mod _ _ 9 e1
    have m2 := F4_mod _ _ 9 e2
    have c := low_check (k % 64) (Nat.mod_lt _ (by decide))
    have : F4 (128 * k + 42) % 2 ^ 9 = F4 (128 * k + 50) % 2 ^ 9 := by
      rw [m1, m2]; simpa using c
    have t : Nat.testBit (F4 (128 * k + 42) % 2 ^ 9) j = Nat.testBit (F4 (128 * k + 50) % 2 ^ 9) j := by
      rw [this]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at t
    simpa [hj] using t
  · -- ust bitler: 42 ve 50 bit 5 ve ustunde ayni
    have hh : ∀ i, 5 ≤ i → Nat.testBit (128 * k + 42) i = Nat.testBit (128 * k + 50) i := by
      intro i hi
      rw [bits128 k 42 i (by decide), bits128 k 50 i (by decide)]
      by_cases h7 : i < 7
      · have : i = 5 ∨ i = 6 := by omega
        rcases this with rfl | rfl <;> simp [h7] <;> decide
      · simp [h7]
    exact F4_high _ _ 5 hh j (by omega)

/-- 0001 iki blok kosulu: w = 2 (mod 8) ve F^4 w = 2 (mod 8) <=> w mod 128 = 42 veya 50. -/
theorem two_blocks_iff (w : Nat) :
    (w % 8 = 2 ∧ F4 w % 8 = 2) ↔ (w % 128 = 42 ∨ w % 128 = 50) := by
  have key : F4 w % 2 ^ 3 = F4 (w % 128) % 2 ^ 3 := by
    apply F4_mod; omega
  have fin : ∀ r, r < 128 → ((r % 8 = 2 ∧ F4 r % 8 = 2) ↔ (r = 42 ∨ r = 50)) := by decide
  have hr := fin (w % 128) (Nat.mod_lt _ (by decide))
  have h8 : w % 8 = (w % 128) % 8 := by omega
  rw [show (8:Nat) = 2 ^ 3 by rfl] at hr ⊢
  rw [h8, key]
  exact hr

end Rule30MergeIdentity
end Ruliology.CellularAutomata
