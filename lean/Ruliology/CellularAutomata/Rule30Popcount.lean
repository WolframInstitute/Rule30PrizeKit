module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Binary popcount

The number of `1` bits of a natural number, with its two defining equations. It is kept in a
module of its own so that modules which only need the count can import it without the rest of
`Rule30ZeroCoastBridge`, which re-exports these names.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Popcount

/-- `popcountAux fuel n` counts the `1` bits of `n`, given `fuel ≥ n`. -/
def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else n % 2 + popcountAux fuel (n / 2)

/-- The number of `1` bits of `n`. -/
def popcount (n : Nat) : Nat :=
  popcountAux n n

private theorem popcountAux_extra (n fuel1 fuel2 : Nat) (h1 : n ≤ fuel1) (h2 : n ≤ fuel2) :
    popcountAux fuel1 n = popcountAux fuel2 n := by
  induction fuel1 generalizing n fuel2 with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    cases fuel2 <;> rfl
  | succ f1 ih =>
    cases fuel2 with
    | zero =>
      have hn : n = 0 := by omega
      subst hn; rfl
    | succ f2 =>
      simp only [popcountAux]
      by_cases hn : n = 0
      · simp [hn]
      · simp only [hn, ↓reduceIte]
        have hd1 : n / 2 ≤ f1 := by omega
        have hd2 : n / 2 ≤ f2 := by omega
        rw [ih (n / 2) f2 hd1 hd2]

theorem popcount_zero : popcount 0 = 0 := rfl

theorem popcount_step {n : Nat} (hn : n ≠ 0) :
    popcount n = n % 2 + popcount (n / 2) := by
  unfold popcount
  obtain ⟨f, hf⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  have hstep : popcountAux (f + 1) n = n % 2 + popcountAux f (n / 2) := by
    simp [popcountAux, hn]
  have heq1 : popcountAux n n = popcountAux (f + 1) n := by rw [hf]
  have heq2 : popcountAux f (n / 2) = popcountAux (n / 2) (n / 2) :=
    popcountAux_extra (n / 2) f (n / 2) (by omega) (Nat.le_refl _)
  rw [heq1, hstep, heq2]

end Ruliology.CellularAutomata.Rule30Popcount
