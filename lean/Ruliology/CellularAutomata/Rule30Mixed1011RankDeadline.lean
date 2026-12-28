module
public import Ruliology.CellularAutomata.Rule30StripCertificates
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30RankDeadline
open Rule30Jen Rule30MaskedJen

/-- Absolute time by which k allowed drops of a natural rank are exhausted. -/
def bound (p : Nat) : Nat → Nat → Nat
  | 0, a => 2*(a+p)
  | k+1, a => bound p k (2*(a+p)-1)

theorem large (p k a : Nat) : 2*(a+p) ≤ bound p k a := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [bound]; have := ih (2*(a+p)-1); omega

/-- A finite window cannot sustain a periodic center if the masked neighbor
also repeats after p ticks whenever a nonincreasing natural rank has not fallen.
Only comparisons at distance p are needed for the output. -/
theorem deadline {p a k : Nat} (hp : 0 < p) (r : Nat → Nat)
    (start : r a ≤ k)
    (down : ∀ x y, a ≤ x → x ≤ y → y < bound p k a → r y ≤ r x)
    (center : ∀ x, a ≤ x → x+p ≤ bound p k a → cell x 0 = cell (x+p) 0)
    (mask : ∀ x, a ≤ x → x+p < bound p k a → r x = r (x+p) →
       orCol 0 x = orCol 0 (x+p)) : False := by
  have descent (x : Nat) (hx : a ≤ x) (hl : 2*(x+p) ≤ bound p k a) :
      r (2*(x+p)-1) < r x := by
    apply Classical.byContradiction
    intro hn
    apply window_jen (t₁ := x) (t₂ := x+p) (by omega)
    · intro s hs
      rw [show x+p+s = x+s+p by omega]
      exact center _ (by omega) (by omega)
    · intro s hs
      rw [show x+p+s = x+s+p by omega]
      apply mask _ (by omega) (by omega)
      have h1 := down x (x+s) hx (by omega) (by omega)
      have h2 := down (x+s) (x+s+p) (by omega) (by omega) (by omega)
      have h3 := down (x+s+p) (2*(x+p)-1) (by omega) (by omega) (by omega)
      omega
  clear mask center down
  induction k generalizing a with
  | zero =>
    have := descent a (by omega) (large p 0 a)
    omega
  | succ k ih =>
    have h := descent a (by omega) (large p (k+1) a)
    refine ih (a := 2*(a+p)-1) (by omega) ?_
    intro x hx hl
    exact descent x (by omega) hl

end Ruliology.CellularAutomata.Rule30RankDeadline
