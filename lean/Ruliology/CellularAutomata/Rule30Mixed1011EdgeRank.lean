module
public import Ruliology.CellularAutomata.Rule30FiniteStrips
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EdgeRank
open Rule30Realization Rule30FiniteMaskedJen Rule30FiniteConfigs

/-- Absolute time by which k allowed drops of a natural rank are exhausted. -/
def bound (R p : Nat) : Nat → Nat → Nat
  | 0, a => (2*(a+p)+R)
  | k+1, a => bound R p k ((2*(a+p)+R)-1)

theorem large (R p k a : Nat) : (2*(a+p)+R) ≤ bound R p k a := by
  induction k generalizing a with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [bound]; have := ih ((2*(a+p)+R)-1); omega

/-- A finite window cannot sustain a periodic center if the masked neighbor
also repeats after p ticks whenever a nonincreasing natural rank has not fallen.
Only comparisons at distance p are needed for the output. -/
theorem deadline {p a k R : Nat} {X : Int → Bool} {J lo : Int}
    (hlo : X lo = true) (hz : ∀ j, j < lo → X j = false)
    (hr : R = (J-lo).toNat) (edge : lo ≤ J + (a: Int) + (p:Int)) (hp : 0 < p) (r : Nat → Nat)
    (start : r a ≤ k)
    (down : ∀ x y, a ≤ x → x ≤ y → y < bound R p k a → r y ≤ r x)
    (center : ∀ x, a ≤ x → x+p ≤ bound R p k a → evol X x J = evol X (x+p) J)
    (mask : ∀ x, a ≤ x → x+p < bound R p k a → r x = r (x+p) →
       orCol X J x = orCol X J (x+p)) : False := by
  have descent (x : Nat) (hx : a ≤ x) (hl : (2*(x+p)+R) ≤ bound R p k a) :
      r ((2*(x+p)+R)-1) < r x := by
    apply Classical.byContradiction
    intro hn
    let m := (J - lo + ((x+p:Nat):Int)).toNat
    have ml : m ≤ x+p+R := by unfold m;omega
    apply window_jen_col hlo hz (i:=J) (t₁ := x) (t₂ := x+p) m (by omega) (by unfold m;omega)
    · intro s hs
      rw [show x+p+s = x+s+p by omega]
      exact center _ (by omega) (by omega)
    · intro s hs
      rw [show x+p+s = x+s+p by omega]
      apply mask _ (by omega) (by omega)
      have h1 := down x (x+s) hx (by omega) (by omega)
      have h2 := down (x+s) (x+s+p) (by omega) (by omega) (by omega)
      have h3 := down (x+s+p) ((2*(x+p)+R)-1) (by omega) (by omega) (by omega)
      omega
  clear mask center down
  induction k generalizing a with
  | zero =>
    have := descent a (by omega) (large R p 0 a)
    omega
  | succ k ih =>
    have h := descent a (by omega) (large R p (k+1) a)
    refine ih (a := (2*(a+p)+R)-1) (by omega) ?_ ?_
    · omega
    intro x hx hl
    exact descent x (by omega) hl

end Ruliology.CellularAutomata.Rule30EdgeRank
