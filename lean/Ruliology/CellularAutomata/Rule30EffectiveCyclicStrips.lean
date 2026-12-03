module

public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30WhiteSpacing

/-!
# Effective cyclic-strip barrier for the single-seed left edge

A quantitative obstruction showing that no Rule 30 spacetime history periodic in
both space and time can match the single-seed left-edge row on an explicit finite
interval past an explicit age.

In moving left-edge coordinates `edge t i = cell t (i - t)`, any Rule 30 history
satisfies `x (t + 1) i = rule (x t (i - 2)) (x t (i - 1)) (x t i)` (`Law`).
Whenever two histories agree on an interval at time `a + 1` and share a white/black
pair at sites `J` and `J + 2` at time `a`, left permutivity restores their agreement
two sites farther west (`restore`). Iterating this step along `k` separated settled
white/black left diagonals defeats any `(q, P)`-doubly-periodic history `y` on
`[2k - q, rightEnd f k]` (`excludes`).

Using the effective density, spacing, and settling bounds for eventually white left
diagonals (`Rule30LeftUnbounded`, `Rule30WhiteSpacing`, `Rule30SettledBarrierEffective`),
ranking the `n`-th eventually white left diagonal `wall n` yields `wall n + 5 ≤ wall (n + 1)`
(`separated`), `wall n ≤ 2 ^ (2 * 2 ^ N)` for `n ≤ N` (`walls_before`), and simultaneous
settling by `threshold N = 1 + (2 ^ (2 * 2 ^ N) + 2) * 2 ^ (N + 1)` (`settled_by`).
Consequently, for all positive periods `q, P`, every `k`, and every age
`A ≥ k + threshold (P + k)`, no `(q, P)`-doubly-periodic Rule 30 history matches
`edge A` on `[2k - q, 2 ^ (2 * 2 ^ (P + k)) + 3]` (`no_cyclic_strip`).

This bound is uniform over all doubly-periodic backgrounds with the given periods,
including backgrounds carrying permanent moving rays of both colors. It is a partial
result; Problem 1 remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EffectiveCyclicStrips

open Rule30Jen (cell rule cell_left_edge cell_eq_false_of_lt)
open Rule30Diagonals (D)
open Rule30FrontLaw (frontBound exists_least)
open Rule30LeftReset (EvWhite whiteCount)
open Rule30LeftUnbounded (whiteCount_mono whiteCount_two_pow_lower_bound D_no_two_white D_black_after_white)
open Rule30WhiteSpacing (white_spacing whiteCount_bound)
open Rule30SettledBarrierEffective (frontBound_le_of_whiteCount_le white_from_frontBound D_settled_from_frontBound)

abbrev Field := Int → Bool
abbrev History := Nat → Field

/-- Moving-frame Rule 30 evolution law satisfied by `edge t i = cell t (i - t)`. -/
def Law (x : History) : Prop :=
  ∀ t i, x (t + 1) i = rule (x t (i - 2)) (x t (i - 1)) (x t i)

/-- Pointwise agreement of two rows on the closed integer interval `[l, r]`. -/
def Match (l r : Int) (x y : Field) : Prop :=
  ∀ i, l ≤ i → i ≤ r → x i = y i

/-- Single-seed row in moving left-edge coordinates. -/
def edge (t : Nat) (i : Int) : Bool := cell t (i - t)

/-- Left endpoint `2k - q` of the matched interval after `k` restoration steps. -/
def leftEnd (q k : Nat) : Int := 2 * (k : Int) - q

/-- Right endpoint needed to cover `k` ranked walls `f 0, …, f (k - 1)`. -/
def rightEnd (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n + 3

theorem genuine_law : Law edge := by
  intro t i
  unfold edge
  rw [cell]
  congr 1 <;> congr 1 <;> omega

theorem copy_forward (x y : History) (vx : Law x) (vy : Law y) (A n : Nat) (l r : Int)
    (initial : Match l r (x A) (y A)) : Match (l + 2 * n) r (x (A + n)) (y (A + n)) := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    intro i lo hi
    rw [Nat.add_succ, vx, vy, ih (i - 2) (by omega) (by omega), ih (i - 1) (by omega) (by omega),
      ih i (by omega) hi]

/-- One aligned white/black pair restores ancestor agreement two sites farther west. -/
theorem restore (x y : History) (vx : Law x) (vy : Law y) (a : Nat) (l r J : Int)
    (obs : Match l r (x (a + 1)) (y (a + 1))) (room : l ≤ J ∧ J + 3 ≤ r)
    (white : x a J = y a J) (bx : x a (J + 2) = true) (byy : y a (J + 2) = true) :
    Match (l - 2) J (x a) (y a) := by
  have recover (i : Int) (lo : l ≤ i + 2) (hi : i + 2 ≤ r)
      (b : x a (i + 1) = y a (i + 1)) (c : x a (i + 2) = y a (i + 2)) : x a i = y a i := by
    have step := obs (i + 2) lo hi
    rw [vx a _, vy a _] at step
    simp only [show i + 2 - 2 = i by omega, show i + 2 - 1 = i + 1 by omega, rule, b, c] at step
    exact Bool.xor_left_inj.mp step
  have neighbor : x a (J + 1) = y a (J + 1) := by
    have step := obs (J + 3) (by omega) room.2
    rw [vx a _, vy a _] at step
    simpa only [show J + 3 - 2 = J + 1 by omega, show J + 3 - 1 = J + 2 by omega, rule, bx, byy,
      Bool.true_or, Bool.xor_true, Bool.not_inj_iff] using step
  have readBack (n : Nat) (hz : l - 2 ≤ J - n) :
      x a (J - n) = y a (J - n) ∧ x a (J - n + 1) = y a (J - n + 1) := by
    induction n with
    | zero => simpa using And.intro white neighbor
    | succ n ih =>
      have ⟨b, c⟩ := ih (by omega)
      have e1 : J - (n + 1 : Nat) + 1 = J - n := by omega
      have e2 : J - (n + 1 : Nat) + 2 = J - n + 1 := by omega
      exact ⟨recover _ (by omega) (by omega) (by rwa [e1]) (by rwa [e2]), by rwa [e1]⟩
  intro i low high
  have atI : J - ((J - i).toNat : Int) = i := by omega
  simpa only [atI] using (readBack (J - i).toNat (by omega)).1

/-- A finite chain of `k` distinct settled physical walls defeats any `(q, P)`-doubly-periodic
Rule 30 history. The induction spends one wall and one elapsed tick per restoration. -/
theorem excludes (y : History) (law : Law y) (q P : Nat) (space : 0 < q) (time : 0 < P)
    (sp : ∀ a i, y a (i + q) = y a i) (tm : ∀ a i, y (a + P) i = y a i) (f : Nat → Nat)
    (k A : Nat) (old : k ≤ A)
    (place : ∀ i < k, leftEnd q (i + 1) + 2 * (P - 1 : Nat) ≤ (f i : Int))
    (separated : ∀ i, i + 1 < k → f i + 3 ≤ f (i + 1))
    (stable : ∀ i < k, ∀ t ≥ A - k, D (f i) t = false ∧ D (f i + 2) t = true) :
    ¬Match (leftEnd q k) (rightEnd f k) (edge A) (y A) := by
  induction k generalizing A with
  | zero =>
    intro obs
    have at0 := obs 0 (by simp [leftEnd]) (by simp [rightEnd])
    have before := obs (-(q : Int)) (by simp [leftEnd]) (by simp [rightEnd])
    have dark : edge A (-(q : Int)) = false := by apply cell_eq_false_of_lt; omega
    have lit : edge A 0 = true := by simpa [edge] using cell_left_edge A
    have opposite := sp A (-(q : Int))
    rw [show -(q : Int) + q = 0 by omega, ← at0, ← before, dark, lit] at opposite
    contradiction
  | succ k ih =>
    intro obs
    let J := f k
    let a := A - 1
    have age : a + 1 = A := by dsimp [a]; omega
    have lower := place k (by omega)
    change Match (leftEnd q (k + 1)) (↑(f k + 3)) (edge A) (y A) at obs
    have copied := copy_forward edge y genuine_law law A (P - 1) _ _ obs
    have real (t : Nat) (ht : A - (k + 1) ≤ t) :
        edge t (J : Int) = false ∧ edge t ((J : Int) + 2) = true := by
      simpa [J, edge, D] using stable k (by omega) t ht
    have prior := real a (by dsimp [a]; omega)
    have future := real (A + (P - 1)) (by omega)
    have earlier (i : Int) : y (A + (P - 1)) i = y a i := by
      rw [show A + (P - 1) = a + P by omega, tm]
    have atWhite := copied (J : Int) (by dsimp [J]; omega) (by dsimp [J]; omega)
    have atBlack := copied ((J : Int) + 2) (by dsimp [J]; omega) (by dsimp [J]; omega)
    rw [earlier, future.1] at atWhite
    rw [earlier, future.2] at atBlack
    have restored := restore edge y genuine_law law a (leftEnd q (k + 1)) (↑(f k + 3)) J
      (by simpa only [age] using obs) (by dsimp [J]; omega)
      (prior.1.trans atWhite) prior.2 atBlack.symm
    apply ih a (by omega) (fun i hi => place i (by omega)) (fun i hi => separated i (by omega))
      (fun i hi t ht => stable i (by omega) t (by dsimp [a] at ht; omega))
    intro i low high
    apply restored i (by unfold leftEnd at *; omega)
    cases k with
    | zero => dsimp [rightEnd] at high; dsimp [J]; omega
    | succ k =>
      have rel := separated k (by omega)
      dsimp [rightEnd] at high; dsimp [J]; omega

/-- Upper bound `2 ^ (2 * 2 ^ n)` on the index of the `n`-th eventually white left diagonal. -/
def reach (n : Nat) : Nat := 2 ^ (2 * 2 ^ n)

theorem exists_rank (n : Nat) :
    ∃ j, n + 1 ≤ whiteCount j ∧ ∀ i < j, ¬n + 1 ≤ whiteCount i :=
  exists_least ⟨reach n, whiteCount_two_pow_lower_bound n⟩

/-- The `n`-th eventually white left diagonal (`0`-indexed: `wall 0 = 2`). -/
noncomputable def wall (n : Nat) : Nat := Classical.choose (exists_rank n)

private theorem first (n : Nat) :
    n + 1 ≤ whiteCount (wall n) ∧ ∀ i < wall n, ¬n + 1 ≤ whiteCount i :=
  Classical.choose_spec (exists_rank n)

theorem exact_rank (n : Nat) : EvWhite (D (wall n)) ∧ whiteCount (wall n) = n + 1 := by
  have h := first n
  generalize e : wall n = j at *
  cases j with
  | zero => simp [whiteCount] at h
  | succ j =>
    have prev := h.2 j (by omega)
    by_cases white : EvWhite (D (j + 1))
    · have hi := h.1
      rw [whiteCount, ite_eq_left white] at hi
      exact ⟨white, by rw [whiteCount, ite_eq_left white]; omega⟩
    · have hi := h.1
      rw [whiteCount, ite_eq_right white] at hi
      omega

/-- Consecutive eventually white left diagonals are separated by at least five indices. -/
theorem separated (n : Nat) : wall n + 5 ≤ wall (n + 1) := by
  have a := exact_rank n
  have b := exact_rank (n + 1)
  apply white_spacing a.1 b.1
  apply Classical.byContradiction
  intro h
  have order := whiteCount_mono (by omega : wall (n + 1) ≤ wall n)
  omega

/-- Every ranked wall up to `N` lies at or before `reach N`. -/
theorem walls_before (n N : Nat) (hn : n ≤ N) : wall n ≤ reach N := by
  apply Classical.byContradiction
  intro after
  have missed := (first n).2 (reach N) (by omega)
  have present := whiteCount_two_pow_lower_bound N
  change N + 1 ≤ whiteCount (reach N) at present
  omega

/-- Explicit settling age for all ranked walls `wall 0, …, wall N` and their `+2` black partners. -/
def threshold (N : Nat) : Nat := 1 + (reach N + 2) * 2 ^ (N + 1)

/-- Past `threshold N`, every ranked wall `wall n` (`n ≤ N`) is permanently white
and `wall n + 2` is permanently black. -/
theorem settled_by (n N : Nat) (hn : n ≤ N) (t : Nat) (old : threshold N ≤ t) :
    D (wall n) t = false ∧ D (wall n + 2) t = true := by
  have rank := exact_rank n
  have notNext : ¬EvWhite (D (wall n + 1)) := fun w => D_no_two_white _ ⟨rank.1, w⟩
  have countNext : whiteCount (wall n + 1) = n + 1 := by
    rw [whiteCount, ite_eq_right notNext, rank.2]
  have bound (j : Nat) (hj : j ≤ wall n + 2) : frontBound j ≤ 1 + j * 2 ^ (N + 1) := by
    apply frontBound_le_of_whiteCount_le
    intro i hi
    have a := whiteCount_mono (by omega : i ≤ wall n + 1); omega
  have far := walls_before n N hn
  have ready (j : Nat) (hj : j ≤ wall n + 2) : frontBound j ≤ t := by
    have s := bound j hj
    have z := Nat.mul_le_mul_right (2 ^ (N + 1)) (by omega : j ≤ reach N + 2)
    unfold threshold at old; omega
  exact ⟨white_from_frontBound rank.1 _ (ready _ (by omega)),
    D_settled_from_frontBound (D_black_after_white rank.1) _ (ready _ (by omega))⟩

/-- Quantitative obstruction uniform over all `(q, P)`-doubly-periodic Rule 30 histories,
including backgrounds with permanent moving rays of both colors. At age `A`, matching the
stated finite interval of the single-seed left-edge row is impossible. -/
theorem no_cyclic_strip (q P k A : Nat) (qp : 0 < q) (pp : 0 < P)
    (old : k + threshold (P + k) ≤ A) (y : History) (law : Law y)
    (sp : ∀ t i, y t (i + q) = y t i) (tm : ∀ t i, y (t + P) i = y t i) :
    ¬Match (leftEnd q k) (reach (P + k) + 3) (edge A) (y A) := by
  let f := fun i => wall (P + i)
  have loc (i : Nat) (_ : i < k) : leftEnd q (i + 1) + 2 * (P - 1 : Nat) ≤ (f i : Int) := by
    have size := whiteCount_bound (wall (P + i))
    rw [(exact_rank (P + i)).2] at size
    dsimp [leftEnd, f]; omega
  have sep (i : Nat) (_ : i + 1 < k) : f i + 3 ≤ f (i + 1) := by
    have d := separated (P + i); dsimp [f]; rw [← Nat.add_assoc]; omega
  have mature (i : Nat) (h : i < k) (t : Nat) (ht : t ≥ A - k) :
      D (f i) t = false ∧ D (f i + 2) t = true :=
    settled_by (P + i) (P + k) (by omega) t (by omega)
  apply fun obs => excludes y law q P qp pp sp tm f k A (by omega) loc sep mature ?_
  intro i lo hi
  apply obs i lo
  cases k with
  | zero => simp [rightEnd] at hi; omega
  | succ k =>
    have endBound := walls_before (P + k) (P + (k + 1)) (by omega)
    dsimp [rightEnd, f] at hi; omega

end Ruliology.CellularAutomata.Rule30EffectiveCyclicStrips
