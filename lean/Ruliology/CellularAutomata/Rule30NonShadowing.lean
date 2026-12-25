module

public import Ruliology.CellularAutomata.Rule30TwoColumnNotRegular

/-!
# Rule 30 does not have the shadowing property

`Pseudo M y`: the configurations `y 0, y 1, …` obey rule 30 at every step on the cells `|p| ≤ M`;
the other cells of each `y (t + 1)` are arbitrary. For the metric `d(x, y) = 2^(-m)` of the line,
`m` the least `|p|` with `x p ≠ y p`, this says `d(F (y t), y (t + 1)) < 2^(-M)` for every
`t ≥ 0`, where `F` is one step of rule 30: `y` is a `2^(-M)`-pseudo-orbit.

`HasShadowing`: for every radius `R` there is a precision `M` such that every `y` with `Pseudo M y`
is followed by an orbit on the cells `|p| ≤ R` at all times `t ≥ 0`. This is the shadowing
(pseudo-orbit tracing) property, `∀ ε > 0, ∃ δ > 0`, with `ε = 2^(-R)` and `δ = 2^(-M)`;
`hasMetricShadowing_iff` is the same with `ε = 1 / n` and `δ = 1 / m`.

* `not_hasShadowing`, `not_hasMetricShadowing`: rule 30 does not have the shadowing property.
* `pseudo_not_traced`: for every `M` some `y` with `Pseudo M y` shows, within finitely many
  steps, a history of columns `0` and `1` that no orbit shows. `fatal_jump`: this `y` is an orbit
  for `S` steps and another orbit from then on, and the two agree on `|p| ≤ M` at the jump. Since
  `splice` has one jump of error `< 2^(-M)` and zero error at all other steps and fails within
  finitely many steps, `fatal_jump` already refutes finite-time, one-jump, s-limit, and summable
  shadowing; limit, eventual, and average shadowing are not refuted by a single splice.
* `traced_iff_width`: for every `c` and `d`, the pseudo-orbits of some precision are all followed
  on the columns `c, …, c + d - 1` exactly when `d ≤ 1`. One column is followed at every precision
  (`column_traced`, by `Rule30Realization.column_realizable_unique`); two adjacent columns at none
  (`pseudo_not_traced_at`). So radius `1` in `HasShadowing` is the least that can fail.
* `not_hasTwoSidedShadowing`: the same for pseudo-orbits and orbits indexed by all of `Int`.
* `run_steer`, `twoCol_nfa_states_linear_ge`, `cols_nfa_states_linear_ge`: any nondeterministic
  automaton that is correct on all two-column histories (or all `d`-column histories, `d ≥ 2`) of
  length at most `n` has at least `n / 11 + 1` states.
* `nfa_states_unbounded`, `cols_nfa_states_unbounded`: for every `k` there is a length `n` such
  that no nondeterministic automaton with `k` states is correct on all histories of length at most
  `n`, for two columns and for `d ≥ 2` columns (`nfa_states_unbounded_of_separated`). Hence no
  nondeterministic automaton recognizes these languages (`twoCol_not_nfa`, `cols_not_nfa`).

For a surjective cellular automaton with the shadowing property the column subshifts are sofic
(Kůrka 1997; Jalonen and Kari, AUTOMATA 2018, Proposition 5), so `not_hasShadowing` also follows
from `Rule30TwoColumnNotRegular.twoCol_not_regular` and that theorem. The theorem is not
formalized or used here; no compactness or surjectivity is used.

The shadowing proof. `Rule30TwoColumnNotRegular.separated` gives for every `T` a configuration
`x T` whose columns `0` and `1` show `wall T ++ u T`, and a bound `B T` such that no configuration
shows `wall T' ++ u T` for `T' ≥ B T`. The cells `|p| ≤ M` of `x T` at time `T` take finitely many
values, so one value occurs for infinitely many `T` (`infinite_pigeonhole`): for some `T` and some
`S ≥ B T`. Follow `x S` for `S` steps and then `x T` from its time `T` (`splice`). The jump is
exact on `|p| ≤ M`, and columns `0` and `1` show `wall S ++ u T`. For two-sided time the past of
`y 0` is filled in by preimages on the window, which exist because rule 30 is permutive in its
left cell.

The linear automaton bound does not use `Rule30TwoColumnNotRegular.lock_lags` or the subset
construction. Left-permutivity of the triangular right-half update (`Rule30ControlledResponse`)
steers any right half to any `M`-cell prefix in `M` steps (`run_steer`). From the checkerboard
`kb`, steering after a black wall of length `9 * M` to the `M + 1` targets `0^r 1 0^(M - 1 - r)`
(`r < M`) and `0^M` (`r = M`), followed by `M` steps of white driver, gives an `(M + 1)`-element
fooling set of word length `11 * M`: `Rule30FiniteBlackRuns.black_shield` forces `2 * M` cells of
`kb` at time `9 * M`, `run_prefix` forces the steered `M`-cell prefix at time `10 * M`, and the
white driver reads `0^r 1^(M - r)` in column `1`. Lifting to `d ≥ 2` columns projects the NFA
transitions onto the first two columns without changing the state count.

Not proved: any explicit bound on `n` in `pseudo_not_traced`; limit, eventual, or average
shadowing; anything about the center column of the single cell.

Contributed by Oncu Kayalar with Antigravity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30NonShadowing

open Rule30Realization (evol column_realizable_unique)
open Rule30ControlledResponse (State prepend diagonal step run run_shift diagonal_prepend iterate
  zero_driver_head rightPart)
open Rule30CheckerboardLock (cb cb_fixed)
open Rule30TwoColumnNotRegular

/-! ### Pseudo-orbits and shadowing -/

/-- `y` obeys rule 30 at every step on the cells `|p| ≤ M`; the other cells are arbitrary. For
the metric `d(x, y) = 2^(-m)`, `m` the least `|p|` with `x p ≠ y p`, this is
`d(F (y t), y (t + 1)) < 2^(-M)` for every `t`. -/
def Pseudo (M : Nat) (y : Nat → Int → Bool) : Prop :=
  ∀ (t : Nat) (p : Int), p.natAbs ≤ M → y (t + 1) p = evol (y t) 1 p

/-- An orbit obeys rule 30 everywhere. -/
theorem pseudo_evol (M : Nat) (x : Int → Bool) : Pseudo M (evol x) := fun t p _ => by
  rw [evol_add' x t 1]

/-- The shadowing property: for every radius `R` there is a precision `M` such that every `y`
with `Pseudo M y` agrees with some orbit on the cells `|p| ≤ R` at all times. -/
def HasShadowing : Prop :=
  ∀ R : Nat, ∃ M : Nat, ∀ y : Nat → Int → Bool, Pseudo M y →
    ∃ x : Int → Bool, ∀ (t : Nat) (p : Int), p.natAbs ≤ R → evol x t p = y t p

/-- One column is always followed: any sequence of rows, with no condition, agrees with some
orbit on column `c`. -/
theorem column_traced (c : Int) (y : Nat → Int → Bool) :
    ∃ x : Int → Bool, ∀ t, evol x t c = y t c := by
  obtain ⟨x, -, hx, -⟩ := column_realizable_unique (fun _ => false) (fun t => y t c)
  refine ⟨shift (-c) x, fun t => ?_⟩
  rw [evol_shift, show c + -c = 0 by omega]
  exact hx t

/-! ### Windows as numbers -/

private def code : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, f => 2 * code k f + (f k).toNat

private theorem code_lt : ∀ (k : Nat) (f : Nat → Bool), code k f < 2 ^ k
  | 0, _ => by simp [code]
  | k + 1, f => by
    have := code_lt k f
    have hb : (f k).toNat ≤ 1 := Bool.toNat_le _
    simp only [code, Nat.pow_succ]
    omega

private theorem code_inj : ∀ (k : Nat) (f g : Nat → Bool), code k f = code k g →
    ∀ j, j < k → f j = g j
  | 0, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, f, g, h, j, hj => by
    simp only [code] at h
    have hf : (f k).toNat ≤ 1 := Bool.toNat_le _
    have hg : (g k).toNat ≤ 1 := Bool.toNat_le _
    by_cases e : j = k
    · subst e
      have h' : (f j).toNat = (g j).toNat := by omega
      revert h'
      cases f j <;> cases g j <;> simp
    · exact code_inj k f g (by omega) j (by omega)

/-! ### One jump -/

/-- Follow the orbit of `a` for `S` steps, then the orbit of `b` from its time `T`. -/
def splice (a b : Int → Bool) (S T : Nat) (t : Nat) : Int → Bool :=
  if t < S then evol a t else evol b (T + (t - S))

private theorem splice_lt {a b : Int → Bool} {S T t : Nat} (h : t < S) :
    splice a b S T t = evol a t := by
  unfold splice; exact ite_eq_left h

private theorem splice_add (a b : Int → Bool) (S T s : Nat) :
    splice a b S T (S + s) = evol b (T + s) := by
  unfold splice
  rw [ite_eq_right (by omega), show S + s - S = s by omega]

/-- If the two orbits agree on `|p| ≤ M` at the jump, `splice` obeys rule 30 on `|p| ≤ M`. Away
from the jump it obeys rule 30 everywhere. -/
theorem splice_pseudo {a b : Int → Bool} {S T M : Nat}
    (h : ∀ p : Int, p.natAbs ≤ M → evol a S p = evol b T p) : Pseudo M (splice a b S T) := by
  intro t p hp
  by_cases h1 : t < S
  · rw [splice_lt h1, evol_add' a t 1]
    by_cases h2 : t + 1 < S
    · rw [splice_lt h2]
    · obtain rfl : S = t + 1 := by omega
      have := splice_add a b (t + 1) T 0
      rw [Nat.add_zero] at this
      rw [this, h p hp, Nat.add_zero]
  · obtain ⟨s, rfl⟩ : ∃ s, t = S + s := ⟨t - S, by omega⟩
    rw [splice_add, Nat.add_assoc, splice_add, evol_add' b (T + s) 1, Nat.add_assoc]

/-- For every `M` there are two orbits of rule 30, equal on the cells `|p| ≤ M` at the times `S`
and `T`, such that following the first for `S` steps and then the second from its time `T` gives,
within `n` steps, a history of the columns `0` and `1` that no orbit has. -/
theorem fatal_jump (M : Nat) : ∃ (a b : Int → Bool) (S T n : Nat),
    (∀ p : Int, p.natAbs ≤ M → evol a S p = evol b T p) ∧
    ¬ ∃ x : Int → Bool, ∀ t, t < n →
      evol x t 0 = splice a b S T t 0 ∧ evol x t 1 = splice a b S T t 1 := by
  have h : ∀ T : Nat, ∃ z : List (Bool × Bool) × Nat × (Int → Bool),
      (∀ (t : Nat) (h : t < (wall T ++ z.1).length),
        (wall T ++ z.1)[t] = (evol z.2.2 t 0, evol z.2.2 t 1)) ∧
      ∀ T', z.2.1 ≤ T' → ¬ TwoCol (wall T' ++ z.1) := fun T => by
    obtain ⟨u, B, ⟨x, hx⟩, hB⟩ := separated T
    exact ⟨(u, B, x), hx, hB⟩
  obtain ⟨Z, hZ⟩ := Classical.axiomOfChoice h
  obtain ⟨v, hv⟩ := infinite_pigeonhole (2 ^ (2 * M + 1))
    (fun T => code (2 * M + 1) fun j => evol (Z T).2.2 T ((j : Int) - M)) (fun T => code_lt _ _)
  obtain ⟨T, -, hT⟩ := hv 0
  obtain ⟨S, hS, hSv⟩ := hv (Z T).2.1
  have hlen : ∀ T' : Nat, (wall T' ++ (Z T).1).length = T' + (Z T).1.length := fun T' => by
    simp [wall]
  refine ⟨(Z S).2.2, (Z T).2.2, S, T, S + (Z T).1.length, fun p hp => ?_, ?_⟩
  · have := code_inj _ _ _ (hSv.trans hT.symm) (p + M).toNat (by omega)
    simpa only [show (((p + M).toNat : Nat) : Int) - M = p by omega] using this
  · rintro ⟨x, hx⟩
    refine (hZ T).2 S hS ⟨x, fun t ht => ?_⟩
    have ht' := ht
    rw [hlen] at ht'
    obtain ⟨h0, h1⟩ := hx t ht'
    rw [h0, h1]
    by_cases hlt : t < S
    · have hl : t < (wall S ++ (Z S).1).length := by simp [wall]; omega
      rw [splice_lt hlt, word_left S _ t hlt ht, ← word_left S (Z S).1 t hlt hl]
      exact (hZ S).1 t hl
    · obtain ⟨s, rfl⟩ : ∃ s, t = S + s := ⟨t - S, by omega⟩
      have hl : T + s < (wall T ++ (Z T).1).length := by rw [hlen]; omega
      rw [splice_add, ← (hZ T).1 (T + s) hl, List.getElem_append_right (by simp [wall]),
        List.getElem_append_right (by simp [wall])]
      simp [wall]

/-- For every precision `M` some `y` with `Pseudo M y` is followed by no orbit on the columns `0`
and `1`, already within `n` steps. -/
theorem pseudo_not_traced (M : Nat) : ∃ (y : Nat → Int → Bool) (n : Nat), Pseudo M y ∧
    ¬ ∃ x : Int → Bool, ∀ t, t < n → evol x t 0 = y t 0 ∧ evol x t 1 = y t 1 := by
  obtain ⟨a, b, S, T, n, hw, hno⟩ := fatal_jump M
  exact ⟨splice a b S T, n, splice_pseudo hw, hno⟩

/-- Rule 30 does not have the shadowing property. Radius `1` already fails. -/
theorem not_hasShadowing : ¬ HasShadowing := fun h => by
  obtain ⟨M, hM⟩ := h 1
  obtain ⟨y, n, hy, hno⟩ := pseudo_not_traced M
  obtain ⟨x, hx⟩ := hM y hy
  exact hno ⟨x, fun t _ => ⟨hx t 0 (by decide), hx t 1 (by decide)⟩⟩

/-! ### Any two adjacent columns -/

/-- `pseudo_not_traced` at the columns `c` and `c + 1`. -/
theorem pseudo_not_traced_at (c : Int) (M : Nat) : ∃ (y : Nat → Int → Bool) (n : Nat),
    Pseudo M y ∧
    ¬ ∃ x : Int → Bool, ∀ t, t < n → evol x t c = y t c ∧ evol x t (c + 1) = y t (c + 1) := by
  obtain ⟨y, n, hy, hno⟩ := pseudo_not_traced (M + c.natAbs)
  refine ⟨fun t => shift (-c) (y t), n, fun t p hp => ?_, ?_⟩
  · show y (t + 1) (p + -c) = evol (shift (-c) (y t)) 1 p
    rw [evol_shift]
    exact hy t (p + -c) (by omega)
  · rintro ⟨x, hx⟩
    refine hno ⟨shift c x, fun t ht => ?_⟩
    obtain ⟨h0, h1⟩ := hx t ht
    have e0 : y t (c + -c) = y t 0 := by rw [show c + -c = 0 by omega]
    have e1 : y t (c + 1 + -c) = y t 1 := by rw [show c + 1 + -c = 1 by omega]
    rw [evol_shift, evol_shift, show (0 : Int) + c = c by omega,
      show (1 : Int) + c = c + 1 by omega, h0, h1]
    exact ⟨e0, e1⟩

/-- For some precision every pseudo-orbit is followed on the `d` columns `c, …, c + d - 1` exactly
when `d ≤ 1`. -/
theorem traced_iff_width (c : Int) (d : Nat) :
    (∃ M : Nat, ∀ y : Nat → Int → Bool, Pseudo M y →
      ∃ x : Int → Bool, ∀ t j : Nat, j < d → evol x t (c + j) = y t (c + j)) ↔ d ≤ 1 := by
  constructor
  · rintro ⟨M, hM⟩
    refine Classical.byContradiction fun hd => ?_
    obtain ⟨y, n, hy, hno⟩ := pseudo_not_traced_at c M
    obtain ⟨x, hx⟩ := hM y hy
    refine hno ⟨x, fun t _ => ⟨?_, ?_⟩⟩
    · have h0 := hx t 0 (by omega)
      rw [show c + ((0 : Nat) : Int) = c by omega] at h0
      exact h0
    · exact hx t 1 (by omega)
  · intro hd
    refine ⟨0, fun y _ => ?_⟩
    obtain ⟨x, hx⟩ := column_traced c y
    refine ⟨x, fun t j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [show c + ((0 : Nat) : Int) = c by omega]
    exact hx t

/-! ### The metric form -/

/-- `d(x, y) < 1 / n` for the metric `d(x, y) = 2^(-m)`, `m` the least `|p|` with `x p ≠ y p`:
every cell `p` where `x` and `y` differ has `2^(-|p|) < 1 / n`. For `n = 0` this holds always. -/
def Within (n : Nat) (x y : Int → Bool) : Prop :=
  ∀ p : Int, x p ≠ y p → n < 2 ^ p.natAbs

/-- `d(x, y) < 2^(-R)` exactly when `x` and `y` agree on the cells `|p| ≤ R`. -/
theorem within_two_pow (R : Nat) (x y : Int → Bool) :
    Within (2 ^ R) x y ↔ ∀ p : Int, p.natAbs ≤ R → x p = y p := by
  constructor
  · intro h p hp
    refine Classical.byContradiction fun hne => ?_
    have h1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).1 (h p hne)
    omega
  · intro h p hne
    refine (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).2 ?_
    exact Classical.byContradiction fun hle => hne (h p (by omega))

theorem Within.mono {m n : Nat} {x y : Int → Bool} (h : Within n x y) (hmn : m ≤ n) :
    Within m x y := fun p hp => Nat.lt_of_le_of_lt hmn (h p hp)

/-- The shadowing property with `ε = 1 / n` and `δ = 1 / m`: for every `n` there is an `m` such
that every `y` with `d(F (y t), y (t + 1)) < 1 / m` for all `t` has an orbit with
`d(F^t x, y t) < 1 / n` for all `t`. -/
def HasMetricShadowing : Prop :=
  ∀ n : Nat, ∃ m : Nat, ∀ y : Nat → Int → Bool, (∀ t, Within m (evol (y t) 1) (y (t + 1))) →
    ∃ x : Int → Bool, ∀ t, Within n (evol x t) (y t)

theorem hasMetricShadowing_iff : HasMetricShadowing ↔ HasShadowing := by
  constructor
  · intro h R
    obtain ⟨m, hm⟩ := h (2 ^ R)
    refine ⟨m, fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := hm y fun t =>
      ((within_two_pow m _ _).2 fun p hp => (hy t p hp).symm).mono
        (Nat.le_of_lt (Nat.lt_pow_self (by omega)))
    exact ⟨x, fun t => (within_two_pow R _ _).1 (hx t)⟩
  · intro h n
    obtain ⟨M, hM⟩ := h n
    refine ⟨2 ^ M, fun y hy => ?_⟩
    obtain ⟨x, hx⟩ := hM y fun t p hp => ((within_two_pow M _ _).1 (hy t) p hp).symm
    exact ⟨x, fun t => ((within_two_pow n _ _).2 (hx t)).mono
      (Nat.le_of_lt (Nat.lt_pow_self (by omega)))⟩

/-- Rule 30 does not have the shadowing property, in the metric form. -/
theorem not_hasMetricShadowing : ¬ HasMetricShadowing := fun h =>
  not_hasShadowing (hasMetricShadowing_iff.1 h)

/-! ### Two-sided time -/

private def back (M : Nat) (z : Int → Bool) : Nat → Bool × Bool
  | 0 => (false, false)
  | k + 1 => (xor (z ((M : Int) - k)) ((back M z k).1 || (back M z k).2), (back M z k).1)

private def pre (M : Nat) (z : Int → Bool) (p : Int) : Bool := (back M z ((M : Int) - p).toNat).1

private theorem pre_spec (M : Nat) (z : Int → Bool) (p : Int) (hp : p.natAbs ≤ M) :
    evol (pre M z) 1 p = z p := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = (M : Int) - p := ⟨((M : Int) - p).toNat, by omega⟩
  have e0 : pre M z p = (back M z k).1 := by
    unfold pre; rw [← hk]; rfl
  have e1 : pre M z (p - 1) = xor (z p) ((back M z k).1 || (back M z k).2) := by
    unfold pre
    rw [show ((M : Int) - (p - 1)).toNat = k + 1 by omega]
    show xor (z ((M : Int) - k)) _ = _
    rw [show (M : Int) - k = p by omega]
  have e2 : pre M z (p + 1) = (back M z k).2 := by
    unfold pre
    cases k with
    | zero => rw [show ((M : Int) - (p + 1)).toNat = 0 by omega]; rfl
    | succ k => rw [show ((M : Int) - (p + 1)).toNat = k by omega]; rfl
  show Rule30Jen.rule (pre M z (p - 1)) (pre M z p) (pre M z (p + 1)) = z p
  rw [e0, e1, e2]
  cases z p <;> cases (back M z k).1 <;> cases (back M z k).2 <;> rfl

private def past (M : Nat) (z : Int → Bool) : Nat → Int → Bool
  | 0 => z
  | n + 1 => pre M (past M z n)

/-- The shadowing property for pseudo-orbits and orbits indexed by all of `Int`. -/
def HasTwoSidedShadowing : Prop :=
  ∀ R : Nat, ∃ M : Nat, ∀ y : Int → Int → Bool,
    (∀ t p : Int, p.natAbs ≤ M → y (t + 1) p = evol (y t) 1 p) →
    ∃ x : Int → Int → Bool, (∀ t p : Int, x (t + 1) p = evol (x t) 1 p) ∧
      ∀ t p : Int, p.natAbs ≤ R → x t p = y t p

/-- Rule 30 does not have the shadowing property for two-sided time either. -/
theorem not_hasTwoSidedShadowing : ¬ HasTwoSidedShadowing := fun h => by
  obtain ⟨M, hM⟩ := h 1
  obtain ⟨y, n, hy, hno⟩ := pseudo_not_traced M
  obtain ⟨x, hx, htr⟩ := hM (fun t => if 0 ≤ t then y t.toNat else past M (y 0) (-t).toNat)
    (fun t p hp => by
      by_cases h0 : 0 ≤ t
      · simp only [h0, show 0 ≤ t + 1 by omega, ite_true]
        rw [show (t + 1).toNat = t.toNat + 1 by omega]
        exact hy t.toNat p hp
      · obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = -t - 1 := ⟨(-t - 1).toNat, by omega⟩
        have hb : ∀ s : Int, s = -((k + 1 : Nat) : Int) + 1 →
            (if 0 ≤ s then y s.toNat else past M (y 0) (-s).toNat) = past M (y 0) k := by
          rintro s rfl
          by_cases hk0 : k = 0
          · subst hk0; rfl
          · rw [ite_eq_right (by omega), show (-(-((k + 1 : Nat) : Int) + 1)).toNat = k by omega]
        rw [hb (t + 1) (by omega)]
        simp only [h0, ite_false]
        rw [show (-t).toNat = k + 1 by omega]
        exact (pre_spec M _ p hp).symm)
  have hor : ∀ t : Nat, x t = evol (x 0) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← evol_add' (x 0) t 1, ← ih]
      funext p
      exact hx t p
  refine hno ⟨x 0, fun t _ => ?_⟩
  have g : ∀ p : Int, p.natAbs ≤ 1 → evol (x 0) t p = y t p := fun p hp => by
    rw [← hor t, htr t p hp, ite_eq_left (by omega), show ((t : Int)).toNat = t by omega]
  exact ⟨g 0 (by decide), g 1 (by decide)⟩

/-! ### Automata up to a finite length -/

/-- `q` reaches `q'` on `w` in the nondeterministic automaton with transitions `Δ`. -/
def Reach {σ α : Type} (Δ : σ → α → σ → Prop) : σ → List α → σ → Prop
  | q, [], q' => q = q'
  | q, a :: w, q' => ∃ r, Δ q a r ∧ Reach Δ r w q'

private theorem reach_append {σ α : Type} (Δ : σ → α → σ → Prop) (v : List α) (q' : σ) :
    ∀ (u : List α) (q : σ), Reach Δ q (u ++ v) q' ↔ ∃ r, Reach Δ q u r ∧ Reach Δ r v q'
  | [], q => by simp [Reach]
  | a :: u, q => by
    simp only [List.cons_append, Reach, reach_append Δ v q' u]
    constructor
    · rintro ⟨r, hr, s, hs, hv⟩; exact ⟨s, ⟨r, hr, hs⟩, hv⟩
    · rintro ⟨s, ⟨r, hr, hs⟩, hv⟩; exact ⟨r, hr, s, hs, hv⟩

private theorem nfa_lower_of_fooling {α : Type} (L : List α → Prop) (k n : Nat)
    (x y : Nat → List α)
    (hlen : ∀ i j, i ≤ k → j ≤ k → (x j ++ y i).length ≤ n)
    (hpos : ∀ i, i ≤ k → L (x i ++ y i))
    (hneg : ∀ i j, i < j → j ≤ k → ¬ L (x j ++ y i))
    (Δ : Fin k → α → Fin k → Prop) (I A : Fin k → Prop) :
    ¬ ∀ w : List α, w.length ≤ n → (L w ↔ ∃ q q', I q ∧ A q' ∧ Reach Δ q w q') := by
  intro hcor
  have hst : ∀ i : Nat, ∃ r : Nat, i ≤ k → ∃ hr : r < k,
      (∃ q, I q ∧ Reach Δ q (x i) ⟨r, hr⟩) ∧
      ∃ q', A q' ∧ Reach Δ ⟨r, hr⟩ (y i) q' := fun i => by
    by_cases hi : i ≤ k
    · obtain ⟨q, q', hq, hq', hr⟩ := (hcor _ (hlen i i hi hi)).1 (hpos i hi)
      obtain ⟨r, h1, h2⟩ := (reach_append Δ _ _ _ _).1 hr
      exact ⟨r.val, fun _ => ⟨r.isLt, ⟨q, hq, h1⟩, q', hq', h2⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hst
  have hcol : ∃ i j, i < j ∧ j ≤ k ∧ f i = f j := by
    refine Classical.byContradiction fun hne => ?_
    have hinj : ∀ i ∈ List.range (k + 1), ∀ j ∈ List.range (k + 1), f i = f j → i = j := by
      intro i hi j hj e
      have hi' := List.mem_range.1 hi
      have hj' := List.mem_range.1 hj
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd ⟨i, j, h, by omega, e⟩ hne
      · exact h
      · exact absurd ⟨j, i, h, by omega, e.symm⟩ hne
    have hle := Rule30Jen.length_le_of_subset
      (Rule30Jen.nodup_map_of_inj f List.nodup_range hinj) (l₂ := List.range k) (fun r hr => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
        exact List.mem_range.2 (hf i (by have := List.mem_range.1 hi; omega)).1)
    simp at hle
    omega
  obtain ⟨i, j, hij, hj, e⟩ := hcol
  obtain ⟨hr, -, q', hq', h2⟩ := hf i (by omega)
  obtain ⟨hr', ⟨q, hq, h1⟩, -⟩ := hf j hj
  refine hneg i j hij hj ((hcor _ (hlen i j (by omega) hj)).2 ?_)
  refine ⟨q, q', hq, hq', (reach_append Δ _ _ _ _).2 ⟨⟨f j, hr'⟩, h1, ?_⟩⟩
  have : (⟨f j, hr'⟩ : Fin k) = ⟨f i, hr⟩ := Fin.ext e.symm
  rw [this]
  exact h2

private def total (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => total F m + F m

private theorem le_total (F : Nat → Nat) (i : Nat) : ∀ m, i < m → F i ≤ total F m
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    show F i ≤ total F m + F m
    by_cases e : i = m
    · subst e; omega
    · have := le_total F i m (by omega)
      omega

/-- The finite form of `Rule30TwoColumnNotRegular.not_regular_of_separated`, for nondeterministic
automata. If every prefix `p T` has a continuation that is in `L` after it and not after `p T'`
for all large `T'`, then for every `k` there is a length `n` such that no nondeterministic
automaton with `k` states, initial states `I` and accepting states `A` is correct on all words of
length at most `n`. -/
theorem nfa_states_unbounded_of_separated {α : Type} (L : List α → Prop) (p : Nat → List α)
    (h : ∀ T, ∃ (u : List α) (B : Nat), L (p T ++ u) ∧ ∀ T', B ≤ T' → ¬ L (p T' ++ u))
    (k : Nat) : ∃ n : Nat, ∀ (Δ : Fin k → α → Fin k → Prop) (I A : Fin k → Prop),
      ¬ ∀ w : List α, w.length ≤ n → (L w ↔ ∃ q q', I q ∧ A q' ∧ Reach Δ q w q') := by
  have h' : ∀ T : Nat, ∃ z : List α × Nat, L (p T ++ z.1) ∧
      ∀ T', z.2 ≤ T' → ¬ L (p T' ++ z.1) := fun T => by
    obtain ⟨u, B, h1, h2⟩ := h T
    exact ⟨(u, B), h1, h2⟩
  obtain ⟨Z, hZ⟩ := Classical.axiomOfChoice h'
  let τ : Nat → Nat := fun i => Nat.rec 0 (fun _ t => t + 1 + (Z t).2) i
  have hτ : ∀ i, τ (i + 1) = τ i + 1 + (Z (τ i)).2 := fun _ => rfl
  have hmono : ∀ i d, τ i ≤ τ (i + d) := fun i d => by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => rw [← Nat.add_assoc, hτ]; omega
  have hsep : ∀ i j, i < j → (Z (τ i)).2 ≤ τ j := fun i j hij => by
    have h1 := hmono (i + 1) (j - (i + 1))
    rw [show i + 1 + (j - (i + 1)) = j by omega, hτ] at h1
    omega
  refine ⟨total (fun j => (p (τ j)).length) (k + 1) + total (fun i => (Z (τ i)).1.length) (k + 1),
    fun Δ I A => nfa_lower_of_fooling L k _ (fun j => p (τ j)) (fun i => (Z (τ i)).1)
      (fun i j hi hj => by
        have h1 := le_total (fun i => (Z (τ i)).1.length) i (k + 1) (by omega)
        have h2 := le_total (fun j => (p (τ j)).length) j (k + 1) (by omega)
        simp only [List.length_append]
        omega)
      (fun i _ => (hZ (τ i)).1)
      (fun i j hij _ => (hZ (τ i)).2 (τ j) (hsep i j hij)) Δ I A⟩

/-- For every `k` there is a length `n` such that no nondeterministic automaton with `k` states
is correct on all two-column histories of length at most `n`. -/
theorem nfa_states_unbounded (k : Nat) : ∃ n : Nat, ∀ (Δ : Fin k → Bool × Bool → Fin k → Prop)
    (I A : Fin k → Prop), ¬ ∀ w : List (Bool × Bool), w.length ≤ n →
      (TwoCol w ↔ ∃ q q', I q ∧ A q' ∧ Reach Δ q w q') :=
  nfa_states_unbounded_of_separated TwoCol wall separated k

/-- The same for the histories of `d ≥ 2` adjacent columns. -/
theorem cols_nfa_states_unbounded (d : Nat) (hd : 2 ≤ d) (k : Nat) : ∃ n : Nat,
    ∀ (Δ : Fin k → (Fin d → Bool) → Fin k → Prop) (I A : Fin k → Prop),
      ¬ ∀ w : List (Fin d → Bool), w.length ≤ n →
        (Cols d w ↔ ∃ q q', I q ∧ A q' ∧ Reach Δ q w q') :=
  nfa_states_unbounded_of_separated (Cols d) (colWall d) (cols_separated d hd) k

/-- No nondeterministic finite automaton recognizes the two-column language of rule 30. -/
theorem twoCol_not_nfa (k : Nat) (Δ : Fin k → Bool × Bool → Fin k → Prop) (I A : Fin k → Prop) :
    ¬ ∀ w : List (Bool × Bool), TwoCol w ↔ ∃ q q', I q ∧ A q' ∧ Reach Δ q w q' := fun h => by
  obtain ⟨n, hn⟩ := nfa_states_unbounded k
  exact hn Δ I A fun w _ => h w

/-- No nondeterministic finite automaton recognizes the language of `d ≥ 2` adjacent columns. -/
theorem cols_not_nfa (d : Nat) (hd : 2 ≤ d) (k : Nat) (Δ : Fin k → (Fin d → Bool) → Fin k → Prop)
    (I A : Fin k → Prop) :
    ¬ ∀ w : List (Fin d → Bool), Cols d w ↔ ∃ q q', I q ∧ A q' ∧ Reach Δ q w q' := fun h => by
  obtain ⟨n, hn⟩ := cols_nfa_states_unbounded d hd k
  exact hn Δ I A fun w _ => h w

/-! ### Linear finite-length NFA lower bound -/

private theorem run_diag (c : Nat → Bool) (x : State) : ∀ (t k : Nat),
    run c x t (t + k) = iterate x t k
  | 0, k => by simp [run, iterate]
  | t + 1, k => by
    rw [show t + 1 + k = (t + k) + 1 by omega]
    show diagonal (run c x t) (t + k) = diagonal (iterate x t) k
    unfold diagonal
    rw [run_diag c x t k,
      show t + k + 1 = t + (k + 1) by omega, run_diag c x t (k + 1),
      show t + k + 2 = t + (k + 2) by omega, run_diag c x t (k + 2)]

private def xorTail (u : State) : Nat → Bool
  | 0 => false
  | m + 1 => xor (xorTail u m) (iterate u m 0 || iterate u m 1)

private theorem iterate_prepend (a : Bool) (u : State) : ∀ m : Nat,
    iterate (prepend a u) m = prepend (xor a (xorTail u m)) (iterate u m)
  | 0 => by
    funext k
    cases k <;> simp [iterate, prepend, xorTail]
  | m + 1 => by
    rw [iterate, iterate_prepend a u m, diagonal_prepend]
    show prepend (xor (xor a (xorTail u m)) (iterate u m 0 || iterate u m 1))
        (diagonal (iterate u m)) =
      prepend (xor a (xor (xorTail u m) (iterate u m 0 || iterate u m 1)))
        (diagonal (iterate u m))
    rw [Bool.xor_assoc]

private def steerDriver : State → (Nat → Bool) → Nat → (Nat → Bool)
  | _, _, 0 => fun _ => false
  | x, z, m + 1 =>
    let b := xor (z m) (xor (x 0 || x 1) (xorTail (diagonal x) m))
    prepend b (steerDriver (step b x) z m)

private theorem steerDriver_spec : ∀ (m : Nat) (x : State) (z : Nat → Bool) (k : Nat),
    k < m → run (steerDriver x z m) x m k = z k
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | m + 1, x, z, k, hk => by
    let b := xor (z m) (xor (x 0 || x 1) (xorTail (diagonal x) m))
    have hsh : run (steerDriver x z (m + 1)) x (m + 1) =
        run (steerDriver (step b x) z m) (step b x) m :=
      run_shift (prepend b (steerDriver (step b x) z m)) x m
    rw [hsh]
    by_cases hlt : k < m
    · exact steerDriver_spec m (step b x) z k hlt
    · rw [show k = m by omega]
      have hd := run_diag (steerDriver (step b x) z m) (step b x) m 0
      rw [Nat.add_zero] at hd
      rw [hd]
      have hip := iterate_prepend (xor b (x 0 || x 1)) (diagonal x) m
      change iterate (prepend (xor b (x 0 || x 1)) (diagonal x)) m 0 = z m
      rw [hip]
      show xor (xor b (x 0 || x 1)) (xorTail (diagonal x) m) = z m
      dsimp only [b]
      cases z m <;> cases (x 0 || x 1) <;> cases xorTail (diagonal x) m <;> rfl

/-- Left-permutive triangular steering of the driven right half: from any initial right half `x`
and any target `z`, some driver steers `x` into a state matching `z` on positions `0, …, M - 1`
after `M` steps. -/
theorem run_steer (x : State) (z : Nat → Bool) (M : Nat) :
    ∃ c : Nat → Bool, ∀ k, k < M → run c x M k = z k :=
  ⟨steerDriver x z M, steerDriver_spec M x z⟩

private theorem zero_driver_zeros (u : State) (r : Nat) (hu : ∀ k, k < r → u k = false) :
    ∀ t k, t + k < r → run (fun _ => false) u t k = false
  | 0, k, hk => hu k (by omega)
  | t + 1, 0, hk => by
    show xor false (run (fun _ => false) u t 0 || run (fun _ => false) u t 1) = false
    rw [zero_driver_zeros u r hu t 0 (by omega), zero_driver_zeros u r hu t 1 (by omega)]
    rfl
  | t + 1, k + 1, hk => by
    show xor (run (fun _ => false) u t k)
        (run (fun _ => false) u t (k + 1) || run (fun _ => false) u t (k + 2)) = false
    rw [zero_driver_zeros u r hu t k (by omega),
      zero_driver_zeros u r hu t (k + 1) (by omega),
      zero_driver_zeros u r hu t (k + 2) (by omega)]
    rfl

private theorem zero_driver_ones (u : State) (r : Nat)
    (hu0 : ∀ k, k < r → u k = false) (hu1 : u r = true) :
    ∀ t k, t + k = r → run (fun _ => false) u t k = true
  | 0, k, hk => by rw [show k = r by omega]; exact hu1
  | t + 1, 0, hk => by
    show xor false (run (fun _ => false) u t 0 || run (fun _ => false) u t 1) = true
    rw [zero_driver_zeros u r hu0 t 0 (by omega),
      zero_driver_ones u r hu0 hu1 t 1 (by omega)]
    rfl
  | t + 1, k + 1, hk => by
    show xor (run (fun _ => false) u t k)
        (run (fun _ => false) u t (k + 1) || run (fun _ => false) u t (k + 2)) = true
    rw [zero_driver_zeros u r hu0 t k (by omega),
      zero_driver_zeros u r hu0 t (k + 1) (by omega),
      zero_driver_ones u r hu0 hu1 t (k + 2) (by omega)]
    rfl

private theorem zero_driver_target (M r : Nat) (hr : r ≤ M) (u : State)
    (hu : ∀ k, k < M → u k = decide (k = r)) (t : Nat) (ht : t < M) :
    run (fun _ => false) u t 0 = decide (r ≤ t) := by
  have hu0 : ∀ k, k < r → u k = false := fun k hk => by
    rw [hu k (by omega)]
    exact decide_eq_false (by omega)
  by_cases hlt : t < r
  · rw [zero_driver_zeros u r hu0 t 0 (by omega)]
    exact (decide_eq_false (by omega)).symm
  · have hu1 : u r = true := by
      rw [hu r (by omega)]
      exact decide_eq_true rfl
    have hr1 : run (fun _ => false) u r 0 = true :=
      zero_driver_ones u r hu0 hu1 r 0 (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, t = r + d := ⟨t - r, by omega⟩
    rw [run_add]
    have hstay := zero_driver_head (run (fun _ => false) u r) hr1 d
    rw [hstay]
    exact (decide_eq_true (by omega)).symm

private theorem kb_zero : kb 0 = false := by
  show cb (((0 : Nat) : Int) + 2) = false
  unfold cb
  exact decide_eq_false (by omega)

private theorem kb_step : step true kb = kb := by
  funext k
  cases k with
  | zero =>
    show xor true (cb (((0 : Nat) : Int) + 2) || cb (((1 : Nat) : Int) + 2)) =
      cb (((0 : Nat) : Int) + 2)
    unfold cb
    decide
  | succ k =>
    show xor (cb ((k : Int) + 2))
        (cb (((k + 1 : Nat) : Int) + 2) || cb (((k + 2 : Nat) : Int) + 2)) =
      cb (((k + 1 : Nat) : Int) + 2)
    have hf := cb_fixed ((k : Int) + 3)
    rw [show (k : Int) + 3 - 1 = (k : Int) + 2 by omega,
      show (k : Int) + 3 + 1 = ((k + 2 : Nat) : Int) + 2 by omega,
      show (k : Int) + 3 = ((k + 1 : Nat) : Int) + 2 by omega] at hf
    exact hf

private theorem kb_run : ∀ t : Nat, run (fun _ => true) kb t = kb
  | 0 => rfl
  | t + 1 => by rw [run, kb_run t, kb_step]

private def foolPrefix (M r : Nat) : List (Bool × Bool) :=
  wall (9 * M) ++ probe (steerDriver kb (fun k => decide (k = r)) M) kb M

private def foolSuffix (M r : Nat) : List (Bool × Bool) :=
  (List.range M).map fun s => (false, decide (r ≤ s))

private def foolDriver (M r : Nat) (t : Nat) : Bool :=
  if t < 9 * M then true
  else if t < 10 * M then steerDriver kb (fun k => decide (k = r)) M (t - 9 * M)
  else false

private theorem fool_pos (M r : Nat) (hr : r ≤ M) :
    TwoCol (foolPrefix M r ++ foolSuffix M r) := by
  let w := steerDriver kb (fun k => decide (k = r)) M
  obtain ⟨x, hxR, hx0, -⟩ := column_realizable_unique (shift 1 cb) (foolDriver M r)
  have hr0 : rightPart x = kb := funext fun k => by
    show x ((k : Int) + 1) = cb ((k : Int) + 2)
    rw [hxR _ (by omega)]
    show cb ((k : Int) + 1 + 1) = cb ((k : Int) + 2)
    rw [show (k : Int) + 1 + 1 = (k : Int) + 2 by omega]
  have hright : ∀ t, rightPart (evol x t) = run (foolDriver M r) kb t := fun t => by
    rw [rightPart_run x t, hr0]
    exact run_congr _ _ _ t (fun s _ => hx0 s)
  have hphase1 : ∀ t, t ≤ 9 * M → rightPart (evol x t) = kb := fun t ht => by
    rw [hright t, run_congr (foolDriver M r) (fun _ => true) kb t (fun s hs => by
      unfold foolDriver; rw [ite_eq_left (by omega)]), kb_run]
  have hphase2 : ∀ s, s ≤ M → rightPart (evol x (9 * M + s)) = run w kb s := fun s hs => by
    rw [hright (9 * M + s), run_add, ← hright (9 * M), hphase1 (9 * M) (Nat.le_refl _)]
    exact run_congr _ _ _ s (fun j hj => by
      unfold foolDriver
      rw [ite_eq_right (by omega), ite_eq_left (by omega),
        show 9 * M + j - 9 * M = j by omega])
  have hphase3 : ∀ s, s ≤ M →
      rightPart (evol x (10 * M + s)) = run (fun _ => false) (run w kb M) s := fun s hs => by
    rw [hright (10 * M + s), run_add, ← hright (10 * M),
      show 10 * M = 9 * M + M by omega, hphase2 M (Nat.le_refl _)]
    exact run_congr _ _ _ s (fun j hj => by
      unfold foolDriver
      rw [ite_eq_right (by omega), ite_eq_right (by omega)])
  have hlenP : (foolPrefix M r).length = 10 * M := by simp [foolPrefix, wall, probe]; omega
  refine ⟨x, fun t ht => ?_⟩
  by_cases h1 : t < 10 * M
  · rw [List.getElem_append_left (by omega)]
    by_cases h0 : t < 9 * M
    · have hl : t < (wall (9 * M) ++ probe w kb M).length := by simp [wall, probe]; omega
      change (wall (9 * M) ++ probe w kb M)[t] = (evol x t 0, evol x t 1)
      rw [word_left (9 * M) _ t h0 hl]
      have e0 : evol x t 0 = true := by
        rw [hx0 t]; unfold foolDriver; rw [ite_eq_left h0]
      have e1 : evol x t 1 = false := by
        rw [col_one, hphase1 t (by omega), kb_zero]
      rw [e0, e1]
    · obtain ⟨s, rfl⟩ : ∃ s, t = 9 * M + s := ⟨t - 9 * M, by omega⟩
      have hl : 9 * M + s < (wall (9 * M) ++ probe w kb M).length := by simp [wall, probe]; omega
      change (wall (9 * M) ++ probe w kb M)[9 * M + s] =
        (evol x (9 * M + s) 0, evol x (9 * M + s) 1)
      rw [word_right (9 * M) w kb M s hl]
      have e0 : evol x (9 * M + s) 0 = w s := by
        rw [hx0 (9 * M + s)]
        unfold foolDriver
        rw [ite_eq_right (by omega), ite_eq_left (by omega),
          show 9 * M + s - 9 * M = s by omega]
      have e1 : evol x (9 * M + s) 1 = run w kb s 0 := by
        rw [col_one, hphase2 s (by omega)]
      rw [e0, e1]
  · obtain ⟨s, rfl⟩ : ∃ s, t = 10 * M + s := ⟨t - 10 * M, by omega⟩
    have hs : s < M := by
      simp [foolPrefix, foolSuffix, wall, probe] at ht
      omega
    rw [List.getElem_append_right (by omega)]
    simp only [hlenP, show 10 * M + s - 10 * M = s by omega, foolSuffix,
      List.getElem_map, List.getElem_range]
    have e0 : evol x (10 * M + s) 0 = false := by
      rw [hx0 (10 * M + s)]
      unfold foolDriver
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have e1 : evol x (10 * M + s) 1 = decide (r ≤ s) := by
      rw [col_one, hphase3 s (by omega)]
      exact zero_driver_target M r hr (run w kb M)
        (steerDriver_spec M kb (fun k => decide (k = r))) s hs
    rw [e0, e1]

private theorem fool_neg (M j r : Nat) (hj : j ≤ M) (hr : r ≤ M) (hne : j ≠ r) :
    ¬ TwoCol (foolPrefix M j ++ foolSuffix M r) := by
  rintro ⟨x, hx⟩
  have hM : 1 ≤ M := by omega
  let w := steerDriver kb (fun k => decide (k = j)) M
  have hlenP : (foolPrefix M j).length = 10 * M := by simp [foolPrefix, wall, probe]; omega
  have hlen : (foolPrefix M j ++ foolSuffix M r).length = 11 * M := by
    simp [foolPrefix, foolSuffix, wall, probe]; omega
  have hcol0 : ∀ t, t < 9 * M → evol x t 0 = true := fun t ht => by
    have h := hx t (by omega)
    rw [List.getElem_append_left (by omega)] at h
    have hl : t < (wall (9 * M) ++ probe w kb M).length := by simp [wall, probe]; omega
    change (wall (9 * M) ++ probe w kb M)[t] = (evol x t 0, evol x t 1) at h
    rw [word_left (9 * M) _ t ht hl] at h
    exact (congrArg Prod.fst h).symm
  have hsh := Rule30FiniteBlackRuns.black_shield x 0 M 0
    (fun s hs => by simpa using hcol0 s hs)
  have hpre : ∀ k, k ≤ 2 * M - 1 → rightPart (evol x (9 * M)) k = kb k := by
    intro k hk
    have h := hsh (k / 2 + 1) (by omega) (by omega)
    rw [Nat.zero_add] at h
    show evol x (9 * M) ((k : Int) + 1) = cb ((k : Int) + 2)
    rcases Nat.mod_two_eq_zero_or_one k with he | ho
    · rw [show (k : Int) + 1 = 0 + 2 * ((k / 2 + 1 : Nat) : Int) - 1 by omega, h.1]
      unfold cb
      exact (decide_eq_false (by omega)).symm
    · rw [show (k : Int) + 1 = 0 + 2 * ((k / 2 + 1 : Nat) : Int) by omega, h.2]
      unfold cb
      exact (decide_eq_true (by omega)).symm
  have hprobe0 : ∀ s, s < M → evol x (9 * M + s) 0 = w s := fun s hs => by
    have h := hx (9 * M + s) (by omega)
    rw [List.getElem_append_left (by omega)] at h
    have hl : 9 * M + s < (wall (9 * M) ++ probe w kb M).length := by simp [wall, probe]; omega
    change (wall (9 * M) ++ probe w kb M)[9 * M + s] =
      (evol x (9 * M + s) 0, evol x (9 * M + s) 1) at h
    rw [word_right (9 * M) w kb M s hl] at h
    exact (congrArg Prod.fst h).symm
  have hrun10 : rightPart (evol x (10 * M)) = run w (rightPart (evol x (9 * M))) M := by
    rw [show 10 * M = 9 * M + M by omega, ← evol_add' x (9 * M) M,
      rightPart_run (evol x (9 * M)) M]
    exact run_congr _ _ _ M fun s hs =>
      (evol_add x (9 * M) s 0).symm.trans (hprobe0 s hs)
  have h10 : ∀ k, k < M → rightPart (evol x (10 * M)) k = decide (k = j) := fun k hk => by
    rw [hrun10, run_prefix w _ kb (2 * M - 1) hpre M k (by omega)]
    exact steerDriver_spec M kb (fun k => decide (k = j)) k hk
  have hsuf : ∀ s, s < M →
      evol x (10 * M + s) 0 = false ∧ evol x (10 * M + s) 1 = decide (r ≤ s) := fun s hs => by
    have h := hx (10 * M + s) (by omega)
    rw [List.getElem_append_right (by omega)] at h
    simp only [hlenP, show 10 * M + s - 10 * M = s by omega, foolSuffix,
      List.getElem_map, List.getElem_range] at h
    exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  let s := min j r
  have hs : s < M := by omega
  have hrunS : rightPart (evol x (10 * M + s)) =
      run (fun _ => false) (rightPart (evol x (10 * M))) s := by
    rw [← evol_add' x (10 * M) s, rightPart_run (evol x (10 * M)) s]
    exact run_congr _ _ _ s fun t ht =>
      (evol_add x (10 * M) t 0).symm.trans (hsuf t (by omega)).1
  have e1 : evol x (10 * M + s) 1 = decide (j ≤ s) := by
    rw [col_one, hrunS]
    exact zero_driver_target M j hj _ h10 s hs
  have e2 : decide (r ≤ s) = decide (j ≤ s) := (hsuf s hs).2.symm.trans e1
  by_cases hlt : j < r
  · have : s = j := Nat.min_eq_left (by omega)
    rw [this, decide_eq_false (by omega), decide_eq_true (Nat.le_refl j)] at e2
    exact Bool.false_ne_true e2
  · have : s = r := Nat.min_eq_right (by omega)
    rw [this, decide_eq_true (Nat.le_refl r), decide_eq_false (by omega)] at e2
    exact Bool.false_ne_true e2.symm

/-- Any nondeterministic automaton that is correct on all two-column histories of length at most
`n` has at least `n / 11 + 1` states. -/
theorem twoCol_nfa_states_linear_ge (k n : Nat)
    (Δ : Fin k → Bool × Bool → Fin k → Prop) (I A : Fin k → Prop)
    (h : ∀ w : List (Bool × Bool), w.length ≤ n →
      (TwoCol w ↔ ∃ q q', I q ∧ A q' ∧ Reach Δ q w q')) :
    n / 11 + 1 ≤ k :=
  Classical.byContradiction fun hk =>
    nfa_lower_of_fooling TwoCol k n (foolPrefix k) (foolSuffix k)
      (fun i j _ _ => by simp [foolPrefix, foolSuffix, wall, probe]; omega)
      (fun i hi => fool_pos k i hi)
      (fun i j hij hj => fool_neg k j i hj (by omega) (by omega))
      Δ I A h

private def proj2 {d : Nat} (hd : 2 ≤ d) (σ : Fin d → Bool) : Bool × Bool :=
  (σ ⟨0, by omega⟩, σ ⟨1, by omega⟩)

private def projDelta {d k : Nat} (hd : 2 ≤ d) (Δ : Fin k → (Fin d → Bool) → Fin k → Prop) :
    Fin k → Bool × Bool → Fin k → Prop :=
  fun q ab q' => ∃ σ, proj2 hd σ = ab ∧ Δ q σ q'

private theorem reach_projDelta {d k : Nat} (hd : 2 ≤ d)
    (Δ : Fin k → (Fin d → Bool) → Fin k → Prop) (q' : Fin k) :
    ∀ (w : List (Bool × Bool)) (q : Fin k),
      Reach (projDelta hd Δ) q w q' ↔
        ∃ W : List (Fin d → Bool), W.map (proj2 hd) = w ∧ Reach Δ q W q'
  | [], q => by
    constructor
    · intro h; exact ⟨[], rfl, h⟩
    · rintro ⟨W, hW, hr⟩
      cases W with
      | nil => exact hr
      | cons _ _ => simp at hW
  | ab :: w, q => by
    constructor
    · rintro ⟨r, ⟨σ, rfl, hΔ⟩, hr⟩
      obtain ⟨W, rfl, hW⟩ := (reach_projDelta hd Δ q' w r).1 hr
      exact ⟨σ :: W, rfl, r, hΔ, hW⟩
    · rintro ⟨W, hW, hr⟩
      cases W with
      | nil => simp at hW
      | cons σ W =>
        simp only [List.map_cons, List.cons.injEq] at hW
        obtain ⟨rfl, rfl⟩ := hW
        obtain ⟨r, hΔ, hW⟩ := hr
        exact ⟨r, ⟨σ, rfl, hΔ⟩, (reach_projDelta hd Δ q' (W.map (proj2 hd)) r).2 ⟨W, rfl, hW⟩⟩

private theorem twoCol_iff_exists_cols {d : Nat} (hd : 2 ≤ d) (w : List (Bool × Bool)) :
    TwoCol w ↔ ∃ W : List (Fin d → Bool), W.map (proj2 hd) = w ∧ Cols d W := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(List.range w.length).map fun t j => evol x t (j.val : Int), ?_, ⟨x, fun t ht => ?_⟩⟩
    · apply List.ext_getElem (by simp)
      intro t ht1 ht2
      simp only [List.getElem_map, List.getElem_range, proj2]
      exact (hx t ht2).symm
    · simp
  · rintro ⟨W, rfl, x, hx⟩
    refine ⟨x, fun t ht => ?_⟩
    simp only [List.length_map] at ht
    simp only [List.getElem_map, proj2, hx t ht]
    rfl

/-- Any nondeterministic automaton that is correct on all `d`-column histories (`d ≥ 2`) of
length at most `n` has at least `n / 11 + 1` states. -/
theorem cols_nfa_states_linear_ge (d : Nat) (hd : 2 ≤ d) (k n : Nat)
    (Δ : Fin k → (Fin d → Bool) → Fin k → Prop) (I A : Fin k → Prop)
    (h : ∀ w : List (Fin d → Bool), w.length ≤ n →
      (Cols d w ↔ ∃ q q', I q ∧ A q' ∧ Reach Δ q w q')) :
    n / 11 + 1 ≤ k := by
  refine twoCol_nfa_states_linear_ge k n (projDelta hd Δ) I A fun w hw => ?_
  rw [twoCol_iff_exists_cols hd w]
  constructor
  · rintro ⟨W, rfl, hW⟩
    obtain ⟨q, q', hq, hq', hr⟩ := (h W (by simpa using hw)).1 hW
    exact ⟨q, q', hq, hq', (reach_projDelta hd Δ q' _ q).2 ⟨W, rfl, hr⟩⟩
  · rintro ⟨q, q', hq, hq', hr⟩
    obtain ⟨W, rfl, hW⟩ := (reach_projDelta hd Δ q' w q).1 hr
    exact ⟨W, rfl, (h W (by simpa using hw)).2 ⟨q, q', hq, hq', hW⟩⟩

end Ruliology.CellularAutomata.Rule30NonShadowing
