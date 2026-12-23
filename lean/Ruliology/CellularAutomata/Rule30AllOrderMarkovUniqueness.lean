module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Emulation
public import Ruliology.CellularAutomata.Rule30InverseTreeSync

/-!
# Markov measures of every order under the iterates of Rule 30

A shift-invariant measure on the two-sided 0-1 sequences is given by the weights `μ w` of the finite rows `w`. Take
one of full support, so that every row has positive weight. It is Markov of order `m` if the conditional weight of
the next cell, given the cells before it, depends only on the last `m` of them. This module follows such a measure
under `k` steps of Rule 30. The image `pushforward k μ` gives a row `y` the total weight of the rows that become
`y` after `k` steps.

* `pushforward_markov_order_drop`: let `μ` be Markov of order `m`. If the image after `k` steps is Markov of some
  order, however large, then it is Markov of order `m - 2 * k` (order `0`, independent cells, if `m ≤ 2 * k`).
* `uniform_of_pushforward_markov`: if `m < 2 * k` and the image after `k` steps is Markov of some order, then `μ`
  is the uniform measure. So a Markov measure of order `m` that is not uniform has no Markov image of any order
  after `k > m / 2` steps.
* `pushforward_eq_self_iff_uniform`: for `k ≥ 1`, a Markov measure of full support is preserved by `k` steps if and
  only if it is uniform.

Proof. If the row after `k` steps contains an alternating word of `3 * k` cells, then the cells to the left of the
word determine the row `k` steps earlier, from `k` cells to the left of the word on
(`Rule30InverseTreeSync.physical_preimage_agree_of_sync` with `altWord_isSyncWord`). So the image of any row `v`
can be extended to the right in such a way that all its preimages begin with `v` (`exists_extension`). Rule 30 is
left-permutive: a cell written in front of a preimage enters the image by exclusive or with a bit that depends on
the next `2 * k` cells only. If `μ` and its image are both Markov, this gives an identity between their conditional
weights, one for each `v` (`pushforward_cross`). Two rows `v` that differ only in their last cell can have images
that differ in their last cell. The identities for the two rows then show that the image does not depend on that
last cell, which lowers its order by one. At order `0` the identities for the rows `0 ... 0 0` and `0 ... 0 1` of
`2 * k` cells show that a cell of the image is unbiased, and then the identities for all rows show that `μ` is
uniform.

The weights lie in any linearly ordered commutative ring, for example the rational or the real numbers. The measure
need not be normalised.

Earlier results. Kari and Taati prove that a surjective cellular automaton preserves a Markov measure of full
support if and only if it conserves the additive quantity given by the logarithms of the transition weights
(Theorem 2 of the first reference; the second has the proof). `Rule30IterateConservation` proves that the iterates
of Rule 30 conserve only trivial integer densities. On paper these two results together give
`pushforward_eq_self_iff_uniform`; the proof here is direct and uses neither. For the exclusive-or automaton,
Example 35 of the second reference shows that every Gibbs measure other than the uniform one is eventually mapped
to a measure that is not a regular Gibbs measure; `uniform_of_pushforward_markov` is a statement of that kind for
Rule 30, with an explicit number of steps. `Rule30BiasContraction` treats Markov measures of order `1` and one
step, where it needs only two of the Markov identities for the image (`markov_one_step_nonpreservation`).

These theorems are about measures of full support. They say nothing about the row that starts from a single black
cell, so they do not settle Problem 2.

References:
* J. Kari and S. Taati, Conservation Laws and Invariant Measures in Surjective Cellular Automata, DMTCS Proceedings
  AP (2012), 113-122. https://dmtcs.episciences.org/2968
* J. Kari and S. Taati, Statistical Mechanics of Surjective Cellular Automata, J. Stat. Phys. 160 (2015),
  1198-1243. https://arxiv.org/abs/1311.2319
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AllOrderMarkovUniqueness

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30Emulation (stepRow stepsRow length_stepRow window window_eq getD_window stepsRow_window)
open Rule30InverseTreeSync (westWindow altWord altWord_isSyncWord physical_preimage_agree_of_sync)

set_option autoImplicit false

/-! ### 1. Rows: the first cell, cuts, preimages -/

private theorem length_stepsRow : ∀ (k : Nat) (x : List Bool),
    (stepsRow rule k x).length = x.length - 2 * k
  | 0, _ => rfl
  | k + 1, x => by
    show (stepsRow rule k (stepRow rule x)).length = _
    rw [length_stepsRow k, length_stepRow]; omega

private theorem stepRow_take : ∀ (n : Nat) (x : List Bool),
    (stepRow rule x).take n = stepRow rule (x.take (n + 2))
  | 0, [] | 0, [_] | 0, [_, _] | 0, _ :: _ :: _ :: _ => rfl
  | _ + 1, [] | _ + 1, [_] | _ + 1, [_, _] => rfl
  | n + 1, a :: b :: c :: r => by
    show rule a b c :: (stepRow rule (b :: c :: r)).take n = _
    rw [stepRow_take n (b :: c :: r)]; rfl

private theorem stepsRow_take : ∀ (k n : Nat) (x : List Bool),
    (stepsRow rule k x).take n = stepsRow rule k (x.take (n + 2 * k))
  | 0, _, _ => rfl
  | k + 1, n, x => by
    show (stepsRow rule k (stepRow rule x)).take n = stepsRow rule k (stepRow rule (x.take _))
    rw [stepsRow_take k, stepRow_take]; rfl

/-- What the row `x` adds to a cell written in front of it, after `k` steps. -/
private def lead (k : Nat) (x : List Bool) : Bool :=
  (stepsRow rule k (false :: x.take (2 * k))).headD false

private theorem exists_lead : ∀ (k : Nat) (x : List Bool), 2 * k ≤ x.length →
    ∃ e, ∀ a, stepsRow rule k (a :: x) = (a ^^ e) :: stepsRow rule k x
  | 0, _, _ => ⟨false, fun a => by simp [stepsRow]⟩
  | k + 1, [], h => by simp at h
  | k + 1, [_], h => by simp at h; omega
  | k + 1, b :: c :: r, h => by
    obtain ⟨e, he⟩ := exists_lead k (stepRow rule (b :: c :: r)) (by
      rw [length_stepRow]; simp at h ⊢; omega)
    refine ⟨(b || c) ^^ e, fun a => ?_⟩
    show stepsRow rule k (rule a b c :: stepRow rule (b :: c :: r)) = _
    rw [he]
    show _ = _ :: stepsRow rule k (stepRow rule (b :: c :: r))
    congr 1
    cases a <;> cases b <;> cases c <;> cases e <;> rfl

private theorem stepsRow_cons (k : Nat) (a : Bool) (x : List Bool) (h : 2 * k ≤ x.length) :
    stepsRow rule k (a :: x) = (a ^^ lead k x) :: stepsRow rule k x := by
  obtain ⟨e, he⟩ := exists_lead k x h
  have h1 := stepsRow_take k 1 (false :: x)
  rw [he, show 1 + 2 * k = 2 * k + 1 by omega, List.take_succ_cons, List.take_succ_cons] at h1
  have : lead k x = e := by unfold lead; rw [← h1]; simp
  rw [this, he]

private theorem lead_congr {k : Nat} {x y : List Bool} (h : x.take (2 * k) = y.take (2 * k)) :
    lead k x = lead k y := by unfold lead; rw [h]

/-- The image of a row cut at a block of `2 k` cells: both parts read that block. -/
private theorem stepsRow_append (k : Nat) (e s : List Bool) (he : e.length = 2 * k) :
    ∀ p : List Bool, stepsRow rule k (p ++ (e ++ s)) = stepsRow rule k (p ++ e) ++ stepsRow rule k (e ++ s)
  | [] => by
    have : stepsRow rule k e = [] :=
      List.eq_nil_of_length_eq_zero (by rw [length_stepsRow]; omega)
    simp [this]
  | a :: p => by
    rw [List.cons_append, List.cons_append, stepsRow_cons k a _ (by simp; omega),
      stepsRow_cons k a _ (by simp; omega), stepsRow_append k e s he p, List.cons_append]
    congr 2
    refine lead_congr ?_
    rw [← List.append_assoc, List.take_append_of_le_length (by simp; omega)]

private theorem stepsRow_snoc (k : Nat) (x : List Bool) (h : 2 * k ≤ x.length) (a : Bool) :
    ∃ c, stepsRow rule k (x ++ [a]) = stepsRow rule k x ++ [c] := by
  have hx := List.take_append_drop (x.length - 2 * k) x
  have hl : (x.drop (x.length - 2 * k)).length = 2 * k := by simp; omega
  have h1 := stepsRow_append k _ [a] hl (x.take (x.length - 2 * k))
  rw [← List.append_assoc, hx] at h1
  have h2 : (stepsRow rule k (x.drop (x.length - 2 * k) ++ [a])).length = 1 := by
    rw [length_stepsRow, List.length_append, hl]; simp
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 h2
  exact ⟨c, by rw [h1, hc]⟩

private def zeros (n : Nat) : List Bool := List.replicate n false

private theorem length_zeros (n : Nat) : (zeros n).length = n := List.length_replicate ..

private theorem stepRow_zeros (b : Bool) : ∀ n, stepRow rule (zeros (n + 2) ++ [b]) = zeros n ++ [b]
  | 0 => by cases b <;> rfl
  | n + 1 => by
    show rule false false false :: stepRow rule (zeros (n + 2) ++ [b]) = _
    rw [stepRow_zeros b n]; rfl

private theorem stepsRow_zeros (b : Bool) : ∀ k, stepsRow rule k (zeros (2 * k) ++ [b]) = [b]
  | 0 => rfl
  | k + 1 => by
    show stepsRow rule k (stepRow rule (zeros (2 * k + 2) ++ [b])) = _
    rw [stepRow_zeros, stepsRow_zeros b k]

private theorem lead_zeros {k : Nat} (hk : 1 ≤ k) (b : Bool) : lead k (zeros (2 * k - 1) ++ [b]) = b := by
  have h := stepsRow_zeros b k
  rw [show 2 * k = (2 * k - 1) + 1 by omega] at h
  have h1 := stepsRow_cons k false (zeros (2 * k - 1) ++ [b]) (by simp [length_zeros]; omega)
  have h2 : false :: (zeros (2 * k - 1) ++ [b]) = zeros (2 * k - 1 + 1) ++ [b] := rfl
  rw [h2, h] at h1
  simpa using (List.cons.inj h1).1.symm

/-- Every row is the image of a row with a prescribed right end of `2 k` cells. -/
private theorem exists_preimage (k : Nat) (e : List Bool) (he : e.length = 2 * k) :
    ∀ y : List Bool, ∃ p, p.length = y.length ∧ stepsRow rule k (p ++ e) = y
  | [] => ⟨[], rfl, List.eq_nil_of_length_eq_zero (by rw [length_stepsRow]; simp; omega)⟩
  | b :: y => by
    obtain ⟨p, hp, h⟩ := exists_preimage k e he y
    refine ⟨(b ^^ lead k (p ++ e)) :: p, by simp [hp], ?_⟩
    rw [List.cons_append, stepsRow_cons k _ _ (by simp; omega), h]
    simp

/-! ### 2. Rows whose image fixes the left part of every preimage -/

private def conf (x : List Bool) (i : Int) : Bool := x.getD i.toNat false

private theorem window_conf (x : List Bool) : window (conf x) 0 x.length = x :=
  window_eq _ _ _ fun i _ => by simp [conf]

private theorem evol_conf (k : Nat) (x : List Bool) (h : 2 * k ≤ x.length) (i : Nat)
    (hi : i < x.length - 2 * k) :
    evol (conf x) k ((k : Int) + i) = (stepsRow rule k x).getD i false := by
  have h1 := stepsRow_window (conf x) k (x.length - 2 * k) 0
  rw [show x.length - 2 * k + 2 * k = x.length by omega, window_conf] at h1
  rw [h1, getD_window _ _ _ _ hi]; congr 1; omega

private theorem take_eq_of_image_eq {k : Nat} {x x' B : List Bool}
    (hx : stepsRow rule k x = B ++ (altWord (3 * k) false).reverse)
    (hx' : stepsRow rule k x' = B ++ (altWord (3 * k) false).reverse) :
    x.take B.length = x'.take B.length := by
  have hw : (altWord (3 * k) false).length = 3 * k := by
    have : ∀ n b, (altWord n b).length = n := by
      intro n; induction n with
      | zero => intro b; rfl
      | succ n ih => intro b; simp [altWord, ih]
    exact this _ _
  by_cases hB : B.length = 0
  · simp [hB]
  have hlen : ∀ z, stepsRow rule k z = B ++ (altWord (3 * k) false).reverse →
      z.length = B.length + 5 * k := by
    intro z hz
    have := congrArg List.length hz
    rw [length_stepsRow] at this; simp [hw] at this; omega
  have cell : ∀ z, stepsRow rule k z = B ++ (altWord (3 * k) false).reverse → ∀ i : Nat,
      i < B.length + 3 * k → evol (conf z) k ((k : Int) + i) =
        (B ++ (altWord (3 * k) false).reverse).getD i false := by
    intro z hz i hi
    have := hlen z hz
    rw [evol_conf k z (by omega) i (by omega), hz]
  have hsync : ∀ z, stepsRow rule k z = B ++ (altWord (3 * k) false).reverse →
      westWindow (conf z) (0 + k) (-((B.length + 4 * k : Nat) : Int) + 1) (altWord (3 * k) false).length =
        altWord (3 * k) false := by
    intro z hz
    refine List.ext_getElem (by simp [westWindow]) fun i h1 h2 => ?_
    simp only [westWindow, List.getElem_map, List.getElem_range, Rule30AlternatingPreimageSync.west]
    rw [hw] at h2
    have := cell z hz (B.length + (3 * k - 1 - i)) (by omega)
    rw [show -(-((B.length + 4 * k : Nat) : Int) + 1 + (i : Int)) =
      (k : Int) + ((B.length + (3 * k - 1 - i) : Nat) : Int) by omega, Nat.zero_add, this,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getElem?_reverse (by omega)]
    rw [show (altWord (3 * k) false).length - 1 - (B.length + (3 * k - 1 - i) - B.length) = i by omega]
    simp [hw, h2]
  have hrow : ∀ z, westWindow (conf z) 0 (-((B.length + 4 * k : Nat) : Int) + 1 +
      (((altWord (3 * k) false).length + k : Nat) : Int)) B.length =
      (List.range B.length).map fun i => z.getD (B.length - 1 - i) false := by
    intro z
    unfold westWindow
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.1 hi
    show conf z _ = _
    unfold conf; congr 1; omega
  have h := physical_preimage_agree_of_sync (altWord_isSyncWord k) (conf x) (conf x') 0 B.length
    (-((B.length + 4 * k : Nat) : Int) + 1) (hsync x hx) (hsync x' hx') (by
      unfold westWindow
      refine List.map_congr_left fun i hi => ?_
      have := List.mem_range.1 hi
      simp only [Rule30AlternatingPreimageSync.west, Nat.zero_add]
      rw [show -(-((B.length + 4 * k : Nat) : Int) + 1 + ((altWord (3 * k) false).length : Int) + (i : Int)) =
        (k : Int) + ((B.length - 1 - i : Nat) : Int) by omega,
        cell x hx _ (by omega), cell x' hx' _ (by omega)])
  rw [hrow, hrow] at h
  have := hlen x hx
  have := hlen x' hx'
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have hi : i < B.length := by simp at h1; omega
  have h3 := List.map_inj_left.1 h (B.length - 1 - i) (List.mem_range.2 (by omega))
  rw [show B.length - 1 - (B.length - 1 - i) = i by omega] at h3
  simp only [List.getElem_take]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < x.length by omega),
    List.getElem?_eq_getElem (show i < x'.length by omega)] using h3

/-- The image of `v` has a right extension all of whose preimages begin with `v`. -/
private theorem exists_extension (k : Nat) (v : List Bool) (hv : 2 * k ≤ v.length) :
    ∃ s, ∀ x, stepsRow rule k x = stepsRow rule k v ++ s → x.take v.length = v := by
  obtain ⟨p, hp, h⟩ := exists_preimage k (zeros (2 * k)) (length_zeros _) (altWord (3 * k) false).reverse
  generalize hq : p ++ zeros (2 * k) = q at h
  have hql : 2 * k ≤ q.length := by rw [← hq]; simp [length_zeros]
  have hv1 := List.take_append_drop (v.length - 2 * k) v
  have hv2 : (v.drop (v.length - 2 * k)).length = 2 * k := by simp; omega
  have hq1 := List.take_append_drop (2 * k) q
  have hq2 : (q.take (2 * k)).length = 2 * k := by simp; omega
  generalize v.take (v.length - 2 * k) = v1 at *
  generalize v.drop (v.length - 2 * k) = v2 at *
  generalize q.take (2 * k) = q1 at *
  generalize q.drop (2 * k) = q2 at *
  have e1 := stepsRow_append k v2 q hv2 v1
  have e2 := stepsRow_append k q1 q2 hq2 v2
  rw [hq1, h] at e2
  rw [← List.append_assoc, hv1, e2, ← List.append_assoc] at e1
  refine ⟨stepsRow rule k (v2 ++ q1) ++ (altWord (3 * k) false).reverse, fun x hx => ?_⟩
  rw [← List.append_assoc] at hx
  have hB : (stepsRow rule k v ++ stepsRow rule k (v2 ++ q1)).length = v.length := by
    simp [length_stepsRow, hv2, hq2]; omega
  have := take_eq_of_image_eq hx e1
  rw [hB] at this
  rw [this]; simp

/-! ### 3. Sums over rows -/

section Measures

open Lean.Grind

variable {K : Type} [CommRing K]

/-- The sum of `f` over all rows of `n` cells. -/
def rowSum : Nat → (List Bool → K) → K
  | 0, f => f []
  | n + 1, f => rowSum n (fun x => f (false :: x)) + rowSum n (fun x => f (true :: x))

private theorem rowSum_congr : ∀ (n : Nat) {f g : List Bool → K},
    (∀ x, x.length = n → f x = g x) → rowSum n f = rowSum n g
  | 0, _, _, h => h [] rfl
  | n + 1, _, _, h => by
    unfold rowSum
    rw [rowSum_congr n fun x hx => h (false :: x) (by simp [hx]),
      rowSum_congr n fun x hx => h (true :: x) (by simp [hx])]

private theorem rowSum_add : ∀ (n : Nat) (f g : List Bool → K),
    rowSum n (fun x => f x + g x) = rowSum n f + rowSum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by simp only [rowSum, rowSum_add n]; grind

private theorem rowSum_mul (c : K) : ∀ (n : Nat) (f : List Bool → K),
    rowSum n (fun x => c * f x) = c * rowSum n f
  | 0, _ => rfl
  | n + 1, f => by simp only [rowSum, rowSum_mul c n]; grind

private theorem rowSum_snoc : ∀ (n : Nat) (f : List Bool → K),
    rowSum (n + 1) f = rowSum n (fun x => f (x ++ [false]) + f (x ++ [true]))
  | 0, _ => rfl
  | n + 1, f => by
    rw [rowSum, rowSum_snoc n, rowSum_snoc n]; rfl

/-- The image of `μ` under `k` steps of Rule 30: the weight of `y` is the total weight of the rows of
`y.length + 2 * k` cells that become `y` after `k` steps. -/
def pushforward (k : Nat) (μ : List Bool → K) (y : List Bool) : K :=
  rowSum (y.length + 2 * k) fun x => if stepsRow rule k x = y then μ x else 0

/-- `μ` satisfies the Markov property of order `m`: the conditional weight of the next cell, given any
number of cells before it, depends only on the last `m` of them. Written without division. -/
def IsMarkov (m : Nat) (μ : List Bool → K) : Prop :=
  ∀ (p u : List Bool) (a : Bool), u.length = m → μ (p ++ u ++ [a]) * μ u = μ (p ++ u) * μ (u ++ [a])

/-- `μ` is a multiple of the uniform measure: all rows of the same length have the same weight. -/
def IsUniform (μ : List Bool → K) : Prop := ∀ w : List Bool, 2 ^ w.length * μ w = μ []

private theorem pushforward_cons (k : Nat) (μ : List Bool → K) (b : Bool) (y : List Bool) :
    pushforward k μ (b :: y) = rowSum (y.length + 2 * k) fun x =>
      if stepsRow rule k x = y then μ ((b ^^ lead k x) :: x) else 0 := by
  unfold pushforward
  rw [show (b :: y).length + 2 * k = y.length + 2 * k + 1 by simp; omega, rowSum, ← rowSum_add]
  refine rowSum_congr _ fun x hx => ?_
  rw [stepsRow_cons k _ x (by omega), stepsRow_cons k _ x (by omega)]
  by_cases h : stepsRow rule k x = y <;> cases lead k x <;> cases b <;> simp [h] <;> grind

variable [LT K]

/-- `μ` gives the weights of the rows under a shift-invariant measure of full support on the two-sided
sequences: every row has positive weight, and the weight of a row is the sum of the weights of its two
extensions by one cell, on the right and on the left. The total mass `μ []` need not be `1`. -/
structure IsFullSupport (μ : List Bool → K) : Prop where
  pos : ∀ w, 0 < μ w
  right : ∀ w, μ (w ++ [false]) + μ (w ++ [true]) = μ w
  left : ∀ w, μ (false :: w) + μ (true :: w) = μ w

private theorem IsFullSupport.left_bit {μ : List Bool → K} (h : IsFullSupport μ) (e : Bool) (w : List Bool) :
    μ (e :: w) + μ ((!e) :: w) = μ w := by
  have := h.left w
  cases e
  · exact this
  · simp only [Bool.not_true]; grind

variable [LE K] [Std.IsLinearOrder K] [OrderedRing K]

private theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have := OrderedRing.mul_lt_mul_of_pos_left hb ha
  grind

variable [Std.LawfulOrderLT K]

private theorem cancel {c a b : K} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  rcases Std.lt_trichotomy a b with hab | hab | hab
  · have := OrderedRing.mul_lt_mul_of_pos_left hab hc; grind
  · exact hab
  · have := OrderedRing.mul_lt_mul_of_pos_left hab hc; grind

private theorem rowSum_nonneg : ∀ (n : Nat) (f : List Bool → K),
    (∀ x, x.length = n → 0 ≤ f x) → 0 ≤ rowSum n f
  | 0, _, h => h [] rfl
  | n + 1, f, h => by
    have h0 := rowSum_nonneg n (fun x => f (false :: x)) fun x hx => h _ (by simp [hx])
    have h1 := rowSum_nonneg n (fun x => f (true :: x)) fun x hx => h _ (by simp [hx])
    unfold rowSum; grind

private theorem rowSum_pos : ∀ (n : Nat) (f : List Bool → K),
    (∀ x, x.length = n → 0 ≤ f x) → ∀ z, z.length = n → 0 < f z → 0 < rowSum n f
  | 0, _, _, [], _, hz => hz
  | n + 1, f, h, b :: z, hz, hf => by
    have g0 : ∀ x : List Bool, x.length = n → 0 ≤ f (false :: x) := fun x hx => h _ (by simp [hx])
    have g1 : ∀ x : List Bool, x.length = n → 0 ≤ f (true :: x) := fun x hx => h _ (by simp [hx])
    have h0 := rowSum_nonneg n _ g0
    have h1 := rowSum_nonneg n _ g1
    unfold rowSum
    cases b
    · have := rowSum_pos n _ g0 z (by simpa using hz) hf; grind
    · have := rowSum_pos n _ g1 z (by simpa using hz) hf; grind

/-- The image of a shift-invariant measure of full support is one. -/
theorem pushforward_isFullSupport (k : Nat) {μ : List Bool → K} (h : IsFullSupport μ) :
    IsFullSupport (pushforward k μ) where
  pos y := by
    obtain ⟨p, hp, hy⟩ := exists_preimage k (zeros (2 * k)) (length_zeros _) y
    refine rowSum_pos _ _ (fun x _ => ?_) (p ++ zeros (2 * k)) (by simp [hp, length_zeros]) ?_
    · have := h.pos x
      split <;> grind
    · simp only [hy, ite_true]; exact h.pos _
  left y := by
    rw [pushforward_cons, pushforward_cons, ← rowSum_add]
    refine rowSum_congr _ fun x _ => ?_
    by_cases hx : stepsRow rule k x = y
    · have := h.left_bit (lead k x) x
      simpa [hx] using this
    · simp [hx]; grind
  right y := by
    unfold pushforward
    rw [show ∀ c : Bool, (y ++ [c]).length + 2 * k = y.length + 2 * k + 1 by intro c; simp; omega,
      show ∀ c : Bool, (y ++ [c]).length + 2 * k = y.length + 2 * k + 1 by intro c; simp; omega,
      rowSum_snoc, rowSum_snoc, ← rowSum_add]
    refine rowSum_congr _ fun x hx => ?_
    obtain ⟨c, hc⟩ := stepsRow_snoc k x (by omega) false
    obtain ⟨d, hd⟩ := stepsRow_snoc k x (by omega) true
    have := h.right x
    rw [hc, hd]
    by_cases hy : stepsRow rule k x = y <;> cases c <;> cases d <;> simp [hy] <;> grind

/-! ### 4. The Markov property read from the right -/

private def IsLeftMarkov (m : Nat) (μ : List Bool → K) : Prop :=
  ∀ (b : Bool) (u s : List Bool), u.length = m → μ (b :: (u ++ s)) * μ u = μ (b :: u) * μ (u ++ s)

private theorem IsMarkov.toLeft {μ : List Bool → K} (h : IsFullSupport μ) {m : Nat} (hm : IsMarkov m μ) :
    IsLeftMarkov m μ := by
  intro b u s hu
  suffices H : ∀ r : List Bool, μ (b :: (u ++ r.reverse)) * μ u = μ (b :: u) * μ (u ++ r.reverse) by
    simpa using H s.reverse
  intro r
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [List.reverse_cons, ← List.append_assoc]
    generalize ht : u ++ r.reverse = t at *
    have hl : m ≤ t.length := by rw [← ht]; simp; omega
    have e := List.take_append_drop (t.length - m) t
    have hd : (t.drop (t.length - m)).length = m := by simp; omega
    have h1 := hm (b :: t.take (t.length - m)) _ a hd
    have h2 := hm (t.take (t.length - m)) _ a hd
    simp only [List.cons_append, e] at h1 h2
    refine cancel (h.pos (t.drop (t.length - m))) ?_
    grind

private theorem IsLeftMarkov.toRight {μ : List Bool → K} (h : IsFullSupport μ) {m : Nat}
    (hm : IsLeftMarkov m μ) : IsMarkov m μ := by
  intro p u a hu
  induction p with
  | nil => simp; grind
  | cons b p ih =>
    simp only [List.cons_append]
    generalize ht : p ++ u = t at *
    have hl : m ≤ t.length := by rw [← ht]; simp; omega
    have e := List.take_append_drop m t
    have hd : (t.take m).length = m := by simp; omega
    have h1 := hm b (t.take m) (t.drop m) hd
    have h2 := hm b (t.take m) (t.drop m ++ [a]) hd
    rw [← List.append_assoc] at h2
    rw [e] at h1 h2
    refine cancel (h.pos (t.take m)) ?_
    grind

private theorem IsLeftMarkov.mono {μ : List Bool → K} (h : IsFullSupport μ) {m n : Nat} (hmn : m ≤ n)
    (hm : IsLeftMarkov m μ) : IsLeftMarkov n μ := by
  intro b u s hu
  have e := List.take_append_drop m u
  have hd : (u.take m).length = m := by simp; omega
  have h1 := hm b (u.take m) (u.drop m) hd
  have h2 := hm b (u.take m) (u.drop m ++ s) hd
  rw [← List.append_assoc] at h2
  rw [e] at h1 h2
  refine cancel (h.pos (u.take m)) ?_
  grind

/-! ### 5. The order of the image -/

/-- If `μ` is Markov of order `m` and its image of order `v.length - 2 * k`, then the weight of a cell in
front of the image of `v` is read off from `μ` on the first `m` cells of `v`. -/
private theorem pushforward_cross {μ : List Bool → K} (h : IsFullSupport μ) {m k M : Nat} (hm : IsLeftMarkov m μ)
    (hM : IsLeftMarkov M (pushforward k μ)) {v : List Bool} (hv : v.length = M + 2 * k) (hmv : m ≤ v.length)
    (b : Bool) : pushforward k μ (b :: stepsRow rule k v) * μ (v.take m) =
      μ ((b ^^ lead k v) :: v.take m) * pushforward k μ (stepsRow rule k v) := by
  obtain ⟨s, hs⟩ := exists_extension k v (by omega)
  have key : μ (v.take m) * pushforward k μ (b :: (stepsRow rule k v ++ s)) =
      μ ((b ^^ lead k v) :: v.take m) * pushforward k μ (stepsRow rule k v ++ s) := by
    rw [pushforward_cons, pushforward, ← rowSum_mul, ← rowSum_mul]
    refine rowSum_congr _ fun x _ => ?_
    by_cases hx : stepsRow rule k x = stepsRow rule k v ++ s
    · have hxv := hs x hx
      have ht : ∀ n, n ≤ v.length → x.take n = v.take n := fun n hn => by
        rw [← hxv, List.take_take, Nat.min_eq_left hn]
      have hl := hm (b ^^ lead k v) (v.take m) (x.drop m) (by simp; omega)
      rw [← ht m hmv, List.take_append_drop, ht m hmv] at hl
      simp only [hx, ite_true, lead_congr (ht (2 * k) (by omega))]
      grind
    · simp only [hx, ite_false]; grind
  have h1 := hM b (stepsRow rule k v) s (by rw [length_stepsRow]; omega)
  refine cancel ((pushforward_isFullSupport k h).pos (stepsRow rule k v ++ s)) ?_
  grind

private theorem pushforward_drop_one {μ : List Bool → K} (h : IsFullSupport μ) {m k M : Nat} (hmM : m ≤ M + 2 * k)
    (hm : IsLeftMarkov m μ) (hM : IsLeftMarkov (M + 1) (pushforward k μ)) : IsLeftMarkov M (pushforward k μ) := by
  have hν := pushforward_isFullSupport k h
  intro b w s hw
  obtain ⟨p, hp, hpw⟩ := exists_preimage k (zeros (2 * k)) (length_zeros _) w
  have hu : (p ++ zeros (2 * k)).length = M + 2 * k := by simp [length_zeros]; omega
  have cross : ∀ a, pushforward k μ (b :: (w ++ [a])) * μ ((p ++ zeros (2 * k)).take m) =
      μ ((b ^^ lead k (p ++ zeros (2 * k))) :: (p ++ zeros (2 * k)).take m) * pushforward k μ (w ++ [a]) := by
    intro a
    have hi : stepsRow rule k (p ++ zeros (2 * k) ++ [a]) = w ++ [a] := by
      rw [List.append_assoc, stepsRow_append k _ _ (length_zeros _), hpw, stepsRow_zeros]
    have hc := pushforward_cross h hm hM (v := p ++ zeros (2 * k) ++ [a])
      (by rw [List.length_append, hu]; simp; omega) (by rw [List.length_append, hu]; omega) b
    rwa [hi, List.take_append_of_le_length (by omega),
      lead_congr (List.take_append_of_le_length (by omega))] at hc
  cases s with
  | nil => simp
  | cons a s =>
    have h1 := hM b (w ++ [a]) s (by simp [hw])
    have c0 := cross false
    have c1 := cross true
    have ca := cross a
    have r0 := hν.right w
    have r1 := hν.right (b :: w)
    simp only [List.cons_append, List.append_assoc, List.nil_append] at h1 r1
    refine cancel (mul_pos (hν.pos (w ++ [a])) (h.pos ((p ++ zeros (2 * k)).take m))) ?_
    grind

/-- Rule 30 lowers the order of a Markov measure by two per step, or destroys the Markov property.
If `μ` is Markov of order `m` and its image after `k` steps is Markov of some order `M`, however large,
then the image is Markov of order `m - 2 * k` (order `0` if `m ≤ 2 * k`). -/
theorem pushforward_markov_order_drop {μ : List Bool → K} (h : IsFullSupport μ) {m k M : Nat}
    (hm : IsMarkov m μ) (hM : IsMarkov M (pushforward k μ)) : IsMarkov (m - 2 * k) (pushforward k μ) := by
  have hν := pushforward_isFullSupport k h
  refine IsLeftMarkov.toRight hν ?_
  have hL := (hM.toLeft hν).mono hν (show M ≤ m - 2 * k + M by omega)
  clear hM
  induction M with
  | zero => exact hL
  | succ M ih => exact ih (pushforward_drop_one h (by omega) (hm.toLeft h) hL)

/-! ### 6. Uniqueness of the uniform measure -/

/-- Only the uniform measure has a Markov image after more than `m / 2` steps. If `μ` is Markov of
order `m < 2 * k` and its image after `k` steps is Markov of some order `M`, then `μ` is uniform. -/
theorem uniform_of_pushforward_markov {μ : List Bool → K} (h : IsFullSupport μ) {m k M : Nat} (hmk : m < 2 * k)
    (hm : IsMarkov m μ) (hM : IsMarkov M (pushforward k μ)) : IsUniform μ := by
  have hν := pushforward_isFullSupport k h
  have h0 := pushforward_markov_order_drop h hm hM
  rw [show m - 2 * k = 0 by omega] at h0
  have hL := hm.toLeft h
  have cross : ∀ (v : List Bool), v.length = 2 * k → ∀ b, pushforward k μ [b] * μ (v.take m) =
      μ ((b ^^ lead k v) :: v.take m) * pushforward k μ [] := by
    intro v hv b
    have hc := pushforward_cross h hL (h0.toLeft hν) (v := v) (by omega) (by omega) b
    rwa [show stepsRow rule k v = [] from
      List.eq_nil_of_length_eq_zero (by rw [length_stepsRow]; omega)] at hc
  -- a single cell of the image is unbiased
  have half : ∀ b, 2 * pushforward k μ [b] = pushforward k μ [] := by
    intro b
    have c : ∀ a, pushforward k μ [b] * μ ((zeros (2 * k - 1)).take m) =
        μ ((b ^^ a) :: (zeros (2 * k - 1)).take m) * pushforward k μ [] := by
      intro a
      have := cross (zeros (2 * k - 1) ++ [a]) (by simp [length_zeros]; omega) b
      rwa [lead_zeros (by omega), List.take_append_of_le_length (by rw [length_zeros]; omega)] at this
    have c0 := c false
    have c1 := c true
    have := h.left_bit b ((zeros (2 * k - 1)).take m)
    simp only [Bool.xor_false, Bool.xor_true] at c0 c1
    refine cancel (h.pos ((zeros (2 * k - 1)).take m)) ?_
    grind
  -- so is the cell in front of any `m` cells of `μ`
  have order : ∀ (c : Bool) (w : List Bool), w.length = m → 2 * μ (c :: w) = μ w := by
    intro c w hw
    have hx := cross (w ++ zeros (2 * k - m)) (by simp [length_zeros]; omega)
      (c ^^ lead k (w ++ zeros (2 * k - m)))
    have hh := half (c ^^ lead k (w ++ zeros (2 * k - m)))
    rw [List.take_append_of_le_length (by omega), ← hw, List.take_length, Bool.xor_assoc,
      Bool.xor_self, Bool.xor_false] at hx
    refine cancel (hν.pos []) ?_
    grind
  have short : ∀ (d : Nat) (c : Bool) (w : List Bool), w.length + d = m → 2 * μ (c :: w) = μ w := by
    intro d
    induction d with
    | zero => intro c w hw; exact order c w (by omega)
    | succ d ih =>
      intro c w hw
      have e0 := ih c (w ++ [false]) (by simp; omega)
      have e1 := ih c (w ++ [true]) (by simp; omega)
      have r0 := h.right w
      have r1 := h.right (c :: w)
      simp only [List.cons_append] at r1
      grind
  have all : ∀ (c : Bool) (w : List Bool), 2 * μ (c :: w) = μ w := by
    intro c w
    by_cases hw : w.length ≤ m
    · exact short (m - w.length) c w (by omega)
    · have hl : (w.take m).length = m := by simp; omega
      have h1 := hL c (w.take m) (w.drop m) hl
      have h2 := order c (w.take m) hl
      rw [List.take_append_drop] at h1
      refine cancel (h.pos (w.take m)) ?_
      grind
  intro w
  induction w with
  | nil => simp; grind
  | cons c w ih =>
    have := all c w
    rw [List.length_cons, Semiring.pow_succ]
    grind

private theorem pushforward_uniform (k : Nat) {μ : List Bool → K} (h : IsFullSupport μ) (hu : IsUniform μ) :
    pushforward k μ = μ := by
  have two : ∀ n : Nat, (0 : K) < 2 ^ n := by
    intro n
    induction n with
    | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_lt_one
    | succ n ih => rw [Semiring.pow_succ]; grind
  have half : ∀ (c : Bool) (w : List Bool), 2 * μ (c :: w) = μ w := by
    intro c w
    have h1 := hu (c :: w)
    have h2 := hu w
    rw [List.length_cons, Semiring.pow_succ] at h1
    refine cancel (two w.length) ?_
    grind
  have mass : ∀ n, rowSum n μ = μ [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [rowSum_snoc, rowSum_congr n fun x _ => h.right x, ih]
  funext y
  refine cancel (two y.length) ?_
  rw [hu y]
  induction y with
  | nil =>
    have : pushforward k μ [] = rowSum (0 + 2 * k) μ := rowSum_congr _ fun x hx => by
      rw [ite_eq_left (List.eq_nil_of_length_eq_zero (by rw [length_stepsRow]; simp at hx; omega))]
    rw [this, mass, List.length_nil, Semiring.pow_zero]; grind
  | cons b y ih =>
    have : 2 * pushforward k μ (b :: y) = pushforward k μ y := by
      rw [pushforward_cons, ← rowSum_mul]
      refine rowSum_congr _ fun x _ => ?_
      split
      · exact half _ _
      · grind
    rw [List.length_cons, Semiring.pow_succ]
    grind

/-- The uniform measure is the only Markov measure of full support, of any order, that some iterate of
Rule 30 preserves. For `k ≥ 1` and `μ` Markov of order `m`, the image of `μ` after `k` steps is `μ` if
and only if `μ` is uniform. -/
theorem pushforward_eq_self_iff_uniform {μ : List Bool → K} (h : IsFullSupport μ) {m k : Nat} (hk : 1 ≤ k)
    (hm : IsMarkov m μ) : pushforward k μ = μ ↔ IsUniform μ := by
  refine ⟨fun he => ?_, pushforward_uniform k h⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have hM : IsMarkov m (pushforward k μ) := by rw [he]; exact hm
    by_cases hmk : m < 2 * k
    · exact uniform_of_pushforward_markov h hmk hm hM
    · have := pushforward_markov_order_drop h hm hM
      rw [he] at this
      exact ih (m - 2 * k) (by omega) this

end Measures

end Ruliology.CellularAutomata.Rule30AllOrderMarkovUniqueness
