module

public import Ruliology.CellularAutomata.Rule30WhiteSeed
public import Ruliology.CellularAutomata.Rule30LightSpeedEntropy

/-!
# Unconditional quadratic light-speed diagonal lower bounds for Rule 30 and Rule 135

Lower-bound companion to the exponential right-diagonal cover bounds of
`Rule30LightSpeedEntropy` (`realizable_count` with base `9 / 5` on length `n + 5`, and
`pairReading_count` with base `199 / 100` on length `n + 6`) and `Rule30LightSpeedMaskEngine`
(`single_diag_cover_176` with base `176 / 100` and `pair_diag_cover_1908` with base `1908 / 1000`,
valid at every length). For right-diagonal boundaries in the driven frame, see also
`Rule30DrivenRightCode`.

In the frame moving right at one cell per step (`Rule30DiagonalWords.diag x p t = evol x t (p + t)`),
one step of Rule 30 on a one-sided configuration `x : Nat → Bool` is the map
`T30 x i = rule (x i) (x (i + 1)) (x (i + 2))`. This module establishes four results on the
kit's single-diagonal (`Rule30DiagonalWords.Realizable`) and adjacent pair-diagonal
(`Rule30LightSpeedEntropy.pairReading`) observables, together with their Rule 135 conjugates
built from `Rule30WhiteSeed.rule135`:

1. `phi30_finite_support_bijective`: for every `N : Nat`, `T30` restricts to a bijection on the
   finite-support space `HasRightmostBlack N` of one-sided configurations whose rightmost black cell
   lies at index `N`, with explicit deterministic right-to-left inverse `phi30Inv N`.
2. `rule30_single_diag_quadratic_lower_bound`: for every `T ≥ 1` with `m = T / 2`, there is a
   duplicate-free list of `2 + m * (m + 3) / 2` length-`T` words satisfying
   `Rule30DiagonalWords.Realizable`, and hence every covering list of length-`T` realizable words
   has length at least `2 + m * (m + 3) / 2`. The witness family combines the all-one and all-zero
   words with the `k`-step preimages `phi30Inv (2 * b)` iterated on the single-spike configuration
   at index `2 * b` for `1 ≤ b ≤ m` and `0 ≤ k ≤ b`; `Rule30DiagonalWords.run_triangle` and
   speed-2 leftward front propagation yield an explicit two-step zero-run decoder recovering `(b, k)`.
3. `rule30_pair_diag_quadratic_lower_bound`: for every `T ≥ 1` with `m = T / 2`, prepending a free
   initial bit lifts every duplicate-free list `L` of length-`T` `Rule30DiagonalWords.Realizable`
   words to a duplicate-free list of `2 * L.length` length-`T` `Rule30LightSpeedEntropy.pairReading`
   words. In particular, there is a duplicate-free list of `4 + m * (m + 3)` length-`T` pair
   readings, and every covering list of `pairReading x p s T` has length at least `4 + m * (m + 3)`.
4. `rule135_conjugacy_and_quadratic_lower_bounds`: for bi-infinite Rule 135 evolution `evol135`
   defined from `Rule30WhiteSeed.rule135`, bitwise complement conjugates `evol135` to
   `Rule30Realization.evol`, `Realizable135 w` to `Rule30DiagonalWords.Realizable (w.map (!·))`,
   and `pairReading135` to bitwise-complemented `Rule30LightSpeedEntropy.pairReading`, yielding
   identical `2 + m * (m + 3) / 2` and `4 + m * (m + 3)` quadratic lower bounds for Rule 135 for
   all `T ≥ 1`.

These results prove unconditional quadratic lower bounds on right-moving diagonal word counts;
they do not prove positive light-speed entropy or settle Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LightSpeedQuadraticLowerBound

open Rule30Jen (rule length_le_of_subset nodup_map_of_inj)
open Rule30WhiteSeed (rule135)
open Rule30Realization (evol)
open Rule30DiagonalWords (diag diag_succ Tri run_triangle Reads Realizable)
open Rule30LightSpeedEntropy (pr length_pr pairReading pairReading_succ)

/-! ### Public light-speed map, finite-support inverse, and Rule 135 observables -/

/-- One-sided light-speed Rule 30 map `T30 x i = rule (x i) (x (i + 1)) (x (i + 2))`. -/
def T30 (x : Nat → Bool) (i : Nat) : Bool :=
  rule (x i) (x (i + 1)) (x (i + 2))

/-- One-sided configurations whose rightmost black cell is at index `N`. -/
def HasRightmostBlack (N : Nat) (z : Nat → Bool) : Prop :=
  z N = true ∧ ∀ j, N < j → z j = false

/-- Right-to-left inverse helper for `T30`, indexed by `d = N - j`. -/
def phi30InvAux (N : Nat) (y : Nat → Bool) : Nat → Bool
  | 0 => y N
  | 1 => xor (y (N - 1)) (phi30InvAux N y 0 || false)
  | d + 2 => xor (y (N - (d + 2))) (phi30InvAux N y (d + 1) || phi30InvAux N y d)

/-- Explicit right-to-left inverse of `T30` on one-sided configurations vanishing above `N`. -/
def phi30Inv (N : Nat) (y : Nat → Bool) (j : Nat) : Bool :=
  if j ≤ N then phi30InvAux N y (N - j) else false

/-- Bi-infinite Rule 135 evolution from an arbitrary configuration `x : Int → Bool`. -/
def evol135 (x : Int → Bool) : Nat → Int → Bool
  | 0, p => x p
  | t + 1, p => rule135 (evol135 x t (p - 1)) (evol135 x t p) (evol135 x t (p + 1))

/-- The right-moving diagonal of `evol135 x` through position `p` at time `0`. -/
def diag135 (x : Int → Bool) (p : Int) (t : Nat) : Bool :=
  evol135 x t (p + t)

/-- The right diagonal of `evol135 x` through `p` reads `w` starting at time `s`. -/
def Reads135 (x : Int → Bool) (p : Int) (s : Nat) (w : List Bool) : Prop :=
  ∀ t, t < w.length → diag135 x p (s + t) = w.getD t false

/-- Some right diagonal of some Rule 135 configuration reads `w`. -/
def Realizable135 (w : List Bool) : Prop :=
  ∃ (x : Int → Bool) (p : Int) (s : Nat), Reads135 x p s w

/-- Readings of two adjacent right diagonals of `evol135 x` through `p` and `p + 1` from time `s`
for `L` steps. -/
def pairReading135 (x : Int → Bool) (p : Int) (s L : Nat) : List (Bool × Bool) :=
  pr (fun j t => diag135 x (p + j) t) 0 s L

/-! ### Private iteration and bridge to `Rule30DiagonalWords` and `Rule30LightSpeedEntropy` -/

private theorem iterMap_succ' (F : (Nat → Bool) → (Nat → Bool)) (n : Nat) (x : Nat → Bool) :
    Nat.repeat F (n + 1) x = Nat.repeat F n (F x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show F (Nat.repeat F (k + 1) x) = F (Nat.repeat F k (F x))
    rw [ih]

private theorem iterMap_add (F : (Nat → Bool) → (Nat → Bool)) (a b : Nat) (x : Nat → Bool) :
    Nat.repeat F (a + b) x = Nat.repeat F a (Nat.repeat F b x) := by
  induction a with
  | zero => simp [Nat.repeat]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [Nat.repeat, ih]

private def extendRight (y : Nat → Bool) (q : Int) : Bool :=
  if 0 ≤ q then y q.toNat else false

private theorem diag_extendRight (y : Nat → Bool) :
    ∀ (t j : Nat), diag (extendRight y) (j : Int) t = Nat.repeat T30 t y j
  | 0, j => by
    simp [diag, evol, extendRight, Nat.repeat]
  | t + 1, j => by
    rw [diag_succ,
      show (j : Int) + 1 = ((j + 1 : Nat) : Int) by omega,
      show (j : Int) + 2 = ((j + 2 : Nat) : Int) by omega,
      diag_extendRight y t j, diag_extendRight y t (j + 1), diag_extendRight y t (j + 2)]
    rfl

private theorem diag_eq_iterMap (x : Int → Bool) (p : Int) (s : Nat) :
    ∀ (t j : Nat), diag x (p + (j : Int)) (s + t) =
      Nat.repeat T30 t (fun k => diag x (p + (k : Int)) s) j
  | 0, j => by simp [Nat.repeat]
  | t + 1, j => by
    rw [show s + (t + 1) = (s + t) + 1 by omega, diag_succ,
      show p + (j : Int) + 1 = p + ((j + 1 : Nat) : Int) by omega,
      show p + (j : Int) + 2 = p + ((j + 2 : Nat) : Int) by omega,
      diag_eq_iterMap x p s t j, diag_eq_iterMap x p s t (j + 1), diag_eq_iterMap x p s t (j + 2)]
    rfl

private def reading1 (T : Nat) (y : Nat → Bool) : List Bool :=
  (List.range T).map fun t => Nat.repeat T30 t y 0

private theorem reading1_length (T : Nat) (y : Nat → Bool) :
    (reading1 T y).length = T := by
  simp [reading1]

private theorem reading1_getElem? (T : Nat) (y : Nat → Bool) (t : Nat) (ht : t < T) :
    (reading1 T y)[t]? = some (Nat.repeat T30 t y 0) := by
  simp [reading1, ht]

private theorem reads_extendRight_reading1 (T : Nat) (y : Nat → Bool) :
    Reads (extendRight y) 0 0 (reading1 T y) := by
  intro t ht
  rw [reading1_length] at ht
  rw [Nat.zero_add, show (0 : Int) = ((0 : Nat) : Int) from rfl, diag_extendRight y t 0]
  simp [List.getD_eq_getElem?_getD, reading1_getElem? T y t ht]

private theorem realizable_reading1 (T : Nat) (y : Nat → Bool) :
    Realizable (reading1 T y) :=
  ⟨extendRight y, 0, 0, reads_extendRight_reading1 T y⟩

private theorem reading1_of_reads {x : Int → Bool} {p : Int} {s : Nat} {w : List Bool}
    (hr : Reads x p s w) :
    reading1 w.length (fun k => diag x (p + (k : Int)) s) = w := by
  apply List.ext_getElem (reading1_length _ _)
  intro t ht1 ht2
  have h1 : (reading1 w.length (fun k => diag x (p + (k : Int)) s))[t] =
      Nat.repeat T30 t (fun k => diag x (p + (k : Int)) s) 0 := by
    simp [reading1]
  rw [h1, ← diag_eq_iterMap x p s t 0, show p + ((0 : Nat) : Int) = p by omega, hr t ht2]
  simp [List.getD_eq_getElem?_getD, ht2]

/-! ### Headline 1: Finite-support bijection of `T30` -/

private theorem T30_hasRightmostBlack (N : Nat) (z : Nat → Bool) (hz : HasRightmostBlack N z) :
    HasRightmostBlack N (T30 z) := by
  constructor
  · simp only [T30, rule, hz.1, hz.2 (N + 1) (by omega), hz.2 (N + 2) (by omega)]
    rfl
  · intro j hj
    simp only [T30, rule, hz.2 j (by omega), hz.2 (j + 1) (by omega), hz.2 (j + 2) (by omega)]
    rfl

private theorem phi30Inv_eq_xor (N : Nat) (y : Nat → Bool)
    (hy : ∀ j, N < j → y j = false) (j : Nat) :
    phi30Inv N y j = xor (y j) (phi30Inv N y (j + 1) || phi30Inv N y (j + 2)) := by
  by_cases hjN : j ≤ N
  · by_cases hEq : j = N
    · subst hEq
      have h1 : ¬ (j + 1 ≤ j) := by omega
      have h2 : ¬ (j + 2 ≤ j) := by omega
      simp [phi30Inv, phi30InvAux, h1, h2]
    · by_cases hEq1 : j + 1 = N
      · have hle1 : j + 1 ≤ N := by omega
        have hsub : N - j = 1 := by omega
        have hsub1 : N - (j + 1) = 0 := by omega
        have h2 : ¬ (j + 2 ≤ N) := by omega
        have hN1 : N - 1 = j := by omega
        simp [phi30Inv, hjN, hle1, hsub, hsub1, h2, phi30InvAux, hN1]
      · have hle1 : j + 1 ≤ N := by omega
        have hle2 : j + 2 ≤ N := by omega
        have hsub : N - j = (N - (j + 2)) + 2 := by omega
        have hsub1 : N - (j + 1) = (N - (j + 2)) + 1 := by omega
        have hNj : N - ((N - (j + 2)) + 2) = j := by omega
        simp only [phi30Inv, hjN, hle1, hle2, ↓reduceIte]
        rw [hsub, hsub1]
        simp only [phi30InvAux, hNj]
  · have h1 : ¬ (j + 1 ≤ N) := by omega
    have h2 : ¬ (j + 2 ≤ N) := by omega
    have hyj : y j = false := hy j (by omega)
    simp [phi30Inv, hjN, h1, h2, hyj]

private theorem T30_phi30Inv (N : Nat) (y : Nat → Bool)
    (hy : ∀ j, N < j → y j = false) : T30 (phi30Inv N y) = y := by
  funext j
  simp only [T30, rule]
  rw [phi30Inv_eq_xor N y hy j]
  cases y j <;> cases (phi30Inv N y (j + 1) || phi30Inv N y (j + 2)) <;> rfl

private theorem phi30Inv_T30_aux (N : Nat) (x : Nat → Bool)
    (hx : ∀ j, N < j → x j = false) :
    ∀ d, d ≤ N → phi30Inv N (T30 x) (N - d) = x (N - d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    have hT : ∀ j, N < j → T30 x j = false := by
      intro j hj
      simp only [T30, rule, hx j (by omega), hx (j + 1) (by omega), hx (j + 2) (by omega)]
      rfl
    rw [phi30Inv_eq_xor N (T30 x) hT (N - d)]
    have h1 : phi30Inv N (T30 x) (N - d + 1) = x (N - d + 1) := by
      by_cases hd0 : d = 0
      · subst hd0
        have hgt : ¬ (N + 1 ≤ N) := by omega
        simp [phi30Inv, hgt, hx (N + 1) (by omega)]
      · have hEq : N - d + 1 = N - (d - 1) := by omega
        rw [hEq]
        exact ih (d - 1) (by omega) (by omega)
    have h2 : phi30Inv N (T30 x) (N - d + 2) = x (N - d + 2) := by
      by_cases hd1 : d ≤ 1
      · have hgt : ¬ (N - d + 2 ≤ N) := by omega
        simp [phi30Inv, hgt, hx (N - d + 2) (by omega)]
      · have hEq : N - d + 2 = N - (d - 2) := by omega
        rw [hEq]
        exact ih (d - 2) (by omega) (by omega)
    rw [h1, h2]
    simp only [T30, rule]
    cases x (N - d) <;> cases (x (N - d + 1) || x (N - d + 2)) <;> rfl

private theorem phi30Inv_T30 (N : Nat) (x : Nat → Bool)
    (hx : ∀ j, N < j → x j = false) : phi30Inv N (T30 x) = x := by
  funext j
  by_cases hj : j ≤ N
  · have hEq : j = N - (N - j) := by omega
    rw [hEq]
    exact phi30Inv_T30_aux N x hx (N - j) (by omega)
  · simp [phi30Inv, hj, hx j (by omega)]

private theorem phi30Inv_hasRightmostBlack (N : Nat) (y : Nat → Bool)
    (hy : HasRightmostBlack N y) : HasRightmostBlack N (phi30Inv N y) := by
  constructor
  · simp [phi30Inv, phi30InvAux, hy.1]
  · intro j hj
    have hnot : ¬ (j ≤ N) := by omega
    simp [phi30Inv, hnot]

/-- For every `N : Nat`, `T30` restricts to a bijection on `HasRightmostBlack N` with explicit
two-sided right-to-left inverse `phi30Inv N`. -/
theorem phi30_finite_support_bijective (N : Nat) :
    (∀ z, HasRightmostBlack N z → HasRightmostBlack N (T30 z)) ∧
    (∀ y, HasRightmostBlack N y → HasRightmostBlack N (phi30Inv N y)) ∧
    (∀ y, HasRightmostBlack N y → T30 (phi30Inv N y) = y) ∧
    (∀ z, HasRightmostBlack N z → phi30Inv N (T30 z) = z) :=
  ⟨T30_hasRightmostBlack N,
   phi30Inv_hasRightmostBlack N,
   fun y hy => T30_phi30Inv N y hy.2,
   fun z hz => phi30Inv_T30 N z hz.2⟩

/-! ### Private zero-run equivalence, speed-2 front, and two-step decoder -/

private theorem tri_iterMap_T30 (z : Nat → Bool) :
    Tri (fun j t => Nat.repeat T30 t z j) :=
  fun _ _ => rfl

private theorem iterMap_T30_false_cone (z : Nat → Bool) (k : Nat)
    (hz : ∀ j, j ≤ 2 * k → z j = false) :
    ∀ t j, j + 2 * t ≤ 2 * k → Nat.repeat T30 t z j = false
  | 0, j, hj => hz j (by omega)
  | t + 1, j, hj => by
    simp only [Nat.repeat, T30, rule]
    rw [iterMap_T30_false_cone z k hz t j (by omega),
        iterMap_T30_false_cone z k hz t (j + 1) (by omega),
        iterMap_T30_false_cone z k hz t (j + 2) (by omega)]
    rfl

private theorem zero_run_iff (z : Nat → Bool) (r : Nat) (hr : 1 ≤ r) :
    (∀ t, t < r → Nat.repeat T30 t z 0 = false) ↔ (∀ j, j ≤ 2 * r - 2 → z j = false) := by
  constructor
  · intro h j hj
    cases j with
    | zero => exact h 0 (by omega)
    | succ j' =>
      have hconst : ∀ t, t + 1 < r → Nat.repeat T30 (t + 1) z 0 = Nat.repeat T30 t z 0 := by
        intro t ht
        rw [h (t + 1) ht, h t (by omega)]
      exact run_triangle r (fun i t => Nat.repeat T30 t z i) (tri_iterMap_T30 z) hconst
        (j' + 1) 0 (by omega) (by omega)
  · intro hz t ht
    have hz' : ∀ j, j ≤ 2 * (r - 1) → z j = false := fun j hj => hz j (by omega)
    exact iterMap_T30_false_cone z (r - 1) hz' t 0 (by omega)

private theorem iterMap_T30_hasRightmostBlack (N : Nat) :
    ∀ t z, HasRightmostBlack N z → HasRightmostBlack N (Nat.repeat T30 t z)
  | 0, _, hz => hz
  | t + 1, z, hz => T30_hasRightmostBlack N _ (iterMap_T30_hasRightmostBlack N t z hz)

private theorem iterMap_phi30Inv_hasRightmostBlack (N : Nat) :
    ∀ k y, HasRightmostBlack N y → HasRightmostBlack N (Nat.repeat (phi30Inv N) k y)
  | 0, _, hy => hy
  | k + 1, y, hy => phi30Inv_hasRightmostBlack N _ (iterMap_phi30Inv_hasRightmostBlack N k y hy)

private theorem iterMap_T30_phi30Inv (N : Nat) :
    ∀ k y, HasRightmostBlack N y → Nat.repeat T30 k (Nat.repeat (phi30Inv N) k y) = y
  | 0, _, _ => rfl
  | k + 1, y, hy => by
    rw [iterMap_succ', Nat.repeat, T30_phi30Inv N _ (iterMap_phi30Inv_hasRightmostBlack N k y hy).2]
    exact iterMap_T30_phi30Inv N k y hy

private theorem no_zero_run_succ_of_Fb (b : Nat) (z : Nat → Bool)
    (hz : HasRightmostBlack (2 * b) z) (t : Nat) :
    ¬ (∀ j, j < b + 1 → Nat.repeat T30 (t + j) z 0 = false) := by
  intro hzero
  have hrun : ∀ j, j < b + 1 → Nat.repeat T30 j (Nat.repeat T30 t z) 0 = false := by
    intro j hj
    rw [← iterMap_add, Nat.add_comm]
    exact hzero j hj
  have h2b := (zero_run_iff (Nat.repeat T30 t z) (b + 1) (by omega)).mp hrun (2 * b) (by omega)
  have htrue := (iterMap_T30_hasRightmostBlack (2 * b) t z hz).1
  rw [htrue] at h2b
  cases h2b

private def eb (b : Nat) (j : Nat) : Bool :=
  j == 2 * b

private theorem eb_hasRightmostBlack (b : Nat) : HasRightmostBlack (2 * b) (eb b) := by
  constructor
  · simp [eb]
  · intro j hj
    simp only [eb, beq_eq_false_iff_ne]
    omega

private theorem left_front_speed_two (b : Nat) :
    ∀ s, s ≤ b →
      (∀ j, j < 2 * b - 2 * s → Nat.repeat T30 s (eb b) j = false) ∧
      Nat.repeat T30 s (eb b) (2 * b - 2 * s) = true
  | 0, _ => by
    constructor
    · intro j hj
      simp only [Nat.repeat, eb, beq_eq_false_iff_ne]
      omega
    · simp [Nat.repeat, eb]
  | s + 1, hs => by
    have ih := left_front_speed_two b s (by omega)
    constructor
    · intro j hj
      simp only [Nat.repeat, T30, rule]
      rw [ih.1 j (by omega), ih.1 (j + 1) (by omega), ih.1 (j + 2) (by omega)]
      rfl
    · simp only [Nat.repeat, T30, rule]
      have h0 := ih.1 (2 * b - 2 * (s + 1)) (by omega)
      have h1 := ih.1 (2 * b - 2 * (s + 1) + 1) (by omega)
      have hEq : 2 * b - 2 * (s + 1) + 2 = 2 * b - 2 * s := by omega
      rw [h0, h1, hEq, ih.2]
      rfl

private theorem no_zero_run_after_eb (b s : Nat) (hb : 1 ≤ b) (hs1 : 1 ≤ s) (hsb : s ≤ b) :
    ¬ (∀ j, j < b → Nat.repeat T30 j (Nat.repeat T30 s (eb b)) 0 = false) := by
  intro hrun
  have hzero := (zero_run_iff (Nat.repeat T30 s (eb b)) b hb).mp hrun (2 * b - 2 * s) (by omega)
  have htrue := (left_front_speed_two b s hsb).2
  rw [htrue] at hzero
  cases hzero

private def hasZeroRunAt (w : List Bool) (t r : Nat) : Bool :=
  decide (t + r ≤ w.length) && (List.range r).all (fun j => w[t + j]? == some false)

private theorem hasZeroRunAt_eq_true_iff (w : List Bool) (t r : Nat) :
    hasZeroRunAt w t r = true ↔ t + r ≤ w.length ∧ ∀ j, j < r → w[t + j]? = some false := by
  simp only [hasZeroRunAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq]

private def hasZeroRun (w : List Bool) (r : Nat) : Bool :=
  (List.range (w.length + 1)).any (fun t => hasZeroRunAt w t r)

private theorem hasZeroRun_eq_true_iff (w : List Bool) (r : Nat) :
    hasZeroRun w r = true ↔ ∃ t, t + r ≤ w.length ∧ ∀ j, j < r → w[t + j]? = some false := by
  simp only [hasZeroRun, List.any_eq_true, List.mem_range, hasZeroRunAt_eq_true_iff]
  constructor
  · rintro ⟨t, _, hlen, hbits⟩
    exact ⟨t, hlen, hbits⟩
  · rintro ⟨t, hlen, hbits⟩
    exact ⟨t, by omega, hlen, hbits⟩

private def maxZeroRun (w : List Bool) : Nat :=
  ((List.range (w.length + 1)).filter (hasZeroRun w)).getLastD 0

private def rightmostZeroRun (w : List Bool) (b : Nat) : Nat :=
  ((List.range (b + 1)).filter (fun t => hasZeroRunAt w t b)).getLastD 0

private def decodeS1 (w : List Bool) : Nat × Nat :=
  let b := maxZeroRun w
  (b, rightmostZeroRun w b)

private theorem filter_range_getLastD_eq (p : Nat → Bool) :
    ∀ (n b : Nat), b ≤ n → p b = true → (∀ r, b < r → r ≤ n → p r = false) →
      ((List.range (n + 1)).filter p).getLastD 0 = b
  | 0, b, hb, hpb, _ => by
    have hb0 : b = 0 := by omega
    subst hb0
    simp [hpb]
  | n + 1, b, hb, hpb, hgt => by
    rw [List.range_succ, List.filter_append]
    by_cases hEq : b = n + 1
    · subst hEq
      simp only [List.filter_cons, hpb, List.filter_nil, ↓reduceIte]
      exact List.getLastD_concat
    · have hpn : p (n + 1) = false := hgt (n + 1) (by omega) (Nat.le_refl _)
      simp only [List.filter_cons, hpn, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
        List.append_nil]
      exact filter_range_getLastD_eq p n b (by omega) hpb (fun r hr1 hr2 => hgt r hr1 (by omega))

private def cfgZero : Nat → Bool := fun _ => false

private def cfgOne0 : Nat → Bool := fun j => j == 0

private def cfgBK (b k : Nat) : Nat → Bool :=
  Nat.repeat (phi30Inv (2 * b)) k (eb b)

private theorem iterMap_T30_cfgZero : ∀ t, Nat.repeat T30 t cfgZero = cfgZero
  | 0 => rfl
  | t + 1 => by
    simp only [Nat.repeat, iterMap_T30_cfgZero t]
    funext i
    rfl

private theorem iterMap_T30_cfgOne0 : ∀ t, Nat.repeat T30 t cfgOne0 = cfgOne0
  | 0 => rfl
  | t + 1 => by
    simp only [Nat.repeat, iterMap_T30_cfgOne0 t]
    funext i
    cases i <;> rfl

private theorem decodeS1_cfgOne0 (T : Nat) :
    decodeS1 (reading1 T cfgOne0) = (0, 0) := by
  have hmax : maxZeroRun (reading1 T cfgOne0) = 0 := by
    unfold maxZeroRun
    rw [reading1_length]
    apply filter_range_getLastD_eq _ T 0 (Nat.zero_le T)
    · rw [hasZeroRun_eq_true_iff]
      exact ⟨0, by simp [reading1_length], fun j hj => by omega⟩
    · intro r hr _
      cases h : hasZeroRun (reading1 T cfgOne0) r
      · rfl
      · rw [hasZeroRun_eq_true_iff] at h
        rcases h with ⟨t, hlen, hbits⟩
        rw [reading1_length] at hlen
        have h0 := hbits 0 (by omega)
        rw [Nat.add_zero, reading1_getElem? T cfgOne0 t (by omega), iterMap_T30_cfgOne0 t] at h0
        simp [cfgOne0] at h0
  have hrm : rightmostZeroRun (reading1 T cfgOne0) 0 = 0 := by
    unfold rightmostZeroRun
    apply filter_range_getLastD_eq _ 0 0 (Nat.le_refl 0)
    · rw [hasZeroRunAt_eq_true_iff]
      exact ⟨by simp [reading1_length], fun j hj => by omega⟩
    · intro r hr1 hr2; omega
  simp [decodeS1, hmax, hrm]

private theorem decodeS1_cfgZero (T : Nat) :
    decodeS1 (reading1 T cfgZero) = (T, 0) := by
  have hmax : maxZeroRun (reading1 T cfgZero) = T := by
    unfold maxZeroRun
    rw [reading1_length]
    apply filter_range_getLastD_eq _ T T (Nat.le_refl T)
    · rw [hasZeroRun_eq_true_iff]
      refine ⟨0, by simp [reading1_length], fun j hj => ?_⟩
      rw [Nat.zero_add, reading1_getElem? T cfgZero j hj, iterMap_T30_cfgZero j]
      rfl
    · intro r hr1 hr2; omega
  have hrm : rightmostZeroRun (reading1 T cfgZero) T = 0 := by
    unfold rightmostZeroRun
    apply filter_range_getLastD_eq _ T 0 (Nat.zero_le T)
    · rw [hasZeroRunAt_eq_true_iff]
      refine ⟨by simp [reading1_length], fun j hj => ?_⟩
      rw [Nat.zero_add, reading1_getElem? T cfgZero j hj, iterMap_T30_cfgZero j]
      rfl
    · intro t ht _
      cases h : hasZeroRunAt (reading1 T cfgZero) t T
      · rfl
      · rw [hasZeroRunAt_eq_true_iff, reading1_length] at h
        omega
  simp [decodeS1, hmax, hrm]

private theorem decodeS1_cfgBK (T b k : Nat) (hb1 : 1 ≤ b) (hbm : 2 * b ≤ T) (hkb : k ≤ b) :
    decodeS1 (reading1 T (cfgBK b k)) = (b, k) := by
  have hFb : HasRightmostBlack (2 * b) (cfgBK b k) :=
    iterMap_phi30Inv_hasRightmostBlack (2 * b) k (eb b) (eb_hasRightmostBlack b)
  have hAtK : hasZeroRunAt (reading1 T (cfgBK b k)) k b = true := by
    rw [hasZeroRunAt_eq_true_iff, reading1_length]
    refine ⟨by omega, fun j hj => ?_⟩
    rw [reading1_getElem? T (cfgBK b k) (k + j) (by omega)]
    rw [Nat.add_comm k j, iterMap_add, cfgBK,
        iterMap_T30_phi30Inv (2 * b) k (eb b) (eb_hasRightmostBlack b)]
    have hzero : Nat.repeat T30 j (eb b) 0 = false := by
      have hiff := (zero_run_iff (eb b) b hb1).mpr
      apply hiff
      · intro i hi
        simp only [eb, beq_eq_false_iff_ne]
        omega
      · exact hj
    rw [hzero]
  have hmax : maxZeroRun (reading1 T (cfgBK b k)) = b := by
    unfold maxZeroRun
    rw [reading1_length]
    apply filter_range_getLastD_eq _ T b (by omega)
    · rw [hasZeroRun_eq_true_iff, reading1_length]
      rw [hasZeroRunAt_eq_true_iff, reading1_length] at hAtK
      exact ⟨k, hAtK.1, hAtK.2⟩
    · intro r hr _
      cases h : hasZeroRun (reading1 T (cfgBK b k)) r
      · rfl
      · rw [hasZeroRun_eq_true_iff, reading1_length] at h
        rcases h with ⟨t, hlen, hbits⟩
        exfalso
        apply no_zero_run_succ_of_Fb b (cfgBK b k) hFb t
        intro j hj
        have hget := hbits j (by omega)
        rw [reading1_getElem? T (cfgBK b k) (t + j) (by omega)] at hget
        exact Option.some.inj hget
  have hrm : rightmostZeroRun (reading1 T (cfgBK b k)) b = k := by
    unfold rightmostZeroRun
    apply filter_range_getLastD_eq _ b k hkb hAtK
    intro t hkt htb
    cases h : hasZeroRunAt (reading1 T (cfgBK b k)) t b
    · rfl
    · rw [hasZeroRunAt_eq_true_iff, reading1_length] at h
      exfalso
      apply no_zero_run_after_eb b (t - k) hb1 (by omega) (by omega)
      intro j hj
      have hget := h.2 j hj
      rw [reading1_getElem? T (cfgBK b k) (t + j) (by omega)] at hget
      have hval : Nat.repeat T30 (t + j) (cfgBK b k) 0 = false := Option.some.inj hget
      have hsplit : t + j = j + ((t - k) + k) := by omega
      rw [hsplit, iterMap_add, iterMap_add, cfgBK,
          iterMap_T30_phi30Inv (2 * b) k (eb b) (eb_hasRightmostBlack b)] at hval
      exact hval
  simp [decodeS1, hmax, hrm]

private def bkPairs : Nat → List (Nat × Nat)
  | 0 => []
  | m + 1 => bkPairs m ++ (List.range (m + 2)).map (fun k => (m + 1, k))

private theorem bkPairs_mem_fst_le : ∀ (m : Nat) (p : Nat × Nat),
    p ∈ bkPairs m → 1 ≤ p.1 ∧ p.1 ≤ m ∧ p.2 ≤ p.1
  | 0, _, hp => by simp [bkPairs] at hp
  | m + 1, p, hp => by
    simp only [bkPairs, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with h1 | ⟨k, hk, rfl⟩
    · have ih := bkPairs_mem_fst_le m p h1
      omega
    · simp only
      omega

private theorem bkPairs_nodup : ∀ m : Nat, (bkPairs m).Nodup
  | 0 => by simp [bkPairs]
  | m + 1 => by
    simp only [bkPairs]
    rw [List.nodup_append]
    refine ⟨bkPairs_nodup m, ?_, ?_⟩
    · exact nodup_map_of_inj (fun k => (m + 1, k)) List.nodup_range
        (fun _ _ _ _ h => (Prod.mk.inj h).2)
    · intro p hp1 q hp2 hEq
      subst hEq
      have h1 := bkPairs_mem_fst_le m p hp1
      simp only [List.mem_map, List.mem_range] at hp2
      rcases hp2 with ⟨k, _, rfl⟩
      omega

private theorem even_mul_add_three (m : Nat) : (m * (m + 3)) % 2 = 0 := by
  by_cases hm : m % 2 = 0
  · rw [Nat.mul_mod, hm]; simp
  · have hm1 : m % 2 = 1 := by omega
    rw [Nat.mul_mod, hm1]
    have h3 : (m + 3) % 2 = 0 := by omega
    rw [h3]

private theorem bkPairs_length : ∀ m : Nat, (bkPairs m).length = m * (m + 3) / 2
  | 0 => by simp [bkPairs]
  | m + 1 => by
    simp only [bkPairs, List.length_append, List.length_map, List.length_range]
    rw [bkPairs_length m]
    have hmul : (m + 1) * (m + 1 + 3) = m * (m + 3) + 2 * (m + 2) := by
      have h0 : m + 1 + 3 = m + 4 := by omega
      rw [h0]
      have h1 : (m + 1) * (m + 4) = m * m + 4 * m + (m + 4) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm m 4]
      have h2 : m * (m + 3) = m * m + 3 * m := by
        rw [Nat.mul_add, Nat.mul_comm m 3]
      omega
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

private def familyIndices (T : Nat) : List (Nat × Nat) :=
  (0, 0) :: (T, 0) :: bkPairs (T / 2)

private def witnessCfg (T : Nat) (p : Nat × Nat) : Nat → Bool :=
  if p.1 = 0 then cfgOne0
  else if p.1 = T then cfgZero
  else cfgBK p.1 p.2

private theorem familyIndices_nodup (T : Nat) (hT : 1 ≤ T) : (familyIndices T).Nodup := by
  unfold familyIndices
  rw [List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, bkPairs_nodup (T / 2)⟩
  · intro h
    simp only [List.mem_cons] at h
    rcases h with hEq | hmem
    · have := (Prod.mk.inj hEq).1
      omega
    · have := bkPairs_mem_fst_le (T / 2) (0, 0) hmem
      omega
  · intro hmem
    have h := bkPairs_mem_fst_le (T / 2) (T, 0) hmem
    simp only at h
    omega

private theorem familyIndices_length (T : Nat) :
    (familyIndices T).length = 2 + (T / 2) * (T / 2 + 3) / 2 := by
  simp only [familyIndices, List.length_cons, bkPairs_length]
  omega

private theorem decodeS1_witnessCfg (T : Nat) (hT : 1 ≤ T) (p : Nat × Nat)
    (hp : p ∈ familyIndices T) :
    decodeS1 (reading1 T (witnessCfg T p)) = p := by
  simp only [familyIndices, List.mem_cons] at hp
  rcases hp with rfl | rfl | hmem
  · simp only [witnessCfg, ↓reduceIte]
    exact decodeS1_cfgOne0 T
  · have hne : T ≠ 0 := by omega
    simp only [witnessCfg, hne, ↓reduceIte]
    exact decodeS1_cfgZero T
  · have hb := bkPairs_mem_fst_le (T / 2) p hmem
    have hne0 : p.1 ≠ 0 := by omega
    have hneT : p.1 ≠ T := by omega
    simp only [witnessCfg, hne0, hneT, ↓reduceIte]
    exact decodeS1_cfgBK T p.1 p.2 hb.1 (by omega) hb.2.2

/-! ### Headline 2: Quadratic lower bound on single right-diagonal words -/

private theorem rule30_single_diag_witness_list (T : Nat) (hT : 1 ≤ T) :
    ∃ L : List (List Bool),
      L.Nodup ∧
      L.length = 2 + (T / 2) * (T / 2 + 3) / 2 ∧
      ∀ w ∈ L, w.length = T ∧ Rule30DiagonalWords.Realizable w := by
  let L := (familyIndices T).map (fun p => reading1 T (witnessCfg T p))
  have hnd : L.Nodup := by
    apply nodup_map_of_inj (fun p => reading1 T (witnessCfg T p)) (familyIndices_nodup T hT)
    intro a ha b hb hEq
    have da := decodeS1_witnessCfg T hT a ha
    have db := decodeS1_witnessCfg T hT b hb
    rw [hEq] at da
    exact da.symm.trans db
  have hlen : L.length = 2 + (T / 2) * (T / 2 + 3) / 2 := by
    simp [L, familyIndices_length]
  have hreal : ∀ w ∈ L, w.length = T ∧ Rule30DiagonalWords.Realizable w := by
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨p, _, rfl⟩
    exact ⟨reading1_length T _, realizable_reading1 T _⟩
  exact ⟨L, hnd, hlen, hreal⟩

/-- For every `T ≥ 1`, there is a duplicate-free list of `2 + (T / 2) * (T / 2 + 3) / 2`
length-`T` words satisfying `Rule30DiagonalWords.Realizable`, and therefore every covering list
`l` of all length-`T` realizable words satisfies `2 + (T / 2) * (T / 2 + 3) / 2 ≤ l.length`. -/
theorem rule30_single_diag_quadratic_lower_bound (T : Nat) (hT : 1 ≤ T) :
    (∃ L : List (List Bool),
      L.Nodup ∧
      L.length = 2 + (T / 2) * (T / 2 + 3) / 2 ∧
      ∀ w ∈ L, w.length = T ∧ Rule30DiagonalWords.Realizable w) ∧
    (∀ l : List (List Bool),
      (∀ w, Rule30DiagonalWords.Realizable w → w.length = T → w ∈ l) →
      2 + (T / 2) * (T / 2 + 3) / 2 ≤ l.length) := by
  obtain ⟨L, hnd, hlen, hreal⟩ := rule30_single_diag_witness_list T hT
  refine ⟨⟨L, hnd, hlen, hreal⟩, fun l hcov => ?_⟩
  have hsub : ∀ w ∈ L, w ∈ l := fun w hw => hcov w (hreal w hw).2 (hreal w hw).1
  have hle := length_le_of_subset hnd hsub
  omega

/-! ### Headline 3: Factor-of-2 lift and quadratic lower bound on adjacent pair-diagonal readings -/

private def prependBit (b0 : Bool) (y : Nat → Bool) : Nat → Bool
  | 0 => b0
  | j + 1 => y j

private theorem iterMap_T30_prependBit (b0 : Bool) (y : Nat → Bool) :
    ∀ t j, Nat.repeat T30 t (prependBit b0 y) (j + 1) = Nat.repeat T30 t y j
  | 0, _ => rfl
  | t + 1, j => by
    simp only [Nat.repeat, T30, rule]
    rw [iterMap_T30_prependBit b0 y t j,
        iterMap_T30_prependBit b0 y t (j + 1),
        iterMap_T30_prependBit b0 y t (j + 2)]

private theorem pairReading_prependBit_snd_aux (b0 : Bool) (y : Nat → Bool) :
    ∀ L s, (pairReading (extendRight (prependBit b0 y)) 0 s L).map Prod.snd =
      (List.range L).map (fun r => Nat.repeat T30 (s + r) y 0)
  | 0, _ => rfl
  | L + 1, s => by
    rw [pairReading_succ, List.map_cons, pairReading_prependBit_snd_aux b0 y L (s + 1)]
    have hhead : diag (extendRight (prependBit b0 y)) (0 + 1) s = Nat.repeat T30 s y 0 := by
      rw [show (0 : Int) + 1 = ((1 : Nat) : Int) from rfl, diag_extendRight,
          iterMap_T30_prependBit b0 y s 0]
    rw [hhead, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 1
    apply List.map_congr_left
    intro r _
    simp [Nat.add_assoc, Nat.add_comm 1 r]

private theorem pairReading_prependBit_snd (b0 : Bool) (y : Nat → Bool) (T : Nat) :
    (pairReading (extendRight (prependBit b0 y)) 0 0 T).map Prod.snd = reading1 T y := by
  rw [pairReading_prependBit_snd_aux b0 y T 0]
  simp [reading1]

private theorem pairReading_prependBit_head_fst (b0 : Bool) (y : Nat → Bool) (T : Nat)
    (hT : 1 ≤ T) :
    ((pairReading (extendRight (prependBit b0 y)) 0 0 T)[0]?.map Prod.fst) = some b0 := by
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [pairReading_succ]
  simp [diag, evol, extendRight, prependBit]

private noncomputable def pickRightCfg (w : List Bool) : Nat → Bool :=
  open Classical in
  if h : Realizable w then
    let x := Classical.choose h
    let hp := Classical.choose_spec h
    let p := Classical.choose hp
    let hs := Classical.choose_spec hp
    let s := Classical.choose hs
    fun k => diag x (p + (k : Int)) s
  else
    cfgZero

private theorem reading1_pickRightCfg {w : List Bool} (hw : Realizable w) :
    reading1 w.length (pickRightCfg w) = w := by
  unfold pickRightCfg
  simp only [hw, ↓reduceDIte]
  exact reading1_of_reads (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hw)))

private theorem pair_diag_factor_two_lift (T : Nat) (hT : 1 ≤ T) (L : List (List Bool))
    (hnd : L.Nodup) (hreal : ∀ w ∈ L, w.length = T ∧ Realizable w) :
    ∃ L2 : List (List (Bool × Bool)),
      L2.Nodup ∧
      L2.length = 2 * L.length ∧
      ∀ u ∈ L2, ∃ x p s, pairReading x p s T = u := by
  let f0 : List Bool → List (Bool × Bool) :=
    fun w => pairReading (extendRight (prependBit false (pickRightCfg w))) 0 0 T
  let f1 : List Bool → List (Bool × Bool) :=
    fun w => pairReading (extendRight (prependBit true (pickRightCfg w))) 0 0 T
  have hpick : ∀ w ∈ L, reading1 T (pickRightCfg w) = w := by
    intro w hw
    have ⟨hlen, hr⟩ := hreal w hw
    rw [← hlen]
    exact reading1_pickRightCfg hr
  have hnd0 : (L.map f0).Nodup := by
    apply nodup_map_of_inj f0 hnd
    intro a ha b hb hEq
    have hsnd := congrArg (List.map Prod.snd) hEq
    simp only [f0, pairReading_prependBit_snd, hpick a ha, hpick b hb] at hsnd
    exact hsnd
  have hnd1 : (L.map f1).Nodup := by
    apply nodup_map_of_inj f1 hnd
    intro a ha b hb hEq
    have hsnd := congrArg (List.map Prod.snd) hEq
    simp only [f1, pairReading_prependBit_snd, hpick a ha, hpick b hb] at hsnd
    exact hsnd
  have hdisj : ∀ u ∈ L.map f0, ∀ v ∈ L.map f1, u ≠ v := by
    intro u hu v hv hEq
    subst hEq
    rw [List.mem_map] at hu hv
    rcases hu with ⟨a, _, rfl⟩
    rcases hv with ⟨b, _, hEq⟩
    have hhd := congrArg (fun l => l[0]?.map Prod.fst) hEq
    simp only [f0, f1, pairReading_prependBit_head_fst false _ T hT,
      pairReading_prependBit_head_fst true _ T hT] at hhd
    cases hhd
  refine ⟨L.map f0 ++ L.map f1, List.nodup_append.mpr ⟨hnd0, hnd1, hdisj⟩, ?_, ?_⟩
  · simp [List.length_append, List.length_map]
    omega
  · intro u hu
    rw [List.mem_append] at hu
    rcases hu with h0 | h1
    · rw [List.mem_map] at h0
      rcases h0 with ⟨w, _, rfl⟩
      exact ⟨extendRight (prependBit false (pickRightCfg w)), 0, 0, rfl⟩
    · rw [List.mem_map] at h1
      rcases h1 with ⟨w, _, rfl⟩
      exact ⟨extendRight (prependBit true (pickRightCfg w)), 0, 0, rfl⟩

private theorem rule30_pair_diag_witness_list (T : Nat) (hT : 1 ≤ T) :
    ∃ L2 : List (List (Bool × Bool)),
      L2.Nodup ∧
      L2.length = 4 + (T / 2) * (T / 2 + 3) ∧
      ∀ u ∈ L2, ∃ x p s, Rule30LightSpeedEntropy.pairReading x p s T = u := by
  obtain ⟨L1, hnd1, hlen1, hreal1⟩ := rule30_single_diag_witness_list T hT
  obtain ⟨L2, hnd2, hlen2, hmem2⟩ := pair_diag_factor_two_lift T hT L1 hnd1 hreal1
  have hev := even_mul_add_three (T / 2)
  exact ⟨L2, hnd2, by omega, hmem2⟩

/-- For every `T ≥ 1`, any duplicate-free list `L` of length-`T` `Rule30DiagonalWords.Realizable`
words lifts to a duplicate-free list of `2 * L.length` length-`T` adjacent pair-diagonal readings
`Rule30LightSpeedEntropy.pairReading`. In particular, there is a duplicate-free list of
`4 + (T / 2) * (T / 2 + 3)` length-`T` pair readings, so every covering list `l` of
`pairReading x p s T` has length at least `4 + (T / 2) * (T / 2 + 3)`. -/
theorem rule30_pair_diag_quadratic_lower_bound (T : Nat) (hT : 1 ≤ T) :
    (∀ L : List (List Bool),
      L.Nodup →
      (∀ w ∈ L, w.length = T ∧ Rule30DiagonalWords.Realizable w) →
      ∃ L2 : List (List (Bool × Bool)),
        L2.Nodup ∧
        L2.length = 2 * L.length ∧
        ∀ u ∈ L2, ∃ x p s, Rule30LightSpeedEntropy.pairReading x p s T = u) ∧
    (∃ L2 : List (List (Bool × Bool)),
      L2.Nodup ∧
      L2.length = 4 + (T / 2) * (T / 2 + 3) ∧
      ∀ u ∈ L2, ∃ x p s, Rule30LightSpeedEntropy.pairReading x p s T = u) ∧
    (∀ l : List (List (Bool × Bool)),
      (∀ x p s, Rule30LightSpeedEntropy.pairReading x p s T ∈ l) →
      4 + (T / 2) * (T / 2 + 3) ≤ l.length) := by
  obtain ⟨L2, hnd2, hlen2, hmem2⟩ := rule30_pair_diag_witness_list T hT
  refine ⟨pair_diag_factor_two_lift T hT, ⟨L2, hnd2, hlen2, hmem2⟩, fun l hcov => ?_⟩
  have hsub : ∀ u ∈ L2, u ∈ l := by
    intro u hu
    rcases hmem2 u hu with ⟨x, p, s, rfl⟩
    exact hcov x p s
  have hle := length_le_of_subset hnd2 hsub
  omega

/-! ### Headline 4: Rule 135 bitwise-complement conjugacy and quadratic lower bounds -/

private theorem rule135_compl (a b c : Bool) :
    rule135 a b c = !rule (!a) (!b) (!c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem evol135_eq_not_evol (x : Int → Bool) :
    ∀ t p, evol135 x t p = !evol (fun q => !x q) t p
  | 0, p => by
    simp [evol135, evol]
  | t + 1, p => by
    show rule135 (evol135 x t (p - 1)) (evol135 x t p) (evol135 x t (p + 1)) =
      !rule (evol (fun q => !x q) t (p - 1)) (evol (fun q => !x q) t p)
        (evol (fun q => !x q) t (p + 1))
    rw [evol135_eq_not_evol x t (p - 1), evol135_eq_not_evol x t p,
        evol135_eq_not_evol x t (p + 1), rule135_compl]
    simp

private theorem diag135_eq_not_diag (x : Int → Bool) (p : Int) (t : Nat) :
    diag135 x p t = !diag (fun q => !x q) p t :=
  evol135_eq_not_evol x t (p + t)

private theorem not_not_cfg (x : Int → Bool) : (fun q => !(!x q)) = x := by
  funext q
  simp

private theorem map_not_involutive (w : List Bool) : (w.map (!·)).map (!·) = w := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [ih]

private theorem map_pairNot_involutive (w : List (Bool × Bool)) :
    (w.map (fun ab => (!ab.1, !ab.2))).map (fun ab => (!ab.1, !ab.2)) = w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨a1, a2⟩
    simp [ih]

private theorem realizable135_iff (w : List Bool) :
    Realizable135 w ↔ Realizable (w.map (!·)) := by
  constructor
  · rintro ⟨x, p, s, hr⟩
    refine ⟨fun q => !x q, p, s, fun t ht => ?_⟩
    rw [List.length_map] at ht
    have h1 := diag135_eq_not_diag x p (s + t)
    have h2 := hr t ht
    rw [h2] at h1
    have h3 : diag (fun q => !x q) p (s + t) = !w.getD t false := by
      cases hval : diag (fun q => !x q) p (s + t) <;> simp [hval] at h1 ⊢ <;> rw [h1] <;> rfl
    rw [h3]
    simp [List.getD_eq_getElem?_getD, ht]
  · rintro ⟨x, p, s, hr⟩
    refine ⟨fun q => !x q, p, s, fun t ht => ?_⟩
    rw [diag135_eq_not_diag, not_not_cfg, hr t (by simp [ht])]
    simp [List.getD_eq_getElem?_getD, ht]

private theorem pr_diag135_eq_map (x : Int → Bool) (p : Int) :
    ∀ L s, pairReading135 x p s L =
      (pairReading (fun q => !x q) p s L).map (fun ab => (!ab.1, !ab.2))
  | 0, _ => rfl
  | L + 1, s => by
    show (diag135 x (p + ((0 : Nat) : Int)) s, diag135 x (p + ((1 : Nat) : Int)) s) ::
        pairReading135 x p (s + 1) L =
      (!diag (fun q => !x q) (p + ((0 : Nat) : Int)) s,
       !diag (fun q => !x q) (p + ((1 : Nat) : Int)) s) ::
        (pairReading (fun q => !x q) p (s + 1) L).map (fun ab => (!ab.1, !ab.2))
    rw [diag135_eq_not_diag, diag135_eq_not_diag, pr_diag135_eq_map x p L (s + 1)]

/-- Bitwise-complement conjugacy between bi-infinite Rule 135 (`evol135`, built from
`Rule30WhiteSeed.rule135`) and Rule 30 (`Rule30Realization.evol`), together with the resulting
quadratic lower bounds `2 + (T / 2) * (T / 2 + 3) / 2` on length-`T` `Realizable135` words and
`4 + (T / 2) * (T / 2 + 3)` on length-`T` adjacent pair readings `pairReading135` for all
`T ≥ 1`. -/
theorem rule135_conjugacy_and_quadratic_lower_bounds :
    (∀ (x : Int → Bool) (t : Nat) (p : Int), evol135 x t p = !evol (fun q => !x q) t p) ∧
    (∀ w : List Bool, Realizable135 w ↔ Rule30DiagonalWords.Realizable (w.map (!·))) ∧
    (∀ (x : Int → Bool) (p : Int) (s L : Nat),
      pairReading135 x p s L =
        (Rule30LightSpeedEntropy.pairReading (fun q => !x q) p s L).map
          (fun ab => (!ab.1, !ab.2))) ∧
    (∀ T, 1 ≤ T →
      (∃ L : List (List Bool),
        L.Nodup ∧
        L.length = 2 + (T / 2) * (T / 2 + 3) / 2 ∧
        ∀ w ∈ L, w.length = T ∧ Realizable135 w) ∧
      (∀ l : List (List Bool),
        (∀ w, Realizable135 w → w.length = T → w ∈ l) →
        2 + (T / 2) * (T / 2 + 3) / 2 ≤ l.length)) ∧
    (∀ T, 1 ≤ T →
      (∃ L2 : List (List (Bool × Bool)),
        L2.Nodup ∧
        L2.length = 4 + (T / 2) * (T / 2 + 3) ∧
        ∀ u ∈ L2, ∃ x p s, pairReading135 x p s T = u) ∧
      (∀ l : List (List (Bool × Bool)),
        (∀ x p s, pairReading135 x p s T ∈ l) →
        4 + (T / 2) * (T / 2 + 3) ≤ l.length)) := by
  refine ⟨evol135_eq_not_evol, realizable135_iff, fun x p s L => pr_diag135_eq_map x p L s, ?_, ?_⟩
  · intro T hT
    obtain ⟨L, hnd, hlen, hreal⟩ := rule30_single_diag_witness_list T hT
    let L' := L.map (List.map (!·))
    have hnd' : L'.Nodup := by
      apply nodup_map_of_inj (List.map (!·)) hnd
      intro a _ b _ hEq
      have := congrArg (List.map (!·)) hEq
      rwa [map_not_involutive, map_not_involutive] at this
    have hlen' : L'.length = 2 + (T / 2) * (T / 2 + 3) / 2 := by
      simp [L', hlen]
    have hreal' : ∀ w ∈ L', w.length = T ∧ Realizable135 w := by
      intro w hw
      rw [List.mem_map] at hw
      rcases hw with ⟨u, hu, rfl⟩
      refine ⟨by simp [(hreal u hu).1], ?_⟩
      rw [realizable135_iff, map_not_involutive]
      exact (hreal u hu).2
    refine ⟨⟨L', hnd', hlen', hreal'⟩, fun l hcov => ?_⟩
    have hsub : ∀ w ∈ L', w ∈ l := fun w hw => hcov w (hreal' w hw).2 (hreal' w hw).1
    have hle := length_le_of_subset hnd' hsub
    omega
  · intro T hT
    obtain ⟨L2, hnd2, hlen2, hmem2⟩ := rule30_pair_diag_witness_list T hT
    let flipPair : List (Bool × Bool) → List (Bool × Bool) := List.map (fun ab => (!ab.1, !ab.2))
    let L2' := L2.map flipPair
    have hnd2' : L2'.Nodup := by
      apply nodup_map_of_inj flipPair hnd2
      intro a _ b _ hEq
      have hff := congrArg flipPair hEq
      dsimp only [flipPair] at hff
      rwa [map_pairNot_involutive, map_pairNot_involutive] at hff
    have hlen2' : L2'.length = 4 + (T / 2) * (T / 2 + 3) := by
      simp [L2', hlen2]
    have hmem2' : ∀ u ∈ L2', ∃ x p s, pairReading135 x p s T = u := by
      intro u hu
      rw [List.mem_map] at hu
      rcases hu with ⟨v, hv, rfl⟩
      rcases hmem2 v hv with ⟨x, p, s, rfl⟩
      refine ⟨fun q => !x q, p, s, ?_⟩
      rw [pr_diag135_eq_map, not_not_cfg]
    refine ⟨⟨L2', hnd2', hlen2', hmem2'⟩, fun l hcov => ?_⟩
    have hsub : ∀ u ∈ L2', u ∈ l := by
      intro u hu
      rcases hmem2' u hu with ⟨x, p, s, rfl⟩
      exact hcov x p s
    have hle := length_le_of_subset hnd2' hsub
    omega

end Ruliology.CellularAutomata.Rule30LightSpeedQuadraticLowerBound
