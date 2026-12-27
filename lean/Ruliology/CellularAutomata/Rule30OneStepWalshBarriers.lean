module

public import Ruliology.CellularAutomata.Rule30BulkStationaryDensity
public import Ruliology.CellularAutomata.Rule30Certificates.OneStepWalsh
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30FixedWalsh
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# One-step Walsh coboundaries, degree raising, and finite-window barriers for Rule 30

`Rule30Prize.Problem2` asks whether black cells occur with asymptotic density `1/2` in the
center column of Rule 30 started from a single black cell. Problem 2 remains open. For any
local integer potential `psi` on `[0, m - 1]` and scale `S`, the one-step coboundary
`O(x) = S * spin (x 0) + psi (stepCfg x) - psi x` is supported on `[-1, m]`. This module proves:

- General equivalence and correlation reduction (`scoreLittleO_iff_problem2_of_coboundary`,
  `problem2_of_coboundary_correlations`): Problem 2 holds iff the partial sums of `O` along the
  single-seed trajectory are `o(n)`, and holds whenever all spatial spin products of weight at least
  `d` on `[-1, m]` sum to `o(n)` once all lower-order coefficients vanish.
- Single-layer impossibility (`order_four_potential_z0_walsh_zero`,
  `no_single_layer_order_four_coboundary`): for every width `m`, nonzero scale `S`, and right-tail
  function `g0`, no potential `spin (x 0) * g0 (x 1 .. x m)` cancels all Walsh coefficients of
  weight below `4`.
- Sparse monomial degree raising (`sparse_monomial_degree_raising`,
  `adjacent_pair_step_decomposition`): for every nonempty site list `S` with consecutive gaps at
  least `3`, an explicit single-monomial potential lifts `chi_S` to a Walsh polynomial supported on
  masks of weight at least `|S| + 1`; an adjacent pair admits a four-term weight `>= 2` step
  decomposition.
- Finite-window pointwise barriers (`single_column_coboundary_barrier`,
  `periodic_torus_coboundary_barrier`, `pointwise_coboundary_density_barriers`): for every width
  `m` and potential `psi`, full-line Rule 30 trajectories realize permanently white (density `0`)
  and permanently black (density `1`) center columns with linear coboundary growth, and the
  5-periodic torus of `Rule30BulkStationaryDensity.periodicRow` has density `3/5` on every column
  with coboundary drift `-S` per five steps.
- Certified witnesses from `Rule30Certificates.OneStepWalsh`: `psi4` on `[0, 6]` at scale `1`
  gives a 9-site order-4 observable with telescoping bound `24` (`nine_site_order_four_*`), and
  `psi5` on `[0, 8]` at scale `2` gives an 11-site order-5 observable with telescoping bound `106`
  (`eleven_site_order_five_*`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OneStepWalshBarriers

open Rule30Jen Rule30Prize Rule30Realization
open Rule30CurtisHedlundShift (stepCfg)
open Rule30FixedWalsh (spin timeSum centerSpin center_count)
open Rule30BulkStationaryDensity (torusCell periodicRow torus_realized)

/-! ## 1. Evaluation laws for `Vec`, pullback, and Walsh-Fourier coefficients -/

private theorem minVal_le_eval : {w : Nat} → (v : Vec w) → (row : Int → Bool) → (off : Int) →
    Vec.minVal v ≤ Vec.eval v row off
  | 0, .leaf _, _, _ => Int.le_refl _
  | _ + 1, .node l r, row, off => by
    simp only [Vec.minVal, Vec.eval]
    cases row off
    · exact Int.le_trans (Int.min_le_left _ _) (minVal_le_eval l row (off + 1))
    · exact Int.le_trans (Int.min_le_right _ _) (minVal_le_eval r row (off + 1))

private theorem eval_le_maxVal : {w : Nat} → (v : Vec w) → (row : Int → Bool) → (off : Int) →
    Vec.eval v row off ≤ Vec.maxVal v
  | 0, .leaf _, _, _ => Int.le_refl _
  | _ + 1, .node l r, row, off => by
    simp only [Vec.maxVal, Vec.eval]
    cases row off
    · exact Int.le_trans (eval_le_maxVal l row (off + 1)) (Int.le_max_left _ _)
    · exact Int.le_trans (eval_le_maxVal r row (off + 1)) (Int.le_max_right _ _)

private theorem eval_add : {w : Nat} → (u v : Vec w) → (row : Int → Bool) → (off : Int) →
    Vec.eval (Vec.add u v) row off = Vec.eval u row off + Vec.eval v row off
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, row, off => by
    simp only [Vec.add, Vec.eval]
    cases row off
    · exact eval_add l1 l2 row (off + 1)
    · exact eval_add r1 r2 row (off + 1)

private theorem eval_sub : {w : Nat} → (u v : Vec w) → (row : Int → Bool) → (off : Int) →
    Vec.eval (Vec.sub u v) row off = Vec.eval u row off - Vec.eval v row off
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, row, off => by
    simp only [Vec.sub, Vec.eval]
    cases row off
    · exact eval_sub l1 l2 row (off + 1)
    · exact eval_sub r1 r2 row (off + 1)

private theorem eval_neg : {w : Nat} → (v : Vec w) → (row : Int → Bool) → (off : Int) →
    Vec.eval (Vec.neg v) row off = -Vec.eval v row off
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .node l r, row, off => by
    simp only [Vec.neg, Vec.eval]
    cases row off
    · exact eval_neg l row (off + 1)
    · exact eval_neg r row (off + 1)

private theorem eval_padRight : {w : Nat} → (v : Vec w) → (row : Int → Bool) → (off : Int) →
    Vec.eval (padRight v) row off = Vec.eval v row off
  | 0, .leaf _, row, off => by
    simp only [padRight, Vec.eval]
    cases row off <;> rfl
  | _ + 1, .node l r, row, off => by
    simp only [padRight, Vec.eval]
    cases row off
    · exact eval_padRight l row (off + 1)
    · exact eval_padRight r row (off + 1)

private theorem eval_padLeft {w : Nat} (v : Vec w) (row : Int → Bool) (off : Int) :
    Vec.eval (padLeft v) row off = Vec.eval v row (off + 1) := by
  simp only [padLeft, Vec.eval]
  cases row off <;> rfl

/-- A constant vector tree evaluates to `c` on every configuration and offset. -/
theorem eval_constVec : (w : Nat) → (c : Int) → (row : Int → Bool) → (off : Int) →
    Vec.eval (constVec w c) row off = c
  | 0, _, _, _ => rfl
  | w + 1, c, row, off => by
    simp only [constVec, Vec.eval]
    cases row off <;> exact eval_constVec w c row (off + 1)

private theorem eval_spin0Vec (S : Int) (m : Nat) (row : Int → Bool) :
    Vec.eval (spin0Vec S m) row (-1) = S * spin (row 0) := by
  rw [spin0Vec, eval_padLeft, show (-1 : Int) + 1 = 0 by omega]
  simp only [Vec.eval, spin]
  cases row 0
  · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : Int) + 1 = 1 by omega,
      eval_constVec, Int.mul_one]
  · simp only [↓reduceIte, show (0 : Int) + 1 = 1 by omega,
      eval_constVec, Int.mul_neg, Int.mul_one]

private theorem eval_pullStepAux :
    {m : Nat} → (psi : Vec m) → (row : Int → Bool) → (off : Int) →
    Vec.eval (pullStepAux psi (row (off - 1)) (row off)) row (off + 1) =
      Vec.eval psi (stepCfg row) off
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .node l r, row, off => by
    simp only [pullStepAux, Vec.eval, stepCfg]
    by_cases h : row (off + 1) = true
    · simp only [h, ↓reduceIte]
      have ih :=
        eval_pullStepAux (if rule (row (off - 1)) (row off) true then r else l) row (off + 1)
      rw [show off + 1 - 1 = off by omega, h] at ih
      rw [ih]
      cases hr : rule (row (off - 1)) (row off) true <;> simp
    · have hf : row (off + 1) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have ih :=
        eval_pullStepAux (if rule (row (off - 1)) (row off) false then r else l) row (off + 1)
      rw [show off + 1 - 1 = off by omega, hf] at ih
      rw [ih]
      cases hr : rule (row (off - 1)) (row off) false <;> simp

private theorem eval_pullStep {m : Nat} (psi : Vec m) (row : Int → Bool) :
    Vec.eval (pullStep psi) row (-1) = Vec.eval psi (stepCfg row) 0 := by
  simp only [pullStep, Vec.eval]
  cases hm : row (-1) <;> cases h0 : row 0
  · have h := eval_pullStepAux psi row 0
    rw [show (0 : Int) - 1 = -1 by omega, hm, h0] at h
    simpa [show (-1 : Int) + 1 = 0 by omega, h0] using h
  · have h := eval_pullStepAux psi row 0
    rw [show (0 : Int) - 1 = -1 by omega, hm, h0] at h
    simpa [show (-1 : Int) + 1 = 0 by omega, h0] using h
  · have h := eval_pullStepAux psi row 0
    rw [show (0 : Int) - 1 = -1 by omega, hm, h0] at h
    simpa [show (-1 : Int) + 1 = 0 by omega, h0] using h
  · have h := eval_pullStepAux psi row 0
    rw [show (0 : Int) - 1 = -1 by omega, hm, h0] at h
    simpa [show (-1 : Int) + 1 = 0 by omega, h0] using h

/-- Evaluating `coboundaryVec S psi` at `-1` yields `S * spin (x 0) + psi (stepCfg x) - psi x`. -/
theorem eval_coboundaryVec {m : Nat} (S : Int) (psi : Vec m) (row : Int → Bool) :
    Vec.eval (coboundaryVec S psi) row (-1) =
      S * spin (row 0) + Vec.eval psi (stepCfg row) 0 - Vec.eval psi row 0 := by
  rw [coboundaryVec, eval_sub, eval_add, eval_spin0Vec, eval_pullStep,
    eval_padLeft, show (-1 : Int) + 1 = 0 by omega, eval_padRight]

/-- Number of sites in `[off, off + w)` selected by `mask`. -/
def maskWeight : (w : Nat) → (Int → Bool) → Int → Nat
  | 0, _, _ => 0
  | w + 1, mask, off => (if mask off then 1 else 0) + maskWeight w mask (off + 1)

/-- Unnormalized Walsh-Fourier coefficient `sum_{x in {0,1}^w} chi_mask(x) * v(x)`. -/
def walshInner : {w : Nat} → Vec w → (Int → Bool) → Int → Int
  | 0, .leaf v, _, _ => v
  | _ + 1, .node l r, mask, off =>
    walshInner l mask (off + 1) +
      (if mask off then -1 else 1) * walshInner r mask (off + 1)

/-- Evaluating the fast Walsh–Hadamard transform matches `walshInner`. -/
theorem eval_fwht_eq_walshInner :
    {w : Nat} → (v : Vec w) → (mask : Int → Bool) → (off : Int) →
    Vec.eval (Vec.fwht v) mask off = walshInner v mask off
  | 0, .leaf _, _, _ => rfl
  | _ + 1, .node l r, mask, off => by
    simp only [Vec.fwht, Vec.eval, walshInner]
    cases hm : mask off
    · rw [eval_add, eval_fwht_eq_walshInner l mask (off + 1),
        eval_fwht_eq_walshInner r mask (off + 1)]
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · rw [eval_sub, eval_fwht_eq_walshInner l mask (off + 1),
        eval_fwht_eq_walshInner r mask (off + 1)]
      simp only [↓reduceIte]; omega

private theorem eval_eq_zero_of_allLowZero : (d : Nat) → {w : Nat} → (f : Vec w) →
    (mask : Int → Bool) → (off : Int) →
    allLowZero d f = true → maskWeight w mask off < d → Vec.eval f mask off = 0
  | 0, _, _, _, _, _, hlt => by omega
  | _ + 1, 0, .leaf v, _, _, hall, _ => by
    simpa [allLowZero, Vec.eval] using hall
  | d + 1, _ + 1, .node l r, mask, off, hall, hlt => by
    simp only [allLowZero, Bool.and_eq_true] at hall
    simp only [Vec.eval, maskWeight] at hlt ⊢
    cases hm : mask off
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hlt ⊢
      exact eval_eq_zero_of_allLowZero (d + 1) l mask (off + 1) hall.1 hlt
    · simp only [hm, ↓reduceIte] at hlt ⊢
      exact eval_eq_zero_of_allLowZero d r mask (off + 1) hall.2 (by omega)

/-- Passing `allLowZero d` on `Vec.fwht v` implies vanishing of every Walsh coefficient below `d`. -/
theorem walshInner_eq_zero_of_allLowZero {w d : Nat} (v : Vec w)
    (hall : allLowZero d (Vec.fwht v) = true) (mask : Int → Bool) (off : Int)
    (hw : maskWeight w mask off < d) : walshInner v mask off = 0 := by
  rw [← eval_fwht_eq_walshInner]
  exact eval_eq_zero_of_allLowZero d (Vec.fwht v) mask off hall hw

/-! ## 2. Exact Walsh inversion and finite correlation polynomials -/

/-- Product of `spin (row p)` over a list of site indices. -/
def spinProd (sites : List Int) (row : Int → Bool) : Int :=
  sites.foldr (fun p acc => spin (row p) * acc) 1

/-- Finite linear combination of spin products. -/
abbrev WalshPoly := List (Int × List Int)

/-- Evaluate a `WalshPoly` on a configuration `row`. -/
def WalshPoly.eval (P : WalshPoly) (row : Int → Bool) : Int :=
  P.foldr (fun t acc => t.1 * spinProd t.2 row + acc) 0

/-- Evaluation of a concatenated `WalshPoly` equals the sum of evaluations. -/
theorem eval_walshPoly_append (P Q : WalshPoly) (row : Int → Bool) :
    WalshPoly.eval (P ++ Q) row = WalshPoly.eval P row + WalshPoly.eval Q row := by
  induction P with
  | nil => simp [WalshPoly.eval]
  | cons t rest ih =>
    simp only [List.cons_append, WalshPoly.eval, List.foldr_cons] at ih ⊢
    omega

private theorem eval_walshPoly_map_cons (p : Int) (P : WalshPoly) (row : Int → Bool) :
    WalshPoly.eval (P.map (fun t => (t.1, p :: t.2))) row =
      spin (row p) * WalshPoly.eval P row := by
  induction P with
  | nil => simp [WalshPoly.eval]
  | cons t rest ih =>
    simp only [List.map_cons, WalshPoly.eval, List.foldr_cons] at ih ⊢
    rw [ih]
    have hsp : spinProd (p :: t.2) row = spin (row p) * spinProd t.2 row := rfl
    rw [hsp]
    grind

/-- Strictly increasing list of integer site indices. -/
def StrictlyIncreasing : List Int → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p < q ∧ StrictlyIncreasing (q :: rest)

private theorem strictlyIncreasing_cons_of_bounds {p : Int} {s : List Int}
    (hs : StrictlyIncreasing s) (hb : ∀ q ∈ s, p < q) : StrictlyIncreasing (p :: s) := by
  cases s with
  | nil => trivial
  | cons q rest => exact ⟨hb q (by simp), hs⟩

/-- Every monomial in `P` has strictly increasing sites and Hamming weight at least `d`. -/
def PureOrderAtLeast (d : Nat) (P : WalshPoly) : Prop :=
  ∀ t ∈ P, StrictlyIncreasing t.2 ∧ d ≤ t.2.length

private def fullWalshEval : {w : Nat} → Vec w → (Int → Bool) → Int → Int
  | 0, .leaf v, _, _ => v
  | _ + 1, .node l r, row, off =>
    fullWalshEval l row (off + 1) + spin (row off) * fullWalshEval r row (off + 1)

private theorem fullWalshEval_add : {w : Nat} → (u v : Vec w) → (row : Int → Bool) → (off : Int) →
    fullWalshEval (Vec.add u v) row off = fullWalshEval u row off + fullWalshEval v row off
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, row, off => by
    simp only [Vec.add, fullWalshEval, fullWalshEval_add l1 l2, fullWalshEval_add r1 r2]
    grind

private theorem fullWalshEval_sub : {w : Nat} → (u v : Vec w) → (row : Int → Bool) → (off : Int) →
    fullWalshEval (Vec.sub u v) row off = fullWalshEval u row off - fullWalshEval v row off
  | 0, .leaf _, .leaf _, _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, row, off => by
    simp only [Vec.sub, fullWalshEval, fullWalshEval_sub l1 l2, fullWalshEval_sub r1 r2]
    grind

private theorem fullWalshEval_fwht : {w : Nat} → (v : Vec w) → (row : Int → Bool) → (off : Int) →
    fullWalshEval (Vec.fwht v) row off = (2 : Int) ^ w * Vec.eval v row off
  | 0, .leaf _, _, _ => by simp [Vec.fwht, fullWalshEval, Vec.eval]
  | w + 1, .node l r, row, off => by
    simp only [Vec.fwht, fullWalshEval, fullWalshEval_add, fullWalshEval_sub,
      fullWalshEval_fwht l, fullWalshEval_fwht r, Vec.eval, spin, Int.pow_succ]
    cases row off <;> grind

private def highOrderWalshSum : Nat → {w : Nat} → Vec w → (Int → Bool) → Int → Int
  | 0, _, f, row, off => fullWalshEval f row off
  | _ + 1, 0, .leaf _, _, _ => 0
  | d + 1, _ + 1, .node l r, row, off =>
    highOrderWalshSum (d + 1) l row (off + 1) +
      spin (row off) * highOrderWalshSum d r row (off + 1)

private theorem highOrderWalshSum_eq_full_of_allLowZero :
    (d : Nat) → {w : Nat} → (f : Vec w) → (row : Int → Bool) → (off : Int) →
    allLowZero d f = true → highOrderWalshSum d f row off = fullWalshEval f row off
  | 0, _, f, row, off, _ => by simp [highOrderWalshSum]
  | _ + 1, 0, .leaf v, _, _, hall => by
    have hv : v = 0 := by simpa [allLowZero] using hall
    simp [highOrderWalshSum, fullWalshEval, hv]
  | d + 1, _ + 1, .node l r, row, off, hall => by
    simp only [allLowZero, Bool.and_eq_true] at hall
    simp only [highOrderWalshSum, fullWalshEval]
    rw [highOrderWalshSum_eq_full_of_allLowZero (d + 1) l row (off + 1) hall.1,
      highOrderWalshSum_eq_full_of_allLowZero d r row (off + 1) hall.2]

private def walshCoeffList : Nat → {w : Nat} → Vec w → Int → WalshPoly
  | 0, 0, .leaf v, _ => [(v, [])]
  | 0, _ + 1, .node l r, off =>
    walshCoeffList 0 l (off + 1) ++
      (walshCoeffList 0 r (off + 1)).map (fun t => (t.1, off :: t.2))
  | _ + 1, 0, .leaf _, _ => []
  | d + 1, _ + 1, .node l r, off =>
    walshCoeffList (d + 1) l (off + 1) ++
      (walshCoeffList d r (off + 1)).map (fun t => (t.1, off :: t.2))

private theorem eval_walshCoeffList :
    (d : Nat) → {w : Nat} → (f : Vec w) → (row : Int → Bool) → (off : Int) →
    WalshPoly.eval (walshCoeffList d f off) row = highOrderWalshSum d f row off
  | 0, 0, .leaf v, _, _ => by
    simp [walshCoeffList, WalshPoly.eval, spinProd, highOrderWalshSum, fullWalshEval]
  | 0, _ + 1, .node l r, row, off => by
    rw [walshCoeffList, eval_walshPoly_append, eval_walshPoly_map_cons,
      eval_walshCoeffList 0 l row (off + 1), eval_walshCoeffList 0 r row (off + 1)]
    simp [highOrderWalshSum, fullWalshEval]
  | _ + 1, 0, .leaf _, _, _ => by simp [walshCoeffList, WalshPoly.eval, highOrderWalshSum]
  | d + 1, _ + 1, .node l r, row, off => by
    rw [walshCoeffList, eval_walshPoly_append, eval_walshPoly_map_cons,
      eval_walshCoeffList (d + 1) l row (off + 1), eval_walshCoeffList d r row (off + 1)]
    rfl

private theorem mem_walshCoeffList_spec :
    (d : Nat) → {w : Nat} → (f : Vec w) → (off : Int) → (t : Int × List Int) →
    t ∈ walshCoeffList d f off →
    StrictlyIncreasing t.2 ∧ d ≤ t.2.length ∧ t.2.length ≤ w ∧
      ∀ p ∈ t.2, off ≤ p ∧ p < off + w
  | 0, 0, .leaf _, _, t, ht => by
    simp [walshCoeffList] at ht
    subst ht
    simp [StrictlyIncreasing]
  | 0, w + 1, .node l r, off, t, ht => by
    rw [walshCoeffList, List.mem_append] at ht
    rcases ht with hl | hr
    · obtain ⟨hinc, _, hlen, hbd⟩ := mem_walshCoeffList_spec 0 l (off + 1) t hl
      exact ⟨hinc, Nat.zero_le _, by omega, fun p hp => by have := hbd p hp; omega⟩
    · rw [List.mem_map] at hr
      obtain ⟨t', ht', rfl⟩ := hr
      obtain ⟨hinc, _, hlen, hbd⟩ := mem_walshCoeffList_spec 0 r (off + 1) t' ht'
      refine ⟨strictlyIncreasing_cons_of_bounds hinc (fun q hq => by have := hbd q hq; omega),
        Nat.zero_le _, by simp; omega, fun p hp => ?_⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · omega
      · have := hbd p hp'; omega
  | _ + 1, 0, .leaf _, _, _, ht => by simp [walshCoeffList] at ht
  | d + 1, w + 1, .node l r, off, t, ht => by
    rw [walshCoeffList, List.mem_append] at ht
    rcases ht with hl | hr
    · obtain ⟨hinc, hlo, hhi, hbd⟩ := mem_walshCoeffList_spec (d + 1) l (off + 1) t hl
      exact ⟨hinc, hlo, by omega, fun p hp => by have := hbd p hp; omega⟩
    · rw [List.mem_map] at hr
      obtain ⟨t', ht', rfl⟩ := hr
      obtain ⟨hinc, hlo, hhi, hbd⟩ := mem_walshCoeffList_spec d r (off + 1) t' ht'
      refine ⟨strictlyIncreasing_cons_of_bounds hinc (fun q hq => by have := hbd q hq; omega),
        by simp; omega, by simp; omega, fun p hp => ?_⟩
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · omega
      · have := hbd p hp'; omega

/-! ## 3. Telescoping sums, `Problem2` equivalence, and correlation sufficiency -/

/-- Partial sum of `spin (c (s + k))` over `k < n`; for `c = center` this is `centerSpin s n`. -/
def spinSum (c : Nat → Bool) (s n : Nat) : Int :=
  timeSum (fun k => spin (c (s + k))) n

/-- Partial sum of a one-step coboundary observable along the trajectory starting from `x`. -/
def trajCoboundarySum {m : Nat} (S : Int) (psi : Vec m) (x : Int → Bool) (s n : Nat) : Int :=
  timeSum (fun k => Vec.eval (coboundaryVec S psi) (evol x (s + k)) (-1)) n

/-- A score sequence `score` is `o(n)` on initial intervals `[0, n)`. -/
def ScoreLittleO (score : Nat → Nat → Int) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n → k * (score 0 n).natAbs ≤ n

/-- Telescoping identity for `trajCoboundarySum` along any Rule 30 trajectory. -/
theorem trajCoboundarySum_telescope {m : Nat} (S : Int) (psi : Vec m) (x : Int → Bool)
    (s n : Nat) :
    trajCoboundarySum S psi x s n =
      S * spinSum (fun t => evol x t 0) s n +
        Vec.eval psi (evol x (s + n)) 0 - Vec.eval psi (evol x s) 0 := by
  induction n with
  | zero =>
    simp [trajCoboundarySum, spinSum, timeSum]
  | succ n ih =>
    simp only [trajCoboundarySum, spinSum, timeSum] at ih ⊢
    rw [ih, eval_coboundaryVec]
    have hstep : stepCfg (evol x (s + n)) = evol x (s + (n + 1)) := by
      funext p
      rw [show s + (n + 1) = (s + n) + 1 by omega]
      rfl
    rw [hstep]
    grind

/-- Uniform endpoint bound for `trajCoboundarySum` along any Rule 30 trajectory. -/
theorem trajCoboundarySum_bound {m : Nat} (S : Int) (psi : Vec m) (x : Int → Bool) (s n : Nat) :
    (trajCoboundarySum S psi x s n - S * spinSum (fun t => evol x t 0) s n).natAbs ≤
      (Vec.maxVal psi - Vec.minVal psi).toNat := by
  rw [trajCoboundarySum_telescope]
  have h1 := minVal_le_eval psi (evol x (s + n)) 0
  have h2 := eval_le_maxVal psi (evol x (s + n)) 0
  have h3 := minVal_le_eval psi (evol x s) 0
  have h4 := eval_le_maxVal psi (evol x s) 0
  omega

/-- For every width `m`, positive scale `S`, and potential `psi`, `Problem2` holds if and only if
the coboundary score along the single-seed trajectory is `o(n)`. -/
theorem scoreLittleO_iff_problem2_of_coboundary {m S : Nat} (hS : 0 < S) (psi : Vec m) :
    ScoreLittleO (trajCoboundarySum (S : Int) psi seed) ↔ Problem2 := by
  let C : Nat := (Vec.maxVal psi - Vec.minVal psi).toNat
  have hbd : ∀ n : Nat,
      (trajCoboundarySum (S : Int) psi seed 0 n - (S : Int) * centerSpin 0 n).natAbs ≤ C := by
    intro n
    have h := trajCoboundarySum_bound (S : Int) psi seed 0 n
    have heq : spinSum (fun t => evol seed t 0) 0 n = centerSpin 0 n := by
      congr 1
      funext t
      rw [evol_seed]
      rfl
    rwa [heq] at h
  have hdiff : ∀ n : Nat,
      (centerSpin 0 n).natAbs = (2 * (blackCount n : Int) - (n : Int)).natAbs := by
    intro n
    rw [center_count]
    omega
  constructor
  · intro h k hk
    obtain ⟨N0, hN0⟩ := h (2 * k) (by omega)
    refine ⟨max N0 (2 * k * C), fun n hn => ?_⟩
    have h1 := hN0 n (by omega)
    have h2 := hbd n
    have htri : S * (centerSpin 0 n).natAbs ≤
        (trajCoboundarySum (S : Int) psi seed 0 n).natAbs + C := by
      have : ((S : Int) * centerSpin 0 n).natAbs = S * (centerSpin 0 n).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      omega
    have hmul : k * (S * (centerSpin 0 n).natAbs) ≤
        k * (trajCoboundarySum (S : Int) psi seed 0 n).natAbs + k * C := by
      calc k * (S * (centerSpin 0 n).natAbs)
          ≤ k * ((trajCoboundarySum (S : Int) psi seed 0 n).natAbs + C) :=
            Nat.mul_le_mul_left k htri
        _ = k * (trajCoboundarySum (S : Int) psi seed 0 n).natAbs + k * C := Nat.mul_add ..
    have hSge : k * (centerSpin 0 n).natAbs ≤ k * (S * (centerSpin 0 n).natAbs) := by
      have := Nat.le_mul_of_pos_left (centerSpin 0 n).natAbs hS
      exact Nat.mul_le_mul_left k this
    have hhalf1 : 2 * (k * (trajCoboundarySum (S : Int) psi seed 0 n).natAbs) ≤ n := by
      simpa [Nat.mul_assoc] using h1
    have hhalf2 : 2 * (k * C) ≤ n := by
      have : 2 * k * C ≤ n := by omega
      simpa [Nat.mul_assoc] using this
    rw [← hdiff n]
    omega
  · intro h k hk
    obtain ⟨N0, hN0⟩ := h (2 * k * S) (Nat.mul_pos (Nat.mul_pos (by decide) hk) hS)
    refine ⟨max N0 (2 * k * C), fun n hn => ?_⟩
    have h1 := hN0 n (by omega)
    have h2 := hbd n
    have htri : (trajCoboundarySum (S : Int) psi seed 0 n).natAbs ≤
        S * (centerSpin 0 n).natAbs + C := by
      have : ((S : Int) * centerSpin 0 n).natAbs = S * (centerSpin 0 n).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      omega
    have hmul : k * (trajCoboundarySum (S : Int) psi seed 0 n).natAbs ≤
        k * S * (centerSpin 0 n).natAbs + k * C := by
      calc k * (trajCoboundarySum (S : Int) psi seed 0 n).natAbs
          ≤ k * (S * (centerSpin 0 n).natAbs + C) := Nat.mul_le_mul_left k htri
        _ = k * S * (centerSpin 0 n).natAbs + k * C := by rw [Nat.mul_add, Nat.mul_assoc]
    have hhalf1 : 2 * (k * S * (centerSpin 0 n).natAbs) ≤ n := by
      rw [hdiff n]
      simpa [Nat.mul_assoc] using h1
    have hhalf2 : 2 * (k * C) ≤ n := by
      have : 2 * k * C ≤ n := by omega
      simpa [Nat.mul_assoc] using this
    omega

private def polyL1 : WalshPoly → Nat
  | [] => 0
  | (c, _) :: rest => c.natAbs + polyL1 rest

private theorem timeSum_walshPoly_le (P : WalshPoly) (n : Nat) :
    (timeSum (fun t => WalshPoly.eval P (cell t)) n).natAbs ≤
      polyL1 P * P.foldr
        (fun t acc => max (timeSum (fun k => spinProd t.2 (cell k)) n).natAbs acc) 0 := by
  induction P with
  | nil =>
    have h0 : ∀ k, timeSum (fun _ => (0 : Int)) k = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [timeSum, ih]
    simp [WalshPoly.eval, polyL1, h0]
  | cons t rest ih =>
    have hsplit : ∀ k, timeSum (fun j => WalshPoly.eval (t :: rest) (cell j)) k =
        t.1 * timeSum (fun j => spinProd t.2 (cell j)) k +
          timeSum (fun j => WalshPoly.eval rest (cell j)) k := by
      intro k
      induction k with
      | zero => simp [timeSum]
      | succ k ihk =>
        have hstep : WalshPoly.eval (t :: rest) (cell k) =
            t.1 * spinProd t.2 (cell k) + WalshPoly.eval rest (cell k) := rfl
        simp only [timeSum] at ihk ⊢
        rw [ihk, hstep]
        grind
    rw [hsplit n]
    have hhead : (t.1 * timeSum (fun k => spinProd t.2 (cell k)) n).natAbs =
        t.1.natAbs * (timeSum (fun k => spinProd t.2 (cell k)) n).natAbs :=
      Int.natAbs_mul _ _
    let M1 := (timeSum (fun k => spinProd t.2 (cell k)) n).natAbs
    let M2 := rest.foldr
      (fun u acc => max (timeSum (fun k => spinProd u.2 (cell k)) n).natAbs acc) 0
    have hM1 : M1 ≤ max M1 M2 := Nat.le_max_left M1 M2
    have hM2 : M2 ≤ max M1 M2 := Nat.le_max_right M1 M2
    have hbound1 : t.1.natAbs * M1 ≤ t.1.natAbs * max M1 M2 := Nat.mul_le_mul_left _ hM1
    have hbound2 : polyL1 rest * M2 ≤ polyL1 rest * max M1 M2 := Nat.mul_le_mul_left _ hM2
    change (t.1 * timeSum (fun k => spinProd t.2 (cell k)) n +
        timeSum (fun k => WalshPoly.eval rest (cell k)) n).natAbs ≤
      (t.1.natAbs + polyL1 rest) * max M1 M2
    rw [Nat.add_mul]
    have htri := Int.natAbs_add_le
      (t.1 * timeSum (fun k => spinProd t.2 (cell k)) n)
      (timeSum (fun k => WalshPoly.eval rest (cell k)) n)
    rw [hhead] at htri
    exact Nat.le_trans htri (Nat.add_le_add hbound1 (Nat.le_trans ih hbound2))

/-- If all Walsh coefficients of weight `< d` vanish for `coboundaryVec S psi` and every spatial
spin product of weight `d` to `m + 2` on `[-1, m]` sums to `o(n)`, then `Problem2` holds. -/
theorem problem2_of_coboundary_correlations {m S d : Nat} (hS : 0 < S) (psi : Vec m)
    (hall : allLowZero d (Vec.fwht (coboundaryVec (S : Int) psi)) = true)
    (hcorr : ∀ A : List Int, StrictlyIncreasing A → d ≤ A.length → A.length ≤ m + 2 →
      (∀ p ∈ A, (-1 : Int) ≤ p ∧ p < (-1 : Int) + (m + 2 : Nat)) →
      ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
        k * (timeSum (fun t => spinProd A (cell t)) n).natAbs ≤ n) :
    Problem2 := by
  rw [← scoreLittleO_iff_problem2_of_coboundary hS psi]
  intro k hk
  let P := walshCoeffList d (Vec.fwht (coboundaryVec (S : Int) psi)) (-1)
  have hsum : ∀ n : Nat,
      timeSum (fun t => WalshPoly.eval P (cell t)) n =
        (2 : Int) ^ (m + 2) * trajCoboundarySum (S : Int) psi seed 0 n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [timeSum, Nat.zero_add, trajCoboundarySum] at ih ⊢
      rw [ih, eval_walshCoeffList,
        highOrderWalshSum_eq_full_of_allLowZero d _ _ (-1) hall,
        fullWalshEval_fwht]
      have hrow : cell n = evol seed n := funext (fun p => (evol_seed n p).symm)
      rw [hrow]
      grind
  have hall_list : ∀ Q : WalshPoly,
      (∀ t ∈ Q, StrictlyIncreasing t.2 ∧ d ≤ t.2.length ∧ t.2.length ≤ m + 2 ∧
        ∀ p ∈ t.2, (-1 : Int) ≤ p ∧ p < (-1 : Int) + (m + 2 : Nat)) →
      ∃ N : Nat, ∀ n : Nat, N ≤ n →
        k * polyL1 P * Q.foldr
          (fun t acc => max (timeSum (fun j => spinProd t.2 (cell j)) n).natAbs acc) 0 ≤ n := by
    intro Q
    induction Q with
    | nil =>
      intro _
      exact ⟨0, fun n _ => by simp⟩
    | cons t rest ih =>
      intro hQ
      have ht := hQ t (by simp)
      obtain ⟨N1, hN1⟩ :=
        hcorr t.2 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2 (max 1 (k * polyL1 P)) (by omega)
      obtain ⟨N2, hN2⟩ := ih (fun u hu => hQ u (by simp [hu]))
      refine ⟨max N1 N2, fun n hn => ?_⟩
      simp only [List.foldr_cons]
      rw [← Nat.mul_max_mul_left]
      have h1 : k * polyL1 P * (timeSum (fun j => spinProd t.2 (cell j)) n).natAbs ≤ n :=
        Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) (hN1 n (by omega))
      exact Nat.max_le.mpr ⟨h1, hN2 n (by omega)⟩
  obtain ⟨N, hN⟩ := hall_list P (fun t ht => mem_walshCoeffList_spec d _ (-1) t ht)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := timeSum_walshPoly_le P n
  rw [hsum n, Int.natAbs_mul] at h1
  have hpow : 1 ≤ ((2 : Int) ^ (m + 2)).natAbs := by
    have hp : (1 : Int) ≤ (2 : Int) ^ (m + 2) := by
      have : (0 : Int) < (2 : Int) ^ (m + 2) := Int.pow_pos (by decide)
      omega
    omega
  have hle : (trajCoboundarySum (S : Int) psi seed 0 n).natAbs ≤
      ((2 : Int) ^ (m + 2)).natAbs * (trajCoboundarySum (S : Int) psi seed 0 n).natAbs :=
    Nat.le_mul_of_pos_left _ hpow
  calc k * (trajCoboundarySum (S : Int) psi seed 0 n).natAbs
      ≤ k * (polyL1 P * P.foldr
          (fun t acc => max (timeSum (fun j => spinProd t.2 (cell j)) n).natAbs acc) 0) :=
        Nat.mul_le_mul_left k (Nat.le_trans hle h1)
    _ = k * polyL1 P * P.foldr
          (fun t acc => max (timeSum (fun j => spinProd t.2 (cell j)) n).natAbs acc) 0 := by
        rw [Nat.mul_assoc]
    _ ≤ n := hN n hn

/-! ## 4. Nine-site order-4 and eleven-site order-5 certified witnesses -/

/-- One-step 9-site order-4 coboundary score on the center column (window `[-1, 7]`, scale `1`). -/
def score4 (s n : Nat) : Int :=
  trajCoboundarySum 1 psi4 seed s n

/-- Every Walsh-Fourier coefficient of the 9-site observable of Hamming weight `< 4` vanishes. -/
theorem nine_site_order_four_low_walsh_zero (mask : Int → Bool)
    (hw : maskWeight 9 mask (-1) < 4) :
    walshInner (coboundaryVec 1 psi4) mask (-1) = 0 :=
  walshInner_eq_zero_of_allLowZero _ psi4_low_zero mask (-1) hw

/-- All-interval telescoping bound for `score4`: endpoint error is at most `24`. -/
theorem nine_site_order_four_telescoping (s n : Nat) :
    (score4 s n - centerSpin s n).natAbs ≤ 24 := by
  have h := trajCoboundarySum_bound 1 psi4 seed s n
  have heq : spinSum (fun t => evol seed t 0) s n = centerSpin s n := by
    congr 1; funext t; rw [evol_seed]; rfl
  rw [heq, Int.one_mul, psi4_max, psi4_min] at h
  exact h

/-- `Problem2` holds if and only if the 9-site order-4 coboundary score is `o(n)`. -/
theorem nine_site_order_four_iff_problem2 : ScoreLittleO score4 ↔ Problem2 :=
  scoreLittleO_iff_problem2_of_coboundary (by decide : 0 < 1) psi4

/-- If every spatial spin product on `[-1, 7]` of weight `4` to `9` sums to `o(n)`,
then `Problem2` holds. -/
theorem problem2_of_order_four_correlations_littleO
    (hcorr : ∀ A : List Int, StrictlyIncreasing A → 4 ≤ A.length → A.length ≤ 9 →
      (∀ p ∈ A, (-1 : Int) ≤ p ∧ p ≤ 7) →
      ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
        k * (timeSum (fun t => spinProd A (cell t)) n).natAbs ≤ n) :
    Problem2 :=
  problem2_of_coboundary_correlations (by decide : 0 < 1) psi4 psi4_low_zero
    (fun A hinc hlo hhi hbd => hcorr A hinc hlo hhi (fun p hp => by have := hbd p hp; omega))

/-- One-step 11-site order-5 coboundary score on the center column (`[-1, 9]`, scale `2`). -/
def score5 (s n : Nat) : Int :=
  trajCoboundarySum 2 psi5 seed s n

/-- Every Walsh-Fourier coefficient of the 11-site observable of Hamming weight `< 5` vanishes. -/
theorem eleven_site_order_five_low_walsh_zero (mask : Int → Bool)
    (hw : maskWeight 11 mask (-1) < 5) :
    walshInner (coboundaryVec 2 psi5) mask (-1) = 0 :=
  walshInner_eq_zero_of_allLowZero _ psi5_low_zero mask (-1) hw

/-- All-interval telescoping bound for `score5`: endpoint error is at most `106`. -/
theorem eleven_site_order_five_telescoping (s n : Nat) :
    (score5 s n - 2 * centerSpin s n).natAbs ≤ 106 := by
  have h := trajCoboundarySum_bound 2 psi5 seed s n
  have heq : spinSum (fun t => evol seed t 0) s n = centerSpin s n := by
    congr 1; funext t; rw [evol_seed]; rfl
  rw [heq, psi5_max, psi5_min] at h
  exact h

/-- `Problem2` holds if and only if the 11-site order-5 coboundary score is `o(n)`. -/
theorem eleven_site_order_five_iff_problem2 : ScoreLittleO score5 ↔ Problem2 :=
  scoreLittleO_iff_problem2_of_coboundary (by decide : 0 < 2) psi5

/-- If every spatial spin product on `[-1, 9]` of weight `5` to `11` sums to `o(n)`,
then `Problem2` holds. -/
theorem problem2_of_order_five_correlations_littleO
    (hcorr : ∀ A : List Int, StrictlyIncreasing A → 5 ≤ A.length → A.length ≤ 11 →
      (∀ p ∈ A, (-1 : Int) ≤ p ∧ p ≤ 9) →
      ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ n : Nat, N ≤ n →
        k * (timeSum (fun t => spinProd A (cell t)) n).natAbs ≤ n) :
    Problem2 :=
  problem2_of_coboundary_correlations (by decide : 0 < 2) psi5 psi5_low_zero
    (fun A hinc hlo hhi hbd => hcorr A hinc hlo hhi (fun p hp => by have := hbd p hp; omega))

/-! ## 5. Single-layer no-go theorem (all widths, order >= 4) -/

/-- `walshInner` distributes over pointwise vector addition. -/
theorem walshInner_add {w : Nat} (u v : Vec w) (mask : Int → Bool) (off : Int) :
    walshInner (Vec.add u v) mask off = walshInner u mask off + walshInner v mask off := by
  induction w generalizing off with
  | zero => cases u; cases v; rfl
  | succ w ih =>
    cases u with | node l1 r1 =>
    cases v with | node l2 r2 =>
    simp only [Vec.add, walshInner, ih]
    cases mask off <;> grind

/-- `walshInner` distributes over pointwise vector subtraction. -/
theorem walshInner_sub {w : Nat} (u v : Vec w) (mask : Int → Bool) (off : Int) :
    walshInner (Vec.sub u v) mask off = walshInner u mask off - walshInner v mask off := by
  induction w generalizing off with
  | zero => cases u; cases v; rfl
  | succ w ih =>
    cases u with | node l1 r1 =>
    cases v with | node l2 r2 =>
    simp only [Vec.sub, walshInner, ih]
    cases mask off <;> grind

private theorem walshInner_zero_off {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int)
    (h : ∀ p, off ≤ p → p < off + w → mask p = false) :
    walshInner v mask off = Vec.sum v := by
  induction w generalizing off with
  | zero => cases v; rfl
  | succ w ih =>
    cases v with | node l r =>
    simp only [walshInner, Vec.sum, h off (by omega) (by omega), Bool.false_eq_true, ↓reduceIte]
    rw [ih l (off + 1) (fun p h1 h2 => h p (by omega) (by omega)),
      ih r (off + 1) (fun p h1 h2 => h p (by omega) (by omega))]
    omega

private theorem walshInner_padLeft_false {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int)
    (h : mask off = false) :
    walshInner (padLeft v) mask off = 2 * walshInner v mask (off + 1) := by
  simp only [padLeft, walshInner, h, Bool.false_eq_true, ↓reduceIte]; omega

private theorem walshInner_padLeft_true {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int)
    (h : mask off = true) :
    walshInner (padLeft v) mask off = 0 := by
  simp only [padLeft, walshInner, h, ↓reduceIte]; omega

/-- Padding on the right doubles `walshInner` when the new site mask bit is `false`. -/
theorem walshInner_padRight {w : Nat} (v : Vec w) (mask : Int → Bool) (off : Int)
    (h : mask (off + w) = false) :
    walshInner (padRight v) mask off = 2 * walshInner v mask off := by
  induction w generalizing off with
  | zero =>
    cases v with | leaf x =>
    simp only [padRight, walshInner]
    have h0 : mask off = false := by simpa using h
    rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | succ w ih =>
    cases v with | node l r =>
    simp only [padRight, walshInner]
    have h' : mask (off + 1 + w) = false := by
      have : off + 1 + w = off + (w + 1) := by omega
      rwa [this]
    rw [ih l (off + 1) h', ih r (off + 1) h']
    cases mask off <;> grind

private theorem sum_pullStepAux_pair :
    {m : Nat} → (u : Vec m) →
    Vec.sum (pullStepAux u false false) + Vec.sum (pullStepAux u false true) +
      Vec.sum (pullStepAux u true false) + Vec.sum (pullStepAux u true true) =
    4 * Vec.sum u
  | 0, .leaf v => by simp [pullStepAux, Vec.sum]; omega
  | _ + 1, .node l r => by
    have ihl := sum_pullStepAux_pair l
    have ihr := sum_pullStepAux_pair r
    simp only [pullStepAux, Vec.sum, rule, Bool.or_false, Bool.or_true,
      Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true]
    omega

private theorem walshInner_spin0Vec_zero (S : Int) (m : Nat) :
    walshInner (spin0Vec S m) (fun p => p == 0) (-1) = 2 * ((2 : Int) ^ m) * (2 * S) := by
  rw [spin0Vec, walshInner_padLeft_false _ _ (-1) (by decide)]
  simp only [walshInner, show (-1 : Int) + 1 = 0 by omega, show (0 : Int) + 1 = 1 by omega,
    show ((0 : Int) == 0) = true by decide, ↓reduceIte]
  rw [walshInner_zero_off (constVec m S) _ 1 (fun p h1 _ => by simp; omega),
    walshInner_zero_off (constVec m (-S)) _ 1 (fun p h1 _ => by simp; omega)]
  have hsum : ∀ (k : Nat) (c : Int), Vec.sum (constVec k c) = (2 : Int) ^ k * c := by
    intro k c
    induction k with
    | zero => simp [constVec, Vec.sum]
    | succ k ih => simp only [constVec, Vec.sum, ih, Int.pow_succ]; grind
  rw [hsum m S, hsum m (-S)]
  grind

private theorem walshInner_spin0Vec_at_minus1 (S : Int) (m : Nat) (mask : Int → Bool)
    (hm : mask (-1) = true) :
    walshInner (spin0Vec S m) mask (-1) = 0 :=
  walshInner_padLeft_true _ mask (-1) hm

private theorem maskWeight_le_of_support : (w : Nat) → (mask : Int → Bool) → (off : Int) →
    (s : List Int) → (∀ p, off ≤ p → p < off + w → mask p = true → p ∈ s) →
    maskWeight w mask off ≤ s.length := by
  intro w mask off s hsub
  induction w generalizing off s with
  | zero => simp [maskWeight]
  | succ w ih =>
    simp only [maskWeight]
    cases hm : mask off
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih (off + 1) s (fun p h1 h2 hp => hsub p (by omega) (by omega) hp)
    · have hmem : off ∈ s := hsub off (by omega) (by omega) hm
      have hrest := ih (off + 1) (s.erase off) (fun p h1 h2 hp => by
        have hpm := hsub p (by omega) (by omega) hp
        exact (List.mem_erase_of_ne (by omega)).mpr hpm)
      have hlen : (s.erase off).length + 1 = s.length := by
        have := List.length_erase_of_mem hmem
        have hpos : 0 < s.length := List.length_pos_of_mem hmem
        omega
      simp only [↓reduceIte]
      omega

private def mask0 (p : Int) : Bool := p == 0
private def maskM1 (p : Int) : Bool := p == -1
private def maskM10 (p : Int) : Bool := p == -1 || p == 0
private def maskM11 (p : Int) : Bool := p == -1 || p == 1
private def maskM101 (p : Int) : Bool := p == -1 || p == 0 || p == 1

/-- Any potential `psi` on `[0, m]` whose one-step coboundary annihilates all Walsh orders `< 4`
must have zero `z_0`-coefficient. -/
theorem order_four_potential_z0_walsh_zero {m : Nat} (S : Int) (psi : Vec (m + 1))
    (hvan : ∀ mask : Int → Bool, maskWeight (m + 3) mask (-1) < 4 →
      walshInner (coboundaryVec S psi) mask (-1) = 0) :
    walshInner psi (fun p => p == 0) 0 = 0 := by
  have hm1 := hvan maskM1 (by
    have hle := maskWeight_le_of_support (m + 3) maskM1 (-1) [-1] (fun p _ _ hp => by
      simp [maskM1] at hp; simp [hp])
    simp only [List.length_cons, List.length_nil] at hle; omega)
  have hm10 := hvan maskM10 (by
    have hle := maskWeight_le_of_support (m + 3) maskM10 (-1) [-1, 0] (fun p _ _ hp => by
      simp [maskM10] at hp; simp [hp])
    simp only [List.length_cons, List.length_nil] at hle; omega)
  have hm11 := hvan maskM11 (by
    have hle := maskWeight_le_of_support (m + 3) maskM11 (-1) [-1, 1] (fun p _ _ hp => by
      simp [maskM11] at hp; simp [hp])
    simp only [List.length_cons, List.length_nil] at hle; omega)
  have hm101 := hvan maskM101 (by
    have hle := maskWeight_le_of_support (m + 3) maskM101 (-1) [-1, 0, 1] (fun p _ _ hp => by
      simp [maskM101] at hp; rcases hp with (rfl | rfl) | rfl <;> simp)
    simp only [List.length_cons, List.length_nil] at hle; omega)
  have hcomb : -walshInner (coboundaryVec S psi) maskM1 (-1) +
      walshInner (coboundaryVec S psi) maskM10 (-1) +
      walshInner (coboundaryVec S psi) maskM11 (-1) +
      walshInner (coboundaryVec S psi) maskM101 (-1) = 0 := by omega
  have hpull : -walshInner (pullStep psi) maskM1 (-1) +
      walshInner (pullStep psi) maskM10 (-1) +
      walshInner (pullStep psi) maskM11 (-1) +
      walshInner (pullStep psi) maskM101 (-1) = 8 * walshInner psi (fun p => p == 0) 0 := by
    cases psi with | node f0 f1 =>
    have hf0 := sum_pullStepAux_pair f0
    have hf1 := sum_pullStepAux_pair f1
    have hzero_tail : ∀ (u : Vec m) (mk : Int → Bool),
        (∀ p, 2 ≤ p → mk p = false) → walshInner u mk 2 = Vec.sum u :=
      fun u mk h => walshInner_zero_off u mk 2 (fun p h1 _ => h p h1)
    have h0_eq : walshInner (.node f0 f1) (fun p => p == 0) 0 = Vec.sum f0 - Vec.sum f1 := by
      simp only [walshInner, show (0 : Int) + 1 = 1 by omega,
        show ((0 : Int) == 0) = true by decide, ↓reduceIte]
      rw [walshInner_zero_off f0 _ 1 (fun p h1 _ => by simp; omega),
        walshInner_zero_off f1 _ 1 (fun p h1 _ => by simp; omega)]
      omega
    rw [h0_eq]
    simp only [pullStep, pullStepAux, walshInner,
      show (-1 : Int) + 1 = 0 by omega, show (0 : Int) + 1 = 1 by omega,
      show (1 : Int) + 1 = 2 by omega,
      maskM1, maskM10, maskM11, maskM101, rule,
      show ((-1 : Int) == -1) = true by decide,
      show ((-1 : Int) == 0) = false by decide,
      show ((-1 : Int) == 1) = false by decide,
      show ((0 : Int) == -1) = false by decide,
      show ((0 : Int) == 0) = true by decide,
      show ((0 : Int) == 1) = false by decide,
      show ((1 : Int) == -1) = false by decide,
      show ((1 : Int) == 0) = false by decide,
      show ((1 : Int) == 1) = true by decide,
      Bool.or_false, Bool.or_true,
      Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true]
    have ht1 : ∀ (u : Vec m), walshInner u maskM1 2 = Vec.sum u :=
      fun u => hzero_tail u _ (fun p hp => by simp [maskM1]; omega)
    have ht2 : ∀ (u : Vec m), walshInner u maskM10 2 = Vec.sum u :=
      fun u => hzero_tail u _ (fun p hp => by simp [maskM10]; omega)
    have ht3 : ∀ (u : Vec m), walshInner u maskM11 2 = Vec.sum u :=
      fun u => hzero_tail u _ (fun p hp => by simp [maskM11]; omega)
    have ht4 : ∀ (u : Vec m), walshInner u maskM101 2 = Vec.sum u :=
      fun u => hzero_tail u _ (fun p hp => by simp [maskM101]; omega)
    simp only [ht1, ht2, ht3, ht4]
    omega
  simp only [coboundaryVec, walshInner_sub, walshInner_add,
    walshInner_spin0Vec_at_minus1 S (m + 1) maskM1 (by decide),
    walshInner_spin0Vec_at_minus1 S (m + 1) maskM10 (by decide),
    walshInner_spin0Vec_at_minus1 S (m + 1) maskM11 (by decide),
    walshInner_spin0Vec_at_minus1 S (m + 1) maskM101 (by decide),
    walshInner_padLeft_true _ maskM1 (-1) (by decide),
    walshInner_padLeft_true _ maskM10 (-1) (by decide),
    walshInner_padLeft_true _ maskM11 (-1) (by decide),
    walshInner_padLeft_true _ maskM101 (-1) (by decide)] at hcomb
  omega

/-- Single-layer potential `spin (x 0) * g0 (x 1 .. x m)` on `[0, m]`. -/
def singleLayerPsi {m : Nat} (g0 : Vec m) : Vec (m + 1) :=
  .node g0 (Vec.neg g0)

/-- Evaluation of `singleLayerPsi g0` as `spin (row 0) * Vec.eval g0 row 1`. -/
theorem eval_singleLayerPsi {m : Nat} (g0 : Vec m) (row : Int → Bool) :
    Vec.eval (singleLayerPsi g0) row 0 = spin (row 0) * Vec.eval g0 row 1 := by
  simp only [singleLayerPsi, Vec.eval, spin]
  cases row 0
  · simp
  · rw [eval_neg]; simp

/-- No single-layer potential `spin (x 0) * g0 (x 1 .. x m)` of any width `m` can annihilate all
Walsh coefficients of weight `< 4` for any nonzero scale `S`. -/
theorem no_single_layer_order_four_coboundary (m : Nat) (S : Int) (hS : S ≠ 0) (g0 : Vec m) :
    ∃ mask : Int → Bool, maskWeight (m + 3) mask (-1) < 4 ∧
      walshInner (coboundaryVec S (singleLayerPsi g0)) mask (-1) ≠ 0 := by
  apply Classical.byContradiction
  intro hnone
  have hvan : ∀ mask : Int → Bool, maskWeight (m + 3) mask (-1) < 4 →
      walshInner (coboundaryVec S (singleLayerPsi g0)) mask (-1) = 0 := by
    intro mask hw
    apply Classical.byContradiction
    intro hne
    exact hnone ⟨mask, hw, hne⟩
  have hsum_neg : ∀ {k : Nat} (u : Vec k), Vec.sum (Vec.neg u) = -Vec.sum u := by
    intro k u
    induction k with
    | zero => cases u; rfl
    | succ k ih =>
      cases u with | node l r =>
      simp only [Vec.neg, Vec.sum, ih l, ih r]; omega
  have h0_psi := order_four_potential_z0_walsh_zero S (singleLayerPsi g0) hvan
  have hsum_g0 : Vec.sum g0 = 0 := by
    simp only [singleLayerPsi, walshInner, show (0 : Int) + 1 = 1 by omega,
      show ((0 : Int) == 0) = true by decide, ↓reduceIte] at h0_psi
    rw [walshInner_zero_off g0 _ 1 (fun p h1 _ => by simp; omega),
      walshInner_zero_off (Vec.neg g0) _ 1 (fun p h1 _ => by simp; omega), hsum_neg g0] at h0_psi
    omega
  have hm0 := hvan mask0 (by
    have hle := maskWeight_le_of_support (m + 3) mask0 (-1) [0] (fun p _ _ hp => by
      simp [mask0] at hp; simp [hp])
    simp only [List.length_cons, List.length_nil] at hle; omega)
  have hpull_0 : walshInner (pullStep (singleLayerPsi g0)) mask0 (-1) = 0 := by
    have hsum_eq : ∀ {k : Nat} (u : Vec k) (a b : Bool),
        Vec.sum (pullStepAux (Vec.neg u) a b) = -Vec.sum (pullStepAux u a b) := by
      intro k u a b
      induction k generalizing a b with
      | zero => cases u; simp [pullStepAux, Vec.neg, Vec.sum]
      | succ k ih =>
        cases u with | node l r =>
        simp only [pullStepAux, Vec.neg, Vec.sum]
        cases rule a b false <;> cases rule a b true <;> simp [ih] <;> omega
    have hsum_zero : ∀ {k : Nat} (u : Vec k),
        Vec.sum (pullStepAux u false false) + Vec.sum (pullStepAux u false true) +
          Vec.sum (pullStepAux u true false) + Vec.sum (pullStepAux u true true) =
          4 * Vec.sum u :=
      fun u => sum_pullStepAux_pair u
    simp only [pullStep, pullStepAux, singleLayerPsi, walshInner,
      show (-1 : Int) + 1 = 0 by omega, show (0 : Int) + 1 = 1 by omega,
      show (1 : Int) + 1 = 2 by omega,
      mask0,
      show ((-1 : Int) == 0) = false by decide,
      show ((0 : Int) == 0) = true by decide,
      show ((1 : Int) == 0) = false by decide,
      rule, Bool.or_false, Bool.or_true, Bool.false_xor, Bool.true_xor,
      Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
    have ht : ∀ (u : Vec m), walshInner u mask0 2 = Vec.sum u :=
      fun u => walshInner_zero_off u mask0 2 (fun p h1 _ => by simp [mask0]; omega)
    have hneg_pair : ∀ (a b : Bool),
        Vec.sum (pullStepAux (Vec.neg g0) a b) = -Vec.sum (pullStepAux g0 a b) :=
      fun a b => hsum_eq g0 a b
    rw [ht, ht, ht, ht, ht, ht, ht, ht, hneg_pair, hneg_pair, hneg_pair, hneg_pair]
    have hp := hsum_zero g0
    omega
  have hpad_0 : walshInner (padLeft (padRight (singleLayerPsi g0))) mask0 (-1) = 0 := by
    rw [walshInner_padLeft_false _ mask0 (-1) (by decide), show (-1 : Int) + 1 = 0 by omega,
      walshInner_padRight _ mask0 0 (by simp [mask0]; omega)]
    change 2 * (2 * walshInner (singleLayerPsi g0) (fun p => p == 0) 0) = 0
    rw [h0_psi]
    omega
  simp only [coboundaryVec, walshInner_sub, walshInner_add, hpull_0, hpad_0] at hm0
  have hsp : walshInner (spin0Vec S (m + 1)) mask0 (-1) = 2 * ((2 : Int) ^ (m + 1)) * (2 * S) :=
    walshInner_spin0Vec_zero S (m + 1)
  rw [hsp] at hm0
  have hpow_pos : (0 : Int) < (2 : Int) ^ (m + 1) := Int.pow_pos (by decide)
  have hne : 2 * ((2 : Int) ^ (m + 1)) * (2 * S) ≠ 0 := by
    intro hz
    have hmul : (2 : Int) ^ (m + 1) * S = 0 := by
      have : 4 * ((2 : Int) ^ (m + 1) * S) = 0 := by grind
      omega
    rcases Int.mul_eq_zero.mp hmul with h1 | h2
    · omega
    · exact hS h2
  omega

/-! ## 6. Sparse monomial degree raising and adjacent-pair decomposition -/

/-- Adjacent entries of the site list are separated by at least `3`. -/
inductive Gap3 : List Int → Prop
  | singleton (p : Int) : Gap3 [p]
  | cons (p q : Int) (rest : List Int) (hpq : p + 3 ≤ q) (hrest : Gap3 (q :: rest)) :
      Gap3 (p :: q :: rest)

/-- Last site index in a list (defaulting to `0` on the empty list). -/
def lastSite : List Int → Int
  | [] => 0
  | [p] => p
  | _ :: q :: rest => lastSite (q :: rest)

/-- Shifted and extended site list `(S + 1) union {max S + 3}` for sparse degree raising. -/
def liftSites (S : List Int) : List Int :=
  S.map (· + 1) ++ [lastSite S + 3]

/-- Alternating sign `(-1) ^ n`. -/
def signPow (n : Nat) : Int :=
  if n % 2 == 0 then 1 else -1

/-- Single-monomial lifting potential
`(-1)^(|S|+1) * 2^(|S|+1) * chi_{(S+1) union {max S + 3}}`. -/
def sparseLiftPotential (S : List Int) (row : Int → Bool) : Int :=
  signPow (S.length + 1) * (2 : Int) ^ (S.length + 1) * spinProd (liftSites S) row

private theorem spin_rule_two (row : Int → Bool) (p : Int) :
    2 * spin (stepCfg row (p + 1)) =
      spin (row p) *
        (-1 + spin (row (p + 1)) + spin (row (p + 2)) + spin (row (p + 1)) * spin (row (p + 2))) :=
  by
  simp only [stepCfg, show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega, rule, spin]
  cases row p <;> cases row (p + 1) <;> cases row (p + 2) <;> rfl

/-- Polynomial representing `-2 * spin (stepCfg row (p + 1))`. -/
def negStepFactor (p : Int) : WalshPoly :=
  [(1, [p]), (-1, [p, p + 1]), (-1, [p, p + 2]), (-1, [p, p + 1, p + 2])]

private theorem eval_negStepFactor (p : Int) (row : Int → Bool) :
    WalshPoly.eval (negStepFactor p) row = -2 * spin (stepCfg row (p + 1)) := by
  have h := spin_rule_two row p
  simp only [negStepFactor, WalshPoly.eval, spinProd, List.foldr_cons, List.foldr_nil]
  grind

/-- Polynomial representing `4 * spin (stepCfg row (p + 1)) * spin (stepCfg row (p + 3))`. -/
def baseLiftPoly (p : Int) : WalshPoly :=
  [(-1, [p]),
   (1, [p, p + 3]), (1, [p, p + 4]), (1, [p, p + 3, p + 4]),
   (-1, [p, p + 1]), (1, [p, p + 1, p + 3]),
   (1, [p, p + 1, p + 4]), (1, [p, p + 1, p + 3, p + 4]),
   (1, [p, p + 2]), (-1, [p, p + 2, p + 3]),
   (-1, [p, p + 2, p + 4]), (-1, [p, p + 2, p + 3, p + 4]),
   (-1, [p, p + 1, p + 2]), (1, [p, p + 1, p + 2, p + 3]),
   (1, [p, p + 1, p + 2, p + 4]), (1, [p, p + 1, p + 2, p + 3, p + 4])]

private theorem eval_baseLiftPoly (p : Int) (row : Int → Bool) :
    WalshPoly.eval (baseLiftPoly p) row =
      4 * spin (stepCfg row (p + 1)) * spin (stepCfg row (p + 3)) := by
  have h1 := spin_rule_two row p
  have h2 := spin_rule_two row (p + 2)
  rw [show p + 2 + 1 = p + 3 by omega, show p + 2 + 2 = p + 4 by omega] at h2
  have hsq : spin (row (p + 2)) * spin (row (p + 2)) = 1 := by
    simp only [spin]; cases row (p + 2) <;> rfl
  have hmul : 4 * spin (stepCfg row (p + 1)) * spin (stepCfg row (p + 3)) =
      (2 * spin (stepCfg row (p + 1))) * (2 * spin (stepCfg row (p + 3))) := by grind
  rw [hmul, h1, h2]
  simp only [baseLiftPoly, WalshPoly.eval, spinProd, List.foldr_cons, List.foldr_nil]
  grind

/-- Formal product of two `WalshPoly` expressions by concatenating site lists. -/
def mulPoly (P Q : WalshPoly) : WalshPoly :=
  P.flatMap (fun a => Q.map (fun b => (a.1 * b.1, a.2 ++ b.2)))

/-- Evaluation of `mulPoly P Q` equals the product of evaluations. -/
theorem eval_mulPoly (P Q : WalshPoly) (row : Int → Bool) :
    WalshPoly.eval (mulPoly P Q) row = WalshPoly.eval P row * WalshPoly.eval Q row := by
  have hprod : ∀ (s t : List Int), spinProd (s ++ t) row = spinProd s row * spinProd t row := by
    intro s t
    induction s with
    | nil => simp [spinProd]
    | cons p rest ih =>
      simp only [List.cons_append, spinProd, List.foldr_cons] at ih ⊢
      rw [ih]; grind
  induction P with
  | nil => simp [mulPoly, WalshPoly.eval]
  | cons a rest ih =>
    simp only [mulPoly, List.flatMap_cons]
    rw [eval_walshPoly_append]
    change WalshPoly.eval (Q.map (fun b => (a.1 * b.1, a.2 ++ b.2))) row +
        WalshPoly.eval (mulPoly rest Q) row =
      (a.1 * spinProd a.2 row + WalshPoly.eval rest row) * WalshPoly.eval Q row
    rw [ih]
    have hmap : ∀ (R : WalshPoly),
        WalshPoly.eval (R.map (fun b => (a.1 * b.1, a.2 ++ b.2))) row =
          a.1 * spinProd a.2 row * WalshPoly.eval R row := by
      intro R
      induction R with
      | nil => simp [WalshPoly.eval]
      | cons b qs ihq =>
        simp only [List.map_cons, WalshPoly.eval, List.foldr_cons] at ihq ⊢
        rw [ihq, hprod]; grind
    rw [hmap Q]; grind

/-- Walsh expansion of `sparseLiftPotential S ∘ stepCfg`. -/
def liftStepPoly : List Int → WalshPoly
  | [] => []
  | [p] => baseLiftPoly p
  | p :: q :: rest => mulPoly (negStepFactor p) (liftStepPoly (q :: rest))

private theorem gap3_inc {L : List Int} (hg : Gap3 L) : StrictlyIncreasing L := by
  induction hg with
  | singleton _ => trivial
  | cons _ _ _ hpq _ ih => exact ⟨by omega, ih⟩

private theorem gap3_head_le {L : List Int} (hg : Gap3 L) :
    ∀ r ∈ L, match L with | [] => True | a :: _ => a ≤ r := by
  induction hg with
  | singleton a => intro r hr; simp at hr; omega
  | cons a b rs hab _ ih =>
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr'
    · omega
    · have := ih r (List.mem_cons.mpr hr'); omega

private theorem eval_liftStepPoly (S : List Int) (row : Int → Bool) :
    Gap3 S → sparseLiftPotential S (stepCfg row) = WalshPoly.eval (liftStepPoly S) row := by
  intro hgap
  induction hgap with
  | singleton p =>
    simp only [sparseLiftPotential, liftSites, lastSite, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.length_singleton, signPow, liftStepPoly,
      spinProd, List.foldr_cons, List.foldr_nil, eval_baseLiftPoly,
      show (((1 + 1) % 2 == 0) = true) by decide, ↓reduceIte]
    grind
  | cons p q rest hpq hrest ih =>
    rw [liftStepPoly, eval_mulPoly, eval_negStepFactor, ← ih]
    simp only [sparseLiftPotential, liftSites, lastSite, List.map_cons, List.cons_append,
      List.length_cons, spinProd, List.foldr_cons]
    have hsign : signPow (rest.length + 1 + 1 + 1) = -signPow (rest.length + 1 + 1) := by
      unfold signPow
      by_cases hpar : (rest.length + 1 + 1) % 2 = 0
      · have hodd : (rest.length + 1 + 1 + 1) % 2 = 1 := by omega
        simp [hpar, hodd]
      · have hev : (rest.length + 1 + 1 + 1) % 2 = 0 := by omega
        have hodd : (rest.length + 1 + 1) % 2 = 1 := by omega
        simp [hev, hodd]
    rw [hsign, Int.pow_succ]
    grind

private theorem liftStepPoly_head_and_tail {S : List Int} (hgap : Gap3 S) :
    ∃ tail : WalshPoly, liftStepPoly S = (-1, S) :: tail ∧
      ∀ t ∈ tail, StrictlyIncreasing t.2 ∧ S.length + 1 ≤ t.2.length ∧
        ∀ r ∈ t.2, match S with | [] => True | p :: _ => p ≤ r := by
  induction hgap with
  | singleton p =>
    refine ⟨(baseLiftPoly p).tail, rfl, ?_⟩
    intro t ht
    simp only [baseLiftPoly, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (simp [StrictlyIncreasing]; grind)
  | cons p q rest hpq hrest ih =>
    obtain ⟨tail, htail_eq, htail_spec⟩ := ih
    rw [liftStepPoly, htail_eq]
    have hhead : mulPoly (negStepFactor p) ((-1, q :: rest) :: tail) =
        (-1, p :: q :: rest) ::
          (tail.map (fun b => (b.1, p :: b.2)) ++
            ((-1, q :: rest) :: tail).map (fun b => (-b.1, p :: (p + 1) :: b.2)) ++
            ((-1, q :: rest) :: tail).map (fun b => (-b.1, p :: (p + 2) :: b.2)) ++
            ((-1, q :: rest) :: tail).map (fun b => (-b.1, p :: (p + 1) :: (p + 2) :: b.2))) := by
      simp [mulPoly, negStepFactor, List.flatMap_cons, List.flatMap_nil, List.append_assoc]
    refine ⟨_, hhead, ?_⟩
    have hq_inc : StrictlyIncreasing (q :: rest) := gap3_inc hrest
    have hq_ge : ∀ r ∈ q :: rest, q ≤ r := gap3_head_le hrest
    have hq_all : ∀ b ∈ (-1, q :: rest) :: tail,
        StrictlyIncreasing b.2 ∧ (q :: rest).length ≤ b.2.length ∧ ∀ r ∈ b.2, q ≤ r := by
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb'
      · exact ⟨hq_inc, Nat.le_refl _, hq_ge⟩
      · obtain ⟨hi, hl, hge⟩ := htail_spec b hb'
        exact ⟨hi, by omega, hge⟩
    intro t ht
    simp only [List.mem_append, List.mem_map] at ht
    rcases ht with ((ht1 | ht2) | ht3) | ht4
    · obtain ⟨b, hb, rfl⟩ := ht1
      obtain ⟨hi, hl, hge⟩ := htail_spec b hb
      refine ⟨strictlyIncreasing_cons_of_bounds hi (fun r hr => by have := hge r hr; omega),
        by simp only [List.length_cons] at hl ⊢; omega, fun r hr => ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | hr'
      · omega
      · have := hge r hr'; omega
    · obtain ⟨b, hb, rfl⟩ := ht2
      obtain ⟨hi, hl, hge⟩ := hq_all b hb
      refine ⟨⟨by omega,
          strictlyIncreasing_cons_of_bounds hi (fun r hr => by have := hge r hr; omega)⟩,
        by simp only [List.length_cons] at hl ⊢; omega, fun r hr => ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr'
      · omega
      · omega
      · have := hge r hr'; omega
    · obtain ⟨b, hb, rfl⟩ := ht3
      obtain ⟨hi, hl, hge⟩ := hq_all b hb
      refine ⟨⟨by omega,
          strictlyIncreasing_cons_of_bounds hi (fun r hr => by have := hge r hr; omega)⟩,
        by simp only [List.length_cons] at hl ⊢; omega, fun r hr => ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | hr'
      · omega
      · omega
      · have := hge r hr'; omega
    · obtain ⟨b, hb, rfl⟩ := ht4
      obtain ⟨hi, hl, hge⟩ := hq_all b hb
      refine ⟨⟨by omega, ⟨by omega,
          strictlyIncreasing_cons_of_bounds hi (fun r hr => by have := hge r hr; omega)⟩⟩,
        by simp only [List.length_cons] at hl ⊢; omega, fun r hr => ?_⟩
      simp only [List.mem_cons] at hr
      rcases hr with rfl | rfl | rfl | hr'
      · omega
      · omega
      · omega
      · have := hge r hr'; omega

private theorem liftSites_inc {S : List Int} (hgap : Gap3 S) : StrictlyIncreasing (liftSites S) := by
  induction hgap with
  | singleton p => simp [liftSites, lastSite, StrictlyIncreasing]
  | cons p q rest hpq hrest ih =>
    simp only [liftSites, lastSite, List.map_cons, List.cons_append] at ih ⊢
    cases rest with
    | nil =>
      simp only [List.map_nil, List.nil_append] at ih ⊢
      exact ⟨by omega, ih⟩
    | cons r rs =>
      simp only [List.map_cons, List.cons_append] at ih ⊢
      exact ⟨by omega, ih⟩

/-- Explicit high-order remainder polynomial for `sparse_monomial_degree_raising`. -/
def sparseRemainder (S : List Int) : WalshPoly :=
  (liftStepPoly S).tail ++ [(-(signPow (S.length + 1) * (2 : Int) ^ (S.length + 1)), liftSites S)]

/-- For every nonempty site list `S` with gaps `>= 3`, adding the coboundary of
`sparseLiftPotential S` lifts `chi_S` to a Walsh polynomial supported on masks of Hamming weight
at least `|S| + 1`. -/
theorem sparse_monomial_degree_raising (S : List Int) (hgap : Gap3 S) :
    PureOrderAtLeast (S.length + 1) (sparseRemainder S) ∧
    ∀ row : Int → Bool,
      spinProd S row + sparseLiftPotential S (stepCfg row) - sparseLiftPotential S row =
        WalshPoly.eval (sparseRemainder S) row := by
  obtain ⟨tail, htail_eq, htail_spec⟩ := liftStepPoly_head_and_tail hgap
  constructor
  · intro t ht
    simp only [sparseRemainder, htail_eq, List.tail_cons, List.mem_append,
      List.mem_singleton] at ht
    rcases ht with ht' | rfl
    · exact ⟨(htail_spec t ht').1, (htail_spec t ht').2.1⟩
    · refine ⟨liftSites_inc hgap, ?_⟩
      simp [liftSites]
  · intro row
    rw [eval_liftStepPoly S row hgap, htail_eq, sparseRemainder, htail_eq, List.tail_cons,
      eval_walshPoly_append]
    simp only [WalshPoly.eval, List.foldr_cons, List.foldr_nil, sparseLiftPotential]
    grind

/-- Four-term Walsh decomposition for an adjacent pair after one Rule 30 step. -/
def adjacentPairStepPoly (p : Int) : WalshPoly :=
  [(1, [p, p + 1]), (-1, [p, p + 1, p + 2]), (1, [p, p + 3]), (1, [p, p + 2, p + 3])]

/-- After one Rule 30 step, twice an adjacent spin pair equals `adjacentPairStepPoly p`,
which is supported strictly on masks of weight at least `2`. -/
theorem adjacent_pair_step_decomposition (p : Int) :
    PureOrderAtLeast 2 (adjacentPairStepPoly p) ∧
    ∀ row : Int → Bool,
      2 * spin (stepCfg row (p + 1)) * spin (stepCfg row (p + 2)) =
        WalshPoly.eval (adjacentPairStepPoly p) row := by
  constructor
  · intro t ht
    simp only [adjacentPairStepPoly, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> (simp [StrictlyIncreasing]; grind)
  · intro row
    simp only [adjacentPairStepPoly, WalshPoly.eval, spinProd, List.foldr_cons, List.foldr_nil,
      stepCfg, show p + 1 - 1 = p by omega, show p + 1 + 1 = p + 2 by omega,
      show p + 2 - 1 = p + 1 by omega, show p + 2 + 1 = p + 3 by omega, rule, spin]
    cases row p <;> cases row (p + 1) <;> cases row (p + 2) <;> cases row (p + 3) <;> rfl

/-! ## 7. Finite-window pointwise coboundary barriers -/

/-- Full-line Rule 30 configuration with white right half and permanently white center column. -/
def whiteCenterTraj : Int → Bool := conf (fun _ => false) (fun _ => false)

/-- Full-line Rule 30 configuration with white right half and permanently black center column. -/
def blackCenterTraj : Int → Bool := conf (fun _ => false) (fun _ => true)

/-- For every width `m`, scale `S`, potential `psi`, and horizon `n`: on `whiteCenterTraj` the
coboundary sum is at least `S * n - (Vec.maxVal psi - Vec.minVal psi)`, and on `blackCenterTraj`
it is at most `-(S * n) + (Vec.maxVal psi - Vec.minVal psi)`. -/
theorem single_column_coboundary_barrier (m S : Nat) (psi : Vec m) (n : Nat) :
    ((∀ p, 1 ≤ p → whiteCenterTraj p = false) ∧ (∀ t, evol whiteCenterTraj t 0 = false) ∧
      (S : Int) * (n : Int) - (Vec.maxVal psi - Vec.minVal psi) ≤
        trajCoboundarySum (S : Int) psi whiteCenterTraj 0 n) ∧
    ((∀ p, 1 ≤ p → blackCenterTraj p = false) ∧ (∀ t, evol blackCenterTraj t 0 = true) ∧
      trajCoboundarySum (S : Int) psi blackCenterTraj 0 n ≤
        -((S : Int) * (n : Int)) + (Vec.maxVal psi - Vec.minVal psi)) := by
  have hw := realize (fun _ => false) (fun _ => false)
  have hb := realize (fun _ => false) (fun _ => true)
  have hsum_const : ∀ (b : Bool), spinSum (fun _ => b) 0 n = (n : Int) * spin b := by
    intro b
    induction n with
    | zero => simp [spinSum, timeSum]
    | succ n ih =>
      simp only [spinSum, timeSum] at ih ⊢
      rw [ih]; grind
  refine ⟨⟨hw.1, hw.2, ?_⟩, ⟨hb.1, hb.2, ?_⟩⟩
  · have ht := trajCoboundarySum_telescope (S : Int) psi whiteCenterTraj 0 n
    have hsc : spinSum (fun t => evol whiteCenterTraj t 0) 0 n = (n : Int) := by
      simpa [spin] using (show spinSum (fun t => evol whiteCenterTraj t 0) 0 n =
        spinSum (fun _ => false) 0 n by congr 1; funext t; exact hw.2 t).trans (hsum_const false)
    rw [hsc] at ht
    have h1 := minVal_le_eval psi (evol whiteCenterTraj (0 + n)) 0
    have h2 := eval_le_maxVal psi (evol whiteCenterTraj 0) 0
    omega
  · have ht := trajCoboundarySum_telescope (S : Int) psi blackCenterTraj 0 n
    have hsc : spinSum (fun t => evol blackCenterTraj t 0) 0 n = -(n : Int) := by
      simpa [spin] using (show spinSum (fun t => evol blackCenterTraj t 0) 0 n =
        spinSum (fun _ => true) 0 n by congr 1; funext t; exact hb.2 t).trans (hsum_const true)
    rw [hsc, Int.mul_neg] at ht
    have h1 := eval_le_maxVal psi (evol blackCenterTraj (0 + n)) 0
    have h2 := minVal_le_eval psi (evol blackCenterTraj 0) 0
    omega

private theorem torus_col_spin5 : ∀ i : Fin 5,
    timeSum (fun t => spin (torusCell i.val t)) 5 = -1 := by
  decide

private theorem timeSum_add (f : Nat → Int) (a b : Nat) :
    timeSum f (a + b) = timeSum f a + timeSum (fun k => f (a + k)) b := by
  induction b with
  | zero => simp [timeSum]
  | succ b ih =>
    show timeSum f (a + b) + f (a + b) =
      timeSum f a + (timeSum (fun k => f (a + k)) b + f (a + b))
    rw [ih]
    omega

/-- On the 5-periodic torus `Rule30BulkStationaryDensity.periodicRow`, every finite-window local
coboundary cancels identically over each period `5`, yielding exact drift `-S` per five steps. -/
theorem periodic_torus_coboundary_barrier (m : Nat) (S : Int) (psi : Vec m) (q : Nat) :
    (∀ t p, evol (periodicRow 0) (t + 5) p = evol (periodicRow 0) t p) ∧
    (∀ p, periodicRow 0 (p + 5) = periodicRow 0 p) ∧
    (∀ p, spinSum (fun t => evol (periodicRow 0) t p) 0 5 = -1) ∧
    trajCoboundarySum S psi (periodicRow 0) 0 (5 * q) = -(q : Int) * S := by
  have htper : ∀ t p, evol (periodicRow 0) (t + 5) p = evol (periodicRow 0) t p := by
    intro t p
    rw [torus_realized, torus_realized]
    simp only [periodicRow, torusCell, show (t + 5) % 5 = t % 5 by omega]
  have hsper : ∀ p, periodicRow 0 (p + 5) = periodicRow 0 p := by
    intro p
    simp only [periodicRow, show (p + 5) % 5 = p % 5 by omega]
  have hcol5 : ∀ p, spinSum (fun t => evol (periodicRow 0) t p) 0 5 = -1 := by
    intro p
    have heq : spinSum (fun t => evol (periodicRow 0) t p) 0 5 =
        timeSum (fun t => spin (torusCell (p % 5).toNat t)) 5 := by
      unfold spinSum
      congr 1; funext t; dsimp only; rw [Nat.zero_add, torus_realized]; rfl
    rw [heq]
    exact torus_col_spin5 ⟨(p % 5).toNat, by omega⟩
  have h5q : ∀ k, spinSum (fun t => evol (periodicRow 0) t 0) 0 (5 * k) = -(k : Int) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hshift : timeSum (fun j => spin (evol (periodicRow 0) (0 + (5 * k + j)) 0)) 5 = -1 := by
        have heq : timeSum (fun j => spin (evol (periodicRow 0) (0 + (5 * k + j)) 0)) 5 =
            spinSum (fun t => evol (periodicRow 0) t 0) 0 5 := by
          unfold spinSum
          congr 1; funext j
          dsimp only
          rw [Nat.zero_add, Nat.zero_add, torus_realized, torus_realized]
          simp only [periodicRow, torusCell, show (5 * k + j) % 5 = j % 5 by omega]
        exact heq.trans (hcol5 0)
      show timeSum (fun t => spin (evol (periodicRow 0) (0 + t) 0)) (5 * (k + 1)) =
        -((k + 1 : Nat) : Int)
      change timeSum (fun t => spin (evol (periodicRow 0) (0 + t) 0)) (5 * k) = -(k : Int) at ih
      rw [show 5 * (k + 1) = 5 * k + 5 by omega, timeSum_add, ih, hshift]
      omega
  have hper_q : ∀ p, evol (periodicRow 0) (0 + 5 * q) p = evol (periodicRow 0) 0 p := by
    intro p
    rw [torus_realized, torus_realized]
    simp only [periodicRow, torusCell, show (0 + 5 * q) % 5 = 0 % 5 by omega]
  refine ⟨htper, hsper, hcol5, ?_⟩
  rw [trajCoboundarySum_telescope, h5q q]
  have hrow_eq : evol (periodicRow 0) (0 + 5 * q) = evol (periodicRow 0) 0 := funext hper_q
  rw [hrow_eq]
  grind

/-- Combined finite-window pointwise coboundary barriers: single-column densities `0` and `1` and
5-periodic torus drift `-S` per five steps (black density `3/5`) for every width `m` and
potential `psi`. -/
theorem pointwise_coboundary_density_barriers (m S : Nat) (psi : Vec m) (n q : Nat) :
    (((∀ p, 1 ≤ p → whiteCenterTraj p = false) ∧ (∀ t, evol whiteCenterTraj t 0 = false) ∧
      (S : Int) * (n : Int) - (Vec.maxVal psi - Vec.minVal psi) ≤
        trajCoboundarySum (S : Int) psi whiteCenterTraj 0 n) ∧
     ((∀ p, 1 ≤ p → blackCenterTraj p = false) ∧ (∀ t, evol blackCenterTraj t 0 = true) ∧
      trajCoboundarySum (S : Int) psi blackCenterTraj 0 n ≤
        -((S : Int) * (n : Int)) + (Vec.maxVal psi - Vec.minVal psi))) ∧
    ((∀ t p, evol (periodicRow 0) (t + 5) p = evol (periodicRow 0) t p) ∧
     (∀ p, periodicRow 0 (p + 5) = periodicRow 0 p) ∧
     (∀ p, spinSum (fun t => evol (periodicRow 0) t p) 0 5 = -1) ∧
     trajCoboundarySum (S : Int) psi (periodicRow 0) 0 (5 * q) = -(q : Int) * (S : Int)) :=
  ⟨single_column_coboundary_barrier m S psi n,
   periodic_torus_coboundary_barrier m (S : Int) psi q⟩

end Ruliology.CellularAutomata.Rule30OneStepWalshBarriers
