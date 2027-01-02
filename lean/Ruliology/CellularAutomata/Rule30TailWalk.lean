module

public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30LeftReset

/-!
Author: Jamie McGhee

# TailWalk: Tail alignment and the lane-1 walk bridge for single-seed Rule 30

Built against pinned `WolframInstitute/Rule30PrizeKit` commit
`f7f9ebb41838074dc6fcaf0a13d936ca56c2021b`.
Pure `Nat` bit operations only. Zero `sorry`, zero `admit`, zero `native_decide`.
-/

@[expose] public section

set_option autoImplicit false


namespace Ruliology.CellularAutomata
namespace Rule30TailWalk

open Ruliology.CellularAutomata.Rule30Diagonals
open Ruliology.CellularAutomata.Rule30LeftReset

/-! ## 1. Westward recurrence on lanes -/

/-- Backward (westward) form of `D_step`. -/
theorem D_bwd (j t : Nat) :
    D j t = xor (D (j + 2) (t + 1)) (D (j + 1) t || D (j + 2) t) := by
  have h := D_step j t
  cases a : D j t <;> cases b : D (j + 1) t <;> cases c : D (j + 2) t <;> simp_all

/-- Westward lane `k` anchored at the eastern diagonal `D (j + g)`:
    `lane j g 0 = D (j + g)`, `lane j g (g - 1) = D (j + 1)`, `lane j g g = D j`. -/
def lane (j g k t : Nat) : Bool := D (j + g - k) t

theorem lane_zero (j g t : Nat) : lane j g 0 t = D (j + g) t := by
  simp [lane]

theorem lane_g (j g t : Nat) : lane j g g t = D j t := by
  simp [lane]

theorem lane_pred (j g t : Nat) (hg : 1 ≤ g) : lane j g (g - 1) t = D (j + 1) t := by
  simp only [lane]
  congr 1
  omega

/-- Westward recurrence in lane coordinates: looks forward in time (`t` and `t + 1`). -/
theorem lane_step (j g k t : Nat) (hk : k + 2 ≤ g) :
    lane j g (k + 2) t = xor (lane j g k (t + 1)) (lane j g k t || lane j g (k + 1) t) := by
  simp only [lane]
  have h1 : j + g - (k + 2) + 1 = j + g - (k + 1) := by omega
  have h2 : j + g - (k + 2) + 2 = j + g - k := by omega
  have hb := D_bwd (j + g - (k + 2)) t
  rw [h1, h2] at hb
  rw [Bool.or_comm (D (j + g - k) t)]
  exact hb

/-! ## 2. Pure-Nat window packing and westward lane evaluation -/

/-- Pack `n` consecutive bits `y t, y (t + 1), ..., y (t + n - 1)` into a `Nat`,
    with `y t` at bit 0 (lowest bit). -/
def packNat (y : Nat → Bool) (t : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (if y t then 1 else 0) + 2 * packNat y (t + 1) n

theorem packNat_lt (y : Nat → Bool) : ∀ (n t : Nat), packNat y t n < 2 ^ n
  | 0, _ => by simp [packNat]
  | n + 1, t => by
    have ih := packNat_lt y n (t + 1)
    simp only [packNat, Nat.pow_succ]
    cases y t <;> simp <;> omega

theorem testBit_packNat (y : Nat → Bool) :
    ∀ (n t i : Nat), i < n → (packNat y t n).testBit i = y (t + i)
  | 0, _, _, hi => by omega
  | n + 1, t, 0, _ => by
    simp only [packNat, Nat.add_zero, Nat.testBit_zero]
    cases y t <;> simp [Nat.add_mod]
  | n + 1, t, i + 1, hi => by
    simp only [packNat, Nat.testBit_succ]
    have hdiv : ((if y t then 1 else 0) + 2 * packNat y (t + 1) n) / 2 = packNat y (t + 1) n := by
      cases y t <;> simp <;> omega
    rw [hdiv, testBit_packNat y n (t + 1) i (by omega)]
    congr 1
    omega

theorem testBit_packNat_ge (y : Nat → Bool) (t n i : Nat) (hi : n ≤ i) :
    (packNat y t n).testBit i = false := by
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packNat_lt y n t) (Nat.pow_le_pow_right (by omega) hi))

theorem packNat_shiftRight_one (y : Nat → Bool) (t n : Nat) :
    packNat y t (n + 1) >>> 1 = packNat y (t + 1) n := by
  rw [Nat.shiftRight_eq_div_pow]
  simp only [packNat, Nat.pow_one]
  cases y t <;> simp <;> omega

theorem packNat_succ_right (y : Nat → Bool) (t n : Nat) :
    packNat y t (n + 1) = packNat y t n ||| ((if y (t + n) then 1 else 0) <<< n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < n
  · rw [testBit_packNat y (n + 1) t i (by omega), testBit_packNat y n t i hi]
    have hge : ¬ (n ≤ i) := by omega
    simp [hge]
  · by_cases heq : i = n
    · rw [heq, testBit_packNat y (n + 1) t n (by omega), testBit_packNat_ge y t n n (Nat.le_refl _)]
      cases y (t + n) <;> simp
    · have hgt : n + 1 ≤ i := by omega
      rw [testBit_packNat_ge y t (n + 1) i hgt, testBit_packNat_ge y t n i (by omega)]
      have hge : n ≤ i := by omega
      have hpos : 1 ≤ i - n := by omega
      have hbit : (if y (t + n) then 1 else 0).testBit (i - n) = false := by
        cases y (t + n)
        · simp
        · simp only [ite_true]
          exact Nat.testBit_lt_two_pow (by
            have : 2 ≤ 2 ^ (i - n) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos)
            omega)
      simp [hge, hbit]

/-- Pure-`Nat` westward lane step on bit-packed lanes: bit `i` is time `t + i`. -/
def laneStep (a b : Nat) : Nat := (a >>> 1) ^^^ (a ||| b)

theorem testBit_laneStep (a b i : Nat) :
    (laneStep a b).testBit i = xor (a.testBit (i + 1)) (a.testBit i || b.testBit i) := by
  simp [laneStep, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm]

/-- Iterate the westward lane step from `(lane 0 = 0, lane 1 = w)`.
    `(evalPair w k).1` is lane `k` and `(evalPair w k).2` is lane `k + 1`. -/
def evalPair (w : Nat) : Nat → Nat × Nat
  | 0 => (0, w)
  | k + 1 =>
    let p := evalPair w k
    (p.2, laneStep p.1 p.2)

/-- Bit 0 (time `t`) of lane `k` evaluated from a lane-1 window `w`. -/
def evalLane (k w : Nat) : Bool := (evalPair w k).1.testBit 0

/-! ## 3. Tail alignment theorem -/

/-- **Tail alignment:** if `D (j + g)` (lane 0) is white from `T` onward and `w` agrees with
    lane 1 at times `t, ..., t + W - 1` (with `T ≤ t`), then `evalPair w k` agrees with
    lanes `k` and `k + 1` on every bit within the exact sharp dependence cone
    `i + floor((k - 1) / 2) < W`. -/
theorem evalPair_testBit_eq_lane {j g T t W w : Nat}
    (ht : T ≤ t)
    (h0 : ∀ s, T ≤ s → D (j + g) s = false)
    (hw : ∀ i, i < W → w.testBit i = lane j g 1 (t + i)) :
    ∀ k,
      (k ≤ g → ∀ i, (k = 0 ∨ i + (k - 1) / 2 < W) →
        (evalPair w k).1.testBit i = lane j g k (t + i)) ∧
      (k + 1 ≤ g → ∀ i, i + k / 2 < W →
        (evalPair w k).2.testBit i = lane j g (k + 1) (t + i))
  | 0 => by
    constructor
    · intro _ i _
      simp only [evalPair, Nat.zero_testBit, lane_zero]
      exact (h0 (t + i) (by omega)).symm
    · intro _ i hi
      simp only [evalPair]
      exact hw i (by omega)
  | k + 1 => by
    have ⟨ih1, ih2⟩ := evalPair_testBit_eq_lane ht h0 hw k
    constructor
    · intro hk i hi
      simp only [evalPair]
      rcases hi with hzero | hlt
      · omega
      · exact ih2 hk i (by omega)
    · intro hk i hi
      simp only [evalPair, testBit_laneStep]
      have ha1 : (evalPair w k).1.testBit (i + 1) = lane j g k (t + (i + 1)) := by
        apply ih1 (by omega) (i + 1)
        cases k with
        | zero => exact Or.inl rfl
        | succ k' => exact Or.inr (by omega)
      have ha0 : (evalPair w k).1.testBit i = lane j g k (t + i) := by
        apply ih1 (by omega) i
        cases k with
        | zero => exact Or.inl rfl
        | succ k' => exact Or.inr (by omega)
      have hb0 : (evalPair w k).2.testBit i = lane j g (k + 1) (t + i) :=
        ih2 (by omega) i (by omega)
      rw [ha1, ha0, hb0, lane_step j g k (t + i) hk]
      have hti : t + (i + 1) = t + i + 1 := by omega
      rw [hti]

/-- Pointwise evaluation at time `t`: `evalLane k (packNat (lane j g 1) t W) = lane j g k t`
    whenever `k ≤ g` and `(k - 1) / 2 < W`. -/
theorem evalLane_packNat_eq_lane {j g T t W k : Nat}
    (ht : T ≤ t) (hkg : k ≤ g) (hW : (k - 1) / 2 < W)
    (h0 : ∀ s, T ≤ s → D (j + g) s = false) :
    evalLane k (packNat (lane j g 1) t W) = lane j g k t := by
  have hw : ∀ i, i < W → (packNat (lane j g 1) t W).testBit i = lane j g 1 (t + i) :=
    fun i hi => testBit_packNat (lane j g 1) W t i hi
  have h := (evalPair_testBit_eq_lane ht h0 hw k).1 hkg 0 (Or.inr (by omega))
  simpa [evalLane] using h

/-! ## 4. Lane-1 graph definitions and the walk bridge -/

/-- Number of bits in a lane-1 state window for gap `g`: `w = floor((g - 1) / 2)`. -/
def stateWidth (g : Nat) : Nat := (g - 1) / 2

/-- Append bit `b` above a `stateWidth g`-bit state `s` to form the `(stateWidth g + 1)`-bit edge window. -/
def edgeWin (g s : Nat) (b : Bool) : Nat :=
  s ||| ((if b then 1 else 0) <<< stateWidth g)

/-- Edge condition: appending bit `b` to state `s` yields lane `g` white (`false`). -/
def hasEdgeBit (g s : Nat) (b : Bool) : Bool :=
  !evalLane g (edgeWin g s b)

/-- De Bruijn shift to the next state when appending bit `b`. -/
def nextState (g s : Nat) (b : Bool) : Nat :=
  edgeWin g s b >>> 1

/-- Directed edge relation of the gap-`g` lane graph. -/
def IsEdge (g s s' : Nat) : Prop :=
  ∃ b : Bool, hasEdgeBit g s b = true ∧ nextState g s b = s'

/-- Decidable Boolean check for `IsEdge g s s'`. -/
def isEdgeBool (g s s' : Nat) : Bool :=
  (hasEdgeBit g s false && (nextState g s false == s')) ||
  (hasEdgeBit g s true  && (nextState g s true  == s'))

theorem isEdgeBool_iff (g s s' : Nat) : isEdgeBool g s s' = true ↔ IsEdge g s s' := by
  simp only [isEdgeBool, IsEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨false, h1, h2⟩
    · exact ⟨true, h1, h2⟩
  · rintro ⟨b, h1, h2⟩
    cases b
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩

/-- State of the lane-1 walk at time `t`. -/
def walkState (j g t : Nat) : Nat :=
  packNat (lane j g 1) t (stateWidth g)

/-- Readout of `D (j + 1) = lane (g - 1)` from a walk edge `(s, s')`, recovering the appended bit
    from the top bit of `s'` (valid for `g ≥ 3`, where `stateWidth g ≥ 1`). -/
def readout (g s s' : Nat) : Bool :=
  evalLane (g - 1) (edgeWin g s (s'.testBit (stateWidth g - 1)))

/-- **General lane-1 walk bridge:** for any `g ≥ 3` and eventually white `D j`, `D (j + g)`,
    there is a common cutoff `T` from which `walkState j g` is an infinite walk in the
    `2^(stateWidth g)`-state lane graph, and `readout g` reproduces `D (j + 1)`. -/
theorem tail_walk_bridge {j g : Nat} (hg : 3 ≤ g)
    (hj : EvWhite (D j)) (hjg : EvWhite (D (j + g))) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t →
      walkState j g t < 2 ^ stateWidth g ∧
      isEdgeBool g (walkState j g t) (walkState j g (t + 1)) = true ∧
      D (j + 1) t = readout g (walkState j g t) (walkState j g (t + 1)) := by
  obtain ⟨Ta, hTa⟩ := hj
  obtain ⟨Tb, hTb⟩ := hjg
  refine ⟨max Ta Tb, fun t ht => ?_⟩
  have h0 : ∀ s, max Ta Tb ≤ s → D (j + g) s = false := fun s hs => hTb s (by omega)
  have hlt : walkState j g t < 2 ^ stateWidth g :=
    packNat_lt (lane j g 1) (stateWidth g) t
  let b := lane j g 1 (t + stateWidth g)
  have hwin : packNat (lane j g 1) t (stateWidth g + 1) = edgeWin g (walkState j g t) b := by
    simp only [walkState, edgeWin, b]
    exact packNat_succ_right (lane j g 1) t (stateWidth g)
  have hnext : nextState g (walkState j g t) b = walkState j g (t + 1) := by
    simp only [nextState]; rw [← hwin]; simp only [walkState]
    exact packNat_shiftRight_one (lane j g 1) t (stateWidth g)
  have hlg : evalLane g (edgeWin g (walkState j g t) b) = false := by
    rw [← hwin, evalLane_packNat_eq_lane ht (Nat.le_refl g) (by simp [stateWidth]) h0,
        lane_g]
    exact hTa t (by omega)
  have hedge : isEdgeBool g (walkState j g t) (walkState j g (t + 1)) = true := by
    rw [isEdgeBool_iff]
    exact ⟨b, by simp [hasEdgeBit, hlg], hnext⟩
  have hsw : 1 ≤ stateWidth g := by simp [stateWidth]; omega
  have htop : (walkState j g (t + 1)).testBit (stateWidth g - 1) = b := by
    simp only [walkState]
    rw [testBit_packNat (lane j g 1) (stateWidth g) (t + 1) (stateWidth g - 1) (by omega)]
    have hidx : t + 1 + (stateWidth g - 1) = t + stateWidth g := by omega
    rw [hidx]
  have hread : D (j + 1) t = readout g (walkState j g t) (walkState j g (t + 1)) := by
    simp only [readout, htop, ← hwin]
    rw [evalLane_packNat_eq_lane ht (by omega) (by simp [stateWidth]; omega) h0,
        lane_pred j g t (by omega)]
  exact ⟨hlt, hedge, hread⟩


/-! ## 5. Tuple-free tail-recursive `evalLaneFast` and odd-`g` 1-eval shortcut -/

/-- Generalised `evalPair` starting from arbitrary `(a, b)`. -/
def evalPairFrom (a b : Nat) : Nat → Nat × Nat
  | 0 => (a, b)
  | k + 1 =>
    let p := evalPairFrom a b k
    (p.2, laneStep p.1 p.2)

theorem evalPair_eq_evalPairFrom (w : Nat) : ∀ k, evalPair w k = evalPairFrom 0 w k
  | 0 => rfl
  | k + 1 => by simp [evalPair, evalPairFrom, evalPair_eq_evalPairFrom w k]

theorem evalPairFrom_succ_left : ∀ k a b,
    evalPairFrom a b (k + 1) = evalPairFrom b (laneStep a b) k
  | 0, _, _ => rfl
  | k + 1, a, b => by
    change (let p := evalPairFrom a b (k + 1); (p.2, laneStep p.1 p.2)) = _
    rw [evalPairFrom_succ_left k a b]; rfl

/-- Tuple-free tail-recursive westward lane evaluator. -/
def evalLaneGo : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | k + 1, a, b => evalLaneGo k b ((a >>> 1) ^^^ (a ||| b))

theorem evalLaneGo_eq_evalPairFrom : ∀ k a b,
    evalLaneGo k a b = (evalPairFrom a b k).1
  | 0, _, _ => rfl
  | k + 1, a, b => by
    rw [evalPairFrom_succ_left]
    exact evalLaneGo_eq_evalPairFrom k b (laneStep a b)

/-- Fast tuple-free `evalLane`, proved equal to `evalLane`. -/
def evalLaneFast (k w : Nat) : Bool := (evalLaneGo k 0 w &&& 1) == 1

theorem evalLaneFast_eq_evalLane (k w : Nat) : evalLaneFast k w = evalLane k w := by
  simp only [evalLaneFast, evalLane, evalPair_eq_evalPairFrom, ← evalLaneGo_eq_evalPairFrom]
  rw [Nat.testBit_zero, Nat.and_one_is_mod]
  cases h : evalLaneGo k 0 w % 2
  · rfl
  · rename_i m
    have : evalLaneGo k 0 w % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm : m = 0 := by omega
    subst hm; rfl

/-- Bit-flip propagation for odd-gap functional property: flipping bit `r` of lane 1
    leaves lanes `2m+1` and `2m+2` unchanged on bits `< r - m` and flips lane `2m+1` at bit `r - m`. -/
theorem evalPair_flip_odd {w1 w2 r : Nat}
    (hlt : ∀ i, i < r → w1.testBit i = w2.testBit i)
    (hflip : w2.testBit r = !w1.testBit r) :
    ∀ m, m ≤ r →
      (∀ i, i < r - m → (evalPair w1 (2 * m + 1)).1.testBit i = (evalPair w2 (2 * m + 1)).1.testBit i) ∧
      ((evalPair w2 (2 * m + 1)).1.testBit (r - m) = !(evalPair w1 (2 * m + 1)).1.testBit (r - m)) ∧
      (∀ i, i < r - m → (evalPair w1 (2 * m + 1)).2.testBit i = (evalPair w2 (2 * m + 1)).2.testBit i)
  | 0, _ => by
    refine ⟨fun i hi => by simpa [evalPair] using hlt i hi,
            by simpa [evalPair] using hflip,
            fun i hi => ?_⟩
    simp only [evalPair, testBit_laneStep, Nat.zero_testBit, Bool.false_or, Bool.false_xor]
    exact hlt i hi
  | m + 1, hm => by
    have ⟨ih_a, ih_af, ih_b⟩ := evalPair_flip_odd hlt hflip m (by omega)
    have hstep1 : ∀ i, (evalPair w1 (2 * (m + 1) + 1)).1.testBit i =
        xor ((evalPair w1 (2 * m + 1)).1.testBit (i + 1))
            ((evalPair w1 (2 * m + 1)).1.testBit i || (evalPair w1 (2 * m + 1)).2.testBit i) := by
      intro i
      have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [heq]; simp [evalPair, testBit_laneStep]
    have hstep2 : ∀ i, (evalPair w2 (2 * (m + 1) + 1)).1.testBit i =
        xor ((evalPair w2 (2 * m + 1)).1.testBit (i + 1))
            ((evalPair w2 (2 * m + 1)).1.testBit i || (evalPair w2 (2 * m + 1)).2.testBit i) := by
      intro i
      have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [heq]; simp [evalPair, testBit_laneStep]
    have hnew_lt : ∀ i, i < r - (m + 1) →
        (evalPair w1 (2 * (m + 1) + 1)).1.testBit i = (evalPair w2 (2 * (m + 1) + 1)).1.testBit i := by
      intro i hi
      rw [hstep1 i, hstep2 i, ih_a (i + 1) (by omega), ih_a i (by omega), ih_b i (by omega)]
    have hnew_flip : (evalPair w2 (2 * (m + 1) + 1)).1.testBit (r - (m + 1)) =
        !(evalPair w1 (2 * (m + 1) + 1)).1.testBit (r - (m + 1)) := by
      rw [hstep1, hstep2]
      have hidx : r - (m + 1) + 1 = r - m := by omega
      rw [hidx, ih_af, ih_a (r - (m + 1)) (by omega), ih_b (r - (m + 1)) (by omega)]
      cases (evalPair w1 (2 * m + 1)).1.testBit (r - m) <;>
        cases ((evalPair w2 (2 * m + 1)).1.testBit (r - (m + 1)) || (evalPair w2 (2 * m + 1)).2.testBit (r - (m + 1))) <;> rfl
    have hnew_b : ∀ i, i < r - (m + 1) →
        (evalPair w1 (2 * (m + 1) + 1)).2.testBit i = (evalPair w2 (2 * (m + 1) + 1)).2.testBit i := by
      intro i hi
      have heq : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      have h1 : (evalPair w1 (2 * (m + 1) + 1)).2.testBit i =
          xor ((evalPair w1 (2 * m + 1)).2.testBit (i + 1))
              ((evalPair w1 (2 * m + 1)).2.testBit i || (evalPair w1 (2 * (m + 1) + 1)).1.testBit i) := by
        rw [heq]; simp [evalPair, testBit_laneStep]
      have h2 : (evalPair w2 (2 * (m + 1) + 1)).2.testBit i =
          xor ((evalPair w2 (2 * m + 1)).2.testBit (i + 1))
              ((evalPair w2 (2 * m + 1)).2.testBit i || (evalPair w2 (2 * (m + 1) + 1)).1.testBit i) := by
        rw [heq]; simp [evalPair, testBit_laneStep]
      rw [h1, h2, ih_b (i + 1) (by omega), ih_b i (by omega), hnew_lt i hi]
    exact ⟨hnew_lt, hnew_flip, hnew_b⟩

/-- **Odd-gap 1-eval functional shortcut:** for any `r : Nat` and `s < 2 ^ r`,
    flipping bit `r` flips `evalLane (2 * r + 1)`, so `b = evalLaneFast (2 * r + 1) s`
    is the unique bit with `hasEdgeBit (2 * r + 1) s b = true`. -/
theorem evalLane_odd_flip {r s : Nat} (hs : s < 2 ^ r) :
    evalLane (2 * r + 1) (s ||| (1 <<< r)) = !evalLane (2 * r + 1) s := by
  have hlt : ∀ i, i < r → s.testBit i = (s ||| (1 <<< r)).testBit i := by
    intro i hi
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hge : ¬ (r ≤ i) := by omega
    simp [hge]
  have hflip : (s ||| (1 <<< r)).testBit r = !s.testBit r := by
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow hs]
    simp
  have h := (evalPair_flip_odd hlt hflip r (Nat.le_refl r)).2.1
  simpa [evalLane, Nat.sub_self] using h

theorem hasEdgeBit_odd_unique {r s : Nat} (hs : s < 2 ^ r) (b : Bool) :
    hasEdgeBit (2 * r + 1) s b = true ↔ b = evalLaneFast (2 * r + 1) s := by
  have hsw : stateWidth (2 * r + 1) = r := by simp [stateWidth]
  rw [evalLaneFast_eq_evalLane]
  cases b
  · simp only [hasEdgeBit, edgeWin, hsw, Bool.false_eq_true, ↓reduceIte, Nat.zero_shiftLeft, Nat.or_zero]
    cases evalLane (2 * r + 1) s <;> decide
  · simp only [hasEdgeBit, edgeWin, hsw, ↓reduceIte, evalLane_odd_flip hs, Bool.not_not]
    cases evalLane (2 * r + 1) s <;> decide

end Rule30TailWalk
end Ruliology.CellularAutomata
