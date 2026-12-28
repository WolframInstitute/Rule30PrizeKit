module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30RingOrbits

/-!
# Universal left-permutive off-light-speed reverse-functional-graph no-go theorem

For every left-permutive radius-`(0, 2)` one-sided cellular automaton
`(stepLP g x) i = xor (x i) (g (x (i + 1)) (x (i + 2)))` (covering all sixteen left-permutive
elementary rules, including shifted Rule 30 via `Rule30Realization.g30` and shifted Rule 45 via
`fun b c => b || !c`), every iterate `p : Nat`, and every nonzero spatial shift, every de Bruijn
state of width `L` has a unique incoming predecessor bit and the induced de Bruijn transition graph
is reverse-functional.

1. Positive shift (`T^p x = σ^q x`, `q ≥ 1`, width `L = Nat.max (2 * p) q`):
   `left_permutive_q_pos_unique_pred_and_backward_det` proves that every target state `v` has
   unique predecessor bit `predBitPos g p q v`, two solutions agreeing on `[W, W + L)` agree on
   `[0, W + L)`, every solution obeys the reverse-functional finite-state recurrence
   `windowMask x i L = predStatePos g p q (windowMask x (i + 1) L)` on states `< 2 ^ L`, and the
   explicit `2 ^ L`-element list `revWalkCover (predStatePos g p q) L W` contains the length-`(W + L)`
   prefix of every solution for every `W : Nat`.
2. Negative shift (`σ^r (T^p x) = x`, `r ≥ 1`, width `L = 2 * p + r`):
   `left_permutive_q_neg_unique_pred_and_backward_det` proves the matching unique predecessor bit
   `predBitNeg g p r v`, backward determinism on `[0, W + L)`, reverse-functional finite-state
   recurrence `predStateNeg g p r`, and constant `2 ^ L`-word cover for every `W : Nat`.
3. Reverse-functional graph obstruction:
   `rev_functional_graph_unique_walk_and_no_figure_eight` proves that on any reverse-functional
   graph (`u → v ↔ u = pred v`), every target vertex `v` has a unique incoming length-`W` walk
   `uniqueRevWalk pred v`, and no figure-eight exists: any two periodic directed cycles sharing a
   vertex coincide identically forward.
4. Rule 30 off-light-speed instantiation:
   `rule30_off_lightspeed_rev_functional_and_constant_words` bridges `iterLP Rule30Realization.g30`
   to `Rule30RingOrbits.orbit` and `Rule30Realization.evol`, and proves for every `p : Nat` and
   every shift `s ≠ p` (`∀ j, evol z p (j + s) = z j`) that every bi-infinite Rule 30 solution
   traces a reverse-functional `rule30ShiftWidth p s`-bit de Bruijn walk, periodic solutions admit
   no figure-eight, and all length-`(W + rule30ShiftWidth p s)` spatial words lie in the constant
   `2 ^ rule30ShiftWidth p s`-element cover `revWalkCover`.

Relation to existing catalog modules: `Rule30SuperluminalWaves` proves leftward window
determination (`eq_left`), spatial periodicity (`spatially_periodic`), and window injectivity
(`window_injective`) specifically for Rule 30 at `d ≠ -k` (`rule30ShiftWidth p s` matches
`Rule30SuperluminalWaves.wsize p (-s)`). Here the unique-predecessor-bit (`in-degree = 1`),
reverse-functional graph, no-figure-eight, and constructive `2 ^ L`-word cover results hold for all
sixteen left-permutive elementary rules `stepLP g` (compare the left-permutive retrodiction in
`Rule30EntropicBorders` and `Rule30Emulation`, and the quadratic family in
`Rule30QuadraticLeftPermutive` and `Rule30AllDegWalshRigidity`). At the excluded rightward
light-speed boundary `s = p` (`q = 0`, `Rule30RingOrbits.orbit z p = z`), `Rule30MovingWaves`
constructs exponential spatial word growth (`exponential_words_twelve`) and a spatially aperiodic
travelling wave at `p = 12`, so the condition `s ≠ p` (`q ≠ 0`) is sharp.

These are structural theorems on arbitrary one-sided and bi-infinite travelling solutions; Rule 30
Prize Problems 1, 2, and 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LeftPermutiveShiftNoGo

/-! ### Left-permutive one-sided dynamics and exact XOR decomposition -/

/-- General left-permutive radius-`(0, 2)` one-sided cellular automaton
`(stepLP g x) i = xor (x i) (g (x (i + 1)) (x (i + 2)))`. -/
def stepLP (g : Bool → Bool → Bool) (x : Nat → Bool) (i : Nat) : Bool :=
  xor (x i) (g (x (i + 1)) (x (i + 2)))

/-- `p`-fold iterate of `stepLP g`. -/
def iterLP (g : Bool → Bool → Bool) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, x => x
  | p + 1, x => stepLP g (iterLP g p x)

/-- Prepend bit `b` to right-context tape `v`. -/
def consTape (b : Bool) (v : Nat → Bool) : Nat → Bool
  | 0 => b
  | k + 1 => v k

/-- Local de Bruijn predecessor-edge predicate for `T^p x = σ^q x` (`q ≥ 1`). -/
def deBruijnEdgePos (g : Bool → Bool → Bool) (p q : Nat) (b : Bool) (v : Nat → Bool) : Bool :=
  iterLP g p (consTape b v) 0 == (consTape b v) q

/-- Exact unique predecessor bit for `T^p x = σ^q x` (`q ≥ 1`). -/
def predBitPos (g : Bool → Bool → Bool) (p q : Nat) (v : Nat → Bool) : Bool :=
  xor (v (q - 1)) (iterLP g p (consTape false v) 0)

/-- Local de Bruijn predecessor-edge predicate for `σ^r (T^p x) = x` (`r ≥ 1`). -/
def deBruijnEdgeNeg (g : Bool → Bool → Bool) (p r : Nat) (b : Bool) (v : Nat → Bool) : Bool :=
  iterLP g p (consTape b v) r == b

/-- Exact unique predecessor bit for `σ^r (T^p x) = x` (`r ≥ 1`). -/
def predBitNeg (g : Bool → Bool → Bool) (p r : Nat) (v : Nat → Bool) : Bool :=
  iterLP g p (consTape false v) r

/-- Encode the `L`-bit window `x start, ..., x (start + L - 1)` as a natural number `< 2 ^ L`. -/
def windowMask (x : Nat → Bool) (start : Nat) : Nat → Nat
  | 0 => 0
  | L + 1 => (x start).toNat + 2 * windowMask x (start + 1) L

/-- Reverse-functional predecessor map on `Nat.max (2 * p) q`-bit de Bruijn states for `T^p x = σ^q x` (`q ≥ 1`). -/
def predStatePos (g : Bool → Bool → Bool) (p q v : Nat) : Nat :=
  (predBitPos g p q (fun k => v.testBit k)).toNat + 2 * (v % 2 ^ (Nat.max (2 * p) q - 1))

/-- Reverse-functional predecessor map on `(2 * p + r)`-bit de Bruijn states for `σ^r (T^p x) = x` (`r ≥ 1`). -/
def predStateNeg (g : Bool → Bool → Bool) (p r v : Nat) : Nat :=
  (predBitNeg g p r (fun k => v.testBit k)).toNat + 2 * (v % 2 ^ (2 * p + r - 1))

/-- Reverse-indexed walk `w 0 = v`, `w (j + 1) = pred (w j)` of edges ending at vertex `v`. -/
def uniqueRevWalk (pred : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | j + 1 => pred (uniqueRevWalk pred v j)

/-- Unique length-`(W + L)` spatial word reconstructed backward from trailing `L`-bit de Bruijn state `v`. -/
def revWalkWord (pred : Nat → Nat) (L W v : Nat) : List Bool :=
  (List.range (W + L)).map fun k =>
    if k < W then (uniqueRevWalk pred v (W - k)).testBit 0 else v.testBit (k - W)

/-- Constant-size (`2 ^ L`) cover of all length-`(W + L)` words realized by a reverse-functional `L`-bit graph. -/
def revWalkCover (pred : Nat → Nat) (L W : Nat) : List (List Bool) :=
  (List.range (2 ^ L)).map (revWalkWord pred L W)

/-- De Bruijn window width for Rule 30 travelling solutions `evol z p (j + s) = z j` (`s ≠ p`). -/
def rule30ShiftWidth (p : Nat) (s : Int) : Nat :=
  if s < (p : Int) then Nat.max (2 * p) ((p : Int) - s).toNat
  else 2 * p + (s - (p : Int)).toNat

/-- Reverse-functional de Bruijn predecessor map on `rule30ShiftWidth p s`-bit states for Rule 30
at step `p` and shift `s ≠ p`. -/
def rule30PredState (p : Nat) (s : Int) (v : Nat) : Nat :=
  if s < (p : Int) then predStatePos Rule30Realization.g30 p ((p : Int) - s).toNat v
  else predStateNeg Rule30Realization.g30 p (s - (p : Int)).toNat v

/-! ### Private structural helpers -/

private theorem xor_eq_iff_b (a b c : Bool) : xor a b = c ↔ a = xor c b := by
  cases a <;> cases b <;> cases c <;> decide

private theorem iterLP_shift (g : Bool → Bool → Bool) (p off : Nat) (x : Nat → Bool) (i : Nat) :
    iterLP g p (fun n => x (off + n)) i = iterLP g p x (off + i) := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih =>
    dsimp [iterLP, stepLP]
    rw [ih i, ih (i + 1), ih (i + 2)]
    have h1 : off + (i + 1) = off + i + 1 := by omega
    have h2 : off + (i + 2) = off + i + 2 := by omega
    rw [h1, h2]

private theorem iterLP_local (g : Bool → Bool → Bool) (p : Nat) {x y : Nat → Bool} {i : Nat}
    (h : ∀ k ≤ 2 * p, x (i + k) = y (i + k)) :
    iterLP g p x i = iterLP g p y i := by
  induction p generalizing i with
  | zero =>
    dsimp [iterLP]
    simpa using h 0 (Nat.zero_le _)
  | succ p ih =>
    dsimp [iterLP, stepLP]
    have h0 := ih (i := i) (fun k hk => h k (by omega))
    have h1 := ih (i := i + 1) (fun k hk => by
      have ha : i + 1 + k = i + (1 + k) := by omega
      rw [ha]; exact h (1 + k) (by omega))
    have h2 := ih (i := i + 2) (fun k hk => by
      have ha : i + 2 + k = i + (2 + k) := by omega
      rw [ha]; exact h (2 + k) (by omega))
    rw [h0, h1, h2]

private def setZeroAt (i0 : Nat) (x : Nat → Bool) (j : Nat) : Bool :=
  if j = i0 then false else x j

private theorem iterLP_decomp (g : Bool → Bool → Bool) (p : Nat) (x : Nat → Bool) (i : Nat) :
    iterLP g p x i = xor (x i) (iterLP g p (setZeroAt i x) i) := by
  induction p generalizing i with
  | zero =>
    dsimp [iterLP, setZeroAt]
    simp only [↓reduceIte]
    cases x i <;> rfl
  | succ p ih =>
    have hright (j : Nat) (hj : i < j) : iterLP g p x j = iterLP g p (setZeroAt i x) j := by
      apply iterLP_local
      intro k _
      dsimp [setZeroAt]
      have hne : j + k ≠ i := by omega
      simp [hne]
    dsimp [iterLP, stepLP]
    rw [ih i, hright (i + 1) (by omega), hright (i + 2) (by omega), Bool.xor_assoc]

private theorem setZeroAt_zero_consTape (b : Bool) (v : Nat → Bool) :
    setZeroAt 0 (consTape b v) = consTape false v := by
  funext j
  cases j <;> simp [setZeroAt, consTape]

private theorem iterLP_consTape_zero (g : Bool → Bool → Bool) (p : Nat) (b : Bool) (v : Nat → Bool) :
    iterLP g p (consTape b v) 0 = xor b (iterLP g p (consTape false v) 0) := by
  rw [iterLP_decomp g p (consTape b v) 0, setZeroAt_zero_consTape]
  rfl

private theorem iterLP_consTape_pos (g : Bool → Bool → Bool) (p r : Nat) (hr : 1 ≤ r)
    (b : Bool) (v : Nat → Bool) :
    iterLP g p (consTape b v) r = iterLP g p (consTape false v) r := by
  apply iterLP_local
  intro k _
  have hpos : r + k = (r + k - 1) + 1 := by omega
  rw [hpos]
  rfl

private theorem windowMask_lt (x : Nat → Bool) : ∀ (start L : Nat), windowMask x start L < 2 ^ L
  | _, 0 => by simp [windowMask]
  | start, L + 1 => by
    dsimp [windowMask]
    have ih := windowMask_lt x (start + 1) L
    have hb : (x start).toNat ≤ 1 := by cases x start <;> decide
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

private theorem testBit_toNat_add_two_mul (b : Bool) (m : Nat) :
    ((b.toNat + 2 * m).testBit 0 = b) ∧
    (∀ k : Nat, (b.toNat + 2 * m).testBit (k + 1) = m.testBit k) := by
  constructor
  · rw [Nat.testBit_zero]
    cases b <;> simp [Bool.toNat]
  · intro k
    rw [Nat.testBit_succ]
    have hdiv : (b.toNat + 2 * m) / 2 = m := by
      cases b <;> simp [Bool.toNat] <;> omega
    rw [hdiv]

private theorem windowMask_testBit (x : Nat → Bool) :
    ∀ (L start k : Nat), (windowMask x start L).testBit k = if k < L then x (start + k) else false
  | 0, _, k => by simp [windowMask]
  | L + 1, start, 0 => by
    dsimp [windowMask]
    rw [(testBit_toNat_add_two_mul (x start) _).1]
  | L + 1, start, k + 1 => by
    dsimp [windowMask]
    rw [(testBit_toNat_add_two_mul (x start) _).2 k, windowMask_testBit x L (start + 1) k]
    by_cases hk : k < L
    · have hk1 : k + 1 < L + 1 := by omega
      simp only [hk, hk1, ↓reduceIte]
      have ha : start + 1 + k = start + (k + 1) := by omega
      rw [ha]
    · have hk1 : ¬(k + 1 < L + 1) := by omega
      simp [hk, hk1]

private theorem windowMask_shift_eq (x : Nat → Bool) (i L : Nat) (hL : 1 ≤ L) :
    windowMask x i L = (x i).toNat + 2 * (windowMask x (i + 1) L % 2 ^ (L - 1)) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  show (x i).toNat + 2 * windowMask x (i + 1) L' =
    (x i).toNat + 2 * (windowMask x (i + 1) (L' + 1) % 2 ^ L')
  congr 2
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, windowMask_testBit, windowMask_testBit]
  by_cases hk : k < L'
  · have hk1 : k < L' + 1 := by omega
    simp [hk, hk1]
  · simp [hk]

private theorem rev_walk_unique_aux (pred : Nat → Nat) (W v : Nat) (w : Nat → Nat)
    (hw0 : w 0 = v) (hstep : ∀ j < W, w (j + 1) = pred (w j)) :
    ∀ j ≤ W, w j = uniqueRevWalk pred v j := by
  intro j hj
  induction j with
  | zero => exact hw0
  | succ j ih =>
    rw [hstep j (by omega), ih (by omega)]
    rfl

private theorem rev_no_figure_eight_aux (pred : Nat → Nat) (c1 c2 : Nat → Nat) (m1 m2 : Nat)
    (hm1 : 1 ≤ m1) (hm2 : 1 ≤ m2)
    (hp1 : ∀ t, c1 (t + m1) = c1 t) (hp2 : ∀ t, c2 (t + m2) = c2 t)
    (he1 : ∀ t, c1 t = pred (c1 (t + 1))) (he2 : ∀ t, c2 t = pred (c2 (t + 1)))
    (t1 t2 : Nat) (hhub : c1 t1 = c2 t2) :
    ∀ k : Nat, c1 (t1 + k) = c2 (t2 + k) := by
  have hper1 (q t : Nat) : c1 (t + q * m1) = c1 t := by
    induction q with
    | zero => simp
    | succ q ih =>
      have ha : t + (q + 1) * m1 = (t + q * m1) + m1 := by
        rw [Nat.succ_mul, ← Nat.add_assoc]
      rw [ha, hp1, ih]
  have hper2 (q t : Nat) : c2 (t + q * m2) = c2 t := by
    induction q with
    | zero => simp
    | succ q ih =>
      have ha : t + (q + 1) * m2 = (t + q * m2) + m2 := by
        rw [Nat.succ_mul, ← Nat.add_assoc]
      rw [ha, hp2, ih]
  let M := m1 * m2
  have hM_pos : 1 ≤ M := Nat.mul_pos hm1 hm2
  have hM1 (t : Nat) : c1 (t + M) = c1 t := by
    dsimp [M]; rw [Nat.mul_comm m1 m2]; exact hper1 m2 t
  have hM2 (t : Nat) : c2 (t + M) = c2 t := hper2 m1 t
  have hstep1 (s1 s2 : Nat) (h : c1 s1 = c2 s2) : c1 (s1 + 1) = c2 (s2 + 1) := by
    have hback : ∀ d ≤ M - 1, c1 (s1 + M - d) = c2 (s2 + M - d) := by
      intro d hd
      induction d with
      | zero =>
        simp only [Nat.sub_zero]
        rw [hM1 s1, hM2 s2, h]
      | succ d ih =>
        have hsub1 : s1 + M - (d + 1) + 1 = s1 + M - d := by omega
        have hsub2 : s2 + M - (d + 1) + 1 = s2 + M - d := by omega
        rw [he1 (s1 + M - (d + 1)), he2 (s2 + M - (d + 1)), hsub1, hsub2, ih (by omega)]
    have htop := hback (M - 1) (Nat.le_refl _)
    have ha1 : s1 + M - (M - 1) = s1 + 1 := by omega
    have ha2 : s2 + M - (M - 1) = s2 + 1 := by omega
    rwa [ha1, ha2] at htop
  intro k
  induction k with
  | zero => simpa using hhub
  | succ k ih =>
    have ha1 : t1 + (k + 1) = (t1 + k) + 1 := by omega
    have ha2 : t2 + (k + 1) = (t2 + k) + 1 := by omega
    rw [ha1, ha2]
    exact hstep1 (t1 + k) (t2 + k) ih

private theorem word_mem_revWalkCover (pred : Nat → Nat) (L W : Nat) (hL : 1 ≤ L)
    (x : Nat → Bool) (hstep : ∀ i < W, windowMask x i L = pred (windowMask x (i + 1) L)) :
    (List.range (W + L)).map x ∈ revWalkCover pred L W := by
  let v := windowMask x W L
  have hv_lt : v < 2 ^ L := windowMask_lt x W L
  have hwalk : ∀ j ≤ W, windowMask x (W - j) L = uniqueRevWalk pred v j := by
    apply rev_walk_unique_aux pred W v (fun j => windowMask x (W - j) L)
    · simp [v]
    · intro j hj
      have h1 : W - (j + 1) + 1 = W - j := by omega
      have hs := hstep (W - (j + 1)) (by omega)
      rwa [h1] at hs
  refine List.mem_map.mpr ⟨v, List.mem_range.mpr hv_lt, ?_⟩
  unfold revWalkWord
  apply List.map_congr_left
  intro k hk
  have hk_lt : k < W + L := List.mem_range.mp hk
  by_cases hkw : k < W
  · simp only [hkw, ↓reduceIte]
    have hw := hwalk (W - k) (by omega)
    have hsub : W - (W - k) = k := by omega
    rw [hsub] at hw
    rw [← hw, windowMask_testBit]
    have h0 : 0 < L := by omega
    simp [h0]
  · simp only [hkw, ↓reduceIte]
    dsimp [v]
    rw [windowMask_testBit]
    have hsub : k - W < L := by omega
    have hadd : W + (k - W) = k := by omega
    simp [hsub, hadd]

private theorem q_pos_pred_iff (g : Bool → Bool → Bool) (p q : Nat) (hq : 1 ≤ q)
    (v : Nat → Bool) (b : Bool) :
    deBruijnEdgePos g p q b v = true ↔ b = predBitPos g p q v := by
  have hcons_q : (consTape b v) q = v (q - 1) := by
    have hq_succ : q = (q - 1) + 1 := by omega
    conv => lhs; rw [hq_succ]
    rfl
  dsimp [deBruijnEdgePos, predBitPos]
  rw [beq_iff_eq, iterLP_consTape_zero, hcons_q]
  exact xor_eq_iff_b b _ _

private theorem q_pos_windowMask_step (g : Bool → Bool → Bool) (p q : Nat) (hq : 1 ≤ q)
    (x : Nat → Bool) (hx : ∀ i, iterLP g p x i = x (i + q)) (i : Nat) :
    windowMask x i (Nat.max (2 * p) q) = predStatePos g p q (windowMask x (i + 1) (Nat.max (2 * p) q)) := by
  let L := Nat.max (2 * p) q
  have h2p_le : 2 * p ≤ L := Nat.le_max_left (2 * p) q
  have hq_le : q ≤ L := Nat.le_max_right (2 * p) q
  have hL : 1 ≤ L := by omega
  let vx : Nat → Bool := fun k => x (i + 1 + k)
  have hsh : (fun n => x (i + n)) = consTape (x i) vx := by
    funext n; cases n with
    | zero => simp [consTape]
    | succ k =>
      dsimp [consTape, vx]
      have ha : i + (k + 1) = i + 1 + k := by omega
      rw [ha]
  have hed : deBruijnEdgePos g p q (x i) vx = true := by
    dsimp [deBruijnEdgePos]
    rw [beq_iff_eq, ← hsh, iterLP_shift, Nat.add_zero, hx i]
  have hxi : x i = predBitPos g p q vx := (q_pos_pred_iff g p q hq vx (x i)).mp hed
  have hpred_eq : predBitPos g p q vx = predBitPos g p q (fun k => (windowMask x (i + 1) L).testBit k) := by
    dsimp [predBitPos]
    have hvq : vx (q - 1) = (windowMask x (i + 1) L).testBit (q - 1) := by
      rw [windowMask_testBit]
      have hlt : q - 1 < L := by omega
      simp [hlt, vx]
    have hloc : iterLP g p (consTape false vx) 0 =
        iterLP g p (consTape false (fun k => (windowMask x (i + 1) L).testBit k)) 0 := by
      apply iterLP_local
      intro k hk
      cases k with
      | zero => rfl
      | succ k' =>
        rw [Nat.zero_add]
        dsimp [consTape]
        rw [windowMask_testBit]
        have hlt : k' < L := by omega
        simp [hlt, vx]
    rw [hvq, hloc]
  rw [windowMask_shift_eq x i L hL, hxi, hpred_eq]
  rfl

private theorem q_neg_pred_iff (g : Bool → Bool → Bool) (p r : Nat) (hr : 1 ≤ r)
    (v : Nat → Bool) (b : Bool) :
    deBruijnEdgeNeg g p r b v = true ↔ b = predBitNeg g p r v := by
  dsimp [deBruijnEdgeNeg, predBitNeg]
  rw [beq_iff_eq, iterLP_consTape_pos g p r hr b v]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

private theorem q_neg_windowMask_step (g : Bool → Bool → Bool) (p r : Nat) (hr : 1 ≤ r)
    (x : Nat → Bool) (hx : ∀ i, iterLP g p x (i + r) = x i) (i : Nat) :
    windowMask x i (2 * p + r) = predStateNeg g p r (windowMask x (i + 1) (2 * p + r)) := by
  let L := 2 * p + r
  have hL : 1 ≤ L := by omega
  let vx : Nat → Bool := fun k => x (i + 1 + k)
  have hsh : (fun n => x (i + n)) = consTape (x i) vx := by
    funext n; cases n with
    | zero => simp [consTape]
    | succ k =>
      dsimp [consTape, vx]
      have ha : i + (k + 1) = i + 1 + k := by omega
      rw [ha]
  have hed : deBruijnEdgeNeg g p r (x i) vx = true := by
    dsimp [deBruijnEdgeNeg]
    rw [beq_iff_eq, ← hsh, iterLP_shift, hx i]
  have hxi : x i = predBitNeg g p r vx := (q_neg_pred_iff g p r hr vx (x i)).mp hed
  have hpred_eq : predBitNeg g p r vx = predBitNeg g p r (fun k => (windowMask x (i + 1) L).testBit k) := by
    dsimp [predBitNeg]
    apply iterLP_local
    intro k hk
    have hcx : consTape false vx (r + k) = vx (r + k - 1) := by
      have hpos : r + k = (r + k - 1) + 1 := by omega
      rw [hpos]; rfl
    have hcy : consTape false (fun j => (windowMask x (i + 1) L).testBit j) (r + k) =
        (windowMask x (i + 1) L).testBit (r + k - 1) := by
      have hpos : r + k = (r + k - 1) + 1 := by omega
      rw [hpos]; rfl
    rw [hcx, hcy, windowMask_testBit]
    have hlt : r + k - 1 < L := by omega
    simp [hlt, vx]
  rw [windowMask_shift_eq x i L hL, hxi, hpred_eq]
  rfl

private theorem backward_det_of_predState (pred : Nat → Nat) (L : Nat) (hL : 1 ≤ L)
    (W : Nat) (x y : Nat → Bool)
    (hx : ∀ i, windowMask x i L = pred (windowMask x (i + 1) L))
    (hy : ∀ i, windowMask y i L = pred (windowMask y (i + 1) L))
    (hwin : ∀ k < L, x (W + k) = y (W + k)) :
    ∀ i < W + L, x i = y i := by
  have hmaskW : windowMask x W L = windowMask y W L := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [windowMask_testBit, windowMask_testBit]
    by_cases hk : k < L
    · simp [hk, hwin k hk]
    · simp [hk]
  have hwalk_x : ∀ j ≤ W, windowMask x (W - j) L = uniqueRevWalk pred (windowMask x W L) j := by
    apply rev_walk_unique_aux pred W (windowMask x W L) (fun j => windowMask x (W - j) L)
    · simp
    · intro j hj
      have h1 : W - (j + 1) + 1 = W - j := by omega
      have hs := hx (W - (j + 1))
      rwa [h1] at hs
  have hwalk_y : ∀ j ≤ W, windowMask y (W - j) L = uniqueRevWalk pred (windowMask y W L) j := by
    apply rev_walk_unique_aux pred W (windowMask y W L) (fun j => windowMask y (W - j) L)
    · simp
    · intro j hj
      have h1 : W - (j + 1) + 1 = W - j := by omega
      have hs := hy (W - (j + 1))
      rwa [h1] at hs
  intro i hi
  by_cases hiw : i < W
  · have hwx := hwalk_x (W - i) (by omega)
    have hwy := hwalk_y (W - i) (by omega)
    have hsub : W - (W - i) = i := by omega
    rw [hsub] at hwx hwy
    have hmeq : windowMask x i L = windowMask y i L := by rw [hwx, hwy, hmaskW]
    have hb := congrArg (fun n : Nat => n.testBit 0) hmeq
    rw [windowMask_testBit, windowMask_testBit] at hb
    have h0 : 0 < L := by omega
    simpa [h0] using hb
  · have hsub : i - W < L := by omega
    have hadd : W + (i - W) = i := by omega
    simpa [hadd] using hwin (i - W) hsub

private theorem iterLP_g30_eq_orbit (z : Int → Bool) (origin : Int) (p : Nat) :
    ∀ i : Nat,
      iterLP Rule30Realization.g30 p (fun k => z (origin + k)) i =
        Rule30RingOrbits.orbit z p (origin + i) := by
  induction p with
  | zero => intro i; rfl
  | succ p ih =>
    intro i
    dsimp [iterLP, stepLP, Rule30Realization.g30]
    rw [ih i, ih (i + 1), ih (i + 2)]
    show xor (Rule30RingOrbits.orbit z p (origin + i))
          (Rule30RingOrbits.orbit z p (origin + ((i + 1 : Nat) : Int)) ||
           Rule30RingOrbits.orbit z p (origin + ((i + 2 : Nat) : Int))) =
         xor (Rule30RingOrbits.orbit z p (origin + i))
          (Rule30RingOrbits.orbit z p (origin + i + 1) ||
           Rule30RingOrbits.orbit z p (origin + i + 2))
    rw [show origin + ((i + 1 : Nat) : Int) = origin + i + 1 by omega,
        show origin + ((i + 2 : Nat) : Int) = origin + i + 2 by omega]

private theorem rule30_solution_predState (p : Nat) (s : Int) (hs : s ≠ (p : Int))
    (z : Int → Bool) (hz : ∀ j : Int, Rule30Realization.evol z p (j + s) = z j)
    (origin : Int) (i : Nat) :
    windowMask (fun k => z (origin + k)) i (rule30ShiftWidth p s) =
      rule30PredState p s (windowMask (fun k => z (origin + k)) (i + 1) (rule30ShiftWidth p s)) := by
  by_cases hlt : s < (p : Int)
  · simp only [rule30ShiftWidth, rule30PredState, hlt, ↓reduceIte]
    apply q_pos_windowMask_step Rule30Realization.g30 p ((p : Int) - s).toNat (by omega)
    intro k
    rw [iterLP_g30_eq_orbit, Rule30RingOrbits.orbit_evol]
    have hidx : origin + (k : Int) + (p : Int) = (origin + ((k + ((p : Int) - s).toNat : Nat) : Int)) + s := by
      omega
    rw [hidx, hz]
  · simp only [rule30ShiftWidth, rule30PredState, hlt, ↓reduceIte]
    apply q_neg_windowMask_step Rule30Realization.g30 p (s - (p : Int)).toNat (by omega)
    intro k
    rw [iterLP_g30_eq_orbit, Rule30RingOrbits.orbit_evol]
    have hidx : origin + ((k + (s - (p : Int)).toNat : Nat) : Int) + (p : Int) =
        (origin + (k : Int)) + s := by omega
    rw [hidx, hz]

/-! ### Public headline theorems -/

/-- For every left-permutive radius-`(0, 2)` one-sided cellular automaton `stepLP g`, every `p : Nat`,
and every positive right shift `q ≥ 1` (with `L = Nat.max (2 * p) q`), every de Bruijn target state
`v` has unique incoming predecessor bit `predBitPos g p q v`, every solution of
`∀ i, iterLP g p x i = x (i + q)` obeys the reverse-functional `L`-bit de Bruijn recurrence
`predStatePos g p q`, any two solutions agreeing on `[W, W + L)` agree on `[0, W + L)`, and the
constant-size `2 ^ L`-element list `revWalkCover (predStatePos g p q) L W` contains the length-`(W + L)`
prefix of every solution for all `W : Nat`. -/
theorem left_permutive_q_pos_unique_pred_and_backward_det
    (g : Bool → Bool → Bool) (p q : Nat) (hq : 1 ≤ q) :
    (∀ (v : Nat → Bool) (b : Bool),
      deBruijnEdgePos g p q b v = true ↔ b = predBitPos g p q v) ∧
    (∀ (x : Nat → Bool), (∀ i, iterLP g p x i = x (i + q)) →
      ∀ i, windowMask x i (Nat.max (2 * p) q) =
        predStatePos g p q (windowMask x (i + 1) (Nat.max (2 * p) q)) ∧
        windowMask x i (Nat.max (2 * p) q) < 2 ^ Nat.max (2 * p) q) ∧
    (∀ (W : Nat) (x y : Nat → Bool),
      (∀ i, iterLP g p x i = x (i + q)) →
      (∀ i, iterLP g p y i = y (i + q)) →
      (∀ k < Nat.max (2 * p) q, x (W + k) = y (W + k)) →
      ∀ i < W + Nat.max (2 * p) q, x i = y i) ∧
    (∀ (W : Nat),
      (revWalkCover (predStatePos g p q) (Nat.max (2 * p) q) W).length = 2 ^ Nat.max (2 * p) q ∧
      ∀ (x : Nat → Bool), (∀ i, iterLP g p x i = x (i + q)) →
        (List.range (W + Nat.max (2 * p) q)).map x ∈
          revWalkCover (predStatePos g p q) (Nat.max (2 * p) q) W) := by
  have hL : 1 ≤ Nat.max (2 * p) q := Nat.le_trans hq (Nat.le_max_right (2 * p) q)
  refine ⟨q_pos_pred_iff g p q hq, ?_, ?_, ?_⟩
  · intro x hx i
    exact ⟨q_pos_windowMask_step g p q hq x hx i, windowMask_lt x i _⟩
  · intro W x y hx hy hwin
    exact backward_det_of_predState (predStatePos g p q) (Nat.max (2 * p) q) hL W x y
      (q_pos_windowMask_step g p q hq x hx) (q_pos_windowMask_step g p q hq y hy) hwin
  · intro W
    refine ⟨by simp [revWalkCover], fun x hx => ?_⟩
    exact word_mem_revWalkCover (predStatePos g p q) (Nat.max (2 * p) q) W hL x
      (fun i _ => q_pos_windowMask_step g p q hq x hx i)

/-- For every left-permutive radius-`(0, 2)` one-sided cellular automaton `stepLP g`, every `p : Nat`,
and every negative shift magnitude `r ≥ 1` (with `L = 2 * p + r`), every de Bruijn target state `v`
has unique incoming predecessor bit `predBitNeg g p r v`, every solution of
`∀ i, iterLP g p x (i + r) = x i` obeys the reverse-functional `L`-bit de Bruijn recurrence
`predStateNeg g p r`, any two solutions agreeing on `[W, W + L)` agree on `[0, W + L)`, and the
constant-size `2 ^ L`-element list `revWalkCover (predStateNeg g p r) L W` contains the length-`(W + L)`
prefix of every solution for all `W : Nat`. -/
theorem left_permutive_q_neg_unique_pred_and_backward_det
    (g : Bool → Bool → Bool) (p r : Nat) (hr : 1 ≤ r) :
    (∀ (v : Nat → Bool) (b : Bool),
      deBruijnEdgeNeg g p r b v = true ↔ b = predBitNeg g p r v) ∧
    (∀ (x : Nat → Bool), (∀ i, iterLP g p x (i + r) = x i) →
      ∀ i, windowMask x i (2 * p + r) =
        predStateNeg g p r (windowMask x (i + 1) (2 * p + r)) ∧
        windowMask x i (2 * p + r) < 2 ^ (2 * p + r)) ∧
    (∀ (W : Nat) (x y : Nat → Bool),
      (∀ i, iterLP g p x (i + r) = x i) →
      (∀ i, iterLP g p y (i + r) = y i) →
      (∀ k < 2 * p + r, x (W + k) = y (W + k)) →
      ∀ i < W + (2 * p + r), x i = y i) ∧
    (∀ (W : Nat),
      (revWalkCover (predStateNeg g p r) (2 * p + r) W).length = 2 ^ (2 * p + r) ∧
      ∀ (x : Nat → Bool), (∀ i, iterLP g p x (i + r) = x i) →
        (List.range (W + (2 * p + r))).map x ∈
          revWalkCover (predStateNeg g p r) (2 * p + r) W) := by
  have hL : 1 ≤ 2 * p + r := by omega
  refine ⟨q_neg_pred_iff g p r hr, ?_, ?_, ?_⟩
  · intro x hx i
    exact ⟨q_neg_windowMask_step g p r hr x hx i, windowMask_lt x i _⟩
  · intro W x y hx hy hwin
    exact backward_det_of_predState (predStateNeg g p r) (2 * p + r) hL W x y
      (q_neg_windowMask_step g p r hr x hx) (q_neg_windowMask_step g p r hr y hy) hwin
  · intro W
    refine ⟨by simp [revWalkCover], fun x hx => ?_⟩
    exact word_mem_revWalkCover (predStateNeg g p r) (2 * p + r) W hL x
      (fun i _ => q_neg_windowMask_step g p r hr x hx i)

/-- On any reverse-functional graph (`u → v ↔ u = pred v`), every reverse-indexed walk of horizon `W`
ending at `v` coincides with `uniqueRevWalk pred v` on `0 .. W`, and no figure-eight exists: any two
periodic directed trajectories sharing a vertex coincide identically forward. -/
theorem rev_functional_graph_unique_walk_and_no_figure_eight (pred : Nat → Nat) :
    (∀ (W v : Nat) (w : Nat → Nat),
      w 0 = v → (∀ j < W, w (j + 1) = pred (w j)) →
      ∀ j ≤ W, w j = uniqueRevWalk pred v j) ∧
    (∀ (c1 c2 : Nat → Nat) (m1 m2 : Nat),
      1 ≤ m1 → 1 ≤ m2 →
      (∀ t, c1 (t + m1) = c1 t) → (∀ t, c2 (t + m2) = c2 t) →
      (∀ t, c1 t = pred (c1 (t + 1))) → (∀ t, c2 t = pred (c2 (t + 1))) →
      ∀ t1 t2 : Nat, c1 t1 = c2 t2 → ∀ k : Nat, c1 (t1 + k) = c2 (t2 + k)) :=
  ⟨rev_walk_unique_aux pred, rev_no_figure_eight_aux pred⟩

/-- Direct instantiation on Rule 30 (`Rule30Realization.evol` and `Rule30RingOrbits.orbit`) for every
step `p : Nat` and every off-light-speed shift `s ≠ p`:
1. `iterLP Rule30Realization.g30` agrees pointwise with `Rule30RingOrbits.orbit` and shifted
   `Rule30Realization.evol`.
2. Every bi-infinite solution `∀ j, Rule30Realization.evol z p (j + s) = z j` traces a
   reverse-functional de Bruijn walk on `rule30ShiftWidth p s`-bit states `< 2 ^ rule30ShiftWidth p s`.
3. No figure-eight exists among spatially periodic solutions: any two periodic solutions sharing one
   `rule30ShiftWidth p s`-cell block coincide identically forward.
4. For every `W : Nat`, the constant-size `2 ^ rule30ShiftWidth p s`-element list
   `revWalkCover (rule30PredState p s) (rule30ShiftWidth p s) W` contains the length-`(W + rule30ShiftWidth p s)`
   spatial word of every solution at every origin. -/
theorem rule30_off_lightspeed_rev_functional_and_constant_words
    (p : Nat) (s : Int) (hs : s ≠ (p : Int)) :
    (∀ (z : Int → Bool) (origin : Int) (i : Nat),
      iterLP Rule30Realization.g30 p (fun k => z (origin + k)) i =
        Rule30RingOrbits.orbit z p (origin + i) ∧
      Rule30RingOrbits.orbit z p (origin + i) =
        Rule30Realization.evol z p (origin + i + p)) ∧
    (∀ (z : Int → Bool), (∀ j : Int, Rule30Realization.evol z p (j + s) = z j) →
      ∀ (origin : Int) (i : Nat),
        windowMask (fun k => z (origin + k)) i (rule30ShiftWidth p s) =
          rule30PredState p s (windowMask (fun k => z (origin + k)) (i + 1) (rule30ShiftWidth p s)) ∧
        windowMask (fun k => z (origin + k)) i (rule30ShiftWidth p s) < 2 ^ rule30ShiftWidth p s) ∧
    (∀ (z1 z2 : Int → Bool) (m1 m2 : Nat) (t1 t2 : Int),
      1 ≤ m1 → 1 ≤ m2 →
      (∀ j : Int, Rule30Realization.evol z1 p (j + s) = z1 j) →
      (∀ j : Int, Rule30Realization.evol z2 p (j + s) = z2 j) →
      (∀ j : Int, z1 (j + m1) = z1 j) →
      (∀ j : Int, z2 (j + m2) = z2 j) →
      (∀ k < rule30ShiftWidth p s, z1 (t1 + k) = z2 (t2 + k)) →
      ∀ k : Nat, z1 (t1 + k) = z2 (t2 + k)) ∧
    (∀ (W : Nat),
      (revWalkCover (rule30PredState p s) (rule30ShiftWidth p s) W).length =
        2 ^ rule30ShiftWidth p s ∧
      ∀ (z : Int → Bool), (∀ j : Int, Rule30Realization.evol z p (j + s) = z j) →
        ∀ (origin : Int),
          (List.range (W + rule30ShiftWidth p s)).map (fun k : Nat => z (origin + k)) ∈
            revWalkCover (rule30PredState p s) (rule30ShiftWidth p s) W) := by
  have hL : 1 ≤ rule30ShiftWidth p s := by
    unfold rule30ShiftWidth
    by_cases hlt : s < (p : Int)
    · simp only [hlt, ↓reduceIte]
      exact Nat.le_trans (by omega : 1 ≤ ((p : Int) - s).toNat) (Nat.le_max_right (2 * p) _)
    · simp only [hlt, ↓reduceIte]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z origin i
    exact ⟨iterLP_g30_eq_orbit z origin p i, Rule30RingOrbits.orbit_evol z p (origin + i)⟩
  · intro z hz origin i
    exact ⟨rule30_solution_predState p s hs z hz origin i, windowMask_lt _ i _⟩
  · intro z1 z2 m1 m2 t1 t2 hm1 hm2 hz1 hz2 hp1 hp2 hwin k
    let L := rule30ShiftWidth p s
    let c1 : Nat → Nat := fun n => windowMask (fun j => z1 (t1 + j)) n L
    let c2 : Nat → Nat := fun n => windowMask (fun j => z2 (t2 + j)) n L
    have hc1p : ∀ t, c1 (t + m1) = c1 t := by
      intro t
      apply Nat.eq_of_testBit_eq
      intro j
      dsimp [c1]
      rw [windowMask_testBit, windowMask_testBit]
      by_cases hj : j < L
      · simp only [hj, ↓reduceIte]
        have ha : t1 + ((t + m1 + j : Nat) : Int) = (t1 + ((t + j : Nat) : Int)) + m1 := by omega
        rw [ha, hp1]
      · simp [hj]
    have hc2p : ∀ t, c2 (t + m2) = c2 t := by
      intro t
      apply Nat.eq_of_testBit_eq
      intro j
      dsimp [c2]
      rw [windowMask_testBit, windowMask_testBit]
      by_cases hj : j < L
      · simp only [hj, ↓reduceIte]
        have ha : t2 + ((t + m2 + j : Nat) : Int) = (t2 + ((t + j : Nat) : Int)) + m2 := by omega
        rw [ha, hp2]
      · simp [hj]
    have hc1e : ∀ t, c1 t = rule30PredState p s (c1 (t + 1)) :=
      fun t => rule30_solution_predState p s hs z1 hz1 t1 t
    have hc2e : ∀ t, c2 t = rule30PredState p s (c2 (t + 1)) :=
      fun t => rule30_solution_predState p s hs z2 hz2 t2 t
    have hhub : c1 0 = c2 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      dsimp [c1, c2]
      rw [windowMask_testBit, windowMask_testBit]
      by_cases hj : j < L
      · simp only [hj, ↓reduceIte, Nat.zero_add]
        exact hwin j hj
      · simp [hj]
    have hck := rev_no_figure_eight_aux (rule30PredState p s) c1 c2 m1 m2 hm1 hm2
      hc1p hc2p hc1e hc2e 0 0 hhub k
    rw [Nat.zero_add] at hck
    have hb := congrArg (fun n : Nat => n.testBit 0) hck
    dsimp [c1, c2] at hb
    rw [windowMask_testBit, windowMask_testBit] at hb
    have h0 : 0 < L := by omega
    simpa [h0] using hb
  · intro W
    refine ⟨by simp [revWalkCover], fun z hz origin => ?_⟩
    exact word_mem_revWalkCover (rule30PredState p s) (rule30ShiftWidth p s) W hL
      (fun k => z (origin + k)) (fun i _ => rule30_solution_predState p s hs z hz origin i)

end Ruliology.CellularAutomata.Rule30LeftPermutiveShiftNoGo
