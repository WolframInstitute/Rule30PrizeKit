module

public import Ruliology.CellularAutomata.Rule30Certificates.ApexNonlinearityW2

/-!
# Width-3 19-variable certificate and soundness engine for Rule30ApexNonlinearityLadder

Stores the 19-variable width-3 window-operator transition tables, state classes,
integer sub-eigenvector witness for `26217 / 10000`, base-step anchor at `step = 13`,
deduplicated 32-state `nt = 4` seed verification, and end-to-end soundness theorems
(`w3X_le_goodExact`, `w3X_sum_eq`, `w3_subeig_26217`) supporting
`Ruliology.CellularAutomata.Rule30ApexNonlinearityLadder`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.ApexNonlinearityW3

set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30LightSpeedEntropy (bv)
open Ruliology.CellularAutomata.Rule30Certificates.ApexNonlinearityW2

/-- Decode state `st < 32` into its odd window value `x1` in `{1, 3, 5, 7}`. -/
def w3X1 (st : Nat) : Nat := (st / 8) * 2 + 1

/-- Decode state `st < 32` into its even window value `x2` in `{0, 2, 4, 6}`. -/
def w3X2 (st : Nat) : Nat := ((st / 2) % 4) * 2

/-- Decode state `st < 32` into its boundary bit `b`. -/
def w3B (st : Nat) : Bool := st % 2 == 1

/-- Encode `(x1, x2, b)` with odd `x1 < 8` and even `x2 < 8` as a state index `< 32`. -/
def w3Idx (x1 x2 : Nat) (b : Bool) : Nat :=
  (x1 / 2) * 8 + (x2 / 2) * 2 + bv b

/-- Single `(u1, u2)` branch of the width-3 window operator on state `st < 32`. -/
def w3Branch (st u1 u2 : Nat) : Nat × List Nat :=
  let x1 := w3X1 st
  let x2 := w3X2 st
  let b := w3B st
  let t1 := apexStep ((x1 + u1 * 8) * 4 + bv b * 2)
  let t2 := apexStep ((x2 + u2 * 8) * 4 + bv b * 2)
  let d := t1 ^^^ t2
  if d.testBit 0 then
    let nx1_0 := t1 % 8; let nx2_0 := t2 % 8
    let (a0, b0) := if nx1_0 % 2 == 0 then (nx2_0, nx1_0) else (nx1_0, nx2_0)
    let nx1_1 := (t1 ^^^ 1) % 8; let nx2_1 := (t2 ^^^ 1) % 8
    let (a1, b1) := if nx1_1 % 2 == 0 then (nx2_1, nx1_1) else (nx1_1, nx2_1)
    (2, [w3Idx a0 b0 false, w3Idx a0 b0 true, w3Idx a1 b1 false, w3Idx a1 b1 true])
  else if d.testBit 1 then
    let nx1 := (t1 >>> 1) % 8; let nx2 := (t2 >>> 1) % 8
    let (a, c) := if nx1 % 2 == 0 then (nx2, nx1) else (nx1, nx2)
    (1, [w3Idx a c false, w3Idx a c true])
  else if d.testBit 2 then
    let nx1 := (t1 >>> 2) % 8; let nx2 := (t2 >>> 2) % 8
    let bn := t1.testBit 1
    let (a, c) := if nx1 % 2 == 0 then (nx2, nx1) else (nx1, nx2)
    (0, [w3Idx a c bn])
  else
    (0, [])

/-- Twenty classes covering 30 of the 32 width-3 states. The lists omit indices 3 and 7. -/
def w3Members : Array (List Nat) :=
  #[ [0], [1], [2, 6], [4], [5], [8, 16, 24], [9], [10, 14, 18, 22, 26, 30],
     [11], [12, 20, 28], [13], [15], [17], [19], [21], [23], [25], [27], [29], [31] ]

/-- Class membership for each of the 19 width-3 certificate variables. -/
def w3Vars : Array (List Nat) :=
  #[ [0, 2, 3, 5, 7, 9], [0, 3, 5, 9], [1, 4, 12, 14, 16, 18], [2], [2, 3, 7, 9],
     [2, 7], [5, 7, 9], [5, 9], [6, 10], [6, 10, 16, 18], [7], [7, 9], [11],
     [11, 13], [11, 13, 15, 19], [11, 19], [17], [17, 19], [19] ]

/-- Position shift `dp` in `{0, 1, 2}` associated with each of the 19 variables. -/
def w3VarDp : Array Nat :=
  #[ 2, 2, 1, 2, 2, 2, 2, 2, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0, 0 ]

/-- Weighted adjacency list of the 19-variable linear lower-bound operator. -/
def w3Adj : Array (List (Nat × Nat)) :=
  #[ [(6, 1), (5, 1)], [(9, 1), (7, 1), (5, 1)], [(0, 1)], [(18, 2), (10, 2)],
     [(14, 1), (10, 1), (11, 1)], [(17, 1), (15, 1), (10, 2)], [(6, 1), (5, 1)],
     [(8, 1), (7, 1), (5, 1)], [(2, 1), (1, 1)], [(2, 1), (1, 1)],
     [(12, 1), (16, 1), (10, 2)], [(13, 1), (10, 1), (11, 1)], [(4, 1)],
     [(4, 1)], [(0, 1)], [(0, 1)], [(7, 1)], [(1, 1)], [(1, 1)] ]

/-- Positive integer sub-eigenvector witness for `26217 / 10000`. -/
def w3VInt : Array Nat :=
  #[ 593986, 846325, 226562, 1000000, 764235, 963288, 593986, 846325, 409228,
     409228, 988057, 789004, 291500, 291500, 226562, 226562, 322811, 322811, 322811 ]

/-- Seed lower bounds at `nt = 4` for `k < 19` and `p` in `[2, 6]`. -/
def w3SeedX4 : Array (Array Nat) :=
  #[ #[0,0,0,0,2], #[0,0,0,0,2], #[0,0,0,0,4], #[0,0,0,0,6], #[0,0,0,0,3],
     #[0,0,0,0,4], #[0,0,0,0,2], #[0,0,0,0,2], #[0,0,0,0,4], #[0,0,0,0,4],
     #[0,0,0,0,4], #[0,0,0,0,3], #[0,0,0,6,0], #[0,0,0,6,0], #[0,0,0,4,0],
     #[0,0,0,4,0], #[0,0,0,4,4], #[0,0,0,4,4], #[0,0,0,4,4] ]

/-- Maximum required `nt = 4` seed bound per state `st < 32` at `p = 5`. -/
def w3SeedReq5 : Array Nat :=
  #[ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 4 ]

/-- Maximum required `nt = 4` seed bound per state `st < 32` at `p = 6`. -/
def w3SeedReq6 : Array Nat :=
  #[ 2, 4, 6, 0, 3, 4, 6, 0, 2, 4, 4, 0, 3, 4, 4, 0, 2, 4, 4, 0, 3, 4, 4, 0, 2, 4, 4, 4, 3, 4, 4, 4 ]

/-- Expand all member states `< 32` belonging to variable `k < 19`. -/
def w3VarStates (k : Nat) : List Nat :=
  ((w3Vars.getD k []).map (fun c => w3Members.getD c [])).flatten

/-- Expand weighted edges of `w3Adj[k]` into a flat list of target variable slots. -/
def w3AdjSlots (k : Nat) : List Nat :=
  ((w3Adj.getD k []).map (fun (j, wt) => List.replicate wt j)).flatten

/-- Structurally recursive slot-matching search over a list of candidate target states. -/
def matchSlotsTry (allowed : List Nat) (cont : List Nat → Bool) (pre : List Nat) : List Nat → Bool
  | [] => false
  | t :: ts =>
    if allowed.contains t && cont (pre ++ ts) then true
    else matchSlotsTry allowed cont (pre ++ [t]) ts

/-- Check whether `slots` injects into `terms` with each slot `j` mapped to `w3VarStates j`. -/
def matchSlots : List Nat → List Nat → Bool
  | [], _ => true
  | j :: js, terms => matchSlotsTry (w3VarStates j) (matchSlots js) [] terms

/-- Verification check for all 19 variables, all member states, and all 16 `(u1, u2)` branches. -/
def checkAllW3Edges : Bool :=
  (List.range 19).all (fun k =>
    let dpk := w3VarDp.getD k 0
    let slots := w3AdjSlots k
    (w3VarStates k).all (fun st =>
      (List.range 4).all (fun u1 =>
        (List.range 4).all (fun u2 =>
          let (dp, terms) := w3Branch st u1 u2
          dp == dpk && matchSlots slots terms))))

theorem checkAllW3Edges_true : checkAllW3Edges = true := by decide +kernel +kernel

/-- Sub-eigenvector check `26217 * v_k ≤ 10000 * (M v)_k` for all `k < 19`. -/
def checkW3SubEig : Bool :=
  (List.range 19).all (fun k =>
    let lhs := 10000 * (w3Adj.getD k []).foldl (fun acc (j, wt) => acc + wt * w3VInt.getD j 0) 0
    let rhs := 26217 * w3VInt.getD k 0
    rhs ≤ lhs)

theorem checkW3SubEig_true : checkW3SubEig = true := by decide +kernel +kernel

/-- Linear recurrence for the `p`-summed 19-vector `sW3Step` at `nt = step + 4`. -/
def sW3Step : Nat → Array Nat
  | 0 => Array.ofFn (fun (k : Fin 19) =>
      let row := w3SeedX4.getD k.val #[]
      row.foldl (· + ·) 0)
  | n + 1 =>
    let prev := sW3Step n
    Array.ofFn (fun (k : Fin 19) =>
      (w3Adj.getD k.val []).foldl (fun acc (j, wt) => acc + wt * prev.getD j 0) 0)

/-- Base check at `nt = 17` (`step = 13`): `w3VInt[k] ≤ sW3Step 13 [k]` for all `k < 19`. -/
def checkW3Base17 : Bool :=
  let s17 := sW3Step 13
  (List.range 19).all (fun k => w3VInt.getD k 0 ≤ s17.getD k 0)

theorem checkW3Base17_true : checkW3Base17 = true := by decide +kernel +kernel

/-- Check that `w3SeedX4` is zero on `p ∈ {2, 3, 4}` and bounded by `w3SeedReq5`/`w3SeedReq6` on `p ∈ {5, 6}`. -/
def checkW3Seed4Table : Bool :=
  (List.range 19).all (fun k =>
    let row := w3SeedX4.getD k #[]
    row.getD 0 0 == 0 && row.getD 1 0 == 0 && row.getD 2 0 == 0 &&
    (w3VarStates k).all (fun st =>
      row.getD 3 0 ≤ w3SeedReq5.getD st 0 &&
      row.getD 4 0 ≤ w3SeedReq6.getD st 0))

theorem checkW3Seed4Table_true : checkW3Seed4Table = true := by decide +kernel +kernel

private theorem w3VarDp_le_two : ∀ i < 19, w3VarDp.getD i 0 ≤ 2 := by decide +kernel +kernel

private theorem w3Adj_lt_19 :
    (List.range 19).all (fun i => (w3Adj.getD i []).all (fun e => e.1 < 19)) = true := by decide +kernel

private theorem w3VarStates_lt_32 :
    (List.range 19).all (fun i => (w3VarStates i).all (fun s => s < 32)) = true := by decide +kernel

private theorem w3AdjSlots_lt_19 :
    (List.range 19).all (fun i => (w3AdjSlots i).all (fun x => x < 19)) = true := by decide +kernel

private def checkW3Seed4Req5 : Bool :=
  (List.range 32).all (fun st =>
    let v := w3SeedReq5.getD st 0
    if v == 0 then true
    else
      (List.range 4).all (fun h1 =>
        (List.range 4).all (fun h2 =>
          v ≤ goodExact (w3X1 st + 8 * h1) (w3X2 st + 8 * h2) (w3B st) 5 4)))

private theorem checkW3Seed4Req5_true : checkW3Seed4Req5 = true := by decide +kernel +kernel

private def checkW3Seed4Req6 : Bool :=
  (List.range 32).all (fun st =>
    let v := w3SeedReq6.getD st 0
    if v == 0 then true
    else
      (List.range 2).all (fun h1 =>
        (List.range 2).all (fun h2 =>
          v ≤ goodExact (w3X1 st + 8 * h1) (w3X2 st + 8 * h2) (w3B st) 6 4)))

private theorem checkW3Seed4Req6_true : checkW3Seed4Req6 = true := by decide +kernel +kernel

/-- Position-resolved 19-variable lower bound `w3X step k p` (`nt = step + 4`, supported on `p ∈ [2, 2*(step+4) - 2]`). -/
def w3X : Nat → Nat → Nat → Nat
  | 0, k, p => if 2 ≤ p ∧ p ≤ 6 then (w3SeedX4.getD k #[]).getD (p - 2) 0 else 0
  | n + 1, k, p =>
    let dp := w3VarDp.getD k 0
    if p < dp then 0
    else (w3Adj.getD k []).foldl (fun acc (j, wt) => acc + wt * w3X n j (p - dp)) 0

/-- Self-sealing interior support invariant: `w3X n k p = 0` outside `[2, 2*(n+4) - 2]`. -/
theorem w3X_support (n : Nat) :
    ∀ k < 19, ∀ p, (p < 2 ∨ 2 * (n + 4) - 2 < p) → w3X n k p = 0 := by
  induction n with
  | zero =>
    intro k _ p hp
    simp only [w3X]
    split
    · omega
    · rfl
  | succ n ih =>
    intro k hk p hp
    have hdp : w3VarDp.getD k 0 ≤ 2 := by
      exact w3VarDp_le_two k hk
    have hadj : ∀ e ∈ w3Adj.getD k [], e.1 < 19 := by
      have h1 := List.all_eq_true.mp w3Adj_lt_19 k (List.mem_range.mpr hk)
      intro e he
      exact of_decide_eq_true (List.all_eq_true.mp h1 e he)
    simp only [w3X]
    split
    · rfl
    · next hge =>
      have hfold : ∀ (l : List (Nat × Nat)) (acc : Nat), acc = 0 →
          (∀ e ∈ l, e.1 < 19) →
          l.foldl (fun a (j, wt) => a + wt * w3X n j (p - w3VarDp.getD k 0)) acc = 0 := by
        intro l
        induction l with
        | nil => intro acc hacc _; exact hacc
        | cons e es ihl =>
          intro acc hacc hall
          simp only [List.foldl_cons]
          apply ihl
          · have he : e.1 < 19 := hall e (List.mem_cons_self ..)
            have hz := ih e.1 he (p - w3VarDp.getD k 0) (by omega)
            rw [hacc, hz, Nat.mul_zero, Nat.add_zero]
          · intro x hx; exact hall x (List.mem_cons_of_mem _ hx)
      exact hfold _ 0 rfl hadj

/-- Exact `p`-sum equality: `∑_{p=2}^{2*(n+4)-2} w3X n k p = (sW3Step n).getD k 0` for ALL `n, k < 19`! -/
theorem w3X_sum_eq (n : Nat) :
    ∀ k < 19, sumRangeNat (2 * (n + 4) - 1) (fun p => w3X n k p) = (sW3Step n).getD k 0 := by
  induction n with
  | zero =>
    intro k hk
    have : (List.range 19).all (fun i =>
      sumRangeNat 7 (fun p => w3X 0 i p) == (sW3Step 0).getD i 0) = true := by decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp this k (List.mem_range.mpr hk))
  | succ n ih =>
    intro k hk
    have hdp : w3VarDp.getD k 0 ≤ 2 := by
      exact w3VarDp_le_two k hk
    have hadj : ∀ e ∈ w3Adj.getD k [], e.1 < 19 := by
      have h1 := List.all_eq_true.mp w3Adj_lt_19 k (List.mem_range.mpr hk)
      intro e he
      exact of_decide_eq_true (List.all_eq_true.mp h1 e he)
    -- `sumRangeNat (2*(n+5) - 1) (fun p => w3X (n+1) k p)`:
    -- For each `j < 19`, `sumRangeNat (2*(n+5)-1) (fun p => if p < dp then 0 else w3X n j (p - dp)) = sumRangeNat (2*(n+4)-1) (w3X n j)`!
    have hshift : ∀ j < 19,
        sumRangeNat (2 * (n + 1 + 4) - 1) (fun p => if p < w3VarDp.getD k 0 then 0 else w3X n j (p - w3VarDp.getD k 0)) =
        sumRangeNat (2 * (n + 4) - 1) (fun p => w3X n j p) := by
      intro j hj
      let dp := w3VarDp.getD k 0
      have hlen : 2 * (n + 1 + 4) - 1 = dp + (2 * (n + 4) - 1) + (2 - dp) := by omega
      rw [hlen, sumRangeNat_add_range, sumRangeNat_add_range]
      have hz1 : sumRangeNat dp (fun p => if p < dp then 0 else w3X n j (p - dp)) = 0 := by
        have : ∀ p < dp, (if p < dp then 0 else w3X n j (p - dp)) = 0 := fun p hp => ite_eq_left hp
        rw [sumRangeNat_congr dp _ (fun _ => 0) this]
        clear this; induction dp with | zero => rfl | succ d ihd => simp only [sumRangeNat, ihd, Nat.add_zero]
      have hmid : sumRangeNat (2 * (n + 4) - 1) (fun i => if dp + i < dp then 0 else w3X n j (dp + i - dp)) =
          sumRangeNat (2 * (n + 4) - 1) (fun p => w3X n j p) := by
        apply sumRangeNat_congr; intro i _
        rw [ite_eq_right (by omega)]; congr 1; omega
      have hz2 : sumRangeNat (2 - dp) (fun i => if dp + (2 * (n + 4) - 1) + i < dp then 0
          else w3X n j (dp + (2 * (n + 4) - 1) + i - dp)) = 0 := by
        have : ∀ i < 2 - dp, (if dp + (2 * (n + 4) - 1) + i < dp then 0
            else w3X n j (dp + (2 * (n + 4) - 1) + i - dp)) = 0 := by
          intro i _; rw [ite_eq_right (by omega)]
          exact w3X_support n j hj _ (Or.inr (by omega))
        rw [sumRangeNat_congr (2 - dp) _ (fun _ => 0) this]
        clear this; induction (2 - dp) with | zero => rfl | succ d ihd => simp only [sumRangeNat, ihd, Nat.add_zero]
      rw [hz1, hmid, hz2]; omega
    -- Pull `sumRangeNat` inside `foldl`:
    have hfold_sum : ∀ (l : List (Nat × Nat)), (∀ e ∈ l, e.1 < 19) →
        ∀ (init : Nat → Nat),
        sumRangeNat (2 * (n + 1 + 4) - 1) (fun p =>
          if p < w3VarDp.getD k 0 then 0
          else l.foldl (fun acc (j, wt) => acc + wt * w3X n j (p - w3VarDp.getD k 0)) (init p)) =
        l.foldl (fun acc (j, wt) => acc + wt * (sW3Step n).getD j 0)
          (sumRangeNat (2 * (n + 1 + 4) - 1) (fun p => if p < w3VarDp.getD k 0 then 0 else init p)) := by
      intro l
      induction l with
      | nil => intro _ init; rfl
      | cons e es ihl =>
        intro hall init
        simp only [List.foldl_cons]
        rw [ihl (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
        congr 1
        have he : e.1 < 19 := hall e (List.mem_cons_self ..)
        have hsplit : sumRangeNat (2 * (n + 1 + 4) - 1) (fun p =>
            if p < w3VarDp.getD k 0 then 0 else init p + e.2 * w3X n e.1 (p - w3VarDp.getD k 0)) =
            sumRangeNat (2 * (n + 1 + 4) - 1) (fun p => if p < w3VarDp.getD k 0 then 0 else init p) +
            e.2 * sumRangeNat (2 * (n + 1 + 4) - 1) (fun p =>
              if p < w3VarDp.getD k 0 then 0 else w3X n e.1 (p - w3VarDp.getD k 0)) := by
          have hdist : ∀ m c (g : Nat → Nat), c * sumRangeNat m g = sumRangeNat m (fun p => c * g p) := by
            intro m c g; induction m with | zero => rfl | succ m ihm => simp only [sumRangeNat, Nat.mul_add, ihm]
          rw [hdist, ← sumRangeNat_add_fn]
          apply sumRangeNat_congr; intro p _
          split <;> simp only [Nat.add_zero, Nat.mul_zero]
        rw [hsplit, hshift e.1 he, ih e.1 he]
    have hres := hfold_sum (w3Adj.getD k []) hadj (fun _ => 0)
    have hz0 : sumRangeNat (2 * (n + 1 + 4) - 1) (fun p => if p < w3VarDp.getD k 0 then 0 else 0) = 0 := by
      have : ∀ p < 2 * (n + 1 + 4) - 1, (if p < w3VarDp.getD k 0 then 0 else 0) = 0 := by
        intro p _; split <;> rfl
      rw [sumRangeNat_congr _ _ (fun _ => 0) this]
      clear this; induction (2 * (n + 1 + 4) - 1) with | zero => rfl | succ m ihm => simp only [sumRangeNat, ihm, Nat.add_zero]
    rw [hz0] at hres
    have hgetD_ofFn : ∀ (f : Fin 19 → Nat) (i : Nat) (hi : i < 19),
        (Array.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
      intro f i hi; simp [Array.getD, hi]
    change sumRangeNat (2 * (n + 1 + 4) - 1) (fun p =>
        if p < w3VarDp.getD k 0 then 0
        else (w3Adj.getD k []).foldl (fun acc (j, wt) => acc + wt * w3X n j (p - w3VarDp.getD k 0)) 0) =
      (Array.ofFn (fun (i : Fin 19) =>
        (w3Adj.getD i.val []).foldl (fun acc (j, wt) => acc + wt * (sW3Step n).getD j 0) 0)).getD k 0
    rw [hgetD_ofFn _ k hk]
    exact hres

/-- Direct `W = 3` one-step soundness of `w3Branch st u1 u2` against `goodExact`:
for ANY `st < 32`, `p ≥ 2`, `nt`, `h1, h2`, letting `u1 = h1 % 4`, `u2 = h2 % 4`, `(dp, terms) = w3Branch st u1 u2`,
we have `∑_{j ∈ terms} min_{h1', h2'} goodExact (w3X1 j + 8*h1') (w3X2 j + 8*h2') (w3B j) (p - dp) nt ≤ goodExact (w3X1 st + 8*h1) (w3X2 st + 8*h2) (w3B st) p (nt + 1)`! -/
theorem goodExact_w3_step (st : Nat) (hst : st < 32) (p nt : Nat) (hp : 2 ≤ p) (h1 h2 : Nat)
    (F : Nat → Nat → Nat)
    (hF : ∀ j < 32, ∀ a b : Nat, F (p - (w3Branch st (h1 % 4) (h2 % 4)).1) j ≤
      goodExact (w3X1 j + 8 * a) (w3X2 j + 8 * b) (w3B j) (p - (w3Branch st (h1 % 4) (h2 % 4)).1) nt) :
    ((w3Branch st (h1 % 4) (h2 % 4)).2.foldl (fun acc j => acc + F (p - (w3Branch st (h1 % 4) (h2 % 4)).1) j) 0) ≤
      goodExact (w3X1 st + 8 * h1) (w3X2 st + 8 * h2) (w3B st) p (nt + 1) := by
  have hstep := goodExact_step (w3X1 st + 8 * h1) (w3X2 st + 8 * h2) (w3B st) p nt hp
  let t1 := apexStep ((w3X1 st + 8 * h1) * 4 + bv (w3B st) * 2)
  let t2 := apexStep ((w3X2 st + 8 * h2) * 4 + bv (w3B st) * 2)
  let t1' := apexStep ((w3X1 st + (h1 % 4) * 8) * 4 + bv (w3B st) * 2)
  let t2' := apexStep ((w3X2 st + (h2 % 4) * 8) * 4 + bv (w3B st) * 2)
  have hmod32 : ∀ x h, x < 8 →
      (apexStep ((x + 8 * h) * 4 + bv (w3B st) * 2)) % 32 =
      (apexStep ((x + (h % 4) * 8) * 4 + bv (w3B st) * 2)) % 32 := by
    intro x h hx
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_mod_32, testBit_mod_32]
    by_cases hi : i < 5
    · simp only [hi, ↓reduceIte, testBit_apexStep]
      have h128 : ∀ k < 7,
          ((x + 8 * h) * 4 + bv (w3B st) * 2).testBit k =
          ((x + (h % 4) * 8) * 4 + bv (w3B st) * 2).testBit k := by
        intro k hk
        have hm : ((x + 8 * h) * 4 + bv (w3B st) * 2) % 128 =
            ((x + (h % 4) * 8) * 4 + bv (w3B st) * 2) % 128 := by omega
        have tb1 : ((x + 8 * h) * 4 + bv (w3B st) * 2).testBit k =
            (((x + 8 * h) * 4 + bv (w3B st) * 2) % 128).testBit k := by
          rw [testBit_mod_128]; simp only [hk, ↓reduceIte]
        have tb2 : ((x + (h % 4) * 8) * 4 + bv (w3B st) * 2).testBit k =
            (((x + (h % 4) * 8) * 4 + bv (w3B st) * 2) % 128).testBit k := by
          rw [testBit_mod_128]; simp only [hk, ↓reduceIte]
        rw [tb1, tb2, hm]
      rw [h128 i (by omega), h128 (i + 1) (by omega), h128 (i + 2) (by omega)]
    · simp only [hi, ↓reduceIte]
  have hx1lt : w3X1 st < 8 := by dsimp only [w3X1]; omega
  have hx2lt : w3X2 st < 8 := by dsimp only [w3X2]; omega
  have ht1_32 : t1 % 32 = t1' % 32 := hmod32 (w3X1 st) h1 hx1lt
  have ht2_32 : t2 % 32 = t2' % 32 := hmod32 (w3X2 st) h2 hx2lt
  have htb_eq : ∀ z1 z2 k, k < 5 → z1 % 32 = z2 % 32 → z1.testBit k = z2.testBit k := by
    intro z1 z2 k hk hm
    have t1b : z1.testBit k = (z1 % 32).testBit k := by rw [testBit_mod_32]; simp only [hk, ↓reduceIte]
    have t2b : z2.testBit k = (z2 % 32).testBit k := by rw [testBit_mod_32]; simp only [hk, ↓reduceIte]
    rw [t1b, t2b, hm]
  have hmod8_eq : ∀ z1 z2, z1 % 32 = z2 % 32 → z1 % 8 = z2 % 8 := by intro z1 z2 hm; omega
  have hsh1_eq : ∀ z1 z2, z1 % 32 = z2 % 32 → (z1 >>> 1) % 8 = (z2 >>> 1) % 8 := by
    intro z1 z2 hm; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
  have hsh2_eq : ∀ z1 z2, z1 % 32 = z2 % 32 → (z1 >>> 2) % 8 = (z2 >>> 2) % 8 := by
    intro z1 z2 hm; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]; omega
  -- Helper: unpack `(a, c)` swap for `goodExact z1 z2 b' p' nt`:
  have hswap_ge : ∀ (z1 z2 : Nat) (b' : Bool) (dp : Nat),
      (z1 % 2 ≠ z2 % 2) → dp = (w3Branch st (h1 % 4) (h2 % 4)).1 →
      let a := if z1 % 8 % 2 == 0 then z2 % 8 else z1 % 8
      let c := if z1 % 8 % 2 == 0 then z1 % 8 else z2 % 8
      F (p - dp) (w3Idx a c b') ≤ goodExact z1 z2 b' (p - dp) nt := by
    intro z1 z2 b' dp hpar hdp
    subst hdp
    by_cases heven : z1 % 8 % 2 = 0
    · have ha : (if z1 % 8 % 2 == 0 then z2 % 8 else z1 % 8) = z2 % 8 := by simp only [heven, beq_self_eq_true, ↓reduceIte]
      have hc : (if z1 % 8 % 2 == 0 then z1 % 8 else z2 % 8) = z1 % 8 := by simp only [heven, beq_self_eq_true, ↓reduceIte]
      simp only [ha, hc]
      have hidx : w3Idx (z2 % 8) (z1 % 8) b' < 32 := by
        simp only [w3Idx]; have := bv_lt_two b'; omega
      have h1' := hF (w3Idx (z2 % 8) (z1 % 8) b') hidx (z2 / 8) (z1 / 8)
      have hx1e : w3X1 (w3Idx (z2 % 8) (z1 % 8) b') = z2 % 8 := by
        simp only [w3X1, w3Idx]; have := bv_lt_two b'; omega
      have hx2e : w3X2 (w3Idx (z2 % 8) (z1 % 8) b') = z1 % 8 := by
        simp only [w3X2, w3Idx]; have := bv_lt_two b'; omega
      have hbe : w3B (w3Idx (z2 % 8) (z1 % 8) b') = b' := by
        simp only [w3B, w3Idx]; cases b' <;> simp only [bv, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne, beq_iff_eq] <;> omega
      rw [hx1e, hx2e, hbe] at h1'
      have ez2 : z2 % 8 + 8 * (z2 / 8) = z2 := by omega
      have ez1 : z1 % 8 + 8 * (z1 / 8) = z1 := by omega
      rw [ez2, ez1, goodExact_symm] at h1'
      exact h1'
    · have hf : (z1 % 8 % 2 == 0) = false := beq_false_of_ne heven
      have ha : (if z1 % 8 % 2 == 0 then z2 % 8 else z1 % 8) = z1 % 8 := by rw [hf]; rfl
      have hc : (if z1 % 8 % 2 == 0 then z1 % 8 else z2 % 8) = z2 % 8 := by rw [hf]; rfl
      simp only [ha, hc]
      have hidx : w3Idx (z1 % 8) (z2 % 8) b' < 32 := by
        simp only [w3Idx]; have := bv_lt_two b'; omega
      have h1' := hF (w3Idx (z1 % 8) (z2 % 8) b') hidx (z1 / 8) (z2 / 8)
      have hx1e : w3X1 (w3Idx (z1 % 8) (z2 % 8) b') = z1 % 8 := by
        simp only [w3X1, w3Idx]; have := bv_lt_two b'; omega
      have hx2e : w3X2 (w3Idx (z1 % 8) (z2 % 8) b') = z2 % 8 := by
        simp only [w3X2, w3Idx]; have := bv_lt_two b'; omega
      have hbe : w3B (w3Idx (z1 % 8) (z2 % 8) b') = b' := by
        simp only [w3B, w3Idx]; cases b' <;> simp only [bv, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne, beq_iff_eq] <;> omega
      rw [hx1e, hx2e, hbe] at h1'
      have ez1 : z1 % 8 + 8 * (z1 / 8) = z1 := by omega
      have ez2 : z2 % 8 + 8 * (z2 / 8) = z2 := by omega
      rw [ez1, ez2] at h1'
      exact h1'
  -- Now split on `w3Branch st (h1 % 4) (h2 % 4)`:
  have hne_mod2 : ∀ a b : Nat, (a ^^^ b).testBit 0 = true → a % 2 ≠ b % 2 := by
    intro a b h heq
    rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, heq] at h
    cases decide (b % 2 = 1) <;> simp only [Bool.xor_self, Bool.false_eq_true] at h
  have hd0_eq : (t1 ^^^ t2).testBit 0 = (t1' ^^^ t2').testBit 0 := by
    rw [Nat.testBit_xor, Nat.testBit_xor, htb_eq t1 t1' 0 (by omega) ht1_32, htb_eq t2 t2' 0 (by omega) ht2_32]
  have hd1_eq : (t1 ^^^ t2).testBit 1 = (t1' ^^^ t2').testBit 1 := by
    rw [Nat.testBit_xor, Nat.testBit_xor, htb_eq t1 t1' 1 (by omega) ht1_32, htb_eq t2 t2' 1 (by omega) ht2_32]
  have hd2_eq : (t1 ^^^ t2).testBit 2 = (t1' ^^^ t2').testBit 2 := by
    rw [Nat.testBit_xor, Nat.testBit_xor, htb_eq t1 t1' 2 (by omega) ht1_32, htb_eq t2 t2' 2 (by omega) ht2_32]
  by_cases hc0 : (t1' ^^^ t2').testBit 0 = true
  · have hbr0 : w3Branch st (h1 % 4) (h2 % 4) = (2,
        [w3Idx (if t1' % 8 % 2 == 0 then t2' % 8 else t1' % 8) (if t1' % 8 % 2 == 0 then t1' % 8 else t2' % 8) false,
         w3Idx (if t1' % 8 % 2 == 0 then t2' % 8 else t1' % 8) (if t1' % 8 % 2 == 0 then t1' % 8 else t2' % 8) true,
         w3Idx (if (t1' ^^^ 1) % 8 % 2 == 0 then (t2' ^^^ 1) % 8 else (t1' ^^^ 1) % 8) (if (t1' ^^^ 1) % 8 % 2 == 0 then (t1' ^^^ 1) % 8 else (t2' ^^^ 1) % 8) false,
         w3Idx (if (t1' ^^^ 1) % 8 % 2 == 0 then (t2' ^^^ 1) % 8 else (t1' ^^^ 1) % 8) (if (t1' ^^^ 1) % 8 % 2 == 0 then (t1' ^^^ 1) % 8 else (t2' ^^^ 1) % 8) true]) := by
      simp only [w3Branch, t1', t2', hc0, ↓reduceIte]
      cases (apexStep ((w3X1 st + h1 % 4 * 8) * 4 + bv (w3B st) * 2) % 8 % 2 == 0) <;>
        cases ((apexStep ((w3X1 st + h1 % 4 * 8) * 4 + bv (w3B st) * 2) ^^^ 1) % 8 % 2 == 0) <;> rfl
    have hc0' : (t1 ^^^ t2).testBit 0 = true := hd0_eq.trans hc0
    have hge := hstep.1 hc0'
    have hpar0 : t1 % 2 ≠ t2 % 2 := hne_mod2 t1 t2 hc0'
    have hpar1 : (t1 ^^^ 1) % 2 ≠ (t2 ^^^ 1) % 2 := by
      apply hne_mod2
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor]
      rw [Nat.testBit_xor] at hc0'
      generalize t1.testBit 0 = a at hc0' ⊢; generalize t2.testBit 0 = b at hc0' ⊢
      revert hc0'; cases a <;> cases b <;> decide
    have hm1 : t1' % 8 = t1 % 8 := (hmod8_eq t1 t1' ht1_32).symm
    have hm2 : t2' % 8 = t2 % 8 := (hmod8_eq t2 t2' ht2_32).symm
    have hmx1 : (t1' ^^^ 1) % 8 = (t1 ^^^ 1) % 8 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_mod_8, testBit_mod_8]
      by_cases hi : i < 3
      · simp only [hi, ↓reduceIte, Nat.testBit_xor, htb_eq t1 t1' i (by omega) ht1_32]
      · simp only [hi, ↓reduceIte]
    have hmx2 : (t2' ^^^ 1) % 8 = (t2 ^^^ 1) % 8 := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [testBit_mod_8, testBit_mod_8]
      by_cases hi : i < 3
      · simp only [hi, ↓reduceIte, Nat.testBit_xor, htb_eq t2 t2' i (by omega) ht2_32]
      · simp only [hi, ↓reduceIte]
    have hdp2 : (w3Branch st (h1 % 4) (h2 % 4)).1 = 2 := by rw [hbr0]
    have g1 := hswap_ge t1 t2 false 2 hpar0 hdp2.symm
    have g2 := hswap_ge t1 t2 true  2 hpar0 hdp2.symm
    have g3 := hswap_ge (t1 ^^^ 1) (t2 ^^^ 1) false 2 hpar1 hdp2.symm
    have g4 := hswap_ge (t1 ^^^ 1) (t2 ^^^ 1) true  2 hpar1 hdp2.symm
    rw [hbr0]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hm1, hm2, hmx1, hmx2] at g1 g2 g3 g4 ⊢
    dsimp only [t1, t2] at hge g1 g2 g3 g4 ⊢
    omega
  · have hc0' : (t1 ^^^ t2).testBit 0 = false := by
      rw [hd0_eq]; exact Bool.eq_false_iff.mpr hc0
    by_cases hc1 : (t1' ^^^ t2').testBit 1 = true
    · have hbr1 : w3Branch st (h1 % 4) (h2 % 4) = (1,
          [w3Idx (if (t1' >>> 1) % 8 % 2 == 0 then (t2' >>> 1) % 8 else (t1' >>> 1) % 8)
                 (if (t1' >>> 1) % 8 % 2 == 0 then (t1' >>> 1) % 8 else (t2' >>> 1) % 8) false,
           w3Idx (if (t1' >>> 1) % 8 % 2 == 0 then (t2' >>> 1) % 8 else (t1' >>> 1) % 8)
                 (if (t1' >>> 1) % 8 % 2 == 0 then (t1' >>> 1) % 8 else (t2' >>> 1) % 8) true]) := by
        simp only [w3Branch, t1', t2', hc0, hc1, ↓reduceIte]
        cases ((apexStep ((w3X1 st + h1 % 4 * 8) * 4 + bv (w3B st) * 2) >>> 1) % 8 % 2 == 0) <;> rfl
      have hc1' : (t1 ^^^ t2).testBit 1 = true := hd1_eq.trans hc1
      have hge := hstep.2.1 hc0' hc1'
      have hpar : (t1 >>> 1) % 2 ≠ (t2 >>> 1) % 2 := by
        apply hne_mod2
        rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
        rw [Nat.testBit_xor] at hc1'; exact hc1'
      have hm1 : (t1' >>> 1) % 8 = (t1 >>> 1) % 8 := (hsh1_eq t1 t1' ht1_32).symm
      have hm2 : (t2' >>> 1) % 8 = (t2 >>> 1) % 8 := (hsh1_eq t2 t2' ht2_32).symm
      have hdp1 : (w3Branch st (h1 % 4) (h2 % 4)).1 = 1 := by rw [hbr1]
      have g1 := hswap_ge (t1 >>> 1) (t2 >>> 1) false 1 hpar hdp1.symm
      have g2 := hswap_ge (t1 >>> 1) (t2 >>> 1) true  1 hpar hdp1.symm
      rw [hbr1]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hm1, hm2] at g1 g2 ⊢
      dsimp only [t1, t2] at hge g1 g2 ⊢
      omega
    · have hc1' : (t1 ^^^ t2).testBit 1 = false := by
        rw [hd1_eq]; exact Bool.eq_false_iff.mpr hc1
      by_cases hc2 : (t1' ^^^ t2').testBit 2 = true
      · have hbr2 : w3Branch st (h1 % 4) (h2 % 4) = (0,
            [w3Idx (if (t1' >>> 2) % 8 % 2 == 0 then (t2' >>> 2) % 8 else (t1' >>> 2) % 8)
                   (if (t1' >>> 2) % 8 % 2 == 0 then (t1' >>> 2) % 8 else (t2' >>> 2) % 8) (t1'.testBit 1)]) := by
          simp only [w3Branch, t1', t2', hc0, hc1, hc2, ↓reduceIte]
          cases ((apexStep ((w3X1 st + h1 % 4 * 8) * 4 + bv (w3B st) * 2) >>> 2) % 8 % 2 == 0) <;> rfl
        have hc2' : (t1 ^^^ t2).testBit 2 = true := hd2_eq.trans hc2
        have hge := hstep.2.2 hc0' hc1'
        have hpar : (t1 >>> 2) % 2 ≠ (t2 >>> 2) % 2 := by
          apply hne_mod2
          rw [Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
          rw [Nat.testBit_xor] at hc2'; exact hc2'
        have hm1 : (t1' >>> 2) % 8 = (t1 >>> 2) % 8 := (hsh2_eq t1 t1' ht1_32).symm
        have hm2 : (t2' >>> 2) % 8 = (t2 >>> 2) % 8 := (hsh2_eq t2 t2' ht2_32).symm
        have hbn : t1'.testBit 1 = t1.testBit 1 := (htb_eq t1 t1' 1 (by omega) ht1_32).symm
        have hdp0 : (w3Branch st (h1 % 4) (h2 % 4)).1 = 0 := by rw [hbr2]
        have g1 := hswap_ge (t1 >>> 2) (t2 >>> 2) (t1.testBit 1) 0 hpar hdp0.symm
        rw [hbr2]
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, hm1, hm2, hbn, Nat.sub_zero] at g1 ⊢
        dsimp only [t1, t2] at hge g1 ⊢
        omega
      · have hf0 : (t1' ^^^ t2').testBit 0 = false := Bool.eq_false_iff.mpr hc0
        have hf1 : (t1' ^^^ t2').testBit 1 = false := Bool.eq_false_iff.mpr hc1
        have hf2 : (t1' ^^^ t2').testBit 2 = false := Bool.eq_false_iff.mpr hc2
        have hbr3 : w3Branch st (h1 % 4) (h2 % 4) = (0, []) := by
          simp only [w3Branch, t1', t2', hf0, hf1, hf2, Bool.false_eq_true, ↓reduceIte]
        rw [hbr3]; simp only [List.foldl_nil]; exact Nat.zero_le _

/-- Soundness of `matchSlots`: if `matchSlots slots terms = true` and `∀ j ∈ slots, ∀ st ∈ w3VarStates j, A j ≤ B st`,
then `∑_{j ∈ slots} A j ≤ ∑_{st ∈ terms} B st`! -/
theorem matchSlots_sum_le (A B : Nat → Nat) :
    ∀ (slots terms : List Nat), matchSlots slots terms = true →
      (∀ j ∈ slots, ∀ st ∈ w3VarStates j, A j ≤ B st) →
      slots.foldl (fun acc j => acc + A j) 0 ≤ terms.foldl (fun acc st => acc + B st) 0 := by
  have hfold_add : ∀ (l : List Nat) (f : Nat → Nat) (a : Nat),
      l.foldl (fun acc x => acc + f x) a = a + l.foldl (fun acc x => acc + f x) 0 := by
    intro l f
    induction l with
    | nil => intro a; simp only [List.foldl_nil, Nat.add_zero]
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + f x), ih (f x)]; omega
  have hfold_append : ∀ (l1 l2 : List Nat) (f : Nat → Nat),
      (l1 ++ l2).foldl (fun acc x => acc + f x) 0 =
      l1.foldl (fun acc x => acc + f x) 0 + l2.foldl (fun acc x => acc + f x) 0 := by
    intro l1 l2 f
    rw [List.foldl_append, hfold_add]
  intro slots
  induction slots with
  | nil => intro terms _ _; simp only [List.foldl_nil, Nat.zero_le]
  | cons j js ih =>
    intro terms hm hle
    simp only [matchSlots] at hm
    -- Unpack `matchSlotsTry`!
    have htry : ∀ pre rest,
        matchSlotsTry (w3VarStates j) (matchSlots js) pre rest = true →
        ∃ t rest', (pre ++ rest).foldl (fun acc x => acc + B x) 0 =
          B t + rest'.foldl (fun acc x => acc + B x) 0 ∧
          (w3VarStates j).contains t = true ∧ matchSlots js rest' = true := by
      intro pre rest
      induction rest generalizing pre with
      | nil => intro h; simp only [matchSlotsTry, Bool.false_eq_true] at h
      | cons t ts ihr =>
        intro h
        simp only [matchSlotsTry] at h
        split at h
        · next hcond =>
          simp only [Bool.and_eq_true] at hcond
          refine ⟨t, pre ++ ts, ?_, hcond.1, hcond.2⟩
          rw [hfold_append, hfold_append]
          simp only [List.foldl_cons, Nat.zero_add]
          rw [hfold_add ts B (B t)]; omega
        · rcases ihr (pre ++ [t]) h with ⟨t', rest', hsum, hmem, hms⟩
          refine ⟨t', rest', ?_, hmem, hms⟩
          have : (pre ++ [t]) ++ ts = pre ++ (t :: ts) := by simp only [List.append_assoc, List.singleton_append]
          rw [← this]; exact hsum
    rcases htry [] terms hm with ⟨t, rest', hsum, hmem, hms⟩
    simp only [List.nil_append] at hsum
    have hAj : A j ≤ B t := hle j (List.mem_cons_self ..) t (List.contains_iff_mem.mp hmem)
    have hrec := ih rest' hms (fun j' hj' => hle j' (List.mem_cons_of_mem _ hj'))
    simp only [List.foldl_cons, Nat.zero_add]
    rw [hfold_add js A (A j), hsum]
    omega


/-- End-to-end soundness of `w3X n k p` against real `goodExact` for ALL `n, k < 19, p, st ∈ w3VarStates k, h1, h2`! -/
theorem w3X_le_goodExact (n : Nat) :
    ∀ k < 19, ∀ p, ∀ st ∈ w3VarStates k, ∀ h1 h2 : Nat,
      w3X n k p ≤ goodExact (w3X1 st + 8 * h1) (w3X2 st + 8 * h2) (w3B st) p (n + 4) := by
  induction n with
  | zero =>
    intro k hk p st hst h1 h2
    simp only [w3X]
    split
    · next hp =>
      have hstlt : st < 32 := of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp w3VarStates_lt_32 k (List.mem_range.mpr hk)) st hst)
      have htab := List.all_eq_true.mp checkW3Seed4Table_true k (List.mem_range.mpr hk)
      simp only [Bool.and_eq_true, beq_iff_eq] at htab
      rcases htab with ⟨⟨⟨hz0, hz1⟩, hz2⟩, hst_all⟩
      have hst_req := List.all_eq_true.mp hst_all st hst
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst_req
      have hx1lt : w3X1 st < 8 := by dsimp only [w3X1]; omega
      have hx2lt : w3X2 st < 8 := by dsimp only [w3X2]; omega
      have hp_cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases hp_cases with rfl | rfl | rfl | rfl | rfl
      · rw [show (2 - 2 : Nat) = 0 from rfl, hz0]; exact Nat.zero_le _
      · rw [show (3 - 2 : Nat) = 1 from rfl, hz1]; exact Nat.zero_le _
      · rw [show (4 - 2 : Nat) = 2 from rfl, hz2]; exact Nat.zero_le _
      · rw [← goodExact_mod _ _ (w3B st) 5 4]
        have hm1 : (w3X1 st + 8 * h1) % 2 ^ (2 * (4 + 1) - 5) = (w3X1 st + 8 * (h1 % 4)) % 2 ^ (2 * (4 + 1) - 5) := by omega
        have hm2 : (w3X2 st + 8 * h2) % 2 ^ (2 * (4 + 1) - 5) = (w3X2 st + 8 * (h2 % 4)) % 2 ^ (2 * (4 + 1) - 5) := by omega
        rw [hm1, hm2, goodExact_mod]
        have hreq := List.all_eq_true.mp checkW3Seed4Req5_true st (List.mem_range.mpr hstlt)
        by_cases h0 : w3SeedReq5.getD st 0 = 0
        · have : (w3SeedX4.getD k #[]).getD 3 0 = 0 := by omega
          rw [show (5 - 2 : Nat) = 3 from rfl, this]; exact Nat.zero_le _
        · have hne : (w3SeedReq5.getD st 0 == 0) = false := beq_false_of_ne h0
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hreq
          have hu1 := List.all_eq_true.mp hreq (h1 % 4) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
          have hu2 := of_decide_eq_true (List.all_eq_true.mp hu1 (h2 % 4) (List.mem_range.mpr (Nat.mod_lt _ (by omega))))
          exact Nat.le_trans hst_req.1 hu2
      · rw [← goodExact_mod _ _ (w3B st) 6 4]
        have hm1 : (w3X1 st + 8 * h1) % 2 ^ (2 * (4 + 1) - 6) = (w3X1 st + 8 * (h1 % 2)) % 2 ^ (2 * (4 + 1) - 6) := by omega
        have hm2 : (w3X2 st + 8 * h2) % 2 ^ (2 * (4 + 1) - 6) = (w3X2 st + 8 * (h2 % 2)) % 2 ^ (2 * (4 + 1) - 6) := by omega
        rw [hm1, hm2, goodExact_mod]
        have hreq := List.all_eq_true.mp checkW3Seed4Req6_true st (List.mem_range.mpr hstlt)
        by_cases h0 : w3SeedReq6.getD st 0 = 0
        · have : (w3SeedX4.getD k #[]).getD 4 0 = 0 := by omega
          rw [show (6 - 2 : Nat) = 4 from rfl, this]; exact Nat.zero_le _
        · have hne : (w3SeedReq6.getD st 0 == 0) = false := beq_false_of_ne h0
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hreq
          have hu1 := List.all_eq_true.mp hreq (h1 % 2) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
          have hu2 := of_decide_eq_true (List.all_eq_true.mp hu1 (h2 % 2) (List.mem_range.mpr (Nat.mod_lt _ (by omega))))
          exact Nat.le_trans hst_req.2 hu2
    · exact Nat.zero_le _
  | succ n ih =>
    intro k hk p st hst h1 h2
    by_cases hp2 : p < 2
    · rw [w3X_support (n + 1) k hk p (Or.inl hp2)]; exact Nat.zero_le _
    · have hp : 2 ≤ p := by omega
      have hstlt : st < 32 := by
        exact of_decide_eq_true (List.all_eq_true.mp
          (List.all_eq_true.mp w3VarStates_lt_32 k (List.mem_range.mpr hk)) st hst)
      have hedge := List.all_eq_true.mp checkAllW3Edges_true k (List.mem_range.mpr hk)
      have hedge_st := List.all_eq_true.mp hedge st hst
      have hedge_u1 := List.all_eq_true.mp hedge_st (h1 % 4) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
      have hedge_u2 := List.all_eq_true.mp hedge_u1 (h2 % 4) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
      simp only [Bool.and_eq_true, beq_iff_eq] at hedge_u2
      rcases hedge_u2 with ⟨hdp_eq, hmatch⟩
      have hdp_le : w3VarDp.getD k 0 ≤ 2 := by
        exact w3VarDp_le_two k hk
      simp only [w3X, ite_eq_right (by omega : ¬ p < w3VarDp.getD k 0)]
      -- Relate `foldl` over `w3Adj[k]` to `foldl` over `w3AdjSlots k`:
      have hslots_eq : (w3Adj.getD k []).foldl (fun acc (j, wt) => acc + wt * w3X n j (p - w3VarDp.getD k 0)) 0 =
          (w3AdjSlots k).foldl (fun acc j => acc + w3X n j (p - w3VarDp.getD k 0)) 0 := by
        simp only [w3AdjSlots]
        let f : Nat → Nat := fun j => w3X n j (p - w3VarDp.getD k 0)
        have hfold_add : ∀ (xs : List Nat) (a : Nat),
            xs.foldl (fun acc j => acc + f j) a = a + xs.foldl (fun acc j => acc + f j) 0 := by
          intro xs; induction xs with
          | nil => intro a; simp only [List.foldl_nil, Nat.add_zero]
          | cons x xs ihx => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ihx (a + f x), ihx (f x)]; omega
        have hrep : ∀ wt j, (List.replicate wt j).foldl (fun acc x => acc + f x) 0 = wt * f j := by
          intro wt j; induction wt with
          | zero => simp only [List.replicate_zero, List.foldl_nil, Nat.zero_mul]
          | succ wt ihw =>
            simp only [List.replicate_succ, List.foldl_cons, Nat.zero_add]
            rw [hfold_add, ihw, Nat.succ_mul]; omega
        have hmain_fold : ∀ (xs : List (Nat × Nat)) (acc : Nat),
            xs.foldl (fun a x => a + x.2 * f x.1) acc =
            acc + (xs.map (fun x => List.replicate x.2 x.1)).flatten.foldl (fun a j => a + f j) 0 := by
          intro xs
          induction xs with
          | nil => intro acc; simp only [List.foldl_nil, List.map_nil, List.flatten_nil, Nat.add_zero]
          | cons e es ihe =>
            intro acc
            simp only [List.foldl_cons, List.map_cons, List.flatten_cons, List.foldl_append]
            rw [ihe, hfold_add _ ((List.replicate e.2 e.1).foldl _ 0), hrep]
            omega
        have h0 := hmain_fold (w3Adj.getD k []) 0
        rw [Nat.zero_add] at h0
        exact h0
      rw [hslots_eq]
      -- Define `F p' s := min over all variables j with s ∈ w3VarStates j`? Even simpler:
      -- `F p' s := inf_{a, b} goodExact (w3X1 s + 8*a) (w3X2 s + 8*b) (w3B s) p' (n + 4)` isn't computable,
      -- instead use `F p' s := (List.range 19).foldl (fun m j => if (w3VarStates j).contains s then max m (w3X n j p') else m) 0`!!
      let F : Nat → Nat → Nat := fun p' s =>
        (List.range 19).foldl (fun m j => if (w3VarStates j).contains s then max m (w3X n j p') else m) 0
      have hF_ge : ∀ j < 19, ∀ s ∈ w3VarStates j, ∀ p', w3X n j p' ≤ F p' s := by
        intro j hj s hs p'
        have hfold_max : ∀ (l : List Nat) (acc : Nat),
            (j ∈ l → w3X n j p' ≤ l.foldl (fun m i => if (w3VarStates i).contains s then max m (w3X n i p') else m) acc) ∧
            acc ≤ l.foldl (fun m i => if (w3VarStates i).contains s then max m (w3X n i p') else m) acc := by
          intro l
          induction l with
          | nil => intro acc; exact ⟨(fun h => nomatch h), Nat.le_refl _⟩
          | cons i is ihi =>
            intro acc
            simp only [List.foldl_cons]
            have hstep_le : acc ≤ (if (w3VarStates i).contains s then max acc (w3X n i p') else acc) := by
              split <;> omega
            constructor
            · intro hmem
              rcases List.mem_cons.mp hmem with rfl | hrest
              · have hc : (w3VarStates j).contains s = true := List.contains_iff_mem.mpr hs
                rw [ite_eq_left hc]
                exact Nat.le_trans (Nat.le_max_right acc (w3X n j p')) (ihi _).2
              · exact (ihi _).1 hrest
            · exact Nat.le_trans hstep_le (ihi _).2
        exact (hfold_max (List.range 19) 0).1 (List.mem_range.mpr hj)
      have hF_le : ∀ s < 32, ∀ a b : Nat,
          F (p - (w3Branch st (h1 % 4) (h2 % 4)).1) s ≤
            goodExact (w3X1 s + 8 * a) (w3X2 s + 8 * b) (w3B s) (p - (w3Branch st (h1 % 4) (h2 % 4)).1) (n + 4) := by
        intro s _ a b
        let p' := p - (w3Branch st (h1 % 4) (h2 % 4)).1
        let G := goodExact (w3X1 s + 8 * a) (w3X2 s + 8 * b) (w3B s) p' (n + 4)
        have hfold_ub : ∀ (l : List Nat) (acc : Nat), acc ≤ G → (∀ i ∈ l, i < 19) →
            l.foldl (fun m i => if (w3VarStates i).contains s then max m (w3X n i p') else m) acc ≤ G := by
          intro l
          induction l with
          | nil => intro acc hacc _; exact hacc
          | cons i is ihi =>
            intro acc hacc hall
            simp only [List.foldl_cons]
            apply ihi
            · split
              · next hc =>
                have hi19 : i < 19 := hall i (List.mem_cons_self ..)
                have hmem : s ∈ w3VarStates i := List.contains_iff_mem.mp hc
                have hih := ih i hi19 p' s hmem a b
                omega
              · exact hacc
            · intro x hx; exact hall x (List.mem_cons_of_mem _ hx)
        exact hfold_ub (List.range 19) 0 (Nat.zero_le _) (fun i hi => List.mem_range.mp hi)
      have hmatch_le := matchSlots_sum_le (fun j => w3X n j (p - w3VarDp.getD k 0))
        (fun s => F (p - (w3Branch st (h1 % 4) (h2 % 4)).1) s)
        (w3AdjSlots k) (w3Branch st (h1 % 4) (h2 % 4)).2 hmatch (by
          intro j hj s hs
          have hj19 : j < 19 := by
            exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp w3AdjSlots_lt_19 k (List.mem_range.mpr hk)) j hj)
          rw [hdp_eq]
          exact hF_ge j hj19 s hs _)
      have hstep_le := goodExact_w3_step st hstlt p (n + 4) hp h1 h2 F hF_le
      exact Nat.le_trans hmatch_le hstep_le

/-- Sub-eigenvector induction for `sW3Step` from `step = 13` (`nt = 17`). -/
theorem w3_subeig_26217 (m : Nat) :
    ∀ k < 19, 10000 ^ m * (sW3Step (m + 13)).getD k 0 ≥ w3VInt.getD k 0 * 26217 ^ m := by
  induction m with
  | zero =>
    intro k hk
    simp only [Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.zero_add]
    exact of_decide_eq_true (List.all_eq_true.mp checkW3Base17_true k (List.mem_range.mpr hk))
  | succ m ih =>
    intro k hk
    have hpowQ : 10000 ^ (m + 1) = 10000 * 10000 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpowP : 26217 ^ (m + 1) = 26217 * 26217 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    have hm1 : m + 1 + 13 = (m + 13) + 1 := by omega
    rw [hm1, hpowQ, hpowP]
    have hgetD_ofFn : ∀ (f : Fin 19 → Nat) (i : Nat) (hi : i < 19),
        (Array.ofFn f).getD i 0 = f ⟨i, hi⟩ := by
      intro f i hi; simp [Array.getD, hi]
    have hsW3_succ : ∀ t, sW3Step (t + 1) = Array.ofFn (fun (i : Fin 19) =>
        (w3Adj.getD i.val []).foldl (fun acc (j, wt) => acc + wt * (sW3Step t).getD j 0) 0) := fun _ => rfl
    rw [hsW3_succ (m + 13), hgetD_ofFn _ k hk]
    have hadj : ∀ e ∈ w3Adj.getD k [], e.1 < 19 := by
      have h1 := List.all_eq_true.mp w3Adj_lt_19 k (List.mem_range.mpr hk)
      intro e he
      exact of_decide_eq_true (List.all_eq_true.mp h1 e he)
    have hfold_ge : ∀ (l : List (Nat × Nat)) (accL accR : Nat),
        10000 ^ m * accL ≥ accR * 26217 ^ m → (∀ e ∈ l, e.1 < 19) →
        10000 ^ m * l.foldl (fun a (j, wt) => a + wt * (sW3Step (m + 13)).getD j 0) accL ≥
          l.foldl (fun a (j, wt) => a + wt * w3VInt.getD j 0) accR * 26217 ^ m := by
      intro l
      induction l with
      | nil => intro accL accR h _; exact h
      | cons e es ihl =>
        intro accL accR h hall
        simp only [List.foldl_cons]
        apply ihl
        · have he : e.1 < 19 := hall e (List.mem_cons_self ..)
          have hih := ih e.1 he
          rw [Nat.mul_add, Nat.add_mul]
          have hterm : e.2 * w3VInt.getD e.1 0 * 26217 ^ m ≤
              10000 ^ m * (e.2 * (sW3Step (m + 13)).getD e.1 0) := by
            calc e.2 * w3VInt.getD e.1 0 * 26217 ^ m
                = e.2 * (w3VInt.getD e.1 0 * 26217 ^ m) := by rw [Nat.mul_assoc]
              _ ≤ e.2 * (10000 ^ m * (sW3Step (m + 13)).getD e.1 0) := Nat.mul_le_mul_left _ hih
              _ = 10000 ^ m * (e.2 * (sW3Step (m + 13)).getD e.1 0) := by rw [Nat.mul_left_comm]
          omega
        · intro x hx; exact hall x (List.mem_cons_of_mem _ hx)
    have hstep := hfold_ge (w3Adj.getD k []) 0 0 (by simp only [Nat.mul_zero, Nat.zero_mul, Nat.le_refl]) hadj
    have hsubeig : 26217 * w3VInt.getD k 0 ≤
        10000 * (w3Adj.getD k []).foldl (fun a (j, wt) => a + wt * w3VInt.getD j 0) 0 :=
      of_decide_eq_true (List.all_eq_true.mp checkW3SubEig_true k (List.mem_range.mpr hk))
    calc w3VInt.getD k 0 * (26217 * 26217 ^ m)
        = (26217 * w3VInt.getD k 0) * 26217 ^ m := by
            rw [← Nat.mul_assoc, Nat.mul_comm (w3VInt.getD k 0) 26217]
      _ ≤ (10000 * (w3Adj.getD k []).foldl (fun a (j, wt) => a + wt * w3VInt.getD j 0) 0) * 26217 ^ m :=
          Nat.mul_le_mul_right _ hsubeig
      _ = 10000 * ((w3Adj.getD k []).foldl (fun a (j, wt) => a + wt * w3VInt.getD j 0) 0 * 26217 ^ m) := by
          rw [Nat.mul_assoc]
      _ ≤ 10000 * (10000 ^ m * (w3Adj.getD k []).foldl (fun a (j, wt) => a + wt * (sW3Step (m + 13)).getD j 0) 0) :=
          Nat.mul_le_mul_left _ hstep
      _ = 10000 * 10000 ^ m * (w3Adj.getD k []).foldl (fun a (j, wt) => a + wt * (sW3Step (m + 13)).getD j 0) 0 := by
          rw [Nat.mul_assoc]


end Ruliology.CellularAutomata.Rule30Certificates.ApexNonlinearityW3
