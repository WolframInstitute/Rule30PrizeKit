module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Decision-tree query bounds, streaming state locality, and closed odd `G`-collision space

This module proves universal adaptive decision-tree query lower-bound engines (`DTree`),
full-cone parity vanishing and left-corner `+1` query pruning for `evol`, coarse-to-fine
streaming state locality for `zrow`, and the reusable shield-bit collision lemma and closed
step-`1` / step-`2` odd `G`-collision laws of `Rule30ZeroBoundary`:

- `dtree_subcube_and_witness_lower_bounds`: subcube parity (`vars.length <= T.depth`), flip
  sensitivity (`wits.length <= T.depth`), and `+1` universal-flip pruning (`vars.length + 1 <= T.depth`).
- `evol_full_cone_parity_vanish_and_corner_boost`: full `(2n + 1)`-cone parity vanishing for
  all `n >= 1`, pathwise `-n` querying, and `+1` corner depth boost on `evol · n 0`.
- `zrow_streaming_state_locality_and_bound`: proves via `Rule30ZeroBoundary.IntegerForm` that
  `zrowHighSig n hi = zrowHighSig n (hi % 2^(n/2 + 1))` for all `hi : Nat`, placing every `hi`
  in `zrowStreamingSigs n` of length at most `2^(n/2 + 1)`.
- `F_shield_eq`: public reusable shield-bit preimage collision lemma for `F`.
- `G_odd_image_eq_odd_seed_image`, `G2_odd_trajectory_strict_split_at_25`,
  `G_odd_seed_collision_progression_128`: universal `F`/`G` collisions closing
  `{G Y | Y in Nat} & Odd = {G Y | Y in Odd} & Odd`, `32 <= G(G Y)` (`Y >= 2`) isolating
  `25 = G(G 1)`, and `128Q + 85` vs `128Q + 99` odd-seed `G`-collisions.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LinearComplexity
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30ZeroBoundary.IntegerForm

/-! ### 1. Adaptive decision-tree model, subcube parity, sensitivity, and `+1` flip pruning -/

/-- Adaptive deterministic decision tree querying integer-indexed initial cells `x : Int -> Bool`. -/
inductive DTree : Type
  | leaf : Bool -> DTree
  | branch : Int -> DTree -> DTree -> DTree

/-- Worst-case number of cell queries along any root-to-leaf path of `T`. -/
def DTree.depth : DTree -> Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Evaluation of decision tree `T` on initial configuration `x : Int -> Bool`. -/
def DTree.eval : DTree -> (Int -> Bool) -> Bool
  | .leaf b, _ => b
  | .branch p lo hi, x => if x p then hi.eval x else lo.eval x

/-- Pointwise override of cell `p` in configuration `x` to value `b`. -/
def setCell (x : Int -> Bool) (p : Int) (b : Bool) (q : Int) : Bool :=
  if q = p then b else x q

private theorem setCell_same (x : Int -> Bool) (p : Int) (b : Bool) :
    setCell x p b p = b := by simp [setCell]

private theorem setCell_ne (x : Int -> Bool) {p q : Int} (b : Bool) (hne : q ≠ p) :
    setCell x p b q = x q := by simp [setCell, hne]

private theorem setCell_comm (x : Int -> Bool) {p q : Int} (a b : Bool) (hne : p ≠ q) :
    setCell (setCell x p a) q b = setCell (setCell x q b) p a := by
  funext r
  unfold setCell
  by_cases hrq : r = q <;> by_cases hrp : r = p <;> simp_all

/-- Duplicate-free predicate on lists (self-contained in `Init`). -/
inductive DistinctList {α : Type} : List α -> Prop
  | nil : DistinctList []
  | cons {x : α} {xs : List α} : x ∉ xs -> DistinctList xs -> DistinctList (x :: xs)

/-- Subcube XOR parity of `f` over all `2^vars.length` assignments on `vars` around `base`. -/
def subcubeXorSum (base : Int -> Bool) : List Int -> ((Int -> Bool) -> Bool) -> Bool
  | [], f => f base
  | v :: vs, f =>
      xor (subcubeXorSum (setCell base v false) vs f)
          (subcubeXorSum (setCell base v true) vs f)

private theorem subcubeXorSum_congr (base : Int -> Bool) (vars : List Int)
    (f g : (Int -> Bool) -> Bool)
    (hfg : forall x, (forall q, q ∉ vars -> x q = base q) -> f x = g x) :
    subcubeXorSum base vars f = subcubeXorSum base vars g := by
  induction vars generalizing base with
  | nil => exact hfg base (fun _ _ => rfl)
  | cons v vs ih =>
      have h0 : subcubeXorSum (setCell base v false) vs f =
          subcubeXorSum (setCell base v false) vs g := by
        refine ih (setCell base v false) (fun x hx => hfg x fun q hq => ?_)
        have hqv : q ≠ v := fun heq => hq (heq ▸ List.Mem.head vs)
        have hqvs : q ∉ vs := fun hm => hq (List.Mem.tail v hm)
        rw [hx q hqvs, setCell_ne base false hqv]
      have h1 : subcubeXorSum (setCell base v true) vs f =
          subcubeXorSum (setCell base v true) vs g := by
        refine ih (setCell base v true) (fun x hx => hfg x fun q hq => ?_)
        have hqv : q ≠ v := fun heq => hq (heq ▸ List.Mem.head vs)
        have hqvs : q ∉ vs := fun hm => hq (List.Mem.tail v hm)
        rw [hx q hqvs, setCell_ne base true hqv]
      simp only [subcubeXorSum, h0, h1]

private theorem xor_four_swap (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem subcubeXorSum_pull_mem {vars : List Int} (hd : DistinctList vars)
    {p : Int} (hp : p ∈ vars) :
    exists rest : List Int,
      DistinctList rest ∧ p ∉ rest ∧ rest.length + 1 = vars.length ∧
      (forall z, z ∈ rest -> z ∈ vars ∧ z ≠ p) ∧
      (forall base f, subcubeXorSum base vars f = subcubeXorSum base (p :: rest) f) := by
  induction hd with
  | nil => cases hp
  | @cons x xs hnot hxs ih =>
      by_cases hpx : p = x
      · subst hpx
        refine ⟨xs, hxs, hnot, rfl, fun z hz => ⟨List.Mem.tail p hz, ?_⟩, fun _ _ => rfl⟩
        intro heq; subst heq; exact hnot hz
      · have hpxs : p ∈ xs := by
          cases hp with
          | head => exact absurd rfl hpx
          | tail _ hm => exact hm
        obtain ⟨ys, hd_ys, hp_ys, hlen_ys, hsub_ys, hswap_ys⟩ := ih hpxs
        have hx_ys : x ∉ ys := fun hxy => hnot (hsub_ys x hxy).1
        refine ⟨x :: ys, DistinctList.cons hx_ys hd_ys, ?_, by simp [hlen_ys], ?_, ?_⟩
        · intro hmem
          cases hmem with
          | head => exact hpx rfl
          | tail _ hm => exact hp_ys hm
        · intro z hz
          cases hz with
          | head => exact ⟨List.Mem.head xs, fun heq => hpx heq.symm⟩
          | tail _ hm => exact ⟨List.Mem.tail x (hsub_ys z hm).1, (hsub_ys z hm).2⟩
        · intro base f
          simp only [subcubeXorSum]
          rw [hswap_ys (setCell base x false) f, hswap_ys (setCell base x true) f]
          simp only [subcubeXorSum]
          rw [setCell_comm base false false (Ne.symm hpx),
              setCell_comm base false true (Ne.symm hpx),
              setCell_comm base true false (Ne.symm hpx),
              setCell_comm base true true (Ne.symm hpx)]
          exact xor_four_swap _ _ _ _

private theorem subcubeXorSum_const_leaf (b : Bool) : forall (vs : List Int) (b1 b2 : Int -> Bool),
    subcubeXorSum b1 vs (DTree.eval (.leaf b)) = subcubeXorSum b2 vs (DTree.eval (.leaf b))
  | [], _, _ => rfl
  | u :: us, b1, b2 => by
      simp only [subcubeXorSum,
        subcubeXorSum_const_leaf b us (setCell b1 u false) (setCell b2 u false),
        subcubeXorSum_const_leaf b us (setCell b1 u true) (setCell b2 u true)]

private theorem dtree_subcubeXorSum_false_of_lt : forall (T : DTree) (base : Int -> Bool) (vars : List Int),
    DistinctList vars -> T.depth < vars.length -> subcubeXorSum base vars T.eval = false
  | .leaf b, base, vars, _, hlt => by
      cases vars with
      | nil => simp [DTree.depth] at hlt
      | cons v vs =>
          simp only [subcubeXorSum,
            subcubeXorSum_const_leaf b vs (setCell base v false) (setCell base v true), Bool.xor_self]
  | .branch p lo hi, base, vars, hd, hlt => by
      have hlo : lo.depth < vars.length := by simp only [DTree.depth] at hlt; omega
      have hhi : hi.depth < vars.length := by simp only [DTree.depth] at hlt; omega
      by_cases hp : p ∈ vars
      · obtain ⟨rest, hd_r, hp_r, hlen_r, _, hswap⟩ := subcubeXorSum_pull_mem hd hp
        rw [hswap base (DTree.eval (.branch p lo hi))]
        simp only [subcubeXorSum]
        have hlo_r : lo.depth < rest.length := by simp only [DTree.depth] at hlt; omega
        have hhi_r : hi.depth < rest.length := by simp only [DTree.depth] at hlt; omega
        have c0 : subcubeXorSum (setCell base p false) rest (DTree.eval (.branch p lo hi)) =
            subcubeXorSum (setCell base p false) rest lo.eval := by
          refine subcubeXorSum_congr _ _ _ _ (fun x hx => ?_)
          have hxp : x p = false := (hx p hp_r).trans (setCell_same base p false)
          simp [DTree.eval, hxp]
        have c1 : subcubeXorSum (setCell base p true) rest (DTree.eval (.branch p lo hi)) =
            subcubeXorSum (setCell base p true) rest hi.eval := by
          refine subcubeXorSum_congr _ _ _ _ (fun x hx => ?_)
          have hxp : x p = true := (hx p hp_r).trans (setCell_same base p true)
          simp [DTree.eval, hxp]
        rw [c0, c1, dtree_subcubeXorSum_false_of_lt lo _ rest hd_r hlo_r,
            dtree_subcubeXorSum_false_of_lt hi _ rest hd_r hhi_r]
        rfl
      · cases hbp : base p
        · have c0 : subcubeXorSum base vars (DTree.eval (.branch p lo hi)) =
              subcubeXorSum base vars lo.eval := by
            refine subcubeXorSum_congr _ _ _ _ (fun x hx => ?_)
            have hxp : x p = false := (hx p hp).trans hbp
            simp [DTree.eval, hxp]
          rw [c0]; exact dtree_subcubeXorSum_false_of_lt lo base vars hd hlo
        · have c1 : subcubeXorSum base vars (DTree.eval (.branch p lo hi)) =
              subcubeXorSum base vars hi.eval := by
            refine subcubeXorSum_congr _ _ _ _ (fun x hx => ?_)
            have hxp : x p = true := (hx p hp).trans hbp
            simp [DTree.eval, hxp]
          rw [c1]; exact dtree_subcubeXorSum_false_of_lt hi base vars hd hhi

/-- Collects all cells queried along the execution path of `T` on input `x`. -/
def DTree.queriedOn : DTree -> (Int -> Bool) -> List Int
  | .leaf _, _ => []
  | .branch p lo hi, x => p :: (if x p then hi.queriedOn x else lo.queriedOn x)

private theorem dtree_queriedOn_length_le : forall (T : DTree) (x : Int -> Bool),
    (T.queriedOn x).length ≤ T.depth
  | .leaf _, _ => Nat.le_refl 0
  | .branch p lo hi, x => by
      simp only [DTree.queriedOn, DTree.depth]
      cases x p
      · have h := dtree_queriedOn_length_le lo x; simp; omega
      · have h := dtree_queriedOn_length_le hi x; simp; omega

private theorem dtree_eval_eq_of_agree_queried : forall (T : DTree) (x y : Int -> Bool),
    (forall q, q ∈ T.queriedOn x -> y q = x q) -> T.eval y = T.eval x
  | .leaf _, _, _, _ => rfl
  | .branch p lo hi, x, y, hag => by
      have hyp : y p = x p := hag p (List.Mem.head _)
      simp only [DTree.eval, hyp]
      cases hxp : x p
      · exact dtree_eval_eq_of_agree_queried lo x y fun q hq =>
          hag q (by simp [DTree.queriedOn, hxp, hq])
      · exact dtree_eval_eq_of_agree_queried hi x y fun q hq =>
          hag q (by simp [DTree.queriedOn, hxp, hq])

private theorem erase_length_add_one {α : Type} [DecidableEq α] (x : α) :
    forall (ys : List α), x ∈ ys -> (ys.erase x).length + 1 = ys.length
  | [], hx => by cases hx
  | y :: yr, hx => by
      simp only [List.erase_cons]
      cases hyx : y == x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hx_yr : x ∈ yr := by
          cases hx with
          | head =>
              have htrue : (x == x) = true := beq_self_eq_true x
              rw [htrue] at hyx; exact Bool.noConfusion hyx
          | tail _ hm => exact hm
        have ih := erase_length_add_one x yr hx_yr
        omega
      · simp

private theorem list_subset_length_le {α : Type} [DecidableEq α] : forall (xs ys : List α),
    DistinctList xs -> (forall a, a ∈ xs -> a ∈ ys) -> xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, DistinctList.cons hnot hd, hsub => by
      have hx_ys : x ∈ ys := hsub x (List.Mem.head xs)
      have herase_len := erase_length_add_one x ys hx_ys
      have hsub_er : forall a, a ∈ xs -> a ∈ ys.erase x := by
        intro a ha
        have hne : a ≠ x := fun heq => hnot (heq ▸ ha)
        have ha_ys : a ∈ ys := hsub a (List.Mem.tail x ha)
        exact (List.mem_erase_of_ne hne).mpr ha_ys
      have ih := list_subset_length_le xs (ys.erase x) hd hsub_er
      simp only [List.length_cons]
      omega

/-- Association-list lookup for partial cell assignments recorded along a tree branch. -/
def lookupEnv : List (Int × Bool) -> Int -> Option Bool
  | [], _ => none
  | (q, v) :: rest, p => if p = q then some v else lookupEnv rest p

/-- Prunes queries to cell `c` (fixing `x c = b`) and eliminates redundant repeated queries along paths. -/
def pruneTree (c : Int) (b : Bool) (env : List (Int × Bool)) : DTree -> DTree
  | .leaf v => .leaf v
  | .branch p lo hi =>
      if p = c then
        if b then pruneTree c b env hi else pruneTree c b env lo
      else
        match lookupEnv env p with
        | some v => if v then pruneTree c b env hi else pruneTree c b env lo
        | none => .branch p (pruneTree c b ((p, false) :: env) lo)
                            (pruneTree c b ((p, true) :: env) hi)

private def EnvMatches (env : List (Int × Bool)) (x : Int -> Bool) : Prop :=
  forall q v, lookupEnv env q = some v -> x q = v

private theorem pruneTree_depth_le (c : Int) (b : Bool) :
    forall (T : DTree) (env : List (Int × Bool)), (pruneTree c b env T).depth ≤ T.depth
  | .leaf _, _ => Nat.le_refl 0
  | .branch p lo hi, env => by
      simp only [pruneTree, DTree.depth]
      by_cases hpc : p = c
      · simp only [hpc, ↓reduceIte]
        cases b
        · have h := pruneTree_depth_le c false lo env; simp; omega
        · have h := pruneTree_depth_le c true hi env; simp; omega
      · simp only [hpc, ↓reduceIte]
        cases hlk : lookupEnv env p with
        | some v =>
            simp only
            cases v
            · have h := pruneTree_depth_le c b lo env; simp; omega
            · have h := pruneTree_depth_le c b hi env; simp; omega
        | none =>
            simp only [DTree.depth]
            have h0 := pruneTree_depth_le c b lo ((p, false) :: env)
            have h1 := pruneTree_depth_le c b hi ((p, true) :: env)
            omega

private theorem pruneTree_eval_eq (c : Int) (b : Bool) :
    forall (T : DTree) (env : List (Int × Bool)) (x : Int -> Bool),
      x c = b -> EnvMatches env x -> (pruneTree c b env T).eval x = T.eval x
  | .leaf _, _, _, _, _ => rfl
  | .branch p lo hi, env, x, hxc, henv => by
      simp only [pruneTree, DTree.eval]
      by_cases hpc : p = c
      · subst hpc
        simp only [↓reduceIte, hxc]
        cases b
        · exact pruneTree_eval_eq p false lo env x hxc henv
        · exact pruneTree_eval_eq p true hi env x hxc henv
      · simp only [hpc, ↓reduceIte]
        cases hlk : lookupEnv env p with
        | some v =>
            have hxp : x p = v := henv p v hlk
            simp only [hxp]
            cases v
            · exact pruneTree_eval_eq c b lo env x hxc henv
            · exact pruneTree_eval_eq c b hi env x hxc henv
        | none =>
            simp only [DTree.eval]
            cases hxp : x p
            · simp only [Bool.false_eq_true, ↓reduceIte]
              refine pruneTree_eval_eq c b lo ((p, false) :: env) x hxc (fun q v hq => ?_)
              simp only [lookupEnv] at hq
              by_cases hqp : q = p
              · subst hqp; simp only [↓reduceIte, Option.some.injEq] at hq; exact hxp.trans hq
              · simp only [hqp, ↓reduceIte] at hq; exact henv q v hq
            · simp only [↓reduceIte]
              refine pruneTree_eval_eq c b hi ((p, true) :: env) x hxc (fun q v hq => ?_)
              simp only [lookupEnv] at hq
              by_cases hqp : q = p
              · subst hqp; simp only [↓reduceIte, Option.some.injEq] at hq; exact hxp.trans hq
              · simp only [hqp, ↓reduceIte] at hq; exact henv q v hq

private theorem pruneTree_depth_succ_le (c : Int) (b : Bool) (f : (Int -> Bool) -> Bool)
    (hflip : forall x, f (setCell x c (!x c)) = !f x) :
    forall (T : DTree) (env : List (Int × Bool)) (x0 : Int -> Bool),
      lookupEnv env c = none -> EnvMatches env x0 ->
      (forall x, EnvMatches env x -> T.eval x = f x) ->
      (pruneTree c b env T).depth + 1 ≤ T.depth
  | .leaf val, env, x0, hc_none, hx0, heval => by
      have hx1_env : EnvMatches env (setCell x0 c (!x0 c)) := by
        intro q v hq
        have hqc : q ≠ c := fun heq => by rw [heq, hc_none] at hq; nomatch hq
        rw [setCell_ne x0 (!x0 c) hqc]; exact hx0 q v hq
      have e0 : val = f x0 := heval x0 hx0
      have e1 : val = f (setCell x0 c (!x0 c)) := heval (setCell x0 c (!x0 c)) hx1_env
      rw [hflip x0, ← e0] at e1
      cases val <;> exact Bool.noConfusion e1
  | .branch p lo hi, env, x0, hc_none, hx0, heval => by
      simp only [pruneTree, DTree.depth]
      by_cases hpc : p = c
      · simp only [hpc, ↓reduceIte]
        cases b
        · have h := pruneTree_depth_le c false lo env; simp; omega
        · have h := pruneTree_depth_le c true hi env; simp; omega
      · simp only [hpc, ↓reduceIte]
        cases hlk : lookupEnv env p with
        | some v =>
            simp only
            cases v
            · have h := pruneTree_depth_le c b lo env; simp; omega
            · have h := pruneTree_depth_le c b hi env; simp; omega
        | none =>
            simp only [DTree.depth]
            have hc_lo : lookupEnv ((p, false) :: env) c = none := by
              simp [lookupEnv, Ne.symm hpc, hc_none]
            have hc_hi : lookupEnv ((p, true) :: env) c = none := by
              simp [lookupEnv, Ne.symm hpc, hc_none]
            have hx_lo : EnvMatches ((p, false) :: env) (setCell x0 p false) := by
              intro q v hq; simp only [lookupEnv] at hq
              by_cases hqp : q = p
              · subst hqp; simp only [↓reduceIte, Option.some.injEq] at hq; rw [← hq, setCell_same]
              · simp only [hqp, ↓reduceIte] at hq; rw [setCell_ne x0 false hqp]; exact hx0 q v hq
            have hx_hi : EnvMatches ((p, true) :: env) (setCell x0 p true) := by
              intro q v hq; simp only [lookupEnv] at hq
              by_cases hqp : q = p
              · subst hqp; simp only [↓reduceIte, Option.some.injEq] at hq; rw [← hq, setCell_same]
              · simp only [hqp, ↓reduceIte] at hq; rw [setCell_ne x0 true hqp]; exact hx0 q v hq
            have d_lo := pruneTree_depth_succ_le c b f hflip lo ((p, false) :: env)
              (setCell x0 p false) hc_lo hx_lo (fun x hx => by
                have hxp : x p = false := hx p false (by simp [lookupEnv])
                have hpar : EnvMatches env x := fun q v hq => by
                  have hqp : q ≠ p := fun heq => by rw [heq, hlk] at hq; nomatch hq
                  exact hx q v (by simp [lookupEnv, hqp, hq])
                have he := heval x hpar; simp only [DTree.eval, hxp, Bool.false_eq_true, ↓reduceIte] at he; exact he)
            have d_hi := pruneTree_depth_succ_le c b f hflip hi ((p, true) :: env)
              (setCell x0 p true) hc_hi hx_hi (fun x hx => by
                have hxp : x p = true := hx p true (by simp [lookupEnv])
                have hpar : EnvMatches env x := fun q v hq => by
                  have hqp : q ≠ p := fun heq => by rw [heq, hlk] at hq; nomatch hq
                  exact hx q v (by simp [lookupEnv, hqp, hq])
                have he := heval x hpar; simp only [DTree.eval, hxp, ↓reduceIte] at he; exact he)
            omega

/-- **Universal Decision-Tree Subcube Parity, Sensitivity, and `+1` Flip-Pruning Bounds (`dtree_subcube_and_witness_lower_bounds`):**
for every function `f : (Int -> Bool) -> Bool` and every adaptive decision tree `T` computing `f`:
1. If `vars` is duplicate-free and `subcubeXorSum base vars f = true`, then `vars.length <= T.depth`;
2. If `wits` is duplicate-free and flipping each `p ∈ wits` flips `f` around `base`, then `wits.length <= T.depth`;
3. If cell `c` flips `f` everywhere (`forall x, f (setCell x c (!x c)) = !f x`), then every path
   queries `c` (`c ∈ T.queriedOn x`), `(pruneTree c (base c) [] T).depth + 1 <= T.depth`, and any
   duplicate-free `vars` with `c ∉ vars` and `subcubeXorSum base vars f = true` forces `vars.length + 1 <= T.depth`. -/
theorem dtree_subcube_and_witness_lower_bounds (T : DTree) (f : (Int -> Bool) -> Bool)
    (heval : forall x, T.eval x = f x) (base : Int -> Bool) :
    (forall vars : List Int, DistinctList vars -> subcubeXorSum base vars f = true ->
      vars.length ≤ T.depth) ∧
    (forall wits : List Int, DistinctList wits ->
      (forall p, p ∈ wits -> f (setCell base p (!base p)) ≠ f base) ->
      wits.length ≤ T.depth) ∧
    (forall c : Int, (forall x, f (setCell x c (!x c)) = !f x) ->
      (forall x, c ∈ T.queriedOn x) ∧
      (pruneTree c (base c) [] T).depth + 1 ≤ T.depth ∧
      (forall vars : List Int, DistinctList vars -> c ∉ vars ->
        subcubeXorSum base vars f = true -> vars.length + 1 ≤ T.depth)) := by
  have hpart1 : forall (T0 : DTree) (vars : List Int),
      DistinctList vars -> subcubeXorSum base vars T0.eval = true ->
      vars.length ≤ T0.depth := by
    intro T0 vars hd hodd
    refine Classical.byContradiction fun hnot => ?_
    have hlt : T0.depth < vars.length := by omega
    have hfalse := dtree_subcubeXorSum_false_of_lt T0 base vars hd hlt
    rw [hodd] at hfalse; exact Bool.noConfusion hfalse
  refine ⟨?_, ?_, ?_⟩
  · intro vars hd hodd
    have hcongr : subcubeXorSum base vars T.eval = subcubeXorSum base vars f :=
      subcubeXorSum_congr base vars T.eval f (fun x _ => heval x)
    rw [← hcongr] at hodd
    exact hpart1 T vars hd hodd
  · intro wits hd hwits
    have hsub : forall p, p ∈ wits -> p ∈ T.queriedOn base := by
      intro p hp
      refine Classical.byContradiction fun hnotq => ?_
      have hag : forall q, q ∈ T.queriedOn base -> setCell base p (!base p) q = base q := by
        intro q hq
        have hqp : q ≠ p := fun heq => hnotq (heq ▸ hq)
        exact setCell_ne base (!base p) hqp
      have heq := dtree_eval_eq_of_agree_queried T base (setCell base p (!base p)) hag
      rw [heval, heval] at heq
      exact hwits p hp heq
    exact Nat.le_trans (list_subset_length_le wits (T.queriedOn base) hd hsub)
      (dtree_queriedOn_length_le T base)
  · intro c hflip
    have hq_all : forall x, c ∈ T.queriedOn x := by
      intro x
      refine Classical.byContradiction fun hnotq => ?_
      have hag : forall q, q ∈ T.queriedOn x -> setCell x c (!x c) q = x q := by
        intro q hq; exact setCell_ne x (!x c) (fun heq => hnotq (heq ▸ hq))
      have heq := dtree_eval_eq_of_agree_queried T x (setCell x c (!x c)) hag
      rw [heval, heval, hflip x] at heq
      cases hfx : f x <;> simp [hfx] at heq
    have hprune : (pruneTree c (base c) [] T).depth + 1 ≤ T.depth :=
      pruneTree_depth_succ_le c (base c) f hflip T [] base rfl
        (fun _ _ h => nomatch h) (fun x _ => heval x)
    refine ⟨hq_all, hprune, fun vars hd hc_not hodd => ?_⟩
    let Tp := pruneTree c (base c) [] T
    have hcongr_p : subcubeXorSum base vars Tp.eval = subcubeXorSum base vars f := by
      refine subcubeXorSum_congr base vars Tp.eval f (fun x hx => ?_)
      have hxc : x c = base c := hx c hc_not
      exact (pruneTree_eval_eq c (base c) T [] x hxc (fun _ _ h => nomatch h)).trans (heval x)
    rw [← hcongr_p] at hodd
    have hvp : vars.length ≤ Tp.depth := hpart1 Tp vars hd hodd
    exact Nat.le_trans (Nat.add_le_add_right hvp 1) hprune

/-! ### 2. Full-cone parity vanishing and left-corner `+1` query boost for `evol` -/

private theorem rule_eq_xor_or (a b c : Bool) : rule a b c = xor a (b || c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem evol_zero_step (x : Int -> Bool) (p : Int) : evol x 0 p = x p := rfl

private theorem evol_succ_step (x : Int -> Bool) (n : Nat) (p : Int) :
    evol x (n + 1) p = rule (evol x n (p - 1)) (evol x n p) (evol x n (p + 1)) := rfl

private theorem evol_congr_cone : forall (n : Nat) (x y : Int -> Bool) (p : Int),
    (forall q : Int, p - (n : Int) ≤ q -> q ≤ p + (n : Int) -> x q = y q) ->
    evol x n p = evol y n p
  | 0, x, y, p, h => by rw [evol_zero_step, evol_zero_step]; exact h p (by omega) (by omega)
  | n + 1, x, y, p, h => by
      rw [evol_succ_step, evol_succ_step]
      rw [evol_congr_cone n x y (p - 1) (fun q h1 h2 => h q (by omega) (by omega)),
          evol_congr_cone n x y p (fun q h1 h2 => h q (by omega) (by omega)),
          evol_congr_cone n x y (p + 1) (fun q h1 h2 => h q (by omega) (by omega))]

private theorem evol_left_corner_flip : forall (n : Nat) (x : Int -> Bool) (p : Int),
    evol (setCell x (p - (n : Int)) (!x (p - (n : Int)))) n p = !evol x n p
  | 0, x, p => by rw [evol_zero_step, evol_zero_step]; simp [Int.sub_zero, setCell]
  | n + 1, x, p => by
      let c := p - ((n + 1 : Nat) : Int)
      let x1 := setCell x c (!x c)
      change evol x1 (n + 1) p = !evol x (n + 1) p
      rw [evol_succ_step, evol_succ_step, rule_eq_xor_or, rule_eq_xor_or]
      have hc : (p - 1) - (n : Int) = c := by dsimp [c]; omega
      have hleft : evol x1 n (p - 1) = !evol x n (p - 1) := by
        dsimp [x1]; rw [← hc]; exact evol_left_corner_flip n x (p - 1)
      have hmid : evol x1 n p = evol x n p :=
        evol_congr_cone n x1 x p (fun q h1 _ => setCell_ne x (!x c) (by dsimp [c]; omega))
      have hright : evol x1 n (p + 1) = evol x n (p + 1) :=
        evol_congr_cone n x1 x (p + 1) (fun q h1 _ => setCell_ne x (!x c) (by dsimp [c]; omega))
      rw [hleft, hmid, hright]
      cases evol x n (p - 1) <;> cases (evol x n p || evol x n (p + 1)) <;> rfl

/-- Contiguous ascending integer range `start, start + 1, ..., start + len - 1`. -/
def intRange (start : Int) : Nat -> List Int
  | 0 => []
  | k + 1 => start :: intRange (start + 1) k

private theorem intRange_length (s : Int) (k : Nat) : (intRange s k).length = k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp [intRange, ih]

private theorem mem_intRange_iff (s : Int) (k : Nat) (q : Int) :
    q ∈ intRange s k ↔ (s ≤ q ∧ q < s + (k : Int)) := by
  induction k generalizing s with
  | zero => simp [intRange]
  | succ k ih =>
      simp only [intRange, List.mem_cons, ih]
      omega

private theorem subcubeXorSum_flip_rel (v : Int) (vs : List Int) (hnot : forall u, u ∈ vs -> u ≠ v)
    (f : (Int -> Bool) -> Bool)
    (hflip : forall x : Int -> Bool, f (setCell x v true) = !f (setCell x v false)) :
    forall (base : Int -> Bool), 1 ≤ vs.length ->
      subcubeXorSum (setCell base v true) vs f = subcubeXorSum (setCell base v false) vs f := by
  induction vs with
  | nil => intro _ h; simp at h
  | cons w ws ih =>
      intro base _
      have hwv : w ≠ v := hnot w (List.Mem.head ws)
      cases ws with
      | nil =>
          simp only [subcubeXorSum]
          rw [setCell_comm base true false (Ne.symm hwv),
              setCell_comm base true true (Ne.symm hwv),
              setCell_comm base false false (Ne.symm hwv),
              setCell_comm base false true (Ne.symm hwv),
              hflip (setCell base w false), hflip (setCell base w true)]
          cases f (setCell (setCell base w false) v false) <;>
            cases f (setCell (setCell base w true) v false) <;> rfl
      | cons u us =>
          change xor (subcubeXorSum (setCell (setCell base v true) w false) (u :: us) f)
                     (subcubeXorSum (setCell (setCell base v true) w true) (u :: us) f) =
                 xor (subcubeXorSum (setCell (setCell base v false) w false) (u :: us) f)
                     (subcubeXorSum (setCell (setCell base v false) w true) (u :: us) f)
          rw [setCell_comm base true false (Ne.symm hwv),
              setCell_comm base true true (Ne.symm hwv),
              setCell_comm base false false (Ne.symm hwv),
              setCell_comm base false true (Ne.symm hwv)]
          have htail : forall z, z ∈ u :: us -> z ≠ v := fun z hz => hnot z (List.Mem.tail w hz)
          rw [ih htail (setCell base w false) (by simp),
              ih htail (setCell base w true) (by simp)]

/-- **Full-Cone Parity Vanishing and Left-Corner `+1` Query Boost (`evol_full_cone_parity_vanish_and_corner_boost`):**
1. For every `n >= 1` and `base`, `subcubeXorSum` of `evol · n 0` over the full `(2n + 1)`-cell
   light cone `[-n .. n]` equals `false` (the top `(2n + 1)`-variable ANF monomial vanishes);
2. For every `n : Nat` and every adaptive decision tree `T` computing `evol · n 0`, every execution
   path queries `-(n : Int)`, `(pruneTree (-(n : Int)) (base (-(n : Int))) [] T).depth + 1 <= T.depth`,
   and any duplicate-free subcube `vars` avoiding `-(n : Int)` with `subcubeXorSum base vars (fun x => evol x n 0) = true`
   forces `vars.length + 1 <= T.depth`. -/
theorem evol_full_cone_parity_vanish_and_corner_boost :
    (forall (n : Nat), 1 ≤ n -> forall base : Int -> Bool,
      subcubeXorSum base (intRange (-(n : Int)) (2 * n + 1)) (fun x => evol x n 0) = false) ∧
    (forall (n : Nat) (T : DTree), (forall x, T.eval x = evol x n 0) -> forall base : Int -> Bool,
      (forall x, -(n : Int) ∈ T.queriedOn x) ∧
      (pruneTree (-(n : Int)) (base (-(n : Int))) [] T).depth + 1 ≤ T.depth ∧
      (forall vars : List Int, DistinctList vars -> -(n : Int) ∉ vars ->
        subcubeXorSum base vars (fun x => evol x n 0) = true -> vars.length + 1 ≤ T.depth)) := by
  refine ⟨?_, ?_⟩
  · intro n hn base
    have hlen : 2 * n + 1 = (2 * n) + 1 := rfl
    rw [hlen]
    simp only [intRange, subcubeXorSum]
    have hnot : forall u, u ∈ intRange (-(n : Int) + 1) (2 * n) -> u ≠ -(n : Int) := by
      intro u hu; rw [mem_intRange_iff] at hu; omega
    have hflip : forall x : Int -> Bool,
        evol (setCell x (-(n : Int)) true) n 0 = !evol (setCell x (-(n : Int)) false) n 0 := by
      intro x
      let x0 := setCell x (-(n : Int)) false
      have hx0_c : x0 (0 - (n : Int)) = false := by
        rw [Int.zero_sub]; exact setCell_same x (-(n : Int)) false
      have hx1_eq : setCell x (-(n : Int)) true =
          setCell x0 (0 - (n : Int)) (!x0 (0 - (n : Int))) := by
        rw [hx0_c, Bool.not_false, Int.zero_sub]
        funext r
        by_cases hr : r = -(n : Int)
        · subst hr; simp [setCell]
        · dsimp [x0]; rw [setCell_ne x true hr, setCell_ne _ true hr, setCell_ne x false hr]
      rw [hx1_eq]; exact evol_left_corner_flip n x0 0
    have heq := subcubeXorSum_flip_rel (-(n : Int)) (intRange (-(n : Int) + 1) (2 * n))
      hnot (fun x => evol x n 0) hflip base (by rw [intRange_length]; omega)
    rw [heq, Bool.xor_self]
  · intro n T heval base
    have hflip_n : forall x : Int -> Bool,
        evol (setCell x (-(n : Int)) (!x (-(n : Int)))) n 0 = !evol x n 0 := by
      intro x
      have hz : (-(n : Int)) = 0 - (n : Int) := by omega
      rw [hz]; exact evol_left_corner_flip n x 0
    exact (dtree_subcube_and_witness_lower_bounds T (fun x => evol x n 0) heval base).2.2
      (-(n : Int)) hflip_n

/-! ### 3. Universal coarse-to-fine streaming state locality and `2^(n/2 + 1)` bound for `zrow` -/

private theorem testBit_of_div_pow (n i : Nat) : n.testBit i = ((n / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

private theorem testBit_mul_pow_two_add (k Q r i : Nat) (hr : r < 2 ^ k) :
    (2 ^ k * Q + r).testBit i = (if i < k then r.testBit i else Q.testBit (i - k)) := by
  by_cases hik : i < k
  · simp only [hik, ↓reduceIte, testBit_of_div_pow]
    have hpow : 2 ^ k * Q = 2 ^ i * (2 ^ (k - i) * Q) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hik)]
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hdiv : (2 ^ k * Q + r) / 2 ^ i = 2 ^ (k - i) * Q + r / 2 ^ i := by
      rw [hpow, Nat.mul_add_div hpos]
    have heven : (2 ^ (k - i) * Q) % 2 = 0 := by
      obtain ⟨d, hd⟩ : exists d, k - i = d + 1 := ⟨k - i - 1, by omega⟩
      have hm2 : 2 ^ (k - i) * Q = 2 * (2 ^ d * Q) := by
        rw [hd, Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc]
      rw [hm2]; omega
    rw [hdiv]
    have hm : (2 ^ (k - i) * Q + r / 2 ^ i) % 2 = (r / 2 ^ i) % 2 := by omega
    rw [hm]
  · simp only [hik, ↓reduceIte, testBit_of_div_pow]
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hdiv1 : (2 ^ k * Q + r) / 2 ^ k = Q := by
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hr, Nat.add_zero]
    have hipow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hdiv2 : (2 ^ k * Q + r) / 2 ^ i = Q / 2 ^ (i - k) := by
      rw [hipow, ← Nat.div_div_eq_div_mul, hdiv1]
    rw [hdiv2]

private theorem zrow_congr_cone_local (L1 L2 : Nat -> Bool) :
    forall (t k : Nat), (forall j, j ≤ k + t -> L1 j = L2 j) -> zrow L1 t k = zrow L2 t k
  | 0, 0, _ => by simp [zrow_wall]
  | 0, k + 1, h => by rw [zrow_zero, zrow_zero]; exact h (k + 1) (Nat.le_refl _)
  | t + 1, 0, _ => by simp [zrow_wall]
  | t + 1, k + 1, h => by
      rw [zrow_succ, zrow_succ]
      rw [zrow_congr_cone_local L1 L2 t (k + 2) (fun j hj => h j (by omega)),
          zrow_congr_cone_local L1 L2 t (k + 1) (fun j hj => h j (by omega)),
          zrow_congr_cone_local L1 L2 t k (fun j hj => h j (by omega))]

private theorem iter_F_testBit_zero_congr (n Y1 Y2 : Nat)
    (hbits : forall i, i < n + 1 -> Y1.testBit i = Y2.testBit i) :
    (iter F n Y1).testBit 0 = (iter F n Y2).testBit 0 := by
  have hr1 : (iter F n Y1).testBit 0 = zrow (rowOfNat Y1) n 1 :=
    (zrow_rowOfNat Y1 n 1).symm
  have hr2 : (iter F n Y2).testBit 0 = zrow (rowOfNat Y2) n 1 :=
    (zrow_rowOfNat Y2 n 1).symm
  rw [hr1, hr2]
  refine zrow_congr_cone_local (rowOfNat Y1) (rowOfNat Y2) n 1 (fun j hj => ?_)
  rcases j with _ | i
  · rfl
  · exact hbits i (by omega)

/-- Packs low-half responses for `lo < bound` under `iter F n (2^m * hi + lo)`. -/
def packLowResponses (n hi m : Nat) : Nat -> Nat
  | 0 => 0
  | lo + 1 =>
      (if (iter F n (2 ^ m * hi + lo)).testBit 0 then 2 ^ lo else 0) + packLowResponses n hi m lo

/-- Packed truth-table signature on `0 .. 2^((n+1)/2) - 1` induced by high-half state `hi`. -/
def zrowHighSig (n hi : Nat) : Nat :=
  packLowResponses n hi ((n + 1) / 2) (2 ^ ((n + 1) / 2))

private theorem packLowResponses_mod_eq (n hi : Nat) :
    forall bnd : Nat, bnd ≤ 2 ^ ((n + 1) / 2) ->
      packLowResponses n hi ((n + 1) / 2) bnd =
      packLowResponses n (hi % 2 ^ (n / 2 + 1)) ((n + 1) / 2) bnd
  | 0, _ => rfl
  | lo + 1, hbnd => by
      let m := (n + 1) / 2
      let h := n / 2 + 1
      simp only [packLowResponses]
      have hlo_lt : lo < 2 ^ m := by dsimp [m]; omega
      have hmh : m + h = n + 1 := by dsimp [m, h]; omega
      have hbit_eq : (iter F n (2 ^ m * hi + lo)).testBit 0 =
          (iter F n (2 ^ m * (hi % 2 ^ h) + lo)).testBit 0 := by
        refine iter_F_testBit_zero_congr n _ _ (fun i hi_lt => ?_)
        rw [testBit_mul_pow_two_add m hi lo i hlo_lt,
            testBit_mul_pow_two_add m (hi % 2 ^ h) lo i hlo_lt]
        by_cases him : i < m
        · simp [him]
        · simp only [him, ↓reduceIte, Nat.testBit_mod_two_pow]
          have hlt_h : i - m < h := by omega
          simp [hlt_h]
      rw [hbit_eq, packLowResponses_mod_eq n hi lo (by omega)]

/-- Deduplicates a list of natural numbers preserving membership. -/
def dedupNat : List Nat -> List Nat
  | [] => []
  | x :: xs => let r := dedupNat xs; if x ∈ r then r else x :: r

private theorem distinctList_dedupNat : forall xs : List Nat, DistinctList (dedupNat xs)
  | [] => DistinctList.nil
  | x :: xs => by
      simp only [dedupNat]
      by_cases hx : x ∈ dedupNat xs
      · simp [hx, distinctList_dedupNat xs]
      · simp only [hx, ↓reduceIte]
        exact DistinctList.cons hx (distinctList_dedupNat xs)

private theorem dedupNat_length_le : forall xs : List Nat, (dedupNat xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      simp only [dedupNat, List.length_cons]
      have ih := dedupNat_length_le xs
      by_cases hx : x ∈ dedupNat xs <;> simp [hx] <;> omega

private theorem mem_dedupNat_iff (xs : List Nat) (a : Nat) : a ∈ dedupNat xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [dedupNat]
  | cons x rest ih =>
      simp only [dedupNat, List.mem_cons]
      by_cases hx : x ∈ dedupNat rest
      · simp only [hx, ↓reduceIte, ih]
        constructor
        · intro h; exact Or.inr h
        · rintro (rfl | h); exact ih.mp hx; exact h
      · simp only [hx, ↓reduceIte, List.mem_cons, ih]

/-- Duplicate-free list of all streaming Myhill-Nerode signatures of `zrow · n 1` across `m = (n+1)/2`. -/
def zrowStreamingSigs (n : Nat) : List Nat :=
  dedupNat ((List.range (2 ^ (n / 2 + 1))).map (zrowHighSig n))

/-- **Streaming State Locality and `2^(n/2 + 1)` Bound for `zrow` (`zrow_streaming_state_locality_and_bound`):**
for every `n : Nat`:
1. `zrowHighSig n hi = zrowHighSig n (hi % 2 ^ (n / 2 + 1))` for **every** `hi : Nat`
   (because column `1` at time `n` reads only bits `0 .. n` of `Y` via `zrow_rowOfNat`);
2. Every `hi : Nat` has its signature in the duplicate-free list `zrowStreamingSigs n`,
   whose length satisfies `(zrowStreamingSigs n).length <= 2 ^ (n / 2 + 1)`. -/
theorem zrow_streaming_state_locality_and_bound (n : Nat) :
    (forall hi : Nat, zrowHighSig n hi = zrowHighSig n (hi % 2 ^ (n / 2 + 1))) ∧
    DistinctList (zrowStreamingSigs n) ∧
    (forall hi : Nat, zrowHighSig n hi ∈ zrowStreamingSigs n) ∧
    (zrowStreamingSigs n).length ≤ 2 ^ (n / 2 + 1) := by
  have hmod : forall hi : Nat, zrowHighSig n hi = zrowHighSig n (hi % 2 ^ (n / 2 + 1)) :=
    fun hi => packLowResponses_mod_eq n hi (2 ^ ((n + 1) / 2)) (Nat.le_refl _)
  refine ⟨hmod, distinctList_dedupNat _, fun hi => ?_, ?_⟩
  · rw [hmod hi]
    simp only [zrowStreamingSigs, mem_dedupNat_iff, List.mem_map, List.mem_range]
    exact ⟨hi % 2 ^ (n / 2 + 1), Nat.mod_lt hi (Nat.pow_pos (by decide)), rfl⟩
  · have hle := dedupNat_length_le ((List.range (2 ^ (n / 2 + 1))).map (zrowHighSig n))
    simp only [List.length_map, List.length_range] at hle
    exact hle

/-! ### 4. Public shield-bit collision theorem and closed step-`1` odd `G`-image equality -/

private theorem F_shield_high_bits_eq {k r1 r2 : Nat} (hk : 1 ≤ k)
    (hr1 : r1 < 2 ^ k) (hr2 : r2 < 2 ^ k)
    (hs1 : r1.testBit (k - 1) = true) (hs2 : r2.testBit (k - 1) = true)
    (Q i : Nat) (hi : k - 1 ≤ i) :
    (F (2 ^ k * Q + r1)).testBit i = (F (2 ^ k * Q + r2)).testBit i := by
  rcases i with _ | j
  · have hk1 : k = 1 := by omega
    subst hk1
    rw [testBit_F_zero, testBit_F_zero,
        testBit_mul_pow_two_add 1 Q r1 1 hr1, testBit_mul_pow_two_add 1 Q r2 1 hr2,
        testBit_mul_pow_two_add 1 Q r1 0 hr1, testBit_mul_pow_two_add 1 Q r2 0 hr2]
    simp at hs1 hs2
    simp [hs1, hs2]
  · rw [testBit_F_succ, testBit_F_succ]
    have h_up1 : (2 ^ k * Q + r1).testBit (j + 2) = Q.testBit (j + 2 - k) := by
      rw [testBit_mul_pow_two_add k Q r1 (j + 2) hr1]; simp [show ¬(j + 2 < k) by omega]
    have h_up2 : (2 ^ k * Q + r2).testBit (j + 2) = Q.testBit (j + 2 - k) := by
      rw [testBit_mul_pow_two_add k Q r2 (j + 2) hr2]; simp [show ¬(j + 2 < k) by omega]
    rw [h_up1, h_up2]
    by_cases hjk : j + 1 = k - 1
    · rw [hjk]
      have hm1 : (2 ^ k * Q + r1).testBit (k - 1) = true := by
        rw [testBit_mul_pow_two_add k Q r1 (k - 1) hr1]; simp [show k - 1 < k by omega, hs1]
      have hm2 : (2 ^ k * Q + r2).testBit (k - 1) = true := by
        rw [testBit_mul_pow_two_add k Q r2 (k - 1) hr2]; simp [show k - 1 < k by omega, hs2]
      rw [hm1, hm2, Bool.true_or, Bool.true_or]
    · have hc1 : (2 ^ k * Q + r1).testBit (j + 1) = Q.testBit (j + 1 - k) := by
        rw [testBit_mul_pow_two_add k Q r1 (j + 1) hr1]; simp [show ¬(j + 1 < k) by omega]
      have hc2 : (2 ^ k * Q + r2).testBit (j + 1) = Q.testBit (j + 1 - k) := by
        rw [testBit_mul_pow_two_add k Q r2 (j + 1) hr2]; simp [show ¬(j + 1 < k) by omega]
      rw [hc1, hc2]
      by_cases hj0 : j = k - 1
      · rw [hj0]
        have hl1 : (2 ^ k * Q + r1).testBit (k - 1) = true := by
          rw [testBit_mul_pow_two_add k Q r1 (k - 1) hr1]; simp [show k - 1 < k by omega, hs1]
        have hl2 : (2 ^ k * Q + r2).testBit (k - 1) = true := by
          rw [testBit_mul_pow_two_add k Q r2 (k - 1) hr2]; simp [show k - 1 < k by omega, hs2]
        rw [hl1, hl2]
      · have hl1 : (2 ^ k * Q + r1).testBit j = Q.testBit (j - k) := by
          rw [testBit_mul_pow_two_add k Q r1 j hr1]; simp [show ¬(j < k) by omega]
        have hl2 : (2 ^ k * Q + r2).testBit j = Q.testBit (j - k) := by
          rw [testBit_mul_pow_two_add k Q r2 j hr2]; simp [show ¬(j < k) by omega]
        rw [hl1, hl2]

private theorem F_low_bits_indep_Q {k r : Nat} (hr : r < 2 ^ k) (Q i : Nat) (hi : i + 1 < k) :
    (F (2 ^ k * Q + r)).testBit i = (F r).testBit i := by
  rcases i with _ | j
  · rw [testBit_F_zero, testBit_F_zero,
        testBit_mul_pow_two_add k Q r 1 hr, testBit_mul_pow_two_add k Q r 0 hr]
    simp [show 1 < k by omega, show 0 < k by omega]
  · rw [testBit_F_succ, testBit_F_succ,
        testBit_mul_pow_two_add k Q r (j + 2) hr,
        testBit_mul_pow_two_add k Q r (j + 1) hr,
        testBit_mul_pow_two_add k Q r j hr]
    simp [show j + 2 < k by omega, show j + 1 < k by omega, show j < k by omega]

/-- **Shield-Bit Preimage Collision Lemma for `F` (`F_shield_eq`):**
if `1 <= k`, `r1, r2 < 2 ^ k` both have shield bit `k - 1` set (`testBit (k - 1) = true`),
and `F r1`, `F r2` agree on all bits strictly below `k - 1`, then
`F (2 ^ k * Q + r1) = F (2 ^ k * Q + r2)` for **every** `Q : Nat`. -/
theorem F_shield_eq {k r1 r2 : Nat} (hk : 1 ≤ k)
    (hr1 : r1 < 2 ^ k) (hr2 : r2 < 2 ^ k)
    (hs1 : r1.testBit (k - 1) = true) (hs2 : r2.testBit (k - 1) = true)
    (hlow : forall i, i < k - 1 -> (F r1).testBit i = (F r2).testBit i) (Q : Nat) :
    F (2 ^ k * Q + r1) = F (2 ^ k * Q + r2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k - 1
  · rw [F_low_bits_indep_Q hr1 Q i (by omega), F_low_bits_indep_Q hr2 Q i (by omega), hlow i hi]
  · exact F_shield_high_bits_eq hk hr1 hr2 hs1 hs2 Q i (by omega)

private theorem F_eight_add_six_eq_five (Q : Nat) : F (8 * Q + 6) = F (8 * Q + 5) := by
  have h65 : (F 6).testBit 0 = (F 5).testBit 0 ∧ (F 6).testBit 1 = (F 5).testBit 1 := by decide
  refine F_shield_eq (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i hi => ?_) Q
  have hc : i = 0 ∨ i = 1 := by omega
  rcases hc with rfl | rfl
  · exact h65.1
  · exact h65.2

private theorem F_sixteen_add_twelve_eq_eleven (Q : Nat) : F (16 * Q + 12) = F (16 * Q + 11) := by
  have h12 : (F 12).testBit 0 = (F 11).testBit 0 ∧ (F 12).testBit 1 = (F 11).testBit 1 ∧
      (F 12).testBit 2 = (F 11).testBit 2 := by decide
  refine F_shield_eq (k := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i hi => ?_) Q
  have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · exact h12.1
  · exact h12.2.1
  · exact h12.2.2

private theorem mod_eight_of_low_three_bits (A B : Nat)
    (h0 : A.testBit 0 = B.testBit 0) (h1 : A.testBit 1 = B.testBit 1) (h2 : A.testBit 2 = B.testBit 2) :
    A % 8 = B % 8 := by
  have hm : forall X, X % 8 =
      (if X.testBit 0 then 1 else 0) + (if X.testBit 1 then 2 else 0) + (if X.testBit 2 then 4 else 0) := by
    intro X
    rw [testBit_of_div_pow X 0, testBit_of_div_pow X 1, testBit_of_div_pow X 2]
    have d0 : X / 2 ^ 0 = X := Nat.div_one X
    have d1 : X / 2 ^ 1 = X / 2 := rfl
    have d2 : X / 2 ^ 2 = X / 4 := rfl
    rw [d0, d1, d2]
    by_cases b0 : X % 2 = 1 <;> by_cases b1 : (X / 2) % 2 = 1 <;> by_cases b2 : (X / 4) % 2 = 1 <;>
      simp [b0, b1, b2] <;> try omega
  rw [hm A, hm B, h0, h1, h2]

private theorem div_eight_eq_of_high_bits (A B : Nat) (h : forall i, 3 ≤ i -> A.testBit i = B.testBit i) :
    A / 8 = B / 8 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hj : forall X, (X / 8).testBit j = X.testBit (j + 3) := fun X => by
    rw [testBit_of_div_pow, testBit_of_div_pow, Nat.div_div_eq_div_mul]
    have hp : 8 * 2 ^ j = 2 ^ (j + 3) := by rw [Nat.pow_add, Nat.mul_comm]
    rw [hp]
  rw [hj A, hj B, h (j + 3) (by omega)]

private theorem G_sixteen_add_four_eq_five (Q : Nat) :
    G (16 * Q + 4) = G (16 * Q + 5) ∧ F (16 * Q + 4) ≠ F (16 * Q + 5) := by
  let A := F (16 * Q + 4)
  let B := F (16 * Q + 5)
  have hA8 : A % 8 = 6 := by
    have hm := mod_eight_of_low_three_bits A (F 4)
      (F_low_bits_indep_Q (k := 4) (by decide) Q 0 (by decide))
      (F_low_bits_indep_Q (k := 4) (by decide) Q 1 (by decide))
      (F_low_bits_indep_Q (k := 4) (by decide) Q 2 (by decide))
    have hf4 : F 4 % 8 = 6 := by decide
    exact hm.trans hf4
  have hB8 : B % 8 = 5 := by
    have hm := mod_eight_of_low_three_bits B (F 5)
      (F_low_bits_indep_Q (k := 4) (by decide) Q 0 (by decide))
      (F_low_bits_indep_Q (k := 4) (by decide) Q 1 (by decide))
      (F_low_bits_indep_Q (k := 4) (by decide) Q 2 (by decide))
    have hf5 : F 5 % 8 = 5 := by decide
    exact hm.trans hf5
  have hdiv : A / 8 = B / 8 := by
    refine div_eight_eq_of_high_bits A B (fun i hi => ?_)
    have e4 : 16 * Q + 4 = 2 ^ 3 * (2 * Q) + 4 := by omega
    have e5 : 16 * Q + 5 = 2 ^ 3 * (2 * Q) + 5 := by omega
    dsimp [A, B]; rw [e4, e5]
    exact F_shield_high_bits_eq (k := 3) (by decide) (by decide) (by decide)
      (by decide) (by decide) (2 * Q) i (by omega)
  refine ⟨?_, ?_⟩
  · unfold G
    change F A = F B
    have ha : A = 8 * (A / 8) + 6 := by have hd := Nat.div_add_mod A 8; omega
    have hb : B = 8 * (A / 8) + 5 := by have hd := Nat.div_add_mod B 8; omega
    rw [ha, hb, F_eight_add_six_eq_five]
  · intro heq; change A = B at heq; rw [heq, hB8] at hA8; exact absurd hA8 (by decide)

/-- **Closed Step-`1` Odd `G`-Image Characterization (`G_odd_image_eq_odd_seed_image`):**
1. `F (8 * Q + 6) = F (8 * Q + 5)`, `F (16 * Q + 12) = F (16 * Q + 11)`, and
   `G (16 * Q + 4) = G (16 * Q + 5)` (while `F (16 * Q + 4) != F (16 * Q + 5)`) for all `Q : Nat`;
2. Across **every** `Z : Nat`, `Z` is an odd element of `G(Nat)` if and only if `Z` is an odd
   element of `G(Odd)` (`{G Y | Y in Nat} & Odd = {G Y | Y in Odd} & Odd`). -/
theorem G_odd_image_eq_odd_seed_image :
    (forall Q : Nat, F (8 * Q + 6) = F (8 * Q + 5) ∧
      F (16 * Q + 12) = F (16 * Q + 11) ∧
      G (16 * Q + 4) = G (16 * Q + 5) ∧ F (16 * Q + 4) ≠ F (16 * Q + 5)) ∧
    (forall Z : Nat, (Z % 2 = 1 ∧ exists Y : Nat, G Y = Z) ↔
      (Z % 2 = 1 ∧ exists Y : Nat, Y % 2 = 1 ∧ G Y = Z)) := by
  refine ⟨fun Q => ⟨F_eight_add_six_eq_five Q, F_sixteen_add_twelve_eq_eleven Q,
    (G_sixteen_add_four_eq_five Q).1, (G_sixteen_add_four_eq_five Q).2⟩, fun Z => ?_⟩
  constructor
  · rintro ⟨hz, ⟨Y, rfl⟩⟩
    refine ⟨hz, ?_⟩
    by_cases hy : Y % 2 = 1
    · exact ⟨Y, hy, rfl⟩
    · have hy2 : (G Y).testBit 0 = Y.testBit 2 := by
        have hy0 : Y.testBit 0 = false := by rw [Nat.testBit_zero]; simp; omega
        unfold G
        rw [testBit_F_zero, testBit_F_succ Y 0, testBit_F_zero, hy0, Bool.or_false]
        cases Y.testBit 2 <;> cases Y.testBit 1 <;> rfl
      have hgz1 : (G Y).testBit 0 = true := by rw [Nat.testBit_zero]; simp [hz]
      rw [hgz1] at hy2
      have hbit2 : (Y / 4) % 2 = 1 := by
        have ht := hy2.symm; rw [testBit_of_div_pow] at ht; simp at ht; exact ht
      have hmod8 : Y % 8 = 4 ∨ Y % 8 = 6 := by omega
      rcases hmod8 with h4 | h6
      · have hmod16 : Y % 16 = 4 ∨ Y % 16 = 12 := by omega
        rcases hmod16 with hm4 | hm12
        · let Q := Y / 16
          have hY : Y = 16 * Q + 4 := by dsimp [Q]; omega
          refine ⟨16 * Q + 5, by omega, ?_⟩
          rw [hY]; exact (G_sixteen_add_four_eq_five Q).1.symm
        · let Q := Y / 16
          have hY : Y = 16 * Q + 12 := by dsimp [Q]; omega
          refine ⟨16 * Q + 11, by omega, ?_⟩
          unfold G; rw [hY, F_sixteen_add_twelve_eq_eleven Q]
      · let Q := Y / 8
        have hY : Y = 8 * Q + 6 := by dsimp [Q]; omega
        refine ⟨8 * Q + 5, by omega, ?_⟩
        unfold G; rw [hY, F_eight_add_six_eq_five Q]
  · rintro ⟨hz, ⟨Y, _, hY⟩⟩
    exact ⟨hz, ⟨Y, hY⟩⟩

/-! ### 5. Step-`2` trajectory strict split at `Z = 25` and odd-to-odd `Q01` collisions -/

private def HasTopBit (X m : Nat) : Prop :=
  X.testBit m = true ∧ forall j, m < j -> X.testBit j = false

private theorem exists_hasTopBit_of_two_le : forall X : Nat, 2 ≤ X -> exists m, 1 ≤ m ∧ HasTopBit X m := by
  intro X
  induction X using Nat.strongRecOn with
  | ind X ih =>
      intro hX
      by_cases hX4 : X < 4
      · have hc : X = 2 ∨ X = 3 := by omega
        rcases hc with rfl | rfl
        · refine ⟨1, Nat.le_refl 1, by decide, fun j hj => Nat.testBit_lt_two_pow ?_⟩
          exact Nat.lt_of_lt_of_le (by decide : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hj)
        · refine ⟨1, Nat.le_refl 1, by decide, fun j hj => Nat.testBit_lt_two_pow ?_⟩
          exact Nat.lt_of_lt_of_le (by decide : 3 < 2 ^ 2) (Nat.pow_le_pow_right (by decide) hj)
      · obtain ⟨m0, hm0_ge, htop0, hzero0⟩ := ih (X / 2) (by omega) (by omega)
        refine ⟨m0 + 1, by omega, ?_, fun j hj => ?_⟩
        · rw [Nat.testBit_succ]; exact htop0
        · obtain ⟨k, rfl⟩ : exists k, j = k + 1 := ⟨j - 1, by omega⟩
          rw [Nat.testBit_succ]; exact hzero0 k (by omega)

private theorem hasTopBit_F {X m : Nat} (h : HasTopBit X m) : HasTopBit (F X) (m + 1) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [testBit_F_succ, h.2 (m + 2) (by omega), h.2 (m + 1) (by omega), h.1]
    rfl
  · obtain ⟨d, rfl⟩ : exists d, j = d + 1 := ⟨j - 1, by omega⟩
    rw [testBit_F_succ, h.2 (d + 2) (by omega), h.2 (d + 1) (by omega), h.2 d (by omega)]
    rfl

private theorem two_pow_le_of_testBit_true {Z k : Nat} (h : Z.testBit k = true) : 2 ^ k ≤ Z := by
  refine Classical.byContradiction fun hnot => ?_
  have hlt : Z < 2 ^ k := by omega
  rw [Nat.testBit_lt_two_pow hlt] at h
  exact Bool.noConfusion h

/-- **Step-`2` Trajectory Separation at `Z = 25` (`G2_odd_trajectory_strict_split_at_25`):**
1. For every `Y >= 2`, `32 <= G (G Y)`;
2. `25` is odd and `G (G 1) = 25`, and `Y = 1` is the **unique** `G^2`-preimage of `25` in `Nat`;
3. Because `G 1 = 6` is even, **no** `Q01`-valid seed (`Y % 2 = 1 ∧ G Y % 2 = 1`) maps to `25`. -/
theorem G2_odd_trajectory_strict_split_at_25 :
    (forall Y : Nat, 2 ≤ Y -> 32 ≤ G (G Y)) ∧
    (25 % 2 = 1 ∧ G (G 1) = 25 ∧ forall Y : Nat, G (G Y) = 25 -> Y = 1) ∧
    ¬ (exists Y : Nat, Y % 2 = 1 ∧ G Y % 2 = 1 ∧ G (G Y) = 25) := by
  have hge32 : forall Y : Nat, 2 ≤ Y -> 32 ≤ G (G Y) := by
    intro Y hY
    obtain ⟨m, hm1, htop⟩ := exists_hasTopBit_of_two_le Y hY
    have htop4 : HasTopBit (G (G Y)) (m + 4) := by
      unfold G
      have h1 := hasTopBit_F htop
      have h2 := hasTopBit_F h1
      have h3 := hasTopBit_F h2
      exact hasTopBit_F h3
    have hpow : 2 ^ 5 ≤ 2 ^ (m + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hpow (two_pow_le_of_testBit_true htop4.1)
  have huniq : forall Y : Nat, G (G Y) = 25 -> Y = 1 := by
    intro Y h25
    by_cases hY2 : 2 ≤ Y
    · have h32 := hge32 Y hY2; omega
    · have hc : Y = 0 ∨ Y = 1 := by omega
      rcases hc with rfl | rfl
      · have h0 : G (G 0) = 0 := by decide
        rw [h0] at h25; omega
      · rfl
  refine ⟨hge32, ⟨by decide, by decide, huniq⟩, ?_⟩
  rintro ⟨Y, _, hg1, hg2⟩
  have hY1 := huniq Y hg2
  subst hY1
  have hg1_val : G 1 % 2 = 0 := by decide
  rw [hg1_val] at hg1; omega

/-- **Odd-to-Odd `Q01` Seed Collision Progression (`G_odd_seed_collision_progression_128`):**
for every `Q : Nat`, `Y1 = 128 * Q + 85` and `Y2 = 128 * Q + 99` are distinct odd seeds separated
by `F` (`F Y1 != F Y2`), yet `G Y1 = G Y2` and `G Y1 % 2 = 1`. -/
theorem G_odd_seed_collision_progression_128 (Q : Nat) :
    128 * Q + 85 ≠ 128 * Q + 99 ∧
    (128 * Q + 85) % 2 = 1 ∧ (128 * Q + 99) % 2 = 1 ∧
    F (128 * Q + 85) ≠ F (128 * Q + 99) ∧
    G (128 * Q + 85) = G (128 * Q + 99) ∧ G (128 * Q + 85) % 2 = 1 := by
  let A := F (128 * Q + 85)
  let B := F (128 * Q + 99)
  have hA8 : A % 8 = 5 := by
    have hm := mod_eight_of_low_three_bits A (F 85)
      (F_low_bits_indep_Q (k := 7) (by decide) Q 0 (by decide))
      (F_low_bits_indep_Q (k := 7) (by decide) Q 1 (by decide))
      (F_low_bits_indep_Q (k := 7) (by decide) Q 2 (by decide))
    have hf85 : F 85 % 8 = 5 := by decide
    exact hm.trans hf85
  have hB8 : B % 8 = 6 := by
    have hm := mod_eight_of_low_three_bits B (F 99)
      (F_low_bits_indep_Q (k := 7) (by decide) Q 0 (by decide))
      (F_low_bits_indep_Q (k := 7) (by decide) Q 1 (by decide))
      (F_low_bits_indep_Q (k := 7) (by decide) Q 2 (by decide))
    have hf99 : F 99 % 8 = 6 := by decide
    exact hm.trans hf99
  have hdiv : A / 8 = B / 8 := by
    refine div_eight_eq_of_high_bits A B (fun i hi => ?_)
    by_cases hi6 : i < 6
    · have hA_lo := F_low_bits_indep_Q (k := 7) (r := 85) (by decide) Q i (by omega)
      have hB_lo := F_low_bits_indep_Q (k := 7) (r := 99) (by decide) Q i (by omega)
      dsimp [A, B]; rw [hA_lo, hB_lo]
      have h85_99 : (F 85).testBit 3 = (F 99).testBit 3 ∧ (F 85).testBit 4 = (F 99).testBit 4 ∧
          (F 85).testBit 5 = (F 99).testBit 5 := by decide
      have hc : i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases hc with rfl | rfl | rfl
      · exact h85_99.1
      · exact h85_99.2.1
      · exact h85_99.2.2
    · exact F_shield_high_bits_eq (k := 7) (by decide) (by decide) (by decide)
        (by decide) (by decide) Q i (by omega)
  have ha : A = 8 * (A / 8) + 5 := by have hd := Nat.div_add_mod A 8; omega
  have hb : B = 8 * (A / 8) + 6 := by have hd := Nat.div_add_mod B 8; omega
  have hGeq : G (128 * Q + 85) = G (128 * Q + 99) := by
    unfold G; change F A = F B; rw [ha, hb, F_eight_add_six_eq_five]
  have hGodd : G (128 * Q + 85) % 2 = 1 := by
    unfold G; change F A % 2 = 1; rw [ha]
    have h0 := F_low_bits_indep_Q (k := 3) (r := 5) (by decide) (A / 8) 0 (by decide)
    have hf5 : (F 5).testBit 0 = true := by decide
    rw [hf5] at h0; rw [Nat.testBit_zero] at h0; simp at h0; exact h0
  refine ⟨by omega, by omega, by omega, ?_, hGeq, hGodd⟩
  intro heq; change A = B at heq; rw [heq, hB8] at hA8; exact absurd hA8 (by decide)

end Ruliology.CellularAutomata.Rule30LinearComplexity
