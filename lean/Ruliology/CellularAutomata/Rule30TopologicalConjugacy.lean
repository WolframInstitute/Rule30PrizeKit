module

public import Ruliology.CellularAutomata.Rule30LinearCharts

/-!
# Cantor compactness, Hedlund one-sided shift rigidity, and automorphisms of `KK`

This module formalizes the product-topology compactness equivalence noted in `Rule30LinearCharts`
and classifies all continuous shift-commuting automorphisms of the one-sided full 2-shift and of
Rule 30's constrained zero-boundary class `(KK, zrow · 2)` in core Lean (with no kernel tables):

- `uld_iff_pointwiseCont_and_open_counterexample`: `ULD D f ↔ PointwiseCont D f` on every
  `ClosedDom D` via Koenig's tree lemma, plus a sharp counterexample on the open set `NotAllTrue`.
- `closedDom_image_and_inverse_uld_of_pointwiseCont`, `linear_chart_of_one_way_pointwiseCont`:
  proves `ClosedDom InX` and `ClosedDom KK`, automatic closedness of `A` and `ULD` of `Φ'` from
  one-way `PointwiseCont D Φ`, and upgrades `linear_chart_is_free_bit_chart` to one-way `PointwiseCont`.
- `hedlund_one_sided_shift_automorphisms`, `kk_two_step_automorphism_group_order_two`: Hedlund's
  1969 theorem (`iff` form) and exact order-`2` automorphism rigidity of `(KK, zrow · 2)`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TopologicalConjugacy
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30ZeroBoundary
open Ruliology.CellularAutomata.Rule30LinearCharts
/-! ### 1. Cantor-tree compactness, `ULD ↔ PointwiseCont` on closed domains, and open counterexample -/

/-- Topological closedness of a subset `D` of Cantor space `Nat -> Bool` in the product topology:
`D` contains every sequence `x` whose finite prefixes all meet `D`. -/
def ClosedDom (D : (Nat -> Bool) -> Prop) : Prop :=
  forall x : Nat -> Bool,
    (forall N : Nat, exists y : Nat -> Bool, D y ∧ forall i : Nat, i < N -> y i = x i) -> D x

/-- Pointwise continuity on `D` in the product topology on `Nat -> Bool`: at each `x` in `D` and
each output coordinate `k`, some finite prefix window `N` around `x` determines `f · k` on `D`. -/
def PointwiseCont (D : (Nat -> Bool) -> Prop) (f : (Nat -> Bool) -> Nat -> Bool) : Prop :=
  forall (k : Nat) (x : Nat -> Bool), D x ->
    exists N : Nat, forall y : Nat -> Bool, D y -> (forall i : Nat, i < N -> x i = y i) -> f x k = f y k

private theorem getD_append_left : forall (w : List Bool) (b : Bool) (i : Nat),
    i < w.length -> (w ++ [b]).getD i false = w.getD i false
  | [], _, _, hi => by simp at hi
  | _ :: _, _, 0, _ => rfl
  | _ :: ws, b, i + 1, hi => getD_append_left ws b i (by simp at hi; omega)

private theorem getD_append_self (w : List Bool) (b : Bool) :
    (w ++ [b]).getD w.length false = b := by
  induction w with
  | nil => rfl
  | cons _ _ ih => exact ih

private noncomputable def konigBranch (Good : List Bool -> Prop) : Nat -> List Bool
  | 0 => []
  | n + 1 =>
      let w := konigBranch Good n
      haveI : Decidable (Good (w ++ [false])) := Classical.propDecidable _
      if Good (w ++ [false]) then w ++ [false] else w ++ [true]

private theorem konigBranch_length (Good : List Bool -> Prop) : forall n : Nat,
    (konigBranch Good n).length = n
  | 0 => rfl
  | n + 1 => by
      unfold konigBranch; dsimp only
      split <;> simp [konigBranch_length Good n]

private theorem konigBranch_prefix (Good : List Bool -> Prop) : forall {n m : Nat},
    n ≤ m -> forall i : Nat, i < n ->
      (konigBranch Good m).getD i false = (konigBranch Good n).getD i false := by
  intro n m hle
  induction m with
  | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; intro _ hi; omega
  | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm; intro _ _; rfl
      · intro i hi
        have hstep : (konigBranch Good (m + 1)).getD i false = (konigBranch Good m).getD i false := by
          have him : i < (konigBranch Good m).length := by rw [konigBranch_length]; omega
          have hdef : konigBranch Good (m + 1) =
              (haveI : Decidable (Good (konigBranch Good m ++ [false])) := Classical.propDecidable _;
               if Good (konigBranch Good m ++ [false]) then konigBranch Good m ++ [false]
               else konigBranch Good m ++ [true]) := rfl
          rw [hdef]
          split <;> exact getD_append_left (konigBranch Good m) _ i him
        rw [hstep]; exact ih (by omega) i hi

/-- **Universal Cantor Compactness Engine (`konig_limit_point`):** for any `ClosedDom D` and any
antitone sequence of properties `P M` (`M1 <= M2 -> P M2 x -> P M1 x`) satisfiable in `D` at every `M`,
there exists a cluster point `xStar` in `D` every cylinder neighborhood of which meets `P M` for all `M`. -/
private theorem konig_limit_point {D : (Nat -> Bool) -> Prop} (hD : ClosedDom D)
    (P : Nat -> (Nat -> Bool) -> Prop)
    (hmono : forall {M1 M2 : Nat} {x : Nat -> Bool}, M1 ≤ M2 -> P M2 x -> P M1 x)
    (hex : forall M : Nat, exists x : Nat -> Bool, D x ∧ P M x) :
    exists xStar : Nat -> Bool, D xStar ∧
      forall (N M : Nat), exists x : Nat -> Bool, D x ∧
        (forall i : Nat, i < N -> x i = xStar i) ∧ P M x := by
  let Good (w : List Bool) : Prop :=
    forall M : Nat, exists x : Nat -> Bool, D x ∧
      (forall i : Nat, i < w.length -> x i = w.getD i false) ∧ P M x
  have hGood_step : forall w : List Bool, Good w -> Good (w ++ [false]) ∨ Good (w ++ [true]) := by
    intro w hw
    refine Classical.byContradiction fun hneither => ?_
    have hnf : ¬ Good (w ++ [false]) := fun h => hneither (Or.inl h)
    have hnt : ¬ Good (w ++ [true]) := fun h => hneither (Or.inr h)
    have ex_f : exists M0 : Nat, ¬ exists x : Nat -> Bool, D x ∧
        (forall i : Nat, i < (w ++ [false]).length -> x i = (w ++ [false]).getD i false) ∧ P M0 x :=
      Classical.byContradiction fun h => hnf (fun M0 => Classical.byContradiction fun hm => h ⟨M0, hm⟩)
    have ex_t : exists M1 : Nat, ¬ exists x : Nat -> Bool, D x ∧
        (forall i : Nat, i < (w ++ [true]).length -> x i = (w ++ [true]).getD i false) ∧ P M1 x :=
      Classical.byContradiction fun h => hnt (fun M1 => Classical.byContradiction fun hm => h ⟨M1, hm⟩)
    obtain ⟨M0, hM0⟩ := ex_f
    obtain ⟨M1, hM1⟩ := ex_t
    obtain ⟨x, hxD, hxw, hxP⟩ := hw (max M0 M1)
    cases hbit : x w.length
    · refine hM0 ⟨x, hxD, fun i hi => ?_, hmono (Nat.le_max_left M0 M1) hxP⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < w.length
      · rw [getD_append_left w false i hlt]; exact hxw i hlt
      · have heq : i = w.length := by omega
        subst heq; rw [getD_append_self]; exact hbit
    · refine hM1 ⟨x, hxD, fun i hi => ?_, hmono (Nat.le_max_right M0 M1) hxP⟩
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < w.length
      · rw [getD_append_left w true i hlt]; exact hxw i hlt
      · have heq : i = w.length := by omega
        subst heq; rw [getD_append_self]; exact hbit
  have hGood_all : forall n : Nat, Good (konigBranch Good n) := by
    intro n; induction n with
    | zero => intro M; obtain ⟨x, hxD, hxP⟩ := hex M; exact ⟨x, hxD, fun _ hi => by simp [konigBranch] at hi, hxP⟩
    | succ n ih =>
        unfold konigBranch; dsimp only
        split
        · rename_i hyes; exact hyes
        · rename_i hno; rcases hGood_step _ ih with h1 | h2; exact False.elim (hno h1); exact h2
  let xStar : Nat -> Bool := fun i => (konigBranch Good (i + 1)).getD i false
  have hxStar_pref : forall (N i : Nat), i < N -> (konigBranch Good N).getD i false = xStar i := by
    intro N i hi; exact konigBranch_prefix Good (by omega) i (by omega)
  have hxStar_D : D xStar := by
    apply hD; intro N
    obtain ⟨x, hxD, hxw, _⟩ := hGood_all N 0
    refine ⟨x, hxD, fun i hi => ?_⟩
    rw [hxw i (by rw [konigBranch_length]; exact hi), hxStar_pref N i hi]
  refine ⟨xStar, hxStar_D, fun N M => ?_⟩
  obtain ⟨x, hxD, hxw, hxP⟩ := hGood_all N M
  refine ⟨x, hxD, fun i hi => ?_, hxP⟩
  rw [hxw i (by rw [konigBranch_length]; exact hi), hxStar_pref N i hi]

/-- Open non-closed domain `NotAllTrue`: sequences with at least one `false` coordinate. -/
def NotAllTrue (x : Nat -> Bool) : Prop := exists n : Nat, x n = false

/-- Bounded search returning the index of the first `false` bit of `x` up to bound `B`. -/
def firstZeroUpTo : (Nat -> Bool) -> Nat -> Nat
  | _, 0 => 0
  | x, n + 1 => if x 0 = false then 0 else 1 + firstZeroUpTo (fun k => x (k + 1)) n

private theorem firstZeroUpTo_indep : forall (B1 B2 : Nat) (x : Nat -> Bool),
    x B1 = false -> x B2 = false -> firstZeroUpTo x B1 = firstZeroUpTo x B2
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, x, h1, _ => by simp [firstZeroUpTo, h1]
  | _ + 1, 0, x, _, h2 => by simp [firstZeroUpTo, h2]
  | b1 + 1, b2 + 1, x, h1, h2 => by
      simp only [firstZeroUpTo]
      by_cases hx0 : x 0 = false
      · simp [hx0]
      · simp [hx0]; exact firstZeroUpTo_indep b1 b2 (fun k => x (k + 1)) h1 h2

private theorem firstZeroUpTo_spec : forall (B : Nat) (x : Nat -> Bool),
    x B = false -> firstZeroUpTo x B ≤ B ∧ x (firstZeroUpTo x B) = false
  | 0, x, h => ⟨Nat.le_refl 0, h⟩
  | b + 1, x, h => by
      simp only [firstZeroUpTo]
      by_cases hx0 : x 0 = false
      · rw [ite_eq_left hx0]; exact ⟨Nat.zero_le _, hx0⟩
      · rw [ite_eq_right hx0]
        obtain ⟨hle, hfz⟩ := firstZeroUpTo_spec b (fun k => x (k + 1)) h
        refine ⟨by omega, ?_⟩
        have e : 1 + firstZeroUpTo (fun k => x (k + 1)) b = firstZeroUpTo (fun k => x (k + 1)) b + 1 := by omega
        rw [e]; exact hfz

private theorem firstZeroUpTo_congr : forall (B : Nat) (x y : Nat -> Bool),
    (forall i : Nat, i ≤ B -> x i = y i) -> firstZeroUpTo x B = firstZeroUpTo y B
  | 0, _, _, _ => rfl
  | b + 1, x, y, h => by
      simp only [firstZeroUpTo, h 0 (by omega)]
      split
      · rfl
      · exact congrArg (1 + ·) (firstZeroUpTo_congr b (fun k => x (k + 1)) (fun k => y (k + 1))
          (fun i hi => h (i + 1) (by omega)))

private theorem firstZeroUpTo_exact : forall (n : Nat),
    firstZeroUpTo (fun i => decide (i < n)) n = n
  | 0 => rfl
  | n + 1 => by
      have h0 : decide (0 < n + 1) ≠ false := by simp
      simp only [firstZeroUpTo, ite_eq_right h0]
      have hsh : (fun k : Nat => decide (k + 1 < n + 1)) = (fun k : Nat => decide (k < n)) := by
        funext k; simp
      rw [hsh, firstZeroUpTo_exact n]; omega

/-- Parity of the least `false` index on `NotAllTrue` (pointwise continuous, not `ULD`). -/
noncomputable def openParityMap (x : Nat -> Bool) (_ : Nat) : Bool :=
  haveI : Decidable (NotAllTrue x) := Classical.propDecidable _
  if h : NotAllTrue x then decide (firstZeroUpTo x (Classical.choose h) % 2 = 1) else false

/-- **Equivalence of `ULD` and `PointwiseCont` on Closed Domains & Open Counterexample (`uld_iff_pointwiseCont_and_open_counterexample`):**
1. For **every** `ClosedDom D` and **every** `f`, `ULD D f ↔ PointwiseCont D f`;
2. On the open non-closed domain `NotAllTrue`, `openParityMap` satisfies `PointwiseCont` but not `ULD`. -/
theorem uld_iff_pointwiseCont_and_open_counterexample :
    (forall (D : (Nat -> Bool) -> Prop) (f : (Nat -> Bool) -> Nat -> Bool),
      ClosedDom D -> (ULD D f ↔ PointwiseCont D f)) ∧
    (¬ ClosedDom NotAllTrue ∧ PointwiseCont NotAllTrue openParityMap ∧ ¬ ULD NotAllTrue openParityMap) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro D f hD; constructor
    · intro huld k x _
      obtain ⟨N, hN⟩ := huld k
      exact ⟨N, fun y hy hxy => hN x y ‹D x› hy hxy⟩
    · intro hpc k
      refine Classical.byContradiction fun hnot => ?_
      let P (M : Nat) (x : Nat -> Bool) : Prop :=
        exists y : Nat -> Bool, D y ∧ (forall i : Nat, i < M -> y i = x i) ∧ f x k ≠ f y k
      have hex : forall M : Nat, exists x : Nat -> Bool, D x ∧ P M x := fun M =>
        Classical.byContradiction fun hm => hnot ⟨M, fun x y hx hy hxy =>
          Classical.byContradiction fun hne => hm ⟨x, hx, y, hy, fun i hi => (hxy i hi).symm, hne⟩⟩
      obtain ⟨xStar, hxS, hcl⟩ := konig_limit_point hD P
        (fun hle ⟨y, hyD, hyM, hne⟩ => ⟨y, hyD, fun i hi => hyM i (by omega), hne⟩) hex
      obtain ⟨N0, hN0⟩ := hpc k xStar hxS
      obtain ⟨x, hxD, hxN, y, hyD, hyN, hne⟩ := hcl N0 N0
      have eq1 : f xStar k = f x k := hN0 x hxD (fun i hi => (hxN i hi).symm)
      have eq2 : f xStar k = f y k := hN0 y hyD (fun i hi => ((hyN i hi).trans (hxN i hi)).symm)
      exact hne (eq1.symm.trans eq2)
  · intro hcl
    have hall : NotAllTrue (fun _ => true) := hcl (fun _ => true) fun N =>
      ⟨fun i => decide (i < N), ⟨N, by simp⟩, fun i hi => by simp [hi]⟩
    obtain ⟨n, hn⟩ := hall; exact Bool.noConfusion hn
  · intro k x hx
    let z := firstZeroUpTo x (Classical.choose hx)
    have hz_spec := firstZeroUpTo_spec (Classical.choose hx) x (Classical.choose_spec hx)
    refine ⟨z + 1, fun y hy hxy => ?_⟩
    have hyz : y z = false := (hxy z (by omega)).symm.trans hz_spec.2
    have eq_x : firstZeroUpTo x (Classical.choose hx) = firstZeroUpTo x z :=
      firstZeroUpTo_indep _ z x (Classical.choose_spec hx) hz_spec.2
    have eq_y : firstZeroUpTo y (Classical.choose hy) = firstZeroUpTo y z :=
      firstZeroUpTo_indep _ z y (Classical.choose_spec hy) hyz
    have eq_xy : firstZeroUpTo x z = firstZeroUpTo y z :=
      firstZeroUpTo_congr z x y (fun i hi => hxy i (by omega))
    unfold openParityMap; simp only [hx, hy, ↓reduceDIte, eq_x, eq_y, eq_xy]
  · intro huld
    obtain ⟨N, hN⟩ := huld 0
    let x1 : Nat -> Bool := fun i => decide (i < N)
    let x2 : Nat -> Bool := fun i => decide (i < N + 1)
    have hx1 : NotAllTrue x1 := ⟨N, by simp [x1]⟩
    have hx2 : NotAllTrue x2 := ⟨N + 1, by simp [x2]⟩
    have heq := hN x1 x2 hx1 hx2 (fun i hi => by simp [x1, x2, hi, show i < N + 1 by omega])
    have v1 : openParityMap x1 0 = decide (N % 2 = 1) := by
      unfold openParityMap; simp only [hx1, ↓reduceDIte]
      rw [firstZeroUpTo_indep _ N x1 (Classical.choose_spec hx1) (by simp [x1]), firstZeroUpTo_exact N]
    have v2 : openParityMap x2 0 = decide ((N + 1) % 2 = 1) := by
      unfold openParityMap; simp only [hx2, ↓reduceDIte]
      rw [firstZeroUpTo_indep _ (N + 1) x2 (Classical.choose_spec hx2) (by simp [x2]), firstZeroUpTo_exact (N + 1)]
    rw [v1, v2] at heq
    have hmod : (N % 2 = 1) ↔ ¬((N + 1) % 2 = 1) := by omega
    cases h : decide (N % 2 = 1) <;> cases h2 : decide ((N + 1) % 2 = 1) <;> simp_all

/-! ### 2. Closedness of `InX` and `KK`, automatic image closedness, and one-way `PointwiseCont` charts -/

/-- **Closedness of `InX` & `KK` and Compactness Homeomorphism Transfer (`closedDom_image_and_inverse_uld_of_pointwiseCont`):**
1. `ClosedDom InX` and `ClosedDom KK` hold unconditionally;
2. For any bijection `(Φ, Φ')` between `ClosedDom D` and `A` where **`PointwiseCont D Φ` holds alone**,
   `ClosedDom A`, `ULD D Φ`, and `ULD A Φ'` all hold automatically. -/
theorem closedDom_image_and_inverse_uld_of_pointwiseCont :
    ClosedDom InX ∧ ClosedDom KK ∧
    (forall (D A : (Nat -> Bool) -> Prop) (Φ Φ' : (Nat -> Bool) -> Nat -> Bool),
      ClosedDom D ->
      (forall x, D x -> A (Φ x)) -> (forall a, A a -> D (Φ' a)) ->
      (forall x, D x -> Φ' (Φ x) = x) -> (forall a, A a -> Φ (Φ' a) = a) ->
      PointwiseCont D Φ ->
      ClosedDom A ∧ ULD D Φ ∧ ULD A Φ') := by
  have hInX : ClosedDom InX := by
    intro x hx s
    obtain ⟨y, hyX, hy_eq⟩ := hx (2 * s + 2)
    rw [zrow_light_cone (2 * s) 1 (fun i _ hi => (hy_eq i (by omega)).symm)]
    exact hyX s
  have hKK : ClosedDom KK := by
    intro x hx; refine ⟨?_, hInX x fun N => ?_⟩
    · obtain ⟨y, ⟨hy0, _⟩, heq⟩ := hx 1; exact (heq 0 (by omega)).symm.trans hy0
    · obtain ⟨y, ⟨_, hyX⟩, heq⟩ := hx N; exact ⟨y, hyX, heq⟩
  refine ⟨hInX, hKK, fun D A Φ Φ' hD hΦ hΦ' hleft hright hpc => ?_⟩
  have huld_Φ : ULD D Φ :=
    (uld_iff_pointwiseCont_and_open_counterexample.1 D Φ hD).mpr hpc
  have hcl_A : ClosedDom A := by
    intro aStar haS
    let P (M : Nat) (x : Nat -> Bool) : Prop := forall j : Nat, j < M -> Φ x j = aStar j
    have hex : forall M : Nat, exists x : Nat -> Bool, D x ∧ P M x := fun M => by
      obtain ⟨b, hbA, hbM⟩ := haS M
      refine ⟨Φ' b, hΦ' b hbA, fun j hj => ?_⟩
      rw [hright b hbA]; exact hbM j hj
    obtain ⟨xStar, hxS, hcl⟩ := konig_limit_point hD P
      (fun hle hP j hj => hP j (by omega)) hex
    have heq_a : Φ xStar = aStar := by
      funext j
      obtain ⟨Nj, hNj⟩ := hpc j xStar hxS
      obtain ⟨x, hxD, hxN, hxP⟩ := hcl Nj (j + 1)
      exact (hNj x hxD (fun i hi => (hxN i hi).symm)).trans (hxP j (by omega))
    rw [← heq_a]; exact hΦ xStar hxS
  have hpc_Φ' : PointwiseCont A Φ' := by
    intro k a0 ha0
    refine Classical.byContradiction fun hnot => ?_
    let P (M : Nat) (x : Nat -> Bool) : Prop :=
      x k = !(Φ' a0 k) ∧ forall j : Nat, j < M -> Φ x j = a0 j
    have hex : forall M : Nat, exists x : Nat -> Bool, D x ∧ P M x := fun M => by
      have hex_a : exists a : Nat -> Bool, A a ∧ (forall j : Nat, j < M -> a0 j = a j) ∧ Φ' a0 k ≠ Φ' a k :=
        Classical.byContradiction fun hm => hnot ⟨M, fun a ha hag =>
          Classical.byContradiction fun hne => hm ⟨a, ha, hag, hne⟩⟩
      obtain ⟨a, haA, hag, hne⟩ := hex_a
      refine ⟨Φ' a, hΦ' a haA, ?_, fun j hj => ?_⟩
      · cases h1 : Φ' a0 k <;> cases h2 : Φ' a k <;> simp_all
      · rw [hright a haA]; exact (hag j hj).symm
    obtain ⟨xStar, hxS, hcl⟩ := konig_limit_point hD P
      (fun hle ⟨hk, hP⟩ => ⟨hk, fun j hj => hP j (by omega)⟩) hex
    obtain ⟨x_k, _, hxk_N, hxk_bit, _⟩ := hcl (k + 1) 0
    have hxS_k : xStar k = !(Φ' a0 k) := (hxk_N k (by omega)).symm.trans hxk_bit
    have heq_a0 : Φ xStar = a0 := by
      funext j
      obtain ⟨Nj, hNj⟩ := hpc j xStar hxS
      obtain ⟨x, hxD, hxN, _, hxP⟩ := hcl Nj (j + 1)
      exact (hNj x hxD (fun i hi => (hxN i hi).symm)).trans (hxP j (by omega))
    have hxS_eq : xStar = Φ' a0 := (hleft xStar hxS).symm.trans (congrArg Φ' heq_a0)
    rw [hxS_eq] at hxS_k
    cases Φ' a0 k <;> simp at hxS_k
  exact ⟨hcl_A, huld_Φ, (uld_iff_pointwiseCont_and_open_counterexample.1 A Φ' hcl_A).mpr hpc_Φ'⟩

/-- **One-Way Pointwise-Continuous Linear Chart Theorem (`linear_chart_of_one_way_pointwiseCont`):**
strengthens `Rule30LinearCharts.linear_chart_is_free_bit_chart` and `free_bit_chart_iso` by requiring
**only** `PointwiseCont KK Φ` (dropping `ULD KK Φ`, `ULD A Φ'`, and any assumption on `Φ'`'s continuity). -/
theorem linear_chart_of_one_way_pointwiseCont
    (A : (Nat -> Bool) -> Prop)
    (hA : forall a b c, A a -> A b -> A c -> A (xr (xr a b) c))
    (Lm : (Nat -> Bool) -> Nat -> Bool)
    (hLm : forall a b c, A a -> A b -> A c -> Lm (xr (xr a b) c) = xr (xr (Lm a) (Lm b)) (Lm c))
    (Φ Φ' : (Nat -> Bool) -> Nat -> Bool)
    (hΦ : forall L, KK L -> A (Φ L)) (hΦ' : forall a, A a -> KK (Φ' a))
    (hΦ'Φ : forall L, KK L -> Φ' (Φ L) = L) (hΦΦ' : forall a, A a -> Φ (Φ' a) = a)
    (hconj : forall L, KK L -> Φ (zrow L 2) = Lm (Φ L))
    (hpc : PointwiseCont KK Φ) :
    ClosedDom A ∧ IsChart A Lm Φ Φ' ∧
    (forall f g h, Φ (Theta (xr (xr f g) h)) = xr (xr (Φ (Theta f)) (Φ (Theta g))) (Φ (Theta h))) ∧
    ULD (fun _ => True) (fun f => Φ (Theta f)) ∧ ULD A (fun a => fb (Φ' a)) := by
  obtain ⟨_, hKK, htrans⟩ := closedDom_image_and_inverse_uld_of_pointwiseCont
  obtain ⟨hclA, huldΦ, huldΦ'⟩ := htrans KK A Φ Φ' hKK hΦ hΦ' hΦ'Φ hΦΦ' hpc
  have hc : IsChart A Lm Φ Φ' := ⟨hA, hLm, hΦ, hΦ', hΦ'Φ, hΦΦ', hconj, huldΦ, huldΦ'⟩
  have hiso := free_bit_chart_iso A Φ Φ' hΦ hΦ' hΦ'Φ hΦΦ' huldΦ huldΦ'
  exact ⟨hclA, hc, linear_chart_is_free_bit_chart A hA Lm hLm Φ Φ' hΦ hΦ' hΦ'Φ hΦΦ' hconj huldΦ huldΦ',
    hiso.2.2.2.1, hiso.2.2.2.2⟩

/-! ### 3. Hedlund's 1969 one-sided 2-shift automorphism theorem & `(KK, zrow · 2)` rigidity -/

private def Win1 (g : (Nat -> Bool) -> Bool) (r : Nat) : Prop :=
  forall u1 u2 : Nat -> Bool, (forall i : Nat, i < r -> u1 i = u2 i) -> g u1 = g u2

private theorem exists_flip_of_not_win1 {g : (Nat -> Bool) -> Bool} {r : Nat}
    (hw : Win1 g (r + 1)) (hnw : ¬ Win1 g r) :
    exists u0 : Nat -> Bool, g (flipAt u0 r) ≠ g u0 := by
  refine Classical.byContradiction fun hall => hnw fun u1 u2 heq => ?_
  by_cases hr : u1 r = u2 r
  · exact hw u1 u2 fun i hi => by by_cases h : i = r; subst h; exact hr; exact heq i (by omega)
  · have hfl : g (flipAt u1 r) = g u1 :=
      Classical.byContradiction fun hne => hall ⟨u1, hne⟩
    rw [← hfl]
    refine hw (flipAt u1 r) u2 fun i hi => ?_
    by_cases h : i = r
    · subst h; rw [flipAt_self]; cases h1 : u1 i <;> cases h2 : u2 i <;> simp_all
    · rw [flipAt_ne h]; exact heq i (by omega)

private theorem least_non_win1 : forall (S : Nat) (g : (Nat -> Bool) -> Bool),
    Win1 g S -> ¬ Win1 g 0 -> exists s : Nat, Win1 g (s + 1) ∧ ¬ Win1 g s
  | 0, _, hw0, hnw0 => False.elim (hnw0 hw0)
  | s + 1, g, hws, hnw0 => by
      by_cases h : Win1 g s
      · exact least_non_win1 s g h hnw0
      · exact ⟨s, hws, h⟩

private theorem shn_one_prep (a : Bool) (u : Nat -> Bool) : shn 1 (prep a u) = u := by
  funext j; show prep a u (1 + j) = u j; rw [Nat.add_comm 1 j]; rfl

private theorem shn_one_apply (x : Nat -> Bool) (j : Nat) : x (j + 1) = shn 1 x j := by
  show x (j + 1) = x (1 + j); exact congrArg x (Nat.add_comm j 1)

/-- **Hedlund's One-Sided 2-Shift Automorphism Theorem (1969) (`hedlund_one_sided_shift_automorphisms`):**
a pair of mutually inverse maps `(Ψ, Ψ')` on `Nat -> Bool` with `PointwiseCont (fun _ => True) Ψ`
commutes with the one-sided shift `shn 1` **if and only if** either `(Ψ, Ψ')` is the identity
or `(Ψ, Ψ')` is global bitwise negation `fun x k => !x k`. -/
theorem hedlund_one_sided_shift_automorphisms (Ψ Ψ' : (Nat -> Bool) -> Nat -> Bool) :
    ((forall x, Ψ' (Ψ x) = x) ∧ (forall y, Ψ (Ψ' y) = y) ∧
     (forall x, Ψ (shn 1 x) = shn 1 (Ψ x)) ∧ PointwiseCont (fun _ => True) Ψ) ↔
    (((forall x, Ψ x = x) ∧ (forall x, Ψ' x = x)) ∨
     ((forall x k, Ψ x k = !x k) ∧ (forall x k, Ψ' x k = !x k))) := by
  constructor
  · rintro ⟨hleft, hright, hsh, hpc⟩
    have hcl_true : ClosedDom (fun _ => True) := fun _ _ => trivial
    obtain ⟨_, _, htrans⟩ := closedDom_image_and_inverse_uld_of_pointwiseCont
    obtain ⟨_, huldΨ, huldΨ'⟩ := htrans (fun _ => True) (fun _ => True) Ψ Ψ' hcl_true
      (fun _ _ => trivial) (fun _ _ => trivial) (fun x _ => hleft x) (fun y _ => hright y) hpc
    have hsh' : forall y, Ψ' (shn 1 y) = shn 1 (Ψ' y) := fun y => by
      have e : Ψ (Ψ' (shn 1 y)) = Ψ (shn 1 (Ψ' y)) := by rw [hright, hsh, hright]
      exact (hleft (Ψ' (shn 1 y))).symm.trans ((congrArg Ψ' e).trans (hleft (shn 1 (Ψ' y))))
    have hsh_n : forall (n : Nat) (x : Nat -> Bool), Ψ (shn n x) = shn n (Ψ x) := by
      intro n; induction n with
      | zero => intro x; rw [shn_zero, shn_zero]
      | succ n ih =>
          intro x
          have es : forall z : Nat -> Bool, shn (n + 1) z = shn 1 (shn n z) := fun z => by
            funext k; show z (n + 1 + k) = z (n + (1 + k)); exact congrArg z (by omega)
          rw [es x, hsh, ih x, ← es (Ψ x)]
    have hsh'_n : forall (n : Nat) (y : Nat -> Bool), Ψ' (shn n y) = shn n (Ψ' y) := by
      intro n; induction n with
      | zero => intro y; rw [shn_zero, shn_zero]
      | succ n ih =>
          intro y
          have es : forall z : Nat -> Bool, shn (n + 1) z = shn 1 (shn n z) := fun z => by
            funext k; show z (n + 1 + k) = z (n + (1 + k)); exact congrArg z (by omega)
          rw [es y, hsh', ih y, ← es (Ψ' y)]
    let g : (Nat -> Bool) -> Bool := fun u => Ψ (prep false u) 0
    let g' : (Nat -> Bool) -> Bool := fun v => Ψ' (prep false v) 0
    have hprepΨ : forall (a : Bool) (u : Nat -> Bool), Ψ (prep a u) = prep (xor a (g u)) (Ψ u) := by
      intro a u; funext k; cases k with
      | zero =>
          cases a
          · simp [prep, g]
          · simp only [prep, Bool.true_xor]
            cases h0 : Ψ (prep true u) 0 == !(g u)
            · exfalso
              have heq0 : Ψ (prep true u) 0 = Ψ (prep false u) 0 := by
                dsimp only [g] at h0
                generalize Ψ (prep true u) 0 = b1 at h0 ⊢
                generalize Ψ (prep false u) 0 = b2 at h0 ⊢
                cases b1 <;> cases b2 <;> simp_all
              have heq_all : Ψ (prep true u) = Ψ (prep false u) := by
                funext m; cases m with
                | zero => exact heq0
                | succ j =>
                    rw [shn_one_apply (Ψ (prep true u)) j, shn_one_apply (Ψ (prep false u)) j, ← hsh, ← hsh, shn_one_prep, shn_one_prep]
              have hpt : prep true u 0 = prep false u 0 :=
                congrFun ((hleft _).symm.trans ((congrArg Ψ' heq_all).trans (hleft _))) 0
              exact Bool.noConfusion hpt
            · exact beq_iff_eq.mp h0
      | succ j =>
          simp only [prep]; rw [shn_one_apply (Ψ (prep a u)) j, ← hsh, shn_one_prep]
    have hprepΨ' : forall (b : Bool) (v : Nat -> Bool), Ψ' (prep b v) = prep (xor b (g' v)) (Ψ' v) := by
      intro b v; funext k; cases k with
      | zero =>
          cases b
          · simp [prep, g']
          · simp only [prep, Bool.true_xor]
            cases h0 : Ψ' (prep true v) 0 == !(g' v)
            · exfalso
              have heq0 : Ψ' (prep true v) 0 = Ψ' (prep false v) 0 := by
                dsimp only [g'] at h0
                generalize Ψ' (prep true v) 0 = b1 at h0 ⊢
                generalize Ψ' (prep false v) 0 = b2 at h0 ⊢
                cases b1 <;> cases b2 <;> simp_all
              have heq_all : Ψ' (prep true v) = Ψ' (prep false v) := by
                funext m; cases m with
                | zero => exact heq0
                | succ j =>
                    rw [shn_one_apply (Ψ' (prep true v)) j, shn_one_apply (Ψ' (prep false v)) j, ← hsh', ← hsh', shn_one_prep, shn_one_prep]
              have hpt : prep true v 0 = prep false v 0 :=
                congrFun ((hright _).symm.trans ((congrArg Ψ heq_all).trans (hright _))) 0
              exact Bool.noConfusion hpt
            · exact beq_iff_eq.mp h0
      | succ j =>
          simp only [prep]; rw [shn_one_apply (Ψ' (prep b v)) j, ← hsh', shn_one_prep]
    have hpsi_at : forall (x : Nat -> Bool) (k : Nat), Ψ x k = xor (x k) (g (shn (k + 1) x)) := by
      intro x k
      have he1 : Ψ x k = Ψ (shn k x) 0 := by rw [hsh_n]; rfl
      have he2 : shn k x = prep (x k) (shn (k + 1) x) := by
        funext m; cases m with
        | zero => show x (k + 0) = x k; exact congrArg x (by omega)
        | succ j => show x (k + (j + 1)) = x (k + 1 + j); exact congrArg x (by omega)
      rw [he1, he2, hprepΨ]; rfl
    have hg_conj : forall u : Nat -> Bool, g u = g' (Ψ u) := by
      intro u
      have e := congrFun (hleft (prep false u)) 0
      rw [hprepΨ, hprepΨ'] at e
      simp only [prep, Bool.false_xor] at e
      generalize g u = b1 at e ⊢
      generalize g' (Ψ u) = b2 at e ⊢
      cases b1 <;> cases b2 <;> simp_all
    obtain ⟨R0, hR0⟩ := huldΨ 0
    obtain ⟨S0, hS0⟩ := huldΨ' 0
    have hwin_g : Win1 g R0 := fun u1 u2 heq => hR0 (prep false u1) (prep false u2) trivial trivial
      fun i hi => by cases i with | zero => rfl | succ j => exact heq j (by omega)
    have hwin_g' : Win1 g' S0 := fun v1 v2 heq => hS0 (prep false v1) (prep false v2) trivial trivial
      fun i hi => by cases i with | zero => rfl | succ j => exact heq j (by omega)
    have hwin0 : Win1 g 0 := by
      refine Classical.byContradiction fun hnw0 => ?_
      have hnw0' : ¬ Win1 g' 0 := fun hw0' => hnw0 fun u1 u2 _ => by
        rw [hg_conj u1, hg_conj u2]; exact hw0' (Ψ u1) (Ψ u2) (fun _ hi => by omega)
      obtain ⟨r, hwr, hnwr⟩ := least_non_win1 R0 g hwin_g hnw0
      obtain ⟨s, hws, hnws⟩ := least_non_win1 S0 g' hwin_g' hnw0'
      obtain ⟨u0, hu0_fl⟩ := exists_flip_of_not_win1 hwr hnwr
      obtain ⟨v0, hv0_fl⟩ := exists_flip_of_not_win1 hws hnws
      obtain ⟨vt, hvt_le, hvt_sh⟩ := splice v0 (Ψ u0) s
      let u := Ψ' vt
      have hΨu : Ψ u = vt := hright vt
      have hsh_u : shn (s + 1) u = u0 := by
        show shn (s + 1) (Ψ' vt) = u0
        rw [← hsh'_n, hvt_sh, hleft]
      let u' := flipAt u (s + 1 + r)
      have hgu_eq : g u' = g u := hwr u' u fun i hi => flipAt_ne (by omega)
      have hΨu'_agree : forall k : Nat, k < s + 1 -> Ψ u' k = flipAt v0 s k := by
        intro k hk
        have hu'_k : u' k = u k := flipAt_ne (by omega)
        by_cases hks : k = s
        · subst hks
          rw [flipAt_self, hpsi_at u' k, hu'_k]
          have hsh_fl : shn (k + 1) u' = flipAt u0 r := by
            funext j; show flipAt u (k + 1 + r) (k + 1 + j) = flipAt u0 r j
            by_cases hjr : j = r
            · subst hjr; rw [flipAt_self, flipAt_self]
              have hu_j : u (k + 1 + j) = u0 j := congrFun hsh_u j
              rw [hu_j]
            · rw [flipAt_ne (by omega), flipAt_ne hjr]; exact congrFun hsh_u j
          rw [hsh_fl]
          have hvk : v0 k = xor (u k) (g u0) := by
            rw [← hvt_le k (Nat.le_refl k), ← hΨu, hpsi_at u k, hsh_u]
          rw [hvk]
          have hfl_not : g (flipAt u0 r) = !(g u0) := by
            generalize g (flipAt u0 r) = b1 at hu0_fl ⊢
            generalize g u0 = b2 at hu0_fl ⊢
            cases b1 <;> cases b2 <;> simp_all
          rw [hfl_not]; cases u k <;> cases g u0 <;> rfl
        · have hklt : k < s := by omega
          rw [flipAt_ne hks, hpsi_at u' k, hu'_k]
          have hg_same : g (shn (k + 1) u') = g (shn (k + 1) u) :=
            hwr _ _ fun j hj => show flipAt u (s + 1 + r) (k + 1 + j) = u (k + 1 + j) from flipAt_ne (by omega)
          rw [hg_same, ← hpsi_at u k, hΨu, hvt_le k (by omega)]
      have hg'_Ψu' : g' (Ψ u') = g' (flipAt v0 s) := hws _ _ hΨu'_agree
      have hg'_Ψu : g' (Ψ u) = g' v0 := hws _ _ fun k hk => by rw [hΨu, hvt_le k (by omega)]
      have hchain : g' (flipAt v0 s) = g' v0 := by
        rw [← hg'_Ψu', ← hg_conj u', hgu_eq, hg_conj u, hg'_Ψu]
      exact hv0_fl hchain
    let c := g (fun _ => false)
    have hg_const : forall u, g u = c := fun u => hwin0 u (fun _ => false) (fun _ hi => by omega)
    cases hc : c
    · left; refine ⟨fun x => funext fun k => ?_, fun y => funext fun k => ?_⟩
      · rw [hpsi_at x k, hg_const, hc, Bool.xor_false]
      · have hx : Ψ y = y := funext fun m => by rw [hpsi_at y m, hg_const, hc, Bool.xor_false]
        exact congrFun ((congrArg Ψ' hx).symm.trans (hleft y)) k
    · right; refine ⟨fun x k => ?_, fun y k => ?_⟩
      · rw [hpsi_at x k, hg_const, hc, Bool.xor_true]
      · have hy2 : Ψ (fun m => !y m) = y := funext fun m => by
          rw [hpsi_at _ m, hg_const, hc, Bool.xor_true, Bool.not_not]
        exact congrFun ((congrArg Ψ' hy2).symm.trans (hleft _)) k
  · rintro (⟨hid, hid'⟩ | ⟨hfl, hfl'⟩)
    · refine ⟨fun x => by rw [hid, hid'], fun y => by rw [hid', hid], fun x => by rw [hid, hid], ?_⟩
      intro k x _; exact ⟨k + 1, fun y _ hxy => by rw [hid, hid]; exact hxy k (by omega)⟩
    · refine ⟨fun x => funext fun k => by rw [hfl', hfl, Bool.not_not],
             fun y => funext fun k => by rw [hfl, hfl', Bool.not_not],
             fun x => funext fun k => by simp only [shn]; rw [hfl, hfl]; rfl, ?_⟩
      intro k x _; exact ⟨k + 1, fun y _ hxy => by rw [hfl, hfl, hxy k (by omega)]⟩

/-- **Complete Automorphism Group of `(KK, zrow · 2)` (`kk_two_step_automorphism_group_order_two`):**
1. A pair `(Φ, Φ')` restricts to a `PointwiseCont` self-bijection of `KK` commuting with `zrow · 2`
   **if and only if** on `KK` either `Φ L = L` (with `Φ' L = L`) or `Φ L = Theta (fun s => !fb L s)`
   (with `Φ' L = Theta (fun s => !fb L s)`);
2. The two automorphisms are distinct on `KK` (`Theta (fun _ => false) != Theta (fun _ => true)`). -/
theorem kk_two_step_automorphism_group_order_two (Φ Φ' : (Nat -> Bool) -> Nat -> Bool) :
    (((forall L, KK L -> KK (Φ L)) ∧ (forall L, KK L -> KK (Φ' L)) ∧
      (forall L, KK L -> Φ' (Φ L) = L) ∧ (forall L, KK L -> Φ (Φ' L) = L) ∧
      (forall L, KK L -> Φ (zrow L 2) = zrow (Φ L) 2) ∧ PointwiseCont KK Φ) ↔
     (((forall L, KK L -> Φ L = L) ∧ (forall L, KK L -> Φ' L = L)) ∨
      ((forall L, KK L -> Φ L = Theta (fun s => !(fb L s))) ∧
       (forall L, KK L -> Φ' L = Theta (fun s => !(fb L s)))))) ∧
    Theta (fun _ => false) ≠ Theta (fun _ => true) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨hΦ, hΦ', hleft, hright, hconj, hpc⟩
    obtain ⟨_, hKK, htrans⟩ := closedDom_image_and_inverse_uld_of_pointwiseCont
    obtain ⟨_, huldΦ, _⟩ := htrans KK KK Φ Φ' hKK hΦ hΦ' hleft hright hpc
    let Ψ : (Nat -> Bool) -> Nat -> Bool := fun f => fb (Φ (Theta f))
    let Ψ' : (Nat -> Bool) -> Nat -> Bool := fun f => fb (Φ' (Theta f))
    have hΨ_left : forall f, Ψ' (Ψ f) = f := fun f => by
      dsimp only [Ψ, Ψ']; rw [Theta_fb (hΦ _ (kk_Theta f)), hleft _ (kk_Theta f), fb_Theta]
    have hΨ_right : forall f, Ψ (Ψ' f) = f := fun f => by
      dsimp only [Ψ, Ψ']; rw [Theta_fb (hΦ' _ (kk_Theta f)), hright _ (kk_Theta f), fb_Theta]
    have hΨ_sh : forall f, Ψ (shn 1 f) = shn 1 (Ψ f) := fun f => by
      dsimp only [Ψ]
      have hsh1 : shn 1 f = (fun s => f (s + 1)) := funext fun s => congrArg f (Nat.add_comm 1 s)
      have hTh : Theta (fun s => f (s + 1)) = zrow (Theta f) 2 := by
        rw [← Theta_fb (kk_two_step (kk_Theta f)), fb_shift, fb_Theta]
      rw [hsh1, hTh, hconj _ (kk_Theta f), fb_shift]
      funext s; exact shn_one_apply (fb (Φ (Theta f))) s
    have huld_Ψ : ULD (fun _ => True) Ψ :=
      uld_comp (uld_comp uld_Theta huldΦ (fun f _ => kk_Theta f)) uld_fb (fun _ _ => trivial)
    have hpc_Ψ : PointwiseCont (fun _ => True) Ψ :=
      (uld_iff_pointwiseCont_and_open_counterexample.1 _ Ψ (fun _ _ => trivial)).mp huld_Ψ
    rcases (hedlund_one_sided_shift_automorphisms Ψ Ψ').mp ⟨hΨ_left, hΨ_right, hΨ_sh, hpc_Ψ⟩ with
      ⟨hid, hid'⟩ | ⟨hfl, hfl'⟩
    · left; refine ⟨fun L hL => ?_, fun L hL => ?_⟩
      · have e := hid (fb L); dsimp only [Ψ] at e; rw [Theta_fb hL] at e
        exact (Theta_fb (hΦ L hL)).symm.trans ((congrArg Theta e).trans (Theta_fb hL))
      · have e := hid' (fb L); dsimp only [Ψ'] at e; rw [Theta_fb hL] at e
        exact (Theta_fb (hΦ' L hL)).symm.trans ((congrArg Theta e).trans (Theta_fb hL))
    · right; refine ⟨fun L hL => ?_, fun L hL => ?_⟩
      · have e : Ψ (fb L) = (fun s => !(fb L s)) := funext (hfl (fb L))
        dsimp only [Ψ] at e; rw [Theta_fb hL] at e
        exact (Theta_fb (hΦ L hL)).symm.trans (congrArg Theta e)
      · have e : Ψ' (fb L) = (fun s => !(fb L s)) := funext (hfl' (fb L))
        dsimp only [Ψ'] at e; rw [Theta_fb hL] at e
        exact (Theta_fb (hΦ' L hL)).symm.trans (congrArg Theta e)
  · rintro (⟨hid, hid'⟩ | ⟨hfl, hfl'⟩)
    · refine ⟨fun L hL => by rw [hid L hL]; exact hL, fun L hL => by rw [hid' L hL]; exact hL,
             fun L hL => by rw [hid L hL, hid' L hL], fun L hL => by rw [hid' L hL, hid L hL],
             fun L hL => by rw [hid _ (kk_two_step hL), hid L hL], ?_⟩
      intro k L hL; exact ⟨k + 1, fun M hM hLM => by rw [hid L hL, hid M hM]; exact hLM k (by omega)⟩
    · let invMap : (Nat -> Bool) -> Nat -> Bool := fun L => Theta (fun s => !(fb L s))
      have hinv_kk : forall L, KK (invMap L) := fun L => kk_Theta _
      have hinv_idem : forall L, KK L -> invMap (invMap L) = L := fun L hL => by
        dsimp only [invMap]; rw [fb_Theta]
        have hnn : (fun s => !!(fb L s)) = fb L := funext fun s => Bool.not_not (fb L s)
        rw [hnn, Theta_fb hL]
      have hinv_conj : forall L, KK L -> invMap (zrow L 2) = zrow (invMap L) 2 := fun L _ => by
        dsimp only [invMap]; rw [fb_shift]
        rw [← Theta_fb (kk_two_step (kk_Theta (fun s => !(fb L s)))), fb_shift, fb_Theta]
      have huld_not : ULD (fun _ => True) (fun f : Nat -> Bool => fun s => !(f s)) :=
        fun s => ⟨s + 1, fun x y _ _ h => congrArg Bool.not (h s (by omega))⟩
      have huld_inv : ULD (fun _ => True) invMap :=
        uld_comp (uld_comp uld_fb huld_not (fun _ _ => trivial)) uld_Theta (fun _ _ => trivial)
      obtain ⟨_, hKK, _⟩ := closedDom_image_and_inverse_uld_of_pointwiseCont
      have hpc_inv : PointwiseCont KK invMap :=
        (uld_iff_pointwiseCont_and_open_counterexample.1 KK invMap hKK).mp (uld_mono (fun _ _ => trivial) huld_inv)
      refine ⟨fun L hL => by rw [hfl L hL]; exact hinv_kk L,
             fun L hL => by rw [hfl' L hL]; exact hinv_kk L,
             fun L hL => by rw [hfl L hL, hfl' _ (hinv_kk L)]; exact hinv_idem L hL,
             fun L hL => by rw [hfl' L hL, hfl _ (hinv_kk L)]; exact hinv_idem L hL,
             fun L hL => by rw [hfl _ (kk_two_step hL), hfl L hL]; exact hinv_conj L hL,
             fun k L hL => ?_⟩
      obtain ⟨N, hN⟩ := hpc_inv k L hL
      exact ⟨N, fun M hM hLM => by rw [hfl L hL, hfl M hM]; exact hN M hM hLM⟩
  · intro heq
    have e := congrFun (congrArg fb heq) 0
    rw [fb_Theta, fb_Theta] at e
    exact Bool.noConfusion e

end Ruliology.CellularAutomata.Rule30TopologicalConjugacy
