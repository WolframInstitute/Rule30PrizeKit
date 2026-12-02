module

public import Ruliology.CellularAutomata.Rule30TopCoefficient
public import Ruliology.CellularAutomata.Rule30LinearComplexity

/-!
# Exact algebraic degree `2n - 1`, universal `2n` query bounds, and signed-Fourier evasiveness

Closes the maximal-degree question left open in `Rule30TopCoefficient` across all 16
left-permutive elementary rules (`subleading_degree_row_parity_false`,
`leftPerm_subcube_vanish_of_ge_two_mul`), classifies the exact ANF degree of `evol · n 0`
for every `n : Nat` (`rule30_exact_anf_degree_all_n`), establishes universal all-`n`
`2 * n <= T.depth <= 2 * n + 1` decision-tree bounds (`evol_dtree_universal_two_mul_bounds`),
and proves the integer signed-Fourier evasiveness bound (`dtree_signed_fourier_evasiveness_criterion`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AlgebraicDegree
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30WedgeParity
open Ruliology.CellularAutomata.Rule30TopCoefficient
open Ruliology.CellularAutomata.Rule30LinearComplexity
/-! ### 1. Vanishing of the `2n`-variable subleading monomial for all 16 left-permutive rules -/

private def Gq (p : Coef) (m : Nat) (q bd : Nat -> Bool) : Bool :=
  bd (m + 2) && (Y p bd q (2 * m + 4) 0 == false)

private theorem Gq_congr (p : Coef) (m : Nat) (q bd bd2 : Nat -> Bool)
    (h : forall i : Nat, i ≤ m + 2 -> bd i = bd2 i) :
    Gq p m q bd = Gq p m q bd2 := by
  unfold Gq
  rw [h (m + 2) (Nat.le_refl _),
      Y_bd_congr p q bd bd2 (2 * m + 4) 0 (fun i hi => h i (by omega))]

private theorem Gq_phi (p : Coef) (m : Nat) (q w : Nat -> Bool) (c : Bool) :
    Gq p m q (phi p q (cons c w)) =
      (phi p q (cons c w) (m + 2) && (Y p q w (2 * m + 3) 0 == false)) := by
  have h4 : Y p (phi p q (cons c w)) q (2 * m + 4) 0 = Y p q w (2 * m + 3) 0 :=
    Y_phi_shift p q (cons c w) (2 * m + 3) 0
  unfold Gq; rw [h4]

private theorem odd_diag_psum_false (p : Coef) (m : Nat) (q : Nat -> Bool) :
    psum 0 (m + 2) (fun w => Y p q w (2 * m + 3) 0 == false) = false := by
  have hstep : psum 0 ((m + 1) + 1) (fun w => Y p q w (2 * m + 3) 0 == false) =
      xor (psum 0 (m + 1) (fun w => Y p q (upd w (m + 1) false) (2 * m + 3) 0 == false))
          (psum 0 (m + 1) (fun w => Y p q (upd w (m + 1) true) (2 * m + 3) 0 == false)) := by
    rw [psum_succ]; simp only [Nat.zero_add]
  rw [show m + 2 = (m + 1) + 1 from rfl, hstep, ← psum_xor 0 (m + 1)]
  have hflip : forall w : Nat -> Bool,
      xor (Y p q (upd w (m + 1) false) (2 * m + 3) 0 == false)
          (Y p q (upd w (m + 1) true) (2 * m + 3) 0 == false) = true := by
    intro w
    have hdep := (Y_dep p q (m + 1) 0).2.2 (upd w (m + 1) false) (upd w (m + 1) true)
      (fun j _ hj => by
        have hne : j ≠ m + 1 := by omega
        rw [upd_other w hne false, upd_other w hne true])
    simp only [Nat.zero_add, upd_same] at hdep
    have idx : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
    rw [idx] at hdep
    generalize Y p q (upd w (m + 1) false) (2 * m + 3) 0 = a at *
    generalize Y p q (upd w (m + 1) true) (2 * m + 3) 0 = b at *
    revert hdep; cases a <;> cases b <;> simp
  rw [show (fun w => xor (Y p q (upd w (m + 1) false) (2 * m + 3) 0 == false)
        (Y p q (upd w (m + 1) true) (2 * m + 3) 0 == false)) = (fun _ => true) from funext hflip]
  exact psum_const 0 m true

private theorem sum_bd_Gq_false (p : Coef) (m : Nat) (q : Nat -> Bool) :
    psum 0 (m + 3) (fun bd => Gq p m q bd) = false := by
  have A := psum_tri (hfun p q) (hfun_dep p q) (m + 3) (fun bd => Gq p m q bd)
  have A2 : psum 0 (m + 3) (fun bd => Gq p m q bd) =
      psum 0 (m + 3) (fun u => Gq p m q (phi p q u)) := by
    rw [← A]; congr 1; funext u
    exact Gq_congr p m q _ _ (fun i hi => by
      have hlt : i < m + 3 := by omega
      simp only [hlt, ↓reduceIte, phi_eq_tri])
  rw [A2, psum_first (m + 2)]; simp only [Gq_phi]; rw [← psum_xor 0 (m + 2)]
  have hpair : (fun w => xor (phi p q (cons false w) (m + 2) && (Y p q w (2 * m + 3) 0 == false))
        (phi p q (cons true w) (m + 2) && (Y p q w (2 * m + 3) 0 == false))) =
      (fun w => Pq p q (m + 2) && (Y p q w (2 * m + 3) 0 == false)) := by
    funext w; have hf := phi_flip p q (cons false w) (m + 2)
    rw [cons_upd w true, cons_upd w false] at hf; rw [hf]
    generalize phi p q (cons false w) (m + 2) = a
    generalize Pq p q (m + 2) = d
    generalize (Y p q w (2 * m + 3) 0 == false) = b
    cases a <;> cases d <;> cases b <;> rfl
  rw [hpair, psum_and_left 0 (Pq p q (m + 2)) (m + 2), odd_diag_psum_false p m q, Bool.and_false]

/-- **Universal Vanishing of the `2n`-Variable Subleading Row Parity (`subleading_degree_row_parity_false`):**
for **every** left-permutive elementary rule `p : Coef` and **every** `m : Nat` (`n = m + 2`),
the parity of assignments on `[-n, n]` with `x(0, -n) = false` and `evolveC p n x 0 = true` vanishes. -/
theorem subleading_degree_row_parity_false (p : Coef) (m : Nat) :
    psum 0 (2 * m + 5) (fun c => (c (2 * m + 4) == false) &&
      evolveC p (m + 2) (rowW (m + 2) c) 0) = false := by
  let h : Nat -> (Nat -> Bool) -> Bool := fun i z => xor (Y p (bdz z) (qz z) i 0) (z i)
  have hdep : forall i z z2, (forall j, j < i -> z j = z2 j) -> h i z = h i z2 := by
    intro i z z2 hz; have e : 2 * 0 + i = i := by omega
    have hv := (Y_zdep p i 0).2 z z2 (fun j hj => hz j (by omega)); rw [e] at hv; exact hv
  have A := psum_tri h hdep (2 * m + 5)
    (fun c => (c (2 * m + 4) == false) && evolveC p (m + 2) (rowW (m + 2) c) 0)
  rw [← A]
  have Tval : forall (z : Nat -> Bool) (i : Nat), i < 2 * m + 5 ->
      (if i < 2 * m + 5 then xor (z i) (h i z) else z i) = Y p (bdz z) (qz z) i 0 := by
    intro z i hi; simp only [hi, ↓reduceIte, h]
    generalize z i = a; generalize Y p (bdz z) (qz z) i 0 = b; cases a <;> cases b <;> rfl
  have pw : forall z : Nat -> Bool,
      ((fun c => (c (2 * m + 4) == false) && evolveC p (m + 2) (rowW (m + 2) c) 0)
        (fun i => if i < 2 * m + 5 then xor (z i) (h i z) else z i)) = Gq p m (qz z) (bdz z) := by
    intro z
    have row : rowW (m + 2) (fun i => if i < 2 * m + 5 then xor (z i) (h i z) else z i) =
        rowOfG p (m + 2) (bdz z) (qz z) := by
      funext i; unfold rowW rowOfG
      by_cases hw : -((m + 2 : Nat) : Int) ≤ i ∧ i ≤ ((m + 2 : Nat) : Int)
      · simp only [hw, and_self, ↓reduceIte]; rw [Tval z _ (by omega)]
        unfold rowW; simp only [hw, and_self, ↓reduceIte]
      · simp only [hw, ↓reduceIte]; unfold rowW; simp only [hw, ↓reduceIte]
    have top : evolveC p (m + 2) (rowOfG p (m + 2) (bdz z) (qz z)) 0 = bdz z (m + 2) := by
      have hv := evolve_rowOfG p (m + 2) (bdz z) (qz z) (m + 2) 0 (by omega)
      have e0 : ((m + 2 : Nat) : Int) - ((0 : Nat) : Int) - ((m + 2 : Nat) : Int) = 0 := by omega
      rw [e0] at hv; rw [hv]; rfl
    dsimp only; rw [Tval z (2 * m + 4) (by omega), row, top]; unfold Gq
    generalize bdz z (m + 2) = a; generalize Y p (bdz z) (qz z) (2 * m + 4) 0 = c
    cases a <;> cases c <;> rfl
  rw [show (fun z => (fun c => (c (2 * m + 4) == false) && evolveC p (m + 2) (rowW (m + 2) c) 0)
        (fun i => if i < 2 * m + 5 then xor (z i) (h i z) else z i)) =
        (fun z => Gq p m (qz z) (bdz z)) from funext pw]
  have hlen : 2 * m + 5 = 2 * (m + 2) + 1 := by omega
  rw [hlen, psum_interleave (fun bd q => Gq p m q bd) (m + 2)]
  simp only [sum_bd_Gq_false p m]; exact psum_const 0 (m + 1) false

/-! ### 2. `subcubeXorSum` permutation invariance and maximal ANF degree `2n - 1` closure -/

/-- Right-to-left cone coordinates `[n - (K - 1), ..., n]` matching `psum 0 K` variable order. -/
def coneVarsDesc (n : Int) : Nat -> List Int
  | 0 => []
  | K + 1 => (n - (K : Int)) :: coneVarsDesc n K

private theorem coneVarsDesc_length (n : Int) : forall K : Nat, (coneVarsDesc n K).length = K
  | 0 => rfl
  | K + 1 => by simp [coneVarsDesc, coneVarsDesc_length n K]

private theorem mem_coneVarsDesc (n : Int) : forall (K : Nat) (x : Int),
    x ∈ coneVarsDesc n K ↔ exists j : Nat, j < K ∧ x = n - (j : Int)
  | 0, x => by simp [coneVarsDesc]
  | K + 1, x => by
      simp only [coneVarsDesc, List.mem_cons, mem_coneVarsDesc n K]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩); exact ⟨K, by omega, rfl⟩; exact ⟨j, by omega, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases hjk : j = K
        · subst hjk; exact Or.inl rfl
        · exact Or.inr ⟨j, by omega, rfl⟩

private theorem coneVarsDesc_distinct (n : Int) : forall K : Nat, DistinctList (coneVarsDesc n K)
  | 0 => .nil
  | K + 1 => .cons (by rw [mem_coneVarsDesc]; rintro ⟨j, hj, heq⟩; omega) (coneVarsDesc_distinct n K)

private theorem psum_congr_low : forall (k : Nat) (F1 F2 : (Nat -> Bool) -> Bool),
    (forall q : Nat -> Bool, (forall i : Nat, k ≤ i -> q i = false) -> F1 q = F2 q) ->
    psum 0 k F1 = psum 0 k F2
  | 0, F1, F2, h => h (fun _ => false) (fun _ _ => rfl)
  | k + 1, F1, F2, h => by
      rw [psum_succ, psum_succ]; simp only [Nat.zero_add]
      rw [psum_congr_low k _ _ (fun q hq => h _ (fun i hi => by
            rw [upd_other q (by omega) false]; exact hq i (by omega))),
          psum_congr_low k _ _ (fun q hq => h _ (fun i hi => by
            rw [upd_other q (by omega) true]; exact hq i (by omega)))]

private theorem psum_guard_top (N : Nat) (G : (Nat -> Bool) -> Bool) :
    psum 0 (N + 1) (fun c => (c N == false) && G c) = psum 0 N G := by
  rw [psum_succ]; simp only [Nat.zero_add, upd_same]
  have htf : (true == false) = false := rfl
  have hff : (false == false) = true := rfl
  simp only [htf, hff, Bool.true_and]
  have hfalse : psum 0 N (fun q => false && G (upd q N true)) = false := by
    simp only [Bool.false_and]; cases N with | zero => rfl | succ r => exact psum_const 0 r false
  rw [hfalse, Bool.xor_false]
  refine psum_congr_low N _ G (fun q hq => ?_)
  have heq : upd q N false = q := by
    funext i; by_cases hi : i = N
    · subst hi; rw [upd_same, hq i (Nat.le_refl _)]
    · exact upd_other q hi false
  rw [heq]

private theorem evolveC_cone_congr (p : Coef) : forall (t : Nat) (x y : Int -> Bool) (i : Int),
    (forall q : Int, i - (t : Int) ≤ q -> q ≤ i + (t : Int) -> x q = y q) ->
    evolveC p t x i = evolveC p t y i
  | 0, x, y, i, h => h i (by omega) (by omega)
  | t + 1, x, y, i, h => by
      show xor (evolveC p t x (i - 1)) (p.g (evolveC p t x i) (evolveC p t x (i + 1))) =
           xor (evolveC p t y (i - 1)) (p.g (evolveC p t y i) (evolveC p t y (i + 1)))
      rw [evolveC_cone_congr p t x y (i - 1) (fun q h1 h2 => h q (by omega) (by omega)),
          evolveC_cone_congr p t x y i (fun q h1 h2 => h q (by omega) (by omega)),
          evolveC_cone_congr p t x y (i + 1) (fun q h1 h2 => h q (by omega) (by omega))]

private theorem subcube_coneVarsDesc_eq_psum (p : Coef) (n : Nat) (K : Nat) (_hK : K ≤ 2 * n + 1) :
    subcubeXorSum (fun _ => false) (coneVarsDesc (n : Int) K) (fun x => evolveC p n x 0) =
      psum 0 K (fun c => evolveC p n (rowW n c) 0) := by
  suffices hgen : forall (k : Nat), k ≤ K -> forall (x0 : Int -> Bool) (c0 : Nat -> Bool),
      (forall i : Int, -(n : Int) ≤ i -> i ≤ (n : Int) ->
        k ≤ ((n : Int) - i).toNat -> x0 i = c0 ((n : Int) - i).toNat) ->
      subcubeXorSum x0 (coneVarsDesc (n : Int) k) (fun x => evolveC p n x 0) =
        psum 0 k (fun q => evolveC p n (rowW n (fun j => if j < k then q j else c0 j)) 0) by
    rw [hgen K (Nat.le_refl K) (fun _ => false) (fun _ => false) (fun _ _ _ _ => rfl)]
    refine psum_congr_low K _ _ (fun q hq => ?_)
    have hf : (fun j => if j < K then q j else false) = q := by
      funext j; by_cases hj : j < K; simp [hj]; simp [hj, hq j (by omega)]
    rw [hf]
  intro k; induction k with
  | zero =>
      intro _ x0 c0 hxc; simp only [coneVarsDesc, subcubeXorSum, psum]
      refine evolveC_cone_congr p n x0 _ 0 (fun i h1 h2 => ?_)
      have hw : -(n : Int) ≤ i ∧ i ≤ (n : Int) := ⟨by omega, by omega⟩
      unfold rowW; simp only [hw, and_self, ↓reduceIte, Nat.not_lt_zero]
      exact hxc i hw.1 hw.2 (Nat.zero_le _)
  | succ k ih =>
      intro hkK x0 c0 hxc; simp only [coneVarsDesc, subcubeXorSum]; rw [psum_succ]; simp only [Nat.zero_add]
      have step_b : forall b : Bool,
          subcubeXorSum (setCell x0 ((n : Int) - (k : Int)) b) (coneVarsDesc (n : Int) k)
            (fun x => evolveC p n x 0) =
          psum 0 k (fun q => evolveC p n (rowW n (fun j => if j < k + 1 then upd q k b j else c0 j)) 0) := by
        intro b
        rw [ih (by omega) (setCell x0 ((n : Int) - (k : Int)) b) (upd c0 k b) (fun i h1 h2 hki => by
          by_cases hik : i = (n : Int) - (k : Int)
          · subst hik; have htn : ((n : Int) - ((n : Int) - (k : Int))).toNat = k := by omega
            simp [setCell, htn, upd]
          · have hne_j : ((n : Int) - i).toNat ≠ k := by omega
            simp [setCell, hik, upd_other c0 hne_j b, hxc i h1 h2 (by omega)])]
        congr 1; funext q; congr 2; funext j
        by_cases hjk : j < k
        · have h1 : j < k + 1 := by omega
          have hne : j ≠ k := by omega
          simp [hjk, h1, upd_other q hne b]
        · by_cases heq : j = k
          · subst heq; simp [upd]
          · have hnl : ¬ j < k + 1 := by omega
            simp [hjk, hnl, upd_other c0 heq b]
      rw [step_b false, step_b true]

private theorem setCell_comm_ne (x : Int -> Bool) {a b : Int} (hne : a ≠ b) (va vb : Bool) :
    setCell (setCell x a va) b vb = setCell (setCell x b vb) a va := by
  funext q; unfold setCell
  by_cases hqb : q = b
  · simp [hqb, Ne.symm hne]
  · by_cases hqa : q = a
    · simp [hqa, hne]
    · simp [hqb, hqa]

private theorem subcubeXorSum_swap_head {a b : Int} (hne : a ≠ b) (rest : List Int)
    (base : Int -> Bool) (f : (Int -> Bool) -> Bool) :
    subcubeXorSum base (a :: b :: rest) f = subcubeXorSum base (b :: a :: rest) f := by
  simp only [subcubeXorSum, setCell_comm_ne base hne]
  generalize subcubeXorSum (setCell (setCell base b false) a false) rest f = r00
  generalize subcubeXorSum (setCell (setCell base b true) a false) rest f = r10
  generalize subcubeXorSum (setCell (setCell base b false) a true) rest f = r01
  generalize subcubeXorSum (setCell (setCell base b true) a true) rest f = r11
  cases r00 <;> cases r10 <;> cases r01 <;> cases r11 <;> rfl

private theorem subcubeXorSum_pull (a : Int) :
    forall (vars : List Int), DistinctList vars -> a ∈ vars ->
      exists rest : List Int,
        DistinctList rest ∧ a ∉ rest ∧ rest.length + 1 = vars.length ∧
        (forall z : Int, z ∈ vars ↔ z = a ∨ z ∈ rest) ∧
        (forall (base : Int -> Bool) (f : (Int -> Bool) -> Bool),
          subcubeXorSum base vars f = subcubeXorSum base (a :: rest) f)
  | [], _, hm => nomatch hm
  | x :: xs, .cons hx hxs, hm => by
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact ⟨xs, hxs, hx, rfl, fun z => List.mem_cons, fun _ _ => rfl⟩
      · obtain ⟨r0, hr0d, har0, hlen, hiff, heval⟩ := subcubeXorSum_pull a xs hxs hmem
        have hxa : x ≠ a := fun h => hx (h ▸ hmem)
        refine ⟨x :: r0, .cons (fun hxr0 => hx ((hiff x).mpr (Or.inr hxr0))) hr0d,
          fun hax => ?_, by simp [hlen], fun z => ?_, fun base f => ?_⟩
        · rcases List.mem_cons.mp hax with h1 | h2; exact hxa h1.symm; exact har0 h2
        · simp only [List.mem_cons, hiff]; constructor
          · rintro (rfl | rfl | hz); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hz)
          · rintro (rfl | rfl | hz); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hz)
        · simp only [subcubeXorSum, heval (setCell base x false) f, heval (setCell base x true) f]
          exact subcubeXorSum_swap_head hxa r0 base f

private theorem subcubeXorSum_perm : forall (v1 v2 : List Int),
    DistinctList v1 -> DistinctList v2 -> (forall z : Int, z ∈ v1 ↔ z ∈ v2) ->
    forall (base : Int -> Bool) (f : (Int -> Bool) -> Bool),
      subcubeXorSum base v1 f = subcubeXorSum base v2 f
  | [], [], _, _, _, _, _ => rfl
  | [], b :: _, _, _, hiff, _, _ => nomatch (hiff b).mpr (.head _)
  | a :: vs1, v2, .cons ha1 hvs1, hd2, hiff, base, f => by
      obtain ⟨r2, hr2d, har2, _, hr2iff, hr2ev⟩ := subcubeXorSum_pull a v2 hd2 ((hiff a).mp (.head _))
      rw [hr2ev base f]; simp only [subcubeXorSum]
      have hsub : forall z : Int, z ∈ vs1 ↔ z ∈ r2 := fun z => ⟨fun hz => by
        rcases (hr2iff z).mp ((hiff z).mp (List.mem_cons_of_mem a hz)) with rfl | hzr
        · exact False.elim (ha1 hz)
        · exact hzr, fun hzr => by
        rcases List.mem_cons.mp ((hiff z).mpr ((hr2iff z).mpr (Or.inr hzr))) with rfl | hzv
        · exact False.elim (har2 hzr)
        · exact hzv⟩
      rw [subcubeXorSum_perm vs1 r2 hvs1 hr2d hsub (setCell base a false) f,
          subcubeXorSum_perm vs1 r2 hvs1 hr2d hsub (setCell base a true) f]

private theorem subcubeXorSum_not : forall (vs : List Int), vs ≠ [] ->
    forall (base : Int -> Bool) (f : (Int -> Bool) -> Bool),
      subcubeXorSum base vs (fun x => !f x) = subcubeXorSum base vs f
  | [], hne, _, _ => False.elim (hne rfl)
  | v :: ws, _, base, f => by
      rcases ws with _ | ⟨w, ws0⟩
      · simp only [subcubeXorSum]; cases f (setCell base v false) <;> cases f (setCell base v true) <;> rfl
      · change (subcubeXorSum (setCell base v false) (w :: ws0) (fun x => !f x) ^^
                subcubeXorSum (setCell base v true) (w :: ws0) (fun x => !f x)) =
               (subcubeXorSum (setCell base v false) (w :: ws0) f ^^
                subcubeXorSum (setCell base v true) (w :: ws0) f)
        rw [subcubeXorSum_not (w :: ws0) (by simp) (setCell base v false) f,
            subcubeXorSum_not (w :: ws0) (by simp) (setCell base v true) f]

private theorem evolveC_left_corner_flip (p : Coef) : forall (n : Nat) (x : Int -> Bool) (i : Int),
    evolveC p n (setCell x (i - (n : Int)) (!x (i - (n : Int)))) i = !evolveC p n x i
  | 0, x, i => by
      have e : i - ((0 : Nat) : Int) = i := by omega
      rw [e]; simp [evolveC, setCell]
  | n + 1, x, i => by
      let c := i - ((n + 1 : Nat) : Int)
      have hc1 : (i - 1) - (n : Int) = c := by omega
      have hL : evolveC p n (setCell x c (!x c)) (i - 1) = !evolveC p n x (i - 1) := by
        simpa [hc1] using evolveC_left_corner_flip p n x (i - 1)
      have hM := evolveC_cone_congr p n (setCell x c (!x c)) x i (fun q h1 _ => by
        have hne : q ≠ c := by omega
        simp [setCell, hne])
      have hR := evolveC_cone_congr p n (setCell x c (!x c)) x (i + 1) (fun q h1 _ => by
        have hne : q ≠ c := by omega
        simp [setCell, hne])
      show xor (evolveC p n (setCell x c (!x c)) (i - 1))
             (p.g (evolveC p n (setCell x c (!x c)) i) (evolveC p n (setCell x c (!x c)) (i + 1))) =
           !xor (evolveC p n x (i - 1)) (p.g (evolveC p n x i) (evolveC p n x (i + 1)))
      rw [hL, hM, hR]
      cases evolveC p n x (i - 1) <;> cases p.g (evolveC p n x i) (evolveC p n x (i + 1)) <;> rfl

private theorem pigeonhole_subset_len : forall (u v : List Int),
    DistinctList u -> DistinctList v -> (forall z : Int, z ∈ u -> z ∈ v) ->
    v.length ≤ u.length -> (forall z : Int, z ∈ u ↔ z ∈ v)
  | [], [], _, _, _, _ => fun _ => Iff.rfl
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | a :: us, v, .cons hau hus, hdv, hsub, hlen => by
      obtain ⟨rv, hrvd, _, hrvlen, hrviff, _⟩ := subcubeXorSum_pull a v hdv (hsub a (.head _))
      have hus_rv : forall z : Int, z ∈ us -> z ∈ rv := fun z hz => by
        rcases (hrviff z).mp (hsub z (List.mem_cons_of_mem a hz)) with rfl | hzr
        · exact False.elim (hau hz)
        · exact hzr
      have hiff_rest := pigeonhole_subset_len us rv hus hrvd hus_rv (by simp at hlen; omega)
      intro z; rw [List.mem_cons, hrviff, hiff_rest z]

private theorem subcubeXorSum_base_cone_congr (n : Nat) :
    forall (vs : List Int) (b1 b2 : Int -> Bool) (f : (Int -> Bool) -> Bool),
      (forall x y : Int -> Bool, (forall q : Int, -(n : Int) ≤ q -> q ≤ (n : Int) -> x q = y q) -> f x = f y) ->
      (forall q : Int, -(n : Int) ≤ q -> q ≤ (n : Int) -> q ∉ vs -> b1 q = b2 q) ->
      subcubeXorSum b1 vs f = subcubeXorSum b2 vs f
  | [], b1, b2, f, hf, hq => hf b1 b2 (fun q h1 h2 => hq q h1 h2 (by simp))
  | v :: vs, b1, b2, f, hf, hq => by
      simp only [subcubeXorSum]
      have hs : forall (val : Bool) (q : Int), -(n : Int) ≤ q -> q ≤ (n : Int) -> q ∉ vs ->
          setCell b1 v val q = setCell b2 v val q := fun val q h1 h2 hnin => by
        by_cases hqv : q = v
        · simp [setCell, hqv]
        · simp [setCell, hqv, hq q h1 h2 (by simp [hqv, hnin])]
      rw [subcubeXorSum_base_cone_congr n vs _ _ f hf (hs false),
          subcubeXorSum_base_cone_congr n vs _ _ f hf (hs true)]

private theorem subcubeXorSum_push_corner (p : Coef) (n : Nat) :
    forall (vs : List Int) (b0 : Int -> Bool), -(n : Int) ∉ vs ->
      subcubeXorSum (setCell b0 (-(n : Int)) true) vs (fun x => evolveC p n x 0) =
      subcubeXorSum (setCell b0 (-(n : Int)) false) vs (fun x => !evolveC p n x 0)
  | [], b0, _ => by
      simp only [subcubeXorSum]
      have hc := evolveC_left_corner_flip p n (setCell b0 (-(n : Int)) false) 0
      have e0 : (0 : Int) - (n : Int) = -(n : Int) := by omega
      rw [e0] at hc
      have hset : setCell (setCell b0 (-(n : Int)) false) (-(n : Int))
          (!(setCell b0 (-(n : Int)) false (-(n : Int)))) = setCell b0 (-(n : Int)) true := by
        funext z; by_cases hz : z = -(n : Int) <;> simp [setCell, hz]
      rw [hset] at hc; exact hc
  | w :: ws, b0, hnin => by
      have hwn : -(n : Int) ≠ w := fun h => hnin (h ▸ .head _)
      have hwnin : -(n : Int) ∉ ws := fun h => hnin (List.mem_cons_of_mem w h)
      simp only [subcubeXorSum, setCell_comm_ne b0 hwn]
      rw [subcubeXorSum_push_corner p n ws (setCell b0 w false) hwnin,
          subcubeXorSum_push_corner p n ws (setCell b0 w true) hwnin]

/-- **Complete ANF Degree `<= 2n - 1` Closure for All 16 Left-Permutive Rules (`leftPerm_subcube_vanish_of_ge_two_mul`):**
1. For **every** `p : Coef`, **every** `n >= 2`, **every** `base : Int -> Bool`, and **every** `DistinctList vars`
   with `2 * n <= vars.length`, `subcubeXorSum base vars (fun x => evolveC p n x 0) = false`;
2. Whenever `p.κ = true` and `xor (xor true p.α) p.β = true`, `coneVarsDesc n (2 * n - 1)` has length
   `2 * n - 1` and `subcubeXorSum (fun _ => false) (coneVarsDesc n (2 * n - 1)) (fun x => evolveC p n x 0) = true`. -/
theorem leftPerm_subcube_vanish_of_ge_two_mul :
    (forall (p : Coef) (n : Nat), 2 ≤ n -> forall (base : Int -> Bool) (vars : List Int),
      DistinctList vars -> 2 * n ≤ vars.length ->
      subcubeXorSum base vars (fun x => evolveC p n x 0) = false) ∧
    (forall (p : Coef), p.κ = true -> xor (xor true p.α) p.β = true -> forall (n : Nat), 2 ≤ n ->
      DistinctList (coneVarsDesc (n : Int) (2 * n - 1)) ∧
      (coneVarsDesc (n : Int) (2 * n - 1)).length = 2 * n - 1 ∧
      subcubeXorSum (fun _ => false) (coneVarsDesc (n : Int) (2 * n - 1))
        (fun x => evolveC p n x 0) = true) := by
  refine ⟨?_, ?_⟩
  · intro p n hn2 base vars hd hlen
    have hf_cone : forall x y : Int -> Bool,
        (forall q : Int, -(n : Int) ≤ q -> q ≤ (n : Int) -> x q = y q) ->
        evolveC p n x 0 = evolveC p n y 0 := fun x y hxy =>
      evolveC_cone_congr p n x y 0 (fun q h1 h2 => hxy q (by omega) (by omega))
    by_cases hout : exists q : Int, q ∈ vars ∧ (q < -(n : Int) ∨ (n : Int) < q)
    · obtain ⟨q, hqmem, hqout⟩ := hout
      obtain ⟨rest, _, _, _, _, hev⟩ := subcubeXorSum_pull q vars hd hqmem
      rw [hev base _]; simp only [subcubeXorSum]
      have hb_eq : subcubeXorSum (setCell base q false) rest (fun x => evolveC p n x 0) =
          subcubeXorSum (setCell base q true) rest (fun x => evolveC p n x 0) :=
        subcubeXorSum_base_cone_congr n rest _ _ _ hf_cone (fun z h1 h2 _ => by
          have hne : z ≠ q := by omega
          simp [setCell, hne])
      rw [hb_eq, Bool.xor_self]
    · by_cases hcorner : -(n : Int) ∈ vars
      · obtain ⟨rest, _, hcnin, hrlen, _, hev⟩ := subcubeXorSum_pull (-(n : Int)) vars hd hcorner
        have hrne : rest ≠ [] := by intro he; rw [he] at hrlen; simp at hrlen; omega
        rw [hev base _]; simp only [subcubeXorSum]
        rw [subcubeXorSum_push_corner p n rest base hcnin, subcubeXorSum_not rest hrne, Bool.xor_self]
      · have hsub : forall z : Int, z ∈ vars -> z ∈ coneVarsDesc (n : Int) (2 * n) := fun z hz => by
          have hno : ¬(z < -(n : Int) ∨ (n : Int) < z) := fun ho => hout ⟨z, hz, ho⟩
          have hzc : z ≠ -(n : Int) := fun hc => hcorner (hc ▸ hz)
          rw [mem_coneVarsDesc]; exact ⟨((n : Int) - z).toNat, by omega, by omega⟩
        have hiff := pigeonhole_subset_len vars (coneVarsDesc (n : Int) (2 * n)) hd
          (coneVarsDesc_distinct _ _) hsub (by rw [coneVarsDesc_length]; exact hlen)
        rw [subcubeXorSum_perm vars (coneVarsDesc (n : Int) (2 * n)) hd (coneVarsDesc_distinct _ _) hiff]
        have hbase_red : subcubeXorSum base (coneVarsDesc (n : Int) (2 * n)) (fun x => evolveC p n x 0) =
            subcubeXorSum (setCell (fun _ => false) (-(n : Int)) (base (-(n : Int))))
              (coneVarsDesc (n : Int) (2 * n)) (fun x => evolveC p n x 0) :=
          subcubeXorSum_base_cone_congr n _ _ _ _ hf_cone (fun q h1 h2 hnin => by
            by_cases hqc : q = -(n : Int)
            · subst hqc; simp [setCell]
            · exfalso; apply hnin; rw [mem_coneVarsDesc]; exact ⟨((n : Int) - q).toNat, by omega, by omega⟩)
        rw [hbase_red]
        have hzero_val : subcubeXorSum (fun _ => false) (coneVarsDesc (n : Int) (2 * n))
            (fun x => evolveC p n x 0) = false := by
          obtain ⟨m, rfl⟩ : exists m, n = m + 2 := ⟨n - 2, by omega⟩
          rw [subcube_coneVarsDesc_eq_psum p (m + 2) (2 * (m + 2)) (by omega)]
          have he2 : 2 * (m + 2) = 2 * m + 4 := by omega
          rw [he2, ← psum_guard_top (2 * m + 4)]; exact subleading_degree_row_parity_false p m
        have hcnin0 : -((n : Int)) ∉ coneVarsDesc (n : Int) (2 * n) := by
          rw [mem_coneVarsDesc]; rintro ⟨j, hj, heq⟩; omega
        have hvne0 : coneVarsDesc (n : Int) (2 * n) ≠ [] := by
          intro he; have hl := coneVarsDesc_length (n : Int) (2 * n); rw [he] at hl; simp at hl; omega
        have hf0 : setCell (fun _ => false) (-(n : Int)) false = (fun _ => false) := by
          funext z; by_cases hz : z = -(n : Int) <;> simp [setCell, hz]
        cases hb : base (-(n : Int))
        · rw [hf0]; exact hzero_val
        · rw [subcubeXorSum_push_corner p n _ _ hcnin0, subcubeXorSum_not _ hvne0, hf0]; exact hzero_val
  · intro p hκ htop n hn2
    refine ⟨coneVarsDesc_distinct _ _, coneVarsDesc_length _ _, ?_⟩
    obtain ⟨m, rfl⟩ : exists m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [subcube_coneVarsDesc_eq_psum p (m + 2) (2 * (m + 2) - 1) (by omega)]
    have he3 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
    rw [he3, ← psum_guard_top (2 * m + 3), ← psum_guard_top (2 * m + 4)]
    have hassoc : (fun c : Nat -> Bool => (c (2 * m + 4) == false) &&
          ((c (2 * m + 3) == false) && evolveC p (m + 2) (rowW (m + 2) c) 0)) =
        (fun c => (c (2 * m + 4) == false) && (c (2 * m + 3) == false) &&
          evolveC p (m + 2) (rowW (m + 2) c) 0) := by funext c; rw [Bool.and_assoc]
    rw [hassoc, top_coefficient_rows p hκ m]; exact htop

/-! ### 3. Complete Rule 30 ANF degree classification and all-`n` `2n <= T.depth` bounds -/

private theorem evol_zero_step_ad (x : Int -> Bool) (p : Int) : evol x 0 p = x p := rfl
private theorem evol_succ_step_ad (x : Int -> Bool) (n : Nat) (p : Int) :
    evol x (n + 1) p = rule (evol x n (p - 1)) (evol x n p) (evol x n (p + 1)) := rfl

private theorem evolveC_rule30_eq_evol : forall (n : Nat) (x : Int -> Bool) (i : Int),
    evolveC rule30Coef n x i = evol x n i
  | 0, x, i => (evol_zero_step_ad x i).symm
  | n + 1, x, i => by
      rw [evol_succ_step_ad]
      show xor (evolveC rule30Coef n x (i - 1))
             (rule30Coef.g (evolveC rule30Coef n x i) (evolveC rule30Coef n x (i + 1))) =
           rule (evol x n (i - 1)) (evol x n i) (evol x n (i + 1))
      rw [rule30_g, evolveC_rule30_eq_evol n x (i - 1),
          evolveC_rule30_eq_evol n x i, evolveC_rule30_eq_evol n x (i + 1)]
      cases evol x n (i - 1) <;> cases evol x n i <;> cases evol x n (i + 1) <;> rfl

/-- Explicit balanced full-cone decision tree querying `vars` sequentially. -/
def buildTreeOn : List Int -> (Int -> Bool) -> ((Int -> Bool) -> Bool) -> DTree
  | [], acc, f => .leaf (f acc)
  | v :: vs, acc, f =>
      .branch v (buildTreeOn vs (setCell acc v false) f) (buildTreeOn vs (setCell acc v true) f)

private theorem buildTreeOn_depth : forall (vs : List Int) (acc : Int -> Bool) (f : (Int -> Bool) -> Bool),
    (buildTreeOn vs acc f).depth = vs.length
  | [], _, _ => rfl
  | v :: vs, acc, f => by
      simp only [buildTreeOn, DTree.depth, buildTreeOn_depth vs _ f, List.length_cons]
      omega

private theorem buildTreeOn_eval : forall (vs : List Int) (acc x : Int -> Bool) (f : (Int -> Bool) -> Bool),
    (buildTreeOn vs acc f).eval x = f (fun q => if decide (q ∈ vs) then x q else acc q)
  | [], _, _, _ => rfl
  | v :: vs, acc, x, f => by
      unfold buildTreeOn DTree.eval
      cases hxv : x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [buildTreeOn_eval vs (setCell acc v false) x f]
        congr 1; funext q
        by_cases hqvs : q ∈ vs
        · have hm : q ∈ v :: vs := List.mem_cons_of_mem v hqvs; simp [hqvs, hm]
        · by_cases hqv : q = v
          · subst hqv; simp [hqvs, setCell, hxv]
          · simp [hqvs, hqv, setCell]
      · simp only [↓reduceIte]
        rw [buildTreeOn_eval vs (setCell acc v true) x f]
        congr 1; funext q
        by_cases hqvs : q ∈ vs
        · have hm : q ∈ v :: vs := List.mem_cons_of_mem v hqvs; simp [hqvs, hm]
        · by_cases hqv : q = v
          · subst hqv; simp [hqvs, setCell, hxv]
          · simp [hqvs, hqv, setCell]

/-- Constructive `(2n + 1)`-depth decision tree computing `evol · n 0` for any `n : Nat`. -/
def fullConeTree (n : Nat) : DTree :=
  buildTreeOn (coneVarsDesc (n : Int) (2 * n + 1)) (fun _ => false) (fun x => evol x n 0)

/-- **Complete All-`n` ANF Degree Classification of Rule 30 (`rule30_exact_anf_degree_all_n`):**
exact degree `1` at `n = 0`, exact degree `2` at `n = 1`, and exact degree `2 * n - 1` for **every** `n >= 2`. -/
theorem rule30_exact_anf_degree_all_n :
    (subcubeXorSum (fun _ => false) [0] (fun x => evol x 0 0) = true ∧
     forall (base : Int -> Bool) (vars : List Int), DistinctList vars -> 2 ≤ vars.length ->
       subcubeXorSum base vars (fun x => evol x 0 0) = false) ∧
    (subcubeXorSum (fun _ => false) [0, 1] (fun x => evol x 1 0) = true ∧
     forall (base : Int -> Bool) (vars : List Int), DistinctList vars -> 3 ≤ vars.length ->
       subcubeXorSum base vars (fun x => evol x 1 0) = false) ∧
    (forall n : Nat, 2 ≤ n ->
      DistinctList (coneVarsDesc (n : Int) (2 * n - 1)) ∧
      (coneVarsDesc (n : Int) (2 * n - 1)).length = 2 * n - 1 ∧
      subcubeXorSum (fun _ => false) (coneVarsDesc (n : Int) (2 * n - 1)) (fun x => evol x n 0) = true ∧
      forall (base : Int -> Bool) (vars : List Int), DistinctList vars -> 2 * n ≤ vars.length ->
        subcubeXorSum base vars (fun x => evol x n 0) = false) := by
  have hfn_eq : forall n : Nat, (fun x => evol x n 0) = (fun x => evolveC rule30Coef n x 0) := fun n =>
    funext fun x => (evolveC_rule30_eq_evol n x 0).symm
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
  · intro base vars hd hlen
    rw [hfn_eq 0]
    have hout : exists q : Int, q ∈ vars ∧ q ≠ 0 := by
      rcases vars with _ | ⟨a, _ | ⟨b, _⟩⟩; simp at hlen; simp at hlen
      by_cases ha : a = 0
      · subst ha; rcases hd with _ | ⟨h0ni, _⟩; exact ⟨b, List.mem_cons_of_mem 0 (.head _), fun hb => h0ni (hb ▸ .head _)⟩
      · exact ⟨a, .head _, ha⟩
    obtain ⟨q, hqm, hq0⟩ := hout
    obtain ⟨rest, _, _, _, _, hev⟩ := subcubeXorSum_pull q vars hd hqm
    rw [hev base _]; simp only [subcubeXorSum]
    have hb_eq := subcubeXorSum_base_cone_congr 0 rest (setCell base q false) (setCell base q true)
      (fun x => evolveC rule30Coef 0 x 0) (fun x y hxy => hxy 0 (by omega) (by omega))
      (fun z h1 h2 _ => by
        have hz0 : z = 0 := by omega
        subst hz0; simp [setCell, Ne.symm hq0])
    rw [hb_eq, Bool.xor_self]
  · intro base vars hd hlen
    rw [hfn_eq 1]
    have hf1 : forall x y : Int -> Bool, (forall q : Int, -(1 : Int) ≤ q -> q ≤ 1 -> x q = y q) ->
        evolveC rule30Coef 1 x 0 = evolveC rule30Coef 1 y 0 := fun x y hxy =>
      evolveC_cone_congr rule30Coef 1 x y 0 (fun q h1 h2 => hxy q (by omega) (by omega))
    by_cases hout : exists q : Int, q ∈ vars ∧ (q < -1 ∨ 1 < q)
    · obtain ⟨q, hqm, hqo⟩ := hout
      obtain ⟨rest, _, _, _, _, hev⟩ := subcubeXorSum_pull q vars hd hqm
      rw [hev base _]; simp only [subcubeXorSum]
      have hb_eq := subcubeXorSum_base_cone_congr 1 rest (setCell base q false) (setCell base q true)
        _ hf1 (fun z h1 h2 _ => by
          have hne : z ≠ q := by omega
          simp [setCell, hne])
      rw [hb_eq, Bool.xor_self]
    · have hc_in : (-1 : Int) ∈ vars := by
        refine Classical.byContradiction fun hnin => ?_
        have hsub : forall z : Int, z ∈ vars -> z ∈ ([0, 1] : List Int) := fun z hz => by
          have hno : ¬(z < -1 ∨ 1 < z) := fun ho => hout ⟨z, hz, ho⟩
          have hzc : z ≠ -1 := fun hc => hnin (hc ▸ hz)
          have h01 : z = 0 ∨ z = 1 := by omega
          rcases h01 with rfl | rfl <;> simp
        have hd01 : DistinctList ([0, 1] : List Int) := .cons (by simp) (.cons (by simp) .nil)
        have hiff := pigeonhole_subset_len vars [0, 1] hd hd01 hsub (by simp; omega)
        obtain ⟨r0, hr0d, h0nin, hr0len, hr0iff, _⟩ := subcubeXorSum_pull 0 vars hd ((hiff 0).mpr (by simp))
        have h1_r0 : (1 : Int) ∈ r0 := by
          rcases (hr0iff 1).mp ((hiff 1).mpr (by simp)) with h | h
          · omega
          · exact h
        obtain ⟨r1, _, h1nin, hr1len, hr1iff, _⟩ := subcubeXorSum_pull 1 r0 hr0d h1_r0
        rcases r1 with _ | ⟨w, _⟩
        · simp at hr1len; omega
        · have hw0 : w ∈ r0 := (hr1iff w).mpr (Or.inr (.head _))
          have hw01 : w ∈ ([0, 1] : List Int) := hsub w ((hr0iff w).mpr (Or.inr hw0))
          rcases List.mem_cons.mp hw01 with rfl | hw1
          · exact h0nin hw0
          · rcases List.mem_cons.mp hw1 with rfl | hnil
            · exact h1nin (.head _)
            · nomatch hnil
      obtain ⟨rest, _, hcnin, hrlen, _, hev⟩ := subcubeXorSum_pull (-((1 : Nat) : Int)) vars hd hc_in
      have hrne : rest ≠ [] := by intro he; rw [he] at hrlen; simp at hrlen; omega
      rw [hev base _]; simp only [subcubeXorSum]
      rw [subcubeXorSum_push_corner rule30Coef 1 rest base hcnin, subcubeXorSum_not rest hrne, Bool.xor_self]
  · intro n hn2
    rw [hfn_eq n]
    obtain ⟨hd_c, hl_c, hodd_c⟩ := leftPerm_subcube_vanish_of_ge_two_mul.2 rule30Coef rfl rfl n hn2
    exact ⟨hd_c, hl_c, hodd_c, leftPerm_subcube_vanish_of_ge_two_mul.1 rule30Coef n hn2⟩

/-- **Universal All-`n` Decision-Tree Complexity Bounds (`evol_dtree_universal_two_mul_bounds`):**
1. For **every** `n : Nat` and **every** `T : DTree` computing `evol · n 0`, `2 * n <= T.depth`
   (with `1 <= T.depth` at `n = 0` and `3 <= T.depth` at `n = 1`);
2. `(fullConeTree n).depth = 2 * n + 1` and `(fullConeTree n).eval x = evol x n 0` for **every** `n` and `x`. -/
theorem evol_dtree_universal_two_mul_bounds :
    (forall (n : Nat) (T : DTree), (forall x : Int -> Bool, T.eval x = evol x n 0) -> 2 * n ≤ T.depth) ∧
    (forall T : DTree, (forall x : Int -> Bool, T.eval x = evol x 0 0) -> 1 ≤ T.depth) ∧
    (forall T : DTree, (forall x : Int -> Bool, T.eval x = evol x 1 0) -> 3 ≤ T.depth) ∧
    (forall n : Nat, (fullConeTree n).depth = 2 * n + 1 ∧
      forall x : Int -> Bool, (fullConeTree n).eval x = evol x n 0) := by
  have hd0 : forall T : DTree, (forall x : Int -> Bool, T.eval x = evol x 0 0) -> 1 ≤ T.depth := by
    intro T hT
    exact (dtree_subcube_and_witness_lower_bounds T _ hT (fun _ => false)).1 [0] (.cons (by simp) .nil) (by decide)
  have hd1 : forall T : DTree, (forall x : Int -> Bool, T.eval x = evol x 1 0) -> 3 ≤ T.depth := by
    intro T hT
    exact (evol_full_cone_parity_vanish_and_corner_boost.2 1 T hT (fun _ => false)).2.2
      [0, 1] (.cons (by simp) (.cons (by simp) .nil)) (by decide) (by decide)
  refine ⟨?_, hd0, hd1, ?_⟩
  · intro n T hT
    by_cases hn2 : 2 ≤ n
    · obtain ⟨hd_c, hl_c, hodd_c, _⟩ := rule30_exact_anf_degree_all_n.2.2 n hn2
      have hnin : -(n : Int) ∉ coneVarsDesc (n : Int) (2 * n - 1) := by
        rw [mem_coneVarsDesc]; rintro ⟨j, hj, heq⟩; omega
      have hb := (evol_full_cone_parity_vanish_and_corner_boost.2 n T hT (fun _ => false)).2.2
        (coneVarsDesc (n : Int) (2 * n - 1)) hd_c hnin hodd_c
      rw [hl_c] at hb; omega
    · have hc : n = 0 ∨ n = 1 := by omega
      rcases hc with rfl | rfl; omega; have h3 := hd1 T hT; omega
  · intro n
    refine ⟨by unfold fullConeTree; rw [buildTreeOn_depth, coneVarsDesc_length], fun x => ?_⟩
    unfold fullConeTree
    rw [buildTreeOn_eval _ _ x _]
    rw [← evolveC_rule30_eq_evol n _ 0, ← evolveC_rule30_eq_evol n x 0]
    refine evolveC_cone_congr rule30Coef n _ x 0 (fun q h1 h2 => ?_)
    have hmem : q ∈ coneVarsDesc (n : Int) (2 * n + 1) := by
      rw [mem_coneVarsDesc]; exact ⟨((n : Int) - q).toNat, by omega, by omega⟩
    simp [hmem]

/-! ### 4. Integer signed-Fourier subcube theorem and exact `2n + 1` evasiveness criterion -/

/-- Signed integer alternating sum over all `2^|vars|` assignments of `vars` around `base`. -/
def signedSubcubeSum (base : Int -> Bool) : List Int -> ((Int -> Bool) -> Bool) -> Int
  | [], f => if f base then 1 else 0
  | v :: vs, f =>
      signedSubcubeSum (setCell base v false) vs f - signedSubcubeSum (setCell base v true) vs f

/-- Signed top Fourier coefficient `Delta_n` of `evol · n 0` on the full `(2n + 1)`-cone. -/
def rule30Delta (n : Nat) : Int :=
  signedSubcubeSum (fun _ => false) (coneVarsDesc (n : Int) (2 * n + 1)) (fun x => evol x n 0)

private theorem dtree_signed_zero_of_lt : forall (T : DTree) (base : Int -> Bool) (vars : List Int),
    DistinctList vars -> T.depth < vars.length -> signedSubcubeSum base vars T.eval = 0
  | .leaf c, base, vars, _, hlt => by
      rcases vars with _ | ⟨v, vs⟩; simp [DTree.depth] at hlt
      have hconst : forall (ws : List Int) (b0 : Int -> Bool),
          signedSubcubeSum b0 ws (DTree.leaf c).eval =
            if ws = [] then (if c then 1 else 0) else 0 := by
        intro ws; induction ws with
        | nil => intro _; rfl
        | cons u us ih =>
            intro b0; simp only [signedSubcubeSum, ih (setCell b0 u false), ih (setCell b0 u true), Int.sub_self]
            simp
      simp [signedSubcubeSum, hconst vs (setCell base v false), hconst vs (setCell base v true)]
  | .branch q lo hi, base, vars, hd, hlt => by
      have hlo_step : lo.depth + 1 ≤ (DTree.branch q lo hi).depth := by
        simp only [DTree.depth]; have hle := Nat.le_max_left lo.depth hi.depth; omega
      have hhi_step : hi.depth + 1 ≤ (DTree.branch q lo hi).depth := by
        simp only [DTree.depth]; have hle := Nat.le_max_right lo.depth hi.depth; omega
      by_cases hq : q ∈ vars
      · have hsplit : forall (ws : List Int), DistinctList ws -> q ∈ ws -> forall b0 : Int -> Bool,
            signedSubcubeSum b0 ws (DTree.branch q lo hi).eval =
              signedSubcubeSum (setCell b0 q false) (ws.erase q) lo.eval -
              signedSubcubeSum (setCell b0 q true) (ws.erase q) hi.eval := by
          intro ws; induction ws with
          | nil => intro _ hm; nomatch hm
          | cons w ws0 ih =>
              intro (.cons hw hws0) hm b0
              by_cases hqw : q = w
              · subst hqw
                have her : (q :: ws0).erase q = ws0 := by simp
                rw [her]; simp only [signedSubcubeSum]
                have hfix : forall (us : List Int) (b1 : Int -> Bool) (val : Bool), q ∉ us ->
                    signedSubcubeSum (setCell b1 q val) us (DTree.branch q lo hi).eval =
                    signedSubcubeSum (setCell b1 q val) us (if val then hi.eval else lo.eval) := by
                  intro us; induction us with
                  | nil => intro b1 val _; cases val <;> simp [signedSubcubeSum, DTree.eval, setCell]
                  | cons u us0 ihu =>
                      intro b1 val hwu
                      have hne : q ≠ u := fun h => hwu (h ▸ .head _)
                      have hwus : q ∉ us0 := fun h => hwu (List.mem_cons_of_mem u h)
                      simp only [signedSubcubeSum, setCell_comm_ne b1 hne]
                      rw [ihu (setCell b1 u false) val hwus, ihu (setCell b1 u true) val hwus]
                rw [hfix ws0 b0 false hw, hfix ws0 b0 true hw]; rfl
              · have hm0 : q ∈ ws0 := by rcases List.mem_cons.mp hm with h1 | h2; exact False.elim (hqw h1); exact h2
                have hne : w ≠ q := Ne.symm hqw
                have her : (w :: ws0).erase q = w :: ws0.erase q := by simp [List.erase_cons_tail, hne, beq_iff_eq]
                rw [her]; simp only [signedSubcubeSum, ih hws0 hm0 (setCell b0 w false),
                  ih hws0 hm0 (setCell b0 w true), setCell_comm_ne b0 hne]; omega
        have hlen_er : forall (ws : List Int), DistinctList ws -> q ∈ ws ->
            DistinctList (ws.erase q) ∧ (ws.erase q).length + 1 = ws.length := by
          intro ws; induction ws with
          | nil => intro _ hm; nomatch hm
          | cons w ws0 ih =>
              intro (.cons hw hws0) hm
              by_cases hqw : q = w
              · subst hqw; simp [hws0]
              · have hm0 : q ∈ ws0 := by rcases List.mem_cons.mp hm with h1 | h2; exact False.elim (hqw h1); exact h2
                have hne : w ≠ q := Ne.symm hqw
                have her : (w :: ws0).erase q = w :: ws0.erase q := by simp [List.erase_cons_tail, hne, beq_iff_eq]
                rw [her]; obtain ⟨hd0, hl0⟩ := ih hws0 hm0
                refine ⟨.cons (fun hm_er => hw (List.mem_of_mem_erase hm_er)) hd0, by simp [hl0]⟩
        obtain ⟨her_d, her_len⟩ := hlen_er vars hd hq
        rw [hsplit vars hd hq base,
            dtree_signed_zero_of_lt lo _ _ her_d (by omega),
            dtree_signed_zero_of_lt hi _ _ her_d (by omega)]; rfl
      · have hfix_out : forall (ws : List Int) (b0 : Int -> Bool), q ∉ ws ->
            signedSubcubeSum b0 ws (DTree.branch q lo hi).eval =
            signedSubcubeSum b0 ws (if b0 q then hi.eval else lo.eval) := by
          intro ws; induction ws with
          | nil => intro b0 _; cases hbq : b0 q <;> simp [signedSubcubeSum, DTree.eval, hbq]
          | cons w ws0 ih =>
              intro b0 hnin
              have hne : q ≠ w := fun h => hnin (h ▸ .head _)
              have hn0 : q ∉ ws0 := fun h => hnin (List.mem_cons_of_mem w h)
              simp only [signedSubcubeSum, ih (setCell b0 w false) hn0, ih (setCell b0 w true) hn0]
              simp [setCell, hne]
        rw [hfix_out vars base hq]
        cases base q
        · exact dtree_signed_zero_of_lt lo base vars hd (by omega)
        · exact dtree_signed_zero_of_lt hi base vars hd (by omega)

/-- **Signed Integer Fourier Lower Bound & Full `2n + 1` Evasiveness Criterion (`dtree_signed_fourier_evasiveness_criterion`):**
1. Whenever `signedSubcubeSum base vars f != 0` on `DistinctList vars`, every `DTree` computing `f`
   satisfies `vars.length <= T.depth`;
2. Whenever `rule30Delta n != 0`, `evol · n 0` is **evasive** (`2 * n + 1 <= T.depth`);
3. `rule30Delta 1 = -2` and `rule30Delta 2 = -4`, so **every** `DTree` computing `evol · 2 0`
   satisfies `5 <= T.depth` (strictly exceeding the `F_2` bound `2 * 2 = 4`). -/
theorem dtree_signed_fourier_evasiveness_criterion :
    (forall (T : DTree) (f : (Int -> Bool) -> Bool), (forall x : Int -> Bool, T.eval x = f x) ->
      forall (base : Int -> Bool) (vars : List Int), DistinctList vars ->
        signedSubcubeSum base vars f ≠ 0 -> vars.length ≤ T.depth) ∧
    (forall n : Nat, rule30Delta n ≠ 0 -> forall T : DTree,
      (forall x : Int -> Bool, T.eval x = evol x n 0) -> 2 * n + 1 ≤ T.depth) ∧
    rule30Delta 1 = -2 ∧ rule30Delta 2 = -4 ∧
    (forall T : DTree, (forall x : Int -> Bool, T.eval x = evol x 2 0) -> 5 ≤ T.depth) := by
  have hgen : forall (T : DTree) (f : (Int -> Bool) -> Bool), (forall x : Int -> Bool, T.eval x = f x) ->
      forall (base : Int -> Bool) (vars : List Int), DistinctList vars ->
        signedSubcubeSum base vars f ≠ 0 -> vars.length ≤ T.depth := by
    intro T f hev base vars hd hnz
    refine Classical.byContradiction fun hnot => ?_
    have h0 := dtree_signed_zero_of_lt T base vars hd (by omega)
    rw [show T.eval = f from funext hev] at h0; exact hnz h0
  have hdelta : forall n : Nat, rule30Delta n ≠ 0 -> forall T : DTree,
      (forall x : Int -> Bool, T.eval x = evol x n 0) -> 2 * n + 1 ≤ T.depth := by
    intro n hnz T hT
    have hb := hgen T _ hT (fun _ => false) (coneVarsDesc (n : Int) (2 * n + 1))
      (coneVarsDesc_distinct _ _) hnz
    rw [coneVarsDesc_length] at hb; exact hb
  have hd1 : rule30Delta 1 = -2 := by decide
  have hd2 : rule30Delta 2 = -4 := by decide
  exact ⟨hgen, hdelta, hd1, hd2, hdelta 2 (by rw [hd2]; decide)⟩

end Ruliology.CellularAutomata.Rule30AlgebraicDegree
