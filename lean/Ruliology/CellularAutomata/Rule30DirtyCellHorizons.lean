module

public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30ReversalsAndMutations

/-!
# Distinct dirty-cell horizons, exponential workspace bounds, and `Omega(log n)` dirty cells

Establishes five universally quantified bounds parameterized by `dirtyCellCount` (the number
of distinct ever-mutated tape cells, which can be exponentially smaller than `mutationSteps`
and `reversalCount` when workspace cells are overwritten repeatedly):

1. `dirtyCellCount <= mutationSteps`, exterior tape invariance, and exterior-free penetration horizons.
2. Inductive `D`-dirty-cell space horizon `[-(D + 1)(M.q + 2), bitLen n + (D + 1)(M.q + 2)]`.
3. Exponential workspace-state runtime bound `(M.q + 1) * W_D * (M.s + 3)^D`.
4. `O(1)` dirty cells imply `O(log n)` runtime, forcing unbounded `dirtyCellCount` under `Problem3Robust`.
5. Asymptotically tight `Omega(log n)` distinct-dirty-cells lower bound under `Problem3`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DirtyCellHorizons

set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
open Ruliology.CellularAutomata.Rule30ReversalsAndMutations
/-! ### 0. Distinct Dirty-Cell Tracking & Finite Pigeonhole Helpers -/

def BlankOutsideDc {M : Machine} (L R : Int) (c : Cfg M) : Prop :=
  forall i : Int, (i < L ∨ R < i) -> c.tape i = ⟨0, by omega⟩

def memInt (x : Int) : List Int -> Bool
  | [] => false
  | y :: ys => decide (x = y) || memInt x ys

def addCell (x : Int) (xs : List Int) : List Int :=
  if memInt x xs then xs else x :: xs

def dirtyCells {M : Machine} : Nat -> Cfg M -> List Int
  | 0, _ => []
  | t + 1, c => match c.step with
    | .inl _ => []
    | .inr c' =>
      if decide (c'.tape c.head ≠ c.tape c.head) then addCell c.head (dirtyCells t c')
      else dirtyCells t c'

def dirtyCellCount {M : Machine} (t : Nat) (c : Cfg M) : Nat :=
  (dirtyCells t c).length

private theorem memInt_iff (x : Int) : forall l : List Int, (memInt x l = true) ↔ x ∈ l
  | [] => Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  | y :: ys => by
    dsimp only [memInt]
    by_cases hxy : x = y
    · subst hxy; rw [decide_eq_true rfl, Bool.true_or]
      exact ⟨fun _ => List.mem_cons_self, fun _ => rfl⟩
    · rw [decide_eq_false hxy, Bool.false_or, memInt_iff x ys]
      refine ⟨fun hm => List.mem_cons_of_mem y hm, fun hm => ?_⟩
      cases hm with
      | head => exact absurd rfl hxy
      | tail _ h => exact h

private theorem mem_addCell_iff (x z : Int) (xs : List Int) : z ∈ addCell x xs ↔ (z = x ∨ z ∈ xs) := by
  dsimp only [addCell]
  cases hm : memInt x xs
  · rw [ite_eq_right Bool.false_ne_true]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | head => exact Or.inl rfl
      | tail _ ht => exact Or.inr ht
    · rcases h with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ ht
  · rw [ite_eq_left rfl]
    have hxin : x ∈ xs := (memInt_iff x xs).mp hm
    refine ⟨fun h => Or.inr h, fun h => ?_⟩
    rcases h with rfl | ht
    · exact hxin
    · exact ht

private theorem nodup_addCell (x : Int) {xs : List Int} (hnd : NoDup xs) : NoDup (addCell x xs) := by
  dsimp only [addCell]
  cases hm : memInt x xs
  · rw [ite_eq_right Bool.false_ne_true]; dsimp only [NoDup]
    refine ⟨fun hxin => ?_, hnd⟩
    have ht := (memInt_iff x xs).mpr hxin; rw [hm] at ht; nomatch ht
  · rw [ite_eq_left rfl]; exact hnd

private theorem dirtyCells_nodup {M : Machine} : forall (t : Nat) (c : Cfg M), NoDup (dirtyCells t c)
  | 0, _ => trivial
  | t + 1, c => by
    dsimp only [dirtyCells]
    cases c.step with
    | inl _ => trivial
    | inr c' =>
      dsimp only
      by_cases hne : c'.tape c.head ≠ c.tape c.head
      · rw [decide_eq_true hne, ite_eq_left rfl]; exact nodup_addCell c.head (dirtyCells_nodup t c')
      · rw [decide_eq_false hne, ite_eq_right Bool.false_ne_true]; exact dirtyCells_nodup t c'

private theorem addCell_len_le (x : Int) (xs : List Int) : (addCell x xs).length ≤ xs.length + 1 := by
  dsimp only [addCell]; cases memInt x xs <;> simp

private theorem dirtyCellCount_le_mut {M : Machine} : forall (t : Nat) (c : Cfg M),
    dirtyCellCount t c ≤ mutationSteps t c
  | 0, _ => Nat.le_refl 0
  | t + 1, c => by
    dsimp only [dirtyCellCount, dirtyCells, mutationSteps]
    cases c.step with
    | inl _ => exact Nat.le_refl 0
    | inr c' =>
      dsimp only
      have ih := dirtyCellCount_le_mut t c'
      dsimp only [dirtyCellCount] at ih
      by_cases hne : c'.tape c.head ≠ c.tape c.head
      · rw [decide_eq_true hne, ite_eq_left rfl, ite_eq_left rfl]
        have hl := addCell_len_le c.head (dirtyCells t c'); omega
      · rw [decide_eq_false hne, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, Nat.zero_add]; exact ih

private theorem dirtyCells_mono_mem {M : Machine} : forall {u T : Nat} {c : Cfg M} {x : Int},
    u ≤ T -> x ∈ dirtyCells u c -> x ∈ dirtyCells T c
  | 0, _, _, _, _, h => nomatch h
  | u + 1, 0, _, _, hle, _ => by omega
  | u + 1, T + 1, c, x, hle, hx => by
    dsimp only [dirtyCells] at hx ⊢
    cases hs : c.step with
    | inl _ => rw [hs] at hx; nomatch hx
    | inr c' =>
      rw [hs] at hx; dsimp only at hx ⊢
      by_cases hne : c'.tape c.head ≠ c.tape c.head
      · rw [decide_eq_true hne, ite_eq_left rfl] at hx ⊢
        rw [mem_addCell_iff] at hx ⊢
        rcases hx with rfl | hrest
        · exact Or.inl rfl
        · exact Or.inr (dirtyCells_mono_mem (by omega) hrest)
      · rw [decide_eq_false hne, ite_eq_right Bool.false_ne_true] at hx ⊢
        exact dirtyCells_mono_mem (by omega) hx

private theorem step_head_delta_dc {M : Machine} {c c' : Cfg M} (hs : c.step = .inr c') :
    -1 ≤ c'.head - c.head ∧ c'.head - c.head ≤ 1 := by
  unfold Cfg.step at hs
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl b => rw [hδ] at hs; nomatch hs
  | inr trip =>
    rcases trip with ⟨p, a, mv⟩
    rw [hδ] at hs; injection hs with heq; rw [← heq]; dsimp only
    cases mv <;> dsimp only [Move.apply] <;> omega

private theorem step_tape_outside_dc {M : Machine} {c c' : Cfg M} (hs : c.step = .inr c')
    (i : Int) (hne : i ≠ c.head) : c'.tape i = c.tape i := by
  unfold Cfg.step at hs
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl b => rw [hδ] at hs; nomatch hs
  | inr trip =>
    rcases trip with ⟨p, a, mv⟩
    rw [hδ] at hs; injection hs with heq; rw [← heq]; dsimp only; exact ite_eq_right hne

private theorem runCfg_add_dc {M : Machine} : forall (t k : Nat) (c : Cfg M),
    runCfg (t + k) c = match runCfg t c with | .inl b => .inl b | .inr c' => runCfg k c'
  | 0, k, _ => by rw [Nat.zero_add]; rfl
  | t + 1, k, c => by
    rw [Nat.succ_add]; dsimp only [runCfg]
    cases c.step with
    | inl _ => rfl
    | inr c' => exact runCfg_add_dc t k c'

private theorem runCfg_machine_dc : forall (M : Machine) (n t : Nat), M.run n t = runCfg t (M.init n)
  | _, _, 0 => rfl
  | M, n, t + 1 => by
    dsimp only [Machine.run]; rw [runCfg_machine_dc M n t, runCfg_add_dc t 1 (M.init n)]
    cases runCfg t (M.init n) with
    | inl _ => rfl
    | inr ct => dsimp only [runCfg]; cases ct.step <;> rfl

private theorem tape_unchanged_outside_dirty {M : Machine} : forall (T u : Nat) (c cu : Cfg M) (i : Int),
    u ≤ T -> runCfg u c = .inr cu -> i ∉ dirtyCells T c -> cu.tape i = c.tape i
  | _, 0, _, _, _, _, hr, _ => by injection hr with h; subst h; rfl
  | 0, u + 1, _, _, _, hle, _, _ => by omega
  | T + 1, u + 1, c, cu, i, hle, hr, hnot => by
    dsimp only [runCfg] at hr; dsimp only [dirtyCells] at hnot
    cases hs : c.step with
    | inl _ => rw [hs] at hr; nomatch hr
    | inr c' =>
      have hs_orig : c.step = .inr c' := hs
      rw [hs] at hr hnot; dsimp only at hr hnot
      by_cases hmut : c'.tape c.head ≠ c.tape c.head
      · rw [decide_eq_true hmut, ite_eq_left rfl] at hnot
        have hne_hd : i ≠ c.head := fun heq => hnot ((mem_addCell_iff c.head i _).mpr (Or.inl heq))
        have hnot_rest : i ∉ dirtyCells T c' := fun hm => hnot ((mem_addCell_iff c.head i _).mpr (Or.inr hm))
        rw [tape_unchanged_outside_dirty T u c' cu i (by omega) hr hnot_rest, step_tape_outside_dc hs_orig i hne_hd]
      · rw [decide_eq_false hmut, ite_eq_right Bool.false_ne_true] at hnot
        have hstep_eq : c'.tape i = c.tape i := by
          by_cases hi : i = c.head
          · subst hi; exact Classical.byContradiction fun h2 => hmut h2
          · exact step_tape_outside_dc hs_orig i hi
        rw [tape_unchanged_outside_dirty T u c' cu i (by omega) hr hnot, hstep_eq]

private theorem dirtyCells_tail_sub {M : Machine} : forall (u rem : Nat) (c cu : Cfg M) (x : Int),
    runCfg u c = .inr cu -> x ∈ dirtyCells rem cu -> x ∈ dirtyCells (u + rem) c
  | 0, rem, c, cu, x, hr, hx => by injection hr with h; subst h; rw [Nat.zero_add]; exact hx
  | u + 1, rem, c, cu, x, hr, hx => by
    rw [Nat.succ_add]; dsimp only [runCfg] at hr; dsimp only [dirtyCells]
    cases hs : c.step with
    | inl _ => rw [hs] at hr; nomatch hr
    | inr c' =>
      rw [hs] at hr; dsimp only at hr ⊢
      have ih := dirtyCells_tail_sub u rem c' cu x hr hx
      by_cases hmut : c'.tape c.head ≠ c.tape c.head
      · rw [decide_eq_true hmut, ite_eq_left rfl]; exact (mem_addCell_iff _ _ _).mpr (Or.inr ih)
      · rw [decide_eq_false hmut, ite_eq_right Bool.false_ne_true]; exact ih

-- Self-contained `Fin` pigeonhole:
private theorem allFin_len_dc : forall K : Nat, (allFin K).length = K
  | 0 => rfl
  | K + 1 => by dsimp only [allFin, List.length]; rw [List.length_map, allFin_len_dc K]

private theorem mem_allFin_dc : forall (K : Nat) (x : Fin K), x ∈ allFin K
  | 0, ⟨_, h⟩ => nomatch h
  | K + 1, ⟨0, _⟩ => List.mem_cons_self
  | K + 1, ⟨v + 1, hv⟩ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_allFin_dc K _, rfl⟩)

private theorem filter_erase_lt_dc {α : Type} [DecidableEq α] : forall (l : List α) (a : α),
    a ∈ l -> (l.filter (fun x => decide (x ≠ a))).length < l.length
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    dsimp only [List.filter]
    by_cases hxa : x = a
    · subst hxa; rw [decide_eq_false (fun hne => hne rfl)]; dsimp only [List.length_cons]
      have hle : (xs.filter (fun y => decide (y ≠ x))).length ≤ xs.length := List.length_filter_le _ _; omega
    · have hmem : a ∈ xs := by cases h with | head => exact absurd rfl hxa | tail _ hm => exact hm
      have ih := filter_erase_lt_dc xs a hmem
      rw [decide_eq_true hxa]; dsimp only [List.length_cons]; omega

private theorem nodup_le_cover_dc {α : Type} [DecidableEq α] : forall (xs univ : List α),
    NoDup xs -> (forall x, x ∈ xs -> x ∈ univ) -> xs.length ≤ univ.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, univ, ⟨hnmem, hnd⟩, hsub => by
    let univ' := univ.filter (fun y => decide (y ≠ x))
    have hlt : univ'.length < univ.length := filter_erase_lt_dc univ x (hsub x List.mem_cons_self)
    have ih := nodup_le_cover_dc xs univ' hnd (fun y hy => List.mem_filter.mpr ⟨hsub y (List.mem_cons_of_mem _ hy), decide_eq_true (fun heq => by subst heq; exact hnmem hy)⟩)
    simp only [List.length_cons]; omega

private def revValsDc {K : Nat} (f : Nat -> Fin K) : Nat -> List (Fin K)
  | 0 => []
  | m + 1 => f m :: revValsDc f m

private theorem fn_pigeonhole_dc {K N : Nat} (hgt : K < N) (f : Nat -> Fin K) :
    exists i j : Nat, i < j ∧ j < N ∧ f i = f j := by
  refine Classical.byContradiction fun hno => ?_
  have hpair_ne : forall i j : Nat, i < j -> j < N -> f i ≠ f j := fun i j hij hjN heq => hno ⟨i, j, hij, hjN, heq⟩
  have hlen : forall m : Nat, (revValsDc f m).length = m := by
    intro m; induction m with | zero => rfl | succ m' ih => dsimp only [revValsDc, List.length]; omega
  have hmem : forall (m : Nat) (x : Fin K), x ∈ revValsDc f m -> exists i : Nat, i < m ∧ f i = x := by
    intro m; induction m with
    | zero => intro _ h; nomatch h
    | succ m' ih =>
      intro x hx; dsimp only [revValsDc] at hx
      cases hx with
      | head => exact ⟨m', by omega, rfl⟩
      | tail _ htl => obtain ⟨i, hi, hfi⟩ := ih x htl; exact ⟨i, by omega, hfi⟩
  have hnd : forall m : Nat, m ≤ N -> NoDup (revValsDc f m) := by
    intro m; induction m with
    | zero => intro _; trivial
    | succ m' ih =>
      intro hm; dsimp only [revValsDc, NoDup]
      refine ⟨fun h_in => ?_, ih (by omega)⟩
      obtain ⟨i, hi, hfi⟩ := hmem m' (f m') h_in
      exact hpair_ne i m' hi hm hfi
  have hbound := nodup_le_cover_dc (revValsDc f N) (allFin K) (hnd N (Nat.le_refl N)) (fun x _ => mem_allFin_dc K x)
  rw [hlen N, allFin_len_dc K] at hbound; omega

/-! ### 1. Exterior-Free Penetration Horizon (Under Arbitrary Interior Mutations & Reversals) -/

private theorem mutationSteps_mono_dc {M : Machine} : forall (u v : Nat) (c : Cfg M),
    u ≤ v -> mutationSteps u c ≤ mutationSteps v c
  | 0, _, _, _ => by dsimp only [mutationSteps]; omega
  | u + 1, 0, _, h => by omega
  | u + 1, v + 1, c, huv => by
    dsimp only [mutationSteps]
    cases c.step with
    | inl _ => dsimp only; omega
    | inr c' => dsimp only; have ih := mutationSteps_mono_dc u v c' (by omega); omega

private theorem mutationSteps_add_dc {M : Machine} : forall (u k : Nat) (c cu : Cfg M),
    runCfg u c = .inr cu -> mutationSteps (u + k) c = mutationSteps u c + mutationSteps k cu
  | 0, k, c, cu, hr => by injection hr with h; subst h; rw [Nat.zero_add]; dsimp only [mutationSteps]; omega
  | u + 1, k, c, cu, hr => by
    rw [Nat.succ_add]; dsimp only [runCfg] at hr; dsimp only [mutationSteps]
    cases hs : c.step with
    | inl _ => rw [hs] at hr; nomatch hr
    | inr c' => rw [hs] at hr; dsimp only at hr ⊢; rw [mutationSteps_add_dc u k c' cu hr, Nat.add_assoc]

private theorem zero_mut_blank_shift_dc {M : Machine} {L R : Int} {c_ref : Cfg M}
    (hblank : BlankOutsideDc L R c_ref) :
    forall (d : Nat) (c1 c2 y1 : Cfg M) (delta : Int),
      runCfg d c1 = .inr c2 -> mutationSteps d c1 = 0 ->
      c1.tape = c_ref.tape -> y1.tape = c_ref.tape ->
      y1.state = c1.state -> y1.head = c1.head + delta ->
      (forall v : Nat, forall cv : Cfg M, v < d -> runCfg v c1 = .inr cv ->
        (R < cv.head ∧ 0 ≤ delta) ∨ (cv.head < L ∧ delta ≤ 0)) ->
      exists y2 : Cfg M, runCfg d y1 = .inr y2 ∧ mutationSteps d y1 = 0 ∧
        y2.tape = c_ref.tape ∧ y2.state = c2.state ∧ y2.head = c2.head + delta
  | 0, c1, c2, y1, delta, hr, _, _, hy_tp, hy_st, hy_hd, _ => by
    injection hr with heq; subst heq; exact ⟨y1, rfl, rfl, hy_tp, hy_st, hy_hd⟩
  | d + 1, c1, c2, y1, delta, hr, hmut, hc_tp, hy_tp, hy_st, hy_hd, hray => by
    dsimp only [runCfg] at hr; dsimp only [mutationSteps] at hmut
    cases hs1 : c1.step with
    | inl _ => rw [hs1] at hr; nomatch hr
    | inr c1' =>
      have hs1_orig : c1.step = .inr c1' := hs1
      rw [hs1] at hr hmut; dsimp only at hr hmut
      have hr0 := hray 0 c1 (Nat.succ_pos d) rfl
      have hc_b0 : c1.tape c1.head = ⟨0, by omega⟩ := by
        rw [hc_tp]; refine hblank c1.head ?_
        rcases hr0 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Or.inr h1
        · exact Or.inl h1
      have hy_b0 : y1.tape y1.head = ⟨0, by omega⟩ := by
        rw [hy_tp]; refine hblank y1.head ?_; rw [hy_hd]
        rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hnot_mut : c1'.tape c1.head = c1.tape c1.head := by
        by_cases hne : c1'.tape c1.head ≠ c1.tape c1.head
        · simp [hne] at hmut
        · exact Classical.byContradiction fun h2 => hne h2
      unfold Cfg.step at hs1; rw [hc_b0] at hs1 hnot_mut
      cases hδ : M.δ c1.state ⟨0, by omega⟩ with
      | inl _ => rw [hδ] at hs1; nomatch hs1
      | inr trip =>
        rcases trip with ⟨p, a_sym, mv⟩
        rw [hδ] at hs1; injection hs1 with hc1'_eq
        have ha0 : a_sym = ⟨0, by omega⟩ := by rw [← hc1'_eq] at hnot_mut; dsimp only at hnot_mut; rwa [ite_eq_left rfl] at hnot_mut
        subst ha0
        let y1' : Cfg M := ⟨p, mv.apply y1.head, y1.tape⟩
        have hs_y1 : y1.step = .inr y1' := by
          unfold Cfg.step; rw [hy_st, hy_b0, hδ]; dsimp only [y1']
          have htp_eq : (fun i => if i = y1.head then (⟨0, by omega⟩ : Fin (M.s + 3)) else y1.tape i) = y1.tape := by
            funext i; by_cases hi : i = y1.head
            · subst hi; rw [ite_eq_left rfl, hy_b0]
            · rw [ite_eq_right hi]
          rw [htp_eq]
        have hc1'_tp : c1'.tape = c_ref.tape := by
          rw [← hc1'_eq]; dsimp only; funext i; by_cases hi : i = c1.head
          · subst hi; rw [ite_eq_left rfl, ← hc_tp, hc_b0]
          · rw [ite_eq_right hi, hc_tp]
        have hmv_shift : y1'.head = c1'.head + delta := by
          dsimp only [y1']; rw [← hc1'_eq, hy_hd]; dsimp only; cases mv <;> dsimp only [Move.apply] <;> omega
        obtain ⟨y2, hry2, hmy2, hy2_tp, hy2_st, hy2_hd⟩ :=
          zero_mut_blank_shift_dc hblank d c1' c2 y1' delta hr (by omega) hc1'_tp hy_tp (by dsimp only [y1']; rw [← hc1'_eq]) hmv_shift
            (fun v cv hv hrv => hray (v + 1) cv (Nat.succ_lt_succ hv) (by dsimp only [runCfg]; rw [hs1_orig]; exact hrv))
        refine ⟨y2, ?_, ?_, hy2_tp, hy2_st, hy2_hd⟩
        · dsimp only [runCfg]; rw [hs_y1]; exact hry2
        · dsimp only [mutationSteps]; rw [hs_y1]; dsimp only [y1']
          rw [decide_eq_false (fun hne => hne rfl), ite_eq_right Bool.false_ne_true, Nat.zero_add]; exact hmy2

private theorem eternal_ray_trap_from {M : Machine} {L R : Int} {ca cb : Cfg M}
    (hblank_a : BlankOutsideDc L R ca) {d : Nat} {delta : Int} (hd : 1 ≤ d)
    (hrd : runCfg d ca = .inr cb) (hmd : mutationSteps d ca = 0)
    (hst : cb.state = ca.state) (hhd : cb.head = ca.head + delta)
    (hray : forall v : Nat, forall cv : Cfg M, v < d -> runCfg v ca = .inr cv ->
      (R < cv.head ∧ 0 ≤ delta) ∨ (cv.head < L ∧ delta ≤ 0)) :
    forall rem : Nat, (forall b : Bool, runCfg rem ca ≠ .inl b) ∧ mutationSteps rem ca = 0 := by
  have hpump : forall m : Nat, exists cm : Cfg M,
      runCfg (m * d) ca = .inr cm ∧ mutationSteps (m * d) ca = 0 ∧
      cm.tape = ca.tape ∧ cm.state = ca.state ∧ cm.head = ca.head + (m : Int) * delta := by
    intro m; induction m with
    | zero => refine ⟨ca, by rw [Nat.zero_mul]; rfl, by rw [Nat.zero_mul]; rfl, rfl, rfl, by rw [Int.ofNat_zero, Int.zero_mul, Int.add_zero]⟩
    | succ m' ihm =>
      obtain ⟨cm, hrcm, hmcm, htp_m, hst_m, hhd_m⟩ := ihm
      obtain ⟨cm1, hrcm1, hmcm1, htp_1, hst_1, hhd_1⟩ :=
        zero_mut_blank_shift_dc hblank_a d ca cb cm ((m' : Int) * delta) hrd hmd rfl htp_m hst_m hhd_m (fun v cv hv hrv => by
          rcases hray v cv hv hrv with ⟨hR, hpos⟩ | ⟨hL, hneg⟩
          · exact Or.inl ⟨hR, Int.mul_nonneg (by omega) hpos⟩
          · exact Or.inr ⟨hL, Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hneg⟩)
      refine ⟨cm1, ?_, ?_, htp_1, by rw [hst_1, hst], ?_⟩
      · rw [Nat.succ_mul, runCfg_add_dc (m' * d) d ca, hrcm]; exact hrcm1
      · rw [Nat.succ_mul, mutationSteps_add_dc (m' * d) d ca cm hrcm, hmcm, hmcm1]
      · rw [hhd_1, hhd, show (((m' + 1 : Nat) : Int)) * delta = (m' : Int) * delta + delta by
          rw [show (((m' + 1 : Nat) : Int)) = (m' : Int) + 1 by omega, Int.add_mul, Int.one_mul]]; omega
  intro rem
  obtain ⟨cfar, hrfar, hmfar, _, _, _⟩ := hpump (rem + 1)
  have hle : rem ≤ (rem + 1) * d := by have := Nat.mul_le_mul_left (rem + 1) hd; omega
  refine ⟨fun b hb => ?_, ?_⟩
  · have hsp := runCfg_add_dc rem ((rem + 1) * d - rem) ca
    rw [show rem + ((rem + 1) * d - rem) = (rem + 1) * d by omega, hb, hrfar] at hsp; nomatch hsp
  · have hm := mutationSteps_mono_dc rem ((rem + 1) * d) ca hle; omega

private theorem runCfg_prefix_dc {M : Machine} {u : Nat} {c cu : Cfg M} (hru : runCfg u c = .inr cu)
    (s : Nat) (hs : s ≤ u) : exists cs : Cfg M, runCfg s c = .inr cs ∧ runCfg (u - s) cs = .inr cu := by
  have hsp := runCfg_add_dc s (u - s) c; rw [show s + (u - s) = u by omega] at hsp
  cases hrs : runCfg s c with
  | inl _ => rw [hrs, hru] at hsp; nomatch hsp
  | inr cs => rw [hrs] at hsp; dsimp only at hsp; rw [hru] at hsp; exact ⟨cs, rfl, hsp.symm⟩

private theorem runCfg_succ_dc {M : Machine} {s : Nat} {c cs cs1 : Cfg M}
    (h0 : runCfg s c = .inr cs) (h1 : runCfg (s + 1) c = .inr cs1) : cs.step = .inr cs1 := by
  have hsp := runCfg_add_dc s 1 c; rw [h0, h1] at hsp; dsimp only [runCfg] at hsp
  cases hs : cs.step with
  | inl _ => rw [hs] at hsp; nomatch hsp
  | inr c' => rw [hs] at hsp; injection hsp with heq; subst heq; rfl

-- When ALL dirty cells of `dirtyCells u c` lie inside `[L, R]` AND `forall s` in `[ta, tb)` `head(s)` is outside `[L, R]`,
-- `mutationSteps (tb - ta) ca = 0`!
private theorem zero_mut_on_exterior_seg {M : Machine} {L R : Int} :
    forall (d : Nat) (ca : Cfg M),
      (forall x : Int, x ∈ dirtyCells d ca -> L ≤ x ∧ x ≤ R) ->
      (forall v : Nat, forall cv : Cfg M, v < d -> runCfg v ca = .inr cv -> cv.head < L ∨ R < cv.head) ->
      mutationSteps d ca = 0
  | 0, _, _, _ => rfl
  | d + 1, ca, hdirty, hext => by
    dsimp only [mutationSteps]; dsimp only [dirtyCells] at hdirty
    cases hs : ca.step with
    | inl _ => rfl
    | inr ca' =>
      have hs_orig : ca.step = .inr ca' := hs
      rw [hs] at hdirty; dsimp only at hdirty ⊢
      have hout0 := hext 0 ca (Nat.succ_pos d) rfl
      by_cases hmut : ca'.tape ca.head ≠ ca.tape ca.head
      · exfalso
        rw [decide_eq_true hmut, ite_eq_left rfl] at hdirty
        have h_in := hdirty ca.head ((mem_addCell_iff _ _ _).mpr (Or.inl rfl))
        rcases hout0 with h1 | h2 <;> omega
      · rw [decide_eq_false hmut, ite_eq_right Bool.false_ne_true] at hdirty ⊢
        rw [Nat.zero_add]
        exact zero_mut_on_exterior_seg d ca' hdirty (fun v cv hv hrv => hext (v + 1) cv (Nat.succ_lt_succ hv) (by dsimp only [runCfg]; rw [hs_orig]; exact hrv))

private theorem east_excursion_dc {M : Machine} {c : Cfg M} (R : Int) (hc : c.head ≤ R) :
    forall (u : Nat) (cu : Cfg M), runCfg u c = .inr cu -> R < cu.head ->
      exists t0 : Nat, t0 < u ∧ (forall s : Nat, forall cs : Cfg M, t0 < s -> s ≤ u -> runCfg s c = .inr cs -> R < cs.head) ∧
        exists c_e1 : Cfg M, runCfg (t0 + 1) c = .inr c_e1 ∧ c_e1.head = R + 1
  | 0, _, hr, hgt => by injection hr with heq; subst heq; omega
  | u' + 1, cu, hru1, hgt => by
    obtain ⟨cu', hru', _⟩ := runCfg_prefix_dc hru1 u' (by omega)
    have hdel := step_head_delta_dc (runCfg_succ_dc hru' hru1)
    by_cases hle : cu'.head ≤ R
    · refine ⟨u', by omega, fun s cs hs1 hs2 hrs => ?_, ⟨cu, hru1, by omega⟩⟩
      have hseq : s = u' + 1 := by omega
      subst hseq; rw [hru1] at hrs; injection hrs with heq; subst heq; exact hgt
    · obtain ⟨t0, ht0, hall, c_e1, hr_e1, hhd_e1⟩ := east_excursion_dc R hc u' cu' hru' (by omega)
      refine ⟨t0, by omega, fun s cs hs1 hs2 hrs => ?_, ⟨c_e1, hr_e1, hhd_e1⟩⟩
      by_cases hsu : s ≤ u'
      · exact hall s cs hs1 hsu hrs
      · have hseq : s = u' + 1 := by omega
        subst hseq; rw [hru1] at hrs; injection hrs with heq; subst heq; exact hgt

private theorem west_excursion_dc {M : Machine} {c : Cfg M} (L : Int) (hc : L ≤ c.head) :
    forall (u : Nat) (cu : Cfg M), runCfg u c = .inr cu -> cu.head < L ->
      exists t0 : Nat, t0 < u ∧ (forall s : Nat, forall cs : Cfg M, t0 < s -> s ≤ u -> runCfg s c = .inr cs -> cs.head < L) ∧
        exists c_w1 : Cfg M, runCfg (t0 + 1) c = .inr c_w1 ∧ c_w1.head = L - 1
  | 0, _, hr, hlt => by injection hr with heq; subst heq; omega
  | u' + 1, cu, hru1, hlt => by
    obtain ⟨cu', hru', _⟩ := runCfg_prefix_dc hru1 u' (by omega)
    have hdel := step_head_delta_dc (runCfg_succ_dc hru' hru1)
    by_cases hge : L ≤ cu'.head
    · refine ⟨u', by omega, fun s cs hs1 hs2 hrs => ?_, ⟨cu, hru1, by omega⟩⟩
      have hseq : s = u' + 1 := by omega
      subst hseq; rw [hru1] at hrs; injection hrs with heq; subst heq; exact hlt
    · obtain ⟨t0, ht0, hall, c_w1, hr_w1, hhd_w1⟩ := west_excursion_dc L hc u' cu' hru' (by omega)
      refine ⟨t0, by omega, fun s cs hs1 hs2 hrs => ?_, ⟨c_w1, hr_w1, hhd_w1⟩⟩
      by_cases hsu : s ≤ u'
      · exact hall s cs hs1 hsu hrs
      · have hseq : s = u' + 1 := by omega
        subst hseq; rw [hru1] at hrs; injection hrs with heq; subst heq; exact hlt

private theorem hit_up_dc {M : Machine} {c : Cfg M} {u : Nat} {cu : Cfg M} (hru : runCfg u c = .inr cu) :
    forall (rem t_lo : Nat) (c_lo : Cfg M) (target : Int),
      t_lo + rem = u -> runCfg t_lo c = .inr c_lo -> c_lo.head ≤ target -> target ≤ cu.head ->
      exists t_hit : Nat, exists c_hit : Cfg M, t_lo ≤ t_hit ∧ t_hit ≤ u ∧ runCfg t_hit c = .inr c_hit ∧ c_hit.head = target
  | 0, t_lo, _, _, hsum, hrlo, hle1, hle2 => by
    have heq : t_lo = u := by omega
    subst heq; rw [hru] at hrlo; injection hrlo with hc; subst hc
    exact ⟨t_lo, cu, Nat.le_refl _, Nat.le_refl _, hru, by omega⟩
  | rem' + 1, t_lo, c_lo, target, hsum, hrlo, hle1, hle2 => by
    by_cases hnow : c_lo.head = target
    · exact ⟨t_lo, c_lo, Nat.le_refl _, by omega, hrlo, hnow⟩
    · obtain ⟨c_nx, hrnx, _⟩ := runCfg_prefix_dc hru (t_lo + 1) (by omega)
      have hdel := step_head_delta_dc (runCfg_succ_dc hrlo hrnx)
      obtain ⟨th, ch, h1, h2, hrh, hhd⟩ := hit_up_dc hru rem' (t_lo + 1) c_nx target (by omega) hrnx (by omega) hle2
      exact ⟨th, ch, by omega, h2, hrh, hhd⟩

private theorem hit_down_dc {M : Machine} {c : Cfg M} {u : Nat} {cu : Cfg M} (hru : runCfg u c = .inr cu) :
    forall (rem t_lo : Nat) (c_lo : Cfg M) (target : Int),
      t_lo + rem = u -> runCfg t_lo c = .inr c_lo -> target ≤ c_lo.head -> cu.head ≤ target ->
      exists t_hit : Nat, exists c_hit : Cfg M, t_lo ≤ t_hit ∧ t_hit ≤ u ∧ runCfg t_hit c = .inr c_hit ∧ c_hit.head = target
  | 0, t_lo, _, _, hsum, hrlo, hge1, hge2 => by
    have heq : t_lo = u := by omega
    subst heq; rw [hru] at hrlo; injection hrlo with hc; subst hc
    exact ⟨t_lo, cu, Nat.le_refl _, Nat.le_refl _, hru, by omega⟩
  | rem' + 1, t_lo, c_lo, target, hsum, hrlo, hge1, hge2 => by
    by_cases hnow : c_lo.head = target
    · exact ⟨t_lo, c_lo, Nat.le_refl _, by omega, hrlo, hnow⟩
    · obtain ⟨c_nx, hrnx, _⟩ := runCfg_prefix_dc hru (t_lo + 1) (by omega)
      have hdel := step_head_delta_dc (runCfg_succ_dc hrlo hrnx)
      obtain ⟨th, ch, h1, h2, hrh, hhd⟩ := hit_down_dc hru rem' (t_lo + 1) c_nx target (by omega) hrnx (by omega) hge2
      exact ⟨th, ch, by omega, h2, hrh, hhd⟩

-- Core exterior-free prefix bound: if `dirtyCells u c` is contained in `[L, R]` (`arbitrary interior
-- mutations & reversals allowed!`) AND the `T`-step run from `c` (`u <= T`) either halts or mutates
-- some cell outside `[L, R]`, then `L - (M.q + 1) <= cu.head <= R + (M.q + 1)`!
private theorem dirtyCells_zero_of_zero_mut {M : Machine} : forall (r : Nat) (cr : Cfg M),
    mutationSteps r cr = 0 -> dirtyCells r cr = []
  | 0, _, _ => rfl
  | r' + 1, cr, hm => by
    dsimp only [mutationSteps] at hm; dsimp only [dirtyCells]
    cases hs : cr.step with
    | inl _ => rfl
    | inr cr' =>
      rw [hs] at hm; dsimp only at hm ⊢
      by_cases hne : cr'.tape cr.head ≠ cr.tape cr.head
      · rw [decide_eq_true hne, ite_eq_left rfl] at hm; omega
      · rw [decide_eq_false hne, ite_eq_right Bool.false_ne_true] at hm ⊢
        exact dirtyCells_zero_of_zero_mut r' cr' (by omega)

private theorem dirtyCells_eq_of_zero_mut {M : Machine} : forall (ta rem : Nat) (c ca : Cfg M),
    runCfg ta c = .inr ca -> mutationSteps rem ca = 0 -> dirtyCells (ta + rem) c = dirtyCells ta c
  | 0, rem, c, _, rfl, hmr => by
    rw [Nat.zero_add]
    exact dirtyCells_zero_of_zero_mut rem c hmr
  | ta' + 1, rem, c, ca, hra, hmr => by
    rw [Nat.succ_add]; dsimp only [runCfg] at hra; dsimp only [dirtyCells]
    cases hs : c.step with
    | inl _ => simp [hs] at hra
    | inr c' =>
      rw [hs] at hra; dsimp only at hra ⊢
      rw [dirtyCells_eq_of_zero_mut ta' rem c' ca hra hmr]

private theorem exterior_clean_prefix_bound {M : Machine} (L R : Int) (T u : Nat)
    (c cu : Cfg M) (hblank : BlankOutsideDc L R c) (hhead : L ≤ c.head ∧ c.head ≤ R)
    (hstop : (exists b : Bool, runCfg T c = .inl b) ∨ (exists z : Int, z ∈ dirtyCells T c ∧ (z < L ∨ R < z)))
    (hu_le : u ≤ T) (hru : runCfg u c = .inr cu)
    (hin_box : forall x : Int, x ∈ dirtyCells u c -> L ≤ x ∧ x ≤ R) :
    L - ((M.q + 1 : Nat) : Int) ≤ cu.head ∧ cu.head ≤ R + ((M.q + 1 : Nat) : Int) := by
  refine ⟨?_, ?_⟩
  · refine Classical.byContradiction fun hlt_w => ?_
    obtain ⟨t0, ht0, hall_w, c_w1, hr_w1, hhd_w1⟩ := west_excursion_dc L hhead.1 u cu hru (by omega)
    have hchain_w : forall N : Nat, N ≤ M.q + 1 ->
        exists tf : Nat -> Nat, exists cf : Nat -> Cfg M,
          (forall k, k ≤ N -> t0 + 1 ≤ tf k ∧ tf k ≤ u ∧ runCfg (tf k) c = .inr (cf k) ∧ (cf k).head = L - 1 - (k : Int)) ∧
          (forall i j, i < j -> j ≤ N -> tf i < tf j) := by
      intro N; induction N with
      | zero =>
        intro _; refine ⟨fun _ => t0 + 1, fun _ => c_w1, fun k hk => ?_, fun _ _ hij hj => by omega⟩
        have hk0 : k = 0 := by omega
        subst hk0; dsimp only; exact ⟨Nat.le_refl _, by omega, hr_w1, by rw [hhd_w1]; omega⟩
      | succ N' ihN =>
        intro hN1
        obtain ⟨tf, cf, hspec, hmono⟩ := ihN (by omega)
        obtain ⟨_, hhi_N, hr_N, hhd_N⟩ := hspec N' (Nat.le_refl N')
        obtain ⟨th, ch, hth_lo, hth_hi, hrh, hhd_h⟩ :=
          hit_down_dc hru (u - tf N') (tf N') (cf N') (L - 1 - (((N' + 1 : Nat) : Int))) (by omega) hr_N (by omega) (by omega)
        have hstrict : tf N' < th := by
          by_cases heq : th = tf N'
          · subst heq; rw [hr_N] at hrh; injection hrh with hcc; subst hcc; omega
          · omega
        let tf' : Nat -> Nat := fun k => if k ≤ N' then tf k else th
        let cf' : Nat -> Cfg M := fun k => if k ≤ N' then cf k else ch
        refine ⟨tf', cf', fun k hk => ?_, fun i j hij hj => ?_⟩
        · dsimp only [tf', cf']; by_cases hkN : k ≤ N'
          · rw [ite_eq_left hkN, ite_eq_left hkN]; exact hspec k hkN
          · have hkeq : k = N' + 1 := by omega
            rw [ite_eq_right hkN, ite_eq_right hkN, hkeq]; exact ⟨by omega, hth_hi, hrh, hhd_h⟩
        · dsimp only [tf']; by_cases hjN : j ≤ N'
          · rw [ite_eq_left (by omega), ite_eq_left hjN]; exact hmono i j hij hjN
          · rw [ite_eq_left (by omega), ite_eq_right hjN]
            by_cases hiN : i = N'
            · subst hiN; exact hstrict
            · exact Nat.lt_trans (hmono i N' (by omega) (Nat.le_refl N')) hstrict
    obtain ⟨tf, cf, hspec, hmono⟩ := hchain_w (M.q + 1) (Nat.le_refl _)
    obtain ⟨i, j, hij, hj_lt, hst_eq⟩ := fn_pigeonhole_dc (K := M.q + 1) (N := M.q + 2) (by omega) (fun k => (cf k).state)
    have hti_lt_tj : tf i < tf j := hmono i j hij (by omega)
    obtain ⟨hlo_i, hhi_i, hri, hhdi⟩ := hspec i (by omega)
    obtain ⟨_, hhi_j, hrj, hhdj⟩ := hspec j (by omega)
    have hrd_ij : runCfg (tf j - tf i) (cf i) = .inr (cf j) := by
      have hsp := runCfg_add_dc (tf i) (tf j - tf i) c
      rw [show tf i + (tf j - tf i) = tf j by omega, hri] at hsp; dsimp only at hsp; rw [hrj] at hsp; exact hsp.symm
    -- `cf i` is STILL `BlankOutsideDc L R`, because `tf i <= u` and `dirtyCells u c` lies inside `[L, R]`!
    have hbl_cfi : BlankOutsideDc L R (cf i) := by
      intro pos hpos
      have hnot : pos ∉ dirtyCells u c := fun hm => by have hb := hin_box pos hm; rcases hpos with h1 | h2 <;> omega
      rw [tape_unchanged_outside_dirty u (tf i) c (cf i) pos hhi_i hri hnot]; exact hblank pos hpos
    have hmd_ij : mutationSteps (tf j - tf i) (cf i) = 0 :=
      zero_mut_on_exterior_seg (tf j - tf i) (cf i)
        (fun x hx => hin_box x (dirtyCells_mono_mem (by omega) (dirtyCells_tail_sub (tf i) (tf j - tf i) c (cf i) x hri hx)))
        (fun v cv hv hrv => Or.inl (hall_w (tf i + v) cv (by omega) (by omega) (by rw [runCfg_add_dc (tf i) v c, hri]; exact hrv)))
    have htrap := eternal_ray_trap_from hbl_cfi (d := tf j - tf i) (delta := -(((j - i : Nat) : Int)))
      (by omega) hrd_ij hmd_ij hst_eq.symm (by rw [hhdj, hhdi]; omega) (fun v cv hv hrv =>
        Or.inr ⟨hall_w (tf i + v) cv (by omega) (by omega) (by rw [runCfg_add_dc (tf i) v c, hri]; exact hrv), by omega⟩)
    have hT_ge : tf i ≤ T := by omega
    rcases hstop with ⟨b, hb⟩ | ⟨z, hz_mem, hz_out⟩
    · have hsp := runCfg_add_dc (tf i) (T - tf i) c; rw [show tf i + (T - tf i) = T by omega, hri, hb] at hsp
      exact (htrap (T - tf i)).1 b hsp.symm
    · -- Since `mutationSteps (T - tf i) (cf i) = 0`, no mutations occur after `tf i`, so `z` had to be in `dirtyCells (tf i) c` <= `dirtyCells u c`!
      have hm_rem : mutationSteps (T - tf i) (cf i) = 0 := (htrap (T - tf i)).2
      -- Prove that when `mutationSteps rem ca = 0`, `dirtyCells (ta + rem) c = dirtyCells ta c`!
      have heq_T : dirtyCells T c = dirtyCells (tf i) c := by
        have h := dirtyCells_eq_of_zero_mut (tf i) (T - tf i) c (cf i) hri hm_rem
        rwa [show tf i + (T - tf i) = T by omega] at h
      rw [heq_T] at hz_mem
      have hin := hin_box z (dirtyCells_mono_mem hhi_i hz_mem)
      rcases hz_out with h1 | h2 <;> omega
  · refine Classical.byContradiction fun hgt_e => ?_
    obtain ⟨t0, ht0, hall_e, c_e1, hr_e1, hhd_e1⟩ := east_excursion_dc R hhead.2 u cu hru (by omega)
    have hchain_e : forall N : Nat, N ≤ M.q + 1 ->
        exists tf : Nat -> Nat, exists cf : Nat -> Cfg M,
          (forall k, k ≤ N -> t0 + 1 ≤ tf k ∧ tf k ≤ u ∧ runCfg (tf k) c = .inr (cf k) ∧ (cf k).head = R + 1 + (k : Int)) ∧
          (forall i j, i < j -> j ≤ N -> tf i < tf j) := by
      intro N; induction N with
      | zero =>
        intro _; refine ⟨fun _ => t0 + 1, fun _ => c_e1, fun k hk => ?_, fun _ _ hij hj => by omega⟩
        have hk0 : k = 0 := by omega
        subst hk0; dsimp only; exact ⟨Nat.le_refl _, by omega, hr_e1, by rw [hhd_e1]; omega⟩
      | succ N' ihN =>
        intro hN1
        obtain ⟨tf, cf, hspec, hmono⟩ := ihN (by omega)
        obtain ⟨_, hhi_N, hr_N, hhd_N⟩ := hspec N' (Nat.le_refl N')
        obtain ⟨th, ch, hth_lo, hth_hi, hrh, hhd_h⟩ :=
          hit_up_dc hru (u - tf N') (tf N') (cf N') (R + 1 + (((N' + 1 : Nat) : Int))) (by omega) hr_N (by omega) (by omega)
        have hstrict : tf N' < th := by
          by_cases heq : th = tf N'
          · subst heq; rw [hr_N] at hrh; injection hrh with hcc; subst hcc; omega
          · omega
        let tf' : Nat -> Nat := fun k => if k ≤ N' then tf k else th
        let cf' : Nat -> Cfg M := fun k => if k ≤ N' then cf k else ch
        refine ⟨tf', cf', fun k hk => ?_, fun i j hij hj => ?_⟩
        · dsimp only [tf', cf']; by_cases hkN : k ≤ N'
          · rw [ite_eq_left hkN, ite_eq_left hkN]; exact hspec k hkN
          · have hkeq : k = N' + 1 := by omega
            rw [ite_eq_right hkN, ite_eq_right hkN, hkeq]; exact ⟨by omega, hth_hi, hrh, hhd_h⟩
        · dsimp only [tf']; by_cases hjN : j ≤ N'
          · rw [ite_eq_left (by omega), ite_eq_left hjN]; exact hmono i j hij hjN
          · rw [ite_eq_left (by omega), ite_eq_right hjN]
            by_cases hiN : i = N'
            · subst hiN; exact hstrict
            · exact Nat.lt_trans (hmono i N' (by omega) (Nat.le_refl N')) hstrict
    obtain ⟨tf, cf, hspec, hmono⟩ := hchain_e (M.q + 1) (Nat.le_refl _)
    obtain ⟨i, j, hij, hj_lt, hst_eq⟩ := fn_pigeonhole_dc (K := M.q + 1) (N := M.q + 2) (by omega) (fun k => (cf k).state)
    have hti_lt_tj : tf i < tf j := hmono i j hij (by omega)
    obtain ⟨_, hhi_i, hri, hhdi⟩ := hspec i (by omega)
    obtain ⟨_, hhi_j, hrj, hhdj⟩ := hspec j (by omega)
    have hrd_ij : runCfg (tf j - tf i) (cf i) = .inr (cf j) := by
      have hsp := runCfg_add_dc (tf i) (tf j - tf i) c
      rw [show tf i + (tf j - tf i) = tf j by omega, hri] at hsp; dsimp only at hsp; rw [hrj] at hsp; exact hsp.symm
    have hbl_cfi : BlankOutsideDc L R (cf i) := by
      intro pos hpos
      have hnot : pos ∉ dirtyCells u c := fun hm => by have hb := hin_box pos hm; rcases hpos with h1 | h2 <;> omega
      rw [tape_unchanged_outside_dirty u (tf i) c (cf i) pos hhi_i hri hnot]; exact hblank pos hpos
    have hmd_ij : mutationSteps (tf j - tf i) (cf i) = 0 :=
      zero_mut_on_exterior_seg (tf j - tf i) (cf i)
        (fun x hx => hin_box x (dirtyCells_mono_mem (by omega) (dirtyCells_tail_sub (tf i) (tf j - tf i) c (cf i) x hri hx)))
        (fun v cv hv hrv => Or.inr (hall_e (tf i + v) cv (by omega) (by omega) (by rw [runCfg_add_dc (tf i) v c, hri]; exact hrv)))
    have htrap := eternal_ray_trap_from hbl_cfi (d := tf j - tf i) (delta := (((j - i : Nat) : Int)))
      (by omega) hrd_ij hmd_ij hst_eq.symm (by rw [hhdj, hhdi]; omega) (fun v cv hv hrv =>
        Or.inl ⟨hall_e (tf i + v) cv (by omega) (by omega) (by rw [runCfg_add_dc (tf i) v c, hri]; exact hrv), by omega⟩)
    rcases hstop with ⟨b, hb⟩ | ⟨z, hz_mem, hz_out⟩
    · have hsp := runCfg_add_dc (tf i) (T - tf i) c; rw [show tf i + (T - tf i) = T by omega, hri, hb] at hsp
      exact (htrap (T - tf i)).1 b hsp.symm
    · have hm_rem : mutationSteps (T - tf i) (cf i) = 0 := (htrap (T - tf i)).2
      have heq_T : dirtyCells T c = dirtyCells (tf i) c := by
        have h := dirtyCells_eq_of_zero_mut (tf i) (T - tf i) c (cf i) hri hm_rem
        rwa [show tf i + (T - tf i) = T by omega] at h
      rw [heq_T] at hz_mem
      have hin := hin_box z (dirtyCells_mono_mem hhi_i hz_mem)
      rcases hz_out with h1 | h2 <;> omega

/-- Dirty-cell subset inequality, exterior tape invariance, and exterior-free penetration horizon:
(1) `dirtyCellCount T c <= mutationSteps T c`, (2) cells outside `dirtyCells T c` never change,
and (3) if all dirty cells of `dirtyCells u c` lie inside `[L, R]` (`with arbitrary unbounded
interior overwrites and head reversals!`) and the `T`-step run eventually halts or mutates
outside `[L, R]`, then `L - (M.q + 1) <= cu.head <= R + (M.q + 1)`. -/
theorem dirty_cell_subset_and_exterior_penetration_horizon {M : Machine} :
    (forall (T : Nat) (c : Cfg M), dirtyCellCount T c ≤ mutationSteps T c) ∧
    (forall (T u : Nat) (c cu : Cfg M) (i : Int),
      u ≤ T -> runCfg u c = .inr cu -> i ∉ dirtyCells T c -> cu.tape i = c.tape i) ∧
    (forall (L R : Int) (T u : Nat) (c cu : Cfg M),
      BlankOutsideDc L R c -> (L ≤ c.head ∧ c.head ≤ R) ->
      ((exists b : Bool, runCfg T c = .inl b) ∨ (exists z : Int, z ∈ dirtyCells T c ∧ (z < L ∨ R < z))) ->
      u ≤ T -> runCfg u c = .inr cu -> (forall x : Int, x ∈ dirtyCells u c -> L ≤ x ∧ x ≤ R) ->
      L - ((M.q + 1 : Nat) : Int) ≤ cu.head ∧ cu.head ≤ R + ((M.q + 1 : Nat) : Int)) :=
  ⟨dirtyCellCount_le_mut, tape_unchanged_outside_dirty, exterior_clean_prefix_bound⟩

/-! ### 2. Distinct Dirty-Cells Space Horizon (`D` Distinct Mutated Cells) -/

-- Find the VERY FIRST step `u1 < T` that mutates a cell strictly outside `[L, R]`:
private theorem exists_first_exterior_dirty {M : Machine} (L R : Int) :
    forall (T : Nat) (c : Cfg M),
      (exists z : Int, z ∈ dirtyCells T c ∧ (z < L ∨ R < z)) ->
      exists u1 : Nat, exists c1 c1' : Cfg M,
        u1 < T ∧ runCfg u1 c = .inr c1 ∧ (forall x : Int, x ∈ dirtyCells u1 c -> L ≤ x ∧ x ≤ R) ∧
        c1.step = .inr c1' ∧ c1'.tape c1.head ≠ c1.tape c1.head ∧ (c1.head < L ∨ R < c1.head) ∧
        (forall y : Int, y ∈ dirtyCells (T - (u1 + 1)) c1' -> y ∈ dirtyCells T c)
  | 0, _, ⟨_, hm, _⟩ => nomatch hm
  | T + 1, c, hex => by
    dsimp only [dirtyCells] at hex
    cases hs : c.step with
    | inl _ => rw [hs] at hex; rcases hex with ⟨_, hm, _⟩; nomatch hm
    | inr c' =>
      have hs_orig : c.step = .inr c' := hs
      rw [hs] at hex; dsimp only at hex
      by_cases hmut_ext : c'.tape c.head ≠ c.tape c.head ∧ (c.head < L ∨ R < c.head)
      · refine ⟨0, c, c', Nat.succ_pos T, rfl, ?_, hs_orig, hmut_ext.1, hmut_ext.2, fun y hy => ?_⟩
        · intro _ hm; nomatch hm
        dsimp only [dirtyCells]; rw [hs_orig]; dsimp only
        rw [decide_eq_true hmut_ext.1, ite_eq_left rfl]
        rw [show T + 1 - (0 + 1) = T by omega] at hy
        exact (mem_addCell_iff _ _ _).mpr (Or.inr hy)
      · -- Step 0 does NOT mutate outside `[L, R]`: so `hex` comes from `dirtyCells T c'`!
        have hex' : exists z : Int, z ∈ dirtyCells T c' ∧ (z < L ∨ R < z) := by
          rcases hex with ⟨z, hz_m, hz_out⟩
          by_cases hm0 : c'.tape c.head ≠ c.tape c.head
          · rw [decide_eq_true hm0, ite_eq_left rfl, mem_addCell_iff] at hz_m
            rcases hz_m with rfl | hrest
            · exfalso; exact hmut_ext ⟨hm0, hz_out⟩
            · exact ⟨z, hrest, hz_out⟩
          · rw [decide_eq_false hm0, ite_eq_right Bool.false_ne_true] at hz_m
            exact ⟨z, hz_m, hz_out⟩
        obtain ⟨u1, c1, c1', hu1, hru1, hin1, hs1, hne1, hout1, hsub1⟩ := exists_first_exterior_dirty L R T c' hex'
        refine ⟨u1 + 1, c1, c1', Nat.succ_lt_succ hu1, ?_, ?_, hs1, hne1, hout1, fun y hy => ?_⟩
        · dsimp only [runCfg]; rw [hs_orig]; exact hru1
        · intro x hx; dsimp only [dirtyCells] at hx; rw [hs_orig] at hx; dsimp only at hx
          by_cases hm0 : c'.tape c.head ≠ c.tape c.head
          · rw [decide_eq_true hm0, ite_eq_left rfl, mem_addCell_iff] at hx
            rcases hx with rfl | hrest
            · by_cases h_in_c : L ≤ c.head ∧ c.head ≤ R
              · exact h_in_c
              · exfalso; exact hmut_ext ⟨hm0, by omega⟩
            · exact hin1 x hrest
          · rw [decide_eq_false hm0, ite_eq_right Bool.false_ne_true] at hx; exact hin1 x hx
        · dsimp only [dirtyCells]; rw [hs_orig]; dsimp only
          have hyT : y ∈ dirtyCells T c' := hsub1 y (by rwa [show T + 1 - (u1 + 1 + 1) = T - (u1 + 1) by omega] at hy)
          by_cases hm0 : c'.tape c.head ≠ c.tape c.head
          · rw [decide_eq_true hm0, ite_eq_left rfl]; exact (mem_addCell_iff _ _ _).mpr (Or.inr hyT)
          · rw [decide_eq_false hm0, ite_eq_right Bool.false_ne_true]; exact hyT

-- Inductive bound parameterized by an exterior budget list `E : List Int` (`NoDup E`) containing all dirty cells outside `[L, R]`:
private theorem ext_budget_space_ind {M : Machine} : forall (K : Nat) (E : List Int),
    E.length ≤ K -> NoDup E ->
    forall (L R : Int) (T : Nat) (c : Cfg M) (b : Bool),
      BlankOutsideDc L R c -> (L ≤ c.head ∧ c.head ≤ R) -> runCfg T c = .inl b ->
      (forall z : Int, z ∈ dirtyCells T c -> (z < L ∨ R < z) -> z ∈ E) ->
      forall (u : Nat) (cu : Cfg M), u < T -> runCfg u c = .inr cu ->
        L - (((K + 1) * (M.q + 2) : Nat) : Int) ≤ cu.head ∧
        cu.head ≤ R + (((K + 1) * (M.q + 2) : Nat) : Int)
  | 0, E, hlen0, _, L, R, T, c, b, hblank, hhead, hhalt, hcov, u, cu, hu, hru => by
    have hE_nil : E = [] := by cases E with | nil => rfl | cons _ _ => dsimp only [List.length] at hlen0; omega
    subst hE_nil
    have hin_all : forall x : Int, x ∈ dirtyCells u c -> L ≤ x ∧ x ≤ R := by
      intro x hx
      have hxT := dirtyCells_mono_mem (by omega : u ≤ T) hx
      by_cases hin : L ≤ x ∧ x ≤ R
      · exact hin
      · exfalso; exact nomatch (hcov x hxT (by omega))
    have hpen := exterior_clean_prefix_bound L R T u c cu hblank hhead (Or.inl ⟨b, hhalt⟩) (by omega) hru hin_all
    rw [Nat.zero_add, Nat.one_mul]; omega
  | K + 1, E, hlen1, hndE, L, R, T, c, b, hblank, hhead, hhalt, hcov, u, cu, hu, hru => by
    let S : Int := ((M.q + 2 : Nat) : Int)
    have hmul_S : forall a : Nat, (((a * (M.q + 2) : Nat) : Int)) = (a : Int) * S := by
      intro a; induction a with
      | zero => simp
      | succ a' iha =>
        rw [Nat.succ_mul, show (((a' * (M.q + 2) + (M.q + 2) : Nat) : Int)) = (((a' * (M.q + 2) : Nat) : Int)) + S by dsimp only [S]; omega,
            iha, show (((a' + 1 : Nat) : Int)) = (a' : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    by_cases hex : exists z : Int, z ∈ dirtyCells T c ∧ (z < L ∨ R < z)
    · obtain ⟨u1, c1, c1', hu1, hru1, hin1, hs1, hne1, hout1, hsub1⟩ := exists_first_exterior_dirty L R T c hex
      have hc1_pen := exterior_clean_prefix_bound L R T u1 c c1 hblank hhead (Or.inl ⟨b, hhalt⟩) (by omega) hru1 hin1
      by_cases hu_le1 : u ≤ u1
      · have hu_pen := exterior_clean_prefix_bound L R T u c cu hblank hhead (Or.inl ⟨b, hhalt⟩) (by omega) hru
          (fun x hx => hin1 x (dirtyCells_mono_mem hu_le1 hx))
        have hKS : S ≤ (((K + 1 + 1) * (M.q + 2) : Nat) : Int) := by
          rw [hmul_S (K + 1 + 1)]; have : 1 * S ≤ (((K + 1 + 1 : Nat) : Int)) * S := Int.mul_le_mul_of_nonneg_right (by omega) (by dsimp only [S]; omega); omega
        dsimp only [S] at hKS; omega
      · -- `c1.head` is in `dirtyCells T c` AND outside `[L, R]`, hence `c1.head ∈ E`! Erase `c1.head` from `E`!
        have hhd_in_T : c1.head ∈ dirtyCells T c := by
          have h1 : c1.head ∈ dirtyCells 1 c1 := by dsimp only [dirtyCells]; rw [hs1]; dsimp only; rw [decide_eq_true hne1, ite_eq_left rfl]; exact (mem_addCell_iff _ _ _).mpr (Or.inl rfl)
          exact dirtyCells_mono_mem (by omega : u1 + 1 ≤ T) (dirtyCells_tail_sub u1 1 c c1 c1.head hru1 h1)
        have hhd_in_E : c1.head ∈ E := hcov c1.head hhd_in_T hout1
        let E' : List Int := E.filter (fun y => decide (y ≠ c1.head))
        have hlen_E' : E'.length ≤ K := by dsimp only [E']; have hlt := filter_erase_lt_dc E c1.head hhd_in_E; omega
        have hnd_E' : NoDup E' := by
          have hfilt_nd : forall (xs : List Int), NoDup xs -> NoDup (xs.filter (fun y => decide (y ≠ c1.head))) := by
            intro xs; induction xs with
            | nil => intro _; trivial
            | cons x xs' ih =>
              intro ⟨hnx, hnd'⟩; dsimp only [List.filter]
              by_cases hx_ne : x ≠ c1.head
              · rw [decide_eq_true hx_ne]; dsimp only [NoDup]
                exact ⟨fun hm => hnx (List.mem_filter.mp hm).1, ih hnd'⟩
              · rw [decide_eq_false hx_ne]; exact ih hnd'
          exact hfilt_nd E hndE
        have hr_u1_1 : runCfg (u1 + 1) c = .inr c1' := by rw [runCfg_add_dc u1 1 c, hru1]; dsimp only [runCfg]; rw [hs1]
        have hc1'_del := step_head_delta_dc hs1
        have hc1'_hd : L - S ≤ c1'.head ∧ c1'.head ≤ R + S := by dsimp only [S]; omega
        have hc1'_bl : BlankOutsideDc (L - S) (R + S) c1' := by
          intro i hi
          have hne_c1 : i ≠ c1.head := by
            rcases hi with h1 | h2
            · dsimp only [S] at h1; omega
            · dsimp only [S] at h2; omega
          rw [step_tape_outside_dc hs1 i hne_c1]
          have hnot_u1 : i ∉ dirtyCells u1 c := fun hm => by
            have hb := hin1 i hm
            rcases hi with h1 | h2
            · dsimp only [S] at h1; omega
            · dsimp only [S] at h2; omega
          rw [tape_unchanged_outside_dirty u1 u1 c c1 i (Nat.le_refl _) hru1 hnot_u1]
          refine hblank i ?_
          rcases hi with h1 | h2
          · exact Or.inl (by dsimp only [S] at h1; omega)
          · exact Or.inr (by dsimp only [S] at h2; omega)
        have hhalt' : runCfg (T - (u1 + 1)) c1' = .inl b := by
          have hsp := runCfg_add_dc (u1 + 1) (T - (u1 + 1)) c
          rw [show u1 + 1 + (T - (u1 + 1)) = T by omega, hr_u1_1, hhalt] at hsp; exact hsp.symm
        have hru' : runCfg (u - (u1 + 1)) c1' = .inr cu := by
          have hsp := runCfg_add_dc (u1 + 1) (u - (u1 + 1)) c
          rw [show u1 + 1 + (u - (u1 + 1)) = u by omega, hr_u1_1, hru] at hsp; exact hsp.symm
        have hcov' : forall z : Int, z ∈ dirtyCells (T - (u1 + 1)) c1' -> (z < L - S ∨ R + S < z) -> z ∈ E' := by
          intro z hz_m hz_out'
          have hz_out0 : z < L ∨ R < z := by
            rcases hz_out' with h1 | h2
            · exact Or.inl (by dsimp only [S] at h1; omega)
            · exact Or.inr (by dsimp only [S] at h2; omega)
          have hz_E : z ∈ E := hcov z (hsub1 z hz_m) hz_out0
          have hz_ne : z ≠ c1.head := by
            rcases hz_out' with h1 | h2
            · dsimp only [S] at h1; omega
            · dsimp only [S] at h2; omega
          exact List.mem_filter.mpr ⟨hz_E, decide_eq_true hz_ne⟩
        have ih := ext_budget_space_ind K E' hlen_E' hnd_E' (L - S) (R + S) (T - (u1 + 1)) c1' b hc1'_bl hc1'_hd hhalt' hcov' (u - (u1 + 1)) cu (by omega) hru'
        have hL_eq : (L - S) - (((K + 1) * (M.q + 2) : Nat) : Int) = L - (((K + 1 + 1) * (M.q + 2) : Nat) : Int) := by
          rw [hmul_S (K + 1), hmul_S (K + 1 + 1), show (((K + 1 + 1 : Nat) : Int)) = (((K + 1 : Nat) : Int)) + 1 by omega, Int.add_mul, Int.one_mul]; omega
        have hR_eq : (R + S) + (((K + 1) * (M.q + 2) : Nat) : Int) = R + (((K + 1 + 1) * (M.q + 2) : Nat) : Int) := by
          rw [hmul_S (K + 1), hmul_S (K + 1 + 1), show (((K + 1 + 1 : Nat) : Int)) = (((K + 1 : Nat) : Int)) + 1 by omega, Int.add_mul, Int.one_mul]; omega
        rw [hL_eq, hR_eq] at ih; exact ih
    · -- Zero exterior dirty cells!
      have hin_all : forall x : Int, x ∈ dirtyCells u c -> L ≤ x ∧ x ≤ R := by
        intro x hx; by_cases hin : L ≤ x ∧ x ≤ R
        · exact hin
        · exfalso; exact hex ⟨x, dirtyCells_mono_mem (by omega) hx, by omega⟩
      have hpen := exterior_clean_prefix_bound L R T u c cu hblank hhead (Or.inl ⟨b, hhalt⟩) (by omega) hru hin_all
      have hKS : S ≤ (((K + 1 + 1) * (M.q + 2) : Nat) : Int) := by
        rw [hmul_S (K + 1 + 1)]; have : 1 * S ≤ (((K + 1 + 1 : Nat) : Int)) * S := Int.mul_le_mul_of_nonneg_right (by omega) (by dsimp only [S]; omega); omega
      dsimp only [S] at hKS; omega

private theorem lt_two_pow_bitLen_dc : forall n : Nat, n < 2 ^ bitLen n
  | 0 => by rw [bitLen]; decide
  | n + 1 => by
    rw [bitLen]; simp only [Nat.succ_ne_zero, ↓reduceDIte]
    have ih := lt_two_pow_bitLen_dc ((n + 1) / 2)
    rw [Nat.add_comm 1 _, Nat.pow_succ]; have := Nat.div_add_mod (n + 1) 2; omega

private theorem init_blank_dc (M : Machine) (n : Nat) : BlankOutsideDc 0 (bitLen n : Int) (M.init n) := by
  intro i hi; dsimp only [Machine.init]
  have hnot : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := by
    rintro ⟨_, hp⟩; rcases hi with hlt | hgt
    · omega
    · have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : bitLen n ≤ i.toNat)
      have h3 := lt_two_pow_bitLen_dc n; omega
  rw [ite_eq_right hnot]

/-- Distinct dirty-cells space horizon: every halting run `M.run n T = .inl b` with
`D := dirtyCellCount T (M.init n)` distinct ever-mutated cells stays inside
`[-(D + 1) * (M.q + 2), bitLen n + (D + 1) * (M.q + 2)]`, regardless of how many times those
`D` cells are overwritten or how many head reversals occur. -/
theorem distinct_dirty_cells_space_horizon (M : Machine) (n T : Nat) (b : Bool)
    (hhalt : M.run n T = .inl b) :
    let D := dirtyCellCount T (M.init n)
    forall (u : Nat) (cu : Cfg M), u < T -> runCfg u (M.init n) = .inr cu ->
      -(((D + 1) * (M.q + 2) : Nat) : Int) ≤ cu.head ∧
      cu.head ≤ (bitLen n : Int) + (((D + 1) * (M.q + 2) : Nat) : Int) := by
  dsimp only
  intro u cu hu hru
  have hrun : runCfg T (M.init n) = .inl b := by rwa [← runCfg_machine_dc]
  have hbd := ext_budget_space_ind (dirtyCellCount T (M.init n)) (dirtyCells T (M.init n)) (Nat.le_refl _)
    (dirtyCells_nodup T (M.init n)) 0 (bitLen n : Int) T (M.init n) b (init_blank_dc M n)
    (by dsimp only [Machine.init]; omega) hrun (fun _ hz _ => hz) u cu hu hru
  omega

/-! ### 3. Exponential Workspace-State Runtime Bound (`(M.q + 1) * W_D * (M.s + 3)^D`) -/

private theorem pairFin_inj_dc {A B : Nat} {a1 a2 : Fin A} {b1 b2 : Fin B}
    (heq : pairFin a1 b1 = pairFin a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hval : a1.val * B + b1.val = a2.val * B + b2.val := congrArg Fin.val heq
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) b1.isLt
  have ha : a1.val = a2.val := by
    by_cases hlt : a1.val < a2.val
    · have hm := Nat.mul_le_mul_right B (by omega : a1.val + 1 ≤ a2.val)
      rw [Nat.add_mul, Nat.one_mul] at hm; have := b1.isLt; omega
    · by_cases hgt : a2.val < a1.val
      · have hm := Nat.mul_le_mul_right B (by omega : a2.val + 1 ≤ a1.val)
        rw [Nat.add_mul, Nat.one_mul] at hm; have := b2.isLt; omega
      · omega
  have hb : b1.val = b2.val := by rw [ha] at hval; omega
  exact ⟨Fin.ext ha, Fin.ext hb⟩

private theorem pow_pos_dc {B : Nat} (hB : 0 < B) : forall k : Nat, 0 < B ^ k
  | 0 => Nat.one_pos
  | k + 1 => by rw [Nat.pow_succ]; exact Nat.mul_pos (pow_pos_dc hB k) hB

private def encodeTapeOn {M : Machine} (c : Cfg M) : (S : List Int) -> Fin ((M.s + 3) ^ S.length)
  | [] => ⟨0, Nat.one_pos⟩
  | x :: xs =>
    ⟨(pairFin (c.tape x) (encodeTapeOn c xs)).val,
      Nat.lt_of_lt_of_eq (pairFin (c.tape x) (encodeTapeOn c xs)).isLt
        (by dsimp only [List.length]; rw [Nat.pow_succ, Nat.mul_comm])⟩

private theorem encodeTapeOn_inj {M : Machine} {c1 c2 : Cfg M} :
    forall (S : List Int), encodeTapeOn c1 S = encodeTapeOn c2 S -> forall x : Int, x ∈ S -> c1.tape x = c2.tape x
  | [], _, _, hm => nomatch hm
  | x :: xs, heq, z, hz => by
    have hval0 := congrArg Fin.val heq
    dsimp only [encodeTapeOn] at hval0
    obtain ⟨hx_eq, hxs_eq⟩ := pairFin_inj_dc (Fin.ext hval0)
    cases hz with
    | head => exact hx_eq
    | tail _ htl => exact encodeTapeOn_inj xs hxs_eq z htl

private theorem activeSteps_le_T_dc {M : Machine} : forall (T : Nat) (c : Cfg M), activeSteps T c ≤ T
  | 0, _ => Nat.le_refl 0
  | T + 1, c => by
    dsimp only [activeSteps]
    cases c.step with
    | inl _ => dsimp only; omega
    | inr c' => dsimp only; have := activeSteps_le_T_dc T c'; omega

private theorem runCfg_alive_le_active {M : Machine} : forall (T u : Nat) (c : Cfg M),
    u ≤ activeSteps T c -> exists cu : Cfg M, runCfg u c = .inr cu
  | _, 0, c, _ => ⟨c, rfl⟩
  | 0, u + 1, _, h => by dsimp only [activeSteps] at h; omega
  | T + 1, u + 1, c, h => by
    dsimp only [activeSteps] at h; dsimp only [runCfg]
    cases hs : c.step with
    | inl _ => rw [hs] at h; dsimp only at h; omega
    | inr c' => rw [hs] at h; dsimp only at h; exact runCfg_alive_le_active T u c' (by omega)

private theorem loop_forever_of_repeat {M : Machine} {c cr : Cfg M} {a d : Nat}
    (hd : 1 ≤ d) (hra : runCfg a c = .inr cr) (hrd : runCfg d cr = .inr cr) :
    forall K : Nat, exists cK : Cfg M, runCfg K c = .inr cK := by
  have hpump : forall m : Nat, runCfg (a + m * d) c = .inr cr := by
    intro m; induction m with
    | zero => rw [Nat.zero_mul, Nat.add_zero]; exact hra
    | succ m' ih => rw [Nat.succ_mul, ← Nat.add_assoc, runCfg_add_dc (a + m' * d) d c, ih]; exact hrd
  intro K
  have hle : K ≤ a + (K + 1) * d := by have := Nat.mul_le_mul_left (K + 1) hd; omega
  obtain ⟨cK, hrcK, _⟩ := runCfg_prefix_dc (hpump (K + 1)) K hle
  exact ⟨cK, hrcK⟩

/-- Exponential workspace-state runtime upper bound: every halting run `M.run n T = .inl b` with
`D := dirtyCellCount T (M.init n)` distinct ever-mutated cells satisfies
`activeSteps T (M.init n) < (M.q + 1) * (bitLen n + 1 + 2 * (D + 1) * (M.q + 2)) * (M.s + 3) ^ D`. -/
theorem dirty_workspace_exponential_runtime_upper_bound (M : Machine) (n T : Nat) (b : Bool)
    (hhalt : M.run n T = .inl b) :
    let D := dirtyCellCount T (M.init n)
    activeSteps T (M.init n) < (M.q + 1) * (bitLen n + 1 + 2 * (D + 1) * (M.q + 2)) * (M.s + 3) ^ D := by
  dsimp only
  have hrun : runCfg T (M.init n) = .inl b := by rwa [← runCfg_machine_dc]
  have hhalt_pos : 1 ≤ T := by cases T with | zero => nomatch hrun | succ t' => omega
  let S_list := dirtyCells T (M.init n)
  let D := dirtyCellCount T (M.init n)
  have hS_len : S_list.length = D := rfl
  let pad : Nat := (D + 1) * (M.q + 2)
  let L_box : Int := -(pad : Int)
  let W : Nat := bitLen n + 1 + 2 * pad
  have hW_eq : W = bitLen n + 1 + 2 * (D + 1) * (M.q + 2) := by dsimp only [W, pad]; rw [Nat.mul_assoc]
  let A_act := activeSteps T (M.init n)
  -- notice `A_act < T` since `runCfg T (M.init n) = .inl b` (`at u = A_act, it is still .inr, and at A_act + 1 it halts!`):
  have hA_lt_T : A_act < T := by
    have hle := activeSteps_le_T_dc T (M.init n)
    by_cases heq : A_act = T
    · obtain ⟨cA, hrcA⟩ := runCfg_alive_le_active T A_act (M.init n) (Nat.le_refl _)
      rw [heq, hrun] at hrcA; nomatch hrcA
    · omega
  -- Build encoder for each `u <= A_act` (`A_act + 1` steps: `0, 1, ..., A_act`):
  have hbox_idx : forall (u0 : Nat) (cu0 : Cfg M), u0 < T -> runCfg u0 (M.init n) = .inr cu0 -> (cu0.head - L_box).toNat < W := by
    intro u0 cu0 hu0 hru0
    have hb := distinct_dirty_cells_space_horizon M n T b hhalt u0 cu0 hu0 hru0
    change -(pad : Int) ≤ cu0.head ∧ cu0.head ≤ (bitLen n : Int) + (pad : Int) at hb
    dsimp only [L_box, W]; omega
  let Cap : Nat := ((M.q + 1) * W) * (M.s + 3) ^ S_list.length
  refine Classical.byContradiction fun hge => ?_
  have hCap_lt : Cap < A_act + 1 := by
    dsimp only [Cap]; rw [hS_len, hW_eq]; dsimp only [A_act, D] at hge ⊢; omega
  let encStep : Nat -> Fin Cap := fun u =>
    if hu : u ≤ A_act then
      match hru : runCfg u (M.init n) with
      | .inl b' => absurd hru (by obtain ⟨cu, hcu⟩ := runCfg_alive_le_active T u (M.init n) hu; rw [hcu]; intro h; nomatch h)
      | .inr cu =>
        pairFin (pairFin cu.state ⟨(cu.head - L_box).toNat, hbox_idx u cu (by omega) hru⟩) (encodeTapeOn cu S_list)
    else ⟨0, by dsimp only [Cap]; exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by dsimp only [W]; omega)) (pow_pos_dc (by omega) _)⟩
  obtain ⟨i, j, hij, hj_lt, henc_eq⟩ := fn_pigeonhole_dc hCap_lt encStep
  have hi_le : i ≤ A_act := by omega
  have hj_le : j ≤ A_act := by omega
  obtain ⟨ci, hrci⟩ := runCfg_alive_le_active T i (M.init n) hi_le
  obtain ⟨cj, hrcj⟩ := runCfg_alive_le_active T j (M.init n) hj_le
  have henc_i : encStep i = pairFin (pairFin ci.state ⟨(ci.head - L_box).toNat, hbox_idx i ci (by omega) hrci⟩) (encodeTapeOn ci S_list) := by
    dsimp only [encStep]; split
    · split
      · next b' hb' => rw [hrci] at hb'; nomatch hb'
      · next cu' hcu' => rw [hrci] at hcu'; injection hcu' with h; subst h; rfl
    · next h_out => exact absurd hi_le h_out
  have henc_j : encStep j = pairFin (pairFin cj.state ⟨(cj.head - L_box).toNat, hbox_idx j cj (by omega) hrcj⟩) (encodeTapeOn cj S_list) := by
    dsimp only [encStep]; split
    · split
      · next b' hb' => rw [hrcj] at hb'; nomatch hb'
      · next cu' hcu' => rw [hrcj] at hcu'; injection hcu' with h; subst h; rfl
    · next h_out => exact absurd hj_le h_out
  rw [henc_i, henc_j] at henc_eq
  obtain ⟨hp_sh, hp_tp⟩ := pairFin_inj_dc henc_eq
  obtain ⟨hst_eq, hhd_fin_eq⟩ := pairFin_inj_dc hp_sh
  have hbi := distinct_dirty_cells_space_horizon M n T b hhalt i ci (by omega) hrci
  have hbj := distinct_dirty_cells_space_horizon M n T b hhalt j cj (by omega) hrcj
  have hhd_eq : ci.head = cj.head := by
    have hv : (ci.head - L_box).toNat = (cj.head - L_box).toNat := congrArg Fin.val hhd_fin_eq
    change -(pad : Int) ≤ ci.head ∧ ci.head ≤ (bitLen n : Int) + (pad : Int) at hbi
    change -(pad : Int) ≤ cj.head ∧ cj.head ≤ (bitLen n : Int) + (pad : Int) at hbj
    dsimp only [L_box] at hv; omega
  have htp_eq : ci.tape = cj.tape := by
    funext x
    by_cases hxS : x ∈ S_list
    · exact encodeTapeOn_inj S_list hp_tp x hxS
    · rw [tape_unchanged_outside_dirty T i (M.init n) ci x (by omega) hrci hxS,
          tape_unchanged_outside_dirty T j (M.init n) cj x (by omega) hrcj hxS]
  have hcfg_eq : ci = cj := by cases ci; cases cj; dsimp only at hst_eq hhd_eq htp_eq; subst hst_eq hhd_eq htp_eq; rfl
  subst hcfg_eq
  have hrd_ij : runCfg (j - i) ci = .inr ci := by
    have hsp := runCfg_add_dc i (j - i) (M.init n)
    rw [show i + (j - i) = j by omega, hrci] at hsp; dsimp only at hsp; rw [hrcj] at hsp; exact hsp.symm
  obtain ⟨cT, hrcT⟩ := loop_forever_of_repeat (by omega : 1 ≤ j - i) hrci hrd_ij T
  rw [hrun] at hrcT; nomatch hrcT

/-! ### 4. Bounded Dirty Cells Imply `O(log n)` Runtime & Unbounded Workspace Under `Problem3Robust` -/

private theorem halts_in_active_dc {M : Machine} : forall (T : Nat) (c : Cfg M) (b : Bool),
    runCfg T c = .inl b -> runCfg (activeSteps T c + 1) c = .inl b
  | 0, _, _, h => nomatch h
  | T + 1, c, b, h => by
    dsimp only [runCfg] at h; dsimp only [activeSteps, runCfg]
    cases hs : c.step with
    | inl _ => rw [hs] at h; exact h
    | inr c' =>
      rw [hs] at h; dsimp only at h ⊢
      rw [show 1 + activeSteps T c' = activeSteps T c' + 1 by omega]
      exact halts_in_active_dc T c' b h

private theorem two_pow_bitLen_pred_dc : forall n : Nat, 1 ≤ n -> 2 ^ (bitLen n - 1) ≤ n
  | 0, h => by omega
  | 1, _ => by rw [bitLen]; simp [bitLen]
  | n + 2, _ => by
    rw [bitLen]; simp only [show n + 2 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    have ih := two_pow_bitLen_pred_dc ((n + 2) / 2) (by omega)
    have hpos : 1 ≤ bitLen ((n + 2) / 2) := by rw [bitLen]; simp only [show (n + 2) / 2 ≠ 0 by omega, ↓reduceDIte]; omega
    have hm := Nat.mul_le_mul_left 2 ih
    have hp : 2 * 2 ^ (bitLen ((n + 2) / 2) - 1) = 2 ^ bitLen ((n + 2) / 2) := by
      conv => rhs; rw [show bitLen ((n + 2) / 2) = (bitLen ((n + 2) / 2) - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hm; have := Nat.div_add_mod (n + 2) 2; omega

private theorem poly_bitLen_le_dc (A D k : Nat) :
    exists N : Nat, forall n : Nat, N ≤ n -> (A * bitLen n + D) ^ k ≤ n := by
  rcases k with _ | k'
  · exact ⟨1, fun n hn => by simpa using hn⟩
  · have hsq_pow : forall v : Nat, 6 ≤ v -> (v + 2) * (v + 2) ≤ 2 ^ v := by
      intro v; induction v with
      | zero => intro h; omega
      | succ u ih =>
        intro hu; by_cases hu6 : u = 5
        · subst hu6; decide
        · have ihu := ih (by omega)
          have hexp : (u + 1 + 2) * (u + 1 + 2) = (u + 2) * (u + 2) + (2 * u + 5) := by
            rw [show u + 1 + 2 = (u + 2) + 1 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
          have h2u : 2 * u + 5 ≤ (u + 2) * (u + 2) := by rw [Nat.add_mul, Nat.mul_add]; omega
          rw [Nat.pow_succ, hexp]; omega
    let K1 := k' + 1
    have hK1_pos : 0 < K1 := Nat.succ_pos k'
    let C := A + D + 1
    let M_exp := K1 * (6 + C * (K1 + 2))
    refine ⟨2 ^ (M_exp + 1), fun n hn => ?_⟩
    have hn1 : 1 ≤ n := by have := Nat.two_pow_pos (M_exp + 1); omega
    have hm_ge : M_exp ≤ bitLen n - 1 := by
      have hlt := lt_two_pow_bitLen_dc n
      have hgt : M_exp + 1 < bitLen n := by
        refine Classical.byContradiction fun hle => ?_
        have hp : 2 ^ bitLen n ≤ 2 ^ (M_exp + 1) := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : bitLen n ≤ M_exp + 1)
        have h_abs : n < n := Nat.lt_of_lt_of_le hlt (Nat.le_trans hp hn); omega
      omega
    let u := bitLen n - 1
    have hu_n : 2 ^ u ≤ n := two_pow_bitLen_pred_dc n hn1
    have hbl_pos : 1 ≤ bitLen n := by
      have hlt := lt_two_pow_bitLen_dc n
      by_cases h0 : bitLen n = 0
      · rw [h0] at hlt; omega
      · omega
    have hbl_eq : bitLen n = u + 1 := by dsimp only [u]; omega
    let v := u / K1
    have hv_ge : 6 + C * (K1 + 2) ≤ v := by
      have h1 : K1 * (6 + C * (K1 + 2)) ≤ u := hm_ge
      have hdiv := Nat.div_add_mod u K1; have hmod := Nat.mod_lt u hK1_pos
      refine Classical.byContradiction fun hlt => ?_
      have hm2 := Nat.mul_le_mul_left K1 (by omega : u / K1 + 1 ≤ 6 + C * (K1 + 2))
      rw [Nat.mul_add, Nat.mul_one] at hm2; dsimp only [v] at *; omega
    have hsq := hsq_pow v (by omega)
    have hu_lt : u < K1 * (v + 1) := by
      have hdiv := Nat.div_add_mod u K1; have hmod := Nat.mod_lt u hK1_pos
      rw [Nat.mul_add, Nat.mul_one]; dsimp only [v]; omega
    have hlin1 : A * (u + 1) + D ≤ C * (K1 * (v + 1) + 2) := by
      have h1 : A * (u + 1) + D ≤ C * (u + 2) := by
        have ha : A * (u + 1) ≤ A * (u + 2) := Nat.mul_le_mul_left A (by omega)
        have hd : D * 1 ≤ D * (u + 2) := Nat.mul_le_mul_left D (by omega)
        dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_left C (by omega))
    have hlin2 : C * (K1 * (v + 1) + 2) ≤ (v + 2) * (v + 2) := by
      have hk1 : K1 * (v + 1) ≤ K1 * (v + 2) := Nat.mul_le_mul_left K1 (by omega)
      have h3 : K1 * (v + 1) + 2 ≤ (K1 + 2) * (v + 2) := by rw [Nat.add_mul K1 2 (v + 2)]; omega
      have h4 := Nat.mul_le_mul_left C h3
      rw [← Nat.mul_assoc] at h4
      exact Nat.le_trans h4 (Nat.mul_le_mul_right (v + 2) (by omega : C * (K1 + 2) ≤ v + 2))
    have hbase : A * bitLen n + D ≤ 2 ^ v := by rw [hbl_eq]; exact Nat.le_trans hlin1 (Nat.le_trans hlin2 hsq)
    have hpow1 : (A * bitLen n + D) ^ K1 ≤ (2 ^ v) ^ K1 := Nat.pow_le_pow_left hbase K1
    have hpow2 : (2 ^ v) ^ K1 = 2 ^ (v * K1) := (Nat.pow_mul 2 v K1).symm
    have hvk_le : v * K1 ≤ u := by have := Nat.div_add_mod u K1; rw [Nat.mul_comm]; dsimp only [v]; omega
    exact Nat.le_trans hpow1 (by rw [hpow2]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hvk_le) hu_n)

/-- Bounded distinct dirty cells imply `O(log n)` runtime (even under unbounded overwrites and
head reversals), so under `Problem3Robust` (and `Problem3`) `dirtyCellCount` is unbounded. -/
theorem bounded_dirty_cells_logarithmic_time_and_unbounded_workspace :
    (forall (M : Machine) (f : Nat -> Bool) (T : Nat -> Nat) (B : Nat),
      Computes M f T -> (forall n : Nat, dirtyCellCount (T n) (M.init n) ≤ B) ->
      forall n : Nat, activeSteps (T n) (M.init n) < (M.q + 1) * (bitLen n + 1 + 2 * (B + 1) * (M.q + 2)) * (M.s + 3) ^ B) ∧
    (Problem3Robust -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall (B N : Nat), exists n : Nat, N ≤ n ∧ B < dirtyCellCount (T n) (M.init n)) ∧
    (Problem3 -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall (B N : Nat), exists n : Nat, N ≤ n ∧ B < dirtyCellCount (T n) (M.init n)) := by
  have hpart1 : forall (M : Machine) (f : Nat -> Bool) (T : Nat -> Nat) (B : Nat),
      Computes M f T -> (forall n : Nat, dirtyCellCount (T n) (M.init n) ≤ B) ->
      forall n : Nat, activeSteps (T n) (M.init n) < (M.q + 1) * (bitLen n + 1 + 2 * (B + 1) * (M.q + 2)) * (M.s + 3) ^ B := by
    intro M f T B hcomp hB n
    have hexp := dirty_workspace_exponential_runtime_upper_bound M n (T n) (f n) (hcomp n)
    dsimp only at hexp
    have hbn : dirtyCellCount (T n) (M.init n) ≤ B := hB n
    have hw_le : bitLen n + 1 + 2 * (dirtyCellCount (T n) (M.init n) + 1) * (M.q + 2) ≤ bitLen n + 1 + 2 * (B + 1) * (M.q + 2) := by
      have := Nat.mul_le_mul_right (M.q + 2) (Nat.mul_le_mul_left 2 (by omega : dirtyCellCount (T n) (M.init n) + 1 ≤ B + 1)); omega
    have hp_le : (M.s + 3) ^ dirtyCellCount (T n) (M.init n) ≤ (M.s + 3) ^ B := Nat.pow_le_pow_right (by omega) hbn
    exact Nat.lt_of_lt_of_le hexp (Nat.mul_le_mul (Nat.mul_le_mul_left (M.q + 1) hw_le) hp_le)
  have hpart2 : Problem3Robust -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall (B N : Nat), exists n : Nat, N ≤ n ∧ B < dirtyCellCount (T n) (M.init n) := by
    intro hp3r M T hcomp B N
    refine Classical.byContradiction fun hno => ?_
    have htail_B : forall n : Nat, N ≤ n -> dirtyCellCount (T n) (M.init n) ≤ B := by
      intro n hn; by_cases hgt : B < dirtyCellCount (T n) (M.init n)
      · exfalso; exact hno ⟨n, hn, hgt⟩
      · omega
    let T_tight : Nat -> Nat := fun n => activeSteps (T n) (M.init n) + 1
    have hcomp_tight : Computes M center T_tight := by
      intro n; dsimp only [T_tight]; rw [runCfg_machine_dc]
      exact halts_in_active_dc (T n) (M.init n) (center n) (by rw [← runCfg_machine_dc]; exact hcomp n)
    let P_B : Nat := (M.s + 3) ^ B
    let A_lin : Nat := (M.q + 1) * P_B
    let D_lin : Nat := (M.q + 1) * (1 + 2 * (B + 1) * (M.q + 2)) * P_B + 1
    refine hp3r ⟨M, T_tight, hcomp_tight, fun k => ?_⟩
    obtain ⟨N_poly, hpoly⟩ := poly_bitLen_le_dc A_lin D_lin k
    refine ⟨N + N_poly, fun n hn => ?_⟩
    have hexp := dirty_workspace_exponential_runtime_upper_bound M n (T n) (center n) (hcomp n)
    dsimp only at hexp
    have hbn : dirtyCellCount (T n) (M.init n) ≤ B := htail_B n (by omega)
    have hw_le : bitLen n + 1 + 2 * (dirtyCellCount (T n) (M.init n) + 1) * (M.q + 2) ≤ bitLen n + 1 + 2 * (B + 1) * (M.q + 2) := by
      have := Nat.mul_le_mul_right (M.q + 2) (Nat.mul_le_mul_left 2 (by omega : dirtyCellCount (T n) (M.init n) + 1 ≤ B + 1)); omega
    have hp_le : (M.s + 3) ^ dirtyCellCount (T n) (M.init n) ≤ P_B := Nat.pow_le_pow_right (by omega) hbn
    have hlt_B := Nat.lt_of_lt_of_le hexp (Nat.mul_le_mul (Nat.mul_le_mul_left (M.q + 1) hw_le) hp_le)
    have hrw : (M.q + 1) * (bitLen n + 1 + 2 * (B + 1) * (M.q + 2)) * P_B + 1 = A_lin * bitLen n + D_lin := by
      dsimp only [A_lin, D_lin]
      rw [show bitLen n + 1 + 2 * (B + 1) * (M.q + 2) = bitLen n + (1 + 2 * (B + 1) * (M.q + 2)) by omega,
          Nat.mul_add (M.q + 1) (bitLen n), Nat.add_mul ((M.q + 1) * bitLen n),
          Nat.mul_assoc (M.q + 1) (bitLen n) P_B, Nat.mul_comm (bitLen n) P_B, ← Nat.mul_assoc (M.q + 1) P_B (bitLen n), Nat.add_assoc]
    have ht_le : T_tight n ≤ A_lin * bitLen n + D_lin := by dsimp only [T_tight]; omega
    exact Nat.le_trans (Nat.pow_le_pow_left ht_le k) (hpoly n (by omega))
  refine ⟨hpart1, hpart2, fun hp3 => hpart2 (problem3Robust_of_problem3 hp3)⟩

/-! ### 5. Asymptotically Tight `Omega(log n)` Distinct-Dirty-Cells Lower Bound Under `Problem3` -/

private theorem succ_le_pow_succ_base {B : Nat} (hB : 3 ≤ B) : forall d : Nat, d + 1 ≤ B ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => by
    have ih := succ_le_pow_succ_base hB d
    rw [Nat.pow_succ]
    have h3 : (d + 1) * 3 ≤ B ^ d * B := Nat.mul_le_mul ih hB
    omega

private theorem prod_le_sq_dc (a b : Nat) : a * b ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have := Nat.mul_le_mul_right b h; omega
  · have := Nat.mul_le_mul_left a (by omega : b ≤ a); omega

/-- Logarithmic distinct-dirty-cells lower bound under `Problem3`: for every `(M, T)` computing
`center`, every constant `K : Nat`, and every threshold `N : Nat`, there exists `n >= N` such
that `K * (n + 1) <= ((M.s + 3) ^ (dirtyCellCount (T n) (M.init n) + 1)) ^ 2` (forcing
`dirtyCellCount(n) = Omega(log n)` distinct mutated cells, matching a binary counter). -/
theorem logarithmic_dirty_cells_lower_bound_under_problem3 (hp3 : Problem3)
    (M : Machine) (T : Nat -> Nat) (hcomp : Computes M center T) (K N : Nat) :
    exists n : Nat, N ≤ n ∧ K * (n + 1) ≤ ((M.s + 3) ^ (dirtyCellCount (T n) (M.init n) + 1)) ^ 2 := by
  refine Classical.byContradiction fun hno => ?_
  have htail : forall n : Nat, N ≤ n -> ((M.s + 3) ^ (dirtyCellCount (T n) (M.init n) + 1)) ^ 2 < K * (n + 1) := by
    intro n hn; by_cases hge : K * (n + 1) ≤ ((M.s + 3) ^ (dirtyCellCount (T n) (M.init n) + 1)) ^ 2
    · exfalso; exact hno ⟨n, hn, hge⟩
    · omega
  let T_tight : Nat -> Nat := fun n => activeSteps (T n) (M.init n) + 1
  have hcomp_tight : Computes M center T_tight := by
    intro n; dsimp only [T_tight]; rw [runCfg_machine_dc]
    exact halts_in_active_dc (T n) (M.init n) (center n) (by rw [← runCfg_machine_dc]; exact hcomp n)
  obtain ⟨N_bl, hbl_sq⟩ := poly_bitLen_le_dc 1 1 2
  let N_cut : Nat := N + N_bl
  let C_exp : Nat := (M.q + 1) * (2 * M.q + 5)
  let C_tot : Nat := C_exp * (K + 1) + (M.q + 2) + partialSum T_tight N_cut + 1
  refine hp3 ⟨M, C_tot, hcomp_tight.mono fun n => ?_⟩
  by_cases hn : N_cut ≤ n
  · have hexp := dirty_workspace_exponential_runtime_upper_bound M n (T n) (center n) (hcomp n)
    dsimp only at hexp
    let D := dirtyCellCount (T n) (M.init n)
    let P1 : Nat := (M.s + 3) ^ (D + 1)
    -- Note `D + 1 <= (M.s + 3)^D <= P1`, and `(M.s + 3)^D <= P1`!
    have hD_le_pow : D + 1 ≤ (M.s + 3) ^ D := succ_le_pow_succ_base (by omega) D
    have hpow_le_P1 : (M.s + 3) ^ D ≤ P1 := Nat.pow_le_pow_right (by omega) (by omega : D ≤ D + 1)
    have hD_le_P1 : D + 1 ≤ P1 := Nat.le_trans hD_le_pow hpow_le_P1
    -- Bound `(bitLen n + 1 + 2 * (D + 1) * (M.q + 2)) * (M.s + 3)^D <= (bitLen n + 1) * P1 + (2 * M.q + 4) * (P1 * P1)`:
    have hbl2 : (bitLen n + 1) * (bitLen n + 1) ≤ n := by
      have hb := hbl_sq n (by dsimp only [N_cut] at hn; omega)
      rw [Nat.one_mul, Nat.pow_two] at hb; exact hb
    have hbl_P1 : (bitLen n + 1) * P1 ≤ n + P1 * P1 := by
      have h := prod_le_sq_dc (bitLen n + 1) P1; omega
    have hterm_w : (bitLen n + 1 + 2 * (D + 1) * (M.q + 2)) * (M.s + 3) ^ D ≤ n + (2 * M.q + 5) * (P1 * P1) := by
      have hw1 : bitLen n + 1 + 2 * (D + 1) * (M.q + 2) ≤ (bitLen n + 1) + (2 * M.q + 4) * P1 := by
        have hm := Nat.mul_le_mul_left (2 * M.q + 4) hD_le_P1
        have h2d : 2 * (D + 1) * (M.q + 2) = (2 * M.q + 4) * (D + 1) := by
          rw [Nat.mul_assoc 2 (D + 1) (M.q + 2), Nat.mul_comm (D + 1) (M.q + 2), ← Nat.mul_assoc 2 (M.q + 2) (D + 1),
              show 2 * (M.q + 2) = 2 * M.q + 4 by omega]
        rw [h2d]; omega
      have hm2 := Nat.mul_le_mul hw1 hpow_le_P1
      have hrhs2 : (bitLen n + 1 + (2 * M.q + 4) * P1) * P1 = (bitLen n + 1) * P1 + (2 * M.q + 4) * (P1 * P1) := by
        rw [Nat.add_mul, Nat.mul_assoc]
      have hgoal_rhs : n + (2 * M.q + 5) * (P1 * P1) = n + (P1 * P1 + (2 * M.q + 4) * (P1 * P1)) := by
        rw [show 2 * M.q + 5 = 1 + (2 * M.q + 4) by omega, Nat.add_mul, Nat.one_mul]
      rw [hrhs2] at hm2; rw [hgoal_rhs]; omega
    have hact_le1 : T_tight n ≤ (M.q + 1) * n + C_exp * (P1 * P1) := by
      dsimp only [T_tight]
      have hm := Nat.mul_le_mul_left (M.q + 1) hterm_w
      have hlhs3 : (M.q + 1) * ((bitLen n + 1 + 2 * (D + 1) * (M.q + 2)) * (M.s + 3) ^ D) =
                   (M.q + 1) * (bitLen n + 1 + 2 * (D + 1) * (M.q + 2)) * (M.s + 3) ^ D := by rw [← Nat.mul_assoc]
      have hrhs3 : (M.q + 1) * (n + (2 * M.q + 5) * (P1 * P1)) = (M.q + 1) * n + C_exp * (P1 * P1) := by
        dsimp only [C_exp]; rw [Nat.mul_add, ← Nat.mul_assoc (M.q + 1) (2 * M.q + 5)]
      rw [hlhs3, hrhs3] at hm
      change activeSteps (T n) (M.init n) < (M.q + 1) * (bitLen n + 1 + 2 * (D + 1) * (M.q + 2)) * (M.s + 3) ^ D at hexp
      omega
    have hP1_sq : P1 * P1 ≤ (K + 1) * (n + 1) := by
      have ht : P1 ^ 2 < K * (n + 1) := htail n (by dsimp only [N_cut] at hn; omega)
      rw [Nat.pow_two] at ht; rw [Nat.add_mul K 1 (n + 1), Nat.one_mul]; omega
    have hfin : T_tight n ≤ C_exp * (K + 1) * (n + 1) + (M.q + 2) * (n + 1) := by
      have hm := Nat.mul_le_mul_left C_exp hP1_sq
      rw [← Nat.mul_assoc C_exp (K + 1)] at hm
      have hq : (M.q + 1) * n ≤ (M.q + 2) * (n + 1) := by
        rw [Nat.mul_add (M.q + 2) n 1, show M.q + 2 = (M.q + 1) + 1 by omega, Nat.add_mul (M.q + 1) 1 n]; omega
      omega
    dsimp only [C_tot]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  · have hp_le : T_tight n ≤ partialSum T_tight N_cut := le_partialSum T_tight (by omega)
    have h1 : (partialSum T_tight N_cut + 1) * 1 ≤ (partialSum T_tight N_cut + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at h1
    rw [show C_tot = (C_exp * (K + 1) + (M.q + 2)) + (partialSum T_tight N_cut + 1) by dsimp only [C_tot]; omega, Nat.add_mul]
    omega

end Ruliology.CellularAutomata.Rule30DirtyCellHorizons
