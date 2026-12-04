module

public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# Virgin-blank phase horizons, quadratic reversal runtime bounds, and sqrt(n) reversals

This module proves east/west virgin-blank phase horizons under arbitrary tape
overwrites, unconditional multi-reversal space bounds, quadratic reversal runtime
bounds via span induction, `O(bitWidth n)` collapse for bounded reversals, and
the `Omega(sqrt n)` head-reversal lower bound under `Problem3Verbal` and `Problem3`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30VirginBlankHorizons
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
/-! ### 0. Finite Pigeonhole, `evalCfg` Runs, `turnCount`, & First-Hitting Times -/

def NoDupList {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDupList xs

def enumFin : (M : Nat) -> List (Fin M)
  | 0 => []
  | M + 1 => ⟨0, Nat.succ_pos M⟩ :: (enumFin M).map (fun x => ⟨x.val + 1, by omega⟩)

private theorem enumFin_length : forall M : Nat, (enumFin M).length = M
  | 0 => rfl
  | M + 1 => by dsimp only [enumFin, List.length]; rw [List.length_map, enumFin_length M]

private theorem mem_enumFin : forall (M : Nat) (x : Fin M), x ∈ enumFin M
  | 0, ⟨_, h⟩ => nomatch h
  | M + 1, ⟨0, _⟩ => List.mem_cons_self
  | M + 1, ⟨v + 1, hv⟩ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_enumFin M _, rfl⟩)

private theorem filter_ne_lt {α : Type} [DecidableEq α] :
    forall {ys : List α} {x : α}, x ∈ ys -> (ys.filter (fun z => !decide (z = x))).length < ys.length
  | [], _, h => nomatch h
  | y :: ys, x, hmem => by
    by_cases hyx : y = x
    · subst hyx; simp only [List.filter, decide_true, Bool.not_true, List.length]
      have hle : forall ws : List α, (ws.filter (fun z => !decide (z = y))).length ≤ ws.length := by
        intro ws; induction ws with
        | nil => simp
        | cons w _ ih => dsimp only [List.filter]; cases !decide (w = y) <;> dsimp only [List.length] <;> omega
      have := hle ys; omega
    · rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd rfl hyx
      · simp only [List.filter, decide_eq_false hyx, Bool.not_false, List.length]
        have := filter_ne_lt hm; omega

private theorem noDup_len_le {α : Type} [DecidableEq α] :
    forall (xs ys : List α), NoDupList xs -> (forall x, x ∈ xs -> x ∈ ys) -> xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, ⟨hnx, hnd⟩, hsub => by
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hlt := filter_ne_lt hx
    have hsub' : forall z, z ∈ xs -> z ∈ ys.filter (fun w => !decide (w = x)) := by
      intro z hz; refine List.mem_filter.mpr ⟨hsub z (List.mem_cons_of_mem x hz), ?_⟩
      simp [show z ≠ x from fun heq => hnx (heq ▸ hz)]
    have ih := noDup_len_le xs (ys.filter (fun w => !decide (w = x))) hnd hsub'
    dsimp only [List.length]; omega

private theorem fin_pigeon {M : Nat} (g : Nat -> Fin M) :
    exists a b : Nat, a < b ∧ b ≤ M ∧ g a = g b := by
  refine Classical.byContradiction fun hnone => ?_
  have hnd : forall k : Nat, k ≤ M + 1 -> NoDupList ((List.range k).map g) := by
    intro k; induction k with
    | zero => intros; trivial
    | succ m ih =>
      intro hm; rw [List.range_succ, List.map_append]; dsimp only [List.map]
      have ihm := ih (by omega)
      have hnot : g m ∉ (List.range m).map g := by
        intro hmem; rcases List.mem_map.mp hmem with ⟨a, ha, heq⟩
        exact hnone ⟨a, m, List.mem_range.mp ha, by omega, heq⟩
      revert ihm hnot; generalize (List.range m).map g = xs; intro ihm hnot
      induction xs with
      | nil => dsimp only [List.nil_append, NoDupList]; exact ⟨(fun h => by nomatch h), trivial⟩
      | cons y ys ihxs =>
        rcases ihm with ⟨hny, hndy⟩; dsimp only [List.cons_append, NoDupList]
        refine ⟨?_, ihxs hndy (fun hm' => hnot (List.mem_cons_of_mem y hm'))⟩
        intro hm'; rcases List.mem_append.mp hm' with h1 | h2
        · exact hny h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hnot List.mem_cons_self
          · nomatch h3
  have hle := noDup_len_le ((List.range (M + 1)).map g) (enumFin M)
    (hnd (M + 1) (Nat.le_refl _)) (fun x _ => mem_enumFin M x)
  rw [List.length_map, List.length_range, enumFin_length] at hle; omega

theorem prodFin_lt {A B : Nat} (x : Fin A) (y : Fin B) : x.val * B + y.val < A * B := by
  have hx : x.val + 1 ≤ A := x.isLt
  have hm := Nat.mul_le_mul_right B hx
  rw [Nat.add_mul, Nat.one_mul] at hm; have hy := y.isLt; omega

def prodFin {A B : Nat} (x : Fin A) (y : Fin B) : Fin (A * B) := ⟨x.val * B + y.val, prodFin_lt x y⟩

private theorem prodFin_inj {A B : Nat} {x1 x2 : Fin A} {y1 y2 : Fin B}
    (heq : prodFin x1 y1 = prodFin x2 y2) : x1 = x2 ∧ y1 = y2 := by
  have hv : x1.val * B + y1.val = x2.val * B + y2.val := congrArg Fin.val heq
  have hy1 := y1.isLt; have hy2 := y2.isLt
  have hx : x1.val = x2.val := by
    refine Classical.byContradiction fun hne => ?_
    by_cases hlt : x1.val < x2.val
    · have hm := Nat.mul_le_mul_right B (by omega : x1.val + 1 ≤ x2.val); rw [Nat.add_mul, Nat.one_mul] at hm; omega
    · have hm := Nat.mul_le_mul_right B (by omega : x2.val + 1 ≤ x1.val); rw [Nat.add_mul, Nat.one_mul] at hm; omega
  rw [hx] at hv; exact ⟨Fin.ext hx, Fin.ext (by omega)⟩

def evalCfg {M : Machine} : Nat -> Cfg M -> Bool ⊕ Cfg M
  | 0, c => .inr c
  | t + 1, c => match c.step with
    | .inl b => .inl b
    | .inr c' => evalCfg t c'

def stepCount {M : Machine} : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' => 1 + stepCount t c'

def turnCount {M : Machine} : Bool -> Nat -> Cfg M -> Nat
  | _, 0, _ => 0
  | dir, t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' =>
      if c'.head = c.head + 1 then (if dir then 0 else 1) + turnCount true t c'
      else if c'.head = c.head - 1 then (if dir then 1 else 0) + turnCount false t c'
      else turnCount dir t c'

private theorem evalCfg_add {M : Machine} : forall (t k : Nat) (c : Cfg M),
    evalCfg (t + k) c = match evalCfg t c with | .inl b => .inl b | .inr c' => evalCfg k c'
  | 0, k, _ => by rw [Nat.zero_add]; rfl
  | t + 1, k, c => by
    rw [Nat.succ_add]; dsimp only [evalCfg]
    cases c.step with
    | inl _ => rfl
    | inr c' => exact evalCfg_add t k c'

private theorem run_eq_evalCfg (M : Machine) (n : Nat) : forall t : Nat, M.run n t = evalCfg t (M.init n)
  | 0 => rfl
  | t + 1 => by
    dsimp only [Machine.run]; rw [run_eq_evalCfg M n t, evalCfg_add t 1 (M.init n)]
    cases evalCfg t (M.init n) with
    | inl _ => rfl
    | inr c => dsimp only [evalCfg]; cases c.step <;> rfl

private theorem step_local_props {M : Machine} {c c' : Cfg M} (hs : c.step = .inr c') :
    (c'.head = c.head - 1 ∨ c'.head = c.head ∨ c'.head = c.head + 1) ∧
    (forall i : Int, i ≠ c.head -> c'.tape i = c.tape i) := by
  unfold Cfg.step at hs
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl b => rw [hδ] at hs; nomatch hs
  | inr trip =>
    rcases trip with ⟨p, a, mv⟩; rw [hδ] at hs; injection hs with heq; subst heq
    refine ⟨by cases mv <;> dsimp only [Move.apply] <;> omega, fun i hi => ?_⟩
    dsimp only; rw [ite_eq_right hi]

private theorem turnCount_mono {M : Machine} : forall (u v : Nat) (bdir : Bool) (x : Cfg M),
    u ≤ v -> turnCount bdir u x ≤ turnCount bdir v x
  | 0, _, _, _, _ => by dsimp only [turnCount]; omega
  | _ + 1, 0, _, _, h => by omega
  | m + 1, v' + 1, bdir, x, _ => by
    dsimp only [turnCount]
    cases x.step with
    | inl _ => dsimp only; omega
    | inr x' =>
      dsimp only
      by_cases h1 : x'.head = x.head + 1
      · rw [ite_eq_left h1, ite_eq_left h1]; have := turnCount_mono m v' true x' (by omega); omega
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : x'.head = x.head - 1
        · rw [ite_eq_left h2, ite_eq_left h2]; have := turnCount_mono m v' false x' (by omega); omega
        · rw [ite_eq_right h2, ite_eq_right h2]; exact turnCount_mono m v' bdir x' (by omega)

private theorem zero_turn_step {M : Machine} {dir : Bool} {t : Nat} {c c' : Cfg M}
    (hturn : turnCount dir (t + 1) c = 0) (hs : c.step = .inr c') :
    turnCount dir t c' = 0 ∧ (if dir then c.head ≤ c'.head else c'.head ≤ c.head) := by
  dsimp only [turnCount] at hturn; rw [hs] at hturn; dsimp only at hturn
  obtain ⟨hmv, _⟩ := step_local_props hs
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte] at hturn ⊢
    by_cases h1 : c'.head = c.head + 1
    · rw [ite_eq_left h1] at hturn; omega
    · rw [ite_eq_right h1] at hturn
      by_cases h2 : c'.head = c.head - 1
      · rw [ite_eq_left h2] at hturn; omega
      · rw [ite_eq_right h2] at hturn; exact ⟨hturn, by omega⟩
  · simp only [↓reduceIte] at hturn ⊢
    by_cases h1 : c'.head = c.head + 1
    · rw [ite_eq_left h1] at hturn; omega
    · rw [ite_eq_right h1] at hturn
      by_cases h2 : c'.head = c.head - 1
      · rw [ite_eq_left h2] at hturn; omega
      · rw [ite_eq_right h2] at hturn; exact ⟨hturn, by omega⟩

private theorem zero_turn_peel {M : Machine} : forall (dir : Bool) (T a : Nat) (c ca : Cfg M),
    turnCount dir T c = 0 -> a ≤ T -> evalCfg a c = .inr ca -> turnCount dir (T - a) ca = 0
  | _, T, 0, _, _, hturn, _, hr => by injection hr with heq; subst heq; simpa using hturn
  | _, 0, _ + 1, _, _, _, hle, _ => by omega
  | dir, T' + 1, k + 1, c, ca, hturn, hle, hr => by
    dsimp only [evalCfg] at hr
    cases hs : c.step with
    | inl _ => rw [hs] at hr; nomatch hr
    | inr c' =>
      rw [hs] at hr
      have h0 := (zero_turn_step hturn hs).1
      have := zero_turn_peel dir T' k c' ca h0 (by omega) hr
      rwa [show T' + 1 - (k + 1) = T' - k by omega]

private theorem zero_turn_head_mono {M : Machine} : forall (dir : Bool) (k : Nat) (x y : Cfg M),
    turnCount dir k x = 0 -> evalCfg k x = .inr y -> (if dir then x.head ≤ y.head else y.head ≤ x.head)
  | dir, 0, _, _, _, hr => by injection hr with heq; subst heq; cases dir <;> simp
  | dir, m + 1, x, y, hturn, hr => by
    dsimp only [evalCfg] at hr
    cases hs : x.step with
    | inl _ => rw [hs] at hr; nomatch hr
    | inr x' =>
      rw [hs] at hr
      obtain ⟨hr', hm1⟩ := zero_turn_step hturn hs
      have hm2 := zero_turn_head_mono dir m x' y hr' hr
      cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hm1 hm2 ⊢ <;> omega

private theorem first_true : forall (U : Nat) (P : Nat -> Bool), P 0 = false -> P U = true ->
    exists m : Nat, m < U ∧ P (m + 1) = true ∧ forall v : Nat, v ≤ m -> P v = false
  | 0, _, h0, hU => by rw [h0] at hU; nomatch hU
  | w + 1, P, h0, hU => by
    cases hP1 : P 1
    · obtain ⟨m', hm'_lt, hPm', hprev⟩ := first_true w (fun u => P (u + 1)) hP1 hU
      refine ⟨m' + 1, Nat.succ_lt_succ hm'_lt, hPm', fun v hv => ?_⟩
      rcases v with _ | v'
      · exact h0
      · exact hprev v' (by omega)
    · refine ⟨0, Nat.succ_pos w, hP1, fun v hv => ?_⟩
      have hv0 : v = 0 := by omega
      rw [hv0]; exact h0

/-! ### 1. Unified Spatial Shift Congruence & East/West Virgin-Blank Phase Horizons -/

-- Arbitrary-mutation spatial shift congruence along any ray `P : Int -> Prop`:
private theorem shift_congr_on_ray {M : Machine} (P : Int -> Prop) (Δ : Int) :
    forall (d : Nat) (x1 x2 y1 : Cfg M),
      evalCfg d x1 = .inr x2 ->
      y1.state = x1.state -> y1.head = x1.head + Δ ->
      (forall i : Int, P i -> y1.tape (i + Δ) = x1.tape i) ->
      (forall v : Nat, forall xv : Cfg M, v < d -> evalCfg v x1 = .inr xv -> P xv.head) ->
      exists y2 : Cfg M, evalCfg d y1 = .inr y2 ∧ y2.state = x2.state ∧ y2.head = x2.head + Δ ∧
        (forall i : Int, P i -> y2.tape (i + Δ) = x2.tape i)
  | 0, x1, x2, y1, hr, hst, hhd, htp, _ => by
    injection hr with heq; subst heq; exact ⟨y1, rfl, hst, hhd, htp⟩
  | d + 1, x1, x2, y1, hr, hst, hhd, htp, hray => by
    dsimp only [evalCfg] at hr
    cases hsx : x1.step with
    | inl _ => rw [hsx] at hr; nomatch hr
    | inr x1' =>
      have hsx_orig : x1.step = .inr x1' := hsx
      rw [hsx] at hr
      have hPx1 : P x1.head := hray 0 x1 (Nat.succ_pos d) rfl
      have hread_eq : y1.tape y1.head = x1.tape x1.head := by rw [hhd]; exact htp x1.head hPx1
      unfold Cfg.step at hsx
      cases hδ : M.δ x1.state (x1.tape x1.head) with
      | inl _ => rw [hδ] at hsx; nomatch hsx
      | inr trip =>
        rcases trip with ⟨p, a_new, mv⟩
        rw [hδ] at hsx; injection hsx with hx1'_eq
        let y1' : Cfg M := ⟨p, mv.apply y1.head, fun j => if j = y1.head then a_new else y1.tape j⟩
        have hsy : y1.step = .inr y1' := by unfold Cfg.step; rw [hst, hread_eq, hδ]
        have hst' : y1'.state = x1'.state := by rw [← hx1'_eq]
        have hhd' : y1'.head = x1'.head + Δ := by
          rw [← hx1'_eq]; dsimp only [y1']; rw [hhd]; cases mv <;> dsimp only [Move.apply] <;> omega
        have htp' : forall i : Int, P i -> y1'.tape (i + Δ) = x1'.tape i := by
          intro i hPi; rw [← hx1'_eq]; dsimp only [y1']
          by_cases hi : i = x1.head
          · subst hi; rw [← hhd, ite_eq_left rfl, ite_eq_left rfl]
          · have hne_y : i + Δ ≠ y1.head := by rw [hhd]; omega
            rw [ite_eq_right hne_y, ite_eq_right hi]; exact htp i hPi
        dsimp only [evalCfg]; rw [hsy]
        refine shift_congr_on_ray P Δ d x1' x2 y1' hr hst' hhd' htp' (fun v xv hv hrv => ?_)
        exact hray (v + 1) xv (Nat.succ_lt_succ hv) (by dsimp only [evalCfg]; rw [hsx_orig]; exact hrv)

-- Unvisited cells never change their initial tape symbols:
private theorem tape_eq_on_unvisited {M : Machine} (Q : Int -> Prop) :
    forall (u : Nat) (c cu : Cfg M), evalCfg u c = .inr cu ->
      (forall v : Nat, forall cv : Cfg M, v < u -> evalCfg v c = .inr cv -> ¬ Q cv.head) ->
      forall i : Int, Q i -> cu.tape i = c.tape i
  | 0, _, _, hr, _, _, _ => by injection hr with heq; subst heq; rfl
  | u + 1, c, cu, hr, hunv, i, hQi => by
    have hsp := evalCfg_add u 1 c
    cases hru : evalCfg u c with
    | inl _ => rw [hru] at hsp; rw [hsp] at hr; nomatch hr
    | inr cm =>
      rw [hru] at hsp; rw [hsp] at hr; dsimp only [evalCfg] at hr
      cases hs : cm.step with
      | inl _ => rw [hs] at hr; nomatch hr
      | inr cm' =>
        rw [hs] at hr; dsimp only [evalCfg] at hr; injection hr with heq; subst heq
        have hnotQ_cm : ¬ Q cm.head := hunv u cm (Nat.lt_succ_self u) hru
        have hne : i ≠ cm.head := fun he => hnotQ_cm (he ▸ hQi)
        have ih := tape_eq_on_unvisited Q u c cm hru (fun v cv hv hrv => hunv v cv (by omega) hrv) i hQi
        rw [(step_local_props hs).2 i hne, ih]

private theorem active_prefix {M : Machine} {u v : Nat} {c cu : Cfg M}
    (hvu : v ≤ u) (hru : evalCfg u c = .inr cu) : exists cv : Cfg M, evalCfg v c = .inr cv := by
  have hsp := evalCfg_add v (u - v) c; rw [show v + (u - v) = u by omega, hru] at hsp
  cases hrv : evalCfg v c with
  | inl _ => rw [hrv] at hsp; nomatch hsp
  | inr cv => exact ⟨cv, rfl⟩

/-- Virgin-blank phase horizons under arbitrary `.stay` and moving tape overwrites:
(1) an eastward reversal-free halting phase starting in `[L, R)` with virgin blanks on `[R, inf)`
stays strictly inside `[L, R + M.q + 1)` and leaves `[R + M.q + 1, inf)` and `(-inf, L)` untouched;
(2) symmetrically, a westward reversal-free halting phase starting in `[L, R)` with virgin blanks
on `(-inf, L)` stays strictly inside `[L - (M.q + 1), R)` and leaves `(-inf, L - (M.q + 1))` and `[R, inf)` untouched. -/
theorem east_and_west_virgin_blank_phase_horizons {M : Machine} (L R : Int) (T : Nat) (c : Cfg M) (b_ans : Bool)
    (hhalt : evalCfg T c = .inl b_ans) (hL0 : L ≤ c.head) (hR0 : c.head < R) :
    (turnCount true T c = 0 -> (forall i : Int, R ≤ i -> c.tape i = ⟨0, by omega⟩) ->
      (forall u : Nat, forall cu : Cfg M, u < T -> evalCfg u c = .inr cu -> L ≤ cu.head ∧ cu.head < R + ((M.q + 1 : Nat) : Int)) ∧
      (forall u : Nat, forall cu : Cfg M, u ≤ T -> evalCfg u c = .inr cu ->
        (forall i : Int, i < L -> cu.tape i = c.tape i) ∧ (forall i : Int, R + ((M.q + 1 : Nat) : Int) ≤ i -> cu.tape i = ⟨0, by omega⟩))) ∧
    (turnCount false T c = 0 -> (forall i : Int, i < L -> c.tape i = ⟨0, by omega⟩) ->
      (forall u : Nat, forall cu : Cfg M, u < T -> evalCfg u c = .inr cu -> L - ((M.q + 1 : Nat) : Int) ≤ cu.head ∧ cu.head < R) ∧
      (forall u : Nat, forall cu : Cfg M, u ≤ T -> evalCfg u c = .inr cu ->
        (forall i : Int, i < L - ((M.q + 1 : Nat) : Int) -> cu.tape i = ⟨0, by omega⟩) ∧ (forall i : Int, R ≤ i -> cu.tape i = c.tape i))) := by
  have hstep_adj : forall (u : Nat) (cu cu1 : Cfg M), evalCfg u c = .inr cu -> evalCfg (u + 1) c = .inr cu1 ->
      cu.head - 1 ≤ cu1.head ∧ cu1.head ≤ cu.head + 1 := by
    intro u cu cu1 hru hru1
    rw [evalCfg_add u 1 c, hru] at hru1; dsimp only [evalCfg] at hru1
    cases hs : cu.step with
    | inl _ => rw [hs] at hru1; nomatch hru1
    | inr c' => rw [hs] at hru1; dsimp only [evalCfg] at hru1; injection hru1 with heq; subst heq; have hloc := (step_local_props hs).1; omega
  refine ⟨fun hturnE hblankE => ?_, fun hturnW hblankW => ?_⟩
  · -- Eastward phase (`dir = true`):
    have hbdE : forall u : Nat, forall cu : Cfg M, u < T -> evalCfg u c = .inr cu -> L ≤ cu.head ∧ cu.head < R + ((M.q + 1 : Nat) : Int) := by
      intro u_hit cu_hit hu_lt hru_hit
      have hge_L : L ≤ cu_hit.head := by
        have htu : turnCount true u_hit c = 0 := by have := turnCount_mono u_hit T true c (by omega); omega
        have hm := zero_turn_head_mono true u_hit c cu_hit htu hru_hit
        simp only [↓reduceIte] at hm; omega
      refine ⟨hge_L, Classical.byContradiction fun hge_R => ?_⟩
      let Pe (k v : Nat) : Bool := match evalCfg v c with | .inl _ => false | .inr cv => decide (R + (k : Int) ≤ cv.head)
      have hex_hit : forall k : Nat, k ≤ M.q + 1 -> exists mk : Nat, mk ≤ u_hit ∧
          (exists cmk : Cfg M, evalCfg mk c = .inr cmk ∧ cmk.head = R + (k : Int) ∧ (forall i : Int, R + (k : Int) ≤ i -> cmk.tape i = ⟨0, by omega⟩)) ∧
          (forall v : Nat, forall cv : Cfg M, v < mk -> evalCfg v c = .inr cv -> cv.head < R + (k : Int)) := by
        intro k hk
        have hP0 : Pe k 0 = false := by dsimp only [Pe, evalCfg]; exact decide_eq_false (by omega)
        have hPU : Pe k u_hit = true := by dsimp only [Pe]; rw [hru_hit]; exact decide_eq_true (by omega)
        obtain ⟨m, hm_lt, hPm1, hbefore⟩ := first_true u_hit (Pe k) hP0 hPU
        obtain ⟨cm, hrcm⟩ := active_prefix (by omega : m ≤ u_hit) hru_hit
        obtain ⟨cm1, hrcm1⟩ := active_prefix (by omega : m + 1 ≤ u_hit) hru_hit
        have hlt_m : cm.head < R + (k : Int) := by
          have hf := hbefore m (Nat.le_refl m); dsimp only [Pe] at hf; rw [hrcm] at hf; dsimp only at hf
          exact Classical.byContradiction fun hge => by rw [decide_eq_true (by omega)] at hf; nomatch hf
        have hge_m1 : R + (k : Int) ≤ cm1.head := by dsimp only [Pe] at hPm1; rw [hrcm1] at hPm1; exact of_decide_eq_true hPm1
        have hadj := hstep_adj m cm cm1 hrcm hrcm1
        have hall_lt : forall v : Nat, forall cv : Cfg M, v < m + 1 -> evalCfg v c = .inr cv -> cv.head < R + (k : Int) := by
          intro v cv hv hrv
          have hfv := hbefore v (by omega); dsimp only [Pe] at hfv; rw [hrv] at hfv; dsimp only at hfv
          exact Classical.byContradiction fun hge => by rw [decide_eq_true (by omega)] at hfv; nomatch hfv
        have htp_m1 : forall i : Int, R + (k : Int) ≤ i -> cm1.tape i = ⟨0, by omega⟩ := by
          intro i hi
          rw [tape_eq_on_unvisited (fun j => R + (k : Int) ≤ j) (m + 1) c cm1 hrcm1 (fun v cv hv hrv hge => by have := hall_lt v cv hv hrv; omega) i hi]
          exact hblankE i (by omega)
        exact ⟨m + 1, by omega, ⟨cm1, hrcm1, by omega, htp_m1⟩, hall_lt⟩
      let stAt : Nat -> Fin (M.q + 1) := fun k =>
        if hk : k ≤ M.q + 1 then
          match evalCfg (hex_hit k hk).choose c with | .inl _ => ⟨0, Nat.succ_pos M.q⟩ | .inr cm => cm.state
        else ⟨0, Nat.succ_pos M.q⟩
      obtain ⟨a, b_idx, hab, hbQ, hst_eq⟩ := fin_pigeon stAt
      have haQ : a ≤ M.q + 1 := by omega
      let ma := (hex_hit a haQ).choose; let mb := (hex_hit b_idx hbQ).choose
      obtain ⟨hma_le, ⟨ca, hrca, hhda, htp_ca⟩, hbef_a⟩ := (hex_hit a haQ).choose_spec
      obtain ⟨hmb_le, ⟨cb, hrcb, hhdb, htp_cb⟩, hbef_b⟩ := (hex_hit b_idx hbQ).choose_spec
      change ma ≤ u_hit at hma_le; change mb ≤ u_hit at hmb_le
      change evalCfg ma c = .inr ca at hrca; change evalCfg mb c = .inr cb at hrcb
      change forall v : Nat, forall cv : Cfg M, v < mb -> evalCfg v c = .inr cv -> cv.head < R + (b_idx : Int) at hbef_b
      change forall v : Nat, forall cv : Cfg M, v < ma -> evalCfg v c = .inr cv -> cv.head < R + (a : Int) at hbef_a
      have hma_lt_mb : ma < mb := by
        refine Classical.byContradiction fun hge => ?_
        by_cases heq : ma = mb
        · rw [heq, hrcb] at hrca; injection hrca with he; subst he; omega
        · have hmb_lt_ma : mb < ma := by omega
          have hlt_cb := hbef_a mb cb hmb_lt_ma hrcb; omega
      have hst_ab : ca.state = cb.state := by
        dsimp only [stAt] at hst_eq; rw [dite_eq_left haQ, dite_eq_left hbQ] at hst_eq
        change (match evalCfg ma c with | .inl _ => _ | .inr cm => cm.state) = (match evalCfg mb c with | .inl _ => _ | .inr cm => cm.state) at hst_eq
        rw [hrca, hrcb] at hst_eq; exact hst_eq
      let d := mb - ma
      let Δ : Int := ((b_idx - a : Nat) : Int)
      have hrd : evalCfg d ca = .inr cb := by
        have hsp := evalCfg_add ma d c; rw [show ma + d = mb by dsimp only [d]; omega, hrca, hrcb] at hsp; exact hsp.symm
      have hray_ca : forall v : Nat, forall cv : Cfg M, v < d -> evalCfg v ca = .inr cv -> R + (a : Int) ≤ cv.head := by
        intro v cv hv hrv
        have ht_ca : turnCount true (T - ma) ca = 0 := zero_turn_peel true T ma c ca hturnE (by omega) hrca
        have ht_v : turnCount true v ca = 0 := by have := turnCount_mono v (T - ma) true ca (by dsimp only [d] at hv; omega); omega
        have hm := zero_turn_head_mono true v ca cv ht_v hrv
        simp only [↓reduceIte] at hm; omega
      have hpump : forall k : Nat, exists ck : Cfg M, evalCfg (ma + k * d) c = .inr ck ∧
          ck.state = ca.state ∧ ck.head = ca.head + (k : Int) * Δ ∧
          (forall i : Int, R + (a : Int) ≤ i -> ck.tape (i + (k : Int) * Δ) = ⟨0, by omega⟩) := by
        intro k; induction k with
        | zero =>
          refine ⟨ca, by simpa using hrca, rfl, by simp, fun i hi => ?_⟩
          have h0 : ((0 : Nat) : Int) * Δ = 0 := by omega
          rw [h0, Int.add_zero]; exact htp_ca i hi
        | succ r ihr =>
          obtain ⟨cr, hrcr, hscr, hhcr, htp_cr⟩ := ihr
          have htp_init : forall i : Int, R + (a : Int) ≤ i -> cr.tape (i + (r : Int) * Δ) = ca.tape i := fun i hi => by
            rw [htp_cr i hi, htp_ca i hi]
          obtain ⟨cr', hrcr', hscr', hhcr', htp_cr'⟩ := shift_congr_on_ray (fun i => R + (a : Int) ≤ i) ((r : Int) * Δ) d ca cb cr hrd hscr hhcr htp_init hray_ca
          refine ⟨cr', ?_, hscr'.trans hst_ab.symm, ?_, fun j hj => ?_⟩
          · rw [Nat.succ_mul, ← Nat.add_assoc, evalCfg_add (ma + r * d) d c, hrcr]; exact hrcr'
          · rw [hhcr', hhdb, hhda]; dsimp only [Δ]
            have h1 : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
            rw [h1, Int.add_mul, Int.one_mul]; omega
          · have h1 : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
            have hj_eq : j + ((r + 1 : Nat) : Int) * Δ = (j + Δ) + (r : Int) * Δ := by rw [h1, Int.add_mul, Int.one_mul]; omega
            rw [hj_eq, htp_cr' (j + Δ) (by dsimp only [Δ]; omega)]
            exact htp_cb (j + Δ) (by dsimp only [Δ]; omega)
      obtain ⟨c_big, hr_big, _, _, _⟩ := hpump T
      have hle_T : T ≤ ma + T * d := by have := Nat.mul_le_mul_left T (by dsimp only [d]; omega : 1 ≤ d); omega
      rw [show ma + T * d = T + (ma + T * d - T) by omega, evalCfg_add T _ c, hhalt] at hr_big; nomatch hr_big
    refine ⟨hbdE, fun u cu hu hru => ?_⟩
    have hu_lt : forall v : Nat, v < u -> v < T := fun v hv => by
      by_cases heq : u = T
      · subst heq; rw [hhalt] at hru; nomatch hru
      · omega
    refine ⟨fun i hi => tape_eq_on_unvisited (fun j => j < L) u c cu hru (fun v cv hv hrv hlt => by have := (hbdE v cv (hu_lt v hv) hrv).1; omega) i hi,
      fun i hi => ?_⟩
    rw [tape_eq_on_unvisited (fun j => R + ((M.q + 1 : Nat) : Int) ≤ j) u c cu hru (fun v cv hv hrv hge => by have := (hbdE v cv (hu_lt v hv) hrv).2; omega) i hi]
    exact hblankE i (by omega)
  · -- Westward phase (`dir = false`):
    have hbdW : forall u : Nat, forall cu : Cfg M, u < T -> evalCfg u c = .inr cu -> L - ((M.q + 1 : Nat) : Int) ≤ cu.head ∧ cu.head < R := by
      intro u_hit cu_hit hu_lt hru_hit
      have hlt_R : cu_hit.head < R := by
        have htu : turnCount false u_hit c = 0 := by have := turnCount_mono u_hit T false c (by omega); omega
        have hm := zero_turn_head_mono false u_hit c cu_hit htu hru_hit
        simp only [Bool.false_eq_true, ↓reduceIte] at hm; omega
      refine ⟨Classical.byContradiction fun hlt_L => ?_, hlt_R⟩
      let Pw (k v : Nat) : Bool := match evalCfg v c with | .inl _ => false | .inr cv => decide (cv.head ≤ L - 1 - (k : Int))
      have hex_hit : forall k : Nat, k ≤ M.q + 1 -> exists mk : Nat, mk ≤ u_hit ∧
          (exists cmk : Cfg M, evalCfg mk c = .inr cmk ∧ cmk.head = L - 1 - (k : Int) ∧ (forall i : Int, i ≤ L - 1 - (k : Int) -> cmk.tape i = ⟨0, by omega⟩)) ∧
          (forall v : Nat, forall cv : Cfg M, v < mk -> evalCfg v c = .inr cv -> L - 1 - (k : Int) < cv.head) := by
        intro k hk
        have hP0 : Pw k 0 = false := by dsimp only [Pw, evalCfg]; exact decide_eq_false (by omega)
        have hPU : Pw k u_hit = true := by dsimp only [Pw]; rw [hru_hit]; exact decide_eq_true (by omega)
        obtain ⟨m, hm_lt, hPm1, hbefore⟩ := first_true u_hit (Pw k) hP0 hPU
        obtain ⟨cm, hrcm⟩ := active_prefix (by omega : m ≤ u_hit) hru_hit
        obtain ⟨cm1, hrcm1⟩ := active_prefix (by omega : m + 1 ≤ u_hit) hru_hit
        have hgt_m : L - 1 - (k : Int) < cm.head := by
          have hf := hbefore m (Nat.le_refl m); dsimp only [Pw] at hf; rw [hrcm] at hf; dsimp only at hf
          exact Classical.byContradiction fun hle => by rw [decide_eq_true (by omega)] at hf; nomatch hf
        have hle_m1 : cm1.head ≤ L - 1 - (k : Int) := by dsimp only [Pw] at hPm1; rw [hrcm1] at hPm1; exact of_decide_eq_true hPm1
        have hadj := hstep_adj m cm cm1 hrcm hrcm1
        have hall_gt : forall v : Nat, forall cv : Cfg M, v < m + 1 -> evalCfg v c = .inr cv -> L - 1 - (k : Int) < cv.head := by
          intro v cv hv hrv
          have hfv := hbefore v (by omega); dsimp only [Pw] at hfv; rw [hrv] at hfv; dsimp only at hfv
          exact Classical.byContradiction fun hle => by rw [decide_eq_true (by omega)] at hfv; nomatch hfv
        have htp_m1 : forall i : Int, i ≤ L - 1 - (k : Int) -> cm1.tape i = ⟨0, by omega⟩ := by
          intro i hi
          rw [tape_eq_on_unvisited (fun j => j ≤ L - 1 - (k : Int)) (m + 1) c cm1 hrcm1 (fun v cv hv hrv hle => by have := hall_gt v cv hv hrv; omega) i hi]
          exact hblankW i (by omega)
        exact ⟨m + 1, by omega, ⟨cm1, hrcm1, by omega, htp_m1⟩, hall_gt⟩
      let stAtW : Nat -> Fin (M.q + 1) := fun k =>
        if hk : k ≤ M.q + 1 then
          match evalCfg (hex_hit k hk).choose c with | .inl _ => ⟨0, Nat.succ_pos M.q⟩ | .inr cm => cm.state
        else ⟨0, Nat.succ_pos M.q⟩
      obtain ⟨a, b_idx, hab, hbQ, hst_eq⟩ := fin_pigeon stAtW
      have haQ : a ≤ M.q + 1 := by omega
      let ma := (hex_hit a haQ).choose; let mb := (hex_hit b_idx hbQ).choose
      obtain ⟨hma_le, ⟨ca, hrca, hhda, htp_ca⟩, hbef_a⟩ := (hex_hit a haQ).choose_spec
      obtain ⟨hmb_le, ⟨cb, hrcb, hhdb, htp_cb⟩, _⟩ := (hex_hit b_idx hbQ).choose_spec
      change ma ≤ u_hit at hma_le; change mb ≤ u_hit at hmb_le
      change evalCfg ma c = .inr ca at hrca; change evalCfg mb c = .inr cb at hrcb
      change forall v : Nat, forall cv : Cfg M, v < ma -> evalCfg v c = .inr cv -> L - 1 - (a : Int) < cv.head at hbef_a
      have hma_lt_mb : ma < mb := by
        refine Classical.byContradiction fun hge => ?_
        by_cases heq : ma = mb
        · rw [heq, hrcb] at hrca; injection hrca with he; subst he; omega
        · have hmb_lt_ma : mb < ma := by omega
          have hgt_cb := hbef_a mb cb hmb_lt_ma hrcb; omega
      have hst_ab : ca.state = cb.state := by
        dsimp only [stAtW] at hst_eq; rw [dite_eq_left haQ, dite_eq_left hbQ] at hst_eq
        change (match evalCfg ma c with | .inl _ => _ | .inr cm => cm.state) = (match evalCfg mb c with | .inl _ => _ | .inr cm => cm.state) at hst_eq
        rw [hrca, hrcb] at hst_eq; exact hst_eq
      let d := mb - ma
      let Δ : Int := -((b_idx - a : Nat) : Int)
      have hrd : evalCfg d ca = .inr cb := by
        have hsp := evalCfg_add ma d c; rw [show ma + d = mb by dsimp only [d]; omega, hrca, hrcb] at hsp; exact hsp.symm
      have hray_ca : forall v : Nat, forall cv : Cfg M, v < d -> evalCfg v ca = .inr cv -> cv.head ≤ L - 1 - (a : Int) := by
        intro v cv hv hrv
        have ht_ca : turnCount false (T - ma) ca = 0 := zero_turn_peel false T ma c ca hturnW (by omega) hrca
        have ht_v : turnCount false v ca = 0 := by have := turnCount_mono v (T - ma) false ca (by dsimp only [d] at hv; omega); omega
        have hm := zero_turn_head_mono false v ca cv ht_v hrv
        simp only [Bool.false_eq_true, ↓reduceIte] at hm; omega
      have hpump : forall k : Nat, exists ck : Cfg M, evalCfg (ma + k * d) c = .inr ck ∧
          ck.state = ca.state ∧ ck.head = ca.head + (k : Int) * Δ ∧
          (forall i : Int, i ≤ L - 1 - (a : Int) -> ck.tape (i + (k : Int) * Δ) = ⟨0, by omega⟩) := by
        intro k; induction k with
        | zero =>
          refine ⟨ca, by simpa using hrca, rfl, by simp, fun i hi => ?_⟩
          have h0 : ((0 : Nat) : Int) * Δ = 0 := by omega
          rw [h0, Int.add_zero]; exact htp_ca i hi
        | succ r ihr =>
          obtain ⟨cr, hrcr, hscr, hhcr, htp_cr⟩ := ihr
          have htp_init : forall i : Int, i ≤ L - 1 - (a : Int) -> cr.tape (i + (r : Int) * Δ) = ca.tape i := fun i hi => by
            rw [htp_cr i hi, htp_ca i hi]
          obtain ⟨cr', hrcr', hscr', hhcr', htp_cr'⟩ := shift_congr_on_ray (fun i => i ≤ L - 1 - (a : Int)) ((r : Int) * Δ) d ca cb cr hrd hscr hhcr htp_init hray_ca
          refine ⟨cr', ?_, hscr'.trans hst_ab.symm, ?_, fun j hj => ?_⟩
          · rw [Nat.succ_mul, ← Nat.add_assoc, evalCfg_add (ma + r * d) d c, hrcr]; exact hrcr'
          · rw [hhcr', hhdb, hhda]; dsimp only [Δ]
            have h1 : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
            rw [h1, Int.add_mul, Int.one_mul]; omega
          · have h1 : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
            have hj_eq : j + ((r + 1 : Nat) : Int) * Δ = (j + Δ) + (r : Int) * Δ := by rw [h1, Int.add_mul, Int.one_mul]; omega
            rw [hj_eq, htp_cr' (j + Δ) (by dsimp only [Δ]; omega)]
            exact htp_cb (j + Δ) (by dsimp only [Δ]; omega)
      obtain ⟨c_big, hr_big, _, _, _⟩ := hpump T
      have hle_T : T ≤ ma + T * d := by have := Nat.mul_le_mul_left T (by dsimp only [d]; omega : 1 ≤ d); omega
      rw [show ma + T * d = T + (ma + T * d - T) by omega, evalCfg_add T _ c, hhalt] at hr_big; nomatch hr_big
    refine ⟨hbdW, fun u cu hu hru => ?_⟩
    have hu_lt : forall v : Nat, v < u -> v < T := fun v hv => by
      by_cases heq : u = T
      · subst heq; rw [hhalt] at hru; nomatch hru
      · omega
    refine ⟨fun i hi => ?_,
      fun i hi => tape_eq_on_unvisited (fun j => R ≤ j) u c cu hru (fun v cv hv hrv hge => by have := (hbdW v cv (hu_lt v hv) hrv).2; omega) i hi⟩
    rw [tape_eq_on_unvisited (fun j => j < L - ((M.q + 1 : Nat) : Int)) u c cu hru (fun v cv hv hrv hlt => by have := (hbdW v cv (hu_lt v hv) hrv).1; omega) i hi]
    exact hblankW i (by omega)

/-! ### 2. Multi-Reversal Virgin-Blank Space Bound (`Zero Space Assumptions`) -/

def bitWidth (n : Nat) : Nat :=
  if h : n = 0 then 0 else 1 + bitWidth (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem lt_two_pow_bitWidth : forall n : Nat, n < 2 ^ bitWidth n
  | 0 => by rw [bitWidth]; decide
  | n + 1 => by
    rw [bitWidth]; simp only [Nat.succ_ne_zero, ↓reduceDIte]
    have ih := lt_two_pow_bitWidth ((n + 1) / 2)
    rw [Nat.add_comm 1 _, Nat.pow_succ]; have := Nat.div_add_mod (n + 1) 2; omega

private theorem init_blank_outside (M : Machine) (n : Nat) (i : Int)
    (hout : i < 0 ∨ (bitWidth n : Int) ≤ i) : (M.init n).tape i = ⟨0, by omega⟩ := by
  dsimp only [Machine.init]
  have hnot : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := by
    rintro ⟨_, hpow⟩
    rcases hout with hlt | hge
    · omega
    · have hlen : bitWidth n ≤ i.toNat := by omega
      have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlen
      have hlt_n := lt_two_pow_bitWidth n; omega
  rw [ite_eq_right hnot]

private theorem first_turn_split {M : Machine} : forall (t : Nat) (d : Bool) (x : Cfg M),
    1 ≤ turnCount d t x ->
    exists (u0 : Nat) (cu0 c1 : Cfg M), u0 < t ∧ evalCfg u0 x = .inr cu0 ∧ cu0.step = .inr c1 ∧
      turnCount d u0 x = 0 ∧ turnCount (!d) (t - (u0 + 1)) c1 + 1 = turnCount d t x
  | 0, _, _, h => by dsimp only [turnCount] at h; omega
  | m + 1, d, x, hpos => by
    dsimp only [turnCount] at hpos
    cases hs : x.step with
    | inl _ => rw [hs] at hpos; dsimp only at hpos; omega
    | inr x' =>
      rw [hs] at hpos; dsimp only at hpos
      by_cases h1 : x'.head = x.head + 1
      · rw [ite_eq_left h1] at hpos
        cases d
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpos
          refine ⟨0, x, x', Nat.succ_pos m, rfl, hs, rfl, ?_⟩
          dsimp only [turnCount]; rw [hs]; dsimp only; rw [ite_eq_left h1]
          rw [show m + 1 - (0 + 1) = m by omega]; simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte, Nat.zero_add] at hpos
          obtain ⟨u0, cu0, c1, hu0, hru0, hsc, hr0, hrem⟩ := first_turn_split m true x' hpos
          refine ⟨u0 + 1, cu0, c1, Nat.succ_lt_succ hu0, ?_, hsc, ?_, ?_⟩
          · dsimp only [evalCfg]; rw [hs]; exact hru0
          · dsimp only [turnCount]; rw [hs]; dsimp only; rw [ite_eq_left h1]; simp only [↓reduceIte, hr0]
          · dsimp only [turnCount]; rw [hs]; dsimp only; rw [ite_eq_left h1]
            rw [show m + 1 - (u0 + 1 + 1) = m - (u0 + 1) by omega]; simp only [↓reduceIte, Nat.zero_add]; exact hrem
      · rw [ite_eq_right h1] at hpos
        by_cases h2 : x'.head = x.head - 1
        · rw [ite_eq_left h2] at hpos
          cases d
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
            obtain ⟨u0, cu0, c1, hu0, hru0, hsc, hr0, hrem⟩ := first_turn_split m false x' hpos
            refine ⟨u0 + 1, cu0, c1, Nat.succ_lt_succ hu0, ?_, hsc, ?_, ?_⟩
            · dsimp only [evalCfg]; rw [hs]; exact hru0
            · dsimp only [turnCount]; rw [hs]; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]; simp only [Bool.false_eq_true, ↓reduceIte, hr0]
            · dsimp only [turnCount]; rw [hs]; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]
              rw [show m + 1 - (u0 + 1 + 1) = m - (u0 + 1) by omega]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hrem
          · simp only [↓reduceIte] at hpos
            refine ⟨0, x, x', Nat.succ_pos m, rfl, hs, rfl, ?_⟩
            dsimp only [turnCount]; rw [hs]; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]
            rw [show m + 1 - (0 + 1) = m by omega]; simp only [Bool.not_true, ↓reduceIte]; omega
        · rw [ite_eq_right h2] at hpos
          obtain ⟨u0, cu0, c1, hu0, hru0, hsc, hr0, hrem⟩ := first_turn_split m d x' hpos
          refine ⟨u0 + 1, cu0, c1, Nat.succ_lt_succ hu0, ?_, hsc, ?_, ?_⟩
          · dsimp only [evalCfg]; rw [hs]; exact hru0
          · dsimp only [turnCount]; rw [hs]; dsimp only; rw [ite_eq_right h1, ite_eq_right h2]; exact hr0
          · dsimp only [turnCount]; rw [hs]; dsimp only; rw [ite_eq_right h1, ite_eq_right h2]
            rw [show m + 1 - (u0 + 1 + 1) = m - (u0 + 1) by omega]; exact hrem

-- Note: also check if `evalCfg (u0 + 1) x` can already be outside `[L, R + M.q + 1)` when `u0 -> u0 + 1` REVERSES!
-- When `u0 -> u0 + 1` reverses from East (`dir = true`) to West: `c1.head = cu0.head - 1`!
-- Wait: if `cu0.head = L`, then `c1.head = L - 1`! Notice `L - 1 >= L - (M.q + 1)`, which IS inside `[L - (M.q + 1), R + (M.q + 1))`? NO: at `c1`, `c1.head = L - 1` might have `c1.tape (L - 1) = 0` (`virgin!`), so for `c1`'s Westward phase we set `L_next := L` (`Wait: if c1.head = L - 1 < L`, `L_next` must satisfy `L_next <= c1.head`, so set `L_next := L - 1` where `< L - 1` is STILL virgin blank, giving `M.q + 2` per phase`!!)
-- YES!! Look how clean `M.q + 2` per phase is: `cu0.head ∈ [L, R + M.q + 1)`, so `c1.head ∈ [L - 1, R + M.q + 2)`, and ALL cells `< L - 1` and `>= R + M.q + 2` were NEVER visited in `[0, u0 + 1]` (not even at `u0`), so `< L - 1` and `>= R + M.q + 2` are 100% VIRGIN BLANK at `c1`!!
private theorem prefix_phase_horizon {M : Machine} (dir : Bool) (L R : Int) (T U : Nat) (c : Cfg M) (b_ans : Bool)
    (hhalt : evalCfg T c = .inl b_ans) (_hUT : U ≤ T) (hturnU : turnCount dir U c = 0)
    (hL0 : L ≤ c.head) (hR0 : c.head < R)
    (hblW : forall i : Int, i < L -> c.tape i = ⟨0, by omega⟩)
    (hblE : forall i : Int, R ≤ i -> c.tape i = ⟨0, by omega⟩) :
    forall v : Nat, forall cv : Cfg M, v ≤ U -> evalCfg v c = .inr cv ->
      (if dir then L ≤ cv.head ∧ cv.head < R + ((M.q + 1 : Nat) : Int)
       else L - ((M.q + 1 : Nat) : Int) ≤ cv.head ∧ cv.head < R) := by
  have hstep_adj : forall (u : Nat) (cu cu1 : Cfg M), evalCfg u c = .inr cu -> evalCfg (u + 1) c = .inr cu1 ->
      cu.head - 1 ≤ cu1.head ∧ cu1.head ≤ cu.head + 1 := by
    intro u cu cu1 hru hru1
    rw [evalCfg_add u 1 c, hru] at hru1; dsimp only [evalCfg] at hru1
    cases hs : cu.step with
    | inl _ => rw [hs] at hru1; nomatch hru1
    | inr c' => rw [hs] at hru1; dsimp only [evalCfg] at hru1; injection hru1 with heq; subst heq; have hloc := (step_local_props hs).1; omega
  intro u_hit cu_hit hu_le hru_hit
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt_R : cu_hit.head < R := by
      have htu : turnCount false u_hit c = 0 := by have := turnCount_mono u_hit U false c hu_le; omega
      have hm := zero_turn_head_mono false u_hit c cu_hit htu hru_hit
      simp only [Bool.false_eq_true, ↓reduceIte] at hm; omega
    refine ⟨Classical.byContradiction fun hlt_L => ?_, hlt_R⟩
    let Pw (k v : Nat) : Bool := match evalCfg v c with | .inl _ => false | .inr cv => decide (cv.head ≤ L - 1 - (k : Int))
    have hex_hit : forall k : Nat, k ≤ M.q + 1 -> exists mk : Nat, mk ≤ u_hit ∧
        (exists cmk : Cfg M, evalCfg mk c = .inr cmk ∧ cmk.head = L - 1 - (k : Int) ∧ (forall i : Int, i ≤ L - 1 - (k : Int) -> cmk.tape i = ⟨0, by omega⟩)) ∧
        (forall v : Nat, forall cv : Cfg M, v < mk -> evalCfg v c = .inr cv -> L - 1 - (k : Int) < cv.head) := by
      intro k hk
      have hP0 : Pw k 0 = false := by dsimp only [Pw, evalCfg]; exact decide_eq_false (by omega)
      have hPU : Pw k u_hit = true := by dsimp only [Pw]; rw [hru_hit]; exact decide_eq_true (by omega)
      obtain ⟨m, hm_lt, hPm1, hbefore⟩ := first_true u_hit (Pw k) hP0 hPU
      obtain ⟨cm, hrcm⟩ := active_prefix (by omega : m ≤ u_hit) hru_hit
      obtain ⟨cm1, hrcm1⟩ := active_prefix (by omega : m + 1 ≤ u_hit) hru_hit
      have hgt_m : L - 1 - (k : Int) < cm.head := by
        have hf := hbefore m (Nat.le_refl m); dsimp only [Pw] at hf; rw [hrcm] at hf; dsimp only at hf
        exact Classical.byContradiction fun hle => by rw [decide_eq_true (by omega)] at hf; nomatch hf
      have hle_m1 : cm1.head ≤ L - 1 - (k : Int) := by dsimp only [Pw] at hPm1; rw [hrcm1] at hPm1; exact of_decide_eq_true hPm1
      have hadj := hstep_adj m cm cm1 hrcm hrcm1
      have hall_gt : forall v : Nat, forall cv : Cfg M, v < m + 1 -> evalCfg v c = .inr cv -> L - 1 - (k : Int) < cv.head := by
        intro v cv hv hrv; have hfv := hbefore v (by omega); dsimp only [Pw] at hfv; rw [hrv] at hfv; dsimp only at hfv
        exact Classical.byContradiction fun hle => by rw [decide_eq_true (by omega)] at hfv; nomatch hfv
      have htp_m1 : forall i : Int, i ≤ L - 1 - (k : Int) -> cm1.tape i = ⟨0, by omega⟩ := by
        intro i hi; rw [tape_eq_on_unvisited (fun j => j ≤ L - 1 - (k : Int)) (m + 1) c cm1 hrcm1 (fun v cv hv hrv hle => by have := hall_gt v cv hv hrv; omega) i hi]
        exact hblW i (by omega)
      exact ⟨m + 1, by omega, ⟨cm1, hrcm1, by omega, htp_m1⟩, hall_gt⟩
    let stAtW : Nat -> Fin (M.q + 1) := fun k =>
      if hk : k ≤ M.q + 1 then match evalCfg (hex_hit k hk).choose c with | .inl _ => ⟨0, Nat.succ_pos M.q⟩ | .inr cm => cm.state else ⟨0, Nat.succ_pos M.q⟩
    obtain ⟨a, b_idx, hab, hbQ, hst_eq⟩ := fin_pigeon stAtW
    have haQ : a ≤ M.q + 1 := by omega
    let ma := (hex_hit a haQ).choose; let mb := (hex_hit b_idx hbQ).choose
    obtain ⟨hma_le, ⟨ca, hrca, hhda, htp_ca⟩, hbef_a⟩ := (hex_hit a haQ).choose_spec
    obtain ⟨hmb_le, ⟨cb, hrcb, hhdb, htp_cb⟩, _⟩ := (hex_hit b_idx hbQ).choose_spec
    change ma ≤ u_hit at hma_le; change mb ≤ u_hit at hmb_le
    change evalCfg ma c = .inr ca at hrca; change evalCfg mb c = .inr cb at hrcb
    change forall v : Nat, forall cv : Cfg M, v < ma -> evalCfg v c = .inr cv -> L - 1 - (a : Int) < cv.head at hbef_a
    have hma_lt_mb : ma < mb := by
      refine Classical.byContradiction fun hge => ?_
      by_cases heq : ma = mb
      · rw [heq, hrcb] at hrca; injection hrca with he; subst he; omega
      · have hgt_cb := hbef_a mb cb (by omega) hrcb; omega
    have hst_ab : ca.state = cb.state := by
      dsimp only [stAtW] at hst_eq; rw [dite_eq_left haQ, dite_eq_left hbQ] at hst_eq
      change (match evalCfg ma c with | .inl _ => _ | .inr cm => cm.state) = (match evalCfg mb c with | .inl _ => _ | .inr cm => cm.state) at hst_eq
      rw [hrca, hrcb] at hst_eq; exact hst_eq
    let d := mb - ma; let Δ : Int := -((b_idx - a : Nat) : Int)
    have hrd : evalCfg d ca = .inr cb := by have hsp := evalCfg_add ma d c; rw [show ma + d = mb by dsimp only [d]; omega, hrca, hrcb] at hsp; exact hsp.symm
    have hray_ca : forall v : Nat, forall cv : Cfg M, v < d -> evalCfg v ca = .inr cv -> cv.head ≤ L - 1 - (a : Int) := by
      intro v cv hv hrv
      have ht_ca : turnCount false (U - ma) ca = 0 := zero_turn_peel false U ma c ca hturnU (by omega) hrca
      have ht_v : turnCount false v ca = 0 := by have := turnCount_mono v (U - ma) false ca (by dsimp only [d] at hv; omega); omega
      have hm := zero_turn_head_mono false v ca cv ht_v hrv; simp only [Bool.false_eq_true, ↓reduceIte] at hm; omega
    have hpump : forall k : Nat, exists ck : Cfg M, evalCfg (ma + k * d) c = .inr ck ∧ ck.state = ca.state ∧ ck.head = ca.head + (k : Int) * Δ ∧ (forall i : Int, i ≤ L - 1 - (a : Int) -> ck.tape (i + (k : Int) * Δ) = ⟨0, by omega⟩) := by
      intro k; induction k with
      | zero =>
        refine ⟨ca, by simpa using hrca, rfl, by simp, fun i hi => ?_⟩
        have h0 : ((0 : Nat) : Int) * Δ = 0 := by omega
        rw [h0, Int.add_zero]; exact htp_ca i hi
      | succ r ihr =>
        obtain ⟨cr, hrcr, hscr, hhcr, htp_cr⟩ := ihr
        obtain ⟨cr', hrcr', hscr', hhcr', htp_cr'⟩ := shift_congr_on_ray (fun i => i ≤ L - 1 - (a : Int)) ((r : Int) * Δ) d ca cb cr hrd hscr hhcr (fun i hi => by rw [htp_cr i hi, htp_ca i hi]) hray_ca
        refine ⟨cr', ?_, hscr'.trans hst_ab.symm, ?_, fun j hj => ?_⟩
        · rw [Nat.succ_mul, ← Nat.add_assoc, evalCfg_add (ma + r * d) d c, hrcr]; exact hrcr'
        · rw [hhcr', hhdb, hhda]; dsimp only [Δ]
          have h1 : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
          rw [h1, Int.add_mul, Int.one_mul]; omega
        · have h1 : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
          have hj_eq : j + ((r + 1 : Nat) : Int) * Δ = (j + Δ) + (r : Int) * Δ := by rw [h1, Int.add_mul, Int.one_mul]; omega
          rw [hj_eq, htp_cr' (j + Δ) (by dsimp only [Δ]; omega)]; exact htp_cb (j + Δ) (by dsimp only [Δ]; omega)
    obtain ⟨c_big, hr_big, _, _, _⟩ := hpump T
    have hle_T : T ≤ ma + T * d := by have := Nat.mul_le_mul_left T (by dsimp only [d]; omega : 1 ≤ d); omega
    rw [show ma + T * d = T + (ma + T * d - T) by omega, evalCfg_add T _ c, hhalt] at hr_big; nomatch hr_big
  · simp only [↓reduceIte]
    have hge_L : L ≤ cu_hit.head := by
      have htu : turnCount true u_hit c = 0 := by have := turnCount_mono u_hit U true c hu_le; omega
      have hm := zero_turn_head_mono true u_hit c cu_hit htu hru_hit
      simp only [↓reduceIte] at hm; omega
    refine ⟨hge_L, Classical.byContradiction fun hge_R => ?_⟩
    let Pe (k v : Nat) : Bool := match evalCfg v c with | .inl _ => false | .inr cv => decide (R + (k : Int) ≤ cv.head)
    have hex_hit : forall k : Nat, k ≤ M.q + 1 -> exists mk : Nat, mk ≤ u_hit ∧
        (exists cmk : Cfg M, evalCfg mk c = .inr cmk ∧ cmk.head = R + (k : Int) ∧ (forall i : Int, R + (k : Int) ≤ i -> cmk.tape i = ⟨0, by omega⟩)) ∧
        (forall v : Nat, forall cv : Cfg M, v < mk -> evalCfg v c = .inr cv -> cv.head < R + (k : Int)) := by
      intro k hk
      have hP0 : Pe k 0 = false := by dsimp only [Pe, evalCfg]; exact decide_eq_false (by omega)
      have hPU : Pe k u_hit = true := by dsimp only [Pe]; rw [hru_hit]; exact decide_eq_true (by omega)
      obtain ⟨m, hm_lt, hPm1, hbefore⟩ := first_true u_hit (Pe k) hP0 hPU
      obtain ⟨cm, hrcm⟩ := active_prefix (by omega : m ≤ u_hit) hru_hit
      obtain ⟨cm1, hrcm1⟩ := active_prefix (by omega : m + 1 ≤ u_hit) hru_hit
      have hlt_m : cm.head < R + (k : Int) := by
        have hf := hbefore m (Nat.le_refl m); dsimp only [Pe] at hf; rw [hrcm] at hf; dsimp only at hf
        exact Classical.byContradiction fun hge => by rw [decide_eq_true (by omega)] at hf; nomatch hf
      have hge_m1 : R + (k : Int) ≤ cm1.head := by dsimp only [Pe] at hPm1; rw [hrcm1] at hPm1; exact of_decide_eq_true hPm1
      have hadj := hstep_adj m cm cm1 hrcm hrcm1
      have hall_lt : forall v : Nat, forall cv : Cfg M, v < m + 1 -> evalCfg v c = .inr cv -> cv.head < R + (k : Int) := by
        intro v cv hv hrv; have hfv := hbefore v (by omega); dsimp only [Pe] at hfv; rw [hrv] at hfv; dsimp only at hfv
        exact Classical.byContradiction fun hge => by rw [decide_eq_true (by omega)] at hfv; nomatch hfv
      have htp_m1 : forall i : Int, R + (k : Int) ≤ i -> cm1.tape i = ⟨0, by omega⟩ := by
        intro i hi; rw [tape_eq_on_unvisited (fun j => R + (k : Int) ≤ j) (m + 1) c cm1 hrcm1 (fun v cv hv hrv hge => by have := hall_lt v cv hv hrv; omega) i hi]
        exact hblE i (by omega)
      exact ⟨m + 1, by omega, ⟨cm1, hrcm1, by omega, htp_m1⟩, hall_lt⟩
    let stAt : Nat -> Fin (M.q + 1) := fun k =>
      if hk : k ≤ M.q + 1 then match evalCfg (hex_hit k hk).choose c with | .inl _ => ⟨0, Nat.succ_pos M.q⟩ | .inr cm => cm.state else ⟨0, Nat.succ_pos M.q⟩
    obtain ⟨a, b_idx, hab, hbQ, hst_eq⟩ := fin_pigeon stAt
    have haQ : a ≤ M.q + 1 := by omega
    let ma := (hex_hit a haQ).choose; let mb := (hex_hit b_idx hbQ).choose
    obtain ⟨hma_le, ⟨ca, hrca, hhda, htp_ca⟩, hbef_a⟩ := (hex_hit a haQ).choose_spec
    obtain ⟨hmb_le, ⟨cb, hrcb, hhdb, htp_cb⟩, _⟩ := (hex_hit b_idx hbQ).choose_spec
    change ma ≤ u_hit at hma_le; change mb ≤ u_hit at hmb_le
    change evalCfg ma c = .inr ca at hrca; change evalCfg mb c = .inr cb at hrcb
    change forall v : Nat, forall cv : Cfg M, v < ma -> evalCfg v c = .inr cv -> cv.head < R + (a : Int) at hbef_a
    have hma_lt_mb : ma < mb := by
      refine Classical.byContradiction fun hge => ?_
      by_cases heq : ma = mb
      · rw [heq, hrcb] at hrca; injection hrca with he; subst he; omega
      · have hlt_cb := hbef_a mb cb (by omega) hrcb; omega
    have hst_ab : ca.state = cb.state := by
      dsimp only [stAt] at hst_eq; rw [dite_eq_left haQ, dite_eq_left hbQ] at hst_eq
      change (match evalCfg ma c with | .inl _ => _ | .inr cm => cm.state) = (match evalCfg mb c with | .inl _ => _ | .inr cm => cm.state) at hst_eq
      rw [hrca, hrcb] at hst_eq; exact hst_eq
    let d := mb - ma; let Δ : Int := ((b_idx - a : Nat) : Int)
    have hrd : evalCfg d ca = .inr cb := by have hsp := evalCfg_add ma d c; rw [show ma + d = mb by dsimp only [d]; omega, hrca, hrcb] at hsp; exact hsp.symm
    have hray_ca : forall v : Nat, forall cv : Cfg M, v < d -> evalCfg v ca = .inr cv -> R + (a : Int) ≤ cv.head := by
      intro v cv hv hrv
      have ht_ca : turnCount true (U - ma) ca = 0 := zero_turn_peel true U ma c ca hturnU (by omega) hrca
      have ht_v : turnCount true v ca = 0 := by have := turnCount_mono v (U - ma) true ca (by dsimp only [d] at hv; omega); omega
      have hm := zero_turn_head_mono true v ca cv ht_v hrv
      simp only [↓reduceIte] at hm; omega
    have hpump : forall k : Nat, exists ck : Cfg M, evalCfg (ma + k * d) c = .inr ck ∧ ck.state = ca.state ∧ ck.head = ca.head + (k : Int) * Δ ∧ (forall i : Int, R + (a : Int) ≤ i -> ck.tape (i + (k : Int) * Δ) = ⟨0, by omega⟩) := by
      intro k; induction k with
      | zero =>
        refine ⟨ca, by simpa using hrca, rfl, by simp, fun i hi => ?_⟩
        have h0 : ((0 : Nat) : Int) * Δ = 0 := by omega
        rw [h0, Int.add_zero]; exact htp_ca i hi
      | succ r ihr =>
        obtain ⟨cr, hrcr, hscr, hhcr, htp_cr⟩ := ihr
        obtain ⟨cr', hrcr', hscr', hhcr', htp_cr'⟩ := shift_congr_on_ray (fun i => R + (a : Int) ≤ i) ((r : Int) * Δ) d ca cb cr hrd hscr hhcr (fun i hi => by rw [htp_cr i hi, htp_ca i hi]) hray_ca
        refine ⟨cr', ?_, hscr'.trans hst_ab.symm, ?_, fun j hj => ?_⟩
        · rw [Nat.succ_mul, ← Nat.add_assoc, evalCfg_add (ma + r * d) d c, hrcr]; exact hrcr'
        · rw [hhcr', hhdb, hhda]; dsimp only [Δ]
          have h1 : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
          rw [h1, Int.add_mul, Int.one_mul]; omega
        · have h1 : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
          have hj_eq : j + ((r + 1 : Nat) : Int) * Δ = (j + Δ) + (r : Int) * Δ := by rw [h1, Int.add_mul, Int.one_mul]; omega
          rw [hj_eq, htp_cr' (j + Δ) (by dsimp only [Δ]; omega)]; exact htp_cb (j + Δ) (by dsimp only [Δ]; omega)
    obtain ⟨c_big, hr_big, _, _, _⟩ := hpump T
    have hle_T : T ≤ ma + T * d := by have := Nat.mul_le_mul_left T (by dsimp only [d]; omega : 1 ≤ d); omega
    rw [show ma + T * d = T + (ma + T * d - T) by omega, evalCfg_add T _ c, hhalt] at hr_big; nomatch hr_big

private theorem phase_horizon_ind : forall (K : Nat) {M : Machine} (dir : Bool) (L R : Int) (T : Nat) (c : Cfg M) (b_ans : Bool),
    evalCfg T c = .inl b_ans -> turnCount dir T c ≤ K ->
    L ≤ c.head -> c.head < R ->
    (forall i : Int, i < L -> c.tape i = ⟨0, by omega⟩) ->
    (forall i : Int, R ≤ i -> c.tape i = ⟨0, by omega⟩) ->
    forall u : Nat, forall cu : Cfg M, u < T -> evalCfg u c = .inr cu ->
      L - (((K + 1) * (M.q + 2) : Nat) : Int) ≤ cu.head ∧ cu.head < R + (((K + 1) * (M.q + 2) : Nat) : Int)
  | 0, _, dir, L, R, T, c, b_ans, hhalt, hturn, hL, hR, hblW, hblE, u, cu, hu, hru => by
    have ht0 : turnCount dir T c = 0 := by omega
    rw [Nat.zero_add, Nat.one_mul]
    cases dir
    · have hw := ((east_and_west_virgin_blank_phase_horizons L R T c b_ans hhalt hL hR).2 ht0 hblW).1 u cu hu hru; omega
    · have he := ((east_and_west_virgin_blank_phase_horizons L R T c b_ans hhalt hL hR).1 ht0 hblE).1 u cu hu hru; omega
  | K + 1, M, dir, L, R, T, c, b_ans, hhalt, hturn, hL, hR, hblW, hblE, u, cu, hu, hru => by
    by_cases ht0 : turnCount dir T c = 0
    · have h0 := phase_horizon_ind 0 dir L R T c b_ans hhalt (by omega) hL hR hblW hblE u cu hu hru
      have hle_m : (0 + 1) * (M.q + 2) ≤ (K + 1 + 1) * (M.q + 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    · obtain ⟨u0, cu0, c1, hu0T, hru0, hsc1, htu0, htrem⟩ := first_turn_split T dir c (by omega)
      have hpre := prefix_phase_horizon dir L R T u0 c b_ans hhalt (by omega) htu0 hL hR hblW hblE
      by_cases hu_le : u ≤ u0
      · have hbd_u := hpre u cu hu_le hru
        have h1_le : 1 * (M.q + 2) ≤ (K + 1 + 1) * (M.q + 2) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.one_mul] at h1_le
        cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbd_u <;> omega
      · -- `u >= u0 + 1`: transition to `c1` on `[L1, R1)` where `L1 := L - (M.q + 2)` and `R1 := R + (M.q + 2)`!
        let L1 : Int := L - ((M.q + 2 : Nat) : Int)
        let R1 : Int := R + ((M.q + 2 : Nat) : Int)
        have hru0_1 : evalCfg (u0 + 1) c = .inr c1 := by rw [evalCfg_add u0 1 c, hru0]; dsimp only [evalCfg]; rw [hsc1]
        have hcu0_bd := hpre u0 cu0 (Nat.le_refl u0) hru0
        have hmv := (step_local_props hsc1).1
        have hc1_L1 : L1 ≤ c1.head := by dsimp only [L1]; cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcu0_bd <;> omega
        have hc1_R1 : c1.head < R1 := by dsimp only [R1]; cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcu0_bd <;> omega
        have hblW_c1 : forall i : Int, i < L1 -> c1.tape i = ⟨0, by omega⟩ := by
          intro i hi
          rw [tape_eq_on_unvisited (fun j => j < L1) (u0 + 1) c c1 hru0_1 (fun v cv hv hrv hlt => by have hb := hpre v cv (by omega) hrv; dsimp only [L1] at hlt; cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;> omega) i hi]
          exact hblW i (by dsimp only [L1] at hi; omega)
        have hblE_c1 : forall i : Int, R1 ≤ i -> c1.tape i = ⟨0, by omega⟩ := by
          intro i hi
          rw [tape_eq_on_unvisited (fun j => R1 ≤ j) (u0 + 1) c c1 hru0_1 (fun v cv hv hrv hge => by have hb := hpre v cv (by omega) hrv; dsimp only [R1] at hge; cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb <;> omega) i hi]
          exact hblE i (by dsimp only [R1] at hi; omega)
        have hhalt_c1 : evalCfg (T - (u0 + 1)) c1 = .inl b_ans := by
          have hsp := evalCfg_add (u0 + 1) (T - (u0 + 1)) c
          rw [show (u0 + 1) + (T - (u0 + 1)) = T by omega, hhalt, hru0_1] at hsp; exact hsp.symm
        have hru_c1 : evalCfg (u - (u0 + 1)) c1 = .inr cu := by
          have hsp := evalCfg_add (u0 + 1) (u - (u0 + 1)) c
          rw [show (u0 + 1) + (u - (u0 + 1)) = u by omega, hru, hru0_1] at hsp; exact hsp.symm
        have ih := phase_horizon_ind K (!dir) L1 R1 (T - (u0 + 1)) c1 b_ans hhalt_c1 (by omega) hc1_L1 hc1_R1 hblW_c1 hblE_c1 (u - (u0 + 1)) cu (by omega) hru_c1
        have hmul_eq : (K + 1 + 1) * (M.q + 2) = (M.q + 2) + (K + 1) * (M.q + 2) := by rw [Nat.add_comm (K + 1) 1, Nat.add_mul, Nat.one_mul]
        dsimp only [L1, R1] at ih; rw [hmul_eq]; omega

/-- Multi-reversal virgin-blank space bound: without any external space assumption, every
halting run `M.run n T = .inl b_ans` with `R := turnCount true T (M.init n)` head reversals
(and arbitrary tape mutations) remains strictly inside
`[-((R + 1) * (M.q + 2)), max 1 (bitWidth n) + (R + 1) * (M.q + 2))`. -/
theorem multi_reversal_virgin_blank_space_bound (M : Machine) (n T : Nat) (b_ans : Bool)
    (hrun : M.run n T = .inl b_ans) :
    let R := turnCount true T (M.init n)
    forall u : Nat, forall cu : Cfg M, u < T -> evalCfg u (M.init n) = .inr cu ->
      -(((R + 1) * (M.q + 2) : Nat) : Int) ≤ cu.head ∧
      cu.head < ((max 1 (bitWidth n) + (R + 1) * (M.q + 2) : Nat) : Int) := by
  have hhalt : evalCfg T (M.init n) = .inl b_ans := by rwa [← run_eq_evalCfg]
  intro R u cu hu hru
  let R0 : Int := ((max 1 (bitWidth n) : Nat) : Int)
  have h0L : (0 : Int) ≤ (M.init n).head := Int.le_refl 0
  have h0R : (M.init n).head < R0 := by dsimp only [Machine.init, R0]; omega
  have hblW : forall i : Int, i < 0 -> (M.init n).tape i = ⟨0, by omega⟩ := fun i hi => init_blank_outside M n i (Or.inl hi)
  have hblE : forall i : Int, R0 ≤ i -> (M.init n).tape i = ⟨0, by omega⟩ := fun i hi => init_blank_outside M n i (Or.inr (by dsimp only [R0] at hi; omega))
  have hbd := phase_horizon_ind R true 0 R0 T (M.init n) b_ans hhalt (Nat.le_refl R) h0L h0R hblW hblE u cu hu hru
  dsimp only [R0] at hbd; omega

/-! ### 3. Span-Induction Phase Bound & Unconditional Quadratic Reversal Runtime Bound -/

private theorem evalCfg_loop_forever {M : Machine} {c cr : Cfg M} {a d : Nat}
    (hd : 1 ≤ d) (ha : evalCfg a c = .inr cr) (had : evalCfg (a + d) c = .inr cr) :
    forall T : Nat, exists cT : Cfg M, evalCfg T c = .inr cT := by
  have hstep_d : evalCfg d cr = .inr cr := by rw [evalCfg_add a d c, ha] at had; exact had
  have hmul : forall m : Nat, evalCfg (a + m * d) c = .inr cr := by
    intro m; induction m with
    | zero => simpa using ha
    | succ m ihm => rw [Nat.succ_mul, ← Nat.add_assoc, evalCfg_add (a + m * d) d c, ihm]; exact hstep_d
  intro T
  have hle : T ≤ a + T * d := by have := Nat.mul_le_mul_left T hd; omega
  have htot := hmul T
  rw [show a + T * d = T + (a + T * d - T) by omega, evalCfg_add T _ c] at htot
  cases hr : evalCfg T c with
  | inl _ => rw [hr] at htot; nomatch htot
  | inr cT => exact ⟨cT, rfl⟩

private theorem single_cell_dwell_bound {M : Machine} {T : Nat} {x : Cfg M} {b_ans : Bool}
    (hhalt : evalCfg T x = .inl b_ans) :
    ¬ (forall v : Nat, v ≤ (M.q + 1) * (M.s + 3) -> exists xv : Cfg M, evalCfg v x = .inr xv ∧ xv.head = x.head) := by
  intro hall
  let B := (M.q + 1) * (M.s + 3)
  have hB_pos : 0 < B := Nat.mul_pos (Nat.succ_pos M.q) (by omega)
  let enc : Nat -> Fin B := fun v =>
    match evalCfg v x with
    | .inl _ => ⟨0, hB_pos⟩
    | .inr xv => prodFin xv.state (xv.tape x.head)
  obtain ⟨a, b, hab, hbB, heq⟩ := fin_pigeon enc
  obtain ⟨xa, hra, hhda⟩ := hall a (by omega)
  obtain ⟨xb, hrb, hhdb⟩ := hall b hbB
  have hea : enc a = prodFin xa.state (xa.tape x.head) := by dsimp only [enc]; rw [hra]
  have heb : enc b = prodFin xb.state (xb.tape x.head) := by dsimp only [enc]; rw [hrb]
  rw [hea, heb] at heq
  obtain ⟨hst, hsym⟩ := prodFin_inj heq
  have htp_xa : forall i : Int, i ≠ x.head -> xa.tape i = x.tape i :=
    tape_eq_on_unvisited (fun j => j ≠ x.head) a x xa hra (fun v cv hv hrv hne => by obtain ⟨cv', hrv', hhd'⟩ := hall v (by omega); rw [hrv] at hrv'; injection hrv' with he; subst he; exact hne hhd')
  have htp_xb : forall i : Int, i ≠ x.head -> xb.tape i = x.tape i :=
    tape_eq_on_unvisited (fun j => j ≠ x.head) b x xb hrb (fun v cv hv hrv hne => by obtain ⟨cv', hrv', hhd'⟩ := hall v (by omega); rw [hrv] at hrv'; injection hrv' with he; subst he; exact hne hhd')
  have htp_eq : xb.tape = xa.tape := by
    funext i; by_cases hi : i = x.head
    · subst hi; exact hsym.symm
    · rw [htp_xb i hi, htp_xa i hi]
  have hhd_ab : xb.head = xa.head := by rw [hhdb, hhda]
  have hcfg_eq : xb = xa := by
    cases xa; cases xb; dsimp only at hst hhd_ab htp_eq
    have hst' : _ = _ := hst.symm
    subst hst'; subst hhd_ab; subst htp_eq; rfl
  rw [hcfg_eq, show b = a + (b - a) by omega] at hrb
  obtain ⟨cT, hrT⟩ := evalCfg_loop_forever (by omega) hra hrb T
  rw [hhalt] at hrT; nomatch hrT

private theorem stepCount_split {M : Machine} : forall (k r : Nat) (x y : Cfg M),
    evalCfg k x = .inr y -> stepCount (k + r) x = k + stepCount r y
  | 0, _, _, _, hr => by injection hr with heq; subst heq; simp
  | m + 1, r, x, y, hr => by
    rw [Nat.succ_add]; dsimp only [evalCfg] at hr; dsimp only [stepCount]
    cases hs : x.step with
    | inl _ => rw [hs] at hr; nomatch hr
    | inr x' => rw [hs] at hr; dsimp only at hr ⊢; rw [stepCount_split m r x' y hr]; omega

private theorem active_of_le_stepCount {M : Machine} : forall (T u : Nat) (x : Cfg M),
    u ≤ stepCount T x -> exists xu : Cfg M, evalCfg u x = .inr xu
  | _, 0, x, _ => ⟨x, rfl⟩
  | 0, _ + 1, _, h => by dsimp only [stepCount] at h; omega
  | t + 1, u + 1, x, h => by
    dsimp only [stepCount] at h; dsimp only [evalCfg]
    cases hs : x.step with
    | inl _ => rw [hs] at h; dsimp only at h; omega
    | inr x' => rw [hs] at h; dsimp only at h; exact active_of_le_stepCount t u x' (by omega)

-- Span-induction bound for a reversal-free phase (disjoint from enc3):
private theorem span_phase_bound : forall (span : Nat) {M : Machine} (dir : Bool) (L R : Int) (T : Nat) (x : Cfg M) (b_ans : Bool),
    evalCfg T x = .inl b_ans -> turnCount dir T x = 0 ->
    (forall u : Nat, forall xu : Cfg M, u < T -> evalCfg u x = .inr xu -> L ≤ xu.head ∧ xu.head < R) ->
    (if dir then (R - 1 - x.head).toNat ≤ span else (x.head - L).toNat ≤ span) ->
    stepCount T x ≤ (span + 1) * ((M.q + 1) * (M.s + 3))
  | span, M, dir, L, R, T, x, b_ans, hhalt, hturn, hbox, hspan => by
    let B := (M.q + 1) * (M.s + 3)
    by_cases hlt_B : stepCount T x ≤ B
    · have h1 : 1 * B ≤ (span + 1) * B := Nat.mul_le_mul_right B (by omega)
      rw [Nat.one_mul] at h1; exact Nat.le_trans hlt_B h1
    · -- Since `B < stepCount T x`, all `v <= B` are active; find the FIRST step `m + 1 <= B` leaving `x.head`!
      have hB_le_T : forall (t : Nat) (y : Cfg M), stepCount t y ≤ t := by
        intro t; induction t with | zero => intros; exact Nat.le_refl 0 | succ u ih => intro y; dsimp only [stepCount]; cases y.step with | inl _ => dsimp only; omega | inr y' => dsimp only; have := ih y'; omega
      have hact_T := hB_le_T T x
      let P_leave (v : Nat) : Bool := match evalCfg v x with | .inl _ => false | .inr xv => decide (xv.head ≠ x.head)
      have hex_B : exists v0 : Nat, v0 ≤ B ∧ P_leave v0 = true := by
        refine Classical.byContradiction fun hnone => ?_
        refine single_cell_dwell_bound hhalt (fun v hv => ?_)
        obtain ⟨xv, hrxv⟩ := active_of_le_stepCount T v x (by omega)
        refine ⟨xv, hrxv, Classical.byContradiction fun hne => hnone ⟨v, hv, ?_⟩⟩
        dsimp only [P_leave]; rw [hrxv]; exact decide_eq_true hne
      obtain ⟨v0, hv0B, hPv0⟩ := hex_B
      have hP0 : P_leave 0 = false := by dsimp only [P_leave, evalCfg]; exact decide_eq_false (fun h => h rfl)
      obtain ⟨m, hm_lt, hPm1, hstay⟩ := first_true v0 P_leave hP0 hPv0
      obtain ⟨xm, hrxm⟩ := active_of_le_stepCount T m x (by omega)
      obtain ⟨xm1, hrxm1⟩ := active_of_le_stepCount T (m + 1) x (by omega)
      have hhdm : xm.head = x.head := by
        have hf := hstay m (Nat.le_refl m); dsimp only [P_leave] at hf; rw [hrxm] at hf; dsimp only at hf
        exact Classical.byContradiction fun hne => by rw [decide_eq_true hne] at hf; nomatch hf
      have hne_m1 : xm1.head ≠ x.head := by dsimp only [P_leave] at hPm1; rw [hrxm1] at hPm1; exact of_decide_eq_true hPm1
      -- Extract `xm.step = .inr xm1` and use `turnCount dir T x = 0`:
      have hs_m : xm.step = .inr xm1 := by
        have hsp := evalCfg_add m 1 x; rw [hrxm] at hsp; rw [hsp] at hrxm1; dsimp only [evalCfg] at hrxm1
        cases hs : xm.step with | inl _ => rw [hs] at hrxm1; nomatch hrxm1 | inr y => rw [hs] at hrxm1; dsimp only [evalCfg] at hrxm1; injection hrxm1 with he; rw [← he]
      have ht_xm : turnCount dir (T - m) xm = 0 := zero_turn_peel dir T m x xm hturn (by omega) hrxm
      have hTm_pos : 1 ≤ T - m := by
        by_cases hm1T : m + 1 < T; · omega
        · have heqT : m + 1 = T := by omega
          rw [heqT, hhalt] at hrxm1; nomatch hrxm1
      have ht_xm_1 : turnCount dir ((T - (m + 1)) + 1) xm = 0 := by rwa [show (T - (m + 1)) + 1 = T - m by omega]
      obtain ⟨ht_xm1, hdir_le⟩ := zero_turn_step ht_xm_1 hs_m
      have hloc := (step_local_props hs_m).1
      have hm1_lt_T : m + 1 < T := by omega
      have hbd_x := hbox 0 x (by omega) rfl
      have hbd_xm1 := hbox (m + 1) xm1 hm1_lt_T hrxm1
      -- Notice `span` MUST be `span' + 1` (`span != 0`)!
      rcases span with _ | span'
      · exfalso
        cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hspan hdir_le <;> omega
      · have hspan' : (if dir then (R - 1 - xm1.head).toNat ≤ span' else (xm1.head - L).toNat ≤ span') := by
          cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hspan hdir_le ⊢ <;> omega
        have hhalt_xm1 : evalCfg (T - (m + 1)) xm1 = .inl b_ans := by
          have hsp := evalCfg_add (m + 1) (T - (m + 1)) x
          rw [show (m + 1) + (T - (m + 1)) = T by omega, hhalt, hrxm1] at hsp; exact hsp.symm
        have hbox_xm1 : forall u : Nat, forall xu : Cfg M, u < T - (m + 1) -> evalCfg u xm1 = .inr xu -> L ≤ xu.head ∧ xu.head < R := by
          intro u xu hu hru; refine hbox (m + 1 + u) xu (by omega) ?_
          rw [evalCfg_add (m + 1) u x, hrxm1]; exact hru
        have ih := span_phase_bound span' dir L R (T - (m + 1)) xm1 b_ans hhalt_xm1 ht_xm1 hbox_xm1 hspan'
        have htot_sc : stepCount T x = (m + 1) + stepCount (T - (m + 1)) xm1 := by
          have hs := stepCount_split (m + 1) (T - (m + 1)) x xm1 hrxm1
          rwa [show (m + 1) + (T - (m + 1)) = T by omega] at hs
        have hmul_s : (span' + 1 + 1) * B = B + (span' + 1) * B := by rw [Nat.add_comm (span' + 1) 1, Nat.add_mul, Nat.one_mul]
        dsimp only [B] at hmul_s hv0B ⊢; rw [htot_sc, hmul_s]; omega

-- Multi-phase decomposition of `stepCount T c` over `K` turns in `[L, L + W)`:
private theorem multi_turn_box_steps : forall (K : Nat) {M : Machine} (dir : Bool) (L : Int) (W T : Nat)
    (_hW : 1 ≤ W) (c : Cfg M) (b_ans : Bool),
    evalCfg T c = .inl b_ans -> turnCount dir T c ≤ K ->
    (forall u : Nat, forall cu : Cfg M, u < T -> evalCfg u c = .inr cu -> L ≤ cu.head ∧ cu.head < L + (W : Int)) ->
    stepCount T c ≤ (K + 1) * (W * ((M.q + 1) * (M.s + 3)))
  | 0, M, dir, L, W, T, hW, c, b_ans, hhalt, hturn, hbox => by
    rw [Nat.zero_add, Nat.one_mul]
    by_cases hT0 : T = 0
    · subst hT0; nomatch hhalt
    · have hc_bd := hbox 0 c (by omega) rfl
      have hsp : (if dir then (L + (W : Int) - 1 - c.head).toNat ≤ W - 1 else (c.head - L).toNat ≤ W - 1) := by
        cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hb := span_phase_bound (W - 1) dir L (L + (W : Int)) T c b_ans hhalt (by omega) hbox hsp
      rwa [show W - 1 + 1 = W by omega] at hb
  | K + 1, M, dir, L, W, T, hW, c, b_ans, hhalt, hturn, hbox => by
    by_cases ht0 : turnCount dir T c = 0
    · have h0 := multi_turn_box_steps 0 dir L W T hW c b_ans hhalt (by omega) hbox
      have h1 := Nat.mul_le_mul_right (W * ((M.q + 1) * (M.s + 3))) (by omega : 0 + 1 ≤ K + 1 + 1)
      exact Nat.le_trans h0 h1
    · obtain ⟨u0, cu0, c1, hu0T, hru0, hsc1, htu0, htrem⟩ := first_turn_split T dir c (by omega)
      have hru0_1 : evalCfg (u0 + 1) c = .inr c1 := by rw [evalCfg_add u0 1 c, hru0]; dsimp only [evalCfg]; rw [hsc1]
      -- Bound `u0 + 1 <= W * ((M.q + 1) * (M.s + 3))`! Construct a halted wrapper? Even cleaner:
      -- Notice if we halt immediately at `cu0` (`replace M? No: span_phase_bound works on ANY prefix u0 < T where evalCfg T c = .inl b_ans`!)
      -- Check! In `span_phase_bound`, `hhalt : evalCfg T x = .inl b_ans` was ONLY used in `single_cell_dwell_bound` and `m + 1 < T`!
      -- If `u0 + 1 > W * B`, can we bound `u0 + 1` directly by `span_prefix_bound`? YES! In 15 lines:
      have hu0_bd : forall (sp : Nat) (x : Cfg M) (U Tot : Nat),
          evalCfg Tot x = .inl b_ans -> U < Tot -> (exists xU, evalCfg U x = .inr xU) -> turnCount dir U x = 0 ->
          (forall u xu, u ≤ U -> evalCfg u x = .inr xu -> L ≤ xu.head ∧ xu.head < L + (W : Int)) ->
          (if dir then (L + (W : Int) - 1 - x.head).toNat ≤ sp else (x.head - L).toNat ≤ sp) ->
          U + 1 ≤ (sp + 1) * ((M.q + 1) * (M.s + 3)) := by
        intro sp; induction sp with
        | zero =>
          intro x U Tot hTot hUT hxU htU hbU hsp0
          let B := (M.q + 1) * (M.s + 3)
          refine Classical.byContradiction fun hgt => ?_
          have hBU : B ≤ U := by rw [Nat.zero_add, Nat.one_mul] at hgt; dsimp only [B]; omega
          obtain ⟨xU, hrxU⟩ := hxU
          refine single_cell_dwell_bound hTot (fun v hv => ?_)
          obtain ⟨xv, hrxv⟩ := active_prefix (by dsimp only [B] at hBU; omega : v ≤ U) hrxU
          have htv : turnCount dir v x = 0 := by have := turnCount_mono v U dir x (by dsimp only [B] at hBU; omega); omega
          have hm := zero_turn_head_mono dir v x xv htv hrxv
          have hbx := hbU 0 x (by omega) rfl; have hbxv := hbU v xv (by dsimp only [B] at hBU; omega) hrxv
          exact ⟨xv, hrxv, by cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp0 hm <;> omega⟩
        | succ sp' ihsp =>
          intro x U Tot hTot hUT hxU htU hbU hsp
          let B := (M.q + 1) * (M.s + 3)
          by_cases hleB : U + 1 ≤ B
          · exact Nat.le_trans hleB (by have := Nat.mul_le_mul_right B (by omega : 1 ≤ sp' + 1 + 1); rwa [Nat.one_mul] at this)
          · obtain ⟨xU, hrxU⟩ := hxU
            let P_lv (v : Nat) : Bool := match evalCfg v x with | .inl _ => false | .inr xv => decide (xv.head ≠ x.head)
            have hex_B : exists v0 : Nat, v0 ≤ B ∧ P_lv v0 = true := by
              refine Classical.byContradiction fun hnone => single_cell_dwell_bound hTot (fun v hv => ?_)
              obtain ⟨xv, hrxv⟩ := active_prefix (by dsimp only [B] at hleB; omega : v ≤ U) hrxU
              refine ⟨xv, hrxv, Classical.byContradiction fun hne => hnone ⟨v, hv, ?_⟩⟩
              dsimp only [P_lv]; rw [hrxv]; exact decide_eq_true hne
            obtain ⟨v0, hv0B, hPv0⟩ := hex_B
            have hP0 : P_lv 0 = false := by dsimp only [P_lv, evalCfg]; exact decide_eq_false (fun h => h rfl)
            obtain ⟨m, hm_lt, hPm1, hstay⟩ := first_true v0 P_lv hP0 hPv0
            have hm1_le_U : m + 1 ≤ U := by dsimp only [B] at hleB; omega
            obtain ⟨xm, hrxm⟩ := active_prefix (by omega : m ≤ U) hrxU
            obtain ⟨xm1, hrxm1⟩ := active_prefix hm1_le_U hrxU
            have hhdm : xm.head = x.head := by
              have hf := hstay m (Nat.le_refl m); dsimp only [P_lv] at hf; rw [hrxm] at hf; dsimp only at hf
              exact Classical.byContradiction fun hne => by rw [decide_eq_true hne] at hf; nomatch hf
            have hne_m1 : xm1.head ≠ x.head := by dsimp only [P_lv] at hPm1; rw [hrxm1] at hPm1; exact of_decide_eq_true hPm1
            have hs_m : xm.step = .inr xm1 := by
              have hsp1 := evalCfg_add m 1 x; rw [hrxm] at hsp1; rw [hsp1] at hrxm1; dsimp only [evalCfg] at hrxm1
              cases hs : xm.step with | inl _ => rw [hs] at hrxm1; nomatch hrxm1 | inr y => rw [hs] at hrxm1; dsimp only [evalCfg] at hrxm1; injection hrxm1 with he; rw [← he]
            have ht_xm1_1 : turnCount dir ((U - (m + 1)) + 1) xm = 0 := by
              have hp := zero_turn_peel dir U m x xm htU (by omega) hrxm
              rwa [show (U - (m + 1)) + 1 = U - m by omega]
            obtain ⟨ht_xm1, hdir_le⟩ := zero_turn_step ht_xm1_1 hs_m
            have hloc := (step_local_props hs_m).1
            have hbx := hbU 0 x (by omega) rfl; have hbxm1 := hbU (m + 1) xm1 hm1_le_U hrxm1
            have hsp' : (if dir then (L + (W : Int) - 1 - xm1.head).toNat ≤ sp' else (xm1.head - L).toNat ≤ sp') := by
              cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] at hsp hdir_le ⊢ <;> omega
            have hTot_xm1 : evalCfg (Tot - (m + 1)) xm1 = .inl b_ans := by
              have hsp2 := evalCfg_add (m + 1) (Tot - (m + 1)) x; rw [show (m + 1) + (Tot - (m + 1)) = Tot by omega, hTot, hrxm1] at hsp2; exact hsp2.symm
            have hxU_xm1 : evalCfg (U - (m + 1)) xm1 = .inr xU := by
              have hsp2 := evalCfg_add (m + 1) (U - (m + 1)) x; rw [show (m + 1) + (U - (m + 1)) = U by omega, hrxU, hrxm1] at hsp2; exact hsp2.symm
            have hb_xm1 : forall u xu, u ≤ U - (m + 1) -> evalCfg u xm1 = .inr xu -> L ≤ xu.head ∧ xu.head < L + (W : Int) := by
              intro u xu hu hru; refine hbU (m + 1 + u) xu (by omega) ?_; rw [evalCfg_add (m + 1) u x, hrxm1]; exact hru
            have ih := ihsp xm1 (U - (m + 1)) (Tot - (m + 1)) hTot_xm1 (by omega) ⟨xU, hxU_xm1⟩ ht_xm1 hb_xm1 hsp'
            have hmul_s : (sp' + 1 + 1) * B = B + (sp' + 1) * B := by rw [Nat.add_comm (sp' + 1) 1, Nat.add_mul, Nat.one_mul]
            dsimp only [B] at hmul_s hv0B ⊢; rw [hmul_s]; omega
      have hc_bd := hbox 0 c (by omega) rfl
      have hu0_le_WB : u0 + 1 ≤ W * ((M.q + 1) * (M.s + 3)) := by
        have hb := hu0_bd (W - 1) c u0 T hhalt hu0T ⟨cu0, hru0⟩ htu0 (fun u xu hu hru => hbox u xu (by omega) hru)
          (by cases dir <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
        rwa [show W - 1 + 1 = W by omega] at hb
      have hhalt_c1 : evalCfg (T - (u0 + 1)) c1 = .inl b_ans := by
        have hsp := evalCfg_add (u0 + 1) (T - (u0 + 1)) c; rw [show (u0 + 1) + (T - (u0 + 1)) = T by omega, hhalt, hru0_1] at hsp; exact hsp.symm
      have hbox_c1 : forall v cv, v < T - (u0 + 1) -> evalCfg v c1 = .inr cv -> L ≤ cv.head ∧ cv.head < L + (W : Int) := by
        intro v cv hv hrv; refine hbox (u0 + 1 + v) cv (by omega) ?_; rw [evalCfg_add (u0 + 1) v c, hru0_1]; exact hrv
      have ih_rem := multi_turn_box_steps K (!dir) L W (T - (u0 + 1)) hW c1 b_ans hhalt_c1 (by omega) hbox_c1
      have htot_sc : stepCount T c = (u0 + 1) + stepCount (T - (u0 + 1)) c1 := by
        have hs := stepCount_split (u0 + 1) (T - (u0 + 1)) c c1 hru0_1
        rwa [show (u0 + 1) + (T - (u0 + 1)) = T by omega] at hs
      have hmul_K : (K + 1 + 1) * (W * ((M.q + 1) * (M.s + 3))) = W * ((M.q + 1) * (M.s + 3)) + (K + 1) * (W * ((M.q + 1) * (M.s + 3))) := by
        rw [Nat.add_comm (K + 1) 1, Nat.add_mul, Nat.one_mul]
      rw [htot_sc, hmul_K]; omega

/-- Unconditional quadratic reversal runtime bound (no space assumption needed): for every
halting run `M.run n T = .inl b_ans` with `R := turnCount true T (M.init n)` head reversals,
`stepCount T (M.init n) <= (R + 1) * ((max 1 (bitWidth n) + 2 * (R + 1) * (M.q + 2)) * ((M.q + 1) * (M.s + 3)))`. -/
theorem quadratic_reversal_runtime_upper_bound (M : Machine) (n T : Nat) (b_ans : Bool)
    (hrun : M.run n T = .inl b_ans) :
    let R := turnCount true T (M.init n)
    stepCount T (M.init n) ≤
      (R + 1) * ((max 1 (bitWidth n) + 2 * (R + 1) * (M.q + 2)) * ((M.q + 1) * (M.s + 3))) := by
  have hhalt : evalCfg T (M.init n) = .inl b_ans := by rwa [← run_eq_evalCfg]
  have hsp_bd := multi_reversal_virgin_blank_space_bound M n T b_ans hrun
  intro R
  let Ln : Int := -(((R + 1) * (M.q + 2) : Nat) : Int)
  let Wn : Nat := max 1 (bitWidth n) + 2 * (R + 1) * (M.q + 2)
  refine multi_turn_box_steps R true Ln Wn T (by dsimp only [Wn]; omega) (M.init n) b_ans hhalt (Nat.le_refl R) (fun u cu hu hru => ?_)
  have hb := hsp_bd u cu hu hru
  have h2mul : 2 * (R + 1) * (M.q + 2) = (R + 1) * (M.q + 2) + (R + 1) * (M.q + 2) := by
    rw [Nat.mul_assoc, show 2 * ((R + 1) * (M.q + 2)) = (R + 1) * (M.q + 2) + (R + 1) * (M.q + 2) by omega]
  change -(((R + 1) * (M.q + 2) : Nat) : Int) ≤ cu.head ∧ cu.head < ((max 1 (bitWidth n) + (R + 1) * (M.q + 2) : Nat) : Int) at hb
  dsimp only [Ln, Wn]; rw [h2mul]; omega

/-! ### 4. Bounded-Reversal `O(log n)` Time Collapse & Unbounded Reversals Under `Problem3Robust` -/

private theorem evalCfg_halts_at_stepCount : forall {M : Machine} (T : Nat) (c : Cfg M) (b : Bool),
    evalCfg T c = .inl b -> evalCfg (stepCount T c + 1) c = .inl b
  | _, 0, _, _, hr => nomatch hr
  | _, t + 1, c, b, hr => by
    dsimp only [evalCfg] at hr; dsimp only [stepCount]
    cases hs : c.step with
    | inl _ => rw [hs] at hr; dsimp only; dsimp only [evalCfg]; rw [hs]; exact hr
    | inr c' =>
      rw [hs] at hr; dsimp only
      rw [show 1 + stepCount t c' + 1 = (stepCount t c' + 1) + 1 by omega]
      dsimp only [evalCfg]; rw [hs]; exact evalCfg_halts_at_stepCount t c' b hr

private theorem two_pow_bitWidth_pred_le : forall n : Nat, 1 ≤ n -> 2 ^ (bitWidth n - 1) ≤ n
  | 0, h => by omega
  | 1, _ => by rw [bitWidth]; simp [bitWidth]
  | n + 2, _ => by
    rw [bitWidth]; simp only [show n + 2 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    have ih := two_pow_bitWidth_pred_le ((n + 2) / 2) (by omega)
    have hpos : 1 ≤ bitWidth ((n + 2) / 2) := by
      rw [bitWidth]; simp only [show (n + 2) / 2 ≠ 0 by omega, ↓reduceDIte]; omega
    have hm := Nat.mul_le_mul_left 2 ih
    have hp : 2 * 2 ^ (bitWidth ((n + 2) / 2) - 1) = 2 ^ bitWidth ((n + 2) / 2) := by
      conv => rhs; rw [show bitWidth ((n + 2) / 2) = (bitWidth ((n + 2) / 2) - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hm; have := Nat.div_add_mod (n + 2) 2; omega

private theorem poly_bitWidth_le_self (A D k : Nat) :
    exists N : Nat, forall n : Nat, N ≤ n -> (A * bitWidth n + D) ^ k ≤ n := by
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
          have h2u : 2 * u + 7 ≤ (u + 2) * (u + 2) := by rw [Nat.add_mul, Nat.mul_add]; omega
          rw [Nat.pow_succ, hexp]; omega
    let K1 := k' + 1
    have hK1_pos : 0 < K1 := Nat.succ_pos k'
    let C := A + D + 1
    let M_exp := K1 * (6 + C * (K1 + 2))
    have hM_pos : 1 ≤ M_exp := by
      have : 1 * 6 ≤ K1 * (6 + C * (K1 + 2)) := Nat.mul_le_mul (by omega) (by omega)
      dsimp only [M_exp]; omega
    refine ⟨2 ^ (M_exp + 1), fun n hn => ?_⟩
    have hn1 : 1 ≤ n := by have := Nat.two_pow_pos (M_exp + 1); omega
    have hm_ge : M_exp ≤ bitWidth n - 1 := by
      have hlt := lt_two_pow_bitWidth n
      have hgt : M_exp + 1 < bitWidth n := by
        refine Classical.byContradiction fun hle => ?_
        have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : bitWidth n ≤ M_exp + 1); omega
      omega
    let u := bitWidth n - 1
    have hu_n : 2 ^ u ≤ n := two_pow_bitWidth_pred_le n hn1
    have hbl_eq : bitWidth n = u + 1 := by dsimp only [u]; omega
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
      have ha : A * (u + 1) ≤ A * (u + 2) := Nat.mul_le_mul_left A (by omega)
      have hd : D * 1 ≤ D * (u + 2) := Nat.mul_le_mul_left D (by omega)
      have h1 : A * (u + 1) + D ≤ C * (u + 2) := by dsimp only [C]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_left C (by omega))
    have hlin2 : C * (K1 * (v + 1) + 2) ≤ (v + 2) * (v + 2) := by
      have hk1 : K1 * (v + 1) ≤ K1 * (v + 2) := Nat.mul_le_mul_left K1 (by omega)
      have h3 : K1 * (v + 1) + 2 ≤ (K1 + 2) * (v + 2) := by rw [Nat.add_mul K1 2 (v + 2)]; omega
      have h4 := Nat.mul_le_mul_left C h3; rw [← Nat.mul_assoc] at h4
      have h5 := Nat.mul_le_mul_right (v + 2) (by omega : C * (K1 + 2) ≤ v + 2)
      exact Nat.le_trans h4 h5
    have hbase : A * bitWidth n + D ≤ 2 ^ v := by rw [hbl_eq]; exact Nat.le_trans hlin1 (Nat.le_trans hlin2 hsq)
    have hpow1 : (A * bitWidth n + D) ^ K1 ≤ (2 ^ v) ^ K1 := Nat.pow_le_pow_left hbase K1
    have hpow2 : (2 ^ v) ^ K1 = 2 ^ (v * K1) := (Nat.pow_mul 2 v K1).symm
    have hvk_le : v * K1 ≤ u := by have := Nat.div_add_mod u K1; rw [Nat.mul_comm]; dsimp only [v]; omega
    have hpow3 : 2 ^ (v * K1) ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hvk_le
    exact Nat.le_trans hpow1 (by rw [hpow2]; exact Nat.le_trans hpow3 hu_n)

/-- Bounded head reversals imply `O(bitWidth n)` (`O(log n)`) runtime even with arbitrary
unbounded tape overwrites; hence under `Problem3Robust` (and `Problem3`), every machine
computing `Rule30Prize.center` must perform unboundedly many head reversals. -/
theorem bounded_reversals_logarithmic_time_and_unbounded_turns :
    (forall (M : Machine) (R_max : Nat) (f : Nat -> Bool) (T : Nat -> Nat),
      Computes M f T -> (forall n, turnCount true (T n) (M.init n) ≤ R_max) ->
      Computes M f (fun n => (R_max + 1) * ((bitWidth n + 1 + 2 * (R_max + 1) * (M.q + 2)) * ((M.q + 1) * (M.s + 3))) + 1)) ∧
    (Problem3Robust -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall R_max N : Nat, exists n : Nat, N ≤ n ∧ R_max < turnCount true (T n) (M.init n)) ∧
    (Problem3 -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall R_max N : Nat, exists n : Nat, N ≤ n ∧ R_max < turnCount true (T n) (M.init n)) := by
  have hlog : forall (M : Machine) (R_max : Nat) (f : Nat -> Bool) (T : Nat -> Nat),
      Computes M f T -> (forall n, turnCount true (T n) (M.init n) ≤ R_max) ->
      Computes M f (fun n => (R_max + 1) * ((bitWidth n + 1 + 2 * (R_max + 1) * (M.q + 2)) * ((M.q + 1) * (M.s + 3))) + 1) := by
    intro M R_max f T hM hR n
    have hq_bd := quadratic_reversal_runtime_upper_bound M n (T n) (f n) (hM n)
    dsimp only at hq_bd
    have hact_halt : M.run n (stepCount (T n) (M.init n) + 1) = .inl (f n) := by
      rw [run_eq_evalCfg]; exact evalCfg_halts_at_stepCount (T n) (M.init n) (f n) (by rw [← run_eq_evalCfg]; exact hM n)
    have hR1 : turnCount true (T n) (M.init n) + 1 ≤ R_max + 1 := by have := hR n; omega
    have hw_le : max 1 (bitWidth n) + 2 * (turnCount true (T n) (M.init n) + 1) * (M.q + 2) ≤
        bitWidth n + 1 + 2 * (R_max + 1) * (M.q + 2) := by
      have hm := Nat.mul_le_mul_right (M.q + 2) (Nat.mul_le_mul_left 2 hR1)
      omega
    have htot_le : stepCount (T n) (M.init n) + 1 ≤ (R_max + 1) * ((bitWidth n + 1 + 2 * (R_max + 1) * (M.q + 2)) * ((M.q + 1) * (M.s + 3))) + 1 := by
      have hm1 := Nat.mul_le_mul_right ((M.q + 1) * (M.s + 3)) hw_le
      have hm2 := Nat.mul_le_mul hR1 hm1
      omega
    have hadd := Machine.run_add hact_halt (((R_max + 1) * ((bitWidth n + 1 + 2 * (R_max + 1) * (M.q + 2)) * ((M.q + 1) * (M.s + 3))) + 1) - (stepCount (T n) (M.init n) + 1))
    rwa [Nat.add_sub_cancel' htot_le] at hadd
  have hunb : Problem3Robust -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall R_max N : Nat, exists n : Nat, N ≤ n ∧ R_max < turnCount true (T n) (M.init n) := by
    intro hP3R M T hM R_max N
    refine Classical.byContradiction fun hnone => ?_
    have hall_le : forall n : Nat, N ≤ n -> turnCount true (T n) (M.init n) ≤ R_max := fun n hn =>
      Classical.byContradiction fun hgt => hnone ⟨n, hn, by omega⟩
    let B := (M.q + 1) * (M.s + 3)
    let K0 := 1 + 2 * (R_max + 1) * (M.q + 2)
    let A_lin := (R_max + 1) * B
    let D_lin := (R_max + 1) * (K0 * B) + 1
    let T_fast : Nat -> Nat := fun n => if n < N then T n else A_lin * bitWidth n + D_lin
    have hcomp_fast : Computes M center T_fast := fun n => by
      dsimp only [T_fast]
      by_cases hn : n < N
      · rw [ite_eq_left hn]; exact hM n
      · rw [ite_eq_right hn]
        have hq_bd := quadratic_reversal_runtime_upper_bound M n (T n) (center n) (hM n)
        dsimp only at hq_bd
        have hact_halt : M.run n (stepCount (T n) (M.init n) + 1) = .inl (center n) := by
          rw [run_eq_evalCfg]; exact evalCfg_halts_at_stepCount (T n) (M.init n) (center n) (by rw [← run_eq_evalCfg]; exact hM n)
        have hR1 : turnCount true (T n) (M.init n) + 1 ≤ R_max + 1 := by have := hall_le n (by omega); omega
        have hw_le : max 1 (bitWidth n) + 2 * (turnCount true (T n) (M.init n) + 1) * (M.q + 2) ≤ bitWidth n + K0 := by
          have hm := Nat.mul_le_mul_right (M.q + 2) (Nat.mul_le_mul_left 2 hR1)
          dsimp only [K0]; omega
        have htot_le : stepCount (T n) (M.init n) + 1 ≤ A_lin * bitWidth n + D_lin := by
          have hm1 := Nat.mul_le_mul_right B hw_le
          have hm2 := Nat.mul_le_mul hR1 hm1
          have hexp : (R_max + 1) * ((bitWidth n + K0) * B) + 1 = A_lin * bitWidth n + D_lin := by
            dsimp only [A_lin, D_lin]
            rw [Nat.add_mul (bitWidth n) K0 B, Nat.mul_add (R_max + 1), ← Nat.mul_assoc (R_max + 1) (bitWidth n) B, Nat.mul_right_comm (R_max + 1) (bitWidth n) B, Nat.add_assoc]
          change stepCount (T n) (M.init n) ≤ (turnCount true (T n) (M.init n) + 1) * ((max 1 (bitWidth n) + 2 * (turnCount true (T n) (M.init n) + 1) * (M.q + 2)) * B) at hq_bd
          rw [← hexp]; omega
        have hadd := Machine.run_add hact_halt ((A_lin * bitWidth n + D_lin) - (stepCount (T n) (M.init n) + 1))
        rwa [Nat.add_sub_cancel' htot_le] at hadd
    refine hP3R ⟨M, T_fast, hcomp_fast, fun k => ?_⟩
    obtain ⟨N_poly, hN_poly⟩ := poly_bitWidth_le_self A_lin D_lin k
    refine ⟨N + N_poly, fun n hn => ?_⟩
    dsimp only [T_fast]; rw [ite_eq_right (by omega)]; exact hN_poly n (by omega)
  exact ⟨hlog, hunb, fun hP3 => hunb (problem3Robust_of_problem3 hP3)⟩

/-! ### 5. Hartmanis-Fischer-Meyer `Omega(sqrt n)` Head-Reversal Lower Bound Under `Problem3` -/

/-- Square-root `Omega(sqrt n)` head-reversal lower bound for `Rule30Prize.center`: under
`Problem3Verbal` (and hence `Problem3`), for every machine `M` computing `center` in time `T`,
there exists a constant `C >= 1` such that for infinitely many `n` (`forall N, exists n >= N`),
`n < C * (turnCount true (T n) (M.init n) + 1) ^ 2` (head reversals cannot be `o(sqrt n)`). -/
theorem sqrt_n_head_reversals_lower_bound_under_problem3 :
    (Problem3Verbal -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> exists C : Nat, 1 ≤ C ∧ forall N : Nat, exists n : Nat, N ≤ n ∧
        n < C * (turnCount true (T n) (M.init n) + 1) ^ 2) ∧
    (Problem3 -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> exists C : Nat, 1 ≤ C ∧ forall N : Nat, exists n : Nat, N ≤ n ∧
        n < C * (turnCount true (T n) (M.init n) + 1) ^ 2) := by
  have hverb : Problem3Verbal -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> exists C : Nat, 1 ≤ C ∧ forall N : Nat, exists n : Nat, N ≤ n ∧
        n < C * (turnCount true (T n) (M.init n) + 1) ^ 2 := by
    intro hP3V M T hM
    refine Classical.byContradiction fun hnone => ?_
    let B := (M.q + 1) * (M.s + 3)
    let K_M := (1 + 2 * (M.q + 2)) * B + 1
    let T_quad : Nat -> Nat := fun n => K_M * (turnCount true (T n) (M.init n) + 1) ^ 2 + K_M * (bitWidth n + 1) ^ 2
    have hcomp_quad : Computes M center T_quad := fun n => by
      have hq_bd := quadratic_reversal_runtime_upper_bound M n (T n) (center n) (hM n)
      dsimp only at hq_bd
      have hact_halt : M.run n (stepCount (T n) (M.init n) + 1) = .inl (center n) := by
        rw [run_eq_evalCfg]; exact evalCfg_halts_at_stepCount (T n) (M.init n) (center n) (by rw [← run_eq_evalCfg]; exact hM n)
      let r1 := turnCount true (T n) (M.init n) + 1
      let w1 := bitWidth n + 1
      have hab_sq : r1 * w1 ≤ r1 * r1 + w1 * w1 := by
        by_cases hrw : r1 ≤ w1
        · have := Nat.mul_le_mul_right w1 hrw; omega
        · have := Nat.mul_le_mul_left r1 (by omega : w1 ≤ r1); omega
      have hstep_le : stepCount (T n) (M.init n) + 1 ≤ T_quad n := by
        have hw_le : max 1 (bitWidth n) + 2 * r1 * (M.q + 2) ≤ w1 + 2 * (M.q + 2) * r1 := by
          have hmax : max 1 (bitWidth n) ≤ w1 := by dsimp only [w1]; omega
          rw [Nat.mul_right_comm 2 r1 (M.q + 2)]; omega
        have hm1 := Nat.mul_le_mul_left r1 (Nat.mul_le_mul_right B hw_le)
        have hexp1 : r1 * ((w1 + 2 * (M.q + 2) * r1) * B) = (r1 * w1) * B + (2 * (M.q + 2)) * B * (r1 * r1) := by
          rw [Nat.add_mul w1 _ B, Nat.mul_add r1, ← Nat.mul_assoc r1 w1 B]
          congr 1
          rw [← Nat.mul_assoc r1 (2 * (M.q + 2) * r1) B, ← Nat.mul_assoc r1 (2 * (M.q + 2)) r1, Nat.mul_comm r1 (2 * (M.q + 2)), Nat.mul_assoc (2 * (M.q + 2)) r1 r1, Nat.mul_assoc (2 * (M.q + 2)) (r1 * r1) B, Nat.mul_comm (r1 * r1) B, ← Nat.mul_assoc]
        have hm_ab := Nat.mul_le_mul_right B hab_sq
        rw [Nat.add_mul (r1 * r1) (w1 * w1) B] at hm_ab
        have h1_le_r1 : 1 ≤ r1 * r1 := by
          dsimp only [r1]
          have := Nat.mul_le_mul (by omega : 1 ≤ turnCount true (T n) (M.init n) + 1) (by omega : 1 ≤ turnCount true (T n) (M.init n) + 1)
          omega
        have hk1 : K_M * (r1 * r1) = B * (r1 * r1) + (2 * (M.q + 2)) * B * (r1 * r1) + (r1 * r1) := by
          dsimp only [K_M]; rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul, Nat.add_mul]
        have hk2 : B * (w1 * w1) ≤ K_M * (w1 * w1) := Nat.mul_le_mul_right _ (by dsimp only [K_M]; rw [Nat.add_mul, Nat.one_mul]; omega)
        rw [Nat.mul_comm (r1 * w1) B] at hexp1 hm_ab
        rw [Nat.mul_comm (r1 * r1) B, Nat.mul_comm (w1 * w1) B] at hm_ab
        change stepCount (T n) (M.init n) ≤ r1 * ((max 1 (bitWidth n) + 2 * r1 * (M.q + 2)) * B) at hq_bd
        change stepCount (T n) (M.init n) + 1 ≤ K_M * r1 ^ 2 + K_M * w1 ^ 2
        rw [Nat.pow_two, Nat.pow_two, hk1]; omega
      have hadd := Machine.run_add hact_halt (T_quad n - (stepCount (T n) (M.init n) + 1))
      rwa [Nat.add_sub_cancel' hstep_le] at hadd
    refine hP3V ⟨M, T_quad, hcomp_quad, fun k => ?_⟩
    rcases k with _ | k'
    · exact ⟨0, fun n _ => by simp⟩
    · let C_req := 2 * (k' + 1) * K_M
      have hC_pos : 1 ≤ C_req := by
        have hKM_pos : 1 ≤ K_M := by dsimp only [K_M]; omega
        have := Nat.mul_le_mul (by omega : 1 ≤ 2 * (k' + 1)) hKM_pos; omega
      have hex_N1 : exists N1 : Nat, forall n : Nat, N1 ≤ n -> C_req * (turnCount true (T n) (M.init n) + 1) ^ 2 ≤ n := by
        refine Classical.byContradiction fun hN1 => hnone ⟨C_req, hC_pos, fun N => Classical.byContradiction fun hn => hN1 ⟨N, fun n hge => ?_⟩⟩
        have hng : ¬ (n < C_req * (turnCount true (T n) (M.init n) + 1) ^ 2) := fun hlt => hn ⟨n, hge, hlt⟩
        omega
      obtain ⟨N1, hN1⟩ := hex_N1
      obtain ⟨N2, hN2⟩ := poly_bitWidth_le_self C_req C_req 2
      refine ⟨N1 + N2, fun n hn => ?_⟩
      have h1 := hN1 n (by omega)
      have h2 := hN2 n (by omega)
      have hbw_sq : C_req * (bitWidth n + 1) ^ 2 ≤ (C_req * bitWidth n + C_req) ^ 2 := by
        rw [show C_req * bitWidth n + C_req = C_req * (bitWidth n + 1) by rw [Nat.mul_add, Nat.mul_one], Nat.pow_two, Nat.pow_two]
        calc C_req * ((bitWidth n + 1) * (bitWidth n + 1)) = (1 * C_req) * ((bitWidth n + 1) * (bitWidth n + 1)) := by rw [Nat.one_mul]
        _ ≤ (C_req * C_req) * ((bitWidth n + 1) * (bitWidth n + 1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C_req hC_pos)
        _ = C_req * (bitWidth n + 1) * (C_req * (bitWidth n + 1)) := by rw [Nat.mul_assoc C_req C_req _, Nat.mul_left_comm C_req (bitWidth n + 1) _, ← Nat.mul_assoc]
      have h2' : C_req * (bitWidth n + 1) ^ 2 ≤ n := Nat.le_trans hbw_sq h2
      have hsum : 2 * ((k' + 1) * T_quad n) ≤ 2 * n := by
        dsimp only [T_quad, C_req] at h1 h2' ⊢
        rw [← Nat.mul_assoc 2 (k' + 1) _, Nat.mul_add (2 * (k' + 1)), ← Nat.mul_assoc, ← Nat.mul_assoc]; omega
      omega
  exact ⟨hverb, fun hP3 => hverb (problem3Verbal_of_problem3 hP3)⟩

end Ruliology.CellularAutomata.Rule30VirginBlankHorizons
