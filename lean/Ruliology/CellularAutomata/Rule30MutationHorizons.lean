module

public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30ReversalsAndMutations

/-!
# Read-only blank penetration horizons, quadratic mutation-runtime bounds, and `sqrt(n)` mutations

Extends `Rule30ReversalsAndMutations` from zero-mutation runs to arbitrary `K`-mutation runs:

1. Proves read-only prefix blank-penetration horizons `[L - (M.q + 1), R + (M.q + 1)]`.
2. Proves the inductive `K`-mutation dirty-tape and head-span horizon `[L - (K + 1)(M.q + 2), R + (K + 1)(M.q + 2)]`.
3. Proves the quadratic mutation-runtime upper bound `(K + 1) * ((M.q + 1) * (bitLen n + 1 + 2(K + 1)(M.q + 2)) + 1)`.
4. Proves that `O(1)` bounded mutations force `O(log n)` runtime, so `Problem3Robust` forces unbounded mutations.
5. Proves the `Omega(sqrt n)` tape-mutation lower bound `D * (n + 1) <= (mutationSteps + 1)^2` infinitely often under `Problem3`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MutationHorizons

set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
open Ruliology.CellularAutomata.Rule30ReversalsAndMutations
/-! ### 0. Run Composition, Monotonicity, & Pigeonhole over `Fin` -/

def BlankOutside {M : Machine} (L R : Int) (c : Cfg M) : Prop :=
  forall i : Int, (i < L ∨ R < i) -> c.tape i = ⟨0, by omega⟩

private theorem move_step_delta (d : Move) (h : Int) : -1 ≤ d.apply h - h ∧ d.apply h - h ≤ 1 := by
  cases d <;> dsimp only [Move.apply] <;> omega

private theorem step_head_delta {M : Machine} {c c' : Cfg M} (hs : c.step = .inr c') :
    -1 ≤ c'.head - c.head ∧ c'.head - c.head ≤ 1 := by
  unfold Cfg.step at hs
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl b => rw [hδ] at hs; nomatch hs
  | inr trip =>
    rcases trip with ⟨p, a, mv⟩
    rw [hδ] at hs; injection hs with heq; rw [← heq]; dsimp only
    exact move_step_delta mv c.head

private theorem step_tape_outside {M : Machine} {c c' : Cfg M} (hs : c.step = .inr c')
    (i : Int) (hne : i ≠ c.head) : c'.tape i = c.tape i := by
  unfold Cfg.step at hs
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl b => rw [hδ] at hs; nomatch hs
  | inr trip =>
    rcases trip with ⟨p, a, mv⟩
    rw [hδ] at hs; injection hs with heq; rw [← heq]; dsimp only; exact ite_eq_right hne

private theorem runCfg_add_eq {M : Machine} : forall (t k : Nat) (c : Cfg M),
    runCfg (t + k) c = match runCfg t c with | .inl b => .inl b | .inr c' => runCfg k c'
  | 0, k, _ => by rw [Nat.zero_add]; rfl
  | t + 1, k, c => by
    rw [Nat.succ_add]; dsimp only [runCfg]
    cases c.step with
    | inl _ => rfl
    | inr c' => exact runCfg_add_eq t k c'

private theorem runCfg_machine_eq : forall (M : Machine) (n t : Nat),
    M.run n t = runCfg t (M.init n)
  | _, _, 0 => rfl
  | M, n, t + 1 => by
    dsimp only [Machine.run]
    rw [runCfg_machine_eq M n t, show t + 1 = t + 1 from rfl, runCfg_add_eq t 1 (M.init n)]
    cases runCfg t (M.init n) with
    | inl _ => rfl
    | inr ct => dsimp only [runCfg]; cases ct.step <;> rfl

private theorem halts_in_activeSteps {M : Machine} : forall (T : Nat) (c : Cfg M) (b : Bool),
    runCfg T c = .inl b -> runCfg (activeSteps T c + 1) c = .inl b
  | 0, _, _, h => nomatch h
  | T + 1, c, b, h => by
    dsimp only [runCfg] at h; dsimp only [activeSteps, runCfg]
    cases hs : c.step with
    | inl b' => rw [hs] at h; exact h
    | inr c' =>
      rw [hs] at h; dsimp only at h ⊢
      rw [show 1 + activeSteps T c' = activeSteps T c' + 1 by omega]
      exact halts_in_activeSteps T c' b h

private theorem mutationSteps_mono {M : Machine} : forall (u v : Nat) (c : Cfg M),
    u ≤ v -> mutationSteps u c ≤ mutationSteps v c
  | 0, _, _, _ => by dsimp only [mutationSteps]; omega
  | u + 1, 0, _, h => by omega
  | u + 1, v + 1, c, huv => by
    dsimp only [mutationSteps]
    cases c.step with
    | inl _ => dsimp only; omega
    | inr c' => dsimp only; have ih := mutationSteps_mono u v c' (by omega); omega

private theorem mutationSteps_add_inr {M : Machine} : forall (u k : Nat) (c cu : Cfg M),
    runCfg u c = .inr cu -> mutationSteps (u + k) c = mutationSteps u c + mutationSteps k cu
  | 0, k, c, cu, hr => by injection hr with h; subst h; rw [Nat.zero_add]; dsimp only [mutationSteps]; omega
  | u + 1, k, c, cu, hr => by
    rw [Nat.succ_add]; dsimp only [runCfg] at hr; dsimp only [mutationSteps]
    cases hs : c.step with
    | inl b => rw [hs] at hr; nomatch hr
    | inr c' => rw [hs] at hr; dsimp only at hr ⊢; rw [mutationSteps_add_inr u k c' cu hr, Nat.add_assoc]

-- Self-contained pigeonhole on `List (Fin K)`:
private theorem allFin_len : forall K : Nat, (allFin K).length = K
  | 0 => rfl
  | K + 1 => by dsimp only [allFin, List.length]; rw [List.length_map, allFin_len K]

private theorem mem_allFin_every : forall (K : Nat) (x : Fin K), x ∈ allFin K
  | 0, ⟨_, h⟩ => nomatch h
  | K + 1, ⟨0, _⟩ => List.mem_cons_self
  | K + 1, ⟨v + 1, hv⟩ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_allFin_every K _, rfl⟩)

private theorem filter_erase_len_lt {α : Type} [DecidableEq α] : forall (l : List α) (a : α),
    a ∈ l -> (l.filter (fun x => decide (x ≠ a))).length < l.length
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    dsimp only [List.filter]
    by_cases hxa : x = a
    · subst hxa
      have hf : decide (x ≠ x) = false := decide_eq_false (fun hne => hne rfl)
      rw [hf]; dsimp only [List.length_cons]
      have hle : (xs.filter (fun y => decide (y ≠ x))).length ≤ xs.length := List.length_filter_le _ _
      omega
    · have hmem : a ∈ xs := by cases h with | head => exact absurd rfl hxa | tail _ hm => exact hm
      have ih := filter_erase_len_lt xs a hmem
      rw [decide_eq_true hxa]; dsimp only [List.length_cons]; omega

private theorem nodup_le_cover {α : Type} [DecidableEq α] : forall (xs univ : List α),
    NoDup xs -> (forall x, x ∈ xs -> x ∈ univ) -> xs.length ≤ univ.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, univ, ⟨hnmem, hnd⟩, hsub => by
    have hx_u : x ∈ univ := hsub x List.mem_cons_self
    let univ' := univ.filter (fun y => decide (y ≠ x))
    have hlen_lt : univ'.length < univ.length := filter_erase_len_lt univ x hx_u
    have hsub' : forall y, y ∈ xs -> y ∈ univ' := by
      intro y hy
      have hy_u : y ∈ univ := hsub y (List.mem_cons_of_mem _ hy)
      have hy_ne : y ≠ x := fun heq => by subst heq; exact hnmem hy
      exact List.mem_filter.mpr ⟨hy_u, decide_eq_true hy_ne⟩
    have ih := nodup_le_cover xs univ' hnd hsub'
    simp only [List.length_cons]; omega

private def revVals {K : Nat} (f : Nat -> Fin K) : Nat -> List (Fin K)
  | 0 => []
  | m + 1 => f m :: revVals f m

private theorem fn_pigeonhole_fin {K N : Nat} (hgt : K < N) (f : Nat -> Fin K) :
    exists i j : Nat, i < j ∧ j < N ∧ f i = f j := by
  refine Classical.byContradiction fun hno => ?_
  have hpair_ne : forall i j : Nat, i < j -> j < N -> f i ≠ f j := fun i j hij hjN heq => hno ⟨i, j, hij, hjN, heq⟩
  have hlen : forall m : Nat, (revVals f m).length = m := by
    intro m; induction m with | zero => rfl | succ m' ih => dsimp only [revVals, List.length]; omega
  have hmem : forall (m : Nat) (x : Fin K), x ∈ revVals f m -> exists i : Nat, i < m ∧ f i = x := by
    intro m; induction m with
    | zero => intro _ h; nomatch h
    | succ m' ih =>
      intro x hx; dsimp only [revVals] at hx
      cases hx with
      | head => exact ⟨m', by omega, rfl⟩
      | tail _ htl => obtain ⟨i, hi, hfi⟩ := ih x htl; exact ⟨i, by omega, hfi⟩
  have hnd_rev : forall m : Nat, m ≤ N -> NoDup (revVals f m) := by
    intro m; induction m with
    | zero => intro _; trivial
    | succ m' ih =>
      intro hm; dsimp only [revVals, NoDup]
      refine ⟨fun h_in => ?_, ih (by omega)⟩
      obtain ⟨i, hi, hfi⟩ := hmem m' (f m') h_in
      exact hpair_ne i m' hi hm hfi
  have hbound := nodup_le_cover (revVals f N) (allFin K) (hnd_rev N (Nat.le_refl N)) (fun x _ => mem_allFin_every K x)
  rw [hlen N, allFin_len K] at hbound; omega

/-! ### 1. Eternal Read-Only Blank-Ray Loop & Prefix Penetration Horizons -/

private theorem zero_mut_blank_shift_gen {M : Machine} {L R : Int} {c_ref : Cfg M}
    (hblank : BlankOutside L R c_ref) :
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
    | inl b => rw [hs1] at hr; nomatch hr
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
      unfold Cfg.step at hs1
      rw [hc_b0] at hs1 hnot_mut
      cases hδ : M.δ c1.state ⟨0, by omega⟩ with
      | inl b => rw [hδ] at hs1; nomatch hs1
      | inr trip =>
        rcases trip with ⟨p, a_sym, mv⟩
        rw [hδ] at hs1; injection hs1 with hc1'_eq
        have ha0 : a_sym = ⟨0, by omega⟩ := by
          rw [← hc1'_eq] at hnot_mut; dsimp only at hnot_mut; rwa [ite_eq_left rfl] at hnot_mut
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
        have hc1'_st : y1'.state = c1'.state := by dsimp only [y1']; rw [← hc1'_eq]
        obtain ⟨y2, hry2, hmy2, hy2_tp, hy2_st, hy2_hd⟩ :=
          zero_mut_blank_shift_gen hblank d c1' c2 y1' delta hr (by omega) hc1'_tp hy_tp hc1'_st hmv_shift
            (fun v cv hv hrv => hray (v + 1) cv (Nat.succ_lt_succ hv) (by dsimp only [runCfg]; rw [hs1_orig]; exact hrv))
        refine ⟨y2, ?_, ?_, hy2_tp, hy2_st, hy2_hd⟩
        · dsimp only [runCfg]; rw [hs_y1]; exact hry2
        · dsimp only [mutationSteps]; rw [hs_y1]; dsimp only [y1']
          rw [decide_eq_false (by intro hne; exact hne rfl)]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hmy2

private theorem eternal_readonly_ray_trap {M : Machine} {L R : Int} {c ca cb : Cfg M}
    (hblank : BlankOutside L R c) {ta d : Nat} {delta : Int} (hd : 1 ≤ d)
    (hra : runCfg ta c = .inr ca) (hma : mutationSteps ta c = 0)
    (hrd : runCfg d ca = .inr cb) (hmd : mutationSteps d ca = 0)
    (hst : cb.state = ca.state) (hhd : cb.head = ca.head + delta)
    (hray : forall v : Nat, forall cv : Cfg M, v < d -> runCfg v ca = .inr cv ->
      (R < cv.head ∧ 0 ≤ delta) ∨ (cv.head < L ∧ delta ≤ 0)) :
    forall T : Nat, (forall b : Bool, runCfg T c ≠ .inl b) ∧ mutationSteps T c = 0 := by
  have hca_tp : ca.tape = c.tape :=
    (zero_mutation_tape_invariance_and_box_bound 0 1 (by omega)).1 ta ta c ca hma (Nat.le_refl ta) hra
  have hpump : forall m : Nat, exists cm : Cfg M,
      runCfg (ta + m * d) c = .inr cm ∧ mutationSteps (ta + m * d) c = 0 ∧
      cm.tape = c.tape ∧ cm.state = ca.state ∧ cm.head = ca.head + (m : Int) * delta := by
    intro m; induction m with
    | zero =>
      refine ⟨ca, by rw [Nat.zero_mul, Nat.add_zero]; exact hra, by rw [Nat.zero_mul, Nat.add_zero]; exact hma, hca_tp, rfl, ?_⟩
      rw [Int.ofNat_zero, Int.zero_mul, Int.add_zero]
    | succ m' ihm =>
      obtain ⟨cm, hrcm, hmcm, htp_m, hst_m, hhd_m⟩ := ihm
      obtain ⟨cm1, hrcm1, hmcm1, htp_1, hst_1, hhd_1⟩ :=
        zero_mut_blank_shift_gen hblank d ca cb cm ((m' : Int) * delta) hrd hmd hca_tp htp_m hst_m hhd_m (fun v cv hv hrv => by
          rcases hray v cv hv hrv with ⟨hR, hpos⟩ | ⟨hL, hneg⟩
          · have hm_nonneg : 0 ≤ (m' : Int) * delta := Int.mul_nonneg (by omega) hpos
            exact Or.inl ⟨hR, hm_nonneg⟩
          · have hm_nonpos : (m' : Int) * delta ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hneg
            exact Or.inr ⟨hL, hm_nonpos⟩)
      have hlen_eq : ta + (m' + 1) * d = (ta + m' * d) + d := by rw [Nat.succ_mul, Nat.add_assoc]
      refine ⟨cm1, ?_, ?_, htp_1, by rw [hst_1, hst], ?_⟩
      · rw [hlen_eq, runCfg_add_eq (ta + m' * d) d c, hrcm]; exact hrcm1
      · rw [hlen_eq, mutationSteps_add_inr (ta + m' * d) d c cm hrcm, hmcm, hmcm1]
      · rw [hhd_1, hhd, show (((m' + 1 : Nat) : Int)) * delta = (m' : Int) * delta + delta by
          rw [show (((m' + 1 : Nat) : Int)) = (m' : Int) + 1 by omega, Int.add_mul, Int.one_mul]]; omega
  intro T
  obtain ⟨c_far, hrfar, hmfar, _, _, _⟩ := hpump (T + 1)
  have hT_le : T ≤ ta + (T + 1) * d := by
    have : (T + 1) * 1 ≤ (T + 1) * d := Nat.mul_le_mul_left (T + 1) hd; omega
  refine ⟨fun b hb => ?_, ?_⟩
  · have hsplit := runCfg_add_eq T (ta + (T + 1) * d - T) c
    rw [show T + (ta + (T + 1) * d - T) = ta + (T + 1) * d by omega, hb] at hsplit
    rw [hrfar] at hsplit; nomatch hsplit
  · have hle := mutationSteps_mono T (ta + (T + 1) * d) c hT_le; omega

-- Helper: get intermediate configuration at `s <= u` when `runCfg u c = .inr cu`:
private theorem runCfg_prefix_inr {M : Machine} {u : Nat} {c cu : Cfg M} (hru : runCfg u c = .inr cu)
    (s : Nat) (hs : s ≤ u) : exists cs : Cfg M, runCfg s c = .inr cs ∧ runCfg (u - s) cs = .inr cu := by
  have hsp := runCfg_add_eq s (u - s) c
  rw [show s + (u - s) = u by omega] at hsp
  cases hrs : runCfg s c with
  | inl b => rw [hrs] at hsp; rw [hru] at hsp; nomatch hsp
  | inr cs => rw [hrs] at hsp; dsimp only at hsp; rw [hru] at hsp; exact ⟨cs, rfl, hsp.symm⟩

-- Helper: one-step relation between `runCfg s c = .inr cs` and `runCfg (s + 1) c = .inr cs1`:
private theorem runCfg_succ_step {M : Machine} {s : Nat} {c cs cs1 : Cfg M}
    (h0 : runCfg s c = .inr cs) (h1 : runCfg (s + 1) c = .inr cs1) : cs.step = .inr cs1 := by
  have hsp := runCfg_add_eq s 1 c; rw [h0] at hsp; rw [h1] at hsp; dsimp only [runCfg] at hsp
  cases hs : cs.step with
  | inl b => rw [hs] at hsp; nomatch hsp
  | inr c' => rw [hs] at hsp; injection hsp with heq; subst heq; rfl

-- Discrete last-exit & level-crossing chain on the East (`c.head <= R` and `R + N + 1 <= cu.head`):
private theorem east_excursion_chain {M : Machine} {c : Cfg M} (R : Int) (hc : c.head ≤ R) :
    forall (u : Nat) (cu : Cfg M), runCfg u c = .inr cu -> R < cu.head ->
      exists t0 : Nat, t0 < u ∧ (forall s : Nat, forall cs : Cfg M, t0 < s -> s ≤ u -> runCfg s c = .inr cs -> R < cs.head) ∧
        exists c_e1 : Cfg M, runCfg (t0 + 1) c = .inr c_e1 ∧ c_e1.head = R + 1
  | 0, _, hr, hgt => by injection hr with heq; subst heq; omega
  | u' + 1, cu, hru1, hgt => by
    obtain ⟨cu', hru', _⟩ := runCfg_prefix_inr hru1 u' (by omega)
    have hstep := runCfg_succ_step hru' hru1
    have hdel := step_head_delta hstep
    by_cases hle : cu'.head ≤ R
    · refine ⟨u', by omega, fun s cs hs1 hs2 hrs => ?_, ⟨cu, hru1, by omega⟩⟩
      have hs_eq : s = u' + 1 := by omega
      subst hs_eq; rw [hru1] at hrs; injection hrs with heq; subst heq; exact hgt
    · obtain ⟨t0, ht0, hall, c_e1, hr_e1, hhd_e1⟩ := east_excursion_chain R hc u' cu' hru' (by omega)
      refine ⟨t0, by omega, fun s cs hs1 hs2 hrs => ?_, ⟨c_e1, hr_e1, hhd_e1⟩⟩
      by_cases hsu : s ≤ u'
      · exact hall s cs hs1 hsu hrs
      · have hs_eq : s = u' + 1 := by omega
        subst hs_eq; rw [hru1] at hrs; injection hrs with heq; subst heq; exact hgt

private theorem hit_int_up {M : Machine} {c : Cfg M} {u : Nat} {cu : Cfg M} (hru : runCfg u c = .inr cu) :
    forall (rem t_lo : Nat) (c_lo : Cfg M) (target : Int),
      t_lo + rem = u -> runCfg t_lo c = .inr c_lo -> c_lo.head ≤ target -> target ≤ cu.head ->
      exists t_hit : Nat, exists c_hit : Cfg M, t_lo ≤ t_hit ∧ t_hit ≤ u ∧ runCfg t_hit c = .inr c_hit ∧ c_hit.head = target
  | 0, t_lo, c_lo, _, hsum, hrlo, hle1, hle2 => by
    have heq_t : t_lo = u := by omega
    subst heq_t; rw [hru] at hrlo; injection hrlo with hc; subst hc
    exact ⟨t_lo, cu, Nat.le_refl _, Nat.le_refl _, hru, by omega⟩
  | rem' + 1, t_lo, c_lo, target, hsum, hrlo, hle1, hle2 => by
    by_cases heq_now : c_lo.head = target
    · exact ⟨t_lo, c_lo, Nat.le_refl _, by omega, hrlo, heq_now⟩
    · obtain ⟨c_nx, hrnx, _⟩ := runCfg_prefix_inr hru (t_lo + 1) (by omega)
      have hdel := step_head_delta (runCfg_succ_step hrlo hrnx)
      obtain ⟨th, ch, h1, h2, hrh, hhd⟩ := hit_int_up hru rem' (t_lo + 1) c_nx target (by omega) hrnx (by omega) hle2
      exact ⟨th, ch, by omega, h2, hrh, hhd⟩

private theorem west_excursion_chain {M : Machine} {c : Cfg M} (L : Int) (hc : L ≤ c.head) :
    forall (u : Nat) (cu : Cfg M), runCfg u c = .inr cu -> cu.head < L ->
      exists t0 : Nat, t0 < u ∧ (forall s : Nat, forall cs : Cfg M, t0 < s -> s ≤ u -> runCfg s c = .inr cs -> cs.head < L) ∧
        exists c_w1 : Cfg M, runCfg (t0 + 1) c = .inr c_w1 ∧ c_w1.head = L - 1
  | 0, _, hr, hlt => by injection hr with heq; subst heq; omega
  | u' + 1, cu, hru1, hlt => by
    obtain ⟨cu', hru', _⟩ := runCfg_prefix_inr hru1 u' (by omega)
    have hdel := step_head_delta (runCfg_succ_step hru' hru1)
    by_cases hge : L ≤ cu'.head
    · refine ⟨u', by omega, fun s cs hs1 hs2 hrs => ?_, ⟨cu, hru1, by omega⟩⟩
      have hs_eq : s = u' + 1 := by omega
      subst hs_eq; rw [hru1] at hrs; injection hrs with heq; subst heq; exact hlt
    · obtain ⟨t0, ht0, hall, c_w1, hr_w1, hhd_w1⟩ := west_excursion_chain L hc u' cu' hru' (by omega)
      refine ⟨t0, by omega, fun s cs hs1 hs2 hrs => ?_, ⟨c_w1, hr_w1, hhd_w1⟩⟩
      by_cases hsu : s ≤ u'
      · exact hall s cs hs1 hsu hrs
      · have hs_eq : s = u' + 1 := by omega
        subst hs_eq; rw [hru1] at hrs; injection hrs with heq; subst heq; exact hlt

private theorem hit_int_down {M : Machine} {c : Cfg M} {u : Nat} {cu : Cfg M} (hru : runCfg u c = .inr cu) :
    forall (rem t_lo : Nat) (c_lo : Cfg M) (target : Int),
      t_lo + rem = u -> runCfg t_lo c = .inr c_lo -> target ≤ c_lo.head -> cu.head ≤ target ->
      exists t_hit : Nat, exists c_hit : Cfg M, t_lo ≤ t_hit ∧ t_hit ≤ u ∧ runCfg t_hit c = .inr c_hit ∧ c_hit.head = target
  | 0, t_lo, c_lo, _, hsum, hrlo, hge1, hge2 => by
    have heq_t : t_lo = u := by omega
    subst heq_t; rw [hru] at hrlo; injection hrlo with hc; subst hc
    exact ⟨t_lo, cu, Nat.le_refl _, Nat.le_refl _, hru, by omega⟩
  | rem' + 1, t_lo, c_lo, target, hsum, hrlo, hge1, hge2 => by
    by_cases heq_now : c_lo.head = target
    · exact ⟨t_lo, c_lo, Nat.le_refl _, by omega, hrlo, heq_now⟩
    · obtain ⟨c_nx, hrnx, _⟩ := runCfg_prefix_inr hru (t_lo + 1) (by omega)
      have hdel := step_head_delta (runCfg_succ_step hrlo hrnx)
      obtain ⟨th, ch, h1, h2, hrh, hhd⟩ := hit_int_down hru rem' (t_lo + 1) c_nx target (by omega) hrnx (by omega) hge2
      exact ⟨th, ch, by omega, h2, hrh, hhd⟩

/-- Read-only prefix blank-penetration horizons: if `c` is blank outside `[L, R]` with
`L <= c.head <= R` and the `T`-step run from `c` eventually either halts or mutates at least
once, then every zero-mutation prefix `u <= T` (`mutationSteps u c = 0`, `runCfg u c = .inr cu`)
satisfies `L - (M.q + 1) <= cu.head <= R + (M.q + 1)`. -/
theorem readonly_prefix_blank_penetration_horizons {M : Machine} (L R : Int) (T u : Nat)
    (c cu : Cfg M) (hblank : BlankOutside L R c) (hhead : L ≤ c.head ∧ c.head ≤ R)
    (hstop : (exists b : Bool, runCfg T c = .inl b) ∨ 1 ≤ mutationSteps T c)
    (_hu_le : u ≤ T) (hru : runCfg u c = .inr cu) (hmu : mutationSteps u c = 0) :
    L - ((M.q + 1 : Nat) : Int) ≤ cu.head ∧ cu.head ≤ R + ((M.q + 1 : Nat) : Int) := by
  refine ⟨?_, ?_⟩
  · -- West bound: suppose `cu.head < L - (M.q + 1)`, i.e., `cu.head <= L - (M.q + 2)`:
    refine Classical.byContradiction fun hlt_w => ?_
    obtain ⟨t0, ht0, hall_w, c_w1, hr_w1, hhd_w1⟩ := west_excursion_chain L hhead.1 u cu hru (by omega)
    -- Build strictly increasing times `tw k` (`k = 0 .. M.q + 1`) in `[t0 + 1, u]` with `head = L - 1 - k`:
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
        obtain ⟨hlo_N, hhi_N, hr_N, hhd_N⟩ := hspec N' (Nat.le_refl N')
        obtain ⟨th, ch, hth_lo, hth_hi, hrh, hhd_h⟩ :=
          hit_int_down hru (u - tf N') (tf N') (cf N') (L - 1 - (((N' + 1 : Nat) : Int))) (by omega) hr_N (by omega) (by omega)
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
    obtain ⟨i, j, hij, hj_lt, hst_eq⟩ := fn_pigeonhole_fin (K := M.q + 1) (N := M.q + 2) (by omega) (fun k => (cf k).state)
    have hti_lt_tj : tf i < tf j := hmono i j hij (by omega)
    obtain ⟨hlo_i, hhi_i, hri, hhdi⟩ := hspec i (by omega)
    obtain ⟨_, hhi_j, hrj, hhdj⟩ := hspec j (by omega)
    have hrd_ij : runCfg (tf j - tf i) (cf i) = .inr (cf j) := by
      have hsp := runCfg_add_eq (tf i) (tf j - tf i) c
      rw [show tf i + (tf j - tf i) = tf j by omega, hri, hrj] at hsp; exact hsp.symm
    have hma : mutationSteps (tf i) c = 0 := by have := mutationSteps_mono (tf i) u c hhi_i; omega
    have hmd : mutationSteps (tf j - tf i) (cf i) = 0 := by
      have h1 := mutationSteps_add_inr (tf i) (tf j - tf i) c (cf i) hri
      rw [show tf i + (tf j - tf i) = tf j by omega] at h1
      have h2 := mutationSteps_mono (tf j) u c hhi_j; omega
    have htrap := eternal_readonly_ray_trap hblank (ta := tf i) (d := tf j - tf i) (delta := -(((j - i : Nat) : Int)))
      (by omega) hri hma hrd_ij hmd hst_eq.symm (by rw [hhdj, hhdi]; omega) (fun v cv hv hrv => by
        have hrs_v : runCfg (tf i + v) c = .inr cv := by rw [runCfg_add_eq (tf i) v c, hri]; exact hrv
        exact Or.inr ⟨hall_w (tf i + v) cv (by omega) (by omega) hrs_v, by omega⟩)
    rcases hstop with ⟨b, hb⟩ | hmut_pos
    · exact (htrap T).1 b hb
    · have hz := (htrap T).2; omega
  · -- East bound: symmetric via `east_excursion_chain` + `hit_int_up`!
    refine Classical.byContradiction fun hgt_e => ?_
    obtain ⟨t0, ht0, hall_e, c_e1, hr_e1, hhd_e1⟩ := east_excursion_chain R hhead.2 u cu hru (by omega)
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
        obtain ⟨hlo_N, hhi_N, hr_N, hhd_N⟩ := hspec N' (Nat.le_refl N')
        obtain ⟨th, ch, hth_lo, hth_hi, hrh, hhd_h⟩ :=
          hit_int_up hru (u - tf N') (tf N') (cf N') (R + 1 + (((N' + 1 : Nat) : Int))) (by omega) hr_N (by omega) (by omega)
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
    obtain ⟨i, j, hij, hj_lt, hst_eq⟩ := fn_pigeonhole_fin (K := M.q + 1) (N := M.q + 2) (by omega) (fun k => (cf k).state)
    have hti_lt_tj : tf i < tf j := hmono i j hij (by omega)
    obtain ⟨_, hhi_i, hri, hhdi⟩ := hspec i (by omega)
    obtain ⟨_, hhi_j, hrj, hhdj⟩ := hspec j (by omega)
    have hrd_ij : runCfg (tf j - tf i) (cf i) = .inr (cf j) := by
      have hsp := runCfg_add_eq (tf i) (tf j - tf i) c
      rw [show tf i + (tf j - tf i) = tf j by omega, hri, hrj] at hsp; exact hsp.symm
    have hma : mutationSteps (tf i) c = 0 := by have := mutationSteps_mono (tf i) u c hhi_i; omega
    have hmd : mutationSteps (tf j - tf i) (cf i) = 0 := by
      have h1 := mutationSteps_add_inr (tf i) (tf j - tf i) c (cf i) hri
      rw [show tf i + (tf j - tf i) = tf j by omega] at h1
      have h2 := mutationSteps_mono (tf j) u c hhi_j; omega
    have htrap := eternal_readonly_ray_trap hblank (ta := tf i) (d := tf j - tf i) (delta := (((j - i : Nat) : Int)))
      (by omega) hri hma hrd_ij hmd hst_eq.symm (by rw [hhdj, hhdi]; omega) (fun v cv hv hrv => by
        have hrs_v : runCfg (tf i + v) c = .inr cv := by rw [runCfg_add_eq (tf i) v c, hri]; exact hrv
        exact Or.inl ⟨hall_e (tf i + v) cv (by omega) (by omega) hrs_v, by omega⟩)
    rcases hstop with ⟨b, hb⟩ | hmut_pos
    · exact (htrap T).1 b hb
    · have hz := (htrap T).2; omega

/-! ### 2. Multi-Mutation Dirty-Tape & Head-Span Horizon (`K` Mutations) -/

-- Extract the VERY FIRST mutating step `u1 < T` whenever `1 <= mutationSteps T c`:
private theorem exists_first_mutation {M : Machine} : forall (T : Nat) (c : Cfg M),
    1 ≤ mutationSteps T c ->
    exists u1 : Nat, exists c1 c1' : Cfg M,
      u1 < T ∧ runCfg u1 c = .inr c1 ∧ mutationSteps u1 c = 0 ∧
      c1.step = .inr c1' ∧ c1'.tape c1.head ≠ c1.tape c1.head ∧
      mutationSteps T c = 1 + mutationSteps (T - (u1 + 1)) c1'
  | 0, _, h => by dsimp only [mutationSteps] at h; omega
  | T + 1, c, h => by
    dsimp only [mutationSteps] at h
    cases hs : c.step with
    | inl _ => rw [hs] at h; dsimp only at h; omega
    | inr c' =>
      rw [hs] at h; dsimp only at h
      by_cases hnow : c'.tape c.head ≠ c.tape c.head
      · refine ⟨0, c, c', Nat.succ_pos T, rfl, rfl, hs, hnow, ?_⟩
        dsimp only [mutationSteps]; rw [hs]; simp [hnow]
      · have hm_rem : 1 ≤ mutationSteps T c' := by simp [hnow] at h; omega
        obtain ⟨u1, c1, c1', hu1, hru1, hmu1, hs1, hne1, htot⟩ := exists_first_mutation T c' hm_rem
        refine ⟨u1 + 1, c1, c1', Nat.succ_lt_succ hu1, ?_, ?_, hs1, hne1, ?_⟩
        · dsimp only [runCfg]; rw [hs]; exact hru1
        · dsimp only [mutationSteps]; rw [hs]; simp [hnow, hmu1]
        · dsimp only [mutationSteps]; rw [hs]; simp [hnow]; exact htot

/-- Multi-mutation dirty-tape and head-span horizon: for every halting run `runCfg T c = .inl b`
starting from `BlankOutside L R c` with `L <= c.head <= R` and `mutationSteps T c <= K`, every
visited configuration `cu` (`u < T`, `runCfg u c = .inr cu`) satisfies
`L - (K + 1) * (M.q + 2) <= cu.head <= R + (K + 1) * (M.q + 2)` and preserves
`BlankOutside (L - (K + 1) * (M.q + 2)) (R + (K + 1) * (M.q + 2)) cu`. -/
theorem multi_mutation_dirty_tape_and_space_bound {M : Machine} : forall (K : Nat) (L R : Int) (T : Nat)
    (c : Cfg M) (b : Bool),
    BlankOutside L R c -> (L ≤ c.head ∧ c.head ≤ R) ->
    runCfg T c = .inl b -> mutationSteps T c ≤ K ->
    forall (u : Nat) (cu : Cfg M), u < T -> runCfg u c = .inr cu ->
      (L - (((K + 1) * (M.q + 2) : Nat) : Int) ≤ cu.head ∧
       cu.head ≤ R + (((K + 1) * (M.q + 2) : Nat) : Int)) ∧
      BlankOutside (L - (((K + 1) * (M.q + 2) : Nat) : Int)) (R + (((K + 1) * (M.q + 2) : Nat) : Int)) cu
  | 0, L, R, T, c, b, hblank, hhead, hhalt, hK0, u, cu, hu, hru => by
    have hm0 : mutationSteps T c = 0 := by omega
    have hmu0 : mutationSteps u c = 0 := by have := mutationSteps_mono u T c (by omega); omega
    have hpen := readonly_prefix_blank_penetration_horizons L R T u c cu hblank hhead (Or.inl ⟨b, hhalt⟩) (by omega) hru hmu0
    have htp : cu.tape = c.tape := (zero_mutation_tape_invariance_and_box_bound 0 1 (by omega)).1 T u c cu hm0 (by omega) hru
    rw [Nat.zero_add, Nat.one_mul]
    refine ⟨⟨by omega, by omega⟩, fun i hi => ?_⟩
    rw [htp]; refine hblank i ?_
    rcases hi with h1 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  | K + 1, L, R, T, c, b, hblank, hhead, hhalt, hK1, u, cu, hu, hru => by
    let S : Int := ((M.q + 2 : Nat) : Int)
    have hmul_S : forall a : Nat, (((a * (M.q + 2) : Nat) : Int)) = (a : Int) * S := by
      intro a; induction a with
      | zero => simp
      | succ a' iha =>
        rw [Nat.succ_mul, show (((a' * (M.q + 2) + (M.q + 2) : Nat) : Int)) = (((a' * (M.q + 2) : Nat) : Int)) + S by dsimp only [S]; omega,
            iha, show (((a' + 1 : Nat) : Int)) = (a' : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    by_cases hm_zero : mutationSteps T c = 0
    · have h0 := multi_mutation_dirty_tape_and_space_bound 0 L R T c b hblank hhead hhalt (by omega) u cu hu hru
      rw [Nat.zero_add, Nat.one_mul] at h0
      have hKS_ge : S ≤ (((K + 1 + 1) * (M.q + 2) : Nat) : Int) := by
        rw [hmul_S (K + 1 + 1)]; have : 1 * S ≤ (((K + 1 + 1 : Nat) : Int)) * S := Int.mul_le_mul_of_nonneg_right (by omega) (by dsimp only [S]; omega); omega
      refine ⟨⟨by omega, by omega⟩, fun i hi => h0.2 i ?_⟩
      rcases hi with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · obtain ⟨u1, c1, c1', hu1_lt, hru1, hmu1, hs1, _, htot⟩ := exists_first_mutation T c (by omega)
      -- `c1` is inside `[L - (M.q + 1), R + (M.q + 1)]` and `c1.tape = c.tape`!
      have hc1_pen := readonly_prefix_blank_penetration_horizons L R T u1 c c1 hblank hhead (Or.inl ⟨b, hhalt⟩) (by omega) hru1 hmu1
      have hc1_tp : c1.tape = c.tape := (zero_mutation_tape_invariance_and_box_bound 0 1 (by omega)).1 u1 u1 c c1 hmu1 (Nat.le_refl _) hru1
      by_cases hu_le1 : u ≤ u1
      · have hmu_0 : mutationSteps u c = 0 := by have := mutationSteps_mono u u1 c hu_le1; omega
        have hu_pen := readonly_prefix_blank_penetration_horizons L R T u c cu hblank hhead (Or.inl ⟨b, hhalt⟩) (by omega) hru hmu_0
        have hu_tp : cu.tape = c.tape := (zero_mutation_tape_invariance_and_box_bound 0 1 (by omega)).1 u1 u c cu hmu1 hu_le1 hru
        have hKS_ge : S ≤ (((K + 1 + 1) * (M.q + 2) : Nat) : Int) := by
          rw [hmul_S (K + 1 + 1)]; have : 1 * S ≤ (((K + 1 + 1 : Nat) : Int)) * S := Int.mul_le_mul_of_nonneg_right (by omega) (by dsimp only [S]; omega); omega
        refine ⟨⟨by dsimp only [S] at hKS_ge; omega, by dsimp only [S] at hKS_ge; omega⟩, fun i hi => ?_⟩
        rw [hu_tp]; refine hblank i ?_
        rcases hi with h1 | h2
        · exact Or.inl (by dsimp only [S] at hKS_ge; omega)
        · exact Or.inr (by dsimp only [S] at hKS_ge; omega)
      · -- `u >= u1 + 1`: pass to `c1'` on `[L - S, R + S]` with remaining budget `K`!
        have hr_u1_1 : runCfg (u1 + 1) c = .inr c1' := by
          rw [runCfg_add_eq u1 1 c, hru1]; dsimp only [runCfg]; rw [hs1]
        have hc1'_del := step_head_delta hs1
        have hc1'_hd : L - S ≤ c1'.head ∧ c1'.head ≤ R + S := by dsimp only [S]; omega
        have hc1'_bl : BlankOutside (L - S) (R + S) c1' := by
          intro i hi
          have hne_hd : i ≠ c1.head := by
            rcases hi with h1 | h2
            · dsimp only [S] at h1; omega
            · dsimp only [S] at h2; omega
          rw [step_tape_outside hs1 i hne_hd, hc1_tp]
          refine hblank i ?_
          rcases hi with h1 | h2
          · exact Or.inl (by dsimp only [S] at h1; omega)
          · exact Or.inr (by dsimp only [S] at h2; omega)
        have hhalt' : runCfg (T - (u1 + 1)) c1' = .inl b := by
          have hsp := runCfg_add_eq (u1 + 1) (T - (u1 + 1)) c
          rw [show u1 + 1 + (T - (u1 + 1)) = T by omega, hr_u1_1, hhalt] at hsp; exact hsp.symm
        have hru' : runCfg (u - (u1 + 1)) c1' = .inr cu := by
          have hsp := runCfg_add_eq (u1 + 1) (u - (u1 + 1)) c
          rw [show u1 + 1 + (u - (u1 + 1)) = u by omega, hr_u1_1, hru] at hsp; exact hsp.symm
        have ih := multi_mutation_dirty_tape_and_space_bound K (L - S) (R + S) (T - (u1 + 1)) c1' b
          hc1'_bl hc1'_hd hhalt' (by omega) (u - (u1 + 1)) cu (by omega) hru'
        have hL_eq : (L - S) - (((K + 1) * (M.q + 2) : Nat) : Int) = L - (((K + 1 + 1) * (M.q + 2) : Nat) : Int) := by
          rw [hmul_S (K + 1), hmul_S (K + 1 + 1), show (((K + 1 + 1 : Nat) : Int)) = (((K + 1 : Nat) : Int)) + 1 by omega, Int.add_mul, Int.one_mul]; omega
        have hR_eq : (R + S) + (((K + 1) * (M.q + 2) : Nat) : Int) = R + (((K + 1 + 1) * (M.q + 2) : Nat) : Int) := by
          rw [hmul_S (K + 1), hmul_S (K + 1 + 1), show (((K + 1 + 1 : Nat) : Int)) = (((K + 1 : Nat) : Int)) + 1 by omega, Int.add_mul, Int.one_mul]; omega
        rw [hL_eq, hR_eq] at ih; exact ih

/-! ### 3. Quadratic Mutation-Runtime Upper Bound -/

private theorem activeSteps_split_inr {M : Machine} : forall (u rem : Nat) (c cu : Cfg M),
    runCfg u c = .inr cu -> activeSteps (u + rem) c = u + activeSteps rem cu
  | 0, rem, c, cu, hr => by injection hr with h; subst h; simp
  | u + 1, rem, c, cu, hr => by
    rw [Nat.succ_add]; dsimp only [runCfg] at hr; dsimp only [activeSteps]
    cases hs : c.step with
    | inl b => rw [hs] at hr; nomatch hr
    | inr c' => rw [hs] at hr; dsimp only at hr ⊢; rw [activeSteps_split_inr u rem c' cu hr]; omega

-- Boxed `K`-mutation epoch runtime bound reusing `zero_mutation_tape_invariance_and_box_bound`:
private theorem boxed_mutation_steps_le {M : Machine} (L_box : Int) (W : Nat) (hW : 1 ≤ W) :
    forall (K T : Nat) (c : Cfg M) (b : Bool),
      runCfg T c = .inl b -> mutationSteps T c ≤ K ->
      (forall u : Nat, forall cu : Cfg M, u < T -> runCfg u c = .inr cu -> L_box ≤ cu.head ∧ cu.head < L_box + (W : Int)) ->
      activeSteps T c ≤ (K + 1) * ((M.q + 1) * W + 1)
  | 0, T, c, b, hhalt, hK0, hbox => by
    rw [Nat.zero_add, Nat.one_mul]
    by_cases hgt : (M.q + 1) * W < activeSteps T c
    · have h1 := (zero_mutation_tape_invariance_and_box_bound L_box W hW).2.2 T c b hhalt hbox hgt
      omega
    · omega
  | K + 1, T, c, b, hhalt, hK1, hbox => by
    by_cases hm0 : mutationSteps T c = 0
    · have h0 := boxed_mutation_steps_le L_box W hW 0 T c b hhalt (by omega) hbox
      have : 1 * ((M.q + 1) * W + 1) ≤ (K + 1 + 1) * ((M.q + 1) * W + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · obtain ⟨u1, c1, c1', hu1_lt, hru1, hmu1, hs1, _, htot⟩ := exists_first_mutation T c (by omega)
      -- Bound `u1 <= (M.q + 1) * W` via `(zero_mutation_tape_invariance_and_box_bound L_box W hW).2.1`!
      have hu1_le : u1 ≤ (M.q + 1) * W := by
        refine Classical.byContradiction fun hgt => ?_
        have hex_inf := (zero_mutation_tape_invariance_and_box_bound L_box W hW).2.1 u1 c hmu1 (by omega) (fun u hu => by
          obtain ⟨cu, hru, _⟩ := runCfg_prefix_inr hru1 u (by omega)
          exact ⟨cu, hru, hbox u cu (by omega) hru⟩) T
        obtain ⟨cT, hrT⟩ := hex_inf
        rw [hhalt] at hrT; nomatch hrT
      have hr_u1_1 : runCfg (u1 + 1) c = .inr c1' := by
        rw [runCfg_add_eq u1 1 c, hru1]; dsimp only [runCfg]; rw [hs1]
      have hhalt' : runCfg (T - (u1 + 1)) c1' = .inl b := by
        have hsp := runCfg_add_eq (u1 + 1) (T - (u1 + 1)) c
        rw [show u1 + 1 + (T - (u1 + 1)) = T by omega, hr_u1_1, hhalt] at hsp; exact hsp.symm
      have ih := boxed_mutation_steps_le L_box W hW K (T - (u1 + 1)) c1' b hhalt' (by omega) (fun v cv hv hrv => by
        have hrs : runCfg (u1 + 1 + v) c = .inr cv := by rw [runCfg_add_eq (u1 + 1) v c, hr_u1_1]; exact hrv
        exact hbox (u1 + 1 + v) cv (by omega) hrs)
      have hact := activeSteps_split_inr (u1 + 1) (T - (u1 + 1)) c c1' hr_u1_1
      rw [show u1 + 1 + (T - (u1 + 1)) = T by omega] at hact
      rw [hact, show (K + 1 + 1) * ((M.q + 1) * W + 1) = ((M.q + 1) * W + 1) + (K + 1) * ((M.q + 1) * W + 1) by rw [Nat.succ_mul, Nat.add_comm]]
      omega

-- Prove `BlankOutside 0 (bitLen n) (M.init n)` cleanly:
private theorem lt_two_pow_bitLen_mh : forall n : Nat, n < 2 ^ bitLen n
  | 0 => by rw [bitLen]; decide
  | n + 1 => by
    rw [bitLen]; simp only [Nat.succ_ne_zero, ↓reduceDIte]
    have ih := lt_two_pow_bitLen_mh ((n + 1) / 2)
    rw [Nat.add_comm 1 _, Nat.pow_succ]; have := Nat.div_add_mod (n + 1) 2; omega

private theorem init_blank_outside_mh (M : Machine) (n : Nat) : BlankOutside 0 (bitLen n : Int) (M.init n) := by
  intro i hi; dsimp only [Machine.init]
  have hnot : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := by
    rintro ⟨h0, hp⟩; rcases hi with hlt | hgt
    · omega
    · have hlen : bitLen n ≤ i.toNat := by omega
      have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlen
      have h3 := lt_two_pow_bitLen_mh n; omega
  rw [ite_eq_right hnot]

/-- Quadratic mutation-runtime upper bound on input `n`: for every halting run `M.run n T = .inl b`
with `K := mutationSteps T (M.init n)` symbol-changing steps, total active runtime satisfies
`activeSteps T (M.init n) <= (K + 1) * ((M.q + 1) * (bitLen n + 1 + 2 * (K + 1) * (M.q + 2)) + 1)`. -/
theorem quadratic_mutation_runtime_upper_bound (M : Machine) (n T : Nat) (b : Bool)
    (hhalt : M.run n T = .inl b) :
    let K := mutationSteps T (M.init n)
    activeSteps T (M.init n) ≤ (K + 1) * ((M.q + 1) * (bitLen n + 1 + 2 * (K + 1) * (M.q + 2)) + 1) := by
  dsimp only
  let K := mutationSteps T (M.init n)
  have hrun : runCfg T (M.init n) = .inl b := by rwa [← runCfg_machine_eq]
  have hbl := init_blank_outside_mh M n
  have hhd0 : (0 : Int) ≤ (M.init n).head ∧ (M.init n).head ≤ (bitLen n : Int) := by dsimp only [Machine.init]; omega
  let pad : Nat := (K + 1) * (M.q + 2)
  let L_box : Int := -(pad : Int)
  let W : Nat := bitLen n + 1 + 2 * pad
  have hbox : forall u : Nat, forall cu : Cfg M, u < T -> runCfg u (M.init n) = .inr cu -> L_box ≤ cu.head ∧ cu.head < L_box + (W : Int) := by
    intro u cu hu hru
    have hsp := (multi_mutation_dirty_tape_and_space_bound K 0 (bitLen n : Int) T (M.init n) b hbl hhd0 hrun (Nat.le_refl K) u cu hu hru).1
    dsimp only [L_box, W, pad] at hsp ⊢; omega
  have hle := boxed_mutation_steps_le L_box W (by dsimp only [W]; omega) K T (M.init n) b hrun (Nat.le_refl K) hbox
  dsimp only [W, pad] at hle
  rwa [show 2 * ((K + 1) * (M.q + 2)) = 2 * (K + 1) * (M.q + 2) by rw [Nat.mul_assoc]] at hle

/-! ### 4. Bounded Mutations Imply `O(log n)` Runtime & Unbounded Mutations Under `Problem3Robust` -/

private theorem two_pow_bitLen_pred_le_mh : forall n : Nat, 1 ≤ n -> 2 ^ (bitLen n - 1) ≤ n
  | 0, h => by omega
  | 1, _ => by rw [bitLen]; simp [bitLen]
  | n + 2, _ => by
    rw [bitLen]; simp only [show n + 2 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    have ih := two_pow_bitLen_pred_le_mh ((n + 2) / 2) (by omega)
    have hpos : 1 ≤ bitLen ((n + 2) / 2) := by
      rw [bitLen]; simp only [show (n + 2) / 2 ≠ 0 by omega, ↓reduceDIte]; omega
    have hm := Nat.mul_le_mul_left 2 ih
    have hp : 2 * 2 ^ (bitLen ((n + 2) / 2) - 1) = 2 ^ bitLen ((n + 2) / 2) := by
      conv => rhs; rw [show bitLen ((n + 2) / 2) = (bitLen ((n + 2) / 2) - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hm; have := Nat.div_add_mod (n + 2) 2; omega

private theorem poly_bitLen_le_self_mh (A D k : Nat) :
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
      have hlt := lt_two_pow_bitLen_mh n
      have hgt : M_exp + 1 < bitLen n := by
        refine Classical.byContradiction fun hle => ?_
        have hp : 2 ^ bitLen n ≤ 2 ^ (M_exp + 1) := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : bitLen n ≤ M_exp + 1)
        have h_abs : n < n := Nat.lt_of_lt_of_le hlt (Nat.le_trans hp hn)
        omega
      omega
    let u := bitLen n - 1
    have hu_n : 2 ^ u ≤ n := two_pow_bitLen_pred_le_mh n hn1
    have hbl_pos : 1 ≤ bitLen n := by
      have hlt := lt_two_pow_bitLen_mh n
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

/-- Bounded mutations imply `O(log n)` runtime and unbounded mutations under `Problem3Robust`:
(1) any machine with `mutationSteps (T n) (M.init n) <= B` on all `n` runs in logarithmic
active steps `<= (B + 1) * ((M.q + 1) * (bitLen n + 1 + 2 * (B + 1) * (M.q + 2)) + 1)`, and
(2) under `Problem3Robust` (and hence `Problem3`), for every `(M, T)` computing `center` and
every bound `B` and threshold `N`, there exists `n >= N` with `B < mutationSteps (T n) (M.init n)`. -/
theorem bounded_mutations_logarithmic_time_and_unbounded_mutations :
    (forall (M : Machine) (f : Nat -> Bool) (T : Nat -> Nat) (B : Nat),
      Computes M f T -> (forall n : Nat, mutationSteps (T n) (M.init n) ≤ B) ->
      forall n : Nat, activeSteps (T n) (M.init n) ≤ (B + 1) * ((M.q + 1) * (bitLen n + 1 + 2 * (B + 1) * (M.q + 2)) + 1)) ∧
    (Problem3Robust -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall (B N : Nat), exists n : Nat, N ≤ n ∧ B < mutationSteps (T n) (M.init n)) ∧
    (Problem3 -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall (B N : Nat), exists n : Nat, N ≤ n ∧ B < mutationSteps (T n) (M.init n)) := by
  have hpart1 : forall (M : Machine) (f : Nat -> Bool) (T : Nat -> Nat) (B : Nat),
      Computes M f T -> (forall n : Nat, mutationSteps (T n) (M.init n) ≤ B) ->
      forall n : Nat, activeSteps (T n) (M.init n) ≤ (B + 1) * ((M.q + 1) * (bitLen n + 1 + 2 * (B + 1) * (M.q + 2)) + 1) := by
    intro M f T B hcomp hB n
    have hquad := quadratic_mutation_runtime_upper_bound M n (T n) (f n) (hcomp n)
    dsimp only at hquad
    have hbn : mutationSteps (T n) (M.init n) ≤ B := hB n
    have hm1 : 2 * (mutationSteps (T n) (M.init n) + 1) * (M.q + 2) ≤ 2 * (B + 1) * (M.q + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
    have hm2 : (M.q + 1) * (bitLen n + 1 + 2 * (mutationSteps (T n) (M.init n) + 1) * (M.q + 2)) + 1 ≤
               (M.q + 1) * (bitLen n + 1 + 2 * (B + 1) * (M.q + 2)) + 1 := by
      have := Nat.mul_le_mul_left (M.q + 1) (by omega : bitLen n + 1 + 2 * (mutationSteps (T n) (M.init n) + 1) * (M.q + 2) ≤ bitLen n + 1 + 2 * (B + 1) * (M.q + 2))
      omega
    exact Nat.le_trans hquad (Nat.mul_le_mul (by omega) hm2)
  have hpart2 : Problem3Robust -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall (B N : Nat), exists n : Nat, N ≤ n ∧ B < mutationSteps (T n) (M.init n) := by
    intro hp3r M T hcomp B N
    refine Classical.byContradiction fun hno => ?_
    have htail_B : forall n : Nat, N ≤ n -> mutationSteps (T n) (M.init n) ≤ B := by
      intro n hn; by_cases hgt : B < mutationSteps (T n) (M.init n)
      · exfalso; exact hno ⟨n, hn, hgt⟩
      · omega
    let T_tight : Nat -> Nat := fun n => activeSteps (T n) (M.init n) + 1
    have hcomp_tight : Computes M center T_tight := by
      intro n; dsimp only [T_tight]; rw [runCfg_machine_eq]
      exact halts_in_activeSteps (T n) (M.init n) (center n) (by rw [← runCfg_machine_eq]; exact hcomp n)
    let A_lin : Nat := (B + 1) * (M.q + 1)
    let D_lin : Nat := (B + 1) * ((M.q + 1) * (1 + 2 * (B + 1) * (M.q + 2)) + 1) + 1
    refine hp3r ⟨M, T_tight, hcomp_tight, fun k => ?_⟩
    obtain ⟨N_poly, hpoly⟩ := poly_bitLen_le_self_mh A_lin D_lin k
    refine ⟨N + N_poly, fun n hn => ?_⟩
    have hquad := quadratic_mutation_runtime_upper_bound M n (T n) (center n) (hcomp n)
    dsimp only at hquad
    have hbn : mutationSteps (T n) (M.init n) ≤ B := htail_B n (by omega)
    have hm1 : 2 * (mutationSteps (T n) (M.init n) + 1) * (M.q + 2) ≤ 2 * (B + 1) * (M.q + 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (by omega))
    have hm2 : (M.q + 1) * (bitLen n + 1 + 2 * (mutationSteps (T n) (M.init n) + 1) * (M.q + 2)) + 1 ≤
               (M.q + 1) * (bitLen n + 1 + 2 * (B + 1) * (M.q + 2)) + 1 := by
      have := Nat.mul_le_mul_left (M.q + 1) (by omega : bitLen n + 1 + 2 * (mutationSteps (T n) (M.init n) + 1) * (M.q + 2) ≤ bitLen n + 1 + 2 * (B + 1) * (M.q + 2))
      omega
    have hle1 : activeSteps (T n) (M.init n) ≤ (B + 1) * ((M.q + 1) * (bitLen n + 1 + 2 * (B + 1) * (M.q + 2)) + 1) :=
      Nat.le_trans hquad (Nat.mul_le_mul (by omega : mutationSteps (T n) (M.init n) + 1 ≤ B + 1) hm2)
    have hlin_eq : (B + 1) * ((M.q + 1) * (bitLen n + 1 + 2 * (B + 1) * (M.q + 2)) + 1) + 1 = A_lin * bitLen n + D_lin := by
      dsimp only [A_lin, D_lin]
      rw [show bitLen n + 1 + 2 * (B + 1) * (M.q + 2) = bitLen n + (1 + 2 * (B + 1) * (M.q + 2)) by omega,
          Nat.mul_add (M.q + 1) (bitLen n), Nat.add_assoc ((M.q + 1) * bitLen n), Nat.mul_add (B + 1), ← Nat.mul_assoc (B + 1) (M.q + 1)]
      omega
    have ht_le : T_tight n ≤ A_lin * bitLen n + D_lin := by dsimp only [T_tight]; omega
    exact Nat.le_trans (Nat.pow_le_pow_left ht_le k) (hpoly n (by omega))
  refine ⟨hpart1, hpart2, fun hp3 => hpart2 (problem3Robust_of_problem3 hp3)⟩

/-! ### 5. `Omega(sqrt n)` Tape-Mutation Lower Bound Under `Problem3` -/

private theorem prod_le_sq_sum (a b : Nat) : a * b ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · have := Nat.mul_le_mul_right b h; omega
  · have := Nat.mul_le_mul_left a (by omega : b ≤ a); omega

/-- Square-root tape-mutation lower bound under `Problem3`: for every machine `(M, T)` computing
`center`, every constant multiplier `D : Nat`, and every threshold `N : Nat`, there exists
`n >= N` such that `D * (n + 1) <= (mutationSteps (T n) (M.init n) + 1) ^ 2`. -/
theorem sqrt_n_tape_mutations_lower_bound_under_problem3 (hp3 : Problem3)
    (M : Machine) (T : Nat -> Nat) (hcomp : Computes M center T) (D N : Nat) :
    exists n : Nat, N ≤ n ∧ D * (n + 1) ≤ (mutationSteps (T n) (M.init n) + 1) ^ 2 := by
  refine Classical.byContradiction fun hno => ?_
  have htail_sq : forall n : Nat, N ≤ n -> (mutationSteps (T n) (M.init n) + 1) ^ 2 < D * (n + 1) := by
    intro n hn; by_cases hge : D * (n + 1) ≤ (mutationSteps (T n) (M.init n) + 1) ^ 2
    · exfalso; exact hno ⟨n, hn, hge⟩
    · omega
  let T_tight : Nat -> Nat := fun n => activeSteps (T n) (M.init n) + 1
  have hcomp_tight : Computes M center T_tight := by
    intro n; dsimp only [T_tight]; rw [runCfg_machine_eq]
    exact halts_in_activeSteps (T n) (M.init n) (center n) (by rw [← runCfg_machine_eq]; exact hcomp n)
  -- Obtain `N_bl` such that `(bitLen n)^2 <= n` for all `n >= N_bl`:
  obtain ⟨N_bl, hbl_sq⟩ := poly_bitLen_le_self_mh 1 0 2
  let N_cut : Nat := N + N_bl
  let C_quad : Nat := (M.q + 1) * (2 * M.q + 6) + 1
  let C_tot : Nat := C_quad * (D + 1) + (M.q + 3) + partialSum T_tight N_cut + 1
  refine hp3 ⟨M, C_tot, hcomp_tight.mono fun n => ?_⟩
  by_cases hn : N_cut ≤ n
  · have hquad := quadratic_mutation_runtime_upper_bound M n (T n) (center n) (hcomp n)
    dsimp only at hquad
    let K1 := mutationSteps (T n) (M.init n) + 1
    change activeSteps (T n) (M.init n) ≤ K1 * ((M.q + 1) * (bitLen n + 1 + 2 * K1 * (M.q + 2)) + 1) at hquad
    -- Bound `K1 * bitLen n <= K1 * K1 + n` for `n >= N_bl`:
    have hbl2 : bitLen n * bitLen n ≤ n := by
      have hb := hbl_sq n (by dsimp only [N_cut] at hn; omega)
      rw [Nat.one_mul, Nat.add_zero, Nat.pow_two] at hb; exact hb
    have hk_bl : K1 * bitLen n ≤ K1 * K1 + n := Nat.le_trans (prod_le_sq_sum K1 (bitLen n)) (by omega)
    -- Expand `K1 * ((M.q + 1) * (bitLen n + 1 + 2 * K1 * (M.q + 2)) + 1)` cleanly:
    have hK1_ge1 : 1 ≤ K1 := by dsimp only [K1]; omega
    have hK1_le_sq : K1 ≤ K1 * K1 := by have := Nat.mul_le_mul_left K1 hK1_ge1; simpa using this
    have hexp_bound : K1 * ((M.q + 1) * (bitLen n + 1 + 2 * K1 * (M.q + 2)) + 1) ≤ C_quad * (K1 * K1) + (M.q + 1) * n := by
      -- Note `bitLen n + 1 + 2 * K1 * (M.q + 2) <= bitLen n + K1 * (2 * M.q + 5)` since `1 <= K1`!
      have hinner : bitLen n + 1 + 2 * K1 * (M.q + 2) ≤ bitLen n + K1 * (2 * M.q + 5) := by
        rw [show 2 * M.q + 5 = (2 * M.q + 4) + 1 by omega, Nat.mul_add K1 (2 * M.q + 4) 1, Nat.mul_one,
            show 2 * K1 * (M.q + 2) = K1 * (2 * M.q + 4) by rw [Nat.mul_comm 2 K1, Nat.mul_assoc, show 2 * (M.q + 2) = 2 * M.q + 4 by omega]]
        omega
      have hm_in := Nat.mul_le_mul_left (M.q + 1) hinner
      have hm_out := Nat.mul_le_mul_left K1 (Nat.add_le_add_right hm_in 1)
      have hrhs_out : K1 * ((M.q + 1) * (bitLen n + K1 * (2 * M.q + 5)) + 1) =
          K1 * ((M.q + 1) * bitLen n) + K1 * ((M.q + 1) * (K1 * (2 * M.q + 5))) + K1 := by
        rw [Nat.mul_add (M.q + 1), Nat.mul_add K1, Nat.mul_add K1, Nat.mul_one, Nat.add_assoc]
      rw [hrhs_out] at hm_out
      have hterm1 : K1 * ((M.q + 1) * bitLen n) ≤ (M.q + 1) * (K1 * K1) + (M.q + 1) * n := by
        rw [← Nat.mul_assoc, Nat.mul_comm K1 (M.q + 1), Nat.mul_assoc, ← Nat.mul_add]
        exact Nat.mul_le_mul_left (M.q + 1) hk_bl
      have hterm2 : K1 * ((M.q + 1) * (K1 * (2 * M.q + 5))) = ((M.q + 1) * (2 * M.q + 5)) * (K1 * K1) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm K1 (M.q + 1), Nat.mul_assoc (M.q + 1) K1 K1,
            Nat.mul_assoc, Nat.mul_comm (K1 * K1) (2 * M.q + 5), ← Nat.mul_assoc]
      dsimp only [C_quad]
      rw [show ((M.q + 1) * (2 * M.q + 6) + 1) * (K1 * K1) = (M.q + 1) * (K1 * K1) + ((M.q + 1) * (2 * M.q + 5)) * (K1 * K1) + 1 * (K1 * K1) by
        rw [show 2 * M.q + 6 = 1 + (2 * M.q + 5) by omega, Nat.mul_add (M.q + 1) 1, Nat.mul_one, Nat.add_mul, Nat.add_mul]]
      rw [hterm2] at hm_out; omega
    have hsq_lt : K1 * K1 ≤ (D + 1) * (n + 1) := by
      have h : K1 ^ 2 < D * (n + 1) := htail_sq n (by dsimp only [N_cut] at hn; omega)
      rw [Nat.pow_two] at h; rw [Nat.add_mul D 1 (n + 1), Nat.one_mul]; omega
    have hact_le : T_tight n ≤ C_quad * (D + 1) * (n + 1) + (M.q + 1) * n + 1 := by
      dsimp only [T_tight]
      have h1 := Nat.le_trans hquad hexp_bound
      have h2 := Nat.mul_le_mul_left C_quad hsq_lt
      rw [← Nat.mul_assoc C_quad (D + 1)] at h2; omega
    dsimp only [C_tot]
    rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have : (M.q + 1) * n + 1 ≤ (M.q + 3) * (n + 1) := by rw [Nat.mul_add (M.q + 3) n 1, show M.q + 3 = (M.q + 1) + 2 by omega, Nat.add_mul (M.q + 1) 2 n]; omega
    omega
  · have hlt : n < N_cut := by omega
    have hp_le : T_tight n ≤ partialSum T_tight N_cut := le_partialSum T_tight hlt
    have h1 : (partialSum T_tight N_cut + 1) * 1 ≤ (partialSum T_tight N_cut + 1) * (n + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at h1
    rw [show C_tot = (C_quad * (D + 1) + (M.q + 3)) + (partialSum T_tight N_cut + 1) by dsimp only [C_tot]; omega, Nat.add_mul]
    omega

end Ruliology.CellularAutomata.Rule30MutationHorizons
