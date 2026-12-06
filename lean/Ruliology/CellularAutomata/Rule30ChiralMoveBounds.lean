module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30Problem3Bounds
public import Ruliology.CellularAutomata.Rule30ReversalsAndMutations

/-!
# Chiral head-move decomposition, linear virgin-blank horizons, and super-linear move lower bounds

Establishes five universally quantified chiral head-movement laws for one-tape Turing machines and Problem 3:

1. Exact active-step partition (`activeSteps = leftSteps + staySteps + rightSteps`), signed head-drift
   conservation (`ct.head + leftSteps = c.head + rightSteps`), and the stationary burst bound
   `staySteps <= (leftSteps + rightSteps + 1) * ((M.q + 1) * (M.s + 3))` on halting runs.
2. Linear eastern virgin-blank horizon `< R0 + (leftSteps + 1) * (M.q + 1)` and linear western
   virgin-blank horizon `>= L0 - (rightSteps + 1) * (M.q + 1)` on halting runs.
3. Input-independent linear bounds on `leftSteps` and `activeSteps` in terms of `rightSteps` alone,
   and linear bounds on `rightSteps` and `activeSteps` in terms of `max 1 (bitLen n)` and `leftSteps`.
4. Unboundedness of `rightSteps` along an unbounded sequence of inputs under `Problem1`, and
   unboundedness of `leftSteps` along an unbounded sequence of inputs under `Problem3Robust`.
5. Conditional on `Problem3`, simultaneous super-linear lower bounds `K * n < leftSteps (T n) (M.init n)`
   and `K * n < rightSteps (T n) (M.init n)` along an unbounded sequence of inputs for every `K : Nat`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ChiralMoveBounds
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
open Ruliology.CellularAutomata.Rule30Problem3Bounds (bitLen lt_two_pow_bitLen time_unbounded_of_problem1 exists_bitLen_succ_pow_le)
open Ruliology.CellularAutomata.Rule30ReversalsAndMutations (NoDup allFin pairFin pairFin_lt runCfg activeSteps)
/-! ### 1. Chiral Step Partition, Signed Head Drift, and Stationary Burst Bound -/

def isMoveEq : Move -> Move -> Nat
  | .left, .left => 1
  | .stay, .stay => 1
  | .right, .right => 1
  | _, _ => 0

def moveSteps {M : Machine} (target : Move) : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c => match M.δ c.state (c.tape c.head) with
    | .inl _ => 0
    | .inr (p, a, d) =>
      isMoveEq target d +
      moveSteps target t ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩

abbrev leftSteps {M : Machine} : Nat -> Cfg M -> Nat := moveSteps .left
abbrev staySteps {M : Machine} : Nat -> Cfg M -> Nat := moveSteps .stay
abbrev rightSteps {M : Machine} : Nat -> Cfg M -> Nat := moveSteps .right

private theorem cfg_eq_of_parts {M : Machine} {c1 c2 : Cfg M}
    (hs : c1.state = c2.state) (hh : c1.head = c2.head) (ht : forall i : Int, c1.tape i = c2.tape i) : c1 = c2 := by
  cases c1; cases c2; dsimp only at hs hh ht
  subst hs; subst hh
  have hfun : _ = _ := funext ht
  subst hfun; rfl

private theorem runCfg_add_cmb {M : Machine} : forall (t k : Nat) (c : Cfg M),
    runCfg (t + k) c = match runCfg t c with | .inl b => .inl b | .inr c' => runCfg k c'
  | 0, k, _ => by rw [Nat.zero_add]; rfl
  | t + 1, k, c => by
    rw [Nat.succ_add]; dsimp only [runCfg]
    cases c.step with
    | inl _ => rfl
    | inr c' => exact runCfg_add_cmb t k c'

private theorem run_eq_runCfg_cmb (M : Machine) (n : Nat) : forall t : Nat, M.run n t = runCfg t (M.init n)
  | 0 => rfl
  | t + 1 => by
    dsimp only [Machine.run]; rw [run_eq_runCfg_cmb M n t, runCfg_add_cmb t 1 (M.init n)]
    cases runCfg t (M.init n) with
    | inl _ => rfl
    | inr c => dsimp only [runCfg]; cases c.step <;> rfl

private theorem activeSteps_partition {M : Machine} : forall (t : Nat) (c : Cfg M),
    activeSteps t c = leftSteps t c + staySteps t c + rightSteps t c
  | 0, _ => rfl
  | t + 1, c => by
    dsimp only [activeSteps, leftSteps, staySteps, rightSteps, moveSteps, Cfg.step]
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => rfl
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      dsimp only
      have ih := activeSteps_partition t ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      dsimp only [leftSteps, staySteps, rightSteps] at ih
      cases d <;> dsimp only [isMoveEq] <;> omega

private theorem signed_head_drift {M : Machine} : forall (t : Nat) (c ct : Cfg M),
    runCfg t c = .inr ct -> ct.head + (leftSteps t c : Int) = c.head + (rightSteps t c : Int)
  | 0, c, ct, h => by injection h with hce; subst hce; rfl
  | t + 1, c, ct, h => by
    dsimp only [runCfg, Cfg.step] at h
    dsimp only [leftSteps, rightSteps, moveSteps]
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl b => rw [hδ] at h; nomatch h
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at h; dsimp only at h ⊢
      have ih := signed_head_drift t ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩ ct h
      dsimp only [leftSteps, rightSteps] at ih
      cases d <;> dsimp only [Move.apply, isMoveEq] at ih ⊢ <;> omega

private theorem moveSteps_mono {M : Machine} (target : Move) : forall {u t : Nat} (c : Cfg M),
    u ≤ t -> moveSteps target u c ≤ moveSteps target t c
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, h => by omega
  | u + 1, t + 1, c, h => by
    dsimp only [moveSteps]
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => exact Nat.le_refl 0
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      dsimp only
      have ih := @moveSteps_mono M target u t ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩ (by omega)
      omega

private theorem runCfg_inr_of_le {M : Machine} : forall {u t : Nat} {c ct : Cfg M},
    u ≤ t -> runCfg t c = .inr ct -> exists cu : Cfg M, runCfg u c = .inr cu
  | 0, _, c, _, _, _ => ⟨c, rfl⟩
  | u + 1, 0, _, _, hu, _ => by omega
  | u + 1, t + 1, c, ct, hu, hr => by
    dsimp only [runCfg] at hr ⊢
    cases hst : c.step with
    | inl b => rw [hst] at hr; nomatch hr
    | inr c' => rw [hst] at hr; exact @runCfg_inr_of_le M u t c' ct (by omega) hr

private theorem allFin_len : forall K : Nat, (allFin K).length = K
  | 0 => rfl
  | K + 1 => by dsimp only [allFin, List.length]; rw [List.length_map, allFin_len K]

private theorem mem_allFin : forall {K : Nat} (x : Fin K), x ∈ allFin K
  | 0, x => nomatch x
  | K + 1, ⟨0, _⟩ => List.mem_cons_self
  | K + 1, ⟨v + 1, hv⟩ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_allFin ⟨v, by omega⟩, rfl⟩)

private theorem pairFin_inj {A B : Nat} {x1 x2 : Fin A} {y1 y2 : Fin B}
    (h : pairFin x1 y1 = pairFin x2 y2) : x1 = x2 ∧ y1 = y2 := by
  have hv : x1.val * B + y1.val = x2.val * B + y2.val := congrArg Fin.val h
  have hy1 : y1.val < B := y1.isLt
  have hy2 : y2.val < B := y2.isLt
  have hx : x1.val = x2.val := by
    apply Classical.byContradiction; intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (x1.val + 1) * B ≤ x2.val * B := Nat.mul_le_mul_right B hlt
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
    · have hm : (x2.val + 1) * B ≤ x1.val * B := Nat.mul_le_mul_right B hgt
      rw [Nat.add_mul, Nat.one_mul] at hm; omega
  rw [hx] at hv
  exact ⟨Fin.ext hx, Fin.ext (by omega)⟩

private theorem filter_erase_lt_cmb {α : Type} [DecidableEq α] : forall (l : List α) (a : α),
    a ∈ l -> (l.filter (fun x => decide (x ≠ a))).length < l.length
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    dsimp only [List.filter]
    by_cases hxa : x = a
    · subst hxa; rw [decide_eq_false (fun hne => hne rfl)]; dsimp only [List.length_cons]
      have hle := List.length_filter_le (fun y => decide (y ≠ x)) xs; omega
    · have hm : a ∈ xs := by cases h with | head => exact absurd rfl hxa | tail _ ht => exact ht
      have ih := filter_erase_lt_cmb xs a hm
      rw [decide_eq_true hxa]; dsimp only [List.length_cons]; omega

private theorem nodup_le_cover_cmb {α : Type} [DecidableEq α] : forall (xs univ : List α),
    NoDup xs -> (forall x, x ∈ xs -> x ∈ univ) -> xs.length ≤ univ.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, univ, ⟨hnx, hnd⟩, hsub => by
    let univ' := univ.filter (fun y => decide (y ≠ x))
    have hlt := filter_erase_lt_cmb univ x (hsub x List.mem_cons_self)
    have ih := nodup_le_cover_cmb xs univ' hnd (fun y hy => List.mem_filter.mpr ⟨hsub y (List.mem_cons_of_mem _ hy), decide_eq_true (fun heq => by subst heq; exact hnx hy)⟩)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)

private def tabulateFin {α : Type} : (n : Nat) -> (Fin n -> α) -> List α
  | 0, _ => []
  | n + 1, f => f ⟨0, Nat.succ_pos n⟩ :: tabulateFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem tabulateFin_len {α : Type} : forall (n : Nat) (f : Fin n -> α), (tabulateFin n f).length = n
  | 0, _ => rfl
  | n + 1, f => by dsimp only [tabulateFin, List.length]; rw [tabulateFin_len n]

private theorem mem_tabulateFin {α : Type} : forall {n : Nat} {f : Fin n -> α} {y : α},
    y ∈ tabulateFin n f -> exists i : Fin n, f i = y
  | 0, _, _, h => nomatch h
  | n + 1, f, y, h => by
    cases h with
    | head => exact ⟨⟨0, Nat.succ_pos n⟩, rfl⟩
    | tail _ ht =>
      obtain ⟨j, rfl⟩ := mem_tabulateFin ht
      exact ⟨⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, rfl⟩

private theorem nodup_tabulateFin {α : Type} : forall {n : Nat} {f : Fin n -> α},
    (forall i j : Fin n, f i = f j -> i = j) -> NoDup (tabulateFin n f)
  | 0, _, _ => trivial
  | n + 1, f, hinj => by
    dsimp only [tabulateFin, NoDup]
    refine ⟨fun hm => ?_, nodup_tabulateFin (fun i j hij => ?_)⟩
    · obtain ⟨j, hj⟩ := mem_tabulateFin hm
      have heq := hinj ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ⟨0, Nat.succ_pos n⟩ hj
      have hv := congrArg Fin.val heq; dsimp only at hv; omega
    · have heq := hinj ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ hij
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)

private theorem pigeonhole_fin {N K : Nat} (f : Fin N -> Fin K) (hNK : K < N) :
    exists i j : Fin N, i.val < j.val ∧ f i = f j := by
  apply Classical.byContradiction; intro hno
  have hinj : forall i j : Fin N, f i = f j -> i = j := by
    intro i j hij
    apply Classical.byContradiction; intro hne
    have hval : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · exact hno ⟨i, j, hlt, hij⟩
    · exact hno ⟨j, i, hgt, hij.symm⟩
  have hle := nodup_le_cover_cmb (tabulateFin N f) (allFin K) (nodup_tabulateFin hinj) (fun x _ => mem_allFin x)
  rw [tabulateFin_len, allFin_len] at hle; omega

private theorem runCfg_repeat_forever {M : Machine} {c cloop : Cfg M} {u p : Nat}
    (hp : 1 ≤ p) (hu : runCfg u c = .inr cloop) (hloop : runCfg p cloop = .inr cloop) :
    forall m : Nat, runCfg (u + m * p) c = .inr cloop
  | 0 => by rw [Nat.zero_mul, Nat.add_zero]; exact hu
  | m + 1 => by
    rw [show u + (m + 1) * p = (u + m * p) + p by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc],
        runCfg_add_cmb (u + m * p) p c, runCfg_repeat_forever hp hu hloop m]
    exact hloop

private theorem not_halt_of_repeat {M : Machine} {T u p : Nat} {c cloop : Cfg M} {b_ans : Bool}
    (hT : runCfg T c = .inl b_ans) (hp : 1 ≤ p)
    (hu : runCfg u c = .inr cloop) (hloop : runCfg p cloop = .inr cloop) : False := by
  have hbig := runCfg_repeat_forever hp hu hloop (T + 1)
  have hge : T ≤ u + (T + 1) * p := by
    have hm : (T + 1) * 1 ≤ (T + 1) * p := Nat.mul_le_mul_left (T + 1) hp; omega
  rw [show u + (T + 1) * p = T + (u + (T + 1) * p - T) by omega, runCfg_add_cmb T _ c, hT] at hbig
  nomatch hbig

private theorem pure_stay_head_and_tape {M : Machine} : forall (k : Nat) (c ck : Cfg M),
    leftSteps k c = 0 -> rightSteps k c = 0 -> runCfg k c = .inr ck ->
    ck.head = c.head ∧ (forall i : Int, i ≠ c.head -> ck.tape i = c.tape i)
  | 0, c, ck, _, _, hr => by injection hr with hce; subst hce; exact ⟨rfl, fun _ _ => rfl⟩
  | k + 1, c, ck, hl, hrt, hr => by
    dsimp only [runCfg, Cfg.step] at hr
    dsimp only [leftSteps, rightSteps, moveSteps] at hl hrt
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => rw [hδ] at hr; nomatch hr
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hr hl hrt; dsimp only at hr hl hrt
      have hd : d = .stay := by
        cases d with
        | stay => rfl
        | left => dsimp only [isMoveEq] at hl; omega
        | right => dsimp only [isMoveEq] at hrt; omega
      subst hd; dsimp only [Move.apply, isMoveEq] at hr hl hrt
      have ih := pure_stay_head_and_tape k ⟨p, c.head, fun i => if i = c.head then a else c.tape i⟩ ck (by dsimp only [leftSteps]; omega) (by dsimp only [rightSteps]; omega) hr
      refine ⟨ih.1, fun i hne => ?_⟩
      rw [ih.2 i hne]; dsimp only
      split
      · next heq => exact absurd heq hne
      · rfl

private theorem pure_stay_prefix_bound {M : Machine} {T k : Nat} {c ck : Cfg M} {b_ans : Bool}
    (hT : runCfg T c = .inl b_ans) (hl : leftSteps k c = 0) (hrt : rightSteps k c = 0) (hr : runCfg k c = .inr ck) :
    k < (M.q + 1) * (M.s + 3) := by
  apply Classical.byContradiction; intro hge
  have hKlt : (M.q + 1) * (M.s + 3) < k + 1 := by omega
  let cfgAt : Fin (k + 1) -> Cfg M := fun i =>
    match h : runCfg i.val c with
    | .inr ci => ci
    | .inl _ => False.elim (by
      obtain ⟨ci, hci⟩ := runCfg_inr_of_le (by omega : i.val ≤ k) hr
      rw [hci] at h; nomatch h)
  have hcfg_spec : forall i : Fin (k + 1), runCfg i.val c = .inr (cfgAt i) := by
    intro i; dsimp only [cfgAt]
    obtain ⟨ci, hci⟩ := runCfg_inr_of_le (by omega : i.val ≤ k) hr
    split
    · next ci' h' => rw [hci] at h'; exact hci.trans h'
    · next b h' => rw [hci] at h'; nomatch h'
  obtain ⟨i, j, hij, hfeq⟩ := pigeonhole_fin (fun idx => pairFin (cfgAt idx).state ((cfgAt idx).tape c.head)) hKlt
  obtain ⟨hst, htp0⟩ := pairFin_inj hfeq
  have hi_stay := pure_stay_head_and_tape i.val c (cfgAt i)
    (Nat.eq_zero_of_le_zero (by have := @moveSteps_mono M .left i.val k c (by omega); dsimp only [leftSteps] at hl ⊢; omega))
    (Nat.eq_zero_of_le_zero (by have := @moveSteps_mono M .right i.val k c (by omega); dsimp only [rightSteps] at hrt ⊢; omega))
    (hcfg_spec i)
  have hj_stay := pure_stay_head_and_tape j.val c (cfgAt j)
    (Nat.eq_zero_of_le_zero (by have := @moveSteps_mono M .left j.val k c (by omega); dsimp only [leftSteps] at hl ⊢; omega))
    (Nat.eq_zero_of_le_zero (by have := @moveSteps_mono M .right j.val k c (by omega); dsimp only [rightSteps] at hrt ⊢; omega))
    (hcfg_spec j)
  have hce : cfgAt i = cfgAt j := cfg_eq_of_parts hst (hi_stay.1.trans hj_stay.1.symm) (fun x => by
    by_cases hxc : x = c.head
    · subst hxc; exact htp0
    · rw [hi_stay.2 x hxc, hj_stay.2 x hxc])
  have hj_split : runCfg (i.val + (j.val - i.val)) c = .inr (cfgAt j) := by
    rw [show i.val + (j.val - i.val) = j.val by omega]; exact hcfg_spec j
  rw [runCfg_add_cmb i.val (j.val - i.val) c, hcfg_spec i, ← hce] at hj_split
  exact not_halt_of_repeat hT (by omega : 1 ≤ j.val - i.val) (hcfg_spec i) hj_split

private theorem first_move_or_pure_stay {M : Machine} {b_ans : Bool} : forall (T : Nat) (c : Cfg M),
    runCfg T c = .inl b_ans ->
    (exists (k : Nat) (ck : Cfg M), leftSteps T c = 0 ∧ rightSteps T c = 0 ∧ staySteps T c = k ∧ runCfg k c = .inr ck) ∨
    (exists (u0 : Nat) (cm cn : Cfg M) (T' : Nat), leftSteps u0 c = 0 ∧ rightSteps u0 c = 0 ∧ runCfg u0 c = .inr cm ∧
      runCfg T' cn = .inl b_ans ∧
      staySteps T c = u0 + staySteps T' cn ∧
      leftSteps T c + rightSteps T c = 1 + (leftSteps T' cn + rightSteps T' cn))
  | 0, _, hT => nomatch hT
  | T + 1, c, hT => by
    dsimp only [runCfg, Cfg.step] at hT
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl b =>
      refine Or.inl ⟨0, c, ?_, ?_, ?_, rfl⟩
      · dsimp only [leftSteps, moveSteps]; rw [hδ]
      · dsimp only [rightSteps, moveSteps]; rw [hδ]
      · dsimp only [staySteps, moveSteps]; rw [hδ]
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hT; dsimp only at hT
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      cases d with
      | left =>
        refine Or.inr ⟨0, c, c', T, rfl, rfl, rfl, hT, ?_, ?_⟩
        · dsimp only [c', staySteps, moveSteps]; rw [hδ]; rfl
        · dsimp only [c', leftSteps, rightSteps, moveSteps]; rw [hδ]; dsimp only [isMoveEq]; omega
      | right =>
        refine Or.inr ⟨0, c, c', T, rfl, rfl, rfl, hT, ?_, ?_⟩
        · dsimp only [c', staySteps, moveSteps]; rw [hδ]; rfl
        · dsimp only [c', leftSteps, rightSteps, moveSteps]; rw [hδ]; dsimp only [isMoveEq]; omega
      | stay =>
        rcases first_move_or_pure_stay T c' hT with ⟨k, ck, hl', hr', hs', hrun'⟩ | ⟨u0, cm, cn, T', hl0, hr0, hrm, hrn, hs', hlr'⟩
        · refine Or.inl ⟨k + 1, ck, ?_, ?_, ?_, ?_⟩
          · dsimp only [leftSteps, moveSteps]; rw [hδ]; dsimp only [c', leftSteps] at hl'; dsimp only [isMoveEq]; omega
          · dsimp only [rightSteps, moveSteps]; rw [hδ]; dsimp only [c', rightSteps] at hr'; dsimp only [isMoveEq]; omega
          · dsimp only [staySteps, moveSteps]; rw [hδ]; dsimp only [c', staySteps] at hs'; dsimp only [isMoveEq]; omega
          · dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hrun'
        · refine Or.inr ⟨u0 + 1, cm, cn, T', ?_, ?_, ?_, hrn, ?_, ?_⟩
          · dsimp only [leftSteps, moveSteps]; rw [hδ]; dsimp only [c', leftSteps] at hl0; dsimp only [isMoveEq]; omega
          · dsimp only [rightSteps, moveSteps]; rw [hδ]; dsimp only [c', rightSteps] at hr0; dsimp only [isMoveEq]; omega
          · dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hrm
          · dsimp only [staySteps, moveSteps]; rw [hδ]; dsimp only [c', staySteps] at hs'; dsimp only [isMoveEq]; omega
          · dsimp only [leftSteps, rightSteps, moveSteps]; rw [hδ]; dsimp only [c', leftSteps, rightSteps] at hlr'; dsimp only [isMoveEq]; omega

private theorem activeSteps_le_cmb {M : Machine} : forall (t : Nat) (c : Cfg M), activeSteps t c ≤ t
  | 0, _ => Nat.le_refl 0
  | t + 1, c => by
    dsimp only [activeSteps]
    cases c.step with
    | inl _ => dsimp only; exact Nat.zero_le _
    | inr c2 => dsimp only; have := activeSteps_le_cmb t c2; omega

private theorem staySteps_bound_aux {M : Machine} {b_ans : Bool} : forall (N_mv T : Nat) (c : Cfg M),
    runCfg T c = .inl b_ans -> leftSteps T c + rightSteps T c = N_mv ->
    staySteps T c ≤ (N_mv + 1) * ((M.q + 1) * (M.s + 3))
  | 0, T, c, hT, hmv => by
    rcases first_move_or_pure_stay T c hT with ⟨k, ck, hl, hrt, hs, hrk⟩ | ⟨_, _, _, _, _, _, _, _, _, hlr⟩
    · have hk_le : k ≤ T := by
        have hp := activeSteps_partition T c
        have ha := activeSteps_le_cmb T c
        omega
      have hlk : leftSteps k c = 0 := Nat.eq_zero_of_le_zero (by have := @moveSteps_mono M .left k T c hk_le; dsimp only [leftSteps] at hl ⊢; omega)
      have hrk0 : rightSteps k c = 0 := Nat.eq_zero_of_le_zero (by have := @moveSteps_mono M .right k T c hk_le; dsimp only [rightSteps] at hrt ⊢; omega)
      have hlt := pure_stay_prefix_bound hT hlk hrk0 hrk
      rw [Nat.zero_add, Nat.one_mul]; omega
    · omega
  | N_mv + 1, T, c, hT, hmv => by
    rcases first_move_or_pure_stay T c hT with ⟨_, _, hl, hrt, _, _⟩ | ⟨u0, cm, cn, T', hl0, hr0, hrm, hrn, hs, hlr⟩
    · omega
    · have hu0_lt := pure_stay_prefix_bound hT hl0 hr0 hrm
      have ih := staySteps_bound_aux N_mv T' cn hrn (by omega)
      rw [hs, show N_mv + 1 + 1 = 1 + (N_mv + 1) by omega, Nat.add_mul, Nat.one_mul]
      omega

/-- Chiral step partition, signed head drift, and stationary burst bound: for every machine `M`,
horizon `t`, and configuration `c`, `activeSteps t c = leftSteps t c + staySteps t c + rightSteps t c`;
whenever `runCfg t c = .inr ct`, `ct.head + leftSteps t c = c.head + rightSteps t c`; and on any
halting run `runCfg T c = .inl b_ans`, `staySteps T c <= (leftSteps T c + rightSteps T c + 1) * ((M.q + 1) * (M.s + 3))`. -/
theorem chiral_step_partition_drift_and_stay_bound :
    (forall {M : Machine} (t : Nat) (c : Cfg M),
      activeSteps t c = leftSteps t c + staySteps t c + rightSteps t c) ∧
    (forall {M : Machine} (t : Nat) (c ct : Cfg M),
      runCfg t c = .inr ct -> ct.head + (leftSteps t c : Int) = c.head + (rightSteps t c : Int)) ∧
    (forall {M : Machine} (T : Nat) (c : Cfg M) (b_ans : Bool),
      runCfg T c = .inl b_ans ->
      staySteps T c ≤ (leftSteps T c + rightSteps T c + 1) * ((M.q + 1) * (M.s + 3))) :=
  ⟨activeSteps_partition, signed_head_drift, fun T c _ hT => staySteps_bound_aux _ T c hT rfl⟩

/-! ### 2. Linear Eastern & Western Virgin-Blank Horizons -/

private theorem ite_true_cmb {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) : (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem ite_false_cmb {α : Type} {P : Prop} [Decidable P] (hn : ¬ P) (a b : α) : (if P then a else b) = b := by
  split
  · next h => exact absurd h hn
  · rfl

private def EastShiftEq {M : Machine} (L_base Δ : Int) (x y : Cfg M) : Prop :=
  x.state = y.state ∧ y.head = x.head + Δ ∧ (forall i : Int, L_base ≤ i -> x.tape i = y.tape (i + Δ))

private def WestShiftEq {M : Machine} (U_base Δ : Int) (x y : Cfg M) : Prop :=
  x.state = y.state ∧ y.head = x.head - Δ ∧ (forall i : Int, i ≤ U_base -> x.tape i = y.tape (i - Δ))

private theorem eastShift_step {M : Machine} {L_base Δ : Int} {x y x' : Cfg M}
    (heq : EastShiftEq L_base Δ x y) (hfl : L_base ≤ x.head) (hst : x.step = .inr x') :
    exists y' : Cfg M, y.step = .inr y' ∧ EastShiftEq L_base Δ x' y' := by
  rcases heq with ⟨hstate, hhead, htape⟩
  have hcur : x.tape x.head = y.tape y.head := by rw [hhead]; exact htape x.head hfl
  dsimp only [Cfg.step] at hst ⊢
  rw [← hstate, ← hcur]
  cases hδ : M.δ x.state (x.tape x.head) with
  | inl _ => rw [hδ] at hst; nomatch hst
  | inr pad =>
    rcases pad with ⟨p, a, d⟩
    rw [hδ] at hst; injection hst with hx'
    refine ⟨⟨p, d.apply y.head, fun i => if i = y.head then a else y.tape i⟩, rfl, ?_⟩
    subst hx'; refine ⟨rfl, by rw [hhead]; cases d <;> dsimp only [Move.apply] <;> omega, fun i hi => ?_⟩
    dsimp only
    by_cases hih : i = x.head
    · subst hih; rw [hhead, ite_true_cmb rfl, ite_true_cmb rfl]
    · have hih2 : i + Δ ≠ y.head := by omega
      rw [ite_false_cmb hih, ite_false_cmb hih2]; exact htape i hi

private theorem eastShift_iter {M : Machine} (L_base Δ : Int) (hΔ : 0 ≤ Δ) :
    forall (p : Nat) {x y x_end : Cfg M},
      EastShiftEq L_base Δ x y ->
      (forall w : Nat, forall xw : Cfg M, w < p -> runCfg w x = .inr xw -> L_base ≤ xw.head) ->
      runCfg p x = .inr x_end ->
      exists y_end : Cfg M, runCfg p y = .inr y_end ∧ EastShiftEq L_base Δ x_end y_end ∧
        (forall w : Nat, forall yw : Cfg M, w < p -> runCfg w y = .inr yw -> L_base + Δ ≤ yw.head)
  | 0, x, y, x_end, heq, _, hr => by
    injection hr with hxe; subst hxe
    exact ⟨y, rfl, heq, fun _ _ hw _ => by omega⟩
  | p + 1, x, y, x_end, heq, hfl, hr => by
    dsimp only [runCfg] at hr ⊢
    cases hst : x.step with
    | inl _ => rw [hst] at hr; nomatch hr
    | inr x' =>
      rw [hst] at hr
      have hx0 : L_base ≤ x.head := hfl 0 x (Nat.succ_pos p) rfl
      obtain ⟨y', hy', heq'⟩ := eastShift_step heq hx0 hst
      rw [hy']
      obtain ⟨y_end, hy_end, heq_end, hfl_y⟩ := eastShift_iter L_base Δ hΔ p heq'
        (fun w xw hw hrw => hfl (w + 1) xw (Nat.succ_lt_succ hw) (by dsimp only [runCfg]; rw [hst]; exact hrw)) hr
      refine ⟨y_end, hy_end, heq_end, fun w yw hw hry => ?_⟩
      cases w with
      | zero => injection hry with hye; subst hye; rw [heq.2.1]; omega
      | succ w' =>
        dsimp only [runCfg] at hry; rw [hy'] at hry
        exact hfl_y w' yw (by omega) hry

private theorem westShift_step {M : Machine} {U_base Δ : Int} {x y x' : Cfg M}
    (heq : WestShiftEq U_base Δ x y) (hfl : x.head ≤ U_base) (hst : x.step = .inr x') :
    exists y' : Cfg M, y.step = .inr y' ∧ WestShiftEq U_base Δ x' y' := by
  rcases heq with ⟨hstate, hhead, htape⟩
  have hcur : x.tape x.head = y.tape y.head := by rw [hhead]; exact htape x.head hfl
  dsimp only [Cfg.step] at hst ⊢
  rw [← hstate, ← hcur]
  cases hδ : M.δ x.state (x.tape x.head) with
  | inl _ => rw [hδ] at hst; nomatch hst
  | inr pad =>
    rcases pad with ⟨p, a, d⟩
    rw [hδ] at hst; injection hst with hx'
    refine ⟨⟨p, d.apply y.head, fun i => if i = y.head then a else y.tape i⟩, rfl, ?_⟩
    subst hx'; refine ⟨rfl, by rw [hhead]; cases d <;> dsimp only [Move.apply] <;> omega, fun i hi => ?_⟩
    dsimp only
    by_cases hih : i = x.head
    · subst hih; rw [hhead, ite_true_cmb rfl, ite_true_cmb rfl]
    · have hih2 : i - Δ ≠ y.head := by omega
      rw [ite_false_cmb hih, ite_false_cmb hih2]; exact htape i hi

private theorem westShift_iter {M : Machine} (U_base Δ : Int) (hΔ : 0 ≤ Δ) :
    forall (p : Nat) {x y x_end : Cfg M},
      WestShiftEq U_base Δ x y ->
      (forall w : Nat, forall xw : Cfg M, w < p -> runCfg w x = .inr xw -> xw.head ≤ U_base) ->
      runCfg p x = .inr x_end ->
      exists y_end : Cfg M, runCfg p y = .inr y_end ∧ WestShiftEq U_base Δ x_end y_end ∧
        (forall w : Nat, forall yw : Cfg M, w < p -> runCfg w y = .inr yw -> yw.head ≤ U_base - Δ)
  | 0, x, y, x_end, heq, _, hr => by
    injection hr with hxe; subst hxe
    exact ⟨y, rfl, heq, fun _ _ hw _ => by omega⟩
  | p + 1, x, y, x_end, heq, hfl, hr => by
    dsimp only [runCfg] at hr ⊢
    cases hst : x.step with
    | inl _ => rw [hst] at hr; nomatch hr
    | inr x' =>
      rw [hst] at hr
      have hx0 : x.head ≤ U_base := hfl 0 x (Nat.succ_pos p) rfl
      obtain ⟨y', hy', heq'⟩ := westShift_step heq hx0 hst
      rw [hy']
      obtain ⟨y_end, hy_end, heq_end, hfl_y⟩ := westShift_iter U_base Δ hΔ p heq'
        (fun w xw hw hrw => hfl (w + 1) xw (Nat.succ_lt_succ hw) (by dsimp only [runCfg]; rw [hst]; exact hrw)) hr
      refine ⟨y_end, hy_end, heq_end, fun w yw hw hry => ?_⟩
      cases w with
      | zero => injection hry with hye; subst hye; rw [heq.2.1]; omega
      | succ w' =>
        dsimp only [runCfg] at hry; rw [hy'] at hry
        exact hfl_y w' yw (by omega) hry

private theorem tape_unchanged_of_head_lt {M : Machine} (B_cut : Int) :
    forall (k : Nat) {c ck : Cfg M},
      (forall v : Nat, forall cv : Cfg M, v < k -> runCfg v c = .inr cv -> cv.head < B_cut) ->
      runCfg k c = .inr ck -> forall i : Int, B_cut ≤ i -> ck.tape i = c.tape i
  | 0, _, ck, _, hr, _, _ => by injection hr with hce; subst hce; rfl
  | k + 1, c, ck, hlt, hr, i, hi => by
    dsimp only [runCfg, Cfg.step] at hr
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => rw [hδ] at hr; nomatch hr
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hr; dsimp only at hr
      have hc0 : c.head < B_cut := hlt 0 c (Nat.succ_pos k) rfl
      have ih := tape_unchanged_of_head_lt B_cut k
        (fun v cv hv hrv => hlt (v + 1) cv (Nat.succ_lt_succ hv) (by dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hrv)) hr i hi
      rw [ih]; dsimp only
      split
      · next heq => omega
      · rfl

private theorem tape_unchanged_of_head_gt {M : Machine} (B_cut : Int) :
    forall (k : Nat) {c ck : Cfg M},
      (forall v : Nat, forall cv : Cfg M, v < k -> runCfg v c = .inr cv -> B_cut < cv.head) ->
      runCfg k c = .inr ck -> forall i : Int, i ≤ B_cut -> ck.tape i = c.tape i
  | 0, _, ck, _, hr, _, _ => by injection hr with hce; subst hce; rfl
  | k + 1, c, ck, hgt, hr, i, hi => by
    dsimp only [runCfg, Cfg.step] at hr
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => rw [hδ] at hr; nomatch hr
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hr; dsimp only at hr
      have hc0 : B_cut < c.head := hgt 0 c (Nat.succ_pos k) rfl
      have ih := tape_unchanged_of_head_gt B_cut k
        (fun v cv hv hrv => hgt (v + 1) cv (Nat.succ_lt_succ hv) (by dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hrv)) hr i hi
      rw [ih]; dsimp only
      split
      · next heq => omega
      · rfl

private theorem exists_first_east_hit {M : Machine} (Target : Int) :
    forall (k : Nat) (c ck : Cfg M),
      c.head < Target -> leftSteps k c = 0 -> runCfg k c = .inr ck -> Target ≤ ck.head ->
      exists s : Nat, exists cs : Cfg M, s ≤ k ∧ runCfg s c = .inr cs ∧ cs.head = Target ∧
        (forall v : Nat, forall cv : Cfg M, v < s -> runCfg v c = .inr cv -> cv.head < Target)
  | 0, c, ck, hlt, _, hr, hge => by injection hr with hce; subst hce; omega
  | k + 1, c, ck, hlt, hl, hr, hge => by
    dsimp only [runCfg, Cfg.step] at hr
    dsimp only [leftSteps, moveSteps] at hl
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => rw [hδ] at hr; nomatch hr
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hr hl; dsimp only at hr hl
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      have hd_le : d.apply c.head ≤ Target := by cases d <;> dsimp only [Move.apply, isMoveEq] at hl ⊢ <;> omega
      by_cases hhit : d.apply c.head = Target
      · refine ⟨1, c', Nat.succ_le_succ (Nat.zero_le k), ?_, hhit, fun v cv hv hrv => ?_⟩
        · dsimp only [runCfg, Cfg.step]; rw [hδ]
        · have hv0 : v = 0 := by omega
          subst hv0; injection hrv with hve; subst hve; exact hlt
      · obtain ⟨s', cs', hs'k, hrs', hcs'h, hprev⟩ := exists_first_east_hit Target k c' ck (by dsimp only [c']; omega) (by dsimp only [c', leftSteps]; omega) hr hge
        refine ⟨s' + 1, cs', Nat.succ_le_succ hs'k, ?_, hcs'h, fun v cv hv hrv => ?_⟩
        · dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hrs'
        · cases v with
          | zero => injection hrv with hve; subst hve; exact hlt
          | succ v' =>
            dsimp only [runCfg, Cfg.step] at hrv; rw [hδ] at hrv
            exact hprev v' cv (by omega) hrv

private theorem exists_first_west_hit {M : Machine} (Target : Int) :
    forall (k : Nat) (c ck : Cfg M),
      Target < c.head -> rightSteps k c = 0 -> runCfg k c = .inr ck -> ck.head ≤ Target ->
      exists s : Nat, exists cs : Cfg M, s ≤ k ∧ runCfg s c = .inr cs ∧ cs.head = Target ∧
        (forall v : Nat, forall cv : Cfg M, v < s -> runCfg v c = .inr cv -> Target < cv.head)
  | 0, c, ck, hgt, _, hr, hle => by injection hr with hce; subst hce; omega
  | k + 1, c, ck, hgt, hrt, hr, hle => by
    dsimp only [runCfg, Cfg.step] at hr
    dsimp only [rightSteps, moveSteps] at hrt
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => rw [hδ] at hr; nomatch hr
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hr hrt; dsimp only at hr hrt
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      have hd_ge : Target ≤ d.apply c.head := by cases d <;> dsimp only [Move.apply, isMoveEq] at hrt ⊢ <;> omega
      by_cases hhit : d.apply c.head = Target
      · refine ⟨1, c', Nat.succ_le_succ (Nat.zero_le k), ?_, hhit, fun v cv hv hrv => ?_⟩
        · dsimp only [runCfg, Cfg.step]; rw [hδ]
        · have hv0 : v = 0 := by omega
          subst hv0; injection hrv with hve; subst hve; exact hgt
      · obtain ⟨s', cs', hs'k, hrs', hcs'h, hprev⟩ := exists_first_west_hit Target k c' ck (by dsimp only [c']; omega) (by dsimp only [c', rightSteps]; omega) hr hle
        refine ⟨s' + 1, cs', Nat.succ_le_succ hs'k, ?_, hcs'h, fun v cv hv hrv => ?_⟩
        · dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hrs'
        · cases v with
          | zero => injection hrv with hve; subst hve; exact hgt
          | succ v' =>
            dsimp only [runCfg, Cfg.step] at hrv; rw [hδ] at hrv
            exact hprev v' cv (by omega) hrv

private theorem leftSteps_split_le {M : Machine} : forall (s k : Nat) (c cs : Cfg M),
    s ≤ k -> leftSteps k c = 0 -> runCfg s c = .inr cs -> leftSteps (k - s) cs = 0
  | 0, k, c, cs, _, hl, hrs => by injection hrs with hce; subst hce; simpa using hl
  | s + 1, 0, _, _, hs, _, _ => by omega
  | s + 1, k + 1, c, cs, hs, hl, hrs => by
    dsimp only [runCfg, Cfg.step] at hrs
    dsimp only [leftSteps, moveSteps] at hl
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => rw [hδ] at hrs; nomatch hrs
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hrs hl; dsimp only at hrs hl
      rw [show k + 1 - (s + 1) = k - s by omega]
      exact leftSteps_split_le s k _ cs (by omega) (by dsimp only [leftSteps]; omega) hrs

private theorem rightSteps_split_le {M : Machine} : forall (s k : Nat) (c cs : Cfg M),
    s ≤ k -> rightSteps k c = 0 -> runCfg s c = .inr cs -> rightSteps (k - s) cs = 0
  | 0, k, c, cs, _, hrt, hrs => by injection hrs with hce; subst hce; simpa using hrt
  | s + 1, 0, _, _, hs, _, _ => by omega
  | s + 1, k + 1, c, cs, hs, hrt, hrs => by
    dsimp only [runCfg, Cfg.step] at hrs
    dsimp only [rightSteps, moveSteps] at hrt
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => rw [hδ] at hrs; nomatch hrs
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hrs hrt; dsimp only at hrs hrt
      rw [show k + 1 - (s + 1) = k - s by omega]
      exact rightSteps_split_le s k _ cs (by omega) (by dsimp only [rightSteps]; omega) hrs

private theorem no_left_prefix_head_lt {M : Machine} {T k : Nat} {c ck : Cfg M} {R0 : Int} {b_ans : Bool}
    (hT : runCfg T c = .inl b_ans) (hc0 : c.head < R0)
    (hblank : forall i : Int, R0 ≤ i -> c.tape i = ⟨0, by omega⟩)
    (hl : leftSteps k c = 0) (hr : runCfg k c = .inr ck) :
    ck.head < R0 + ((M.q + 1 : Nat) : Int) := by
  apply Classical.byContradiction; intro hge
  have hex : forall idx : Fin (M.q + 2), exists s : Nat, exists cs : Cfg M,
      s ≤ k ∧ runCfg s c = .inr cs ∧ cs.head = R0 + (idx.val : Int) ∧
      (forall v : Nat, forall cv : Cfg M, v < s -> runCfg v c = .inr cv -> cv.head < R0 + (idx.val : Int)) :=
    fun idx => exists_first_east_hit (R0 + (idx.val : Int)) k c ck (by omega) hl hr (by have := idx.isLt; omega)
  -- Extract canonical witness state via Classical.choose? No — avoid Classical.choose if possible, or use Classical.choose (standard axiom!):
  let hitTime : Fin (M.q + 2) -> Nat := fun idx => Classical.choose (hex idx)
  let hitCfg  : Fin (M.q + 2) -> Cfg M := fun idx => Classical.choose (Classical.choose_spec (hex idx))
  have hspec : forall idx : Fin (M.q + 2),
      hitTime idx ≤ k ∧ runCfg (hitTime idx) c = .inr (hitCfg idx) ∧ (hitCfg idx).head = R0 + (idx.val : Int) ∧
      (forall v : Nat, forall cv : Cfg M, v < hitTime idx -> runCfg v c = .inr cv -> cv.head < R0 + (idx.val : Int)) :=
    fun idx => Classical.choose_spec (Classical.choose_spec (hex idx))
  obtain ⟨a, b, hab_lt, hst_eq⟩ := pigeonhole_fin (fun idx : Fin (M.q + 2) => (hitCfg idx).state) (by omega : M.q + 1 < M.q + 2)
  have hsa_lt_sb : hitTime a < hitTime b := by
    apply Classical.byContradiction; intro hle
    by_cases heq_t : hitTime a = hitTime b
    · have h1 := (hspec a).2.1; have h2 := (hspec b).2.1
      rw [heq_t, h2] at h1; injection h1 with hce
      have hh1 := (hspec a).2.2.1; have hh2 := (hspec b).2.2.1
      rw [← hce, hh2] at hh1; omega
    · have hlt_ba : hitTime b < hitTime a := by omega
      have h_prev := (hspec a).2.2.2 (hitTime b) (hitCfg b) hlt_ba (hspec b).2.1
      rw [(hspec b).2.2.1] at h_prev; omega
  let p := hitTime b - hitTime a
  let Δ : Int := (b.val : Int) - (a.val : Int)
  have h_ca_cb : runCfg p (hitCfg a) = .inr (hitCfg b) := by
    have h := (hspec b).2.1
    rw [show hitTime b = hitTime a + p by omega, runCfg_add_cmb (hitTime a) p c, (hspec a).2.1] at h
    exact h
  have h_shift0 : EastShiftEq (hitCfg a).head Δ (hitCfg a) (hitCfg b) := by
    refine ⟨hst_eq, by rw [(hspec a).2.2.1, (hspec b).2.2.1]; dsimp only [Δ]; omega, fun i hi => ?_⟩
    have hta := tape_unchanged_of_head_lt (R0 + (a.val : Int)) (hitTime a) (hspec a).2.2.2 (hspec a).2.1 i (by rw [(hspec a).2.2.1] at hi; exact hi)
    have htb := tape_unchanged_of_head_lt (R0 + (b.val : Int)) (hitTime b) (hspec b).2.2.2 (hspec b).2.1 (i + Δ) (by rw [(hspec a).2.2.1] at hi; dsimp only [Δ]; omega)
    rw [hta, htb, hblank i (by rw [(hspec a).2.2.1] at hi; omega), hblank (i + Δ) (by rw [(hspec a).2.2.1] at hi; dsimp only [Δ]; omega)]
  have h_fl0 : forall w : Nat, forall xw : Cfg M, w < p -> runCfg w (hitCfg a) = .inr xw -> (hitCfg a).head ≤ xw.head := by
    intro w xw hwp hrw
    have hl_ca : leftSteps (k - hitTime a) (hitCfg a) = 0 := leftSteps_split_le (hitTime a) k c (hitCfg a) (hspec a).1 hl (hspec a).2.1
    have hbk := (hspec b).1; have hlw : leftSteps w (hitCfg a) = 0 := Nat.eq_zero_of_le_zero (by have := @moveSteps_mono M .left w (k - hitTime a) (hitCfg a) (by dsimp only [p] at hwp; omega); dsimp only [leftSteps] at hl_ca ⊢; omega)
    have hdr := signed_head_drift w (hitCfg a) xw hrw
    omega
  have h_pump : forall m : Nat, exists xm ym : Cfg M,
      runCfg (hitTime a + m * p) c = .inr xm ∧ runCfg p xm = .inr ym ∧
      EastShiftEq ((hitCfg a).head + (m : Int) * Δ) Δ xm ym ∧
      (forall w : Nat, forall xw : Cfg M, w < p -> runCfg w xm = .inr xw -> (hitCfg a).head + (m : Int) * Δ ≤ xw.head) := by
    intro m; induction m with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, Int.ofNat_zero, Int.zero_mul, Int.add_zero]
      exact ⟨hitCfg a, hitCfg b, (hspec a).2.1, h_ca_cb, h_shift0, h_fl0⟩
    | succ m' ihm =>
      obtain ⟨xm, ym, hrxm, hrym, heqm, hflm⟩ := ihm
      obtain ⟨zm, hrzm, heq_yz, hfl_y⟩ := eastShift_iter ((hitCfg a).head + (m' : Int) * Δ) Δ (by dsimp only [Δ]; omega) p heqm hflm hrym
      have h_ry_c : runCfg (hitTime a + (m' + 1) * p) c = .inr ym := by
        rw [show hitTime a + (m' + 1) * p = (hitTime a + m' * p) + p by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc],
            runCfg_add_cmb (hitTime a + m' * p) p c, hrxm]; exact hrym
      have hlin : (hitCfg a).head + (m' : Int) * Δ + Δ = (hitCfg a).head + (((m' + 1 : Nat) : Int)) * Δ := by
        rw [Int.natCast_add, Int.add_mul]; simp; omega
      refine ⟨ym, zm, h_ry_c, hrzm, ⟨heq_yz.1, heq_yz.2.1, fun i hi => heq_yz.2.2 i (by dsimp only [Δ] at *; omega)⟩, fun w yw hw hry => ?_⟩
      rw [← hlin]; exact hfl_y w yw hw hry
  obtain ⟨x_big, _, hrx_big, _, _, _⟩ := h_pump (T + 1)
  have hgeT : T ≤ hitTime a + (T + 1) * p := by
    have hm : (T + 1) * 1 ≤ (T + 1) * p := Nat.mul_le_mul_left (T + 1) (by omega : 1 ≤ p); omega
  rw [show hitTime a + (T + 1) * p = T + (hitTime a + (T + 1) * p - T) by omega, runCfg_add_cmb T _ c, hT] at hrx_big
  nomatch hrx_big

private theorem no_right_prefix_head_gt {M : Machine} {T k : Nat} {c ck : Cfg M} {L0 : Int} {b_ans : Bool}
    (hT : runCfg T c = .inl b_ans) (hc0 : L0 ≤ c.head)
    (hblank : forall i : Int, i < L0 -> c.tape i = ⟨0, by omega⟩)
    (hrt : rightSteps k c = 0) (hr : runCfg k c = .inr ck) :
    L0 - ((M.q + 1 : Nat) : Int) ≤ ck.head := by
  apply Classical.byContradiction; intro hlt_bad
  have hex : forall idx : Fin (M.q + 2), exists s : Nat, exists cs : Cfg M,
      s ≤ k ∧ runCfg s c = .inr cs ∧ cs.head = L0 - 1 - (idx.val : Int) ∧
      (forall v : Nat, forall cv : Cfg M, v < s -> runCfg v c = .inr cv -> L0 - 1 - (idx.val : Int) < cv.head) :=
    fun idx => exists_first_west_hit (L0 - 1 - (idx.val : Int)) k c ck (by omega) hrt hr (by have := idx.isLt; omega)
  let hitTime : Fin (M.q + 2) -> Nat := fun idx => Classical.choose (hex idx)
  let hitCfg  : Fin (M.q + 2) -> Cfg M := fun idx => Classical.choose (Classical.choose_spec (hex idx))
  have hspec : forall idx : Fin (M.q + 2),
      hitTime idx ≤ k ∧ runCfg (hitTime idx) c = .inr (hitCfg idx) ∧ (hitCfg idx).head = L0 - 1 - (idx.val : Int) ∧
      (forall v : Nat, forall cv : Cfg M, v < hitTime idx -> runCfg v c = .inr cv -> L0 - 1 - (idx.val : Int) < cv.head) :=
    fun idx => Classical.choose_spec (Classical.choose_spec (hex idx))
  obtain ⟨a, b, hab_lt, hst_eq⟩ := pigeonhole_fin (fun idx : Fin (M.q + 2) => (hitCfg idx).state) (by omega : M.q + 1 < M.q + 2)
  have hsa_lt_sb : hitTime a < hitTime b := by
    apply Classical.byContradiction; intro hle
    by_cases heq_t : hitTime a = hitTime b
    · have h1 := (hspec a).2.1; have h2 := (hspec b).2.1
      rw [heq_t, h2] at h1; injection h1 with hce
      have hh1 := (hspec a).2.2.1; have hh2 := (hspec b).2.2.1
      rw [← hce, hh2] at hh1; omega
    · have hlt_ba : hitTime b < hitTime a := by omega
      have h_prev := (hspec a).2.2.2 (hitTime b) (hitCfg b) hlt_ba (hspec b).2.1
      rw [(hspec b).2.2.1] at h_prev; omega
  let p := hitTime b - hitTime a
  let Δ : Int := (b.val : Int) - (a.val : Int)
  have h_ca_cb : runCfg p (hitCfg a) = .inr (hitCfg b) := by
    have h := (hspec b).2.1
    rw [show hitTime b = hitTime a + p by omega, runCfg_add_cmb (hitTime a) p c, (hspec a).2.1] at h
    exact h
  have h_shift0 : WestShiftEq (hitCfg a).head Δ (hitCfg a) (hitCfg b) := by
    refine ⟨hst_eq, by rw [(hspec a).2.2.1, (hspec b).2.2.1]; dsimp only [Δ]; omega, fun i hi => ?_⟩
    have hta := tape_unchanged_of_head_gt (L0 - 1 - (a.val : Int)) (hitTime a) (hspec a).2.2.2 (hspec a).2.1 i (by rw [(hspec a).2.2.1] at hi; exact hi)
    have htb := tape_unchanged_of_head_gt (L0 - 1 - (b.val : Int)) (hitTime b) (hspec b).2.2.2 (hspec b).2.1 (i - Δ) (by rw [(hspec a).2.2.1] at hi; dsimp only [Δ]; omega)
    rw [hta, htb, hblank i (by rw [(hspec a).2.2.1] at hi; omega), hblank (i - Δ) (by rw [(hspec a).2.2.1] at hi; dsimp only [Δ]; omega)]
  have h_fl0 : forall w : Nat, forall xw : Cfg M, w < p -> runCfg w (hitCfg a) = .inr xw -> xw.head ≤ (hitCfg a).head := by
    intro w xw hwp hrw
    have hrt_ca : rightSteps (k - hitTime a) (hitCfg a) = 0 := rightSteps_split_le (hitTime a) k c (hitCfg a) (hspec a).1 hrt (hspec a).2.1
    have hbk := (hspec b).1; have hrtw : rightSteps w (hitCfg a) = 0 := Nat.eq_zero_of_le_zero (by have := @moveSteps_mono M .right w (k - hitTime a) (hitCfg a) (by dsimp only [p] at hwp; omega); dsimp only [rightSteps] at hrt_ca ⊢; omega)
    have hdr := signed_head_drift w (hitCfg a) xw hrw
    omega
  have h_pump : forall m : Nat, exists xm ym : Cfg M,
      runCfg (hitTime a + m * p) c = .inr xm ∧ runCfg p xm = .inr ym ∧
      WestShiftEq ((hitCfg a).head - (m : Int) * Δ) Δ xm ym ∧
      (forall w : Nat, forall xw : Cfg M, w < p -> runCfg w xm = .inr xw -> xw.head ≤ (hitCfg a).head - (m : Int) * Δ) := by
    intro m; induction m with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, Int.ofNat_zero, Int.zero_mul, Int.sub_zero]
      exact ⟨hitCfg a, hitCfg b, (hspec a).2.1, h_ca_cb, h_shift0, h_fl0⟩
    | succ m' ihm =>
      obtain ⟨xm, ym, hrxm, hrym, heqm, hflm⟩ := ihm
      obtain ⟨zm, hrzm, heq_yz, hfl_y⟩ := westShift_iter ((hitCfg a).head - (m' : Int) * Δ) Δ (by dsimp only [Δ]; omega) p heqm hflm hrym
      have h_ry_c : runCfg (hitTime a + (m' + 1) * p) c = .inr ym := by
        rw [show hitTime a + (m' + 1) * p = (hitTime a + m' * p) + p by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc],
            runCfg_add_cmb (hitTime a + m' * p) p c, hrxm]; exact hrym
      have hlin : (hitCfg a).head - (m' : Int) * Δ - Δ = (hitCfg a).head - (((m' + 1 : Nat) : Int)) * Δ := by
        rw [Int.natCast_add, Int.add_mul]; simp; omega
      refine ⟨ym, zm, h_ry_c, hrzm, ⟨heq_yz.1, heq_yz.2.1, fun i hi => heq_yz.2.2 i (by dsimp only [Δ] at *; omega)⟩, fun w yw hw hry => ?_⟩
      rw [← hlin]; exact hfl_y w yw hw hry
  obtain ⟨x_big, _, hrx_big, _, _, _⟩ := h_pump (T + 1)
  have hgeT : T ≤ hitTime a + (T + 1) * p := by
    have hm : (T + 1) * 1 ≤ (T + 1) * p := Nat.mul_le_mul_left (T + 1) (by omega : 1 ≤ p); omega
  rw [show hitTime a + (T + 1) * p = T + (hitTime a + (T + 1) * p - T) by omega, runCfg_add_cmb T _ c, hT] at hrx_big
  nomatch hrx_big

private theorem first_left_split {M : Machine} {b_ans : Bool} : forall (T : Nat) (c : Cfg M),
    runCfg T c = .inl b_ans -> 1 ≤ leftSteps T c ->
    exists (u0 : Nat) (cm cn : Cfg M) (T' : Nat), leftSteps u0 c = 0 ∧ runCfg u0 c = .inr cm ∧ cm.step = .inr cn ∧
      cn.head = cm.head - 1 ∧ (forall i : Int, cm.head < i -> cn.tape i = cm.tape i) ∧
      T = u0 + 1 + T' ∧ runCfg T' cn = .inl b_ans ∧ leftSteps T c = 1 + leftSteps T' cn
  | 0, _, hT, _ => nomatch hT
  | T + 1, c, hT, hl1 => by
    dsimp only [runCfg, Cfg.step] at hT
    dsimp only [leftSteps, moveSteps] at hl1
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => simp only [hδ] at hl1; omega
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hT hl1; dsimp only at hT hl1
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      cases d with
      | left =>
        refine ⟨0, c, c', T, rfl, rfl, ?_, rfl, ?_, by omega, hT, ?_⟩
        · dsimp only [Cfg.step]; rw [hδ]
        · intro i hi; dsimp only [c']; split
          · next heq => omega
          · rfl
        · dsimp only [c', leftSteps, moveSteps]; rw [hδ]; rfl
      | stay =>
        dsimp only [isMoveEq] at hl1
        obtain ⟨u0, cm, cn, T', hl0, hrm, hstep_m, hhn, htn, hTeq, hrn, hl_eq⟩ := first_left_split T c' hT (by dsimp only [c', leftSteps]; omega)
        refine ⟨u0 + 1, cm, cn, T', ?_, ?_, hstep_m, hhn, htn, by omega, hrn, ?_⟩
        · dsimp only [leftSteps, moveSteps]; rw [hδ]; dsimp only [c', leftSteps] at hl0; dsimp only [isMoveEq]; omega
        · dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hrm
        · dsimp only [leftSteps, moveSteps]; rw [hδ]; dsimp only [c', leftSteps] at hl_eq; dsimp only [isMoveEq]; omega
      | right =>
        dsimp only [isMoveEq] at hl1
        obtain ⟨u0, cm, cn, T', hl0, hrm, hstep_m, hhn, htn, hTeq, hrn, hl_eq⟩ := first_left_split T c' hT (by dsimp only [c', leftSteps]; omega)
        refine ⟨u0 + 1, cm, cn, T', ?_, ?_, hstep_m, hhn, htn, by omega, hrn, ?_⟩
        · dsimp only [leftSteps, moveSteps]; rw [hδ]; dsimp only [c', leftSteps] at hl0; dsimp only [isMoveEq]; omega
        · dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hrm
        · dsimp only [leftSteps, moveSteps]; rw [hδ]; dsimp only [c', leftSteps] at hl_eq; dsimp only [isMoveEq]; omega

private theorem first_right_split {M : Machine} {b_ans : Bool} : forall (T : Nat) (c : Cfg M),
    runCfg T c = .inl b_ans -> 1 ≤ rightSteps T c ->
    exists (u0 : Nat) (cm cn : Cfg M) (T' : Nat), rightSteps u0 c = 0 ∧ runCfg u0 c = .inr cm ∧ cm.step = .inr cn ∧
      cn.head = cm.head + 1 ∧ (forall i : Int, i < cm.head -> cn.tape i = cm.tape i) ∧
      T = u0 + 1 + T' ∧ runCfg T' cn = .inl b_ans ∧ rightSteps T c = 1 + rightSteps T' cn
  | 0, _, hT, _ => nomatch hT
  | T + 1, c, hT, hr1 => by
    dsimp only [runCfg, Cfg.step] at hT
    dsimp only [rightSteps, moveSteps] at hr1
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl _ => simp only [hδ] at hr1; omega
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hT hr1; dsimp only at hT hr1
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      cases d with
      | right =>
        refine ⟨0, c, c', T, rfl, rfl, ?_, rfl, ?_, by omega, hT, ?_⟩
        · dsimp only [Cfg.step]; rw [hδ]
        · intro i hi; dsimp only [c']; split
          · next heq => omega
          · rfl
        · dsimp only [c', rightSteps, moveSteps]; rw [hδ]; rfl
      | stay =>
        dsimp only [isMoveEq] at hr1
        obtain ⟨u0, cm, cn, T', hr0, hrm, hstep_m, hhn, htn, hTeq, hrn, hr_eq⟩ := first_right_split T c' hT (by dsimp only [c', rightSteps]; omega)
        refine ⟨u0 + 1, cm, cn, T', ?_, ?_, hstep_m, hhn, htn, by omega, hrn, ?_⟩
        · dsimp only [rightSteps, moveSteps]; rw [hδ]; dsimp only [c', rightSteps] at hr0; dsimp only [isMoveEq]; omega
        · dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hrm
        · dsimp only [rightSteps, moveSteps]; rw [hδ]; dsimp only [c', rightSteps] at hr_eq; dsimp only [isMoveEq]; omega
      | left =>
        dsimp only [isMoveEq] at hr1
        obtain ⟨u0, cm, cn, T', hr0, hrm, hstep_m, hhn, htn, hTeq, hrn, hr_eq⟩ := first_right_split T c' hT (by dsimp only [c', rightSteps]; omega)
        refine ⟨u0 + 1, cm, cn, T', ?_, ?_, hstep_m, hhn, htn, by omega, hrn, ?_⟩
        · dsimp only [rightSteps, moveSteps]; rw [hδ]; dsimp only [c', rightSteps] at hr0; dsimp only [isMoveEq]; omega
        · dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hrm
        · dsimp only [rightSteps, moveSteps]; rw [hδ]; dsimp only [c', rightSteps] at hr_eq; dsimp only [isMoveEq]; omega

private theorem east_blank_horizon_aux {M : Machine} : forall (B T : Nat) (c : Cfg M) (R0 : Int) {b_ans : Bool},
    runCfg T c = .inl b_ans -> leftSteps T c = B -> c.head < R0 ->
    (forall i : Int, R0 ≤ i -> c.tape i = ⟨0, by omega⟩) ->
    forall u : Nat, forall cu : Cfg M, u ≤ T -> runCfg u c = .inr cu ->
      cu.head < R0 + (((B + 1) * (M.q + 1) : Nat) : Int) ∧
      (forall i : Int, R0 + (((B + 1) * (M.q + 1) : Nat) : Int) ≤ i -> cu.tape i = ⟨0, by omega⟩)
  | 0, T, c, R0, _, hT, hB, hc0, hblank, u, cu, huT, hru => by
    have hlu : leftSteps u c = 0 := Nat.eq_zero_of_le_zero (by have := moveSteps_mono .left c huT; dsimp only [leftSteps] at hB ⊢; omega)
    have hh : forall v : Nat, forall cv : Cfg M, v ≤ u -> runCfg v c = .inr cv -> cv.head < R0 + ((M.q + 1 : Nat) : Int) := by
      intro v cv hvu hrv
      have hlv : leftSteps v c = 0 := Nat.eq_zero_of_le_zero (by have := moveSteps_mono .left c hvu; dsimp only [leftSteps] at hlu ⊢; omega)
      exact no_left_prefix_head_lt hT hc0 hblank hlv hrv
    rw [Nat.zero_add, Nat.one_mul]
    refine ⟨hh u cu (Nat.le_refl u) hru, fun i hi => ?_⟩
    rw [tape_unchanged_of_head_lt (R0 + ((M.q + 1 : Nat) : Int)) u (fun v cv hv hrv => hh v cv (by omega) hrv) hru i hi]
    exact hblank i (by omega)
  | B + 1, T, c, R0, _, hT, hB, hc0, hblank, u, cu, huT, hru => by
    obtain ⟨u0, cm, cn, T', hl0, hrm, hstep_m, hhn, htn, hTeq, hrn, hl_eq⟩ := first_left_split T c hT (by omega)
    have hpfx : forall v : Nat, forall cv : Cfg M, v ≤ u0 -> runCfg v c = .inr cv -> cv.head < R0 + ((M.q + 1 : Nat) : Int) := by
      intro v cv hvu0 hrv
      have hlv : leftSteps v c = 0 := Nat.eq_zero_of_le_zero (by have := moveSteps_mono .left c hvu0; dsimp only [leftSteps] at hl0 ⊢; omega)
      exact no_left_prefix_head_lt hT hc0 hblank hlv hrv
    by_cases hu_le : u ≤ u0
    · have h1 := hpfx u cu hu_le hru
      have ht_cu := tape_unchanged_of_head_lt (R0 + ((M.q + 1 : Nat) : Int)) u (fun v cv hv hrv => hpfx v cv (by omega) hrv) hru
      have hmul : (M.q + 1 : Nat) ≤ (B + 1 + 1) * (M.q + 1) := Nat.le_mul_of_pos_left (M.q + 1) (by omega)
      refine ⟨by omega, fun i hi => ?_⟩
      rw [ht_cu i (by omega)]; exact hblank i (by omega)
    · have hcm_lt := hpfx u0 cm (Nat.le_refl u0) hrm
      have hcm_tp := tape_unchanged_of_head_lt (R0 + ((M.q + 1 : Nat) : Int)) u0 (fun v cv hv hrv => hpfx v cv (by omega) hrv) hrm
      have hcn_lt : cn.head < R0 + ((M.q + 1 : Nat) : Int) := by omega
      have hcn_blank : forall i : Int, R0 + ((M.q + 1 : Nat) : Int) ≤ i -> cn.tape i = ⟨0, by omega⟩ := by
        intro i hi; rw [htn i (by omega), hcm_tp i hi]; exact hblank i (by omega)
      have hr_u0_1 : runCfg (u0 + 1) c = .inr cn := by
        rw [runCfg_add_cmb u0 1 c, hrm]; dsimp only [runCfg]; rw [hstep_m]
      have hru1 : runCfg (u - (u0 + 1)) cn = .inr cu := by
        have h_s2 : runCfg ((u0 + 1) + (u - (u0 + 1))) c = .inr cu := by rw [show (u0 + 1) + (u - (u0 + 1)) = u by omega]; exact hru
        rw [runCfg_add_cmb (u0 + 1) (u - (u0 + 1)) c, hr_u0_1] at h_s2; exact h_s2
      have ih := east_blank_horizon_aux B T' cn (R0 + ((M.q + 1 : Nat) : Int)) hrn (by omega) hcn_lt hcn_blank (u - (u0 + 1)) cu (by omega) hru1
      have h_alg : R0 + ((M.q + 1 : Nat) : Int) + (((B + 1) * (M.q + 1) : Nat) : Int) =
                   R0 + (((B + 1 + 1) * (M.q + 1) : Nat) : Int) := by
        rw [show (B + 1 + 1) * (M.q + 1) = (M.q + 1) + (B + 1) * (M.q + 1) by rw [Nat.add_mul, Nat.one_mul]; omega]
        omega
      rw [h_alg] at ih; exact ih

private theorem west_blank_horizon_aux {M : Machine} : forall (F T : Nat) (c : Cfg M) (L0 : Int) {b_ans : Bool},
    runCfg T c = .inl b_ans -> rightSteps T c = F -> L0 ≤ c.head ->
    (forall i : Int, i < L0 -> c.tape i = ⟨0, by omega⟩) ->
    forall u : Nat, forall cu : Cfg M, u ≤ T -> runCfg u c = .inr cu ->
      L0 - (((F + 1) * (M.q + 1) : Nat) : Int) ≤ cu.head ∧
      (forall i : Int, i < L0 - (((F + 1) * (M.q + 1) : Nat) : Int) -> cu.tape i = ⟨0, by omega⟩)
  | 0, T, c, L0, _, hT, hF, hc0, hblank, u, cu, huT, hru => by
    have hrtu : rightSteps u c = 0 := Nat.eq_zero_of_le_zero (by have := moveSteps_mono .right c huT; dsimp only [rightSteps] at hF ⊢; omega)
    have hh : forall v : Nat, forall cv : Cfg M, v ≤ u -> runCfg v c = .inr cv -> L0 - ((M.q + 1 : Nat) : Int) ≤ cv.head := by
      intro v cv hvu hrv
      have hrtv : rightSteps v c = 0 := Nat.eq_zero_of_le_zero (by have := moveSteps_mono .right c hvu; dsimp only [rightSteps] at hrtu ⊢; omega)
      exact no_right_prefix_head_gt hT hc0 hblank hrtv hrv
    rw [Nat.zero_add, Nat.one_mul]
    refine ⟨hh u cu (Nat.le_refl u) hru, fun i hi => ?_⟩
    rw [tape_unchanged_of_head_gt (L0 - ((M.q + 1 : Nat) : Int) - 1) u (fun v cv hv hrv => by have := hh v cv (by omega) hrv; omega) hru i (by omega)]
    exact hblank i (by omega)
  | F + 1, T, c, L0, _, hT, hF, hc0, hblank, u, cu, huT, hru => by
    obtain ⟨u0, cm, cn, T', hr0, hrm, hstep_m, hhn, htn, hTeq, hrn, hr_eq⟩ := first_right_split T c hT (by omega)
    have hpfx : forall v : Nat, forall cv : Cfg M, v ≤ u0 -> runCfg v c = .inr cv -> L0 - ((M.q + 1 : Nat) : Int) ≤ cv.head := by
      intro v cv hvu0 hrv
      have hrtv : rightSteps v c = 0 := Nat.eq_zero_of_le_zero (by have := moveSteps_mono .right c hvu0; dsimp only [rightSteps] at hr0 ⊢; omega)
      exact no_right_prefix_head_gt hT hc0 hblank hrtv hrv
    by_cases hu_le : u ≤ u0
    · have h1 := hpfx u cu hu_le hru
      have ht_cu := tape_unchanged_of_head_gt (L0 - ((M.q + 1 : Nat) : Int) - 1) u (fun v cv hv hrv => by have := hpfx v cv (by omega) hrv; omega) hru
      have hmul : (M.q + 1 : Nat) ≤ (F + 1 + 1) * (M.q + 1) := Nat.le_mul_of_pos_left (M.q + 1) (by omega)
      refine ⟨by omega, fun i hi => ?_⟩
      rw [ht_cu i (by omega)]; exact hblank i (by omega)
    · have hcm_ge := hpfx u0 cm (Nat.le_refl u0) hrm
      have hcm_tp := tape_unchanged_of_head_gt (L0 - ((M.q + 1 : Nat) : Int) - 1) u0 (fun v cv hv hrv => by have := hpfx v cv (by omega) hrv; omega) hrm
      have hcn_ge : L0 - ((M.q + 1 : Nat) : Int) ≤ cn.head := by omega
      have hcn_blank : forall i : Int, i < L0 - ((M.q + 1 : Nat) : Int) -> cn.tape i = ⟨0, by omega⟩ := by
        intro i hi; rw [htn i (by omega), hcm_tp i (by omega)]; exact hblank i (by omega)
      have hr_u0_1 : runCfg (u0 + 1) c = .inr cn := by
        rw [runCfg_add_cmb u0 1 c, hrm]; dsimp only [runCfg]; rw [hstep_m]
      have hru1 : runCfg (u - (u0 + 1)) cn = .inr cu := by
        have h_s2 : runCfg ((u0 + 1) + (u - (u0 + 1))) c = .inr cu := by rw [show (u0 + 1) + (u - (u0 + 1)) = u by omega]; exact hru
        rw [runCfg_add_cmb (u0 + 1) (u - (u0 + 1)) c, hr_u0_1] at h_s2; exact h_s2
      have ih := west_blank_horizon_aux F T' cn (L0 - ((M.q + 1 : Nat) : Int)) hrn (by omega) hcn_ge hcn_blank (u - (u0 + 1)) cu (by omega) hru1
      have h_alg : L0 - ((M.q + 1 : Nat) : Int) - (((F + 1) * (M.q + 1) : Nat) : Int) =
                   L0 - (((F + 1 + 1) * (M.q + 1) : Nat) : Int) := by
        rw [show (F + 1 + 1) * (M.q + 1) = (M.q + 1) + (F + 1) * (M.q + 1) by rw [Nat.add_mul, Nat.one_mul]; omega]
        omega
      rw [h_alg] at ih; exact ih

/-- Linear chiral virgin-blank horizons: for every halting run `runCfg T c = .inl b_ans`,
(1) if `c.head < R0` and cells `>= R0` are initially blank `0`, then `B := leftSteps T c` bounds
every active head below `R0 + (B + 1) * (M.q + 1)` and keeps cells `>= R0 + (B + 1) * (M.q + 1)`
blank; and (2) if `L0 <= c.head` and cells `< L0` are initially blank `0`, then `F := rightSteps T c`
bounds every active head at or above `L0 - (F + 1) * (M.q + 1)` and keeps cells `< L0 - (F + 1) * (M.q + 1)` blank. -/
theorem linear_chiral_virgin_blank_horizons :
    (forall {M : Machine} (T : Nat) (c : Cfg M) (R0 : Int) (b_ans : Bool),
      runCfg T c = .inl b_ans -> c.head < R0 -> (forall i : Int, R0 ≤ i -> c.tape i = ⟨0, by omega⟩) ->
      forall u : Nat, forall cu : Cfg M, u ≤ T -> runCfg u c = .inr cu ->
        cu.head < R0 + (((leftSteps T c + 1) * (M.q + 1) : Nat) : Int) ∧
        (forall i : Int, R0 + (((leftSteps T c + 1) * (M.q + 1) : Nat) : Int) ≤ i -> cu.tape i = ⟨0, by omega⟩)) ∧
    (forall {M : Machine} (T : Nat) (c : Cfg M) (L0 : Int) (b_ans : Bool),
      runCfg T c = .inl b_ans -> L0 ≤ c.head -> (forall i : Int, i < L0 -> c.tape i = ⟨0, by omega⟩) ->
      forall u : Nat, forall cu : Cfg M, u ≤ T -> runCfg u c = .inr cu ->
        L0 - (((rightSteps T c + 1) * (M.q + 1) : Nat) : Int) ≤ cu.head ∧
        (forall i : Int, i < L0 - (((rightSteps T c + 1) * (M.q + 1) : Nat) : Int) -> cu.tape i = ⟨0, by omega⟩)) :=
  ⟨fun T c R0 _ hT hc0 hbl => east_blank_horizon_aux (leftSteps T c) T c R0 hT rfl hc0 hbl,
   fun T c L0 _ hT hc0 hbl => west_blank_horizon_aux (rightSteps T c) T c L0 hT rfl hc0 hbl⟩

/-! ### 3. Linear Runtime Bounds From `rightSteps` Alone & From `bitLen n + leftSteps` -/

private theorem halt_end_cfg {M : Machine} {b_ans : Bool} : forall (T : Nat) (c : Cfg M),
    runCfg T c = .inl b_ans ->
    let S := activeSteps T c
    S < T ∧ exists c_end : Cfg M, runCfg S c = .inr c_end ∧ c_end.step = .inl b_ans ∧
      leftSteps T c = leftSteps S c ∧ rightSteps T c = rightSteps S c
  | 0, _, hT => nomatch hT
  | T + 1, c, hT => by
    dsimp only [runCfg] at hT
    cases hst : c.step with
    | inl b =>
      rw [hst] at hT; injection hT with hbe; subst hbe
      have hS0 : activeSteps (T + 1) c = 0 := by dsimp only [activeSteps]; rw [hst]
      rw [hS0]
      refine ⟨Nat.succ_pos T, c, rfl, hst, ?_, ?_⟩
      · dsimp only [leftSteps, moveSteps]; dsimp only [Cfg.step] at hst
        cases hδ : M.δ c.state (c.tape c.head) with | inl _ => rfl | inr pad => rw [hδ] at hst; nomatch hst
      · dsimp only [rightSteps, moveSteps]; dsimp only [Cfg.step] at hst
        cases hδ : M.δ c.state (c.tape c.head) with | inl _ => rfl | inr pad => rw [hδ] at hst; nomatch hst
    | inr c' =>
      rw [hst] at hT
      obtain ⟨hS'lt, c_end, hr_end, hst_end, hl_eq, hrt_eq⟩ := halt_end_cfg T c' hT
      have hS_succ : activeSteps (T + 1) c = 1 + activeSteps T c' := by dsimp only [activeSteps]; rw [hst]
      rw [hS_succ, Nat.one_add]
      dsimp only [Cfg.step] at hst
      cases hδ : M.δ c.state (c.tape c.head) with
      | inl _ => rw [hδ] at hst; nomatch hst
      | inr pad =>
        rcases pad with ⟨p, a, d⟩
        rw [hδ] at hst; injection hst with hc'
        subst hc'
        refine ⟨Nat.succ_lt_succ hS'lt, c_end, ?_, hst_end, ?_, ?_⟩
        · dsimp only [runCfg, Cfg.step]; rw [hδ]; exact hr_end
        · simp only [leftSteps, moveSteps, hδ]; dsimp only [leftSteps] at hl_eq; rw [hl_eq]
        · simp only [rightSteps, moveSteps, hδ]; dsimp only [rightSteps] at hrt_eq; rw [hrt_eq]

private theorem init_west_blank (M : Machine) (n : Nat) {i : Int} (hi : i < 0) :
    (M.init n).tape i = ⟨0, by omega⟩ := by
  dsimp only [Machine.init]
  split
  · next h => omega
  · rfl

private theorem init_east_blank (M : Machine) (n : Nat) {i : Int} (hi : ((max 1 (bitLen n) : Nat) : Int) ≤ i) :
    (M.init n).tape i = ⟨0, by omega⟩ := by
  dsimp only [Machine.init]
  split
  · next h =>
    have hbl : bitLen n ≤ i.toNat := by omega
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hbl
    have hlt := lt_two_pow_bitLen n
    omega
  · rfl

/-- Linear runtime bounds from `rightSteps` alone and from `bitLen n + leftSteps`: on any halting
computation `M.run n T = .inl b_ans`, letting `F := rightSteps T (M.init n)` and
`B := leftSteps T (M.init n)`, (1) `leftSteps` and `activeSteps` are bounded purely linearly in `F`
(independent of `n`), and (2) `rightSteps` and `activeSteps` are bounded linearly in
`max 1 (bitLen n) + B`. -/
theorem linear_runtime_bounds_from_right_and_left_moves (M : Machine) (n T : Nat) (b_ans : Bool)
    (hrun : M.run n T = .inl b_ans) :
    let F := rightSteps T (M.init n)
    let B := leftSteps T (M.init n)
    (B ≤ F + (F + 1) * (M.q + 1) ∧
     activeSteps T (M.init n) ≤ (2 * F + 1 + (F + 1) * (M.q + 1)) * ((M.q + 1) * (M.s + 3) + 1)) ∧
    (F ≤ B + max 1 (bitLen n) + (B + 1) * (M.q + 1) ∧
     activeSteps T (M.init n) ≤ (2 * B + 1 + max 1 (bitLen n) + (B + 1) * (M.q + 1)) * ((M.q + 1) * (M.s + 3) + 1)) := by
  have hT : runCfg T (M.init n) = .inl b_ans := by rwa [← run_eq_runCfg_cmb M n T]
  obtain ⟨hS_lt, c_end, hr_end, _, hl_eq, hrt_eq⟩ := halt_end_cfg T (M.init n) hT
  let S := activeSteps T (M.init n)
  have hdr := signed_head_drift S (M.init n) c_end hr_end
  have hh0 : (M.init n).head = 0 := rfl
  rw [hh0, ← hl_eq, ← hrt_eq] at hdr
  have hpart := activeSteps_partition T (M.init n)
  have hstay := staySteps_bound_aux _ T (M.init n) hT rfl
  have hwest := (west_blank_horizon_aux (rightSteps T (M.init n)) T (M.init n) 0 hT rfl (by rw [hh0]; omega)
    (fun i hi => init_west_blank M n hi) S c_end (by omega) hr_end).1
  have heast := (east_blank_horizon_aux (leftSteps T (M.init n)) T (M.init n) ((max 1 (bitLen n) : Nat) : Int)
    hT rfl (by rw [hh0]; omega) (fun i hi => init_east_blank M n hi) S c_end (by omega) hr_end).1
  dsimp only
  let F := rightSteps T (M.init n)
  let B := leftSteps T (M.init n)
  let QS := (M.q + 1) * (M.s + 3)
  have hB_le : B ≤ F + (F + 1) * (M.q + 1) := by dsimp only [B, F] at *; omega
  have hF_le : F ≤ B + max 1 (bitLen n) + (B + 1) * (M.q + 1) := by dsimp only [B, F] at *; omega
  have h_act_le : forall MvCap : Nat, B + F + 1 ≤ MvCap -> activeSteps T (M.init n) ≤ MvCap * (QS + 1) := by
    intro MvCap hcap
    have hs_cap : staySteps T (M.init n) ≤ MvCap * QS := Nat.le_trans hstay (Nat.mul_le_mul_right QS hcap)
    rw [Nat.mul_add, Nat.mul_one, hpart]
    dsimp only [B, F] at hcap; omega
  refine ⟨⟨hB_le, h_act_le (2 * F + 1 + (F + 1) * (M.q + 1)) (by omega)⟩,
          ⟨hF_le, h_act_le (2 * B + 1 + max 1 (bitLen n) + (B + 1) * (M.q + 1)) (by omega)⟩⟩

/-! ### 4 & 5. Chiral Unboundedness (`Problem1` / `Problem3Robust`) & Super-Linear `Problem3` Bounds -/

private theorem run_halts_at_activeSteps_succ (M : Machine) (n T : Nat) {b_ans : Bool}
    (hrun : M.run n T = .inl b_ans) : M.run n (activeSteps T (M.init n) + 1) = .inl b_ans := by
  have hT : runCfg T (M.init n) = .inl b_ans := by rwa [← run_eq_runCfg_cmb M n T]
  obtain ⟨_, c_end, hr_end, hst_end, _, _⟩ := halt_end_cfg T (M.init n) hT
  rw [run_eq_runCfg_cmb M n (activeSteps T (M.init n) + 1),
      runCfg_add_cmb (activeSteps T (M.init n)) 1 (M.init n), hr_end]
  dsimp only [runCfg]; rw [hst_end]

private theorem maxPrefix_spec (g : Nat -> Nat) : forall N : Nat, exists B : Nat, forall m : Nat, m < N -> g m ≤ B
  | 0 => ⟨0, fun _ hm => by omega⟩
  | N + 1 => by
    obtain ⟨B, hB⟩ := maxPrefix_spec g N
    refine ⟨max B (g N), fun m hm => ?_⟩
    by_cases hmN : m = N
    · subst hmN; exact Nat.le_max_right B (g m)
    · exact Nat.le_trans (hB m (by omega)) (Nat.le_max_left B (g N))

/-- Chiral unboundedness under `Problem1` and `Problem3Robust`: for every machine `M` and runtime `T`
computing `center`, (1) under `Problem1`, `rightSteps (T n) (M.init n)` is unbounded along an
unbounded sequence of inputs (`forall B N, exists n >= N, B < rightSteps`); and (2) under
`Problem3Robust`, `leftSteps (T n) (M.init n)` is unbounded along an unbounded sequence of inputs. -/
theorem chiral_unboundedness_under_problem1_and_problem3Robust :
    (Problem1 -> forall {M : Machine} {T : Nat -> Nat}, Computes M center T ->
      forall B N : Nat, exists n : Nat, N ≤ n ∧ B < rightSteps (T n) (M.init n)) ∧
    (Problem3Robust -> forall {M : Machine} {T : Nat -> Nat}, Computes M center T ->
      forall B N : Nat, exists n : Nat, N ≤ n ∧ B < leftSteps (T n) (M.init n)) := by
  refine ⟨fun hP1 {M} {T} hcomp B N => ?_, fun hP3R {M} {T} hcomp B N => ?_⟩
  · apply Classical.byContradiction; intro hno
    obtain ⟨B0, hB0⟩ := maxPrefix_spec (fun m => rightSteps (T m) (M.init m)) N
    let Bmax := max B B0
    have hF_all : forall n : Nat, rightSteps (T n) (M.init n) ≤ Bmax := by
      intro n
      by_cases hn : N ≤ n
      · apply Classical.byContradiction; intro hgt; exact hno ⟨n, hn, Nat.lt_of_le_of_lt (Nat.le_max_left B B0) (by omega)⟩
      · exact Nat.le_trans (hB0 n (by omega)) (Nat.le_max_right B B0)
    let C_const := (2 * Bmax + 1 + (Bmax + 1) * (M.q + 1)) * ((M.q + 1) * (M.s + 3) + 1) + 1
    have hcomp_const : Computes M center (fun _ => C_const) := by
      intro n
      have hlin := (linear_runtime_bounds_from_right_and_left_moves M n (T n) (center n) (hcomp n)).1.2
      have hF := hF_all n
      have hcap : 2 * rightSteps (T n) (M.init n) + 1 + (rightSteps (T n) (M.init n) + 1) * (M.q + 1) ≤
                  2 * Bmax + 1 + (Bmax + 1) * (M.q + 1) := by
        have hm := Nat.mul_le_mul_right (M.q + 1) (by omega : rightSteps (T n) (M.init n) + 1 ≤ Bmax + 1); omega
      have hact_le : activeSteps (T n) (M.init n) + 1 ≤ C_const := by
        have hm2 := Nat.mul_le_mul_right ((M.q + 1) * (M.s + 3) + 1) hcap; dsimp only [C_const]; omega
      have hhalt := run_halts_at_activeSteps_succ M n (T n) (hcomp n)
      rw [show C_const = (activeSteps (T n) (M.init n) + 1) + (C_const - (activeSteps (T n) (M.init n) + 1)) by omega]
      exact Machine.run_add hhalt _
    obtain ⟨n_big, _, hgt⟩ := time_unbounded_of_problem1 hP1 hcomp_const C_const 0
    omega
  · apply Classical.byContradiction; intro hno
    obtain ⟨B0, hB0⟩ := maxPrefix_spec (fun m => leftSteps (T m) (M.init m)) N
    let Bmax := max B B0
    have hB_all : forall n : Nat, leftSteps (T n) (M.init n) ≤ Bmax := by
      intro n
      by_cases hn : N ≤ n
      · apply Classical.byContradiction; intro hgt; exact hno ⟨n, hn, Nat.lt_of_le_of_lt (Nat.le_max_left B B0) (by omega)⟩
      · exact Nat.le_trans (hB0 n (by omega)) (Nat.le_max_right B B0)
    let QS1 := (M.q + 1) * (M.s + 3) + 1
    let T_log : Nat -> Nat := fun n => (2 * Bmax + 1 + max 1 (bitLen n) + (Bmax + 1) * (M.q + 1)) * QS1 + 1
    have hcomp_log : Computes M center T_log := by
      intro n
      have hlin := (linear_runtime_bounds_from_right_and_left_moves M n (T n) (center n) (hcomp n)).2.2
      have hBn := hB_all n
      have hcap : 2 * leftSteps (T n) (M.init n) + 1 + max 1 (bitLen n) + (leftSteps (T n) (M.init n) + 1) * (M.q + 1) ≤
                  2 * Bmax + 1 + max 1 (bitLen n) + (Bmax + 1) * (M.q + 1) := by
        have hm := Nat.mul_le_mul_right (M.q + 1) (by omega : leftSteps (T n) (M.init n) + 1 ≤ Bmax + 1); omega
      have hact_le : activeSteps (T n) (M.init n) + 1 ≤ T_log n := by
        have hm2 := Nat.mul_le_mul_right ((M.q + 1) * (M.s + 3) + 1) hcap; dsimp only [T_log, QS1]; omega
      have hhalt := run_halts_at_activeSteps_succ M n (T n) (hcomp n)
      rw [show T_log n = (activeSteps (T n) (M.init n) + 1) + (T_log n - (activeSteps (T n) (M.init n) + 1)) by omega]
      exact Machine.run_add hhalt _
    obtain ⟨k_exp, _, hpow_all⟩ := exists_gt_pow_of_problem3Robust hP3R hcomp_log
    obtain ⟨N_bl, hN_bl⟩ := exists_bitLen_succ_pow_le (k_exp + 1)
    let C_slope := (2 * Bmax + 2 + (Bmax + 1) * (M.q + 1)) * QS1 + 1
    obtain ⟨n_w, hn_ge, hn_gt⟩ := hpow_all (max N_bl (2 ^ (C_slope ^ k_exp)))
    have hT_lin : T_log n_w ≤ C_slope * (bitLen n_w + 1) := by
      let A := 2 * Bmax + 1 + (Bmax + 1) * (M.q + 1)
      have hmx : max 1 (bitLen n_w) ≤ bitLen n_w + 1 := by omega
      have hA_mul : A ≤ A * (bitLen n_w + 1) := Nat.le_mul_of_pos_right A (Nat.succ_pos _)
      have hlhs : 2 * Bmax + 1 + max 1 (bitLen n_w) + (Bmax + 1) * (M.q + 1) = A + max 1 (bitLen n_w) := by dsimp only [A]; omega
      have hsum_le : 2 * Bmax + 1 + max 1 (bitLen n_w) + (Bmax + 1) * (M.q + 1) ≤ (A + 1) * (bitLen n_w + 1) := by
        rw [hlhs, Nat.add_mul A 1 (bitLen n_w + 1), Nat.one_mul]
        exact Nat.add_le_add hA_mul hmx
      have hm := Nat.mul_le_mul_right QS1 hsum_le
      rw [Nat.mul_right_comm (A + 1) (bitLen n_w + 1) QS1] at hm
      have hcs : C_slope = (A + 1) * QS1 + 1 :=
        congrArg (fun x => x * QS1 + 1) (by dsimp only [A]; omega : 2 * Bmax + 2 + (Bmax + 1) * (M.q + 1) = A + 1)
      dsimp only [T_log]; rw [hcs, Nat.add_mul ((A + 1) * QS1) 1 (bitLen n_w + 1), Nat.one_mul]
      exact Nat.add_le_add hm (Nat.succ_pos (bitLen n_w))
    have hpow_le : forall (a b e : Nat), a ≤ b -> a ^ e ≤ b ^ e := by
      intro a b e hab; induction e with | zero => exact Nat.le_refl 1 | succ e' ih => rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul ih hab
    have hmul_pow : forall (a b e : Nat), (a * b) ^ e = a ^ e * b ^ e := by
      intro a b e; induction e with
      | zero => rfl
      | succ e' ih => rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih, Nat.mul_assoc, Nat.mul_left_comm (b ^ e') a b, ← Nat.mul_assoc]
    have hCk_le_bl : C_slope ^ k_exp ≤ bitLen n_w + 1 := by
      apply Classical.byContradiction; intro hgt_ck
      have hlt_bl : bitLen n_w < C_slope ^ k_exp := by omega
      have h2le : 2 ^ bitLen n_w ≤ 2 ^ (C_slope ^ k_exp) := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega)
      have hnw_lt := lt_two_pow_bitLen n_w
      have h2ge : 2 ^ (C_slope ^ k_exp) ≤ n_w := Nat.le_trans (Nat.le_max_right N_bl _) hn_ge
      omega
    have hTk : T_log n_w ^ k_exp ≤ n_w := by
      have h1 := hpow_le (T_log n_w) (C_slope * (bitLen n_w + 1)) k_exp hT_lin
      rw [hmul_pow] at h1
      have h2 := Nat.mul_le_mul_right ((bitLen n_w + 1) ^ k_exp) hCk_le_bl
      have h3 : (bitLen n_w + 1) * (bitLen n_w + 1) ^ k_exp = (bitLen n_w + 1) ^ (k_exp + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [h3] at h2
      exact Nat.le_trans h1 (Nat.le_trans h2 (hN_bl n_w (Nat.le_trans (Nat.le_max_left N_bl _) hn_ge)))
    omega

/-- Super-linear chiral move lower bounds under `Problem3`: if `Problem3` holds, then for every
machine `M` and runtime `T` with `Computes M center T` and every slope `K` and threshold `N`,
there exists `n >= N` at which both `K * n < leftSteps (T n) (M.init n)` and
`K * n < rightSteps (T n) (M.init n)` hold simultaneously. -/
theorem superlinear_left_and_right_moves_under_problem3 (hP3 : Problem3)
    {M : Machine} {T : Nat -> Nat} (hcomp : Computes M center T) (K N : Nat) :
    exists n : Nat, N ≤ n ∧ K * n < leftSteps (T n) (M.init n) ∧ K * n < rightSteps (T n) (M.init n) := by
  let T_tight : Nat -> Nat := fun m => activeSteps (T m) (M.init m) + 1
  have hcomp_t : Computes M center T_tight := fun m => run_halts_at_activeSteps_succ M m (T m) (hcomp m)
  obtain ⟨N_bl, hN_bl⟩ := exists_bitLen_succ_pow_le 1
  let N_thr := max (max N 1) N_bl
  obtain ⟨T_pref, hT_pref⟩ := maxPrefix_spec T_tight N_thr
  let QS1 := (M.q + 1) * (M.s + 3) + 1
  let M_fac := (2 * K + 3 + (K + 1) * (M.q + 1)) * QS1 + 2
  let C_huge := max M_fac T_pref
  obtain ⟨n, hn_gt_huge⟩ := exists_gt_mul_of_problem3 hP3 hcomp_t C_huge
  have hn_ge : N_thr ≤ n := by
    apply Classical.byContradiction; intro hlt_thr
    have htp := hT_pref n (by omega)
    have hch : T_pref ≤ C_huge := Nat.le_max_right M_fac T_pref
    have hcm : C_huge ≤ C_huge * (n + 1) := Nat.le_mul_of_pos_right C_huge (Nat.succ_pos n)
    omega
  have hn_gt : M_fac * n < T_tight n := by
    have hm1 : M_fac ≤ C_huge := Nat.le_max_left M_fac T_pref
    have hm2 : M_fac * n ≤ M_fac * (n + 1) := Nat.mul_le_mul_left M_fac (by omega)
    have hm3 : M_fac * (n + 1) ≤ C_huge * (n + 1) := Nat.mul_le_mul_right (n + 1) hm1
    omega
  have hN : N ≤ n := Nat.le_trans (Nat.le_max_left N 1) (Nat.le_trans (Nat.le_max_left _ N_bl) hn_ge)
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_max_right N 1) (Nat.le_trans (Nat.le_max_left _ N_bl) hn_ge)
  have hbl_le : max 1 (bitLen n) ≤ n := by
    have h1 := hN_bl n (Nat.le_trans (Nat.le_max_right _ N_bl) hn_ge); rw [Nat.pow_one] at h1; omega
  have hbounds := linear_runtime_bounds_from_right_and_left_moves M n (T n) (center n) (hcomp n)
  refine ⟨n, hN, ?_, ?_⟩
  · apply Classical.byContradiction; intro hle_B
    have hB : leftSteps (T n) (M.init n) ≤ K * n := by omega
    have hcap : 2 * leftSteps (T n) (M.init n) + 1 + max 1 (bitLen n) + (leftSteps (T n) (M.init n) + 1) * (M.q + 1) ≤
                (2 * K + 3 + (K + 1) * (M.q + 1)) * n := by
      have hm := Nat.mul_le_mul_right (M.q + 1) (by rw [Nat.add_mul, Nat.one_mul]; omega : leftSteps (T n) (M.init n) + 1 ≤ (K + 1) * n)
      rw [Nat.mul_right_comm (K + 1) n (M.q + 1)] at hm
      rw [show (2 * K + 3 + (K + 1) * (M.q + 1)) * n = 2 * (K * n) + 3 * n + (K + 1) * (M.q + 1) * n by
            rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 K n]]
      omega
    have hact_le := Nat.le_trans hbounds.2.2 (Nat.mul_le_mul_right ((M.q + 1) * (M.s + 3) + 1) hcap)
    rw [Nat.mul_right_comm _ n ((M.q + 1) * (M.s + 3) + 1)] at hact_le
    dsimp only [T_tight, M_fac, QS1] at hn_gt
    rw [Nat.add_mul] at hn_gt; omega
  · apply Classical.byContradiction; intro hle_F
    have hF : rightSteps (T n) (M.init n) ≤ K * n := by omega
    have hcap : 2 * rightSteps (T n) (M.init n) + 1 + (rightSteps (T n) (M.init n) + 1) * (M.q + 1) ≤
                (2 * K + 3 + (K + 1) * (M.q + 1)) * n := by
      have hm := Nat.mul_le_mul_right (M.q + 1) (by rw [Nat.add_mul, Nat.one_mul]; omega : rightSteps (T n) (M.init n) + 1 ≤ (K + 1) * n)
      rw [Nat.mul_right_comm (K + 1) n (M.q + 1)] at hm
      rw [show (2 * K + 3 + (K + 1) * (M.q + 1)) * n = 2 * (K * n) + 3 * n + (K + 1) * (M.q + 1) * n by
            rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 K n]]
      omega
    have hact_le := Nat.le_trans hbounds.1.2 (Nat.mul_le_mul_right ((M.q + 1) * (M.s + 3) + 1) hcap)
    rw [Nat.mul_right_comm _ n ((M.q + 1) * (M.s + 3) + 1)] at hact_le
    dsimp only [T_tight, M_fac, QS1] at hn_gt
    rw [Nat.add_mul] at hn_gt; omega

end Ruliology.CellularAutomata.Rule30ChiralMoveBounds
