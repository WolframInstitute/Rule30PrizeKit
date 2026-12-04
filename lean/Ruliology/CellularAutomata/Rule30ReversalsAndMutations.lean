module

public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# Tape-mutation bounds, reversal-space-time laws, and Bennett reversibility

This module proves zero-mutation tape invariance and the `(M.q + 1) * W` read-only
box bound, the `W * (M.q + 1) * (M.s + 3)` monotone phase speed limit under
arbitrary tape mutations, the universal one-tape reversal-space-time product
inequality, Bennett's zero-lasso reversible orbit theorem, and the `O(bitLen n)`
time cap for two-way zero-mutation runs.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ReversalsAndMutations
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
/-! ### 0. Finite Pigeonhole, Tuple Encodings, & Generalized Configuration Runs `runCfg` -/

def NoDup {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def allFin : (M : Nat) -> List (Fin M)
  | 0 => []
  | M + 1 => ⟨0, Nat.succ_pos M⟩ :: (allFin M).map (fun x => ⟨x.val + 1, by omega⟩)

private theorem allFin_length : forall M : Nat, (allFin M).length = M
  | 0 => rfl
  | M + 1 => by dsimp only [allFin, List.length]; rw [List.length_map, allFin_length M]

private theorem mem_allFin : forall (M : Nat) (x : Fin M), x ∈ allFin M
  | 0, ⟨_, h⟩ => nomatch h
  | M + 1, ⟨0, _⟩ => List.mem_cons_self
  | M + 1, ⟨v + 1, hv⟩ => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_allFin M _, rfl⟩)

private theorem filter_neq_len_lt {α : Type} [DecidableEq α] :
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
        have := filter_neq_len_lt hm; omega

private theorem noDup_subset_len_le {α : Type} [DecidableEq α] :
    forall (xs ys : List α), NoDup xs -> (forall x, x ∈ xs -> x ∈ ys) -> xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, ⟨hnx, hnd⟩, hsub => by
    have hx : x ∈ ys := hsub x List.mem_cons_self
    have hlt := filter_neq_len_lt hx
    have hsub' : forall z, z ∈ xs -> z ∈ ys.filter (fun w => !decide (w = x)) := by
      intro z hz; refine List.mem_filter.mpr ⟨hsub z (List.mem_cons_of_mem x hz), ?_⟩
      simp [show z ≠ x from fun heq => hnx (heq ▸ hz)]
    have ih := noDup_subset_len_le xs (ys.filter (fun w => !decide (w = x))) hnd hsub'
    dsimp only [List.length]; omega

private theorem fin_pigeonhole {M : Nat} (g : Nat -> Fin M) :
    exists a b : Nat, a < b ∧ b ≤ M ∧ g a = g b := by
  refine Classical.byContradiction fun hnone => ?_
  have hnd : forall k : Nat, k ≤ M + 1 -> NoDup ((List.range k).map g) := by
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
      | nil => dsimp only [List.nil_append, NoDup]; exact ⟨(fun h => by nomatch h), trivial⟩
      | cons y ys ihxs =>
        rcases ihm with ⟨hny, hndy⟩; dsimp only [List.cons_append, NoDup]
        refine ⟨?_, ihxs hndy (fun hm' => hnot (List.mem_cons_of_mem y hm'))⟩
        intro hm'; rcases List.mem_append.mp hm' with h1 | h2
        · exact hny h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact hnot List.mem_cons_self
          · nomatch h3
  have hle := noDup_subset_len_le ((List.range (M + 1)).map g) (allFin M)
    (hnd (M + 1) (Nat.le_refl _)) (fun x _ => mem_allFin M x)
  rw [List.length_map, List.length_range, allFin_length] at hle; omega

theorem pairFin_lt {A B : Nat} (x : Fin A) (y : Fin B) : x.val * B + y.val < A * B := by
  have hx : x.val + 1 ≤ A := x.isLt
  have hm := Nat.mul_le_mul_right B hx
  rw [Nat.add_mul, Nat.one_mul] at hm; have hy := y.isLt; omega

def pairFin {A B : Nat} (x : Fin A) (y : Fin B) : Fin (A * B) := ⟨x.val * B + y.val, pairFin_lt x y⟩

private theorem pairFin_inj {A B : Nat} {x1 x2 : Fin A} {y1 y2 : Fin B}
    (heq : pairFin x1 y1 = pairFin x2 y2) : x1 = x2 ∧ y1 = y2 := by
  have hv : x1.val * B + y1.val = x2.val * B + y2.val := congrArg Fin.val heq
  have hy1 := y1.isLt; have hy2 := y2.isLt
  have hx : x1.val = x2.val := by
    refine Classical.byContradiction fun hne => ?_
    by_cases hlt : x1.val < x2.val
    · have hm := Nat.mul_le_mul_right B (by omega : x1.val + 1 ≤ x2.val); rw [Nat.add_mul, Nat.one_mul] at hm; omega
    · have hm := Nat.mul_le_mul_right B (by omega : x2.val + 1 ≤ x1.val); rw [Nat.add_mul, Nat.one_mul] at hm; omega
  rw [hx] at hv; exact ⟨Fin.ext hx, Fin.ext (by omega)⟩

def runCfg {M : Machine} : Nat -> Cfg M -> Bool ⊕ Cfg M
  | 0, c => .inr c
  | t + 1, c => match c.step with
    | .inl b => .inl b
    | .inr c' => runCfg t c'

def activeSteps {M : Machine} : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' => 1 + activeSteps t c'

private theorem runCfg_add {M : Machine} : forall (t k : Nat) (c : Cfg M),
    runCfg (t + k) c = match runCfg t c with | .inl b => .inl b | .inr c' => runCfg k c'
  | 0, k, _ => by rw [Nat.zero_add]; rfl
  | t + 1, k, c => by
    rw [Nat.succ_add]; dsimp only [runCfg]
    cases c.step with
    | inl _ => rfl
    | inr c' => exact runCfg_add t k c'

private theorem run_eq_runCfg (M : Machine) (n : Nat) : forall t : Nat, M.run n t = runCfg t (M.init n)
  | 0 => rfl
  | t + 1 => by
    dsimp only [Machine.run]; rw [run_eq_runCfg M n t, runCfg_add t 1 (M.init n)]
    cases runCfg t (M.init n) with
    | inl _ => rfl
    | inr c => dsimp only [runCfg]; cases c.step <;> rfl

private theorem activeSteps_le : forall {M : Machine} (t : Nat) (c : Cfg M), activeSteps t c ≤ t
  | _, 0, _ => Nat.le_refl 0
  | _, t + 1, c => by
    dsimp only [activeSteps]
    cases c.step with
    | inl _ => dsimp only; omega
    | inr c' => dsimp only; have := activeSteps_le t c'; omega

private theorem runCfg_active_of_lt_activeSteps : forall {M : Machine} (T u : Nat) (c : Cfg M),
    u ≤ activeSteps T c -> exists cu : Cfg M, runCfg u c = .inr cu
  | _, _, 0, c, _ => ⟨c, rfl⟩
  | _, 0, u + 1, _, h => by dsimp only [activeSteps] at h; omega
  | _, t + 1, u + 1, c, h => by
    dsimp only [activeSteps] at h; dsimp only [runCfg]
    cases hs : c.step with
    | inl b => rw [hs] at h; dsimp only at h; omega
    | inr c' => rw [hs] at h; dsimp only at h; exact runCfg_active_of_lt_activeSteps t u c' (by omega)

private theorem runCfg_repeat_forever {M : Machine} {c cr : Cfg M} {a d : Nat}
    (hd : 1 ≤ d) (ha : runCfg a c = .inr cr) (had : runCfg (a + d) c = .inr cr) :
    forall T : Nat, exists cT : Cfg M, runCfg T c = .inr cT := by
  have hstep_d : runCfg d cr = .inr cr := by
    rw [runCfg_add a d c, ha] at had; exact had
  have hmul : forall m : Nat, runCfg (a + m * d) c = .inr cr := by
    intro m; induction m with
    | zero => simpa using ha
    | succ m ihm => rw [Nat.succ_mul, ← Nat.add_assoc, runCfg_add (a + m * d) d c, ihm]; exact hstep_d
  intro T
  have hle : T ≤ a + T * d := by have := Nat.mul_le_mul_left T hd; omega
  have htot := hmul T
  rw [show a + T * d = T + (a + T * d - T) by omega, runCfg_add T _ c] at htot
  cases hr : runCfg T c with
  | inl b => rw [hr] at htot; nomatch htot
  | inr cT => exact ⟨cT, rfl⟩

private theorem step_locality {M : Machine} {c c' : Cfg M} (hs : c.step = .inr c') :
    (c'.head = c.head - 1 ∨ c'.head = c.head ∨ c'.head = c.head + 1) ∧
    (forall i : Int, i ≠ c.head -> c'.tape i = c.tape i) := by
  unfold Cfg.step at hs
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl b => rw [hδ] at hs; nomatch hs
  | inr trip =>
    rcases trip with ⟨p, a, mv⟩; rw [hδ] at hs; injection hs with heq; subst heq
    refine ⟨by cases mv <;> dsimp only [Move.apply] <;> omega, fun i hi => ?_⟩
    dsimp only; rw [ite_eq_right hi]

/-! ### 1. Zero-Mutation Tape Invariance & Tight `(M.q + 1) * W` Read-Only Box Loop Bound -/

def mutationSteps {M : Machine} : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' => (if decide (c'.tape c.head ≠ c.tape c.head) then 1 else 0) + mutationSteps t c'

private theorem zero_mutation_tape_eq : forall {M : Machine} (T t : Nat) (c ct : Cfg M),
    mutationSteps T c = 0 -> t ≤ T -> runCfg t c = .inr ct -> ct.tape = c.tape
  | _, _, 0, _, _, _, _, hr => by injection hr with heq; subst heq; rfl
  | _, 0, t + 1, _, _, _, hle, _ => by omega
  | _, T + 1, t + 1, c, ct, hmut, hle, hr => by
    dsimp only [mutationSteps] at hmut; dsimp only [runCfg] at hr
    cases hs : c.step with
    | inl b => rw [hs] at hr; nomatch hr
    | inr c' =>
      rw [hs] at hmut hr; dsimp only at hmut hr
      have hnot_mut : c'.tape c.head = c.tape c.head := by
        by_cases hne : c'.tape c.head ≠ c.tape c.head
        · simp [hne] at hmut
        · exact Classical.byContradiction fun h2 => hne h2
      have hc'_tape : c'.tape = c.tape := by
        funext i; by_cases hi : i = c.head
        · subst hi; exact hnot_mut
        · exact (step_locality hs).2 i hi
      have ih := zero_mutation_tape_eq T t c' ct (by omega) (by omega) hr
      exact ih.trans hc'_tape

/-- Zero-mutation tape invariance, tight `(M.q + 1) * W` read-only confined-box non-halting
loop bound, and forced positive cell mutation `1 <= mutationSteps T c` whenever a halting run
confined to `[L, L + W)` (`W >= 1`) exceeds `(M.q + 1) * W` active steps. -/
theorem zero_mutation_tape_invariance_and_box_bound {M : Machine} (L : Int) (W : Nat) (hW : 1 ≤ W) :
    (forall (T t : Nat) (c ct : Cfg M),
      mutationSteps T c = 0 -> t ≤ T -> runCfg t c = .inr ct -> ct.tape = c.tape) ∧
    (forall (T : Nat) (c : Cfg M),
      mutationSteps T c = 0 -> (M.q + 1) * W ≤ T ->
      (forall u : Nat, u ≤ (M.q + 1) * W -> exists cu : Cfg M, runCfg u c = .inr cu ∧ L ≤ cu.head ∧ cu.head < L + (W : Int)) ->
      forall K : Nat, exists cK : Cfg M, runCfg K c = .inr cK) ∧
    (forall (T : Nat) (c : Cfg M) (b : Bool),
      runCfg T c = .inl b ->
      (forall u : Nat, forall cu : Cfg M, u < T -> runCfg u c = .inr cu -> L ≤ cu.head ∧ cu.head < L + (W : Int)) ->
      (M.q + 1) * W < activeSteps T c -> 1 ≤ mutationSteps T c) := by
  have hloop : forall (T : Nat) (c : Cfg M),
      mutationSteps T c = 0 -> (M.q + 1) * W ≤ T ->
      (forall u : Nat, u ≤ (M.q + 1) * W -> exists cu : Cfg M, runCfg u c = .inr cu ∧ L ≤ cu.head ∧ cu.head < L + (W : Int)) ->
      forall K : Nat, exists cK : Cfg M, runCfg K c = .inr cK := by
    intro T c hmut hT hbox
    let N := (M.q + 1) * W
    have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos M.q) hW
    let enc : Nat -> Fin N := fun u =>
      match runCfg u c with
      | .inl _ => ⟨0, hN_pos⟩
      | .inr cu =>
        if hbd : L ≤ cu.head ∧ cu.head < L + (W : Int) then
          pairFin cu.state ⟨(cu.head - L).toNat, by omega⟩
        else ⟨0, hN_pos⟩
    obtain ⟨a, b, hab, hbN, heq⟩ := fin_pigeonhole enc
    have haN : a ≤ N := by omega
    obtain ⟨ca, hra, hLa, hRa⟩ := hbox a haN
    obtain ⟨cb, hrb, hLb, hRb⟩ := hbox b hbN
    have henc_a : enc a = pairFin ca.state ⟨(ca.head - L).toNat, by omega⟩ := by
      dsimp only [enc]; rw [hra]; dsimp only; rw [dite_eq_left ⟨hLa, hRa⟩]
    have henc_b : enc b = pairFin cb.state ⟨(cb.head - L).toNat, by omega⟩ := by
      dsimp only [enc]; rw [hrb]; dsimp only; rw [dite_eq_left ⟨hLb, hRb⟩]
    rw [henc_a, henc_b] at heq
    obtain ⟨hst, hpos⟩ := pairFin_inj heq
    have hpos_val : (ca.head - L).toNat = (cb.head - L).toNat := congrArg Fin.val hpos
    have hhd : ca.head = cb.head := by omega
    have htape_a := zero_mutation_tape_eq T a c ca hmut (by omega) hra
    have htape_b := zero_mutation_tape_eq T b c cb hmut (by omega) hrb
    have hcfg_eq : cb = ca := by
      cases ca; cases cb; dsimp only at hst hhd htape_a htape_b
      have ht_eq : _ = _ := htape_b.trans htape_a.symm
      subst hst; subst hhd; subst ht_eq; rfl
    rw [hcfg_eq, show b = a + (b - a) by omega] at hrb
    exact runCfg_repeat_forever (by omega) hra hrb
  refine ⟨zero_mutation_tape_eq, hloop, fun T c b hhalt hbox hact => ?_⟩
  refine Classical.byContradiction fun h0 => ?_
  have hm0 : mutationSteps T c = 0 := by omega
  have hle_T : activeSteps T c ≤ T := activeSteps_le T c
  have hbox' : forall u : Nat, u ≤ (M.q + 1) * W -> exists cu : Cfg M, runCfg u c = .inr cu ∧ L ≤ cu.head ∧ cu.head < L + (W : Int) := by
    intro u hu
    obtain ⟨cu, hru⟩ := runCfg_active_of_lt_activeSteps T u c (by omega)
    exact ⟨cu, hru, hbox u cu (by omega) hru⟩
  obtain ⟨cT, hrT⟩ := hloop T c hm0 (by omega) hbox' T
  rw [hhalt] at hrT; nomatch hrT

/-! ### 2. Monotone Phase Speed Limit Under Arbitrary Tape Mutations -/

def reversalCount {M : Machine} : Bool -> Nat -> Cfg M -> Nat
  | _, 0, _ => 0
  | dir, t + 1, c => match c.step with
    | .inl _ => 0
    | .inr c' =>
      if c'.head = c.head + 1 then (if dir then 0 else 1) + reversalCount true t c'
      else if c'.head = c.head - 1 then (if dir then 1 else 0) + reversalCount false t c'
      else reversalCount dir t c'

private theorem reversalCount_mono {M : Machine} : forall (u v : Nat) (bdir : Bool) (x : Cfg M),
    u ≤ v -> reversalCount bdir u x ≤ reversalCount bdir v x
  | 0, _, _, _, _ => by dsimp only [reversalCount]; omega
  | m + 1, 0, _, _, h => by omega
  | m + 1, v' + 1, bdir, x, huv => by
    dsimp only [reversalCount]
    cases x.step with
    | inl _ => dsimp only; omega
    | inr x' =>
      dsimp only
      by_cases h1 : x'.head = x.head + 1
      · rw [ite_eq_left h1, ite_eq_left h1]; have := reversalCount_mono m v' true x' (by omega); omega
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : x'.head = x.head - 1
        · rw [ite_eq_left h2, ite_eq_left h2]; have := reversalCount_mono m v' false x' (by omega); omega
        · rw [ite_eq_right h2, ite_eq_right h2]; exact reversalCount_mono m v' bdir x' (by omega)

private theorem zero_rev_monotone_step {M : Machine} {dir : Bool} {t : Nat} {c c' : Cfg M}
    (hrev : reversalCount dir (t + 1) c = 0) (hs : c.step = .inr c') :
    reversalCount dir t c' = 0 ∧ (if dir then c.head ≤ c'.head else c'.head ≤ c.head) := by
  dsimp only [reversalCount] at hrev; rw [hs] at hrev; dsimp only at hrev
  obtain ⟨hmv, _⟩ := step_locality hs
  cases dir
  · simp only [Bool.false_eq_true, ↓reduceIte] at hrev ⊢
    by_cases h1 : c'.head = c.head + 1
    · rw [ite_eq_left h1] at hrev; omega
    · rw [ite_eq_right h1] at hrev
      by_cases h2 : c'.head = c.head - 1
      · rw [ite_eq_left h2] at hrev; omega
      · rw [ite_eq_right h2] at hrev; exact ⟨hrev, by omega⟩
  · simp only [↓reduceIte] at hrev ⊢
    by_cases h1 : c'.head = c.head + 1
    · rw [ite_eq_left h1] at hrev; omega
    · rw [ite_eq_right h1] at hrev
      by_cases h2 : c'.head = c.head - 1
      · rw [ite_eq_left h2] at hrev; omega
      · rw [ite_eq_right h2] at hrev; exact ⟨hrev, by omega⟩

private theorem zero_rev_interval_const_head : forall {M : Machine} (dir : Bool) (T a d : Nat) (c ca cb : Cfg M),
    reversalCount dir T c = 0 -> a + d ≤ T ->
    runCfg a c = .inr ca -> runCfg (a + d) c = .inr cb -> ca.head = cb.head ->
    (forall v : Nat, v ≤ d -> exists cv : Cfg M, runCfg v ca = .inr cv ∧ cv.head = ca.head) ∧
    (forall i : Int, i ≠ ca.head -> cb.tape i = ca.tape i) := by
  have hpeel_rev : forall {M : Machine} (dir : Bool) (T a : Nat) (c ca : Cfg M),
      reversalCount dir T c = 0 -> a ≤ T -> runCfg a c = .inr ca -> reversalCount dir (T - a) ca = 0 := by
    intro M dir T a; revert T; induction a with
    | zero => intro T c ca hrev _ hr; injection hr with heq; subst heq; simpa using hrev
    | succ k ih =>
      intro T c ca hrev hle hr
      rcases T with _ | T'
      · omega
      · dsimp only [runCfg] at hr
        cases hs : c.step with
        | inl b => rw [hs] at hr; nomatch hr
        | inr c' =>
          rw [hs] at hr
          have h0 := (zero_rev_monotone_step hrev hs).1
          have := ih T' c' ca h0 (by omega) hr
          rwa [show T' + 1 - (k + 1) = T' - k by omega]
  have hmono_le : forall {M : Machine} (dir : Bool) (k : Nat) (x y : Cfg M),
      reversalCount dir k x = 0 -> runCfg k x = .inr y -> (if dir then x.head ≤ y.head else y.head ≤ x.head) := by
    intro M dir k; induction k with
    | zero => intro x y _ hr; injection hr with heq; subst heq; cases dir <;> simp
    | succ m ih =>
      intro x y hrev hr; dsimp only [runCfg] at hr
      cases hs : x.step with
      | inl b => rw [hs] at hr; nomatch hr
      | inr x' =>
        rw [hs] at hr
        obtain ⟨hr', hm1⟩ := zero_rev_monotone_step hrev hs
        have hm2 := ih x' y hr' hr
        cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hm1 hm2 ⊢ <;> omega
  intro M dir T a d c ca cb hrev had hra hrad hhd_eq
  have hrev_ca : reversalCount dir (T - a) ca = 0 := hpeel_rev dir T a c ca hrev (by omega) hra
  have hrev_d : reversalCount dir d ca = 0 := by
    have hle := reversalCount_mono d (T - a) dir ca (by omega); omega
  have hrd : runCfg d ca = .inr cb := by rw [runCfg_add a d c, hra] at hrad; exact hrad
  have hall_hd : forall v : Nat, v ≤ d -> exists cv : Cfg M, runCfg v ca = .inr cv ∧ cv.head = ca.head := by
    intro v hv
    have hsplit := runCfg_add v (d - v) ca
    rw [show v + (d - v) = d by omega, hrd] at hsplit
    cases hrv : runCfg v ca with
    | inl b => rw [hrv] at hsplit; nomatch hsplit
    | inr cv =>
      rw [hrv] at hsplit; dsimp only at hsplit
      have hrev_v : reversalCount dir v ca = 0 := by have := reversalCount_mono v d dir ca hv; omega
      have hrev_rem : reversalCount dir (d - v) cv = 0 := hpeel_rev dir d v ca cv hrev_d hv hrv
      have hm1 := hmono_le dir v ca cv hrev_v hrv
      have hm2 := hmono_le dir (d - v) cv cb hrev_rem hsplit.symm
      exact ⟨cv, rfl, by cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] at hm1 hm2 <;> omega⟩
  refine ⟨hall_hd, ?_⟩
  have htape_off : forall v : Nat, v ≤ d -> forall cv : Cfg M, runCfg v ca = .inr cv -> forall i : Int, i ≠ ca.head -> cv.tape i = ca.tape i := by
    intro v; induction v with
    | zero => intro _ cv hrv _ _; injection hrv with heq; subst heq; rfl
    | succ m ih =>
      intro hm cv hrv i hi
      have hadd := runCfg_add m 1 ca
      obtain ⟨cm, hrm, hhdm⟩ := hall_hd m (by omega)
      rw [hrm] at hadd; rw [hadd] at hrv; dsimp only [runCfg] at hrv
      cases hs : cm.step with
      | inl b => rw [hs] at hrv; nomatch hrv
      | inr cm' =>
        rw [hs] at hrv; dsimp only [runCfg] at hrv; injection hrv with heq; subst heq
        have hne_cm : i ≠ cm.head := by rw [hhdm]; exact hi
        rw [(step_locality hs).2 i hne_cm, ih (by omega) cm hrm i hi]
  exact htape_off d (Nat.le_refl d) cb hrd

/-- Any halting reversal-free phase (`reversalCount dir T c = 0`, moving monotonically without
direction reversals even with arbitrary unbounded tape overwrites) confined to `[L, L + W)`
(`W >= 1`) executes at most `W * (M.q + 1) * (M.s + 3)` active steps (at `W = 1`, bounding
single-cell stationary dwell by `(M.q + 1) * (M.s + 3)`). -/
theorem monotone_phase_arbitrary_mutation_speed_limit
    {M : Machine} (dir : Bool) (L : Int) (W T : Nat) (hW : 1 ≤ W) (c : Cfg M) (b : Bool)
    (hhalt : runCfg T c = .inl b)
    (hrev : reversalCount dir T c = 0)
    (hbox : forall u : Nat, forall cu : Cfg M, u < T -> runCfg u c = .inr cu -> L ≤ cu.head ∧ cu.head < L + (W : Int)) :
    activeSteps T c ≤ W * (M.q + 1) * (M.s + 3) := by
  refine Classical.byContradiction fun hgt => ?_
  let K := W * ((M.q + 1) * (M.s + 3))
  have hK_eq : W * (M.q + 1) * (M.s + 3) = K := Nat.mul_assoc W (M.q + 1) (M.s + 3)
  have hK_lt_act : K < activeSteps T c := by rw [← hK_eq]; omega
  have hact_le_T : activeSteps T c ≤ T := activeSteps_le T c
  have hK_pos : 0 < K := Nat.mul_pos hW (Nat.mul_pos (Nat.succ_pos M.q) (by omega))
  have hall_in : forall u : Nat, u ≤ K -> exists cu : Cfg M, runCfg u c = .inr cu ∧ L ≤ cu.head ∧ cu.head < L + (W : Int) := by
    intro u hu
    obtain ⟨cu, hru⟩ := runCfg_active_of_lt_activeSteps T u c (by omega)
    exact ⟨cu, hru, hbox u cu (by omega) hru⟩
  let enc3 : Nat -> Fin K := fun u =>
    match runCfg u c with
    | .inl _ => ⟨0, hK_pos⟩
    | .inr cu =>
      if hbd : L ≤ cu.head ∧ cu.head < L + (W : Int) then
        pairFin ⟨(cu.head - L).toNat, by omega⟩ (pairFin cu.state (cu.tape cu.head))
      else ⟨0, hK_pos⟩
  obtain ⟨u1, u2, hu12, hu2K, heq⟩ := fin_pigeonhole enc3
  have hu1K : u1 ≤ K := by omega
  obtain ⟨c1, hr1, hL1, hR1⟩ := hall_in u1 hu1K
  obtain ⟨c2, hr2, hL2, hR2⟩ := hall_in u2 hu2K
  have he1 : enc3 u1 = pairFin ⟨(c1.head - L).toNat, by omega⟩ (pairFin c1.state (c1.tape c1.head)) := by
    dsimp only [enc3]; rw [hr1]; dsimp only; rw [dite_eq_left ⟨hL1, hR1⟩]
  have he2 : enc3 u2 = pairFin ⟨(c2.head - L).toNat, by omega⟩ (pairFin c2.state (c2.tape c2.head)) := by
    dsimp only [enc3]; rw [hr2]; dsimp only; rw [dite_eq_left ⟨hL2, hR2⟩]
  rw [he1, he2] at heq
  obtain ⟨hhd_fin, hpair2⟩ := pairFin_inj heq
  obtain ⟨hst, hsym⟩ := pairFin_inj hpair2
  have hpos_val : (c1.head - L).toNat = (c2.head - L).toNat := congrArg Fin.val hhd_fin
  have hhd : c1.head = c2.head := by omega
  have hr2_add : runCfg (u1 + (u2 - u1)) c = .inr c2 := by rwa [show u1 + (u2 - u1) = u2 by omega]
  obtain ⟨_, htape_off⟩ := zero_rev_interval_const_head dir T u1 (u2 - u1) c c1 c2 hrev (by omega) hr1 hr2_add hhd
  have htape_eq : c2.tape = c1.tape := by
    funext i; by_cases hi : i = c1.head
    · subst hi; rw [← hhd] at hsym; exact hsym.symm
    · exact htape_off i hi
  have hc_eq : c2 = c1 := by
    cases c1; cases c2; dsimp only at hst hhd htape_eq; subst hst; subst hhd; subst htape_eq; rfl
  rw [hc_eq] at hr2_add
  obtain ⟨cT, hrT⟩ := runCfg_repeat_forever (by omega) hr1 hr2_add T
  rw [hhalt] at hrT; nomatch hrT

/-! ### 3. Universal Reversal-Space-Time Inequality & `Problem3` / `Problem3Robust` Lower Bounds -/

private theorem reversal_phase_decomp : forall (R : Nat) {M : Machine} (dir : Bool) (L : Int) (W T : Nat)
    (_hW : 1 ≤ W) (c : Cfg M) (b : Bool),
    runCfg T c = .inl b -> reversalCount dir T c ≤ R ->
    (forall u : Nat, forall cu : Cfg M, u < T -> runCfg u c = .inr cu -> L ≤ cu.head ∧ cu.head < L + (W : Int)) ->
    activeSteps T c ≤ (R + 1) * (W * (M.q + 1) * (M.s + 3))
  | 0, _, dir, L, W, T, hW, c, b, hhalt, hrev, hbox => by
    rw [Nat.zero_add, Nat.one_mul]
    exact monotone_phase_arbitrary_mutation_speed_limit dir L W T hW c b hhalt (by omega) hbox
  | R + 1, M, dir, L, W, T, hW, c, b, hhalt, hrev, hbox => by
    by_cases hrev0 : reversalCount dir T c = 0
    · have h0 := monotone_phase_arbitrary_mutation_speed_limit dir L W T hW c b hhalt hrev0 hbox
      have h1 : 1 * (W * (M.q + 1) * (M.s + 3)) ≤ (R + 1 + 1) * (W * (M.q + 1) * (M.s + 3)) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.one_mul] at h1; exact Nat.le_trans h0 h1
    · have hex_turn : forall (t : Nat) (d : Bool) (x : Cfg M), 1 ≤ reversalCount d t x ->
          exists (u0 : Nat) (cu0 c1 : Cfg M), u0 < t ∧ runCfg u0 x = .inr cu0 ∧ cu0.step = .inr c1 ∧
            reversalCount d u0 x = 0 ∧ reversalCount (!d) (t - (u0 + 1)) c1 + 1 = reversalCount d t x := by
        intro t; induction t with
        | zero => intros _ _ h; dsimp only [reversalCount] at h; omega
        | succ m iht =>
          intro d x hpos
          dsimp only [reversalCount] at hpos
          cases hs : x.step with
          | inl _ => rw [hs] at hpos; dsimp only at hpos; omega
          | inr x' =>
            rw [hs] at hpos; dsimp only at hpos
            by_cases h1 : x'.head = x.head + 1
            · rw [ite_eq_left h1] at hpos
              cases d
              · simp only [Bool.false_eq_true, ↓reduceIte] at hpos
                refine ⟨0, x, x', Nat.succ_pos m, rfl, hs, rfl, ?_⟩
                dsimp only [reversalCount]; rw [hs]; dsimp only; rw [ite_eq_left h1]
                rw [show m + 1 - (0 + 1) = m by omega]; simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; omega
              · simp only [↓reduceIte, Nat.zero_add] at hpos
                obtain ⟨u0, cu0, c1, hu0, hru0, hsc, hr0, hrem⟩ := iht true x' hpos
                refine ⟨u0 + 1, cu0, c1, Nat.succ_lt_succ hu0, ?_, hsc, ?_, ?_⟩
                · dsimp only [runCfg]; rw [hs]; exact hru0
                · dsimp only [reversalCount]; rw [hs]; dsimp only; rw [ite_eq_left h1]; simp only [↓reduceIte, hr0]
                · dsimp only [reversalCount]; rw [hs]; dsimp only; rw [ite_eq_left h1]
                  rw [show m + 1 - (u0 + 1 + 1) = m - (u0 + 1) by omega]; simp only [↓reduceIte, Nat.zero_add]; exact hrem
            · rw [ite_eq_right h1] at hpos
              by_cases h2 : x'.head = x.head - 1
              · rw [ite_eq_left h2] at hpos
                cases d
                · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hpos
                  obtain ⟨u0, cu0, c1, hu0, hru0, hsc, hr0, hrem⟩ := iht false x' hpos
                  refine ⟨u0 + 1, cu0, c1, Nat.succ_lt_succ hu0, ?_, hsc, ?_, ?_⟩
                  · dsimp only [runCfg]; rw [hs]; exact hru0
                  · dsimp only [reversalCount]; rw [hs]; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]; simp only [Bool.false_eq_true, ↓reduceIte, hr0]
                  · dsimp only [reversalCount]; rw [hs]; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]
                    rw [show m + 1 - (u0 + 1 + 1) = m - (u0 + 1) by omega]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hrem
                · simp only [↓reduceIte] at hpos
                  refine ⟨0, x, x', Nat.succ_pos m, rfl, hs, rfl, ?_⟩
                  dsimp only [reversalCount]; rw [hs]; dsimp only; rw [ite_eq_right h1, ite_eq_left h2]
                  rw [show m + 1 - (0 + 1) = m by omega]; simp only [Bool.not_true, ↓reduceIte]; omega
              · rw [ite_eq_right h2] at hpos
                obtain ⟨u0, cu0, c1, hu0, hru0, hsc, hr0, hrem⟩ := iht d x' hpos
                refine ⟨u0 + 1, cu0, c1, Nat.succ_lt_succ hu0, ?_, hsc, ?_, ?_⟩
                · dsimp only [runCfg]; rw [hs]; exact hru0
                · dsimp only [reversalCount]; rw [hs]; dsimp only; rw [ite_eq_right h1, ite_eq_right h2]; exact hr0
                · dsimp only [reversalCount]; rw [hs]; dsimp only; rw [ite_eq_right h1, ite_eq_right h2]
                  rw [show m + 1 - (u0 + 1 + 1) = m - (u0 + 1) by omega]; exact hrem
      obtain ⟨u0, cu0, c1, hu0T, hru0, hsc1, hrev_u0, hrev_rem⟩ := hex_turn T dir c (by omega)
      have hu0_le : u0 + 1 ≤ W * (M.q + 1) * (M.s + 3) := by
        refine Classical.byContradiction fun hgt => ?_
        let K := W * ((M.q + 1) * (M.s + 3))
        have hK_le : K ≤ u0 := by have : W * (M.q + 1) * (M.s + 3) = K := Nat.mul_assoc _ _ _; omega
        have hK_pos : 0 < K := Nat.mul_pos hW (Nat.mul_pos (Nat.succ_pos M.q) (by omega))
        have hall_in : forall u : Nat, u ≤ K -> exists cu : Cfg M, runCfg u c = .inr cu ∧ L ≤ cu.head ∧ cu.head < L + (W : Int) := by
          intro u hu
          have hsp := runCfg_add u (u0 - u) c
          rw [show u + (u0 - u) = u0 by omega, hru0] at hsp
          cases hru : runCfg u c with
          | inl b' => rw [hru] at hsp; nomatch hsp
          | inr cu => exact ⟨cu, rfl, hbox u cu (by omega) hru⟩
        let enc3 : Nat -> Fin K := fun u =>
          match runCfg u c with
          | .inl _ => ⟨0, hK_pos⟩
          | .inr cu =>
            if hbd : L ≤ cu.head ∧ cu.head < L + (W : Int) then
              pairFin ⟨(cu.head - L).toNat, by omega⟩ (pairFin cu.state (cu.tape cu.head))
            else ⟨0, hK_pos⟩
        obtain ⟨a1, a2, ha12, ha2K, heq⟩ := fin_pigeonhole enc3
        have ha1K : a1 ≤ K := by omega
        obtain ⟨ca1, hra1, hLa1, hRa1⟩ := hall_in a1 ha1K
        obtain ⟨ca2, hra2, hLa2, hRa2⟩ := hall_in a2 ha2K
        have he1 : enc3 a1 = pairFin ⟨(ca1.head - L).toNat, by omega⟩ (pairFin ca1.state (ca1.tape ca1.head)) := by
          dsimp only [enc3]; rw [hra1]; dsimp only; rw [dite_eq_left ⟨hLa1, hRa1⟩]
        have he2 : enc3 a2 = pairFin ⟨(ca2.head - L).toNat, by omega⟩ (pairFin ca2.state (ca2.tape ca2.head)) := by
          dsimp only [enc3]; rw [hra2]; dsimp only; rw [dite_eq_left ⟨hLa2, hRa2⟩]
        rw [he1, he2] at heq
        obtain ⟨hhd_fin, hp2⟩ := pairFin_inj heq
        obtain ⟨hst, hsym⟩ := pairFin_inj hp2
        have hpos_val : (ca1.head - L).toNat = (ca2.head - L).toNat := congrArg Fin.val hhd_fin
        have hhd : ca1.head = ca2.head := by omega
        have hra2_add : runCfg (a1 + (a2 - a1)) c = .inr ca2 := by rwa [show a1 + (a2 - a1) = a2 by omega]
        obtain ⟨_, htape_off⟩ := zero_rev_interval_const_head dir u0 a1 (a2 - a1) c ca1 ca2 hrev_u0 (by omega) hra1 hra2_add hhd
        have htape_eq : ca2.tape = ca1.tape := by
          funext i; by_cases hi : i = ca1.head
          · subst hi; rw [← hhd] at hsym; exact hsym.symm
          · exact htape_off i hi
        have hcfg_eq : ca2 = ca1 := by
          cases ca1; cases ca2; dsimp only at hst hhd htape_eq; subst hst; subst hhd; subst htape_eq; rfl
        rw [hcfg_eq] at hra2_add
        obtain ⟨cT, hrT⟩ := runCfg_repeat_forever (by omega) hra1 hra2_add T
        rw [hhalt] at hrT; nomatch hrT
      have hr_u0_1 : runCfg (u0 + 1) c = .inr c1 := by rw [runCfg_add u0 1 c, hru0]; dsimp only [runCfg]; rw [hsc1]
      have hhalt_c1 : runCfg (T - (u0 + 1)) c1 = .inl b := by
        have hsp := runCfg_add (u0 + 1) (T - (u0 + 1)) c
        rw [show (u0 + 1) + (T - (u0 + 1)) = T by omega, hhalt, hr_u0_1] at hsp; exact hsp.symm
      have hact_split : forall (k r : Nat) (x y : Cfg M), runCfg k x = .inr y -> activeSteps (k + r) x = k + activeSteps r y := by
        intro k; induction k with
        | zero => intro r x y hr; injection hr with heq; subst heq; simp
        | succ m ihm =>
          intro r x y hr; rw [Nat.succ_add]; dsimp only [runCfg] at hr; dsimp only [activeSteps]
          cases hs : x.step with
          | inl _ => rw [hs] at hr; nomatch hr
          | inr x' => rw [hs] at hr; dsimp only at hr ⊢; rw [ihm r x' y hr]; omega
      have htot_act : activeSteps T c = (u0 + 1) + activeSteps (T - (u0 + 1)) c1 := by
        have hs := hact_split (u0 + 1) (T - (u0 + 1)) c c1 hr_u0_1
        rwa [show (u0 + 1) + (T - (u0 + 1)) = T by omega] at hs
      have hbox_c1 : forall v : Nat, forall cv : Cfg M, v < T - (u0 + 1) -> runCfg v c1 = .inr cv -> L ≤ cv.head ∧ cv.head < L + (W : Int) := by
        intro v cv hv hrv
        have htot_v : runCfg (u0 + 1 + v) c = .inr cv := by rw [runCfg_add (u0 + 1) v c, hr_u0_1]; exact hrv
        exact hbox (u0 + 1 + v) cv (by omega) htot_v
      have ih_rem := reversal_phase_decomp R (!dir) L W (T - (u0 + 1)) hW c1 b hhalt_c1 (by omega) hbox_c1
      rw [htot_act, show (R + 1 + 1) * (W * (M.q + 1) * (M.s + 3)) = (W * (M.q + 1) * (M.s + 3)) + (R + 1) * (W * (M.q + 1) * (M.s + 3)) by rw [Nat.add_comm (R + 1) 1, Nat.add_mul, Nat.one_mul]]
      omega

private theorem runCfg_exact_active_halts : forall {M : Machine} (T : Nat) (c : Cfg M) (b : Bool),
    runCfg T c = .inl b -> runCfg (activeSteps T c + 1) c = .inl b
  | _, 0, _, _, hr => nomatch hr
  | _, t + 1, c, b, hr => by
    dsimp only [runCfg] at hr; dsimp only [activeSteps]
    cases hs : c.step with
    | inl b' => rw [hs] at hr; dsimp only; dsimp only [runCfg]; rw [hs]; exact hr
    | inr c' =>
      rw [hs] at hr; dsimp only
      rw [show 1 + activeSteps t c' + 1 = (activeSteps t c' + 1) + 1 by omega]
      dsimp only [runCfg]; rw [hs]; exact runCfg_exact_active_halts t c' b hr

/-- Universal one-tape reversal-space-time product inequality `activeSteps T c <= (reversals + 1) * W * (M.q + 1) * (M.s + 3)`
for every halting run confined to `[L, L + W)`, together with superlinear `(reversals + 1) * space`
exceedance under `Problem3` and polynomial-power exceedance under `Problem3Robust`. -/
theorem reversal_space_time_product_and_problem3_bounds :
    (forall {M : Machine} (dir : Bool) (L : Int) (W T : Nat), 1 ≤ W -> forall (c : Cfg M) (b : Bool),
      runCfg T c = .inl b ->
      (forall u : Nat, forall cu : Cfg M, u < T -> runCfg u c = .inr cu -> L ≤ cu.head ∧ cu.head < L + (W : Int)) ->
      activeSteps T c ≤ (reversalCount dir T c + 1) * (W * (M.q + 1) * (M.s + 3))) ∧
    (Problem3 -> forall (M : Machine) (T W : Nat -> Nat) (L : Nat -> Int),
      Computes M center T -> (forall n, 1 ≤ W n) ->
      (forall n u cu, u < T n -> runCfg u (M.init n) = .inr cu -> L n ≤ cu.head ∧ cu.head < L n + (W n : Int)) ->
      forall C : Nat, exists n : Nat, C * (n + 1) < (reversalCount true (T n) (M.init n) + 1) * (W n * (M.q + 1) * (M.s + 3))) ∧
    (Problem3Robust -> forall (M : Machine) (T W : Nat -> Nat) (L : Nat -> Int),
      Computes M center T -> (forall n, 1 ≤ W n) ->
      (forall n u cu, u < T n -> runCfg u (M.init n) = .inr cu -> L n ≤ cu.head ∧ cu.head < L n + (W n : Int)) ->
      exists k : Nat, 1 ≤ k ∧ forall N : Nat, exists n : Nat, N ≤ n ∧
        n < ((reversalCount true (T n) (M.init n) + 1) * (W n * (M.q + 1) * (M.s + 3))) ^ k) := by
  have hprod : forall {M : Machine} (dir : Bool) (L : Int) (W T : Nat), 1 ≤ W -> forall (c : Cfg M) (b : Bool),
      runCfg T c = .inl b ->
      (forall u : Nat, forall cu : Cfg M, u < T -> runCfg u c = .inr cu -> L ≤ cu.head ∧ cu.head < L + (W : Int)) ->
      activeSteps T c ≤ (reversalCount dir T c + 1) * (W * (M.q + 1) * (M.s + 3)) :=
    fun dir L W T hW c b hhalt hbox => reversal_phase_decomp (reversalCount dir T c) dir L W T hW c b hhalt (Nat.le_refl _) hbox
  refine ⟨hprod, fun hP3 M T W L hM hW hbox C => ?_, fun hP3R M T W L hM hW hbox => ?_⟩
  · refine Classical.byContradiction fun hnone => ?_
    let T_act : Nat -> Nat := fun n => activeSteps (T n) (M.init n) + 1
    have hcomp_act : Computes M center T_act := fun n => by
      rw [run_eq_runCfg]; exact runCfg_exact_active_halts (T n) (M.init n) (center n) (by rw [← run_eq_runCfg]; exact hM n)
    refine hP3 ⟨M, C + 1, hcomp_act.mono (fun n => ?_)⟩
    have hle_prod := hprod true (L n) (W n) (T n) (hW n) (M.init n) (center n) (by rw [← run_eq_runCfg]; exact hM n) (hbox n)
    have hnot_gt : ¬ (C * (n + 1) < (reversalCount true (T n) (M.init n) + 1) * (W n * (M.q + 1) * (M.s + 3))) := fun h => hnone ⟨n, h⟩
    rw [Nat.add_mul, Nat.one_mul]; dsimp only [T_act]; omega
  · refine Classical.byContradiction fun hnone => ?_
    let B : Nat -> Nat := fun n => (reversalCount true (T n) (M.init n) + 1) * (W n * (M.q + 1) * (M.s + 3))
    let B1 : Nat -> Nat := fun n => B n + 1
    have hB_ge2 : forall n : Nat, 2 ≤ B n := fun n => by
      have hw1 : 1 * 1 * 3 ≤ W n * (M.q + 1) * (M.s + 3) := Nat.mul_le_mul (Nat.mul_le_mul (hW n) (by omega)) (by omega)
      have hr1 : 1 * (W n * (M.q + 1) * (M.s + 3)) ≤ B n := Nat.mul_le_mul_right _ (by omega)
      omega
    have hcomp_B1 : Computes M center B1 := fun n => by
      have hact : M.run n (activeSteps (T n) (M.init n) + 1) = .inl (center n) := by
        rw [run_eq_runCfg]; exact runCfg_exact_active_halts (T n) (M.init n) (center n) (by rw [← run_eq_runCfg]; exact hM n)
      have hle_B : activeSteps (T n) (M.init n) + 1 ≤ B1 n := by
        have hp := hprod true (L n) (W n) (T n) (hW n) (M.init n) (center n) (by rw [← run_eq_runCfg]; exact hM n) (hbox n)
        dsimp only [B1, B]; omega
      have := Machine.run_add hact (B1 n - (activeSteps (T n) (M.init n) + 1))
      rwa [Nat.add_sub_cancel' hle_B] at this
    refine hP3R ⟨M, B1, hcomp_B1, fun k => ?_⟩
    rcases k with _ | k'
    · exact ⟨1, fun n hn => by simpa using hn⟩
    · have hall_le : exists N : Nat, forall n : Nat, N ≤ n -> (B n) ^ (2 * (k' + 1)) ≤ n := by
        refine Classical.byContradiction fun hN => hnone ⟨2 * (k' + 1), by omega, fun N => Classical.byContradiction fun hn => hN ⟨N, fun n hge => ?_⟩⟩
        have hng : ¬ (n < (B n) ^ (2 * (k' + 1))) := fun hlt => hn ⟨n, hge, hlt⟩
        omega
      obtain ⟨N0, hN0⟩ := hall_le
      refine ⟨N0, fun n hn => ?_⟩
      have hsq : B1 n ≤ (B n) ^ 2 := by
        have hb2 := hB_ge2 n; rw [Nat.pow_two]; dsimp only [B1]
        have hm := Nat.mul_le_mul_left 2 hb2
        have hm2 := Nat.mul_le_mul_right (B n) hb2; omega
      have hp1 : (B1 n) ^ (k' + 1) ≤ ((B n) ^ 2) ^ (k' + 1) := Nat.pow_le_pow_left hsq (k' + 1)
      rw [← Nat.pow_mul] at hp1
      exact Nat.le_trans hp1 (hN0 n hn)

/-! ### 4. Bennett Step-Reversible Machines: Zero-Lasso Orbits & Finite-Box Termination -/

def IsReversible (M : Machine) : Prop :=
  forall (c1 c2 c' : Cfg M), c1.step = .inr c' -> c2.step = .inr c' -> c1 = c2

def IsSourceCfg {M : Machine} (c0 : Cfg M) : Prop :=
  forall c : Cfg M, c.step ≠ .inr c0

private theorem runCfg_inj_of_reversible {M : Machine} (hrev : IsReversible M) :
    forall (s : Nat) {c1 c2 cs : Cfg M}, runCfg s c1 = .inr cs -> runCfg s c2 = .inr cs -> c1 = c2
  | 0, _, _, _, h1, h2 => by rw [← h2] at h1; injection h1
  | s + 1, c1, c2, cs, h1, h2 => by
    dsimp only [runCfg] at h1 h2
    cases hs1 : c1.step with
    | inl _ => rw [hs1] at h1; nomatch h1
    | inr c1' =>
      cases hs2 : c2.step with
      | inl _ => rw [hs2] at h2; nomatch h2
      | inr c2' =>
        rw [hs1] at h1; rw [hs2] at h2
        have heq' := runCfg_inj_of_reversible hrev s h1 h2
        rw [heq'] at hs1; exact hrev c1 c2 c2' hs1 hs2

/-- Bennett reversible orbit theorem: step-injective machines satisfy backward trajectory
cancellation, zero-lasso pure cycles (`runCfg (s + p) c0 = .inr cs -> runCfg p c0 = .inr c0`),
strict orbit aperiodicity from source configurations (`IsSourceCfg c0`), and guaranteed
finite-box halting or exit within `(M.q + 1) * W` steps for read-only source runs. -/
theorem reversible_machine_lasso_free_and_box_termination {M : Machine} (hrev : IsReversible M) :
    (forall (s : Nat) (c1 c2 cs : Cfg M), runCfg s c1 = .inr cs -> runCfg s c2 = .inr cs -> c1 = c2) ∧
    (forall (s p : Nat) (c0 cs : Cfg M), runCfg s c0 = .inr cs -> runCfg (s + p) c0 = .inr cs -> runCfg p c0 = .inr c0) ∧
    (forall (c0 : Cfg M), IsSourceCfg c0 -> forall (s p : Nat) (cs : Cfg M), 1 ≤ p -> runCfg s c0 = .inr cs -> runCfg (s + p) c0 ≠ .inr cs) ∧
    (forall (c0 : Cfg M) (L : Int) (W : Nat), IsSourceCfg c0 -> 1 ≤ W -> mutationSteps ((M.q + 1) * W) c0 = 0 ->
      exists u : Nat, u ≤ (M.q + 1) * W ∧
        ((exists b : Bool, runCfg u c0 = .inl b) ∨ (exists cu : Cfg M, runCfg u c0 = .inr cu ∧ (cu.head < L ∨ L + (W : Int) ≤ cu.head)))) := by
  have hpure : forall (s p : Nat) (c0 cs : Cfg M), runCfg s c0 = .inr cs -> runCfg (s + p) c0 = .inr cs -> runCfg p c0 = .inr c0 := by
    intro s p c0 cs hs hsp
    rw [Nat.add_comm s p, runCfg_add p s c0] at hsp
    cases hrp : runCfg p c0 with
    | inl b => rw [hrp] at hsp; nomatch hsp
    | inr cp => rw [hrp] at hsp; rw [runCfg_inj_of_reversible hrev s hsp hs]
  have haper : forall (c0 : Cfg M), IsSourceCfg c0 -> forall (s p : Nat) (cs : Cfg M), 1 ≤ p -> runCfg s c0 = .inr cs -> runCfg (s + p) c0 ≠ .inr cs := by
    intro c0 hsrc s p cs hp1 hs hsp
    have hp0 := hpure s p c0 cs hs hsp
    rw [show p = (p - 1) + 1 by omega, runCfg_add (p - 1) 1 c0] at hp0
    cases hr_prev : runCfg (p - 1) c0 with
    | inl b => rw [hr_prev] at hp0; nomatch hp0
    | inr c_prev =>
      rw [hr_prev] at hp0; dsimp only [runCfg] at hp0
      cases hs_prev : c_prev.step with
      | inl b => rw [hs_prev] at hp0; nomatch hp0
      | inr c_next => rw [hs_prev] at hp0; dsimp only at hp0; injection hp0 with heq; subst heq; exact hsrc c_prev hs_prev
  refine ⟨fun s c1 c2 cs => runCfg_inj_of_reversible hrev s, hpure, haper, fun c0 L W hsrc hW hmut => ?_⟩
  refine Classical.byContradiction fun hnone => ?_
  let N := (M.q + 1) * W
  have hall_in : forall u : Nat, u ≤ N -> exists cu : Cfg M, runCfg u c0 = .inr cu ∧ L ≤ cu.head ∧ cu.head < L + (W : Int) := by
    intro u hu
    cases hru : runCfg u c0 with
    | inl b => exact False.elim (hnone ⟨u, hu, Or.inl ⟨b, hru⟩⟩)
    | inr cu =>
      refine ⟨cu, rfl, ?_⟩
      by_cases hbd : L ≤ cu.head ∧ cu.head < L + (W : Int)
      · exact hbd
      · exact False.elim (hnone ⟨u, hu, Or.inr ⟨cu, hru, by omega⟩⟩)
  have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos M.q) hW
  let enc : Nat -> Fin N := fun u =>
    match runCfg u c0 with
    | .inl _ => ⟨0, hN_pos⟩
    | .inr cu =>
      if hbd : L ≤ cu.head ∧ cu.head < L + (W : Int) then
        pairFin cu.state ⟨(cu.head - L).toNat, by omega⟩
      else ⟨0, hN_pos⟩
  obtain ⟨a, b, hab, hbN, heq⟩ := fin_pigeonhole enc
  have haN : a ≤ N := by omega
  obtain ⟨ca, hra, hLa, hRa⟩ := hall_in a haN
  obtain ⟨cb, hrb, hLb, hRb⟩ := hall_in b hbN
  have hea : enc a = pairFin ca.state ⟨(ca.head - L).toNat, by omega⟩ := by
    dsimp only [enc]; rw [hra]; dsimp only; rw [dite_eq_left ⟨hLa, hRa⟩]
  have heb : enc b = pairFin cb.state ⟨(cb.head - L).toNat, by omega⟩ := by
    dsimp only [enc]; rw [hrb]; dsimp only; rw [dite_eq_left ⟨hLb, hRb⟩]
  rw [hea, heb] at heq
  obtain ⟨hst, hpos⟩ := pairFin_inj heq
  have hpos_v : (ca.head - L).toNat = (cb.head - L).toNat := congrArg Fin.val hpos
  have hhd : ca.head = cb.head := by omega
  have hta := zero_mutation_tape_eq N a c0 ca hmut haN hra
  have htb := zero_mutation_tape_eq N b c0 cb hmut hbN hrb
  have hcfg_eq : cb = ca := by
    cases ca; cases cb; dsimp only at hst hhd hta htb
    have ht_eq : _ = _ := htb.trans hta.symm
    subst hst; subst hhd; subst ht_eq; rfl
  rw [hcfg_eq, show b = a + (b - a) by omega] at hrb
  exact haper c0 hsrc a (b - a) ca (by omega) hra hrb

/-! ### 5. Logarithmic `O(bitLen n)` Time Cap for All Two-Way Zero-Mutation Runs & `Problem3Robust` Mutations -/

def bitLen (n : Nat) : Nat :=
  if h : n = 0 then 0 else 1 + bitLen (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem lt_two_pow_bitLen : forall n : Nat, n < 2 ^ bitLen n
  | 0 => by rw [bitLen]; decide
  | n + 1 => by
    rw [bitLen]; simp only [Nat.succ_ne_zero, ↓reduceDIte]
    have ih := lt_two_pow_bitLen ((n + 1) / 2)
    rw [Nat.add_comm 1 _, Nat.pow_succ]; have := Nat.div_add_mod (n + 1) 2; omega

private theorem two_pow_bitLen_pred_le : forall n : Nat, 1 ≤ n -> 2 ^ (bitLen n - 1) ≤ n
  | 0, h => by omega
  | 1, _ => by rw [bitLen]; simp [bitLen]
  | n + 2, _ => by
    rw [bitLen]; simp only [show n + 2 ≠ 0 by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    have ih := two_pow_bitLen_pred_le ((n + 2) / 2) (by omega)
    have hpos : 1 ≤ bitLen ((n + 2) / 2) := by
      rw [bitLen]; simp only [show (n + 2) / 2 ≠ 0 by omega, ↓reduceDIte]; omega
    have hm := Nat.mul_le_mul_left 2 ih
    have hp : 2 * 2 ^ (bitLen ((n + 2) / 2) - 1) = 2 ^ bitLen ((n + 2) / 2) := by
      conv => rhs; rw [show bitLen ((n + 2) / 2) = (bitLen ((n + 2) / 2) - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hp] at hm; have := Nat.div_add_mod (n + 2) 2; omega

private theorem init_tape_blank_outside (M : Machine) (n : Nat) (i : Int)
    (hout : i < 0 ∨ (bitLen n : Int) ≤ i) : (M.init n).tape i = ⟨0, by omega⟩ := by
  dsimp only [Machine.init]
  have hnot : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := by
    rintro ⟨_, hpow⟩
    rcases hout with hlt | hge
    · omega
    · have hlen : bitLen n ≤ i.toNat := by omega
      have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlen
      have hlt_n := lt_two_pow_bitLen n; omega
  rw [ite_eq_right hnot]

private theorem zero_mut_blank_ray_shift {M : Machine} {n : Nat} :
    forall (d : Nat) (c1 c2 y1 : Cfg M) (Δ : Int),
      runCfg d c1 = .inr c2 -> mutationSteps d c1 = 0 ->
      c1.tape = (M.init n).tape -> y1.tape = (M.init n).tape ->
      y1.state = c1.state -> y1.head = c1.head + Δ ->
      (forall v : Nat, forall cv : Cfg M, v < d -> runCfg v c1 = .inr cv ->
        ((bitLen n : Int) ≤ cv.head ∧ 0 ≤ Δ) ∨ (cv.head < 0 ∧ Δ ≤ 0)) ->
      exists y2 : Cfg M, runCfg d y1 = .inr y2 ∧ y2.tape = (M.init n).tape ∧ y2.state = c2.state ∧ y2.head = c2.head + Δ
  | 0, c1, c2, y1, Δ, hr, _, _, hy_tp, hy_st, hy_hd, _ => by
    injection hr with heq; subst heq; exact ⟨y1, rfl, hy_tp, hy_st, hy_hd⟩
  | d + 1, c1, c2, y1, Δ, hr, hmut, hc_tp, hy_tp, hy_st, hy_hd, hray => by
    dsimp only [runCfg] at hr; dsimp only [mutationSteps] at hmut
    cases hs1 : c1.step with
    | inl b => rw [hs1] at hr; nomatch hr
    | inr c1' =>
      have hs1_orig : c1.step = .inr c1' := hs1
      rw [hs1] at hr hmut; dsimp only at hr hmut
      have hr0 := hray 0 c1 (Nat.succ_pos d) rfl
      have hc_blank : c1.tape c1.head = ⟨0, by omega⟩ := by
        rw [hc_tp]; refine init_tape_blank_outside M n c1.head ?_; rcases hr0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have hy_blank : y1.tape y1.head = ⟨0, by omega⟩ := by
        rw [hy_tp]; refine init_tape_blank_outside M n y1.head ?_; rw [hy_hd]; rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hnot_mut : c1'.tape c1.head = c1.tape c1.head := by
        by_cases hne : c1'.tape c1.head ≠ c1.tape c1.head
        · simp [hne] at hmut
        · exact Classical.byContradiction fun h2 => hne h2
      unfold Cfg.step at hs1
      rw [hc_blank] at hs1 hnot_mut
      cases hδ : M.δ c1.state ⟨0, by omega⟩ with
      | inl b => rw [hδ] at hs1; nomatch hs1
      | inr trip =>
        rcases trip with ⟨p, a_sym, mv⟩
        rw [hδ] at hs1; injection hs1 with hc1'_eq
        have ha0 : a_sym = ⟨0, by omega⟩ := by rw [← hc1'_eq] at hnot_mut; dsimp only at hnot_mut; rwa [ite_eq_left rfl] at hnot_mut
        subst ha0
        have hs_y1 : y1.step = .inr ⟨p, mv.apply y1.head, y1.tape⟩ := by
          unfold Cfg.step; rw [hy_st, hy_blank, hδ]; dsimp only
          have htp_eq : (fun i => if i = y1.head then (⟨0, by omega⟩ : Fin (M.s + 3)) else y1.tape i) = y1.tape := by
            funext i; by_cases hi : i = y1.head
            · subst hi; rw [ite_eq_left rfl, hy_blank]
            · rw [ite_eq_right hi]
          rw [htp_eq]
        have hc1'_tp : c1'.tape = (M.init n).tape := by
          rw [← hc1'_eq]; dsimp only; funext i; by_cases hi : i = c1.head
          · subst hi; rw [ite_eq_left rfl, ← hc_tp, hc_blank]
          · rw [ite_eq_right hi, hc_tp]
        have hmv_shift : mv.apply y1.head = c1'.head + Δ := by
          rw [← hc1'_eq, hy_hd]; dsimp only; cases mv <;> dsimp only [Move.apply] <;> omega
        have hc1'_st : p = c1'.state := by rw [← hc1'_eq]
        dsimp only [runCfg]; rw [hs_y1]
        refine zero_mut_blank_ray_shift d c1' c2 ⟨p, mv.apply y1.head, y1.tape⟩ Δ hr (by omega) hc1'_tp hy_tp hc1'_st hmv_shift (fun v cv hv hrv => ?_)
        exact hray (v + 1) cv (Nat.succ_lt_succ hv) (by dsimp only [runCfg]; rw [hs1_orig]; exact hrv)

private theorem poly_bitLen_le_self (A D k : Nat) :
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
          have h2u : 2 * u + 7 ≤ (u + 2) * (u + 2) := by rw [Nat.add_mul, Nat.mul_add]; omega
          have hexp : (u + 1 + 2) * (u + 1 + 2) = (u + 2) * (u + 2) + (2 * u + 5) := by
            rw [show u + 1 + 2 = (u + 2) + 1 by omega, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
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
    have hm_ge : M_exp ≤ bitLen n - 1 := by
      have hlt := lt_two_pow_bitLen n
      have hgt : M_exp + 1 < bitLen n := by
        refine Classical.byContradiction fun hle => ?_
        have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : bitLen n ≤ M_exp + 1); omega
      omega
    let u := bitLen n - 1
    have hu_n : 2 ^ u ≤ n := two_pow_bitLen_pred_le n hn1
    have hbl_eq : bitLen n = u + 1 := by dsimp only [u]; omega
    let v := u / K1
    have hv_ge : 6 + C * (K1 + 2) ≤ v := by
      have h1 : K1 * (6 + C * (K1 + 2)) ≤ u := hm_ge
      have hdiv := Nat.div_add_mod u K1
      have hmod := Nat.mod_lt u hK1_pos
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
      have h4 := Nat.mul_le_mul_left C h3
      rw [← Nat.mul_assoc] at h4
      have h5 := Nat.mul_le_mul_right (v + 2) (by omega : C * (K1 + 2) ≤ v + 2)
      exact Nat.le_trans h4 h5
    have hbase : A * bitLen n + D ≤ 2 ^ v := by rw [hbl_eq]; exact Nat.le_trans hlin1 (Nat.le_trans hlin2 hsq)
    have hpow1 : (A * bitLen n + D) ^ K1 ≤ (2 ^ v) ^ K1 := Nat.pow_le_pow_left hbase K1
    have hpow2 : (2 ^ v) ^ K1 = 2 ^ (v * K1) := (Nat.pow_mul 2 v K1).symm
    have hvk_le : v * K1 ≤ u := by have := Nat.div_add_mod u K1; rw [Nat.mul_comm]; dsimp only [v]; omega
    have hpow3 : 2 ^ (v * K1) ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) hvk_le
    exact Nat.le_trans hpow1 (by rw [hpow2]; exact Nat.le_trans hpow3 hu_n)

/-- Every halting zero-mutation two-way run on input `n` (even with arbitrary unbounded head
reversals!) stays inside `[-(M.q + 2), bitLen n + M.q + 2)` and halts in at most
`(M.q + 1) * (bitLen n + 2 * M.q + 4)` active steps (`O(log n)` time); hence under
`Problem3Robust` (and `Problem3`), every machine computing `center` must physically mutate
tape cells (`1 <= mutationSteps (T n) (M.init n)`) on infinitely many inputs `n`. -/
theorem zero_mutation_logarithmic_time_and_problem3_mutations :
    (forall (M : Machine) (n T : Nat) (b : Bool),
      M.run n T = .inl b -> mutationSteps T (M.init n) = 0 ->
      (forall u : Nat, forall cu : Cfg M, u < T -> runCfg u (M.init n) = .inr cu ->
        -((M.q + 2 : Nat) : Int) ≤ cu.head ∧ cu.head < ((bitLen n + M.q + 2 : Nat) : Int)) ∧
      activeSteps T (M.init n) ≤ (M.q + 1) * (bitLen n + 2 * M.q + 4)) ∧
    (Problem3Robust -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall N : Nat, exists n : Nat, N ≤ n ∧ 1 ≤ mutationSteps (T n) (M.init n)) ∧
    (Problem3 -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall N : Nat, exists n : Nat, N ≤ n ∧ 1 ≤ mutationSteps (T n) (M.init n)) := by
  have hbox_and_time : forall (M : Machine) (n T : Nat) (b : Bool),
      M.run n T = .inl b -> mutationSteps T (M.init n) = 0 ->
      (forall u : Nat, forall cu : Cfg M, u < T -> runCfg u (M.init n) = .inr cu ->
        -((M.q + 2 : Nat) : Int) ≤ cu.head ∧ cu.head < ((bitLen n + M.q + 2 : Nat) : Int)) ∧
      activeSteps T (M.init n) ≤ (M.q + 1) * (bitLen n + 2 * M.q + 4) := by
    intro M n T b hrun hmut
    have hhalt : runCfg T (M.init n) = .inl b := by rwa [← run_eq_runCfg]
    have hlast_le : forall (U : Nat) (P : Nat -> Bool), P 0 = true -> P U = false ->
        exists m : Nat, m < U ∧ P m = true ∧ forall v : Nat, m < v -> v ≤ U -> P v = false := by
      intro U; induction U with
      | zero => intro P h0 hU; rw [h0] at hU; nomatch hU
      | succ w ihU =>
        intro P h0 hU
        cases hPw : P w
        · obtain ⟨m, hmw, hPm, hafter⟩ := ihU P h0 hPw
          refine ⟨m, by omega, hPm, fun v hv1 hv2 => ?_⟩
          by_cases hvw : v ≤ w
          · exact hafter v hv1 hvw
          · have hv_eq : v = w + 1 := by omega
            rw [hv_eq]; exact hU
        · refine ⟨w, Nat.lt_succ_self w, hPw, fun v hv1 hv2 => ?_⟩
          have hv_eq : v = w + 1 := by omega
          rw [hv_eq]; exact hU
    have hpeel_mut : forall (u : Nat) (cu : Cfg M), u ≤ T -> runCfg u (M.init n) = .inr cu -> mutationSteps (T - u) cu = 0 := by
      intro u; induction u with
      | zero => intro cu _ hr; injection hr with heq; subst heq; simpa using hmut
      | succ m ihm =>
        intro cu hu hr
        have hsp := runCfg_add m 1 (M.init n)
        cases hrm : runCfg m (M.init n) with
        | inl _ => rw [hrm] at hsp; rw [hsp] at hr; nomatch hr
        | inr cm =>
          rw [hrm] at hsp; rw [hsp] at hr; dsimp only [runCfg] at hr
          have hm_mut := ihm cm (by omega) hrm
          rcases hsub : T - m with _ | rem
          · omega
          · rw [hsub] at hm_mut; dsimp only [mutationSteps] at hm_mut
            cases hs : cm.step with
            | inl _ => rw [hs] at hr; nomatch hr
            | inr cm' =>
              rw [hs] at hr hm_mut; dsimp only [runCfg] at hr hm_mut; injection hr with heq; subst heq
              have heq_rem : T - (m + 1) = rem := by omega
              rw [heq_rem]; omega
    have hmono_mut : forall (u w : Nat) (x : Cfg M), u ≤ w -> mutationSteps u x ≤ mutationSteps w x := by
      intro u; induction u with
      | zero => intros; dsimp only [mutationSteps]; omega
      | succ m ihm =>
        intro w x huw; rcases w with _ | w'
        · omega
        · dsimp only [mutationSteps]; cases hs : x.step with
          | inl _ => dsimp only; omega
          | inr x' => dsimp only; have := ihm w' x' (by omega); omega
    have hhead_step_at : forall (u : Nat) (cu cu1 : Cfg M), runCfg u (M.init n) = .inr cu -> runCfg (u + 1) (M.init n) = .inr cu1 ->
        cu.head - 1 ≤ cu1.head ∧ cu1.head ≤ cu.head + 1 := by
      intro u cu cu1 hru hru1
      rw [runCfg_add u 1 (M.init n), hru] at hru1; dsimp only [runCfg] at hru1
      cases hs : cu.step with
      | inl _ => rw [hs] at hru1; nomatch hru1
      | inr c' => rw [hs] at hru1; dsimp only [runCfg] at hru1; injection hru1 with heq; subst heq; have hloc := (step_locality hs).1; omega
    have hact_le_u : forall (u v : Nat) (cu : Cfg M), v ≤ u -> runCfg u (M.init n) = .inr cu -> exists cv : Cfg M, runCfg v (M.init n) = .inr cv := by
      intro u v cu hvu hru
      have hsp := runCfg_add v (u - v) (M.init n); rw [show v + (u - v) = u by omega, hru] at hsp
      cases hrv : runCfg v (M.init n) with | inl _ => rw [hrv] at hsp; nomatch hsp | inr cv => exact ⟨cv, rfl⟩
    have hbox : forall u : Nat, forall cu : Cfg M, u < T -> runCfg u (M.init n) = .inr cu ->
        -((M.q + 2 : Nat) : Int) ≤ cu.head ∧ cu.head < ((bitLen n + M.q + 2 : Nat) : Int) := by
      intro u_hit cu_hit hu_lt hru_hit
      refine ⟨?_, ?_⟩
      · refine Classical.byContradiction fun hlt_w => ?_
        let Pw (k v : Nat) : Bool := match runCfg v (M.init n) with | .inl _ => false | .inr cv => decide (-1 - (k : Int) ≤ cv.head)
        have hex_w : forall k : Nat, k ≤ M.q + 1 -> exists mk : Nat, mk < u_hit ∧
            (exists cm : Cfg M, runCfg mk (M.init n) = .inr cm ∧ cm.head = -1 - (k : Int)) ∧
            (forall v : Nat, forall cv : Cfg M, mk < v -> v ≤ u_hit -> runCfg v (M.init n) = .inr cv -> cv.head < -1 - (k : Int)) := by
          intro k hk
          have hP0 : Pw k 0 = true := by dsimp only [Pw, runCfg, Machine.init]; exact decide_eq_true (by omega)
          have hPU : Pw k u_hit = false := by dsimp only [Pw]; rw [hru_hit]; exact decide_eq_false (by omega)
          obtain ⟨mk, hmk_lt, hPmk, hafter⟩ := hlast_le u_hit (Pw k) hP0 hPU
          obtain ⟨cm, hrcm⟩ := hact_le_u u_hit mk cu_hit (by omega) hru_hit
          obtain ⟨cm1, hrcm1⟩ := hact_le_u u_hit (mk + 1) cu_hit (by omega) hru_hit
          have hge_mk : -1 - (k : Int) ≤ cm.head := by dsimp only [Pw] at hPmk; rw [hrcm] at hPmk; exact of_decide_eq_true hPmk
          have hlt_mk1 : cm1.head < -1 - (k : Int) := by
            have hf := hafter (mk + 1) (by omega) (by omega); dsimp only [Pw] at hf; rw [hrcm1] at hf; dsimp only at hf
            exact Classical.byContradiction fun hge => by rw [decide_eq_true (by omega)] at hf; nomatch hf
          have hstep_bd := hhead_step_at mk cm cm1 hrcm hrcm1
          refine ⟨mk, hmk_lt, ⟨cm, hrcm, by omega⟩, fun v cv hv1 hv2 hrv => ?_⟩
          have hfv := hafter v hv1 hv2; dsimp only [Pw] at hfv; rw [hrv] at hfv; dsimp only at hfv
          exact Classical.byContradiction fun hge => by rw [decide_eq_true (by omega)] at hfv; nomatch hfv
        let stateAtW : Nat -> Fin (M.q + 1) := fun k =>
          if hk : k ≤ M.q + 1 then
            let mk := (hex_w k hk).choose
            match runCfg mk (M.init n) with | .inl _ => ⟨0, Nat.succ_pos M.q⟩ | .inr cm => cm.state
          else ⟨0, Nat.succ_pos M.q⟩
        obtain ⟨a, b_idx, hab, hbQ, hst_eq⟩ := fin_pigeonhole stateAtW
        have haQ : a ≤ M.q + 1 := by omega
        let ma := (hex_w a haQ).choose; let mb := (hex_w b_idx hbQ).choose
        obtain ⟨hma_lt, ⟨ca, hrca, hhda⟩, hafter_a⟩ := (hex_w a haQ).choose_spec
        obtain ⟨hmb_lt, ⟨cb, hrcb, hhdb⟩, hafter_b⟩ := (hex_w b_idx hbQ).choose_spec
        change ma < u_hit at hma_lt; change mb < u_hit at hmb_lt
        change runCfg ma (M.init n) = .inr ca at hrca; change runCfg mb (M.init n) = .inr cb at hrcb
        change forall v : Nat, forall cv : Cfg M, ma < v -> v ≤ u_hit -> runCfg v (M.init n) = .inr cv -> cv.head < -1 - (a : Int) at hafter_a
        change forall v : Nat, forall cv : Cfg M, mb < v -> v ≤ u_hit -> runCfg v (M.init n) = .inr cv -> cv.head < -1 - (b_idx : Int) at hafter_b
        have hma_lt_mb : ma < mb := by
          refine Classical.byContradiction fun hge => ?_
          by_cases heq_m : ma = mb
          · rw [heq_m, hrcb] at hrca; injection hrca with he; subst he; omega
          · have hmb_lt_ma : mb < ma := by omega
            have hlt_ca := hafter_b ma ca hmb_lt_ma (by omega) hrca; omega
        have hst_ab : ca.state = cb.state := by
          dsimp only [stateAtW] at hst_eq; rw [dite_eq_left haQ, dite_eq_left hbQ] at hst_eq
          change (match runCfg ma (M.init n) with | .inl _ => _ | .inr cm => cm.state) = (match runCfg mb (M.init n) with | .inl _ => _ | .inr cm => cm.state) at hst_eq
          rw [hrca, hrcb] at hst_eq; exact hst_eq
        let d := mb - ma
        let Δ : Int := -((b_idx - a : Nat) : Int)
        have hrd_ca : runCfg d ca = .inr cb := by
          have hsp := runCfg_add ma d (M.init n); rw [show ma + d = mb by dsimp only [d]; omega, hrca, hrcb] at hsp; exact hsp.symm
        have hmut_ca : mutationSteps d ca = 0 := by
          have hp := hpeel_mut ma ca (by omega) hrca
          have hm := hmono_mut d (T - ma) ca (by dsimp only [d]; omega); omega
        have hta : ca.tape = (M.init n).tape := zero_mutation_tape_eq T ma (M.init n) ca hmut (by omega) hrca
        have hray_d : forall v : Nat, forall cv : Cfg M, v < d -> runCfg v ca = .inr cv ->
            ((bitLen n : Int) ≤ cv.head ∧ 0 ≤ Δ) ∨ (cv.head < 0 ∧ Δ ≤ 0) := by
          intro v cv hv hrv; right; refine ⟨?_, by dsimp only [Δ]; omega⟩
          by_cases hv0 : v = 0
          · subst hv0; dsimp only [runCfg] at hrv; injection hrv with he; subst he; omega
          · have htot_v : runCfg (ma + v) (M.init n) = .inr cv := by rw [runCfg_add ma v (M.init n), hrca]; exact hrv
            have := hafter_a (ma + v) cv (by omega) (by dsimp only [d] at hv; omega) htot_v; omega
        have hpump : forall k : Nat, exists ck : Cfg M, runCfg (ma + k * d) (M.init n) = .inr ck ∧
            ck.tape = (M.init n).tape ∧ ck.state = ca.state ∧ ck.head = ca.head + (k : Int) * Δ := by
          intro k; induction k with
          | zero => exact ⟨ca, by simpa using hrca, hta, rfl, by simp⟩
          | succ r ihr =>
            obtain ⟨cr, hrcr, htcr, hscr, hhcr⟩ := ihr
            have hray_r : forall v : Nat, forall cv : Cfg M, v < d -> runCfg v ca = .inr cv ->
                ((bitLen n : Int) ≤ cv.head ∧ 0 ≤ (r : Int) * Δ) ∨ (cv.head < 0 ∧ (r : Int) * Δ ≤ 0) := by
              intro v cv hv hrv
              rcases hray_d v cv hv hrv with ⟨_, h2⟩ | ⟨h1, _⟩
              · exfalso; dsimp only [Δ] at h2; omega
              · right; refine ⟨h1, ?_⟩; dsimp only [Δ]; exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
            obtain ⟨cr', hrcr', htcr', hscr', hhcr'⟩ := zero_mut_blank_ray_shift d ca cb cr ((r : Int) * Δ) hrd_ca hmut_ca hta htcr hscr hhcr hray_r
            refine ⟨cr', ?_, htcr', hscr'.trans hst_ab.symm, ?_⟩
            · rw [Nat.succ_mul, ← Nat.add_assoc, runCfg_add (ma + r * d) d (M.init n), hrcr]; exact hrcr'
            · rw [hhcr', hhdb, hhda]; dsimp only [Δ]
              have h1 : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
              rw [h1, Int.add_mul, Int.one_mul]; omega
        obtain ⟨c_big, hr_big, _, _, _⟩ := hpump T
        have hle_T : T ≤ ma + T * d := by have := Nat.mul_le_mul_left T (by dsimp only [d]; omega : 1 ≤ d); omega
        rw [show ma + T * d = T + (ma + T * d - T) by omega, runCfg_add T _ (M.init n), hhalt] at hr_big; nomatch hr_big
      · refine Classical.byContradiction fun hge_e => ?_
        let B : Int := (bitLen n : Int)
        let Pe (k v : Nat) : Bool := match runCfg v (M.init n) with | .inl _ => false | .inr cv => decide (cv.head ≤ B + (k : Int))
        have hex_e : forall k : Nat, k ≤ M.q + 1 -> exists mk : Nat, mk < u_hit ∧
            (exists cm : Cfg M, runCfg mk (M.init n) = .inr cm ∧ cm.head = B + (k : Int)) ∧
            (forall v : Nat, forall cv : Cfg M, mk < v -> v ≤ u_hit -> runCfg v (M.init n) = .inr cv -> B + (k : Int) < cv.head) := by
          intro k hk
          have hP0 : Pe k 0 = true := by dsimp only [Pe, runCfg, Machine.init, B]; exact decide_eq_true (by omega)
          have hPU : Pe k u_hit = false := by dsimp only [Pe, B]; rw [hru_hit]; exact decide_eq_false (by omega)
          obtain ⟨mk, hmk_lt, hPmk, hafter⟩ := hlast_le u_hit (Pe k) hP0 hPU
          obtain ⟨cm, hrcm⟩ := hact_le_u u_hit mk cu_hit (by omega) hru_hit
          obtain ⟨cm1, hrcm1⟩ := hact_le_u u_hit (mk + 1) cu_hit (by omega) hru_hit
          have hle_mk : cm.head ≤ B + (k : Int) := by dsimp only [Pe] at hPmk; rw [hrcm] at hPmk; exact of_decide_eq_true hPmk
          have hgt_mk1 : B + (k : Int) < cm1.head := by
            have hf := hafter (mk + 1) (by omega) (by omega); dsimp only [Pe] at hf; rw [hrcm1] at hf; dsimp only at hf
            exact Classical.byContradiction fun hle => by rw [decide_eq_true (by omega)] at hf; nomatch hf
          have hstep_bd := hhead_step_at mk cm cm1 hrcm hrcm1
          refine ⟨mk, hmk_lt, ⟨cm, hrcm, by omega⟩, fun v cv hv1 hv2 hrv => ?_⟩
          have hfv := hafter v hv1 hv2; dsimp only [Pe] at hfv; rw [hrv] at hfv; dsimp only at hfv
          exact Classical.byContradiction fun hle => by rw [decide_eq_true (by omega)] at hfv; nomatch hfv
        let stateAtE : Nat -> Fin (M.q + 1) := fun k =>
          if hk : k ≤ M.q + 1 then
            let mk := (hex_e k hk).choose
            match runCfg mk (M.init n) with | .inl _ => ⟨0, Nat.succ_pos M.q⟩ | .inr cm => cm.state
          else ⟨0, Nat.succ_pos M.q⟩
        obtain ⟨a, b_idx, hab, hbQ, hst_eq⟩ := fin_pigeonhole stateAtE
        have haQ : a ≤ M.q + 1 := by omega
        let ma := (hex_e a haQ).choose; let mb := (hex_e b_idx hbQ).choose
        obtain ⟨hma_lt, ⟨ca, hrca, hhda⟩, hafter_a⟩ := (hex_e a haQ).choose_spec
        obtain ⟨hmb_lt, ⟨cb, hrcb, hhdb⟩, hafter_b⟩ := (hex_e b_idx hbQ).choose_spec
        change ma < u_hit at hma_lt; change mb < u_hit at hmb_lt
        change runCfg ma (M.init n) = .inr ca at hrca; change runCfg mb (M.init n) = .inr cb at hrcb
        change forall v : Nat, forall cv : Cfg M, ma < v -> v ≤ u_hit -> runCfg v (M.init n) = .inr cv -> B + (a : Int) < cv.head at hafter_a
        change forall v : Nat, forall cv : Cfg M, mb < v -> v ≤ u_hit -> runCfg v (M.init n) = .inr cv -> B + (b_idx : Int) < cv.head at hafter_b
        have hma_lt_mb : ma < mb := by
          refine Classical.byContradiction fun hge => ?_
          by_cases heq_m : ma = mb
          · rw [heq_m, hrcb] at hrca; injection hrca with he; subst he; omega
          · have hmb_lt_ma : mb < ma := by omega
            have hgt_ca := hafter_b ma ca hmb_lt_ma (by omega) hrca; omega
        have hst_ab : ca.state = cb.state := by
          dsimp only [stateAtE] at hst_eq; rw [dite_eq_left haQ, dite_eq_left hbQ] at hst_eq
          change (match runCfg ma (M.init n) with | .inl _ => _ | .inr cm => cm.state) = (match runCfg mb (M.init n) with | .inl _ => _ | .inr cm => cm.state) at hst_eq
          rw [hrca, hrcb] at hst_eq; exact hst_eq
        let d := mb - ma
        let Δ : Int := ((b_idx - a : Nat) : Int)
        have hrd_ca : runCfg d ca = .inr cb := by
          have hsp := runCfg_add ma d (M.init n); rw [show ma + d = mb by dsimp only [d]; omega, hrca, hrcb] at hsp; exact hsp.symm
        have hmut_ca : mutationSteps d ca = 0 := by
          have hp := hpeel_mut ma ca (by omega) hrca
          have hm := hmono_mut d (T - ma) ca (by dsimp only [d]; omega); omega
        have hta : ca.tape = (M.init n).tape := zero_mutation_tape_eq T ma (M.init n) ca hmut (by omega) hrca
        have hray_d : forall v : Nat, forall cv : Cfg M, v < d -> runCfg v ca = .inr cv ->
            ((bitLen n : Int) ≤ cv.head ∧ 0 ≤ Δ) ∨ (cv.head < 0 ∧ Δ ≤ 0) := by
          intro v cv hv hrv; left; refine ⟨?_, by dsimp only [Δ]; omega⟩
          by_cases hv0 : v = 0
          · subst hv0; dsimp only [runCfg] at hrv; injection hrv with he; subst he; dsimp only [B] at hhda; omega
          · have htot_v : runCfg (ma + v) (M.init n) = .inr cv := by rw [runCfg_add ma v (M.init n), hrca]; exact hrv
            have := hafter_a (ma + v) cv (by omega) (by dsimp only [d] at hv; omega) htot_v; dsimp only [B] at this; omega
        have hpump : forall k : Nat, exists ck : Cfg M, runCfg (ma + k * d) (M.init n) = .inr ck ∧
            ck.tape = (M.init n).tape ∧ ck.state = ca.state ∧ ck.head = ca.head + (k : Int) * Δ := by
          intro k; induction k with
          | zero => exact ⟨ca, by simpa using hrca, hta, rfl, by simp⟩
          | succ r ihr =>
            obtain ⟨cr, hrcr, htcr, hscr, hhcr⟩ := ihr
            have hray_r : forall v : Nat, forall cv : Cfg M, v < d -> runCfg v ca = .inr cv ->
                ((bitLen n : Int) ≤ cv.head ∧ 0 ≤ (r : Int) * Δ) ∨ (cv.head < 0 ∧ (r : Int) * Δ ≤ 0) := by
              intro v cv hv hrv
              rcases hray_d v cv hv hrv with ⟨h1, _⟩ | ⟨_, h2⟩
              · left; refine ⟨h1, ?_⟩; dsimp only [Δ]; exact Int.mul_nonneg (by omega) (by omega)
              · exfalso; dsimp only [Δ] at h2; omega
            obtain ⟨cr', hrcr', htcr', hscr', hhcr'⟩ := zero_mut_blank_ray_shift d ca cb cr ((r : Int) * Δ) hrd_ca hmut_ca hta htcr hscr hhcr hray_r
            refine ⟨cr', ?_, htcr', hscr'.trans hst_ab.symm, ?_⟩
            · rw [Nat.succ_mul, ← Nat.add_assoc, runCfg_add (ma + r * d) d (M.init n), hrcr]; exact hrcr'
            · rw [hhcr', hhdb, hhda]; dsimp only [Δ]
              have h1 : (((r + 1 : Nat) : Int)) = (r : Int) + 1 := by omega
              rw [h1, Int.add_mul, Int.one_mul]; omega
        obtain ⟨c_big, hr_big, _, _, _⟩ := hpump T
        have hle_T : T ≤ ma + T * d := by have := Nat.mul_le_mul_left T (by dsimp only [d]; omega : 1 ≤ d); omega
        rw [show ma + T * d = T + (ma + T * d - T) by omega, runCfg_add T _ (M.init n), hhalt] at hr_big; nomatch hr_big
    refine ⟨hbox, ?_⟩
    refine Classical.byContradiction fun hgt_act => ?_
    let Wn := bitLen n + 2 * M.q + 4
    let Ln : Int := -((M.q + 2 : Nat) : Int)
    have hpos_mut := (zero_mutation_tape_invariance_and_box_bound (M := M) Ln Wn (by dsimp only [Wn]; omega)).2.2 T (M.init n) b hhalt
      (fun u cu hu hru => by have hb := hbox u cu hu hru; dsimp only [Ln, Wn]; omega) (by dsimp only [Wn]; omega)
    omega
  have hrob_inf : Problem3Robust -> forall (M : Machine) (T : Nat -> Nat),
      Computes M center T -> forall N : Nat, exists n : Nat, N ≤ n ∧ 1 ≤ mutationSteps (T n) (M.init n) := by
    intro hP3R M T hM N
    refine Classical.byContradiction fun hnone => ?_
    have hall0 : forall n : Nat, N ≤ n -> mutationSteps (T n) (M.init n) = 0 := fun n hn =>
      Classical.byContradiction fun hnz => hnone ⟨n, hn, by omega⟩
    let T_fast : Nat -> Nat := fun n => if n < N then T n else (M.q + 1) * (bitLen n + 2 * M.q + 4) + 1
    have hcomp_fast : Computes M center T_fast := fun n => by
      dsimp only [T_fast]
      by_cases hn : n < N
      · rw [ite_eq_left hn]; exact hM n
      · rw [ite_eq_right hn]
        have h0 := hall0 n (by omega)
        have hle : activeSteps (T n) (M.init n) + 1 ≤ (M.q + 1) * (bitLen n + 2 * M.q + 4) + 1 := by
          have := (hbox_and_time M n (T n) (center n) (hM n) h0).2; omega
        have hact : M.run n (activeSteps (T n) (M.init n) + 1) = .inl (center n) := by
          rw [run_eq_runCfg]; exact runCfg_exact_active_halts (T n) (M.init n) (center n) (by rw [← run_eq_runCfg]; exact hM n)
        have hadd := Machine.run_add hact (((M.q + 1) * (bitLen n + 2 * M.q + 4) + 1) - (activeSteps (T n) (M.init n) + 1))
        rwa [Nat.add_sub_cancel' hle] at hadd
    refine hP3R ⟨M, T_fast, hcomp_fast, fun k => ?_⟩
    obtain ⟨N_poly, hN_poly⟩ := poly_bitLen_le_self (M.q + 1) ((M.q + 1) * (2 * M.q + 4) + 1) k
    refine ⟨N + N_poly, fun n hn => ?_⟩
    dsimp only [T_fast]; rw [ite_eq_right (by omega)]
    rw [show (M.q + 1) * (bitLen n + 2 * M.q + 4) + 1 = (M.q + 1) * bitLen n + ((M.q + 1) * (2 * M.q + 4) + 1) by rw [Nat.add_assoc (bitLen n), Nat.mul_add, Nat.add_assoc]]
    exact hN_poly n (by omega)
  exact ⟨hbox_and_time, hrob_inf, fun hP3 => hrob_inf (problem3Robust_of_problem3 hP3)⟩

end Ruliology.CellularAutomata.Rule30ReversalsAndMutations
