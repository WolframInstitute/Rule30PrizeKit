module

public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# Confined-window space-time bounds, stationary dwell caps, and left-move necessity

This module proves two-sided `[L, L + W)` window congruence and the universal
`(M.q + 1) * W * (M.s + 3) ^ W` space-time halting bound, proves the stationary
single-cell dwell cap and head-movement lower bound, proves `O(bitLen n)` time
compression for halting runs without `.left` moves, proves infinitely many `.left`
moves are required under `Problem3Robust`, and proves pure-west blank collapse.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SpaceAndLoops
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
/-! ### 0. Finite Pigeonhole, `pairFin` Encoding, & Exact Active-Step Trajectories -/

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
        | cons w rest ih => dsimp only [List.filter]; cases !decide (w = y) <;> dsimp only [List.length] <;> omega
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
      | nil => dsimp only [List.nil_append, NoDup]; exact ⟨(fun h => nomatch h), trivial⟩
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

private theorem div_mod_unique {n d q r : Nat} (hr : r < d) (heq : r + d * q = n) :
    n % d = r ∧ n / d = q := by
  have hd0 : 0 < d := by omega
  have hm := Nat.mod_add_div n d
  have hlt := Nat.mod_lt n hd0
  have hq : n / d = q := by
    refine Classical.byContradiction fun hne => ?_
    by_cases h1 : q < n / d
    · have hm1 := Nat.mul_le_mul_left d (by omega : q + 1 ≤ n / d)
      rw [Nat.mul_add, Nat.mul_one] at hm1; omega
    · have hm2 := Nat.mul_le_mul_left d (by omega : n / d + 1 ≤ q)
      rw [Nat.mul_add, Nat.mul_one] at hm2; omega
  rw [hq] at hm; exact ⟨by omega, hq⟩

def pairFin {A B : Nat} (a : Fin A) (b : Fin B) : Fin (A * B) :=
  ⟨a.val * B + b.val, by
    have ha : a.val + 1 ≤ A := a.isLt
    have hb : b.val < B := b.isLt
    have hm := Nat.mul_le_mul_right B ha
    rw [Nat.add_mul, Nat.one_mul] at hm; omega⟩

private theorem pairFin_inj {A B : Nat} {a1 a2 : Fin A} {b1 b2 : Fin B}
    (h : pairFin a1 b1 = pairFin a2 b2) : a1 = a2 ∧ b1 = b2 := by
  have hv := congrArg Fin.val h; dsimp only [pairFin] at hv
  have u1 := div_mod_unique (n := a1.val * B + b1.val) (d := B) (q := a1.val) (r := b1.val) b1.isLt (by rw [Nat.mul_comm]; omega)
  have u2 := div_mod_unique (n := a2.val * B + b2.val) (d := B) (q := a2.val) (r := b2.val) b2.isLt (by rw [Nat.mul_comm]; omega)
  rw [hv] at u1; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem packTape_lt {S W v : Nat} (hv : v < S * S ^ W) : v < S ^ (W + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm]; exact hv

def packTape (S : Nat) : (W : Nat) -> (Int -> Fin S) -> Int -> Fin (S ^ W)
  | 0, _, _ => ⟨0, by simp⟩
  | W + 1, tape, p =>
    let sub := pairFin (tape p) (packTape S W tape (p + 1))
    ⟨sub.val, packTape_lt sub.isLt⟩

private theorem packTape_inj (S : Nat) : forall (W : Nat) (t1 t2 : Int -> Fin S) (p : Int),
    packTape S W t1 p = packTape S W t2 p -> forall i : Int, p ≤ i -> i < p + (W : Int) -> t1 i = t2 i
  | 0, _, _, _, _, _, h1, h2 => by omega
  | W + 1, t1, t2, p, heq, i, h1, h2 => by
    have hv := congrArg Fin.val heq; dsimp only [packTape] at hv
    have hp_eq : pairFin (t1 p) (packTape S W t1 (p + 1)) = pairFin (t2 p) (packTape S W t2 (p + 1)) := Fin.ext hv
    obtain ⟨hhead, hrest⟩ := pairFin_inj hp_eq
    by_cases hip : i = p
    · rwa [hip]
    · exact packTape_inj S W t1 t2 (p + 1) hrest i (by omega) (by omega)

def runCfg {M : Machine} : Nat -> Cfg M -> Bool ⊕ Cfg M
  | 0, c => .inr c
  | t + 1, c => match runCfg t c with
    | .inl b => .inl b
    | .inr c' => c'.step

private theorem runCfg_add {M : Machine} (a : Nat) : forall (b : Nat) (c : Cfg M),
    runCfg (a + b) c = match runCfg a c with | .inl ans => .inl ans | .inr c1 => runCfg b c1
  | 0, c => by rw [Nat.add_zero]; cases runCfg a c <;> rfl
  | b + 1, c => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    dsimp only [runCfg]; rw [runCfg_add a b c]
    cases runCfg a c <;> rfl

private theorem runCfg_add_inr {M : Machine} {a : Nat} {c c1 : Cfg M}
    (ha : runCfg a c = .inr c1) (b : Nat) : runCfg (a + b) c = runCfg b c1 := by
  rw [runCfg_add a b c, ha]

private theorem testBit_add_two_pow_mul : forall (k j x R : Nat), j < k -> (x + 2 ^ k * R).testBit j = x.testBit j
  | 0, _, _, _, hj => by omega
  | u + 1, 0, x, R, _ => by
    have heq : x + 2 ^ (u + 1) * R = x + 2 * (2 ^ u * R) := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (2 ^ u) 2 R]
    have hmod : (x + 2 * (2 ^ u * R)) % 2 = x % 2 := by omega
    rw [heq, Nat.testBit_zero, Nat.testBit_zero, hmod]
  | u + 1, v + 1, x, R, hj => by
    have heq : x + 2 ^ (u + 1) * R = x + 2 * (2 ^ u * R) := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm (2 ^ u) 2 R]
    have hdiv : (x + 2 * (2 ^ u * R)) / 2 = x / 2 + 2 ^ u * R := by omega
    rw [heq, Nat.testBit_succ, Nat.testBit_succ, hdiv]
    exact testBit_add_two_pow_mul u v (x / 2) R (by omega)

private theorem run_eq_runCfg (M : Machine) (n : Nat) : forall t : Nat, M.run n t = runCfg t (M.init n)
  | 0 => rfl
  | t + 1 => by dsimp only [Machine.run, runCfg]; rw [run_eq_runCfg M n t]; cases runCfg t (M.init n) <;> rfl

def activeSteps (M : Machine) (n : Nat) : Nat -> Nat
  | 0 => 0
  | t + 1 => match M.run n t with
    | .inl _ => activeSteps M n t
    | .inr _ => activeSteps M n t + 1

private theorem activeSteps_le : forall (M : Machine) (n t : Nat), activeSteps M n t ≤ t
  | _, _, 0 => Nat.le_refl 0
  | M, n, t + 1 => by
    dsimp only [activeSteps]; have := activeSteps_le M n t
    cases M.run n t <;> dsimp only <;> omega

private theorem activeSteps_eq_self_of_inr (M : Machine) (n : Nat) :
    forall {t : Nat} {c : Cfg M}, M.run n t = .inr c -> activeSteps M n t = t
  | 0, _, _ => rfl
  | t + 1, c, h => by
    dsimp only [Machine.run] at h
    cases hr : M.run n t with
    | inl b => rw [hr] at h; nomatch h
    | inr c0 => dsimp only [activeSteps]; rw [hr, activeSteps_eq_self_of_inr M n hr]

private theorem activeSteps_eq_of_inl (M : Machine) (n : Nat) {s : Nat} {b : Bool}
    (hs : M.run n s = .inl b) : forall k : Nat, activeSteps M n (s + k) = activeSteps M n s
  | 0 => rfl
  | k + 1 => by
    rw [show s + (k + 1) = (s + k) + 1 by omega]
    dsimp only [activeSteps]; rw [Machine.run_add hs k, activeSteps_eq_of_inl M n hs k]

private theorem activeSteps_spec {M : Machine} {n T : Nat} {ans : Bool} (hT : M.run n T = .inl ans) :
    activeSteps M n T ≤ T ∧
    M.run n (activeSteps M n T) = .inl ans ∧
    (forall s : Nat, s < activeSteps M n T -> exists c : Cfg M, M.run n s = .inr c) := by
  have hhalt : forall t : Nat, forall b : Bool, M.run n t = .inl b -> M.run n (activeSteps M n t) = .inl b := by
    intro t; induction t with
    | zero => intro b h; nomatch h
    | succ m ih =>
      intro b h; dsimp only [Machine.run] at h; dsimp only [activeSteps]
      cases hm : M.run n m with
      | inl b0 => rw [hm] at h; injection h with hb; subst hb; exact ih b0 hm
      | inr c0 =>
        have ha := activeSteps_eq_self_of_inr M n hm
        rw [hm] at h; change c0.step = .inl b at h; change M.run n (activeSteps M n m + 1) = .inl b; rw [ha]; dsimp only [Machine.run]; rw [hm]; exact h
  refine ⟨activeSteps_le M n T, hhalt T ans hT, fun s hs => ?_⟩
  cases hrs : M.run n s with
  | inr c => exact ⟨c, rfl⟩
  | inl b' =>
    exfalso
    have hle_sT : s ≤ T := Nat.le_of_lt (Nat.lt_of_lt_of_le hs (activeSteps_le M n T))
    have heq := activeSteps_eq_of_inl M n hrs (T - s)
    rw [show s + (T - s) = T by omega] at heq
    have := activeSteps_le M n s; omega

/-! ### 1. Two-Sided `[L, L + W)` Window Congruence & Exponential Space-Time Bound -/

def configSpaceCard (M : Machine) (W : Nat) : Nat := (M.q + 1) * W * (M.s + 3) ^ W

def WindowConfined (M : Machine) (L : Int) (W : Nat) (steps : Nat) (c0 : Cfg M) : Prop :=
  forall s : Nat, s < steps -> forall c : Cfg M, runCfg s c0 = .inr c ->
    L ≤ c.head ∧ c.head < L + (W : Int)

def WindowEq {M : Machine} (L : Int) (W : Nat) (c1 c2 : Cfg M) : Prop :=
  c1.state = c2.state ∧ c1.head = c2.head ∧
  (forall i : Int, L ≤ i -> i < L + (W : Int) -> c1.tape i = c2.tape i)

private theorem step_congr_window {M : Machine} {L : Int} {W : Nat} {c1 c2 : Cfg M}
    (hweq : WindowEq L W c1 c2) (hL : L ≤ c1.head) (hR : c1.head < L + (W : Int)) :
    (forall b : Bool, c1.step = .inl b -> c2.step = .inl b) ∧
    (forall c1' : Cfg M, c1.step = .inr c1' -> exists c2' : Cfg M, c2.step = .inr c2' ∧ WindowEq L W c1' c2') := by
  rcases hweq with ⟨hst, hhd, htp⟩
  have hcell : c1.tape c1.head = c2.tape c2.head := by rw [← hhd]; exact htp c1.head hL hR
  dsimp only [Cfg.step]
  rw [← hst, ← hcell]
  cases hδ : M.δ c1.state (c1.tape c1.head) with
  | inl b => exact ⟨(fun _ h => h), (fun _ h => by nomatch h)⟩
  | inr pad =>
    rcases pad with ⟨p, a, d⟩
    refine ⟨(fun _ h => by nomatch h), fun c1' h => ?_⟩
    injection h with hc1'; subst hc1'
    refine ⟨⟨p, d.apply c2.head, fun i => if i = c2.head then a else c2.tape i⟩, rfl, ⟨rfl, by rw [hhd], fun i hi1 hi2 => ?_⟩⟩
    dsimp only; rw [← hhd]
    by_cases hih : i = c1.head
    · rw [ite_eq_left hih, ite_eq_left hih]
    · rw [ite_eq_right hih, ite_eq_right hih, htp i hi1 hi2]

theorem runCfg_congr_window {M : Machine} (L : Int) (W : Nat) :
    forall (k : Nat) {c1 c2 : Cfg M}, WindowEq L W c1 c2 -> WindowConfined M L W k c1 ->
      WindowConfined M L W k c2 ∧
      (forall b : Bool, runCfg k c1 = .inl b -> runCfg k c2 = .inl b) ∧
      (forall c1' : Cfg M, runCfg k c1 = .inr c1' -> exists c2' : Cfg M, runCfg k c2 = .inr c2' ∧ WindowEq L W c1' c2')
  | 0, c1, c2, hweq, _ =>
    ⟨(fun _ hs => by omega), ⟨(fun _ h => by nomatch h), (fun _ h => by injection h with hc; subst hc; exact ⟨c2, rfl, hweq⟩)⟩⟩
  | k + 1, c1, c2, hweq, hconf => by
    have hconf_k : WindowConfined M L W k c1 := fun s hs => hconf s (by omega)
    obtain ⟨hc2_k, hinl_k, hinr_k⟩ := runCfg_congr_window L W k hweq hconf_k
    have hc2_all : WindowConfined M L W (k + 1) c2 := by
      intro s hs c hs_eq
      by_cases hsk : s < k
      · exact hc2_k s hsk c hs_eq
      · have hseq : s = k := by omega
        rw [hseq] at hs_eq
        cases hr1 : runCfg k c1 with
        | inl b => rw [hinl_k b hr1] at hs_eq; nomatch hs_eq
        | inr c1_k =>
          obtain ⟨c2_k, hr2, hweq_k⟩ := hinr_k c1_k hr1
          rw [hr2] at hs_eq; injection hs_eq with hce; subst hce
          have hb1 := hconf k (by omega) c1_k hr1
          rw [← hweq_k.2.1]; exact hb1
    refine ⟨hc2_all, ?_, ?_⟩
    · intro b hb; dsimp only [runCfg] at hb ⊢
      cases hr1 : runCfg k c1 with
      | inl b0 => rw [hr1] at hb; rw [hinl_k b0 hr1]; exact hb
      | inr c1_k =>
        rw [hr1] at hb
        obtain ⟨c2_k, hr2, hweq_k⟩ := hinr_k c1_k hr1
        have hb1 := hconf k (by omega) c1_k hr1
        rw [hr2]; exact (step_congr_window hweq_k hb1.1 hb1.2).1 b hb
    · intro c1' hc1'; dsimp only [runCfg] at hc1' ⊢
      cases hr1 : runCfg k c1 with
      | inl b0 => rw [hr1] at hc1'; nomatch hc1'
      | inr c1_k =>
        rw [hr1] at hc1'
        obtain ⟨c2_k, hr2, hweq_k⟩ := hinr_k c1_k hr1
        have hb1 := hconf k (by omega) c1_k hr1
        rw [hr2]; exact (step_congr_window hweq_k hb1.1 hb1.2).2 c1' hc1'

private theorem window_cycle_never_halts {M : Machine} {L : Int} {W p : Nat} {c1 c2 : Cfg M}
    (hconf : WindowConfined M L W p c1) (hrp : runCfg p c1 = .inr c2) (hweq : WindowEq L W c1 c2) :
    forall m : Nat, exists cm : Cfg M, runCfg (m * p) c1 = .inr cm ∧ WindowEq L W c1 cm
  | 0 => by rw [Nat.zero_mul]; exact ⟨c1, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | m + 1 => by
    obtain ⟨cm, hrm, hweq_m⟩ := window_cycle_never_halts hconf hrp hweq m
    rw [show (m + 1) * p = m * p + p by rw [Nat.add_mul, Nat.one_mul], runCfg_add_inr hrm p]
    obtain ⟨_, _, hinr⟩ := runCfg_congr_window L W p hweq_m hconf
    obtain ⟨cm', hrm', hweq'⟩ := hinr c2 hrp
    refine ⟨cm', hrm', ?_⟩
    exact ⟨hweq.1.trans hweq'.1, hweq.2.1.trans hweq'.2.1, fun i h1 h2 => (hweq.2.2 i h1 h2).trans (hweq'.2.2 i h1 h2)⟩

def packWindowCfg {M : Machine} (L : Int) {W : Nat} (c : Cfg M)
    (hL : L ≤ c.head) (hR : c.head < L + (W : Int)) : Fin (configSpaceCard M W) :=
  pairFin (pairFin c.state ⟨(c.head - L).toNat, by omega⟩) (packTape (M.s + 3) W c.tape L)

private theorem packWindowCfg_inj {M : Machine} (L : Int) {W : Nat} {c1 c2 : Cfg M}
    {hL1 : L ≤ c1.head} {hR1 : c1.head < L + (W : Int)}
    {hL2 : L ≤ c2.head} {hR2 : c2.head < L + (W : Int)}
    (heq : packWindowCfg L c1 hL1 hR1 = packWindowCfg L c2 hL2 hR2) : WindowEq L W c1 c2 := by
  obtain ⟨hp12, htp_eq⟩ := pairFin_inj heq
  obtain ⟨hst_eq, hhd_fin⟩ := pairFin_inj hp12
  have hhd_nat := congrArg Fin.val hhd_fin; dsimp only at hhd_nat
  exact ⟨hst_eq, by omega, packTape_inj (M.s + 3) W c1.tape c2.tape L htp_eq⟩

/-- Universal `[L, L + W)` space-time halting bound: two-sided window congruence,
`activeSteps M n T <= (M.q + 1) * W * (M.s + 3) ^ W` for every `[L, L + W)`-confined halting
run (`1 <= W`), and unbounded workspace width whenever exact halting steps are unbounded. -/
theorem window_confinement_space_time_bound :
    (forall (M : Machine) (n T W : Nat) (L : Int) (ans : Bool),
      1 ≤ W -> M.run n T = .inl ans ->
      WindowConfined M L W (activeSteps M n T) (M.init n) ->
      activeSteps M n T ≤ configSpaceCard M W) ∧
    (forall (M : Machine) (T : Nat -> Nat) (f : Nat -> Bool),
      Computes M f T ->
      (forall B : Nat, exists n : Nat, B < activeSteps M n (T n)) ->
      forall W : Nat, 1 ≤ W -> exists n : Nat, forall L : Int,
        ¬ WindowConfined M L W (activeSteps M n (T n)) (M.init n)) := by
  have hmain : forall (M : Machine) (n T W : Nat) (L : Int) (ans : Bool),
      1 ≤ W -> M.run n T = .inl ans ->
      WindowConfined M L W (activeSteps M n T) (M.init n) ->
      activeSteps M n T ≤ configSpaceCard M W := by
    intro M n T W L ans hW hHalt hconf
    obtain ⟨ht0_le, ht0_halt, ht0_act⟩ := activeSteps_spec hHalt
    let t0 := activeSteps M n T
    let K := configSpaceCard M W
    refine Classical.byContradiction fun hgt => ?_
    have hK_lt : K < t0 := by omega
    have hK_pos : 1 ≤ K := by
      dsimp only [K, configSpaceCard]
      have hp : 1 ≤ (M.s + 3) ^ W := Nat.one_le_pow W (M.s + 3) (by omega)
      exact Nat.mul_pos (Nat.mul_pos (by omega) hW) hp
    let cfgAt : (k : Nat) -> Cfg M := fun k =>
      match runCfg k (M.init n) with
      | .inr c => c
      | .inl _ => M.init n
    have hcfg_spec : forall k : Nat, k < t0 ->
        runCfg k (M.init n) = .inr (cfgAt k) ∧ L ≤ (cfgAt k).head ∧ (cfgAt k).head < L + (W : Int) := by
      intro k hk
      obtain ⟨c, hrc⟩ := ht0_act k hk
      rw [run_eq_runCfg] at hrc
      have hb := hconf k hk c hrc
      dsimp only [cfgAt]; rw [hrc]; exact ⟨rfl, hb.1, hb.2⟩
    let code : Nat -> Fin K := fun k =>
      if hk : k < t0 then
        packWindowCfg L (cfgAt k) (hcfg_spec k hk).2.1 (hcfg_spec k hk).2.2
      else ⟨0, by omega⟩
    obtain ⟨a, b, hab, hbK, hcode_eq⟩ := fin_pigeonhole code
    have ha_lt : a < t0 := by omega
    have hb_lt : b < t0 := by omega
    dsimp only [code] at hcode_eq
    simp only [ha_lt, hb_lt, ↓reduceDIte] at hcode_eq
    have hweq := packWindowCfg_inj L hcode_eq
    let p := b - a
    have hp_pos : 1 ≤ p := by omega
    have hr_a := (hcfg_spec a ha_lt).1
    have hr_b := (hcfg_spec b hb_lt).1
    have hadd_ab : runCfg (a + p) (M.init n) = runCfg p (cfgAt a) := by
      exact runCfg_add_inr hr_a p
    rw [show a + p = b by omega, hr_b] at hadd_ab
    have hconf_p : WindowConfined M L W p (cfgAt a) := by
      intro s hs c hsc
      have hrun_as : runCfg (a + s) (M.init n) = .inr c := by
        rw [runCfg_add_inr hr_a s]; exact hsc
      exact hconf (a + s) (by omega) c hrun_as
    obtain ⟨cm, hloop, _⟩ := window_cycle_never_halts hconf_p hadd_ab.symm hweq t0
    have hbig : runCfg (a + t0 * p) (M.init n) = .inr cm := by
      rw [runCfg_add_inr hr_a (t0 * p)]; exact hloop
    have hle_t0 : t0 ≤ a + t0 * p := by
      have hm := Nat.mul_le_mul_left t0 hp_pos; omega
    have hhalt_big := Machine.run_add ht0_halt ((a + t0 * p) - t0)
    rw [show t0 + ((a + t0 * p) - t0) = a + t0 * p by omega, run_eq_runCfg, hbig] at hhalt_big
    nomatch hhalt_big
  refine ⟨hmain, fun M T f hcomp hunb W hW => ?_⟩
  obtain ⟨n, hgt⟩ := hunb (configSpaceCard M W)
  refine ⟨n, fun L hconf => ?_⟩
  have hle := hmain M n (T n) W L (f n) hW (hcomp n) hconf
  omega

/-! ### 2. Stationary Single-Cell Dwell Cap & Head-Movement Lower Bound -/

def stepMoved {M : Machine} (c : Cfg M) : Bool :=
  match M.δ c.state (c.tape c.head) with
  | .inl _ => false
  | .inr (_, _, .stay) => false
  | .inr (_, _, .left) => true
  | .inr (_, _, .right) => true

def headMoveCount (M : Machine) (n : Nat) : Nat -> Nat
  | 0 => 0
  | t + 1 => match M.run n t with
    | .inl _ => headMoveCount M n t
    | .inr c => headMoveCount M n t + (if stepMoved c then 1 else 0)

private theorem head_eq_of_stepMoved_false {M : Machine} {c c' : Cfg M}
    (hs : c.step = .inr c') (hnm : stepMoved c = false) : c'.head = c.head := by
  dsimp only [Cfg.step] at hs; dsimp only [stepMoved] at hnm
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl b => rw [hδ] at hs; nomatch hs
  | inr pad =>
    rcases pad with ⟨p, a, d⟩
    rw [hδ] at hs hnm; injection hs with hc'; subst hc'
    cases d <;> simp [Move.apply] at hnm ⊢

private theorem dwell_le_cell_cap {M : Machine} {n T s0 d : Nat} {ans : Bool} {c0 : Cfg M}
    (hHalt : M.run n T = .inl ans) (hsd : s0 + d ≤ activeSteps M n T)
    (hr0 : runCfg s0 (M.init n) = .inr c0)
    (hno_move : forall r : Nat, r < d -> forall cr : Cfg M, runCfg (s0 + r) (M.init n) = .inr cr -> stepMoved cr = false) :
    d ≤ (M.q + 1) * (M.s + 3) := by
  obtain ⟨_, ht0_halt, ht0_act⟩ := activeSteps_spec hHalt
  let t0 := activeSteps M n T
  have hhead_const : forall r : Nat, r < d -> forall cr : Cfg M, runCfg (s0 + r) (M.init n) = .inr cr -> cr.head = c0.head := by
    intro r; induction r with
    | zero => intro _ cr hcr; rw [Nat.add_zero, hr0] at hcr; injection hcr with h; rw [← h]
    | succ m ih =>
      intro hmd cr hcr
      obtain ⟨cm, hcm⟩ := ht0_act (s0 + m) (by omega); rw [run_eq_runCfg] at hcm
      have hm_hd := ih (by omega) cm hcm
      rw [show s0 + (m + 1) = (s0 + m) + 1 by omega] at hcr; dsimp only [runCfg] at hcr; rw [hcm] at hcr
      rw [head_eq_of_stepMoved_false hcr (hno_move m (by omega) cm hcm), hm_hd]
  have hconf1 : WindowConfined M c0.head 1 d c0 := by
    intro r hr cr hcr
    have htot : runCfg (s0 + r) (M.init n) = .inr cr := by rw [runCfg_add_inr hr0 r]; exact hcr
    have hhd := hhead_const r hr cr htot; rw [hhd]; exact ⟨Int.le_refl _, by omega⟩
  let K1 := configSpaceCard M 1
  have hK1_eq : K1 = (M.q + 1) * (M.s + 3) := by dsimp only [K1, configSpaceCard]; rw [Nat.pow_one, Nat.mul_one]
  have hK1_pos : 1 ≤ K1 := by rw [hK1_eq]; exact Nat.mul_pos (by omega) (by omega)
  refine Classical.byContradiction fun hgt => ?_
  have hK1_lt : K1 < d := by omega
  let subCfg : Nat -> Cfg M := fun r => match runCfg r c0 with | .inr c => c | .inl _ => c0
  have hsub_spec : forall r : Nat, r < d -> runCfg r c0 = .inr (subCfg r) ∧ c0.head ≤ (subCfg r).head ∧ (subCfg r).head < c0.head + (1 : Int) := by
    intro r hrd
    obtain ⟨cr, hcr⟩ := ht0_act (s0 + r) (by omega)
    rw [run_eq_runCfg, runCfg_add_inr hr0 r] at hcr
    have hb := hconf1 r hrd cr hcr
    dsimp only [subCfg]; rw [hcr]; dsimp only; exact ⟨rfl, hb.1, hb.2⟩
  let code1 : Nat -> Fin K1 := fun r =>
    if hr : r < d then packWindowCfg c0.head (subCfg r) (hsub_spec r hr).2.1 (hsub_spec r hr).2.2
    else ⟨0, by omega⟩
  obtain ⟨a, b, hab, hbK, hceq⟩ := fin_pigeonhole code1
  have ha_lt : a < d := by omega
  have hb_lt : b < d := by omega
  dsimp only [code1] at hceq; simp only [ha_lt, hb_lt, ↓reduceDIte] at hceq
  have hweq := packWindowCfg_inj c0.head hceq
  let p := b - a
  have hp_pos : 1 ≤ p := by omega
  have hra := (hsub_spec a ha_lt).1
  have hrb := (hsub_spec b hb_lt).1
  have hap : runCfg (a + p) c0 = runCfg p (subCfg a) := runCfg_add_inr hra p
  rw [show a + p = b by omega, hrb] at hap
  have hconf_p : WindowConfined M c0.head 1 p (subCfg a) := by
    intro r hr cr hcr
    have htot : runCfg (a + r) c0 = .inr cr := by rw [runCfg_add_inr hra r]; exact hcr
    exact hconf1 (a + r) (by omega) cr htot
  obtain ⟨cm, hloop, _⟩ := window_cycle_never_halts hconf_p hap.symm hweq t0
  have hbig : runCfg (s0 + (a + t0 * p)) (M.init n) = .inr cm := by
    rw [runCfg_add_inr hr0 (a + t0 * p), runCfg_add_inr hra (t0 * p)]; exact hloop
  have hle_t0 : t0 ≤ s0 + (a + t0 * p) := by have := Nat.mul_le_mul_left t0 hp_pos; omega
  have hhalt_big := Machine.run_add ht0_halt ((s0 + (a + t0 * p)) - t0)
  rw [show t0 + ((s0 + (a + t0 * p)) - t0) = s0 + (a + t0 * p) by omega, run_eq_runCfg, hbig] at hhalt_big
  nomatch hhalt_big

private theorem steps_tail_moves_inv {M : Machine} {n T : Nat} {ans : Bool} (hHalt : M.run n T = .inl ans) :
    let K1 := (M.q + 1) * (M.s + 3)
    forall s : Nat, s ≤ activeSteps M n T ->
      exists s0 : Nat, s0 ≤ s ∧ s - s0 ≤ K1 ∧
        (forall r, r < s - s0 -> forall cr, runCfg (s0 + r) (M.init n) = .inr cr -> stepMoved cr = false) ∧
        s0 ≤ (K1 + 1) * headMoveCount M n s := by
  intro K1 s; induction s with
  | zero => intro _; exact ⟨0, Nat.le_refl 0, Nat.zero_le _, fun _ hr => by omega, Nat.zero_le _⟩
  | succ m ih =>
    intro hm1
    obtain ⟨s0, hs0_le, hgap, hnom, hs0_bnd⟩ := ih (by omega)
    obtain ⟨_, _, ht0_act⟩ := activeSteps_spec hHalt
    obtain ⟨cm, hcm⟩ := ht0_act m (by omega)
    dsimp only [headMoveCount]; rw [hcm]; dsimp only
    rw [run_eq_runCfg] at hcm
    cases hmv : stepMoved cm
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hnom' : forall r, r < (m + 1) - s0 -> forall cr, runCfg (s0 + r) (M.init n) = .inr cr -> stepMoved cr = false := by
        intro r hr cr hcr
        by_cases hrm : r < m - s0
        · exact hnom r hrm cr hcr
        · have hreq : s0 + r = m := by omega
          rw [hreq, hcm] at hcr; injection hcr with hce; subst hce; exact hmv
      obtain ⟨cs0, hcs0⟩ := ht0_act s0 (by omega); rw [run_eq_runCfg] at hcs0
      have hdwell := dwell_le_cell_cap hHalt (s0 := s0) (d := (m + 1) - s0) (by omega) hcs0 hnom'
      exact ⟨s0, by omega, hdwell, hnom', hs0_bnd⟩
    · simp only [↓reduceIte, Nat.mul_add, Nat.mul_one]
      exact ⟨m + 1, Nat.le_refl _, by omega, fun _ hr => by omega, by omega⟩

/-- Stationary single-cell dwell cap (`<= (M.q + 1) * (M.s + 3)` stationary steps before a
non-halting 1-cell loop) and universal head-movement lower bound for every halting run
(plus unbounded head movements on `center` under `Problem1`). -/
theorem stationary_dwell_and_head_movement_lower_bound :
    (forall (M : Machine) (n T s0 d : Nat) (ans : Bool) (c0 : Cfg M),
      M.run n T = .inl ans -> s0 + d ≤ activeSteps M n T ->
      runCfg s0 (M.init n) = .inr c0 ->
      (forall r : Nat, r < d -> forall cr : Cfg M, runCfg (s0 + r) (M.init n) = .inr cr -> stepMoved cr = false) ->
      d ≤ (M.q + 1) * (M.s + 3)) ∧
    (forall (M : Machine) (n T : Nat) (ans : Bool),
      M.run n T = .inl ans ->
      activeSteps M n T ≤ ((M.q + 1) * (M.s + 3) + 1) * (headMoveCount M n (activeSteps M n T) + 1)) ∧
    (Problem1 -> forall (M : Machine) (T : Nat -> Nat), Computes M center T ->
      forall B : Nat, exists n : Nat, B < headMoveCount M n (activeSteps M n (T n))) := by
  have hmove_bnd : forall (M : Machine) (n T : Nat) (ans : Bool),
      M.run n T = .inl ans ->
      activeSteps M n T ≤ ((M.q + 1) * (M.s + 3) + 1) * (headMoveCount M n (activeSteps M n T) + 1) := by
    intro M n T ans hHalt
    obtain ⟨s0, hs0_le, hgap, _, hs0_bnd⟩ := steps_tail_moves_inv hHalt (activeSteps M n T) (Nat.le_refl _)
    rw [Nat.mul_add, Nat.mul_one]; omega
  refine ⟨fun M n T s0 d ans c0 hH hsd hr0 hnm => dwell_le_cell_cap hH hsd hr0 hnm, hmove_bnd, fun hp1 M T hcomp B => ?_⟩
  refine Classical.byContradiction fun hle => ?_
  let K_tot := ((M.q + 1) * (M.s + 3) + 1) * (B + 1)
  have ht_bnd : forall n : Nat, activeSteps M n (T n) ≤ K_tot := by
    intro n
    have hm_le : headMoveCount M n (activeSteps M n (T n)) ≤ B := by
      refine Classical.byContradiction fun hgt => hle ⟨n, by omega⟩
    have hb := hmove_bnd M n (T n) (center n) (hcomp n)
    have hmul := Nat.mul_le_mul_left ((M.q + 1) * (M.s + 3) + 1) (by omega : headMoveCount M n (activeSteps M n (T n)) + 1 ≤ B + 1)
    omega
  have hconf_box : forall n : Nat, WindowConfined M (-(K_tot : Int)) (2 * K_tot + 1) (activeSteps M n (T n)) (M.init n) := by
    intro n
    have hhead_step : forall s : Nat, s ≤ activeSteps M n (T n) -> forall cs : Cfg M, runCfg s (M.init n) = .inr cs ->
        -(s : Int) ≤ cs.head ∧ cs.head ≤ (s : Int) := by
      intro s; induction s with
      | zero => intro _ cs hcs; injection hcs with h; rw [← h]; dsimp only [Machine.init]; omega
      | succ r ih =>
        intro hr1 cs hcs
        obtain ⟨_, _, ht0_act⟩ := activeSteps_spec (hcomp n)
        obtain ⟨cr, hcr⟩ := ht0_act r (by omega); rw [run_eq_runCfg] at hcr
        have ihr := ih (by omega) cr hcr
        dsimp only [runCfg] at hcs; rw [hcr] at hcs; dsimp only [Cfg.step] at hcs
        cases hδ : M.δ cr.state (cr.tape cr.head) with
        | inl b => rw [hδ] at hcs; nomatch hcs
        | inr pad =>
          rcases pad with ⟨p, a, mv⟩; rw [hδ] at hcs; injection hcs with he; subst he
          cases mv <;> dsimp only [Move.apply] <;> omega
    intro s hs cs hcs
    have hsb := hhead_step s (by omega) cs hcs
    have := ht_bnd n; omega
  have hper : forall n : Nat, 2 ^ (K_tot + 1) ≤ n -> center (n + 2 ^ (K_tot + 1)) = center n := by
    intro n hn
    let Wb := 2 * K_tot + 1
    let Lb : Int := -(K_tot : Int)
    have hweq_init : WindowEq Lb Wb (M.init n) (M.init (n + 2 ^ (K_tot + 1))) := by
      refine ⟨rfl, rfl, fun i hi1 hi2 => ?_⟩
      dsimp only [Machine.init]
      by_cases hi0 : 0 ≤ i
      · have hik : i.toNat < K_tot + 1 := by omega
        have hpow_le : 2 ^ i.toNat ≤ 2 ^ (K_tot + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hcond1 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n := ⟨hi0, by omega⟩
        have hcond2 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n + 2 ^ (K_tot + 1) := ⟨hi0, by omega⟩
        rw [ite_eq_left hcond1, ite_eq_left hcond2]
        have htb := testBit_add_two_pow_mul (K_tot + 1) i.toNat n 1 hik
        rw [Nat.mul_one] at htb; rw [htb]
      · have hnc1 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := fun h => hi0 h.1
        have hnc2 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n + 2 ^ (K_tot + 1)) := fun h => hi0 h.1
        rw [ite_eq_right hnc1, ite_eq_right hnc2]
    let t0 := activeSteps M n (T n)
    obtain ⟨_, ht0_halt, _⟩ := activeSteps_spec (hcomp n)
    rw [run_eq_runCfg] at ht0_halt
    have hr2 := (runCfg_congr_window Lb Wb t0 hweq_init (hconf_box n)).2.1 (center n) ht0_halt
    rw [← run_eq_runCfg] at hr2
    exact (run_halted_unique hr2 (hcomp (n + 2 ^ (K_tot + 1)))).symm
  exact hp1 ⟨2 ^ (K_tot + 1), 2 ^ (K_tot + 1), Nat.two_pow_pos _, hper⟩

/-! ### 3. Right-Ray Shift Autonomy & Logarithmic Halting Compression Under `NoLeftMoveOn` -/

def stepIsLeft {M : Machine} (c : Cfg M) : Bool :=
  match M.δ c.state (c.tape c.head) with
  | .inr (_, _, .left) => true
  | _ => false

def IsNeverLeft (M : Machine) : Prop :=
  forall (q : Fin (M.q + 1)) (a : Fin (M.s + 3)) (p : Fin (M.q + 1)) (b : Fin (M.s + 3)),
    M.δ q a ≠ .inr (p, b, .left)

def NoLeftMoveOn (M : Machine) (n steps : Nat) : Prop :=
  forall s : Nat, s < steps -> forall c : Cfg M, runCfg s (M.init n) = .inr c -> stepIsLeft c = false

def bitLen : Nat -> Nat
  | 0 => 0
  | n + 1 => bitLen ((n + 1) / 2) + 1
termination_by n => n
decreasing_by omega

private theorem lt_two_pow_bitLen : forall n : Nat, n < 2 ^ bitLen n
  | 0 => by simp [bitLen]
  | n + 1 => by
    rw [bitLen]; rw [Nat.pow_succ]
    have ih := lt_two_pow_bitLen ((n + 1) / 2)
    omega
termination_by n => n
decreasing_by omega

private theorem two_pow_pred_bitLen_le : forall n : Nat, 1 ≤ n -> 2 ^ (bitLen n - 1) ≤ n
  | 0, h => by omega
  | 1, _ => by have hb1 : bitLen 1 = 1 := (by rw [bitLen]; rw [show 1 / 2 = 0 by decide, bitLen]); rw [hb1]; decide
  | n + 2, _ => by
    rw [bitLen]
    have hdiv_pos : 1 ≤ (n + 2) / 2 := by omega
    have ih := two_pow_pred_bitLen_le ((n + 2) / 2) hdiv_pos
    have hb_pos : 1 ≤ bitLen ((n + 2) / 2) := by
      have hlt := lt_two_pow_bitLen ((n + 2) / 2)
      cases hb : bitLen ((n + 2) / 2) with
      | zero => rw [hb] at hlt; change (n + 2) / 2 < 1 at hlt; omega
      | succ u => omega
    rw [show bitLen ((n + 2) / 2) + 1 - 1 = (bitLen ((n + 2) / 2) - 1) + 1 by omega, Nat.pow_succ]
    omega
termination_by n => n
decreasing_by omega

def RayShiftEq {M : Machine} (Δ : Int) (c1 c2 : Cfg M) : Prop :=
  c1.state = c2.state ∧ c2.head = c1.head + Δ ∧
  (forall i : Int, c1.head ≤ i -> c2.tape (i + Δ) = c1.tape i)

private theorem step_ray_shift {M : Machine} {Δ : Int} {c1 c2 c1' : Cfg M}
    (hr : RayShiftEq Δ c1 c2) (hnl : stepIsLeft c1 = false) (hs1 : c1.step = .inr c1') :
    c1.head ≤ c1'.head ∧ (c1'.head = c1.head ∨ c1'.head = c1.head + 1) ∧
    exists c2' : Cfg M, c2.step = .inr c2' ∧ RayShiftEq Δ c1' c2' := by
  rcases hr with ⟨hst, hhd, htp⟩
  have hcell : c2.tape c2.head = c1.tape c1.head := by rw [hhd]; exact htp c1.head (Int.le_refl _)
  dsimp only [Cfg.step] at hs1 ⊢; dsimp only [stepIsLeft] at hnl
  rw [← hst, hcell]
  cases hδ : M.δ c1.state (c1.tape c1.head) with
  | inl b => rw [hδ] at hs1; nomatch hs1
  | inr pad =>
    rcases pad with ⟨p, a, mv⟩; rw [hδ] at hs1 hnl; injection hs1 with he; subst he
    cases mv with
    | left => nomatch hnl
    | stay =>
      dsimp only [Move.apply]
      refine ⟨Int.le_refl _, Or.inl rfl, ⟨p, c2.head, fun j => if j = c2.head then a else c2.tape j⟩, rfl, ⟨rfl, hhd, fun i hi => ?_⟩⟩
      dsimp only at hi ⊢; rw [hhd]
      by_cases hih : i = c1.head
      · subst hih; rw [ite_eq_left rfl, ite_eq_left rfl]
      · have hne2 : i + Δ ≠ c1.head + Δ := by omega
        rw [ite_eq_right hne2, ite_eq_right hih, htp i hi]
    | right =>
      dsimp only [Move.apply]
      refine ⟨by omega, Or.inr rfl, ⟨p, c2.head + 1, fun j => if j = c2.head then a else c2.tape j⟩, rfl, ⟨rfl, by dsimp only; omega, fun i hi => ?_⟩⟩
      dsimp only at hi ⊢; rw [hhd]
      have hne1 : i ≠ c1.head := by omega
      have hne2 : i + Δ ≠ c1.head + Δ := by omega
      rw [ite_eq_right hne2, ite_eq_right hne1, htp i (by omega)]

private theorem runCfg_ray_shift {M : Machine} (Δ : Int) :
    forall (p : Nat) {c1 c2 c1' : Cfg M},
      RayShiftEq Δ c1 c2 ->
      (forall r : Nat, r < p -> forall cr : Cfg M, runCfg r c1 = .inr cr -> stepIsLeft cr = false) ->
      runCfg p c1 = .inr c1' ->
      c1.head ≤ c1'.head ∧ exists c2' : Cfg M, runCfg p c2 = .inr c2' ∧ RayShiftEq Δ c1' c2'
  | 0, c1, c2, c1', hr, _, hp1 => by
    injection hp1 with he; subst he; exact ⟨Int.le_refl _, c2, rfl, hr⟩
  | k + 1, c1, c2, c1', hr, hnl, hp1 => by
    dsimp only [runCfg] at hp1 ⊢
    cases hrk : runCfg k c1 with
    | inl b => rw [hrk] at hp1; nomatch hp1
    | inr ck1 =>
      rw [hrk] at hp1
      obtain ⟨hle_k, ck2, hrk2, hr_k⟩ := runCfg_ray_shift Δ k hr (fun r hrlt => hnl r (by omega)) hrk
      rw [hrk2]
      obtain ⟨hle_step, _, c2', hs2, hr_next⟩ := step_ray_shift hr_k (hnl k (by omega) ck1 hrk) hp1
      exact ⟨by omega, c2', hs2, hr_next⟩

private theorem ray_shift_cycle_never_halts {M : Machine} {Δ : Int} {p : Nat} {c1 c2 : Cfg M}
    (hrp : runCfg p c1 = .inr c2) (hr : RayShiftEq Δ c1 c2)
    (hnl : forall r : Nat, r < p -> forall cr : Cfg M, runCfg r c1 = .inr cr -> stepIsLeft cr = false) :
    forall m : Nat, exists cm : Cfg M, runCfg (m * p) c1 = .inr cm ∧ RayShiftEq ((m : Int) * Δ) c1 cm
  | 0 => by rw [Nat.zero_mul]; exact ⟨c1, rfl, rfl, by simp, fun i _ => by simp⟩
  | m + 1 => by
    obtain ⟨cm, hrm, hrm_eq⟩ := ray_shift_cycle_never_halts hrp hr hnl m
    rw [show (m + 1) * p = m * p + p by rw [Nat.add_mul, Nat.one_mul], runCfg_add_inr hrm p]
    obtain ⟨_, cm', hrm', hr_step⟩ := runCfg_ray_shift ((m : Int) * Δ) p hrm_eq hnl hrp
    have hm1_cast : (((m + 1 : Nat) : Int) * Δ) = (m : Int) * Δ + Δ := by
      rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, Int.add_mul, Int.one_mul]
    refine ⟨cm', hrm', hr.1.trans hr_step.1, ?_, fun i hi => ?_⟩
    · rw [hr_step.2.1, hr.2.1, hm1_cast]; omega
    · have h1 : cm'.tape (i + Δ + (m : Int) * Δ) = c2.tape (i + Δ) := hr_step.2.2 (i + Δ) (by rw [hr.2.1]; omega)
      have h2 : c2.tape (i + Δ) = c1.tape i := hr.2.2 i hi
      have hidx : i + (((m + 1 : Nat) : Int) * Δ) = i + Δ + (m : Int) * Δ := by rw [hm1_cast]; omega
      rw [hidx, h1, h2]

private theorem noLeft_step_head_bounds {M : Machine} {n : Nat} {t0 : Nat} (hnl : NoLeftMoveOn M n t0)
    (ht0_act : forall s, s < t0 -> exists c, M.run n s = .inr c) :
    forall s : Nat, s < t0 -> forall cs : Cfg M, runCfg s (M.init n) = .inr cs ->
      0 ≤ cs.head ∧
      (forall r : Nat, s ≤ r -> r < t0 -> forall cr : Cfg M, runCfg r (M.init n) = .inr cr -> cs.head ≤ cr.head) ∧
      (forall i : Int, cs.head < i -> cs.tape i = (M.init n).tape i) := by
  have hstep1 : forall s : Nat, s + 1 < t0 -> forall c1 c2 : Cfg M,
      runCfg s (M.init n) = .inr c1 -> runCfg (s + 1) (M.init n) = .inr c2 ->
      (c2.head = c1.head ∨ c2.head = c1.head + 1) ∧ (forall i, c1.head < i -> c2.tape i = c1.tape i) := by
    intro s hs1 c1 c2 hc1 hc2
    dsimp only [runCfg] at hc2; rw [hc1] at hc2
    have hnl_s := hnl s (by omega) c1 hc1
    dsimp only [Cfg.step] at hc2; dsimp only [stepIsLeft] at hnl_s
    cases hδ : M.δ c1.state (c1.tape c1.head) with
    | inl b => rw [hδ] at hc2; nomatch hc2
    | inr pad =>
      rcases pad with ⟨p, a, mv⟩; rw [hδ] at hc2 hnl_s; injection hc2 with he; subst he
      cases mv with
      | left => nomatch hnl_s
      | stay => exact ⟨Or.inl rfl, fun i hi => ite_eq_right (by omega)⟩
      | right => exact ⟨Or.inr rfl, fun i hi => ite_eq_right (by omega)⟩
  have hbase : forall s : Nat, s < t0 -> forall cs : Cfg M, runCfg s (M.init n) = .inr cs ->
      0 ≤ cs.head ∧ (forall i : Int, cs.head < i -> cs.tape i = (M.init n).tape i) := by
    intro s; induction s with
    | zero => intro _ cs hcs; injection hcs with h; rw [← h]; exact ⟨Int.le_refl 0, fun _ _ => rfl⟩
    | succ m ih =>
      intro hm1 cs hcs
      obtain ⟨cm, hcm⟩ := ht0_act m (by omega); rw [run_eq_runCfg] at hcm
      obtain ⟨hm0, htp_m⟩ := ih (by omega) cm hcm
      obtain ⟨hmv_eq, htp_step⟩ := hstep1 m hm1 cm cs hcm hcs
      refine ⟨by rcases hmv_eq with h | h <;> omega, fun i hi => ?_⟩
      have hcm_lt : cm.head < i := by rcases hmv_eq with h | h <;> omega
      rw [htp_step i hcm_lt, htp_m i hcm_lt]
  intro s hs cs hcs
  obtain ⟨h0, htp⟩ := hbase s hs cs hcs
  refine ⟨h0, fun r hsr hrt cr hcr => ?_, htp⟩
  have hd : forall d : Nat, s + d < t0 -> forall cd : Cfg M, runCfg (s + d) (M.init n) = .inr cd -> cs.head ≤ cd.head := by
    intro d; induction d with
    | zero => intro _ cd hcd; rw [Nat.add_zero, hcs] at hcd; injection hcd with h; rw [← h]; exact Int.le_refl _
    | succ u ihu =>
      intro hsu cd hcd
      obtain ⟨cu, hcu⟩ := ht0_act (s + u) (by omega); rw [run_eq_runCfg] at hcu
      have hle_u := ihu (by omega) cu hcu
      rw [show s + (u + 1) = (s + u) + 1 by omega] at hcd
      obtain ⟨hmv_u, _⟩ := hstep1 (s + u) hsu cu cd hcu hcd
      rcases hmv_u with h | h <;> omega
  have hr_eq := hd (r - s) (by omega) cr (by rwa [show s + (r - s) = r by omega])
  exact hr_eq

def firstHitGo (p : Nat -> Bool) : Nat -> Nat -> Nat
  | cur, 0 => cur
  | cur, r + 1 => if p cur then cur else firstHitGo p (cur + 1) r

private theorem firstHitGo_eq (p : Nat -> Bool) (sk : Nat) :
    forall (cur rem : Nat), cur ≤ sk -> sk < cur + rem ->
      p sk = true -> (forall j : Nat, cur ≤ j -> j < sk -> p j = false) ->
      firstHitGo p cur rem = sk
  | _, 0, h1, h2, _, _ => by omega
  | cur, r + 1, h1, h2, hsk, hprev => by
    dsimp only [firstHitGo]
    by_cases hcs : cur = sk
    · rw [hcs, hsk, ite_eq_left rfl]
    · have hpf : p cur = false := hprev cur (Nat.le_refl _) (by omega)
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      exact firstHitGo_eq p sk (cur + 1) r (by omega) (by omega) hsk (fun j hj1 hj2 => hprev j (by omega) hj2)

/-- Any halting run on input `n` that never executes a `.left` move (`NoLeftMoveOn`) already
halts within `(bitLen n + M.q + 1) * ((M.q + 1) * (M.s + 3))` steps; hence every `IsNeverLeft`
machine computing `f` in arbitrary time `T` automatically computes `f` in `O(bitLen n)` time. -/
theorem no_left_move_logarithmic_time_compression :
    (forall (M : Machine) (n T : Nat) (ans : Bool),
      M.run n T = .inl ans ->
      NoLeftMoveOn M n (activeSteps M n T) ->
      activeSteps M n T ≤ (bitLen n + M.q + 1) * ((M.q + 1) * (M.s + 3))) ∧
    (forall (M : Machine) (f : Nat -> Bool) (T : Nat -> Nat),
      IsNeverLeft M -> Computes M f T ->
      Computes M f (fun n => (bitLen n + M.q + 1) * ((M.q + 1) * (M.s + 3)))) := by
  have hcomp_main : forall (M : Machine) (n T : Nat) (ans : Bool),
      M.run n T = .inl ans ->
      NoLeftMoveOn M n (activeSteps M n T) ->
      activeSteps M n T ≤ (bitLen n + M.q + 1) * ((M.q + 1) * (M.s + 3)) := by
    intro M n T ans hHalt hnl
    obtain ⟨_, ht0_halt, ht0_act⟩ := activeSteps_spec hHalt
    let t0 := activeSteps M n T
    let K1 := (M.q + 1) * (M.s + 3)
    by_cases ht0_zero : t0 = 0
    · dsimp only [t0] at ht0_zero; rw [ht0_zero]; exact Nat.zero_le _
    · have ht0_pos : 1 ≤ t0 := by omega
      have hbnds := noLeft_step_head_bounds hnl ht0_act
      obtain ⟨c_last, hc_last⟩ := ht0_act (t0 - 1) (by omega); rw [run_eq_runCfg] at hc_last
      have hlast_nonneg := (hbnds (t0 - 1) (by omega) c_last hc_last).1
      let H_max := c_last.head.toNat
      have hH_eq : (H_max : Int) = c_last.head := by omega
      have hstep_le1 : forall s : Nat, s + 1 < t0 -> forall c1 c2 : Cfg M,
          runCfg s (M.init n) = .inr c1 -> runCfg (s + 1) (M.init n) = .inr c2 -> c2.head ≤ c1.head + 1 := by
        intro s hs1 c1 c2 hc1 hc2; dsimp only [runCfg] at hc2; rw [hc1] at hc2
        have hnl_s := hnl s (by omega) c1 hc1; dsimp only [Cfg.step] at hc2; dsimp only [stepIsLeft] at hnl_s
        cases hδ : M.δ c1.state (c1.tape c1.head) with
        | inl b => rw [hδ] at hc2; nomatch hc2
        | inr pad =>
          rcases pad with ⟨p, a, mv⟩; rw [hδ] at hc2 hnl_s; injection hc2 with he; subst he
          cases mv <;> simp [Move.apply] at hnl_s ⊢ <;> omega
      have hfirst : forall h : Nat, h ≤ H_max ->
          exists sf : Nat, sf < t0 ∧ (forall cf : Cfg M, runCfg sf (M.init n) = .inr cf ->
            cf.head = (h : Int) ∧ (forall i : Int, (h : Int) ≤ i -> cf.tape i = (M.init n).tape i)) ∧
            (forall r : Nat, r < sf -> forall cr : Cfg M, runCfg r (M.init n) = .inr cr -> cr.head < (h : Int)) ∧
            sf ≤ h * K1 := by
        intro h; induction h with
        | zero =>
          intro _; refine ⟨0, ht0_pos, fun cf hcf => ?_, fun _ hr => by omega, Nat.zero_le _⟩
          injection hcf with he; rw [← he]; exact ⟨rfl, fun _ _ => rfl⟩
        | succ u ihu =>
          intro hu1
          obtain ⟨sf0, hsf0_lt, hsf0_cfg, hsf0_lt_hd, hsf0_bnd⟩ := ihu (by omega)
          have hex_cross : exists d : Nat, sf0 + d < t0 ∧
              (forall cd : Cfg M, runCfg (sf0 + d) (M.init n) = .inr cd -> ((u + 1 : Nat) : Int) ≤ cd.head) ∧
              (forall r : Nat, r < d -> forall cr : Cfg M, runCfg (sf0 + r) (M.init n) = .inr cr -> cr.head < ((u + 1 : Nat) : Int)) := by
            have h_end : sf0 + ((t0 - 1) - sf0) < t0 ∧ ((u + 1 : Nat) : Int) ≤ c_last.head := ⟨by omega, by omega⟩
            have hscan : forall rem : Nat, sf0 + rem < t0 ->
                (exists c_rem, runCfg (sf0 + rem) (M.init n) = .inr c_rem ∧ ((u + 1 : Nat) : Int) ≤ c_rem.head) ->
                exists d : Nat, d ≤ rem ∧
                  (forall cd, runCfg (sf0 + d) (M.init n) = .inr cd -> ((u + 1 : Nat) : Int) ≤ cd.head) ∧
                  (forall r, r < d -> forall cr, runCfg (sf0 + r) (M.init n) = .inr cr -> cr.head < ((u + 1 : Nat) : Int)) := by
              intro rem; induction rem with
              | zero =>
                intro _ ⟨c0, hc0, hge0⟩; refine ⟨0, Nat.le_refl 0, fun cd hcd => ?_, fun _ hr => by omega⟩
                rw [hc0] at hcd; injection hcd with he; rwa [← he]
              | succ v ihv =>
                intro hv_lt ⟨cv1, hcv1, _⟩
                obtain ⟨cv, hcv⟩ := ht0_act (sf0 + v) (by omega); rw [run_eq_runCfg] at hcv
                by_cases hge_v : ((u + 1 : Nat) : Int) ≤ cv.head
                · obtain ⟨d, hd_le, hd1, hd2⟩ := ihv (by omega) ⟨cv, hcv, hge_v⟩
                  exact ⟨d, by omega, hd1, hd2⟩
                · refine ⟨v + 1, Nat.le_refl _, fun cd hcd => ?_, fun r hrv cr hcr => ?_⟩
                  · rw [hcv1] at hcd; injection hcd with he; rwa [← he]
                  · have hmono := (hbnds (sf0 + r) (by omega) cr hcr).2.1 (sf0 + v) (by omega) (by omega) cv hcv
                    omega
            obtain ⟨d, hd_le, hd1, hd2⟩ := hscan ((t0 - 1) - sf0) h_end.1 ⟨c_last, by rwa [show sf0 + ((t0 - 1) - sf0) = t0 - 1 by omega], h_end.2⟩
            exact ⟨d, by omega, hd1, hd2⟩
          obtain ⟨d, hsd_lt, hd_ge, hd_lt⟩ := hex_cross
          obtain ⟨cf0, hcf0⟩ := ht0_act sf0 hsf0_lt; rw [run_eq_runCfg] at hcf0
          have hd_pos : 1 ≤ d := by
            have heq_u := (hsf0_cfg cf0 hcf0).1
            by_cases hd0 : d = 0
            · subst hd0; have hge := hd_ge cf0 (by rwa [Nat.add_zero]); omega
            · omega
          have hd_le_K1 : d ≤ K1 := by
            refine Classical.byContradiction fun hgt_d => ?_
            let K_c := configSpaceCard M 1
            have hKc_eq : K_c = K1 := by dsimp only [K_c, configSpaceCard, K1]; rw [Nat.pow_one, Nat.mul_one]
            have hKc_pos : 1 ≤ K_c := by rw [hKc_eq]; exact Nat.mul_pos (by omega) (by omega)
            let cfgU : Nat -> Cfg M := fun r => match runCfg (sf0 + r) (M.init n) with | .inr c => c | .inl _ => cf0
            have hcfgU : forall r, r < d -> runCfg (sf0 + r) (M.init n) = .inr (cfgU r) ∧ cf0.head ≤ (cfgU r).head ∧ (cfgU r).head < cf0.head + 1 := by
              intro r hrd
              obtain ⟨cr, hcr⟩ := ht0_act (sf0 + r) (by omega); rw [run_eq_runCfg] at hcr
              have hge_u := (hbnds sf0 hsf0_lt cf0 hcf0).2.1 (sf0 + r) (by omega) (by omega) cr hcr
              have hlt_u1 := hd_lt r hrd cr hcr
              have hequ := (hsf0_cfg cf0 hcf0).1
              dsimp only [cfgU]; rw [hcr]; dsimp only; exact ⟨rfl, by omega, by omega⟩
            let codeU : Nat -> Fin K_c := fun r =>
              if hr : r < d then packWindowCfg cf0.head (cfgU r) (hcfgU r hr).2.1 (hcfgU r hr).2.2 else ⟨0, by omega⟩
            obtain ⟨a, b, hab, hbKc, hceq⟩ := fin_pigeonhole codeU
            have ha_lt : a < d := by omega
            have hb_lt : b < d := by omega
            dsimp only [codeU] at hceq; simp only [ha_lt, hb_lt, ↓reduceDIte] at hceq
            have hweq := packWindowCfg_inj cf0.head hceq
            let p := b - a
            have hp_pos : 1 ≤ p := by omega
            have hra := (hcfgU a ha_lt).1
            have hrb := (hcfgU b hb_lt).1
            have hap : runCfg (sf0 + a + p) (M.init n) = runCfg p (cfgU a) := runCfg_add_inr hra p
            rw [show sf0 + a + p = sf0 + b by omega, hrb] at hap
            have hconf_p : WindowConfined M cf0.head 1 p (cfgU a) := by
              intro r hr cr hcr
              have htot : runCfg (sf0 + (a + r)) (M.init n) = .inr cr := by
                rw [show sf0 + (a + r) = (sf0 + a) + r by omega, runCfg_add_inr hra r]; exact hcr
              obtain ⟨hr_tot, h1, h2⟩ := hcfgU (a + r) (by omega)
              rw [hr_tot] at htot; injection htot with he; subst he; exact ⟨h1, h2⟩
            obtain ⟨cm, hloop, _⟩ := window_cycle_never_halts hconf_p hap.symm hweq t0
            have hbig : runCfg ((sf0 + a) + t0 * p) (M.init n) = .inr cm := by
              rw [runCfg_add_inr hra (t0 * p)]; exact hloop
            have hle_t0 : t0 ≤ (sf0 + a) + t0 * p := by have := Nat.mul_le_mul_left t0 hp_pos; omega
            have hhalt_big := Machine.run_add ht0_halt (((sf0 + a) + t0 * p) - t0)
            rw [show t0 + (((sf0 + a) + t0 * p) - t0) = (sf0 + a) + t0 * p by omega, run_eq_runCfg, hbig] at hhalt_big
            nomatch hhalt_big
          refine ⟨sf0 + d, hsd_lt, fun cf hcf => ?_, fun r hr cr hcr => ?_, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
          · obtain ⟨cprev, hcprev⟩ := ht0_act (sf0 + (d - 1)) (by omega); rw [run_eq_runCfg] at hcprev
            have hlt_prev := hd_lt (d - 1) (by omega) cprev hcprev
            have hstep_b := hstep_le1 (sf0 + (d - 1)) (by omega) cprev cf hcprev (by rwa [show sf0 + (d - 1) + 1 = sf0 + d by omega])
            have hge_cf := hd_ge cf hcf
            have hhd_cf : cf.head = ((u + 1 : Nat) : Int) := by omega
            refine ⟨hhd_cf, fun i hi => ?_⟩
            by_cases hi_eq : i = ((u + 1 : Nat) : Int)
            · subst hi_eq
              have htp_prev := (hbnds (sf0 + (d - 1)) (by omega) cprev hcprev).2.2 ((u + 1 : Nat) : Int) hlt_prev
              have hprev_cf : cf.tape ((u + 1 : Nat) : Int) = cprev.tape ((u + 1 : Nat) : Int) := by
                have h1 : sf0 + d = (sf0 + (d - 1)) + 1 := by omega
                rw [h1] at hcf; dsimp only [runCfg] at hcf; rw [hcprev] at hcf; dsimp only [Cfg.step] at hcf
                cases hδ : M.δ cprev.state (cprev.tape cprev.head) with
                | inl b => rw [hδ] at hcf; nomatch hcf
                | inr pad =>
                  rcases pad with ⟨p, a, mv⟩; rw [hδ] at hcf; injection hcf with he; subst he
                  exact ite_eq_right (by omega)
              rw [hprev_cf, htp_prev]
            · exact (hbnds (sf0 + d) hsd_lt cf hcf).2.2 i (by omega)
          · by_cases hrsf : r < sf0
            · have hlt0 := hsf0_lt_hd r hrsf cr hcr; omega
            · have := hd_lt (r - sf0) (by omega) cr (by rwa [show sf0 + (r - sf0) = r by omega]); omega
      obtain ⟨sfM, hsfM_lt, hsfM_cfg, _, hsfM_bnd⟩ := hfirst H_max (Nat.le_refl _)
      obtain ⟨cfM, hcfM⟩ := ht0_act sfM hsfM_lt; rw [run_eq_runCfg] at hcfM
      have htail_le : t0 - sfM ≤ K1 := by
        refine Classical.byContradiction fun hgt_t => ?_
        let K_c := configSpaceCard M 1
        have hKc_eq : K_c = K1 := by dsimp only [K_c, configSpaceCard, K1]; rw [Nat.pow_one, Nat.mul_one]
        have hKc_pos : 1 ≤ K_c := by rw [hKc_eq]; exact Nat.mul_pos (by omega) (by omega)
        let dM := t0 - sfM
        let cfgM : Nat -> Cfg M := fun r => match runCfg (sfM + r) (M.init n) with | .inr c => c | .inl _ => cfM
        have hcfgM : forall r, r < dM -> runCfg (sfM + r) (M.init n) = .inr (cfgM r) ∧ cfM.head ≤ (cfgM r).head ∧ (cfgM r).head < cfM.head + 1 := by
          intro r hrd
          obtain ⟨cr, hcr⟩ := ht0_act (sfM + r) (by omega); rw [run_eq_runCfg] at hcr
          have hge_M := (hbnds sfM hsfM_lt cfM hcfM).2.1 (sfM + r) (by omega) (by omega) cr hcr
          have hle_M := (hbnds (sfM + r) (by omega) cr hcr).2.1 (t0 - 1) (by omega) (by omega) c_last hc_last
          have heqM := (hsfM_cfg cfM hcfM).1
          dsimp only [cfgM]; rw [hcr]; dsimp only; exact ⟨rfl, by omega, by omega⟩
        let codeM : Nat -> Fin K_c := fun r =>
          if hr : r < dM then packWindowCfg cfM.head (cfgM r) (hcfgM r hr).2.1 (hcfgM r hr).2.2 else ⟨0, by omega⟩
        obtain ⟨a, b, hab, hbKc, hceq⟩ := fin_pigeonhole codeM
        have ha_lt : a < dM := by omega
        have hb_lt : b < dM := by omega
        dsimp only [codeM] at hceq; simp only [ha_lt, hb_lt, ↓reduceDIte] at hceq
        have hweq := packWindowCfg_inj cfM.head hceq
        let p := b - a
        have hp_pos : 1 ≤ p := by omega
        have hra := (hcfgM a ha_lt).1
        have hrb := (hcfgM b hb_lt).1
        have hap : runCfg (sfM + a + p) (M.init n) = runCfg p (cfgM a) := runCfg_add_inr hra p
        rw [show sfM + a + p = sfM + b by omega, hrb] at hap
        have hconf_p : WindowConfined M cfM.head 1 p (cfgM a) := by
          intro r hr cr hcr
          have htot : runCfg (sfM + (a + r)) (M.init n) = .inr cr := by
            rw [show sfM + (a + r) = (sfM + a) + r by omega, runCfg_add_inr hra r]; exact hcr
          obtain ⟨hr_tot, h1, h2⟩ := hcfgM (a + r) (by omega)
          rw [hr_tot] at htot; injection htot with he; subst he; exact ⟨h1, h2⟩
        obtain ⟨cm, hloop, _⟩ := window_cycle_never_halts hconf_p hap.symm hweq t0
        have hbig : runCfg ((sfM + a) + t0 * p) (M.init n) = .inr cm := by
          rw [runCfg_add_inr hra (t0 * p)]; exact hloop
        have hle_t0 : t0 ≤ (sfM + a) + t0 * p := by have := Nat.mul_le_mul_left t0 hp_pos; omega
        have hhalt_big := Machine.run_add ht0_halt (((sfM + a) + t0 * p) - t0)
        rw [show t0 + (((sfM + a) + t0 * p) - t0) = (sfM + a) + t0 * p by omega, run_eq_runCfg, hbig] at hhalt_big
        nomatch hhalt_big
      have ht0_bnd : t0 ≤ (H_max + 1) * K1 := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hH_le : H_max ≤ bitLen n + M.q := by
        refine Classical.byContradiction fun hgt_H => ?_
        let bL := bitLen n
        have hblank_ge : forall i : Int, (bL : Int) ≤ i -> (M.init n).tape i = ⟨0, by omega⟩ := by
          intro i hi; dsimp only [Machine.init]
          have hlt_pow := lt_two_pow_bitLen n
          have hpow_ge : 2 ^ bitLen n ≤ 2 ^ i.toNat := Nat.pow_le_pow_right (by omega) (by dsimp only [bL] at hi; omega)
          have hnc : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := fun ⟨_, hle⟩ => by omega
          rw [ite_eq_right hnc]
        let hitPred : Nat -> Nat -> Bool := fun k s =>
          match runCfg s (M.init n) with
          | .inr c => decide (((bL + k : Nat) : Int) ≤ c.head)
          | .inl _ => false
        let arrIdx : Nat -> Nat := fun k => firstHitGo (hitPred k) 0 t0
        have harr_spec : forall k : Nat, k ≤ M.q + 1 ->
            arrIdx k < t0 ∧ exists ck : Cfg M, runCfg (arrIdx k) (M.init n) = .inr ck ∧
              ck.head = ((bL + k : Nat) : Int) ∧
              (forall i : Int, ((bL + k : Nat) : Int) ≤ i -> ck.tape i = ⟨0, by omega⟩) := by
          intro k hk
          obtain ⟨sk, hsk_lt, hsk_cfg, hsk_prev, _⟩ := hfirst (bL + k) (by dsimp only [bL]; omega)
          obtain ⟨ck, hck⟩ := ht0_act sk hsk_lt; rw [run_eq_runCfg] at hck
          obtain ⟨hhd_k, htp_k⟩ := hsk_cfg ck hck
          have heq_idx : arrIdx k = sk := by
            refine firstHitGo_eq (hitPred k) sk 0 t0 (Nat.zero_le _) (by omega) ?_ (fun j _ hj => ?_)
            · dsimp only [hitPred]; rw [hck]; exact decide_eq_true (by omega)
            · obtain ⟨cj, hcj⟩ := ht0_act j (by omega); rw [run_eq_runCfg] at hcj
              dsimp only [hitPred]; rw [hcj]; exact decide_eq_false (by have := hsk_prev j hj cj hcj; omega)
          rw [heq_idx]
          refine ⟨hsk_lt, ck, hck, hhd_k, fun i hi => ?_⟩
          rw [htp_k i hi, hblank_ge i (by omega)]
        let arrState : Nat -> Fin (M.q + 1) := fun k =>
          match runCfg (arrIdx k) (M.init n) with | .inr c => c.state | .inl _ => ⟨0, Nat.succ_pos _⟩
        obtain ⟨k1, k2, hk12, hk2_le, hst_eq⟩ := fin_pigeonhole arrState
        obtain ⟨hs1_lt, c1, hc1, hhd1, htp1⟩ := harr_spec k1 (by omega)
        obtain ⟨hs2_lt, c2, hc2, hhd2, htp2⟩ := harr_spec k2 hk2_le
        dsimp only [arrState] at hst_eq; rw [hc1, hc2] at hst_eq
        have hs12_lt : arrIdx k1 < arrIdx k2 := by
          refine Classical.byContradiction fun hge => ?_
          have hmono := (hbnds (arrIdx k2) hs2_lt c2 hc2).2.1 (arrIdx k1) (by omega) hs1_lt c1 hc1
          omega
        let p := arrIdx k2 - arrIdx k1
        have hp_pos : 1 ≤ p := by omega
        let Δ : Int := ((k2 - k1 : Nat) : Int)
        have hr_shift : RayShiftEq Δ c1 c2 := by
          refine ⟨hst_eq, by dsimp only [Δ]; omega, fun i hi => ?_⟩
          rw [htp2 (i + Δ) (by dsimp only [Δ]; omega), htp1 i (by omega)]
        have hap : runCfg (arrIdx k1 + p) (M.init n) = runCfg p c1 := runCfg_add_inr hc1 p
        rw [show arrIdx k1 + p = arrIdx k2 by omega, hc2] at hap
        have hnl_c1 : forall r : Nat, r < p -> forall cr : Cfg M, runCfg r c1 = .inr cr -> stepIsLeft cr = false := by
          intro r hr cr hcr
          have htot : runCfg (arrIdx k1 + r) (M.init n) = .inr cr := by rw [runCfg_add_inr hc1 r]; exact hcr
          exact hnl (arrIdx k1 + r) (by omega) cr htot
        obtain ⟨cm, hloop, _⟩ := ray_shift_cycle_never_halts hap.symm hr_shift hnl_c1 t0
        have hbig : runCfg (arrIdx k1 + t0 * p) (M.init n) = .inr cm := by
          rw [runCfg_add_inr hc1 (t0 * p)]; exact hloop
        have hle_t0 : t0 ≤ arrIdx k1 + t0 * p := by have := Nat.mul_le_mul_left t0 hp_pos; omega
        have hhalt_big := Machine.run_add ht0_halt ((arrIdx k1 + t0 * p) - t0)
        rw [show t0 + ((arrIdx k1 + t0 * p) - t0) = arrIdx k1 + t0 * p by omega, run_eq_runCfg, hbig] at hhalt_big
        nomatch hhalt_big
      have hmul_le := Nat.mul_le_mul_right K1 (by omega : H_max + 1 ≤ bitLen n + M.q + 1)
      dsimp only [t0, K1] at ht0_bnd hmul_le ⊢; omega
  refine ⟨hcomp_main, fun M f T hnever hcomp n => ?_⟩
  have hnl_n : NoLeftMoveOn M n (activeSteps M n (T n)) := by
    intro s _ cs _; dsimp only [stepIsLeft]
    cases hδ : M.δ cs.state (cs.tape cs.head) with
    | inl _ => rfl
    | inr pad =>
      rcases pad with ⟨p, a, mv⟩; cases mv with
      | left => exact absurd hδ (hnever cs.state (cs.tape cs.head) p a)
      | stay => rfl
      | right => rfl
  have hle_log := hcomp_main M n (T n) (f n) (hcomp n) hnl_n
  obtain ⟨_, ht0_halt, _⟩ := activeSteps_spec (hcomp n)
  have hadd := Machine.run_add ht0_halt ((bitLen n + M.q + 1) * ((M.q + 1) * (M.s + 3)) - activeSteps M n (T n))
  rwa [Nat.add_sub_cancel' hle_log] at hadd

/-! ### 4. Sub-Polynomial Growth of `O(bitLen n)` & Left-Move Necessity Under `Problem3` -/

private theorem mul_pow_eq (a b : Nat) : forall k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow_eq a b k]
    rw [Nat.mul_assoc, Nat.mul_assoc]; congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (b ^ k) a, Nat.mul_assoc]

private theorem pow_four_eq_two : forall k : Nat, 4 ^ k = 2 ^ (2 * k)
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, pow_four_eq_two k, show 2 * (k + 1) = (2 * k) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega

private theorem lin_le_two_pow_from_five : forall m : Nat, 5 ≤ m -> 2 * m + 2 ≤ 2 ^ m := by
  intro m hm
  have haux : forall d : Nat, 2 * (5 + d) + 2 ≤ 2 ^ (5 + d) := by
    intro d; induction d with
    | zero => decide
    | succ u ih => rw [show 5 + (u + 1) = (5 + u) + 1 by omega, Nat.pow_succ]; omega
  simpa [show 5 + (m - 5) = m by omega] using haux (m - 5)

private theorem poly_le_two_pow : forall k : Nat, exists M0 : Nat, forall m : Nat, M0 ≤ m -> (2 * m + 2) ^ k ≤ 2 ^ m
  | 0 => ⟨0, fun m _ => by simp; exact Nat.two_pow_pos m⟩
  | k + 1 => by
    obtain ⟨Mk, hMk⟩ := poly_le_two_pow k
    let B := 3 * (2 * k + 7 + Mk)
    refine ⟨B, fun m hm => ?_⟩
    let q := m / 3
    have hq_ge : 2 * k + 7 + Mk ≤ q := by dsimp only [q, B] at hm ⊢; omega
    have h1 : 4 ^ (k + 1) ≤ 2 ^ q := by rw [pow_four_eq_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (2 * q + 2) ^ k ≤ 2 ^ q := hMk q (by omega)
    have h3 : 2 * q + 2 ≤ 2 ^ q := lin_le_two_pow_from_five q (by omega)
    have hm_le : 2 * m + 2 ≤ 4 * (2 * q + 2) := by dsimp only [q]; omega
    have hp1 : (2 * m + 2) ^ (k + 1) ≤ (4 * (2 * q + 2)) ^ (k + 1) := Nat.pow_le_pow_left hm_le (k + 1)
    rw [mul_pow_eq, Nat.pow_succ (2 * q + 2) k] at hp1
    have hp2 : 4 ^ (k + 1) * ((2 * q + 2) ^ k * (2 * q + 2)) ≤ 2 ^ q * (2 ^ q * 2 ^ q) :=
      Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
    have h3q : 2 ^ q * (2 ^ q * 2 ^ q) = 2 ^ (q + (q + q)) := by rw [← Nat.pow_add, ← Nat.pow_add]
    have hp3 : 2 ^ (q + (q + q)) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by dsimp only [q]; omega)
    omega

private theorem log_bound_eventually_subpoly (C K k : Nat) :
    exists N : Nat, forall n : Nat, N ≤ n -> ((bitLen n + C) * K) ^ k ≤ n := by
  obtain ⟨M2k, hM2k⟩ := poly_le_two_pow (2 * k)
  let m_min := M2k + C + K + 1
  refine ⟨2 ^ m_min + 1, fun n hn => ?_⟩
  have hp_min := Nat.two_pow_pos m_min
  have hn_pos : 1 ≤ n := by omega
  let m := bitLen n - 1
  have hm_ge : m_min ≤ m := by
    have hlt := lt_two_pow_bitLen n
    have hm_lt : m_min < bitLen n := by
      refine Classical.byContradiction fun hle => ?_
      have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show bitLen n ≤ m_min by omega)
      omega
    dsimp only [m]; omega
  have hbit_eq : bitLen n = m + 1 := by dsimp only [m]; omega
  have hbase_le : (bitLen n + C) * K ≤ (2 * m + 2) ^ 2 := by
    rw [hbit_eq, Nat.pow_two]
    have hA : m + 1 + C ≤ 2 * m + 2 := by dsimp only [m_min] at hm_ge; omega
    have hB : K ≤ 2 * m + 2 := by dsimp only [m_min] at hm_ge; omega
    exact Nat.mul_le_mul hA hB
  have hpow_le : ((bitLen n + C) * K) ^ k ≤ ((2 * m + 2) ^ 2) ^ k := Nat.pow_le_pow_left hbase_le k
  have hpow_mul : forall (x r : Nat), (x ^ 2) ^ r = x ^ (2 * r) := by
    intro x r; induction r with
    | zero => rfl
    | succ u ih =>
      rw [Nat.pow_succ (x ^ 2) u, ih, show 2 * (u + 1) = (2 * u) + 1 + 1 by omega,
          Nat.pow_succ x (2 * u + 1), Nat.pow_succ x (2 * u), Nat.pow_two, Nat.mul_assoc]
  rw [hpow_mul] at hpow_le
  have h2m : (2 * m + 2) ^ (2 * k) ≤ 2 ^ m := hM2k m (by dsimp only [m_min] at hm_ge; omega)
  have hm_n : 2 ^ m ≤ n := two_pow_pred_bitLen_le n hn_pos
  omega

/-- Under `Problem3Robust` (and hence also under `Problem3Verbal` and `Problem3`), every
Turing machine `(M, T)` computing `center` (for any arbitrary recursive bound `T`) must
execute `.left` head moves on infinitely many inputs `n`; in particular, no `IsNeverLeft`
machine computes `center` within any time bound `T`. -/
theorem problem3_requires_infinitely_many_left_moves :
    (Problem3Robust -> forall (M : Machine) (T : Nat -> Nat), Computes M center T ->
      forall N0 : Nat, exists n : Nat, N0 ≤ n ∧ ¬ NoLeftMoveOn M n (activeSteps M n (T n))) ∧
    (Problem3Robust -> forall (M : Machine) (T : Nat -> Nat), IsNeverLeft M -> ¬ Computes M center T) ∧
    (Problem3 -> forall (M : Machine) (T : Nat -> Nat), IsNeverLeft M -> ¬ Computes M center T) := by
  have hinf : Problem3Robust -> forall (M : Machine) (T : Nat -> Nat), Computes M center T ->
      forall N0 : Nat, exists n : Nat, N0 ≤ n ∧ ¬ NoLeftMoveOn M n (activeSteps M n (T n)) := by
    intro hp3r M T hcomp N0
    refine Classical.byContradiction fun hnone => ?_
    have hnl_from : forall n : Nat, N0 ≤ n -> NoLeftMoveOn M n (activeSteps M n (T n)) := fun n hn =>
      Classical.byContradiction fun hnot => hnone ⟨n, hn, hnot⟩
    let K1 := (M.q + 1) * (M.s + 3)
    let T_fast : Nat -> Nat := fun n => if n < N0 then T n else (bitLen n + M.q + 1) * K1
    have hcomp_fast : Computes M center T_fast := fun n => by
      dsimp only [T_fast]
      by_cases hn : n < N0
      · rw [ite_eq_left hn]; exact hcomp n
      · rw [ite_eq_right hn]
        have hle := no_left_move_logarithmic_time_compression.1 M n (T n) (center n) (hcomp n) (hnl_from n (by omega))
        obtain ⟨_, ht0_halt, _⟩ := activeSteps_spec (hcomp n)
        have hadd := Machine.run_add ht0_halt ((bitLen n + M.q + 1) * K1 - activeSteps M n (T n))
        rwa [Nat.add_sub_cancel' hle] at hadd
    refine hp3r ⟨M, T_fast, hcomp_fast, fun k => ?_⟩
    obtain ⟨N_sub, hN_sub⟩ := log_bound_eventually_subpoly (M.q + 1) K1 k
    refine ⟨N0 + N_sub, fun n hn => ?_⟩
    dsimp only [T_fast]; rw [ite_eq_right (by omega : ¬ n < N0)]
    exact hN_sub n (by omega)
  have hno_never : Problem3Robust -> forall (M : Machine) (T : Nat -> Nat), IsNeverLeft M -> ¬ Computes M center T := by
    intro hp3r M T hnever hcomp
    obtain ⟨n, _, hnot_nl⟩ := hinf hp3r M T hcomp 0
    refine hnot_nl (fun s _ cs _ => ?_)
    dsimp only [stepIsLeft]
    cases hδ : M.δ cs.state (cs.tape cs.head) with
    | inl _ => rfl
    | inr pad =>
      rcases pad with ⟨p, a, mv⟩; cases mv with
      | left => exact absurd hδ (hnever cs.state (cs.tape cs.head) p a)
      | stay => rfl
      | right => rfl
  exact ⟨hinf, hno_never, fun hp3 M T hnever => hno_never (problem3Robust_of_problem3 hp3) M T hnever⟩

/-! ### 5. Pure-West Blank Excursion Collapse & Bounded-Workspace `2 ^ B` Periodicity -/

def PureWestAfterStepOne (M : Machine) (n steps : Nat) : Prop :=
  forall s : Nat, 1 ≤ s -> s < steps -> forall cs : Cfg M, runCfg s (M.init n) = .inr cs -> cs.head < 0

private theorem neg_ray_congr {M : Machine} :
    forall (k : Nat) {c1 c2 : Cfg M},
      c1.state = c2.state -> c1.head = c2.head -> (forall i : Int, i < 0 -> c1.tape i = c2.tape i) ->
      (forall r : Nat, r < k -> forall cr : Cfg M, runCfg r c1 = .inr cr -> cr.head < 0) ->
      (forall b : Bool, runCfg k c1 = .inl b -> runCfg k c2 = .inl b) ∧
      (forall c1' : Cfg M, runCfg k c1 = .inr c1' -> exists c2' : Cfg M, runCfg k c2 = .inr c2' ∧
        c1'.state = c2'.state ∧ c1'.head = c2'.head ∧ (forall i : Int, i < 0 -> c1'.tape i = c2'.tape i))
  | 0, c1, c2, hst, hhd, htp, _ =>
    ⟨(fun _ h => by nomatch h), (fun _ h => by injection h with he; subst he; exact ⟨c2, rfl, hst, hhd, htp⟩)⟩
  | k + 1, c1, c2, hst, hhd, htp, hneg => by
    obtain ⟨hinl_k, hinr_k⟩ := neg_ray_congr k hst hhd htp (fun r hr => hneg r (by omega))
    refine ⟨fun b hb => ?_, fun c1' hc1' => ?_⟩
    · dsimp only [runCfg] at hb ⊢
      cases hr1 : runCfg k c1 with
      | inl b0 => rw [hr1] at hb; rw [hinl_k b0 hr1]; exact hb
      | inr ck1 =>
        rw [hr1] at hb; obtain ⟨ck2, hr2, hst_k, hhd_k, htp_k⟩ := hinr_k ck1 hr1
        have hlt0 := hneg k (by omega) ck1 hr1
        have hcell : ck1.tape ck1.head = ck2.tape ck2.head := by rw [← hhd_k]; exact htp_k ck1.head hlt0
        rw [hr2]; dsimp only [Cfg.step] at hb ⊢; rw [← hst_k, ← hcell]
        cases hδ : M.δ ck1.state (ck1.tape ck1.head) with
        | inl b0 => rwa [hδ] at hb
        | inr _ => rw [hδ] at hb; nomatch hb
    · dsimp only [runCfg] at hc1' ⊢
      cases hr1 : runCfg k c1 with
      | inl b0 => rw [hr1] at hc1'; nomatch hc1'
      | inr ck1 =>
        rw [hr1] at hc1'; obtain ⟨ck2, hr2, hst_k, hhd_k, htp_k⟩ := hinr_k ck1 hr1
        have hlt0 := hneg k (by omega) ck1 hr1
        have hcell : ck1.tape ck1.head = ck2.tape ck2.head := by rw [← hhd_k]; exact htp_k ck1.head hlt0
        rw [hr2]; dsimp only [Cfg.step] at hc1' ⊢; rw [← hst_k, ← hcell]
        cases hδ : M.δ ck1.state (ck1.tape ck1.head) with
        | inl b0 => rw [hδ] at hc1'; nomatch hc1'
        | inr pad =>
          rcases pad with ⟨p, a, mv⟩; rw [hδ] at hc1'; injection hc1' with he; subst he
          refine ⟨⟨p, mv.apply ck2.head, fun i => if i = ck2.head then a else ck2.tape i⟩, rfl, rfl, by rw [hhd_k], fun i hi => ?_⟩
          dsimp only; rw [← hhd_k]
          by_cases hih : i = ck1.head
          · rw [ite_eq_left hih, ite_eq_left hih]
          · rw [ite_eq_right hih, ite_eq_right hih, htp_k i hi]

/-- Pure-west blank excursion collapse (parity-only output on `n >= 1`, unconditionally
impossible on `center` since `center 2 ≠ center 4`) and `[L, B)` workspace confinement
forcing `2 ^ B` eventual periodicity. -/
theorem strictly_western_excursion_and_bounded_box_periodicity :
    (forall (M : Machine) (f : Nat -> Bool) (T : Nat -> Nat), Computes M f T ->
      (forall n : Nat, 1 ≤ n -> PureWestAfterStepOne M n (activeSteps M n (T n))) ->
      (forall m n : Nat, 1 ≤ m -> 1 ≤ n -> m % 2 = n % 2 -> f m = f n)) ∧
    (forall (M : Machine) (T : Nat -> Nat), Computes M center T ->
      ¬ (PureWestAfterStepOne M 2 (activeSteps M 2 (T 2)) ∧ PureWestAfterStepOne M 4 (activeSteps M 4 (T 4)))) ∧
    (forall (M : Machine) (f : Nat -> Bool) (T : Nat -> Nat) (L : Int) (B : Nat),
      L ≤ 0 -> Computes M f T ->
      (forall n : Nat, 2 ^ B ≤ n -> WindowConfined M L (B + (-L).toNat) (activeSteps M n (T n)) (M.init n)) ->
      EventuallyPeriodic f) := by
  have hwest_pair : forall (M : Machine) (f : Nat -> Bool) (T : Nat -> Nat) (m n : Nat),
      Computes M f T -> 1 ≤ m -> 1 ≤ n -> m % 2 = n % 2 ->
      PureWestAfterStepOne M m (activeSteps M m (T m)) -> f m = f n := by
    intro M f T m n hcomp hm1 hn1 hmod hpure
    have hcell0 : (M.init m).tape 0 = (M.init n).tape 0 := by
      dsimp only [Machine.init]
      have hc_m : (0 : Int) ≤ 0 ∧ 2 ^ (0 : Int).toNat ≤ m := ⟨Int.le_refl 0, by simp [hm1]⟩
      have hc_n : (0 : Int) ≤ 0 ∧ 2 ^ (0 : Int).toNat ≤ n := ⟨Int.le_refl 0, by simp [hn1]⟩
      rw [ite_eq_left hc_m, ite_eq_left hc_n]
      have htb_eq : m.testBit (0 : Int).toNat = n.testBit (0 : Int).toNat := by
        change m.testBit 0 = n.testBit 0; rw [Nat.testBit_zero, Nat.testBit_zero, hmod]
      rw [htb_eq]
    let t0 := activeSteps M m (T m)
    obtain ⟨_, ht0_halt, ht0_act⟩ := activeSteps_spec (hcomp m)
    change M.run m t0 = .inl (f m) at ht0_halt
    have ht0_pos : 1 ≤ t0 := by
      cases ht0_z : t0 with
      | zero => rw [ht0_z] at ht0_halt; nomatch ht0_halt
      | succ _ => omega
    by_cases ht0_one : t0 = 1
    · rw [ht0_one] at ht0_halt; dsimp only [Machine.run, Cfg.step] at ht0_halt
      have hn_one : M.run n 1 = .inl (f m) := by
        dsimp only [Machine.run, Cfg.step]
        have hst0 : (M.init n).state = (M.init m).state := rfl
        have hhd0 : (M.init n).head = 0 := rfl
        have hhd_m : (M.init m).head = 0 := rfl
        rw [hst0, hhd0, ← hcell0]; rw [hhd_m] at ht0_halt
        cases hδ : M.δ (M.init m).state ((M.init m).tape 0) with
        | inl _ => rwa [hδ] at ht0_halt
        | inr _ => rw [hδ] at ht0_halt; nomatch ht0_halt
      exact run_halted_unique hn_one (hcomp n)
    · obtain ⟨c1m, hc1m⟩ := ht0_act 1 (by omega); rw [run_eq_runCfg] at hc1m
      have hc1n_ex : exists c1n : Cfg M, runCfg 1 (M.init n) = .inr c1n ∧
          c1m.state = c1n.state ∧ c1m.head = c1n.head ∧ (forall i : Int, i < 0 -> c1m.tape i = c1n.tape i) := by
        dsimp only [runCfg, Cfg.step] at hc1m ⊢
        have hst0 : (M.init n).state = (M.init m).state := rfl
        have hhd0 : (M.init n).head = 0 := rfl
        have hhd_m : (M.init m).head = 0 := rfl
        rw [hhd_m] at hc1m; rw [hst0, hhd0, ← hcell0]
        cases hδ : M.δ (M.init m).state ((M.init m).tape 0) with
        | inl b => rw [hδ] at hc1m; nomatch hc1m
        | inr pad =>
          rcases pad with ⟨p, a, mv⟩; rw [hδ] at hc1m; injection hc1m with he; subst he
          refine ⟨⟨p, mv.apply 0, fun i => if i = 0 then a else (M.init n).tape i⟩, rfl, rfl, rfl, fun i hi => ?_⟩
          dsimp only; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          dsimp only [Machine.init]
          have hnm : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ m) := fun h => by omega
          have hnn : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := fun h => by omega
          rw [ite_eq_right hnm, ite_eq_right hnn]
      obtain ⟨c1n, hc1n, hst1, hhd1, htp1⟩ := hc1n_ex
      have hneg_rem : forall r : Nat, r < t0 - 1 -> forall cr : Cfg M, runCfg r c1m = .inr cr -> cr.head < 0 := by
        intro r hr cr hcr
        have htot : runCfg (1 + r) (M.init m) = .inr cr := by rw [runCfg_add_inr hc1m r]; exact hcr
        exact hpure (1 + r) (by omega) (by omega) cr htot
      have hrem_m : runCfg (t0 - 1) c1m = .inl (f m) := by
        rw [run_eq_runCfg, show t0 = 1 + (t0 - 1) by omega, runCfg_add_inr hc1m (t0 - 1)] at ht0_halt
        exact ht0_halt
      have hrem_n := (neg_ray_congr (t0 - 1) hst1 hhd1 htp1 hneg_rem).1 (f m) hrem_m
      have hn_t0 : M.run n t0 = .inl (f m) := by
        rw [run_eq_runCfg, show t0 = 1 + (t0 - 1) by omega, runCfg_add_inr hc1n (t0 - 1)]; exact hrem_n
      exact run_halted_unique hn_t0 (hcomp n)
  refine ⟨fun M f T hcomp hall m n hm1 hn1 hmod => hwest_pair M f T m n hcomp hm1 hn1 hmod (hall m hm1), fun M T hcomp ⟨hp2, _⟩ => ?_, fun M f T L B hL0 hcomp hconf => ?_⟩
  · have heq := hwest_pair M center T 2 4 hcomp (by omega) (by omega) (by decide) hp2
    exact center_two_ne_center_four.2.2 heq
  · refine ⟨2 ^ B, 2 ^ B, Nat.two_pow_pos B, fun n hn => ?_⟩
    let W := B + (-L).toNat
    have hLW : L + (W : Int) = (B : Int) := by dsimp only [W]; omega
    have hweq : WindowEq L W (M.init n) (M.init (n + 2 ^ B)) := by
      refine ⟨rfl, rfl, fun i hi1 hi2 => ?_⟩
      rw [hLW] at hi2; dsimp only [Machine.init]
      by_cases hi0 : 0 ≤ i
      · have hiB : i.toNat < B := by omega
        have hpow_le : 2 ^ i.toNat ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) (by omega)
        have hc1 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n := ⟨hi0, by omega⟩
        have hc2 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n + 2 ^ B := ⟨hi0, by omega⟩
        rw [ite_eq_left hc1, ite_eq_left hc2]
        have htb := testBit_add_two_pow_mul B i.toNat n 1 hiB
        rw [Nat.mul_one] at htb; rw [htb]
      · have hnc1 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n) := fun h => hi0 h.1
        have hnc2 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n + 2 ^ B) := fun h => hi0 h.1
        rw [ite_eq_right hnc1, ite_eq_right hnc2]
    let t0 := activeSteps M n (T n)
    obtain ⟨_, ht0_halt, _⟩ := activeSteps_spec (hcomp n)
    rw [run_eq_runCfg] at ht0_halt
    have hr2 := (runCfg_congr_window L W t0 hweq (hconf n hn)).2.1 (f n) ht0_halt
    rw [← run_eq_runCfg] at hr2
    exact (run_halted_unique hr2 (hcomp (n + 2 ^ B))).symm

end Ruliology.CellularAutomata.Rule30SpaceAndLoops
