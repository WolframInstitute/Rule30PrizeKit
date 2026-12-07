module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30Problem3Bounds

/-!
# Exact complexity equivalences for Rule 30 Problem 3

Establishes five universally quantified if-and-only-if (`<->`) characterizations across
`Problem3`, `Problem3Verbal`, and `Problem3Robust`:

1. Stationary `(M.q + 1) * (M.s + 3)` cap and non-stationary `HeadMoveCount` `<->` equivalences
   for `Problem3`, `Problem3Verbal`, and `Problem3Robust` (`stationary_cap_and_head_movement_equivalences`).
2. Three-tier dyadic `m`-bit worst-case (`dyadicMax T m`) `<->` equivalences translating
   `Problem3`, `Problem3Verbal`, and `Problem3Robust` into `O(2 ^ m)`, `o(2 ^ m)`, and
   `SUBEXP = 2 ^ {o(m)}` (`problem3_dyadic_bitlength_equivalences`).
3. Eventual affine invariance of `Problem3` and monotone worst-case envelope (`prefixMax T`)
   invariance of `Problem3Verbal` and `Problem3Robust` (`problem3_eventual_affine_and_envelope_equivalences`).
4. Three-tier Cesaro cumulative envelope-sum (`partialSum (prefixMax T) (N + 1)`) `<->`
   equivalences (`problem3_cesaro_envelope_sum_equivalences`).
5. `(WriteEnergy + 1) * (M.q + 1) * HeadSpan` halting bound and exact `<->` equivalence of
   `Problem3Robust` with super-`n^{o(1)}` `max WriteEnergy HeadSpan` (`problem3Robust_iff_writeEnergy_or_headSpan`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Problem3Equivalences
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
open Ruliology.CellularAutomata.Rule30Problem3Bounds

/-! ### 0. Finite Pigeonhole & Elementary Power / Sub-Polynomial Closure Helpers -/

private def allFinP3 : (M : Nat) -> List (Fin M)
  | 0 => []
  | M + 1 => ⟨0, Nat.succ_pos M⟩ :: (allFinP3 M).map (fun x => ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩)

private def NoDupP3 {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDupP3 xs

private theorem length_allFinP3 : forall M : Nat, (allFinP3 M).length = M
  | 0 => rfl
  | M + 1 => by dsimp only [allFinP3]; rw [List.length_cons, List.length_map, length_allFinP3 M]

private theorem mem_allFinP3 : forall {M : Nat} (x : Fin M), x ∈ allFinP3 M
  | 0, x => nomatch x
  | _ + 1, ⟨0, _⟩ => List.mem_cons_self
  | _ + 1, ⟨v + 1, hv⟩ =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, Nat.lt_of_succ_lt_succ hv⟩, mem_allFinP3 _, rfl⟩)

private theorem nodup_allFinP3 : forall M : Nat, NoDupP3 (allFinP3 M)
  | 0 => trivial
  | M + 1 => by
    refine ⟨fun hm => ?_, ?_⟩
    · obtain ⟨x, _, h0⟩ := List.mem_map.mp hm
      injection h0 with hv; omega
    · have ih := nodup_allFinP3 M
      generalize allFinP3 M = xs at ih
      induction xs with
      | nil => trivial
      | cons a rest ihl =>
        dsimp only [List.map, NoDupP3]
        refine ⟨fun hm => ?_, ihl ih.2⟩
        obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
        injection heq with hv
        have hab : b = a := Fin.ext (by omega)
        subst hab; exact ih.1 hb

private theorem nodup_map_of_inj {α β : Type} {f : α -> β} (hinj : forall x y : α, f x = f y -> x = y) :
    forall {xs : List α}, NoDupP3 xs -> NoDupP3 (xs.map f)
  | [], _ => trivial
  | x :: xs, ⟨hnx, hnd⟩ => ⟨fun hm => by
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      exact hnx (hinj y x hfy ▸ hy), nodup_map_of_inj hinj hnd⟩

private def eraseFirst {α : Type} [DecidableEq α] (a : α) : List α -> List α
  | [] => []
  | y :: ys => if a = y then ys else y :: eraseFirst a ys

private theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] {a : α} :
    forall {ys : List α}, a ∈ ys -> (eraseFirst a ys).length + 1 = ys.length
  | [], hm => nomatch hm
  | y :: ys, hm => by
    dsimp only [eraseFirst]; split
    · rfl
    · next hne =>
      cases hm with
      | head => exact absurd rfl hne
      | tail _ hmt =>
        have ih := length_eraseFirst_of_mem hmt
        rw [List.length_cons, List.length_cons]; omega

private theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {a x : α} (hne : x ≠ a) :
    forall {ys : List α}, x ∈ ys -> x ∈ eraseFirst a ys
  | [], hm => nomatch hm
  | y :: ys, hm => by
    dsimp only [eraseFirst]; split
    · next hay =>
      cases hm with
      | head => exact absurd hay.symm hne
      | tail _ hmt => exact hmt
    · cases hm with
      | head => exact List.mem_cons_self
      | tail _ hmt => exact List.mem_cons_of_mem _ (mem_eraseFirst_of_ne hne hmt)

private theorem nodup_subset_len_le {α : Type} [DecidableEq α] :
    forall {xs ys : List α}, NoDupP3 xs -> (forall x : α, x ∈ xs -> x ∈ ys) -> xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, ⟨hnx, hnd⟩, hsub => by
    have hx_mem : x ∈ ys := hsub x List.mem_cons_self
    have hlen_er := length_eraseFirst_of_mem hx_mem
    have ih := nodup_subset_len_le hnd (fun z hz =>
      mem_eraseFirst_of_ne (a := x) (fun hzx => hnx (by rw [hzx] at hz; exact hz)) (hsub z (List.mem_cons_of_mem _ hz)))
    rw [List.length_cons]; omega

private theorem fin_inj_le {A B : Nat} (f : Fin A -> Fin B) (hinj : forall x y : Fin A, f x = f y -> x = y) : A ≤ B := by
  have hlen := nodup_subset_len_le (xs := (allFinP3 A).map f) (ys := allFinP3 B)
    (nodup_map_of_inj hinj (nodup_allFinP3 A)) (fun _ _ => mem_allFinP3 _)
  rw [List.length_map, length_allFinP3 A, length_allFinP3 B] at hlen; exact hlen

private theorem pow_mono_p3 {a b : Nat} (h : a ≤ b) : forall k : Nat, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul (pow_mono_p3 h k) h

private theorem sq_eq_mul_p3 (x : Nat) : x ^ 2 = x * x := by rw [Nat.pow_succ, Nat.pow_one]

private theorem le_of_sq_le_sq_p3 {a b : Nat} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  apply Classical.byContradiction; intro hgt
  have hba : b + 1 ≤ a := by omega
  have hsq : (b + 1) ^ 2 ≤ b ^ 2 := Nat.le_trans (pow_mono_p3 hba 2) h
  rw [sq_eq_mul_p3 (b + 1), sq_eq_mul_p3 b, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at hsq
  omega

private theorem lt_two_pow_self : forall m : Nat, m < 2 ^ m
  | 0 => by decide
  | m + 1 => by have := lt_two_pow_self m; rw [Nat.pow_succ]; omega

private theorem subpoly_poly_closure {g h : Nat -> Nat} (C : Nat)
    (hh : forall n : Nat, h n ≤ (C + 1) * (g n + 1) ^ 2)
    (hg : forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (g n) ^ k ≤ n) :
    forall k : Nat, exists N' : Nat, forall n : Nat, N' ≤ n -> (h n) ^ k ≤ n := by
  intro k
  cases k with
  | zero => exact ⟨1, fun n hn => by rw [Nat.pow_zero]; exact hn⟩
  | succ k' =>
    let k1 := k' + 1
    obtain ⟨N1, hN1⟩ := hg (4 * k1)
    let B := 2 * (C + 1)
    let K := B ^ (2 * k1)
    refine ⟨max (max 1 N1) (K ^ 2), fun n hn => ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hnN1 : N1 ≤ n := by omega
    have hKn : K ^ 2 ≤ n := by omega
    let m := max 1 (g n)
    have hm_pow : m ^ (4 * k1) ≤ n := by
      dsimp only [m]
      by_cases hg0 : g n = 0
      · rw [hg0, show max 1 0 = 1 by decide, Nat.one_pow]; exact hn1
      · rw [show max 1 (g n) = g n by omega]; exact hN1 n hnN1
    have hhn_le : h n ≤ (B * m) ^ 2 := by
      have hgm : g n + 1 ≤ 2 * m := by dsimp only [m]; omega
      have h1 : (C + 1) * (g n + 1) ^ 2 ≤ (C + 1) ^ 2 * (2 * m) ^ 2 := by
        have hc1 : C + 1 ≤ (C + 1) ^ 2 := by rw [sq_eq_mul_p3 (C + 1)]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos C)
        exact Nat.mul_le_mul hc1 (pow_mono_p3 hgm 2)
      have h2 : (C + 1) ^ 2 * (2 * m) ^ 2 = (B * m) ^ 2 := by
        dsimp only [B]; rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc ((C + 1) ^ 2) (2 ^ 2) (m ^ 2), Nat.mul_comm ((C + 1) ^ 2) (2 ^ 2), ← Nat.mul_pow 2 (C + 1) 2]
      rw [← h2]; exact Nat.le_trans (hh n) h1
    have hpow_k : (h n) ^ k1 ≤ K * m ^ (2 * k1) := by
      have hp := pow_mono_p3 hhn_le k1
      rw [← Nat.pow_mul, Nat.mul_pow] at hp
      exact hp
    have hsq : ((h n) ^ k1) ^ 2 ≤ n ^ 2 := by
      have hp2 := pow_mono_p3 hpow_k 2
      rw [Nat.mul_pow, ← Nat.pow_mul m (2 * k1) 2, show 2 * k1 * 2 = 4 * k1 by omega] at hp2
      exact Nat.le_trans hp2 (by rw [sq_eq_mul_p3 n]; exact Nat.mul_le_mul hKn hm_pow)
    exact le_of_sq_le_sq_p3 hsq

/-! ### 1. Stationary Loop Cap & Non-Stationary Head-Movement `<->` Equivalences -/

def stepMovesHead {M : Machine} (c : Cfg M) : Bool :=
  match M.δ c.state (c.tape c.head) with
  | .inl _ => false
  | .inr (_, _, .stay) => false
  | .inr (_, _, .left) => true
  | .inr (_, _, .right) => true

def ActiveSteps (M : Machine) (n : Nat) : Nat -> Nat
  | 0 => 0
  | t + 1 => match M.run n t with
    | .inl _ => ActiveSteps M n t
    | .inr _ => ActiveSteps M n t + 1

def HeadMoveCount (M : Machine) (n : Nat) : Nat -> Nat
  | 0 => 0
  | t + 1 => match M.run n t with
    | .inl _ => HeadMoveCount M n t
    | .inr c => HeadMoveCount M n t + if stepMovesHead c then 1 else 0

private theorem activeSteps_le_self (M : Machine) (n : Nat) : forall t : Nat, ActiveSteps M n t ≤ t
  | 0 => Nat.le_refl 0
  | t + 1 => by
    dsimp only [ActiveSteps]; have := activeSteps_le_self M n t
    cases M.run n t <;> dsimp only <;> omega

private theorem headMoveCount_le_active (M : Machine) (n : Nat) : forall t : Nat, HeadMoveCount M n t ≤ ActiveSteps M n t
  | 0 => Nat.le_refl 0
  | t + 1 => by
    dsimp only [HeadMoveCount, ActiveSteps]; have := headMoveCount_le_active M n t
    cases M.run n t with
    | inl _ => dsimp only; exact this
    | inr c => dsimp only; split <;> omega

private theorem headMoveCount_mono (M : Machine) (n : Nat) {t1 t2 : Nat} (h : t1 ≤ t2) :
    HeadMoveCount M n t1 ≤ HeadMoveCount M n t2 := by
  obtain ⟨d, rfl⟩ : exists d : Nat, t2 = t1 + d := ⟨t2 - t1, by omega⟩
  clear h; induction d with
  | zero => rw [Nat.add_zero]; exact Nat.le_refl _
  | succ d' ih =>
    rw [← Nat.add_assoc]; dsimp only [HeadMoveCount]
    cases M.run n (t1 + d') with
    | inl _ => dsimp only; exact ih
    | inr c => dsimp only; split <;> omega

private theorem activeSteps_eq_of_inr {M : Machine} {n : Nat} : forall {t : Nat} {c : Cfg M},
    M.run n t = .inr c -> ActiveSteps M n t = t
  | 0, _, _ => rfl
  | t + 1, c, hr => by
    dsimp only [Machine.run] at hr
    cases hrt : M.run n t with
    | inl _ => rw [hrt] at hr; nomatch hr
    | inr _ => dsimp only [ActiveSteps]; rw [hrt, activeSteps_eq_of_inr hrt]

private theorem run_activeSteps_of_halts {M : Machine} {n : Nat} : forall {T : Nat} {b : Bool},
    M.run n T = .inl b -> M.run n (ActiveSteps M n T) = .inl b
  | 0, _, h => nomatch h
  | t + 1, b, h => by
    dsimp only [Machine.run, ActiveSteps] at h ⊢
    cases hrt : M.run n t with
    | inl _ => rw [hrt] at h; exact run_activeSteps_of_halts (hrt.trans h)
    | inr _ => rw [hrt] at h; rw [activeSteps_eq_of_inr hrt]; dsimp only [Machine.run]; rw [hrt]; exact h

private theorem run_inr_lt_activeSteps {M : Machine} {n T t : Nat} {b : Bool}
    (hrun : M.run n T = .inl b) (ht : t < ActiveSteps M n T) : exists c : Cfg M, M.run n t = .inr c := by
  cases hrt : M.run n t with
  | inr c => exact ⟨c, rfl⟩
  | inl _ =>
    have hle : ActiveSteps M n T ≤ t := by
      have hT_gt : t ≤ T := Nat.le_of_lt (Nat.lt_of_lt_of_le ht (activeSteps_le_self M n T))
      obtain ⟨d, rfl⟩ : exists d : Nat, T = t + d := ⟨T - t, by omega⟩
      have heq : forall k : Nat, ActiveSteps M n (t + k) = ActiveSteps M n t := by
        intro k; induction k with
        | zero => rw [Nat.add_zero]
        | succ k' ih => rw [← Nat.add_assoc]; dsimp only [ActiveSteps]; rw [Machine.run_add hrt k']; exact ih
      rw [heq d]; exact activeSteps_le_self M n t
    omega

private theorem stationary_head_and_tape {M : Machine} {n t1 : Nat} :
    forall {d : Nat} {c1 c2 : Cfg M},
      M.run n t1 = .inr c1 -> M.run n (t1 + d) = .inr c2 ->
      HeadMoveCount M n (t1 + d) = HeadMoveCount M n t1 ->
      c2.head = c1.head ∧ (forall z : Int, z ≠ c1.head -> c2.tape z = c1.tape z)
  | 0, c1, c2, h1, h2, _ => by
    rw [Nat.add_zero, h1] at h2; injection h2 with heq; subst heq; exact ⟨rfl, fun _ _ => rfl⟩
  | d + 1, c1, c2, h1, h2, hmv => by
    rw [← Nat.add_assoc] at h2 hmv
    dsimp only [Machine.run] at h2
    cases hmid : M.run n (t1 + d) with
    | inl _ => rw [hmid] at h2; nomatch h2
    | inr cm =>
      rw [hmid] at h2
      dsimp only [HeadMoveCount] at hmv; rw [hmid] at hmv; dsimp only at hmv
      have hge := headMoveCount_mono M n (Nat.le_add_right t1 d)
      have hstay : stepMovesHead cm = false := by
        cases hs : stepMovesHead cm
        · rfl
        · rw [hs, show (if true = true then 1 else 0) = 1 by rfl] at hmv; omega
      have hmv_eq : HeadMoveCount M n (t1 + d) = HeadMoveCount M n t1 := by
        rw [hstay, show (if false = true then 1 else 0) = 0 by rfl] at hmv; omega
      have ⟨ih_hd, ih_tp⟩ := stationary_head_and_tape h1 hmid hmv_eq
      dsimp only [Cfg.step] at h2; dsimp only [stepMovesHead] at hstay
      cases hδ : M.δ cm.state (cm.tape cm.head) with
      | inl _ => rw [hδ] at h2; nomatch h2
      | inr val =>
        rcases val with ⟨p, a, mv⟩
        rw [hδ] at h2 hstay
        cases mv with
        | left => nomatch hstay
        | right => nomatch hstay
        | stay =>
          injection h2 with hc2; subst hc2
          refine ⟨ih_hd, fun z hz => ?_⟩
          dsimp only [Move.apply]
          have hzne : z ≠ cm.head := ih_hd ▸ hz
          split
          · next heq => exact absurd heq hzne
          · exact ih_tp z hz

private theorem not_halts_of_cfg_repeat {M : Machine} {n t1 p T : Nat} {c : Cfg M} {b : Bool}
    (hp : 0 < p) (h1 : M.run n t1 = .inr c) (h2 : M.run n (t1 + p) = .inr c) (hT : M.run n T = .inl b) : False := by
  have hshift : forall s : Nat, M.run n (t1 + p + s) = M.run n (t1 + s) := by
    intro s; induction s with
    | zero => rw [Nat.add_zero, Nat.add_zero, h2, h1]
    | succ s' ih =>
      rw [show t1 + p + (s' + 1) = (t1 + p + s') + 1 by omega, show t1 + (s' + 1) = (t1 + s') + 1 by omega]
      dsimp only [Machine.run]; rw [ih]
  have hloop : forall k : Nat, M.run n (t1 + k * p) = .inr c := by
    intro k; induction k with
    | zero => rw [Nat.zero_mul, Nat.add_zero]; exact h1
    | succ k' ih =>
      rw [show t1 + (k' + 1) * p = t1 + p + k' * p by rw [Nat.add_mul, Nat.one_mul]; omega,
          hshift (k' * p), ih]
  have hfar := hloop (T + 1)
  have hge : T ≤ t1 + (T + 1) * p := by have := Nat.mul_le_mul_left (T + 1) hp; omega
  have hhalt := Machine.run_add hT ((t1 + (T + 1) * p) - T)
  rw [show T + (t1 + (T + 1) * p - T) = t1 + (T + 1) * p by omega, hfar] at hhalt
  nomatch hhalt

private theorem activeSteps_le_stationary_cap (M : Machine) (n T : Nat) (b : Bool)
    (hrun : M.run n T = .inl b) :
    ActiveSteps M n T ≤ (HeadMoveCount M n T + 1) * (M.q + 1) * (M.s + 3) := by
  let A := ActiveSteps M n T
  let H := HeadMoveCount M n T
  let B := (H + 1) * (M.q + 1) * (M.s + 3)
  let encode : Fin A -> Fin B := fun ⟨t, ht⟩ =>
    match hrt : M.run n t with
    | .inl _ => False.elim (by obtain ⟨c, hc⟩ := run_inr_lt_activeSteps hrun ht; rw [hc] at hrt; nomatch hrt)
    | .inr ct =>
      let h_val := HeadMoveCount M n t
      have hh_lt : h_val < H + 1 := Nat.lt_succ_of_le (headMoveCount_mono M n (Nat.le_of_lt (Nat.lt_of_lt_of_le ht (activeSteps_le_self M n T))))
      let q_val := ct.state.val
      let s_val := (ct.tape ct.head).val
      ⟨((h_val * (M.q + 1) + q_val) * (M.s + 3)) + s_val, by
        have hq := ct.state.isLt
        have hs := (ct.tape ct.head).isLt
        have h1 : h_val * (M.q + 1) + q_val < (H + 1) * (M.q + 1) := by
          have hm := Nat.mul_le_mul_right (M.q + 1) (show h_val + 1 ≤ H + 1 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        have h2 := Nat.mul_le_mul_right (M.s + 3) (show (h_val * (M.q + 1) + q_val) + 1 ≤ (H + 1) * (M.q + 1) by omega)
        rw [Nat.add_mul, Nat.one_mul] at h2; dsimp only [B]; omega⟩
  refine fin_inj_le encode (fun x y hxy => ?_)
  suffices hno : forall (u v : Fin A), u.val < v.val -> encode u ≠ encode v by
    by_cases hlt : x.val < y.val
    · exact absurd hxy (hno x y hlt)
    · by_cases hgt : y.val < x.val
      · exact absurd hxy.symm (hno y x hgt)
      · exact Fin.ext (by omega)
  intro u v huv henc
  obtain ⟨cu, hru⟩ := run_inr_lt_activeSteps hrun u.isLt
  obtain ⟨cv, hrv⟩ := run_inr_lt_activeSteps hrun v.isLt
  have heu : (encode u).val = ((HeadMoveCount M n u.val * (M.q + 1) + cu.state.val) * (M.s + 3)) + (cu.tape cu.head).val := by
    dsimp only [encode]; split
    · next hbad => rw [hru] at hbad; nomatch hbad
    · next c' hc' => rw [hru] at hc'; injection hc' with he; subst he; rfl
  have hev : (encode v).val = ((HeadMoveCount M n v.val * (M.q + 1) + cv.state.val) * (M.s + 3)) + (cv.tape cv.head).val := by
    dsimp only [encode]; split
    · next hbad => rw [hrv] at hbad; nomatch hbad
    · next c' hc' => rw [hrv] at hc'; injection hc' with he; subst he; rfl
  have hval_eq : (encode u).val = (encode v).val := congrArg Fin.val henc
  rw [heu, hev] at hval_eq
  have hqu := cu.state.isLt; have hqv := cv.state.isLt
  have hsu := (cu.tape cu.head).isLt; have hsv := (cv.tape cv.head).isLt
  have hs_eq : (cu.tape cu.head).val = (cv.tape cv.head).val := by
    have hd := congrArg (· % (M.s + 3)) hval_eq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsu, Nat.mod_eq_of_lt hsv] at hd
    exact hd
  have hmid_eq : HeadMoveCount M n u.val * (M.q + 1) + cu.state.val = HeadMoveCount M n v.val * (M.q + 1) + cv.state.val := by
    rw [hs_eq] at hval_eq
    exact Nat.mul_right_cancel (by omega : 0 < M.s + 3) (Nat.add_right_cancel hval_eq)
  have hq_eq : cu.state.val = cv.state.val := by
    have hd1 := congrArg (· % (M.q + 1)) hmid_eq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hqu, Nat.mod_eq_of_lt hqv] at hd1
    exact hd1
  have hm_eq : HeadMoveCount M n v.val = HeadMoveCount M n u.val := by
    rw [hq_eq] at hmid_eq
    exact (Nat.mul_right_cancel (Nat.succ_pos M.q) (Nat.add_right_cancel hmid_eq)).symm
  obtain ⟨d, hp, hv_eq⟩ : exists d : Nat, 0 < d ∧ v.val = u.val + d := ⟨v.val - u.val, by omega, by omega⟩
  rw [hv_eq] at hrv hm_eq
  obtain ⟨hhd_eq, htp_eq⟩ := stationary_head_and_tape hru hrv hm_eq
  have hcfg_eq : cv = cu := by
    cases cu with | mk q1 h1 tp1 =>
    cases cv with | mk q2 h2 tp2 =>
    dsimp only at hq_eq hs_eq hhd_eq htp_eq
    rw [hhd_eq] at hs_eq
    have htp_fun : tp2 = tp1 := by
      funext z
      by_cases hzh : z = h1
      · rw [hzh]; exact Fin.ext hs_eq.symm
      · exact htp_eq z hzh
    rw [Fin.ext hq_eq.symm, hhd_eq, htp_fun]
  subst hcfg_eq
  exact not_halts_of_cfg_repeat hp hru hrv hrun

/-- Stationary loop cap and non-stationary head-movement `<->` equivalences: (1) on every halting
run `M.run n T = .inl b`, `M.run n (ActiveSteps M n T) = .inl b` and
`HeadMoveCount M n T <= ActiveSteps M n T <= (HeadMoveCount M n T + 1) * (M.q + 1) * (M.s + 3)`;
and (2)-(4) `Problem3`, `Problem3Verbal`, and `Problem3Robust` are each logically equivalent (`<->`)
to the impossibility of computing `center` under an arbitrary halting schedule `T` whose
`HeadMoveCount M n (T n)` is `O(n + 1)`, `o(n)`, or `n^{o(1)}`, respectively. -/
theorem stationary_cap_and_head_movement_equivalences :
    (forall (M : Machine) (n T : Nat) (b : Bool), M.run n T = .inl b ->
      M.run n (ActiveSteps M n T) = .inl b ∧
      HeadMoveCount M n T ≤ ActiveSteps M n T ∧
      ActiveSteps M n T ≤ (HeadMoveCount M n T + 1) * (M.q + 1) * (M.s + 3)) ∧
    (Problem3 ↔ ¬ exists (M : Machine) (T : Nat -> Nat) (C : Nat),
      Computes M center T ∧ forall n : Nat, HeadMoveCount M n (T n) ≤ C * (n + 1)) ∧
    (Problem3Verbal ↔ ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧ forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> k * HeadMoveCount M n (T n) ≤ n) ∧
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧ forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (HeadMoveCount M n (T n)) ^ k ≤ n) := by
  have hcap : forall (M : Machine) (n T : Nat) (b : Bool), M.run n T = .inl b ->
      M.run n (ActiveSteps M n T) = .inl b ∧
      HeadMoveCount M n T ≤ ActiveSteps M n T ∧
      ActiveSteps M n T ≤ (HeadMoveCount M n T + 1) * (M.q + 1) * (M.s + 3) :=
    fun M n T b hr => ⟨run_activeSteps_of_halts hr, headMoveCount_le_active M n T, activeSteps_le_stationary_cap M n T b hr⟩
  refine ⟨hcap, ?_, ?_, ?_⟩
  · refine ⟨fun hp3 ⟨M, T, C, hcomp, hhm⟩ => hp3 ⟨M, (C + 1) * (M.q + 1) * (M.s + 3), fun n => ?_⟩,
            fun hnhm ⟨M, C, hcomp⟩ => hnhm ⟨M, fun n => C * (n + 1), C, hcomp, fun n => ?_⟩⟩
    · have ⟨hra, _, hub⟩ := hcap M n (T n) (center n) (hcomp n)
      have hle : ActiveSteps M n (T n) ≤ ((C + 1) * (M.q + 1) * (M.s + 3)) * (n + 1) := by
        have h1 : HeadMoveCount M n (T n) + 1 ≤ (C + 1) * (n + 1) := by have := hhm n; rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 := Nat.mul_le_mul_right ((M.q + 1) * (M.s + 3)) h1
        rw [Nat.mul_assoc (HeadMoveCount M n (T n) + 1)] at hub
        have h3 : (C + 1) * (n + 1) * ((M.q + 1) * (M.s + 3)) = ((C + 1) * (M.q + 1) * (M.s + 3)) * (n + 1) := by
          rw [Nat.mul_assoc (C + 1) (n + 1), Nat.mul_comm (n + 1) ((M.q + 1) * (M.s + 3)), ← Nat.mul_assoc (C + 1), ← Nat.mul_assoc (C + 1) (M.q + 1) (M.s + 3)]
        rw [h3] at h2; exact Nat.le_trans hub h2
      have hadd := Machine.run_add hra (((C + 1) * (M.q + 1) * (M.s + 3)) * (n + 1) - ActiveSteps M n (T n))
      rwa [show ActiveSteps M n (T n) + (((C + 1) * (M.q + 1) * (M.s + 3)) * (n + 1) - ActiveSteps M n (T n)) =
            ((C + 1) * (M.q + 1) * (M.s + 3)) * (n + 1) by omega] at hadd
    · exact Nat.le_trans (headMoveCount_le_active M n _) (activeSteps_le_self M n _)
  · refine ⟨fun hp3v ⟨M, T, hcomp, hhm⟩ => hp3v ⟨M, fun n => ActiveSteps M n (T n), fun n => run_activeSteps_of_halts (hcomp n), fun k => ?_⟩,
            fun hnhm ⟨M, T, hcomp, hT⟩ => hnhm ⟨M, T, hcomp, fun k => ?_⟩⟩
    · let K_st := (M.q + 1) * (M.s + 3)
      obtain ⟨N1, hN1⟩ := hhm (2 * ((k + 1) * K_st))
      refine ⟨max N1 (2 * ((k + 1) * K_st)), fun n hn => ?_⟩
      dsimp only
      have ⟨_, _, hub⟩ := hcap M n (T n) (center n) (hcomp n)
      rw [Nat.mul_assoc] at hub
      change ActiveSteps M n (T n) ≤ (HeadMoveCount M n (T n) + 1) * K_st at hub
      have h1 := hN1 n (by omega)
      rw [Nat.mul_assoc 2 ((k + 1) * K_st)] at h1
      have hmul := Nat.mul_le_mul_left k hub
      have hlin : k * ((HeadMoveCount M n (T n) + 1) * K_st) ≤ (k + 1) * K_st * HeadMoveCount M n (T n) + k * K_st := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        have ha : k * (HeadMoveCount M n (T n) * K_st) ≤ (k + 1) * K_st * HeadMoveCount M n (T n) := by
          rw [Nat.mul_comm (HeadMoveCount M n (T n)) K_st, ← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K_st (by omega))
        omega
      have hk_le : 2 * (k * K_st) ≤ n := by
        have hk1 : k * K_st ≤ (k + 1) * K_st := Nat.mul_le_mul_right K_st (by omega)
        have hk2 := Nat.mul_le_mul_left 2 hk1; omega
      omega
    · obtain ⟨N, hN⟩ := hT k
      exact ⟨N, fun n hn => Nat.le_trans (Nat.mul_le_mul_left k (Nat.le_trans (headMoveCount_le_active M n _) (activeSteps_le_self M n _))) (hN n hn)⟩
  · refine ⟨fun hp3r ⟨M, T, hcomp, hhm⟩ => hp3r ⟨M, fun n => ActiveSteps M n (T n), fun n => run_activeSteps_of_halts (hcomp n), ?_⟩,
            fun hnhm ⟨M, T, hcomp, hT⟩ => hnhm ⟨M, T, hcomp, fun k => ?_⟩⟩
    · refine subpoly_poly_closure ((M.q + 1) * (M.s + 3)) (fun n => ?_) hhm
      have ⟨_, _, hub⟩ := hcap M n (T n) (center n) (hcomp n)
      rw [Nat.mul_assoc] at hub
      have hsq : (HeadMoveCount M n (T n) + 1) * ((M.q + 1) * (M.s + 3)) ≤ ((M.q + 1) * (M.s + 3) + 1) * (HeadMoveCount M n (T n) + 1) ^ 2 := by
        rw [sq_eq_mul_p3 (HeadMoveCount M n (T n) + 1), Nat.mul_comm (HeadMoveCount M n (T n) + 1) ((M.q + 1) * (M.s + 3))]
        exact Nat.mul_le_mul (Nat.le_succ _) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      exact Nat.le_trans hub hsq
    · obtain ⟨N, hN⟩ := hT k
      exact ⟨N, fun n hn => Nat.le_trans (pow_mono_p3 (Nat.le_trans (headMoveCount_le_active M n _) (activeSteps_le_self M n _)) k) (hN n hn)⟩

/-! ### 2 & 3. Monotone Envelope `prefixMax`, Dyadic `m`-Bit Complexity `dyadicMax`, & Eventual Affine `<->` Equivalences -/

def prefixMax (g : Nat -> Nat) : Nat -> Nat
  | 0 => g 0
  | n + 1 => max (prefixMax g n) (g (n + 1))

def dyadicMax (g : Nat -> Nat) (m : Nat) : Nat :=
  prefixMax g (2 ^ m - 1)

private theorem le_prefixMax (g : Nat -> Nat) : forall {j n : Nat}, j ≤ n -> g j ≤ prefixMax g n
  | j, 0, h => by rw [show j = 0 by omega]; exact Nat.le_refl _
  | j, n + 1, h => by
    dsimp only [prefixMax]
    by_cases hje : j = n + 1
    · subst hje; exact Nat.le_max_right _ _
    · exact Nat.le_trans (le_prefixMax g (by omega)) (Nat.le_max_left _ _)

private theorem prefixMax_mono (g : Nat -> Nat) {a b : Nat} (h : a ≤ b) : prefixMax g a ≤ prefixMax g b := by
  obtain ⟨d, rfl⟩ : exists d : Nat, b = a + d := ⟨b - a, by omega⟩
  clear h; induction d with
  | zero => rw [Nat.add_zero]; exact Nat.le_refl _
  | succ d' ih => rw [← Nat.add_assoc]; dsimp only [prefixMax]; exact Nat.le_trans ih (Nat.le_max_left _ _)

private theorem exists_witness_prefixMax (g : Nat -> Nat) : forall n : Nat, exists j : Nat, j ≤ n ∧ prefixMax g n = g j
  | 0 => ⟨0, Nat.le_refl 0, rfl⟩
  | n + 1 => by
    dsimp only [prefixMax]
    obtain ⟨j, hjn, heq⟩ := exists_witness_prefixMax g n
    by_cases hle : prefixMax g n ≤ g (n + 1)
    · exact ⟨n + 1, Nat.le_refl _, Nat.max_eq_right hle⟩
    · exact ⟨j, by omega, (Nat.max_eq_left (by omega)).trans heq⟩

private theorem prefixMax_le_iff (g : Nat -> Nat) (n B : Nat) :
    prefixMax g n ≤ B ↔ (forall j : Nat, j ≤ n -> g j ≤ B) :=
  ⟨fun hB j hj => Nat.le_trans (le_prefixMax g hj) hB,
   fun hall => by obtain ⟨j, hjn, heq⟩ := exists_witness_prefixMax g n; rw [heq]; exact hall j hjn⟩

private theorem envelope_little_o_iff (T : Nat -> Nat) :
    (forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> k * T n ≤ n) ↔
    (forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> k * prefixMax T n ≤ n) := by
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · obtain ⟨N1, hN1⟩ := h k
    refine ⟨max N1 (k * prefixMax T N1), fun n hn => ?_⟩
    obtain ⟨j, hjn, heq⟩ := exists_witness_prefixMax T n
    rw [heq]
    by_cases hj : j ≤ N1
    · have h1 := Nat.mul_le_mul_left k (le_prefixMax T hj); omega
    · exact Nat.le_trans (hN1 j (by omega)) hjn
  · obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => Nat.le_trans (Nat.mul_le_mul_left k (le_prefixMax T (Nat.le_refl n))) (hN n hn)⟩

private theorem envelope_subpoly_iff (T : Nat -> Nat) :
    (forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (T n) ^ k ≤ n) ↔
    (forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (prefixMax T n) ^ k ≤ n) := by
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · obtain ⟨N1, hN1⟩ := h k
    refine ⟨max N1 ((prefixMax T N1) ^ k), fun n hn => ?_⟩
    obtain ⟨j, hjn, heq⟩ := exists_witness_prefixMax T n
    rw [heq]
    by_cases hj : j ≤ N1
    · have h1 := pow_mono_p3 (le_prefixMax T hj) k; omega
    · exact Nat.le_trans (hN1 j (by omega)) hjn
  · obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => Nat.le_trans (pow_mono_p3 (le_prefixMax T (Nat.le_refl n)) k) (hN n hn)⟩

private theorem two_pow_bitLen_bounds {n : Nat} (hn : 1 ≤ n) :
    1 ≤ bitLen n ∧ n < 2 ^ bitLen n ∧ 2 ^ bitLen n ≤ 2 * n := by
  have hlt := lt_two_pow_bitLen n
  have hb1 : 1 ≤ bitLen n := by
    cases hb : bitLen n with
    | zero => rw [hb] at hlt; omega
    | succ _ => omega
  have hle := two_pow_le_of_lt_bitLen (n := n) (t := bitLen n - 1) (by omega)
  have heq : 2 ^ bitLen n = 2 * 2 ^ (bitLen n - 1) := by
    have hp : (bitLen n - 1) + 1 = bitLen n := by omega
    rw [← hp, Nat.pow_succ, Nat.mul_comm, hp]
  exact ⟨hb1, hlt, by omega⟩

private theorem pow_two_strict_mono_exp {a b : Nat} (hlt : 2 ^ a < 2 ^ b) : a < b := by
  apply Classical.byContradiction; intro hge
  have hle : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

/-- Three-tier dyadic `m`-bit worst-case complexity `<->` equivalences: `Problem3`, `Problem3Verbal`,
and `Problem3Robust` are logically equivalent (`<->`) to the impossibility of computing `center`
with worst-case `m`-bit runtime `dyadicMax T m` bounded by `C * 2 ^ m`, `o(2 ^ m)`, or
`SUBEXP = 2 ^ {o(m)}` (`(dyadicMax T m) ^ k <= 2 ^ m`), respectively. -/
theorem problem3_dyadic_bitlength_equivalences :
    (Problem3 ↔ ¬ exists (M : Machine) (T : Nat -> Nat) (C : Nat),
      Computes M center T ∧ forall m : Nat, dyadicMax T m ≤ C * 2 ^ m) ∧
    (Problem3Verbal ↔ ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧ forall k : Nat, exists M0 : Nat, forall m : Nat, M0 ≤ m -> k * dyadicMax T m ≤ 2 ^ m) ∧
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧ forall k : Nat, exists M0 : Nat, forall m : Nat, M0 ≤ m -> (dyadicMax T m) ^ k ≤ 2 ^ m) := by
  have h2pos : forall m : Nat, 1 ≤ 2 ^ m := fun m => Nat.one_le_pow m 2 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun hp3 ⟨M, T, C, hcomp, hdy⟩ => hp3 ⟨M, 2 * C, Computes.mono hcomp (fun n => ?_)⟩,
            fun hndy ⟨M, C, hcomp⟩ => hndy ⟨M, fun n => C * (n + 1), C, hcomp, fun m => ?_⟩⟩
    · by_cases hn0 : n = 0
      · subst hn0; have h0 := hdy 0; rw [dyadicMax, show 2 ^ 0 - 1 = 0 by decide, prefixMax] at h0; omega
      · obtain ⟨_, hlt, h2n⟩ := two_pow_bitLen_bounds (by omega : 1 ≤ n)
        have hle_dy : T n ≤ dyadicMax T (bitLen n) := le_prefixMax T (by omega)
        have hm := hdy (bitLen n)
        have hmul : C * 2 ^ bitLen n ≤ C * (2 * n) := Nat.mul_le_mul_left C h2n
        have h2c : C * (2 * n) ≤ (2 * C) * (n + 1) := by
          rw [← Nat.mul_assoc C 2 n, Nat.mul_comm C 2]
          exact Nat.mul_le_mul_left (2 * C) (by omega)
        exact Nat.le_trans hle_dy (Nat.le_trans hm (Nat.le_trans hmul h2c))
    · rw [dyadicMax, prefixMax_le_iff]
      intro j hj; have := h2pos m; exact Nat.mul_le_mul_left C (by omega)
  · refine ⟨fun hp3v ⟨M, T, hcomp, hdy⟩ => hp3v ⟨M, T, hcomp, fun k => ?_⟩,
            fun hndy ⟨M, T, hcomp, hT⟩ => hndy ⟨M, T, hcomp, fun k => ?_⟩⟩
    · obtain ⟨M0, hM0⟩ := hdy (2 * k)
      refine ⟨2 ^ M0, fun n hn => ?_⟩
      have hn1 : 1 ≤ n := Nat.le_trans (h2pos M0) hn
      obtain ⟨_, hlt, h2n⟩ := two_pow_bitLen_bounds hn1
      have hm_ge : M0 ≤ bitLen n := Nat.le_of_lt (pow_two_strict_mono_exp (Nat.lt_of_le_of_lt hn hlt))
      have hle_dy : T n ≤ dyadicMax T (bitLen n) := le_prefixMax T (by omega)
      have h1 := Nat.le_trans (Nat.mul_le_mul_left (2 * k) hle_dy) (Nat.le_trans (hM0 (bitLen n) hm_ge) h2n)
      rw [Nat.mul_assoc 2 k] at h1; omega
    · obtain ⟨N, hN⟩ := (envelope_little_o_iff T).mp hT k
      refine ⟨N + 1, fun m hm => ?_⟩
      have hlt_m := lt_two_pow_self m
      have h1 := hN (2 ^ m - 1) (by omega)
      dsimp only [dyadicMax]; omega
  · refine ⟨fun hp3r ⟨M, T, hcomp, hdy⟩ => hp3r ⟨M, T, hcomp, fun k => ?_⟩,
            fun hndy ⟨M, T, hcomp, hT⟩ => hndy ⟨M, T, hcomp, fun k => ?_⟩⟩
    · obtain ⟨M0, hM0⟩ := hdy (2 * k)
      refine ⟨max 2 (2 ^ M0), fun n hn => ?_⟩
      have hn2 : 2 ≤ n := by omega
      obtain ⟨_, hlt, _⟩ := two_pow_bitLen_bounds (by omega : 1 ≤ n)
      let m := bitLen n
      have hm_ge : M0 ≤ m := Nat.le_of_lt (pow_two_strict_mono_exp (Nat.lt_of_le_of_lt (by omega) hlt))
      have hm2 : 2 ≤ m := by
        cases hm_eq : m with
        | zero => dsimp only [m] at hm_eq; rw [hm_eq] at hlt; omega
        | succ m0 => cases m0 with | zero => dsimp only [m] at hm_eq; rw [hm_eq] at hlt; omega | succ _ => omega
      have hhalf : 2 ^ (m - 1) ≤ n := two_pow_le_of_lt_bitLen (n := n) (t := m - 1) (by dsimp only [m]; omega)
      have h2m_sq : 2 ^ m ≤ n ^ 2 := by
        have hexp : 2 ^ m ≤ 2 ^ ((m - 1) + (m - 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        rw [Nat.pow_add] at hexp; rw [sq_eq_mul_p3 n]
        exact Nat.le_trans hexp (Nat.mul_le_mul hhalf hhalf)
      have hle_dy : T n ≤ dyadicMax T m := le_prefixMax T (by dsimp only [m]; omega)
      have hsq : ((T n) ^ k) ^ 2 ≤ n ^ 2 := by
        rw [← Nat.pow_mul (T n) k 2, show k * 2 = 2 * k by omega]
        exact Nat.le_trans (pow_mono_p3 hle_dy (2 * k)) (Nat.le_trans (hM0 m hm_ge) h2m_sq)
      exact le_of_sq_le_sq_p3 hsq
    · obtain ⟨N, hN⟩ := (envelope_subpoly_iff T).mp hT k
      refine ⟨N + 1, fun m hm => ?_⟩
      have hlt_m := lt_two_pow_self m
      have h1 := hN (2 ^ m - 1) (by omega)
      dsimp only [dyadicMax]; omega

/-- Eventual affine and monotone worst-case envelope `<->` equivalences: `Problem3` is logically
equivalent (`<->`) to excluding eventual affine bounds `T n <= A * n + B` (`n >= N`), while
`Problem3Verbal` and `Problem3Robust` are each invariant (`<->`) under replacing `T` by its
monotone worst-case envelope `prefixMax T`. -/
theorem problem3_eventual_affine_and_envelope_equivalences :
    (Problem3 ↔ ¬ exists (M : Machine) (T : Nat -> Nat) (A B N : Nat),
      Computes M center T ∧ forall n : Nat, N ≤ n -> T n ≤ A * n + B) ∧
    (Problem3Verbal ↔ ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧ forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> k * prefixMax T n ≤ n) ∧
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧ forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n -> (prefixMax T n) ^ k ≤ n) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun hp3 ⟨M, T, A, B, N, hcomp, haff⟩ => ?_,
            fun hnaff ⟨M, C, hcomp⟩ => hnaff ⟨M, fun n => C * (n + 1), C, C, 0, hcomp, fun n _ => by dsimp only; rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_refl _⟩⟩
    refine hp3 ⟨M, A + B + prefixMax T N, Computes.mono hcomp (fun n => ?_)⟩
    by_cases hle : n ≤ N
    · have hp := le_prefixMax T hle
      have hc : prefixMax T N ≤ (A + B + prefixMax T N) * (n + 1) := by
        exact Nat.le_trans (by omega : prefixMax T N ≤ A + B + prefixMax T N) (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
      exact Nat.le_trans hp hc
    · have ha := haff n (by omega)
      have hc : A * n + B ≤ (A + B + prefixMax T N) * (n + 1) := by
        rw [Nat.add_mul, Nat.add_mul]
        have hAn : A * n ≤ A * (n + 1) := Nat.mul_le_mul_left A (Nat.le_succ n)
        have hBn : B ≤ B * (n + 1) := Nat.le_mul_of_pos_right B (Nat.succ_pos n)
        omega
      exact Nat.le_trans ha hc
  · exact ⟨fun h ⟨M, T, hc, hp⟩ => h ⟨M, T, hc, (envelope_little_o_iff T).mpr hp⟩,
           fun h ⟨M, T, hc, hp⟩ => h ⟨M, T, hc, (envelope_little_o_iff T).mp hp⟩⟩
  · exact ⟨fun h ⟨M, T, hc, hp⟩ => h ⟨M, T, hc, (envelope_subpoly_iff T).mpr hp⟩,
           fun h ⟨M, T, hc, hp⟩ => h ⟨M, T, hc, (envelope_subpoly_iff T).mp hp⟩⟩

/-! ### 4. Cesaro Cumulative Envelope-Sum (`partialSum`) `<->` Equivalences -/

private theorem partialSum_envelope_upper (T : Nat -> Nat) :
    forall N : Nat, partialSum (prefixMax T) (N + 1) ≤ (N + 1) * prefixMax T N
  | 0 => by dsimp only [partialSum]; omega
  | N + 1 => by
    have ih := partialSum_envelope_upper T N
    have hm := prefixMax_mono T (by omega : N ≤ N + 1)
    have hmul := Nat.mul_le_mul_left (N + 1) hm
    have hexp : partialSum (prefixMax T) (N + 1 + 1) = partialSum (prefixMax T) (N + 1) + prefixMax T (N + 1) := rfl
    rw [hexp, show (N + 1 + 1) * prefixMax T (N + 1) = (N + 1) * prefixMax T (N + 1) + prefixMax T (N + 1) by rw [Nat.add_mul, Nat.one_mul]]
    omega

private theorem partialSum_envelope_shift (T : Nat -> Nat) (a : Nat) :
    forall m : Nat, partialSum (prefixMax T) a + m * prefixMax T a ≤ partialSum (prefixMax T) (a + m)
  | 0 => by rw [Nat.zero_mul, Nat.add_zero, Nat.add_zero]; exact Nat.le_refl _
  | m + 1 => by
    have ih := partialSum_envelope_shift T a m
    have hm := prefixMax_mono T (Nat.le_add_right a m)
    rw [← Nat.add_assoc]; dsimp only [partialSum]
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem upper_half_le_partialSum (T : Nat -> Nat) (n : Nat) :
    (n + 1) * T n ≤ partialSum (prefixMax T) (2 * n + 1) := by
  have h1 := Nat.mul_le_mul_left (n + 1) (le_prefixMax T (Nat.le_refl n))
  have h2 := partialSum_envelope_shift T n (n + 1)
  rw [show n + (n + 1) = 2 * n + 1 by omega] at h2
  omega

/-- Three-tier Cesaro cumulative envelope-sum `<->` equivalences: `Problem3`, `Problem3Verbal`,
and `Problem3Robust` are logically equivalent (`<->`) to excluding cumulative envelope sums
`partialSum (prefixMax T) (N + 1)` bounded by `C * (N + 1) ^ 2`, `o(N ^ 2)`, or `N ^ {1 + o(1)}`
(`(partialSum (prefixMax T) (N + 1)) ^ k <= N ^ (k + 1)`), respectively. -/
theorem problem3_cesaro_envelope_sum_equivalences :
    (Problem3 ↔ ¬ exists (M : Machine) (T : Nat -> Nat) (C : Nat),
      Computes M center T ∧ forall N : Nat, partialSum (prefixMax T) (N + 1) ≤ C * (N + 1) ^ 2) ∧
    (Problem3Verbal ↔ ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧ forall k : Nat, exists N0 : Nat, forall N : Nat, N0 ≤ N -> k * partialSum (prefixMax T) (N + 1) ≤ N ^ 2) ∧
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧ forall k : Nat, exists N0 : Nat, forall N : Nat, N0 ≤ N -> (partialSum (prefixMax T) (N + 1)) ^ k ≤ N ^ (k + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun hp3 ⟨M, T, C, hcomp, hsum⟩ => hp3 ⟨M, 4 * C, Computes.mono hcomp (fun n => ?_)⟩,
            fun hnsum ⟨M, C, hcomp⟩ => hnsum ⟨M, fun n => C * (n + 1), C, hcomp, fun N => ?_⟩⟩
    · have hlo := upper_half_le_partialSum T n
      have hhi := hsum (2 * n)
      have hsq : C * (2 * n + 1) ^ 2 ≤ (n + 1) * ((4 * C) * (n + 1)) := by
        have h21 : (2 * n + 1) ^ 2 ≤ 4 * (n + 1) ^ 2 := by
          have hb : 2 * n + 1 ≤ 2 * (n + 1) := by omega
          have hp := pow_mono_p3 hb 2; rwa [Nat.mul_pow] at hp
        have hm := Nat.mul_le_mul_left C h21
        rw [sq_eq_mul_p3 (n + 1)] at hm
        have heq : C * (4 * ((n + 1) * (n + 1))) = (n + 1) * ((4 * C) * (n + 1)) := by
          rw [← Nat.mul_assoc C 4, Nat.mul_comm C 4, Nat.mul_left_comm (4 * C) (n + 1) (n + 1)]
        rwa [heq] at hm
      exact Nat.le_of_mul_le_mul_left (Nat.le_trans hlo (Nat.le_trans hhi hsq)) (Nat.succ_pos n)
    · have hub := partialSum_envelope_upper (fun n => C * (n + 1)) N
      have hpm : prefixMax (fun n => C * (n + 1)) N ≤ C * (N + 1) := by
        rw [prefixMax_le_iff]; intro j hj; exact Nat.mul_le_mul_left C (by omega)
      have hm := Nat.mul_le_mul_left (N + 1) hpm
      rw [Nat.mul_left_comm (N + 1) C (N + 1), ← sq_eq_mul_p3 (N + 1)] at hm
      exact Nat.le_trans hub hm
  · refine ⟨fun hp3v ⟨M, T, hcomp, hsum⟩ => hp3v ⟨M, T, hcomp, fun k => ?_⟩,
            fun hnsum ⟨M, T, hcomp, hT⟩ => hnsum ⟨M, T, hcomp, fun k => ?_⟩⟩
    · obtain ⟨N0, hN0⟩ := hsum (4 * k)
      refine ⟨max 1 N0, fun n hn => ?_⟩
      have hlo := Nat.mul_le_mul_left (4 * k) (upper_half_le_partialSum T n)
      have hhi := hN0 (2 * n) (by omega)
      have h4 : (2 * n) ^ 2 ≤ (n + 1) * (4 * n) := by
        have h24 : (2 * n) * (2 * n) = n * (4 * n) := by
          rw [Nat.mul_assoc 2 n (2 * n), Nat.mul_left_comm 2 n (2 * n), ← Nat.mul_assoc 2 2 n]
        rw [sq_eq_mul_p3 (2 * n), h24]
        exact Nat.mul_le_mul_right (4 * n) (by omega)
      have htot := Nat.le_trans (by rwa [Nat.mul_left_comm (4 * k) (n + 1)] at hlo) (Nat.le_trans hhi h4)
      have hdiv := Nat.le_of_mul_le_mul_left htot (Nat.succ_pos n)
      rw [Nat.mul_assoc 4 k] at hdiv; omega
    · obtain ⟨N1, hN1⟩ := (envelope_little_o_iff T).mp hT (2 * k)
      refine ⟨max 1 N1, fun N hN => ?_⟩
      have hub := Nat.mul_le_mul_left k (partialSum_envelope_upper T N)
      have h2N : k * ((N + 1) * prefixMax T N) ≤ N * ((2 * k) * prefixMax T N) := by
        rw [← Nat.mul_assoc k, ← Nat.mul_assoc N (2 * k), Nat.mul_comm N (2 * k)]
        have hkN : k * (N + 1) ≤ (2 * k) * N := by
          have hkn0 : k ≤ k * N := Nat.le_mul_of_pos_right k (by omega)
          rw [Nat.mul_add, Nat.mul_one, show 2 * k = k + k by omega, Nat.add_mul]; omega
        exact Nat.mul_le_mul_right _ hkN
      have h1 := Nat.mul_le_mul_left N (hN1 N (by omega))
      rw [sq_eq_mul_p3 N]; exact Nat.le_trans hub (Nat.le_trans h2N h1)
  · refine ⟨fun hp3r ⟨M, T, hcomp, hsum⟩ => hp3r ⟨M, T, hcomp, fun j => ?_⟩,
            fun hnsum ⟨M, T, hcomp, hT⟩ => hnsum ⟨M, T, hcomp, fun k => ?_⟩⟩
    · cases j with
      | zero => exact ⟨1, fun n hn => by rw [Nat.pow_zero]; exact hn⟩
      | succ j' =>
        let j1 := j' + 1
        obtain ⟨N0, hN0⟩ := hsum (2 * j1)
        refine ⟨max (max 1 N0) (2 ^ (2 * j1 + 1)), fun n hn => ?_⟩
        have hn1 : 1 ≤ n := by omega
        have h2n : 2 ^ (2 * j1 + 1) ≤ n := by omega
        have hlo : n * T n ≤ partialSum (prefixMax T) (2 * n + 1) := by
          exact Nat.le_trans (Nat.mul_le_mul_right (T n) (by omega : n ≤ n + 1)) (upper_half_le_partialSum T n)
        have hp_lo := pow_mono_p3 hlo (2 * j1)
        have hpj : (T n) ^ (2 * j1) = ((T n) ^ j1) ^ 2 := by rw [Nat.mul_comm 2 j1, Nat.pow_mul]
        rw [Nat.mul_pow, hpj] at hp_lo
        have hhi := hN0 (2 * n) (by omega)
        rw [Nat.mul_pow 2 n (2 * j1 + 1), show n ^ (2 * j1 + 1) = n ^ (2 * j1) * n by rw [Nat.pow_succ]] at hhi
        have hfin : 2 ^ (2 * j1 + 1) * (n ^ (2 * j1) * n) ≤ n ^ (2 * j1) * n ^ 2 := by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * j1 + 1)) (n ^ (2 * j1)), Nat.mul_assoc, sq_eq_mul_p3 n]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n h2n)
        have hcomb := Nat.le_trans hp_lo (Nat.le_trans hhi hfin)
        have hpos : 0 < n ^ (2 * j1) := Nat.pow_pos hn1
        exact le_of_sq_le_sq_p3 (Nat.le_of_mul_le_mul_left hcomb hpos)
    · cases k with
      | zero => exact ⟨1, fun N hN => by rw [Nat.pow_zero, Nat.pow_one]; exact hN⟩
      | succ k' =>
        let k1 := k' + 1
        obtain ⟨N1, hN1⟩ := (envelope_subpoly_iff T).mp hT (2 * k1)
        refine ⟨max (max 1 N1) (2 ^ (2 * k1)), fun N hN => ?_⟩
        have h2k_N : 2 ^ (2 * k1) ≤ N := by omega
        have hub : partialSum (prefixMax T) (N + 1) ≤ (2 * N) * prefixMax T N :=
          Nat.le_trans (partialSum_envelope_upper T N) (Nat.mul_le_mul_right _ (by omega : N + 1 ≤ 2 * N))
        have hp := pow_mono_p3 hub (2 * k1)
        have hpk : (partialSum (prefixMax T) (N + 1)) ^ (2 * k1) = ((partialSum (prefixMax T) (N + 1)) ^ k1) ^ 2 := by rw [Nat.mul_comm 2 k1, Nat.pow_mul]
        rw [Nat.mul_pow, Nat.mul_pow, hpk] at hp
        have hpm := hN1 N (by omega)
        have hprod : 2 ^ (2 * k1) * N ^ (2 * k1) * (prefixMax T N) ^ (2 * k1) ≤ (N ^ (k1 + 1)) ^ 2 := by
          have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right (N ^ (2 * k1)) h2k_N) hpm
          have heq : N * N ^ (2 * k1) * N = (N ^ (k1 + 1)) ^ 2 := by
            rw [← Nat.pow_mul N (k1 + 1) 2, show (k1 + 1) * 2 = 2 * k1 + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ, Nat.mul_comm N (N ^ (2 * k1))]
          rwa [heq] at h1
        exact le_of_sq_le_sq_p3 (Nat.le_trans hp hprod)

/-! ### 5. `(WriteEnergy, HeadSpan)` Product Cap & `Problem3Robust` `<->` Equivalence -/

def MinHead (M : Machine) (n : Nat) : Nat -> Int
  | 0 => 0
  | t + 1 => match M.run n t with
    | .inl _ => MinHead M n t
    | .inr c => min (MinHead M n t) c.head

def MaxHead (M : Machine) (n : Nat) : Nat -> Int
  | 0 => 0
  | t + 1 => match M.run n t with
    | .inl _ => MaxHead M n t
    | .inr c => max (MaxHead M n t) c.head

def HeadSpan (M : Machine) (n t : Nat) : Nat :=
  (MaxHead M n t - MinHead M n t).toNat + 1

private theorem min_max_head_mono (M : Machine) (n : Nat) {t1 t2 : Nat} (h : t1 ≤ t2) :
    MinHead M n t2 ≤ MinHead M n t1 ∧ MaxHead M n t1 ≤ MaxHead M n t2 := by
  obtain ⟨d, rfl⟩ : exists d : Nat, t2 = t1 + d := ⟨t2 - t1, by omega⟩
  clear h; induction d with
  | zero => rw [Nat.add_zero]; exact ⟨Int.le_refl _, Int.le_refl _⟩
  | succ d' ih =>
    rw [← Nat.add_assoc]; dsimp only [MinHead, MaxHead]
    cases M.run n (t1 + d') with
    | inl _ => dsimp only; exact ih
    | inr c => dsimp only; exact ⟨by omega, by omega⟩

private theorem head_in_min_max {M : Machine} {n t A : Nat} {c : Cfg M}
    (hr : M.run n t = .inr c) (htA : t + 1 ≤ A) :
    MinHead M n A ≤ c.head ∧ c.head ≤ MaxHead M n A := by
  have ⟨hmin, hmax⟩ := min_max_head_mono M n htA
  have hm1 : MinHead M n (t + 1) ≤ c.head ∧ c.head ≤ MaxHead M n (t + 1) := by
    dsimp only [MinHead, MaxHead]; rw [hr]; dsimp only; exact ⟨by omega, by omega⟩
  exact ⟨by omega, by omega⟩

private theorem min_max_head_step_bounds (M : Machine) (n : Nat) :
    forall t : Nat, -(t : Int) ≤ MinHead M n t ∧ MaxHead M n t ≤ (t : Int)
  | 0 => ⟨by dsimp only [MinHead]; omega, by dsimp only [MaxHead]; omega⟩
  | t + 1 => by
    have ⟨ihl, ihr⟩ := min_max_head_step_bounds M n t
    dsimp only [MinHead, MaxHead]
    cases hr : M.run n t with
    | inl _ => dsimp only; exact ⟨by omega, by omega⟩
    | inr c =>
      dsimp only
      have hhi := run_head_le_steps hr
      have hlo := run_neg_steps_le_head hr
      exact ⟨by omega, by omega⟩

private theorem headSpan_le_two_steps (M : Machine) (n t : Nat) : HeadSpan M n t ≤ 2 * t + 1 := by
  have ⟨hl, hr⟩ := min_max_head_step_bounds M n t
  dsimp only [HeadSpan]; omega

private theorem writeEnergy_le_steps (M : Machine) (n : Nat) : forall t : Nat, WriteEnergy M n t ≤ t
  | 0 => Nat.le_refl 0
  | t + 1 => by
    dsimp only [WriteEnergy]
    have ih := writeEnergy_le_steps M n t
    cases M.run n t with
    | inl _ => dsimp only; omega
    | inr c => dsimp only; split <;> omega

private theorem activeSteps_le_writeEnergy_headSpan (M : Machine) (n T : Nat) (b : Bool)
    (hrun : M.run n T = .inl b) :
    let A := ActiveSteps M n T
    A ≤ (WriteEnergy M n A + 1) * (M.q + 1) * HeadSpan M n A := by
  dsimp only
  let A := ActiveSteps M n T
  have hrunA : M.run n A = .inl b := run_activeSteps_of_halts hrun
  let W := WriteEnergy M n A
  let S := HeadSpan M n A
  let B := (W + 1) * (M.q + 1) * S
  let encode : Fin A -> Fin B := fun ⟨t, ht⟩ =>
    match hrt : M.run n t with
    | .inl _ => False.elim (by obtain ⟨c, hc⟩ := run_inr_lt_activeSteps hrun ht; rw [hc] at hrt; nomatch hrt)
    | .inr ct =>
      let w_val := WriteEnergy M n t
      have hw_lt : w_val < W + 1 := Nat.lt_succ_of_le (writeEnergy_mono M n (Nat.le_of_lt ht))
      let q_val := ct.state.val
      let s_val := (ct.head - MinHead M n A).toNat
      have ⟨hh_lo, hh_hi⟩ := head_in_min_max hrt ht
      have hs_lt : s_val < S := by dsimp only [s_val, S, HeadSpan]; omega
      ⟨((w_val * (M.q + 1) + q_val) * S) + s_val, by
        have hq := ct.state.isLt
        have h1 : w_val * (M.q + 1) + q_val < (W + 1) * (M.q + 1) := by
          have hm := Nat.mul_le_mul_right (M.q + 1) (show w_val + 1 ≤ W + 1 by omega)
          rw [Nat.add_mul, Nat.one_mul] at hm; omega
        have h2 := Nat.mul_le_mul_right S (show (w_val * (M.q + 1) + q_val) + 1 ≤ (W + 1) * (M.q + 1) by omega)
        rw [Nat.add_mul, Nat.one_mul] at h2; dsimp only [B]; omega⟩
  refine fin_inj_le encode (fun x y hxy => ?_)
  suffices hno : forall (u v : Fin A), u.val < v.val -> encode u ≠ encode v by
    by_cases hlt : x.val < y.val
    · exact absurd hxy (hno x y hlt)
    · by_cases hgt : y.val < x.val
      · exact absurd hxy.symm (hno y x hgt)
      · exact Fin.ext (by omega)
  intro u v huv henc
  obtain ⟨cu, hru⟩ := run_inr_lt_activeSteps hrun u.isLt
  obtain ⟨cv, hrv⟩ := run_inr_lt_activeSteps hrun v.isLt
  have ⟨hu_lo, hu_hi⟩ := head_in_min_max hru u.isLt
  have ⟨hv_lo, hv_hi⟩ := head_in_min_max hrv v.isLt
  have heu : (encode u).val = ((WriteEnergy M n u.val * (M.q + 1) + cu.state.val) * S) + (cu.head - MinHead M n A).toNat := by
    dsimp only [encode]; split
    · next hbad => rw [hru] at hbad; nomatch hbad
    · next c' hc' => rw [hru] at hc'; injection hc' with he; subst he; rfl
  have hev : (encode v).val = ((WriteEnergy M n v.val * (M.q + 1) + cv.state.val) * S) + (cv.head - MinHead M n A).toNat := by
    dsimp only [encode]; split
    · next hbad => rw [hrv] at hbad; nomatch hbad
    · next c' hc' => rw [hrv] at hc'; injection hc' with he; subst he; rfl
  have hval_eq : (encode u).val = (encode v).val := congrArg Fin.val henc
  rw [heu, hev] at hval_eq
  have hsu_lt : (cu.head - MinHead M n A).toNat < S := by dsimp only [S, HeadSpan]; omega
  have hsv_lt : (cv.head - MinHead M n A).toNat < S := by dsimp only [S, HeadSpan]; omega
  have hS_pos : 0 < S := by dsimp only [S, HeadSpan]; omega
  have hs_eq : (cu.head - MinHead M n A).toNat = (cv.head - MinHead M n A).toNat := by
    have hd := congrArg (· % S) hval_eq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsu_lt, Nat.mod_eq_of_lt hsv_lt] at hd
    exact hd
  have hmid_eq : WriteEnergy M n u.val * (M.q + 1) + cu.state.val = WriteEnergy M n v.val * (M.q + 1) + cv.state.val := by
    rw [hs_eq] at hval_eq
    exact Nat.mul_right_cancel hS_pos (Nat.add_right_cancel hval_eq)
  have hqu := cu.state.isLt; have hqv := cv.state.isLt
  have hq_eq : cu.state.val = cv.state.val := by
    have hd := congrArg (· % (M.q + 1)) hmid_eq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hqu, Nat.mod_eq_of_lt hqv] at hd
    exact hd
  have hw_eq : WriteEnergy M n u.val = WriteEnergy M n v.val := by
    rw [hq_eq] at hmid_eq
    exact Nat.mul_right_cancel (Nat.succ_pos M.q) (Nat.add_right_cancel hmid_eq)
  have hhd_eq : cu.head = cv.head := by omega
  have hinj := writeEnergy_state_head_inj_of_halts hru hrv huv hrunA
  rcases hinj with hne_w | hne_q | hne_h
  · exact hne_w hw_eq
  · exact hne_q (Fin.ext hq_eq)
  · exact hne_h hhd_eq

/-- Write-energy times head-span halting bound and `Problem3Robust` `<->` equivalence: (1) on
every halting run `M.run n T = .inl b` with `A := ActiveSteps M n T`,
`A <= (WriteEnergy M n A + 1) * (M.q + 1) * HeadSpan M n A`; and (2) `Problem3Robust` holds
iff no `(M, T)` computes `center` with `max (WriteEnergy M n (ActiveSteps M n (T n))) (HeadSpan M n (ActiveSteps M n (T n))) = n^{o(1)}`. -/
theorem problem3Robust_iff_writeEnergy_or_headSpan :
    (forall (M : Machine) (n T : Nat) (b : Bool), M.run n T = .inl b ->
      let A := ActiveSteps M n T
      A ≤ (WriteEnergy M n A + 1) * (M.q + 1) * HeadSpan M n A) ∧
    (Problem3Robust ↔ ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧
      forall k : Nat, exists N : Nat, forall n : Nat, N ≤ n ->
        (max (WriteEnergy M n (ActiveSteps M n (T n))) (HeadSpan M n (ActiveSteps M n (T n)))) ^ k ≤ n) := by
  refine ⟨activeSteps_le_writeEnergy_headSpan, ?_⟩
  refine ⟨fun hp3r ⟨M, T, hcomp, hws⟩ => hp3r ⟨M, fun n => ActiveSteps M n (T n), fun n => run_activeSteps_of_halts (hcomp n), ?_⟩,
          fun hnws ⟨M, T, hcomp, hT⟩ => hnws ⟨M, T, hcomp, ?_⟩⟩
  · refine subpoly_poly_closure (M.q + 1) (fun n => ?_) hws
    let A := ActiveSteps M n (T n)
    let mx := max (WriteEnergy M n A) (HeadSpan M n A)
    have hub := activeSteps_le_writeEnergy_headSpan M n (T n) (center n) (hcomp n)
    dsimp only at hub
    have hw_le : WriteEnergy M n A + 1 ≤ mx + 1 := by dsimp only [mx, A]; omega
    have hs_le : HeadSpan M n A ≤ mx + 1 := by dsimp only [mx, A]; omega
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_right (M.q + 1) hw_le) hs_le
    have h2 : (mx + 1) * (M.q + 1) * (mx + 1) ≤ (M.q + 1 + 1) * (mx + 1) ^ 2 := by
      rw [Nat.mul_comm (mx + 1) (M.q + 1), Nat.mul_assoc, ← sq_eq_mul_p3 (mx + 1)]
      exact Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_trans hub (Nat.le_trans h1 h2)
  · refine subpoly_poly_closure 2 (fun n => ?_) hT
    let A := ActiveSteps M n (T n)
    have hA_le : A ≤ T n := activeSteps_le_self M n (T n)
    have hw : WriteEnergy M n A ≤ T n := Nat.le_trans (writeEnergy_le_steps M n A) hA_le
    have hs : HeadSpan M n A ≤ 2 * T n + 1 := Nat.le_trans (headSpan_le_two_steps M n A) (by omega)
    have hmx : max (WriteEnergy M n A) (HeadSpan M n A) ≤ 2 * T n + 1 := by omega
    have hsq : 2 * T n + 1 ≤ (2 + 1) * (T n + 1) ^ 2 := by
      rw [sq_eq_mul_p3 (T n + 1), Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    exact Nat.le_trans hmx hsq

end Ruliology.CellularAutomata.Rule30Problem3Equivalences
