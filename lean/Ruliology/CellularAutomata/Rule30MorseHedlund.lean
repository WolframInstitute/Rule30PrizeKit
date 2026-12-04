module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Morse-Hedlund subword complexity, right-special branching, and `O(L)` automatic bounds

This module proves the Morse-Hedlund theorem (`1938`) and Cassaigne's right-special
factor growth law for binary sequences, gives exact symbolic-complexity and right-special
characterizations of `Problem1`, proves the computable finite-horizon complexity dichotomy,
proves Cobham's linear `O(L)` subword bound for `MSBAutomaton` sequences, and proves
the westward subword-complexity product bound across Rule 30 columns.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MorseHedlund
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
/-! ### 0. Finite Pigeonhole, `Fin (2 ^ L)` Subword Algebra, & Cartesian List Products -/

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

private theorem noDup_allFin : forall M : Nat, NoDup (allFin M)
  | 0 => trivial
  | M + 1 => by
    refine ⟨?_, ?_⟩
    · intro hm; rcases List.mem_map.mp hm with ⟨x, _, heq⟩; injection heq with hv; omega
    · have ih := noDup_allFin M
      clear noDup_allFin; revert ih; generalize allFin M = xs; intro ih
      induction xs with
      | nil => trivial
      | cons a as ihas =>
        rcases ih with ⟨hna, hnd⟩; refine ⟨?_, ihas hnd⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
        injection heq with hv; have hab : b = a := Fin.ext (by omega)
        exact hna (hab ▸ hb)

private theorem mem_of_filter {α : Type} {p : α -> Bool} {x : α} {xs : List α} (h : x ∈ xs.filter p) : x ∈ xs :=
  (List.mem_filter.mp h).1

private theorem noDup_filter {α : Type} (p : α -> Bool) : forall {xs : List α}, NoDup xs -> NoDup (xs.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hnx, hnd⟩ => by
    dsimp only [List.filter]; cases p x
    · exact noDup_filter p hnd
    · exact ⟨fun hm => hnx (mem_of_filter hm), noDup_filter p hnd⟩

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

private theorem noDup_eq_len {α : Type} [DecidableEq α] {xs ys : List α}
    (hndx : NoDup xs) (hndy : NoDup ys) (hiff : forall a : α, a ∈ xs ↔ a ∈ ys) : xs.length = ys.length := by
  have h1 := noDup_subset_len_le xs ys hndx (fun a ha => (hiff a).mp ha)
  have h2 := noDup_subset_len_le ys xs hndy (fun a ha => (hiff a).mpr ha)
  omega

private theorem noDup_map_inj {α β : Type} {f : α -> β} (hinj : forall a b, f a = f b -> a = b) :
    forall {xs : List α}, NoDup xs -> NoDup (xs.map f)
  | [], _ => trivial
  | x :: xs, ⟨hnx, hnd⟩ => by
    refine ⟨?_, noDup_map_inj hinj hnd⟩
    intro hm; rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    exact hnx (hinj y x heq ▸ hy)

private theorem noDup_append_disjoint {α : Type} : forall {xs ys : List α},
    NoDup xs -> NoDup ys -> (forall a, a ∈ xs -> a ∉ ys) -> NoDup (xs ++ ys)
  | [], _, _, hndy, _ => hndy
  | x :: xs, ys, ⟨hnx, hndx⟩, hndy, hdisj => by
    dsimp only [List.cons_append, NoDup]
    refine ⟨?_, noDup_append_disjoint hndx hndy (fun a ha => hdisj a (List.mem_cons_of_mem x ha))⟩
    intro hm; rcases List.mem_append.mp hm with h1 | h2
    · exact hnx h1
    · exact hdisj x List.mem_cons_self h2

private theorem list_pigeonhole {α : Type} [DecidableEq α] {S : List α} (g : Nat -> α)
    (hmem : forall k : Nat, k ≤ S.length -> g k ∈ S) :
    exists a b : Nat, a < b ∧ b ≤ S.length ∧ g a = g b := by
  refine Classical.byContradiction fun hnone => ?_
  have hnd : forall k : Nat, k ≤ S.length + 1 -> NoDup ((List.range k).map g) := by
    intro k; induction k with
    | zero => intros; trivial
    | succ m ih =>
      intro hm; rw [List.range_succ, List.map_append]; dsimp only [List.map]
      have ihm := ih (by omega)
      have hnot : g m ∉ (List.range m).map g := by
        intro hm_in; rcases List.mem_map.mp hm_in with ⟨a, ha, heq⟩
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
  have hsub : forall z, z ∈ (List.range (S.length + 1)).map g -> z ∈ S := by
    intro z hz; rcases List.mem_map.mp hz with ⟨k, hk, rfl⟩
    exact hmem k (by have := List.mem_range.mp hk; omega)
  have hle := noDup_subset_len_le ((List.range (S.length + 1)).map g) S (hnd (S.length + 1) (Nat.le_refl _)) hsub
  rw [List.length_map, List.length_range] at hle; omega

def mapProd {α β γ : Type} (f : α -> β -> γ) : List α -> List β -> List γ
  | [], _ => []
  | a :: as, bs => bs.map (f a) ++ mapProd f as bs

private theorem mapProd_length {α β γ : Type} (f : α -> β -> γ) : forall (as : List α) (bs : List β),
    (mapProd f as bs).length = as.length * bs.length
  | [], _ => by simp [mapProd]
  | a :: as, bs => by
    dsimp only [mapProd, List.length]
    rw [List.length_append, List.length_map, mapProd_length f as bs, Nat.add_mul, Nat.one_mul]; omega

private theorem mem_mapProd {α β γ : Type} (f : α -> β -> γ) : forall {as : List α} {bs : List β} {a : α} {b : β},
    a ∈ as -> b ∈ bs -> f a b ∈ mapProd f as bs
  | [], _, _, _, ha, _ => nomatch ha
  | x :: xs, bs, a, b, ha, hb => by
    dsimp only [mapProd]; rcases List.mem_cons.mp ha with rfl | hrest
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b, hb, rfl⟩))
    · exact List.mem_append.mpr (Or.inr (mem_mapProd f hrest hb))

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

theorem appendBit_lt {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : 2 * w.val + (if b then 1 else 0) < 2 ^ (k + 1) := by
  have hw := w.isLt; rw [Nat.pow_succ]; cases b <;> simp <;> omega

def appendBit {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : Fin (2 ^ (k + 1)) :=
  ⟨2 * w.val + (if b then 1 else 0), appendBit_lt w b⟩

theorem prependBit_lt {k : Nat} (b : Bool) (w : Fin (2 ^ k)) : (if b then 2 ^ k else 0) + w.val < 2 ^ (k + 1) := by
  have hw := w.isLt; rw [Nat.pow_succ]; cases b <;> simp <;> omega

def prependBit {k : Nat} (b : Bool) (w : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨(if b then 2 ^ k else 0) + w.val, prependBit_lt b w⟩

theorem edgeSrc_lt {k : Nat} (v : Nat) (hv : v < 2 ^ (k + 1)) : v / 2 < 2 ^ k := by
  rw [Nat.pow_succ] at hv; omega

def edgeSrc {k : Nat} (e : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨e.val / 2, edgeSrc_lt e.val e.isLt⟩

def edgeDst {k : Nat} (e : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨e.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

def headBit {k : Nat} (e : Fin (2 ^ (k + 1))) : Bool := decide (2 ^ k ≤ e.val)

def lastBit {k : Nat} (e : Fin (2 ^ (k + 1))) : Bool := decide (e.val % 2 = 1)

private theorem appendBit_inj {k : Nat} {w1 w2 : Fin (2 ^ k)} {b1 b2 : Bool} :
    appendBit w1 b1 = appendBit w2 b2 ↔ w1 = w2 ∧ b1 = b2 := by
  constructor
  · intro h; have hv := congrArg Fin.val h; dsimp only [appendBit] at hv
    cases b1 <;> cases b2 <;> simp at hv
    · exact ⟨Fin.ext (by omega), rfl⟩
    · omega
    · omega
    · exact ⟨Fin.ext (by omega), rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem edgeSrc_append {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : edgeSrc (appendBit w b) = w := by
  apply Fin.ext; dsimp only [edgeSrc, appendBit]; cases b <;> simp <;> omega

private theorem lastBit_append {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : lastBit (appendBit w b) = b := by
  dsimp only [lastBit, appendBit]; cases b <;> simp <;> omega

private theorem append_src_last_nat (v : Nat) :
    2 * (v / 2) + (if decide (v % 2 = 1) = true then 1 else 0) = v := by
  by_cases h : v % 2 = 1 <;> simp [h] <;> omega

private theorem append_src_last {k : Nat} (u : Fin (2 ^ (k + 1))) : appendBit (edgeSrc u) (lastBit u) = u := by
  apply Fin.ext; dsimp only [appendBit, edgeSrc, lastBit]; exact append_src_last_nat u.val

private theorem headBit_prepend {m : Nat} (b : Bool) (w : Fin (2 ^ m)) : headBit (prependBit b w) = b := by
  dsimp only [headBit, prependBit]; have hw := w.isLt; cases b <;> simp <;> omega

private theorem edgeDst_prepend {m : Nat} (b : Bool) (w : Fin (2 ^ m)) : edgeDst (prependBit b w) = w := by
  apply Fin.ext; dsimp only [edgeDst, prependBit]; have hw := w.isLt
  cases b
  · simp [Nat.mod_eq_of_lt hw]
  · simp only [↓reduceIte]
    exact (div_mod_unique (n := 2 ^ m + w.val) (d := 2 ^ m) (q := 1) (r := w.val) hw (by omega)).1

private theorem prepend_append_comm {m : Nat} (a : Bool) (w : Fin (2 ^ m)) (d : Bool) :
    prependBit a (appendBit w d) = appendBit (prependBit a w) d := by
  apply Fin.ext; dsimp only [prependBit, appendBit]; rw [Nat.pow_succ]; cases a <;> cases d <;> simp <;> omega

def subwordAt (f : Nat -> Bool) : (L : Nat) -> Nat -> Fin (2 ^ L)
  | 0, _ => ⟨0, by decide⟩
  | L + 1, t => prependBit (f t) (subwordAt f L (t + 1))

private theorem subwordAt_eq_append (f : Nat -> Bool) : forall (L t : Nat),
    subwordAt f (L + 1) t = appendBit (subwordAt f L t) (f (t + L))
  | 0, t => by
    apply Fin.ext; dsimp only [subwordAt, prependBit, appendBit]; cases f t <;> simp
  | L + 1, t => by
    change prependBit (f t) (subwordAt f (L + 1) (t + 1)) =
      appendBit (prependBit (f t) (subwordAt f L (t + 1))) (f (t + (L + 1)))
    rw [subwordAt_eq_append f L (t + 1), prepend_append_comm, show t + 1 + L = t + (L + 1) by omega]

/-! ### 1. Absence of Right-Special Factors & Sharp Periodicity Lock -/

def OccursFrom (f : Nat -> Bool) (T0 : Nat) {L : Nat} (w : Fin (2 ^ L)) : Prop :=
  exists t : Nat, T0 ≤ t ∧ subwordAt f L t = w

def RightSpecialFrom (f : Nat -> Bool) (T0 k : Nat) (w : Fin (2 ^ k)) : Prop :=
  OccursFrom f T0 (appendBit w false) ∧ OccursFrom f T0 (appendBit w true)

def AtMostFactorsFrom (f : Nat -> Bool) (T0 L M : Nat) : Prop :=
  exists S : List (Fin (2 ^ L)), S.length ≤ M ∧ forall t : Nat, T0 ≤ t -> subwordAt f L t ∈ S

private theorem lock_of_no_right_special {f : Nat -> Bool} {T0 k : Nat}
    (hnrs : forall w : Fin (2 ^ k), ¬ RightSpecialFrom f T0 k w) :
    forall d : Nat, forall {t1 t2 : Nat}, T0 ≤ t1 -> T0 ≤ t2 ->
      subwordAt f k t1 = subwordAt f k t2 ->
      subwordAt f k (t1 + d) = subwordAt f k (t2 + d) ∧ f (t1 + d) = f (t2 + d)
  | 0, t1, t2, ht1, ht2, heq => by
    rw [Nat.add_zero, Nat.add_zero]; refine ⟨heq, ?_⟩
    cases k with
    | zero =>
      have h1 : OccursFrom f T0 (appendBit (subwordAt f 0 t1) (f t1)) := ⟨t1, ht1, subwordAt_eq_append f 0 t1⟩
      have h2 : OccursFrom f T0 (appendBit (subwordAt f 0 t1) (f t2)) := ⟨t2, ht2, heq ▸ subwordAt_eq_append f 0 t2⟩
      by_cases hft : f t1 = f t2
      · exact hft
      · exfalso; apply hnrs (subwordAt f 0 t1)
        cases hb1 : f t1 <;> cases hb2 : f t2 <;> simp [hb1, hb2] at hft
        · rw [hb1] at h1; rw [hb2] at h2; exact ⟨h1, h2⟩
        · rw [hb1] at h1; rw [hb2] at h2; exact ⟨h2, h1⟩
    | succ m =>
      have hhd := congrArg headBit heq
      dsimp only [subwordAt] at hhd; rwa [headBit_prepend, headBit_prepend] at hhd
  | d + 1, t1, t2, ht1, ht2, heq => by
    obtain ⟨heq_d, _⟩ := lock_of_no_right_special hnrs d ht1 ht2 heq
    have hnext_bit : f (t1 + d + k) = f (t2 + d + k) := by
      let wd := subwordAt f k (t1 + d)
      have h1 : OccursFrom f T0 (appendBit wd (f (t1 + d + k))) :=
        ⟨t1 + d, by omega, by dsimp only [wd]; rw [← subwordAt_eq_append]⟩
      have h2 : OccursFrom f T0 (appendBit wd (f (t2 + d + k))) :=
        ⟨t2 + d, by omega, by dsimp only [wd]; rw [heq_d, ← subwordAt_eq_append]⟩
      by_cases hfb : f (t1 + d + k) = f (t2 + d + k)
      · exact hfb
      · exfalso; apply hnrs wd
        cases hb1 : f (t1 + d + k) <;> cases hb2 : f (t2 + d + k) <;> simp [hb1, hb2] at hfb
        · rw [hb1] at h1; rw [hb2] at h2; exact ⟨h1, h2⟩
        · rw [hb1] at h1; rw [hb2] at h2; exact ⟨h2, h1⟩
    have hstep_w : subwordAt f k (t1 + d + 1) = subwordAt f k (t2 + d + 1) := by
      have hw11 : subwordAt f (k + 1) (t1 + d) = subwordAt f (k + 1) (t2 + d) := by
        rw [subwordAt_eq_append, subwordAt_eq_append, heq_d, hnext_bit]
      have hdst := congrArg edgeDst hw11
      dsimp only [subwordAt] at hdst; rwa [edgeDst_prepend, edgeDst_prepend] at hdst
    have ih1 := lock_of_no_right_special hnrs 0 (by omega : T0 ≤ t1 + d + 1) (by omega : T0 ≤ t2 + d + 1) hstep_w
    rw [Nat.add_zero, Nat.add_zero] at ih1
    rwa [show t1 + (d + 1) = t1 + d + 1 by omega, show t2 + (d + 1) = t2 + d + 1 by omega]

/-- If no length-`k` factor occurring at `t >= T0` is right-special and `AtMostFactorsFrom f T0 k M`
holds (`1 <= M`), then `f` locks into a periodic tail with sharp period `1 <= P <= M`
(and unconditionally `1 <= P <= 2 ^ k` without any `AtMostFactorsFrom` assumption). -/
theorem no_right_special_forces_sharp_periodicity :
    (forall (f : Nat -> Bool) (T0 k M : Nat),
      1 ≤ M -> AtMostFactorsFrom f T0 k M ->
      (forall w : Fin (2 ^ k), ¬ RightSpecialFrom f T0 k w) ->
      exists t1 P : Nat, T0 ≤ t1 ∧ t1 + P ≤ T0 + M ∧ 1 ≤ P ∧ P ≤ M ∧
        forall t : Nat, t1 ≤ t -> f (t + P) = f t) ∧
    (forall (f : Nat -> Bool) (T0 k : Nat),
      (forall w : Fin (2 ^ k), ¬ RightSpecialFrom f T0 k w) -> EventuallyPeriodic f) := by
  have hsharp : forall (f : Nat -> Bool) (T0 k M : Nat),
      1 ≤ M -> AtMostFactorsFrom f T0 k M ->
      (forall w : Fin (2 ^ k), ¬ RightSpecialFrom f T0 k w) ->
      exists t1 P : Nat, T0 ≤ t1 ∧ t1 + P ≤ T0 + M ∧ 1 ≤ P ∧ P ≤ M ∧
        forall t : Nat, t1 ≤ t -> f (t + P) = f t := by
    intro f T0 k M hM ⟨S, hS_len, hS_mem⟩ hnrs
    obtain ⟨a, b, hab, hbS, heq_ab⟩ := list_pigeonhole (S := S) (fun j => subwordAt f k (T0 + j)) (fun j _ => hS_mem (T0 + j) (by omega))
    refine ⟨T0 + a, b - a, by omega, by omega, by omega, by omega, fun t ht => ?_⟩
    have hlock := (lock_of_no_right_special hnrs (t - (T0 + a)) (by omega : T0 ≤ T0 + a) (by omega : T0 ≤ T0 + b) heq_ab).2
    rw [show (T0 + a) + (t - (T0 + a)) = t by omega, show (T0 + b) + (t - (T0 + a)) = t + (b - a) by omega] at hlock; exact hlock.symm
  refine ⟨hsharp, fun f T0 k hnrs => ?_⟩
  have h_all : AtMostFactorsFrom f T0 k (2 ^ k) := ⟨allFin (2 ^ k), by rw [allFin_length]; exact Nat.le_refl _, fun _ _ => mem_allFin _ _⟩
  obtain ⟨t1, P, _, _, hP1, _, hper⟩ := hsharp f T0 k (2 ^ k) (Nat.two_pow_pos k) h_all hnrs
  exact ⟨t1, P, hP1, hper⟩

/-! ### 2. Cassaigne-Rauzy Factor Growth, Full Morse-Hedlund Theorem, & `Problem 1` Iff -/

private theorem exists_exact_occ_list (f : Nat -> Bool) (T0 L : Nat) :
    exists lk : List (Fin (2 ^ L)), NoDup lk ∧ forall w : Fin (2 ^ L), w ∈ lk ↔ OccursFrom f T0 w := by
  have haux : forall xs : List (Fin (2 ^ L)), NoDup xs ->
      exists ys : List (Fin (2 ^ L)), NoDup ys ∧ forall w : Fin (2 ^ L), w ∈ ys ↔ (w ∈ xs ∧ OccursFrom f T0 w) := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨[], trivial, fun w => ⟨(fun h => by nomatch h), (fun ⟨h, _⟩ => by nomatch h)⟩⟩
    | cons x rest ih =>
      intro ⟨hnx, hnd⟩
      obtain ⟨ys, hnd_y, hiff_y⟩ := ih hnd
      by_cases hocc : OccursFrom f T0 x
      · refine ⟨x :: ys, ⟨fun hm => hnx ((hiff_y x).mp hm).1, hnd_y⟩, fun w => ⟨?_, ?_⟩⟩
        · intro hw; rcases List.mem_cons.mp hw with rfl | hrest
          · exact ⟨List.mem_cons_self, hocc⟩
          · exact ⟨List.mem_cons_of_mem x ((hiff_y w).mp hrest).1, ((hiff_y w).mp hrest).2⟩
        · rintro ⟨hw_in, hw_occ⟩; rcases List.mem_cons.mp hw_in with rfl | hrest
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x ((hiff_y w).mpr ⟨hrest, hw_occ⟩)
      · refine ⟨ys, hnd_y, fun w => ⟨fun hw => ⟨List.mem_cons_of_mem x ((hiff_y w).mp hw).1, ((hiff_y w).mp hw).2⟩, ?_⟩⟩
        rintro ⟨hw_in, hw_occ⟩; rcases List.mem_cons.mp hw_in with rfl | hrest
        · exact absurd hw_occ hocc
        · exact (hiff_y w).mpr ⟨hrest, hw_occ⟩
  obtain ⟨lk, hnd, hiff⟩ := haux (allFin (2 ^ L)) (noDup_allFin _)
  exact ⟨lk, hnd, fun w => ⟨fun hw => (hiff w).mp hw |>.2, fun ho => (hiff w).mpr ⟨mem_allFin _ w, ho⟩⟩⟩

private theorem cassaigne_growth_step {f : Nat -> Bool} {T0 k : Nat}
    {lk : List (Fin (2 ^ k))} {lk1 : List (Fin (2 ^ (k + 1)))}
    (hnd0 : NoDup lk) (hiff0 : forall w, w ∈ lk ↔ OccursFrom f T0 w)
    (hnd1 : NoDup lk1) (hiff1 : forall u, u ∈ lk1 ↔ OccursFrom f T0 u) :
    lk.length ≤ lk1.length ∧
    ((exists w : Fin (2 ^ k), RightSpecialFrom f T0 k w) -> lk.length + 1 ≤ lk1.length) := by
  let L0 := (lk.filter (fun w => decide (appendBit w false ∈ lk1))).map (fun w => appendBit w false)
  let L1 := (lk.filter (fun w => decide (appendBit w true ∈ lk1))).map (fun w => appendBit w true)
  have hnd_L0 : NoDup L0 := noDup_map_inj (fun _ _ h => (appendBit_inj.mp h).1) (noDup_filter _ hnd0)
  have hnd_L1 : NoDup L1 := noDup_map_inj (fun _ _ h => (appendBit_inj.mp h).1) (noDup_filter _ hnd0)
  have hdisj : forall u, u ∈ L0 -> u ∉ L1 := by
    intro u hu0 hu1
    rcases List.mem_map.mp hu0 with ⟨v0, _, heq0⟩
    rcases List.mem_map.mp hu1 with ⟨v1, _, heq1⟩
    rw [← heq0] at heq1; exact absurd (appendBit_inj.mp heq1).2 (by decide)
  have hnd_app : NoDup (L0 ++ L1) := noDup_append_disjoint hnd_L0 hnd_L1 hdisj
  have heq_lk1 : lk1.length = (lk.filter (fun w => decide (appendBit w false ∈ lk1))).length +
      (lk.filter (fun w => decide (appendBit w true ∈ lk1))).length := by
    have hl := noDup_eq_len hnd1 hnd_app (fun u => ⟨?_, ?_⟩)
    · rw [hl, List.length_append]; dsimp only [L0, L1]; rw [List.length_map, List.length_map]
    · intro hu1
      obtain ⟨t, ht, hsub_u⟩ := (hiff1 u).mp hu1
      rw [subwordAt_eq_append] at hsub_u
      have hw_in : subwordAt f k t ∈ lk := (hiff0 _).mpr ⟨t, ht, rfl⟩
      cases hb : f (t + k)
      · rw [hb] at hsub_u; subst hsub_u
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨subwordAt f k t, List.mem_filter.mpr ⟨hw_in, decide_eq_true hu1⟩, rfl⟩))
      · rw [hb] at hsub_u; subst hsub_u
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨subwordAt f k t, List.mem_filter.mpr ⟨hw_in, decide_eq_true hu1⟩, rfl⟩))
    · intro hu_app; rcases List.mem_append.mp hu_app with h0 | h1
      · rcases List.mem_map.mp h0 with ⟨w, hw, rfl⟩; exact of_decide_eq_true (List.mem_filter.mp hw).2
      · rcases List.mem_map.mp h1 with ⟨w, hw, rfl⟩; exact of_decide_eq_true (List.mem_filter.mp hw).2
  -- Count filter sum on lk: every w ∈ lk satisfies p0 w || p1 w = true, and RS witness satisfies p0 w && p1 w = true!
  let p0 : Fin (2 ^ k) -> Bool := fun w => decide (appendBit w false ∈ lk1)
  let p1 : Fin (2 ^ k) -> Bool := fun w => decide (appendBit w true ∈ lk1)
  have hall_or : forall w, w ∈ lk -> (p0 w || p1 w) = true := by
    intro w hw
    obtain ⟨t, ht, hsub⟩ := (hiff0 w).mp hw
    have hu1 : appendBit w (f (t + k)) ∈ lk1 := (hiff1 _).mpr ⟨t, ht, by rw [subwordAt_eq_append, hsub]⟩
    cases hb : f (t + k)
    · rw [hb] at hu1; dsimp only [p0]; rw [decide_eq_true hu1]; rfl
    · rw [hb] at hu1; dsimp only [p1]; rw [decide_eq_true hu1, Bool.or_true]
  have hsum_eq : forall xs : List (Fin (2 ^ k)), (forall w, w ∈ xs -> (p0 w || p1 w) = true) ->
      (xs.filter p0).length + (xs.filter p1).length = xs.length + (xs.filter (fun w => p0 w && p1 w)).length := by
    intro xs; induction xs with
    | nil => intros; rfl
    | cons x rest ih =>
      intro hor
      have hx_or := hor x List.mem_cons_self
      have ihr := ih (fun w hw => hor w (List.mem_cons_of_mem x hw))
      cases hp0 : p0 x <;> cases hp1 : p1 x <;> simp [hp0, hp1] at hx_or
      · simp only [List.filter, hp0, hp1, Bool.false_and, List.length]; omega
      · simp only [List.filter, hp0, hp1, Bool.and_false, List.length]; omega
      · simp only [List.filter, hp0, hp1, Bool.true_and, List.length]; omega
  have hlen_tot := hsum_eq lk hall_or
  dsimp only [p0, p1] at hlen_tot
  rw [heq_lk1, hlen_tot]
  refine ⟨by omega, fun ⟨w, ho0, ho1⟩ => ?_⟩
  have hw_lk : w ∈ lk := by
    obtain ⟨t, ht, hsub⟩ := ho0
    rw [subwordAt_eq_append] at hsub
    exact (hiff0 w).mpr ⟨t, ht, (appendBit_inj.mp hsub).1⟩
  have hw_both : w ∈ lk.filter (fun z => decide (appendBit z false ∈ lk1) && decide (appendBit z true ∈ lk1)) := by
    refine List.mem_filter.mpr ⟨hw_lk, ?_⟩
    rw [decide_eq_true ((hiff1 _).mpr ho0), decide_eq_true ((hiff1 _).mpr ho1)]; rfl
  cases hfl : lk.filter (fun z => decide (appendBit z false ∈ lk1) && decide (appendBit z true ∈ lk1)) with
  | nil => rw [hfl] at hw_both; nomatch hw_both
  | cons _ _ => dsimp only [List.length]; omega

/-- Full two-way Morse-Hedlund theorem (`EventuallyPeriodic f <-> exists T0 L, AtMostFactorsFrom f T0 L L`)
and exact `Problem1` equivalences in terms of tail factor complexity `>= L + 1` and
right-special branching factors at every length `k`. -/
theorem morse_hedlund_characterization_and_problem1_iff :
    (forall f : Nat -> Bool,
      EventuallyPeriodic f ↔ exists T0 L : Nat, AtMostFactorsFrom f T0 L L) ∧
    (forall (f : Nat -> Bool) (T0 L : Nat), 1 ≤ L -> AtMostFactorsFrom f T0 L L ->
      exists t1 P : Nat, T0 ≤ t1 ∧ 1 ≤ P ∧ P ≤ L ∧ forall t : Nat, t1 ≤ t -> f (t + P) = f t) ∧
    (Problem1 ↔ forall T0 L : Nat, ¬ AtMostFactorsFrom center T0 L L) ∧
    (Problem1 ↔ forall T0 k : Nat, exists w : Fin (2 ^ k), RightSpecialFrom center T0 k w) := by
  have hmh_Period : forall (f : Nat -> Bool) (T0 L : Nat), 1 ≤ L -> AtMostFactorsFrom f T0 L L ->
      exists t1 P : Nat, T0 ≤ t1 ∧ 1 ≤ P ∧ P ≤ L ∧ forall t : Nat, t1 ≤ t -> f (t + P) = f t := by
    intro f T0 L hL ⟨SL, hSL_len, hSL_mem⟩
    obtain ⟨lL, hndL, hiffL⟩ := exists_exact_occ_list f T0 L
    have hlL_le : lL.length ≤ L := Nat.le_trans (noDup_subset_len_le lL SL hndL (fun w hw => by
      obtain ⟨t, ht, rfl⟩ := (hiffL w).mp hw; exact hSL_mem t ht)) hSL_len
    -- Show there is some k < L with no right-special factor and |lk| <= L:
    have hex_no_rs : exists k : Nat, k < L ∧ AtMostFactorsFrom f T0 k L ∧ (forall w : Fin (2 ^ k), ¬ RightSpecialFrom f T0 k w) := by
      refine Classical.byContradiction fun h_all_rs => ?_
      have hmono : forall (b a : Nat), a ≤ b -> forall (la : List (Fin (2 ^ a))) (lb : List (Fin (2 ^ b))),
          NoDup la -> (forall w, w ∈ la ↔ OccursFrom f T0 w) ->
          NoDup lb -> (forall w, w ∈ lb ↔ OccursFrom f T0 w) -> la.length ≤ lb.length := by
        intro b; induction b with
        | zero =>
          intro a ha0 la lb hnda hiffa hndb hiffb
          have ha_z : a = 0 := by omega
          subst ha_z; have he := noDup_eq_len hnda hndb (fun w => (hiffa w).trans (hiffb w).symm); omega
        | succ v ihv =>
          intro a hav la lb1 hnda hiffa hndb1 hiffb1
          by_cases ha_eq : a = v + 1
          · subst ha_eq; have he := noDup_eq_len hnda hndb1 (fun w => (hiffa w).trans (hiffb1 w).symm); omega
          · obtain ⟨lb0, hndb0, hiffb0⟩ := exists_exact_occ_list f T0 v
            have h1 := ihv a (by omega) la lb0 hnda hiffa hndb0 hiffb0
            have h2 := (cassaigne_growth_step hndb0 hiffb0 hndb1 hiffb1).1
            omega
      have hgrow : forall j : Nat, j ≤ L -> forall lj : List (Fin (2 ^ j)),
          NoDup lj -> (forall w, w ∈ lj ↔ OccursFrom f T0 w) -> j + 1 ≤ lj.length := by
        intro j; induction j with
        | zero =>
          intro _ l0 _ hiff0
          have h0_in : subwordAt f 0 T0 ∈ l0 := (hiff0 _).mpr ⟨T0, Nat.le_refl _, rfl⟩
          cases hl0_c : l0 with | nil => rw [hl0_c] at h0_in; nomatch h0_in | cons _ _ => dsimp only [List.length]; omega
        | succ m ihm =>
          intro hmL lm1 hnd_m1 hiff_m1
          obtain ⟨lm, hnd_m, hiff_m⟩ := exists_exact_occ_list f T0 m
          have ihm_le := ihm (by omega) lm hnd_m hiff_m
          have hlm_le_L : lm.length ≤ L := Nat.le_trans (hmono L m (by omega) lm lL hnd_m hiff_m hndL hiffL) hlL_le
          have hrs_m : exists w : Fin (2 ^ m), RightSpecialFrom f T0 m w := by
            refine Classical.byContradiction fun hnrs =>
              h_all_rs ⟨m, by omega, ⟨lm, hlm_le_L, fun t ht => (hiff_m _).mpr ⟨t, ht, rfl⟩⟩, fun w hw => hnrs ⟨w, hw⟩⟩
          have hstep := (cassaigne_growth_step hnd_m hiff_m hnd_m1 hiff_m1).2 hrs_m
          omega
      have hL1 := hgrow L (Nat.le_refl L) lL hndL hiffL
      omega
    obtain ⟨k, _, hatm, hnrs⟩ := hex_no_rs
    obtain ⟨t1, P, ht1, _, hP1, hPL, hper⟩ := no_right_special_forces_sharp_periodicity.1 f T0 k L hL hatm hnrs
    exact ⟨t1, P, ht1, hP1, hPL, hper⟩
  have hev_iff : forall f : Nat -> Bool, EventuallyPeriodic f ↔ exists T0 L : Nat, AtMostFactorsFrom f T0 L L := by
    intro f; constructor
    · rintro ⟨T0, P, hP_pos, hper⟩
      refine ⟨T0, P, (List.range P).map (fun r => subwordAt f P (T0 + r)), by rw [List.length_map, List.length_range]; exact Nat.le_refl P, fun t ht => ?_⟩
      have hper_mul : forall (q x : Nat), T0 ≤ x -> f (x + q * P) = f x := by
        intro q; induction q with
        | zero => intro x _; simp
        | succ u ih => intro x hx; rw [show x + (u + 1) * P = (x + u * P) + P by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc], hper (x + u * P) (by omega), ih x hx]
      let r := (t - T0) % P
      let q := (t - T0) / P
      have hr_lt : r < P := Nat.mod_lt _ hP_pos
      have ht_decomp : t = (T0 + r) + q * P := by
        have hm := Nat.mod_add_div (t - T0) P; dsimp only [r, q]; rw [Nat.mul_comm] at hm; omega
      have hsub_eq : forall (len x : Nat), T0 ≤ x -> subwordAt f len (x + q * P) = subwordAt f len x := by
        intro len; induction len with
        | zero => intros; rfl
        | succ m ihm =>
          intro x hx; dsimp only [subwordAt]
          rw [hper_mul q x hx, show x + q * P + 1 = (x + 1) + q * P by omega, ihm (x + 1) (by omega)]
      refine List.mem_map.mpr ⟨r, List.mem_range.mpr hr_lt, ?_⟩
      rw [ht_decomp, hsub_eq P (T0 + r) (by omega)]
    · rintro ⟨T0, L, hatm⟩
      by_cases hL0 : L = 0
      · subst hL0; rcases hatm with ⟨S, hS0, hmem⟩
        cases hSc : S with | nil => exact absurd (hmem T0 (Nat.le_refl _)) (by rw [hSc]; intro h; nomatch h) | cons _ _ => rw [hSc] at hS0; dsimp only [List.length] at hS0; omega
      · obtain ⟨t1, P, _, hP1, _, hper⟩ := hmh_Period f T0 L (by omega) hatm
        exact ⟨t1, P, hP1, hper⟩
  refine ⟨hev_iff, hmh_Period, ?_, ?_⟩
  · dsimp only [Problem1]; rw [hev_iff center]; constructor
    · intro hnot T0 L hatm; exact hnot ⟨T0, L, hatm⟩
    · intro hall ⟨T0, L, hatm⟩; exact hall T0 L hatm
  · dsimp only [Problem1]; constructor
    · intro hp1 T0 k
      refine Classical.byContradiction fun hno => ?_
      exact hp1 (no_right_special_forces_sharp_periodicity.2 center T0 k (fun w hrs => hno ⟨w, hrs⟩))
    · intro hall_rs ⟨T0, P, hP_pos, hper⟩
      obtain ⟨w, ⟨t1, ht1, hw1⟩, ⟨t2, ht2, hw2⟩⟩ := hall_rs T0 P
      rw [subwordAt_eq_append] at hw1 hw2
      obtain ⟨heq1, hb1⟩ := appendBit_inj.mp hw1
      obtain ⟨heq2, hb2⟩ := appendBit_inj.mp hw2
      have hsame_w : subwordAt center P t1 = subwordAt center P t2 := heq1.trans heq2.symm
      cases P with
      | zero => omega
      | succ m =>
        have hhd := congrArg headBit hsame_w
        dsimp only [subwordAt] at hhd; rw [headBit_prepend, headBit_prepend] at hhd
        rw [hper t1 ht1] at hb1; rw [hper t2 ht2] at hb2
        rw [hb1, hb2] at hhd; nomatch hhd

/-! ### 3. Computable Finite-Horizon Factor Complexity Dichotomy -/

def hasWindowOcc (f : Nat -> Bool) (T0 : Nat) : (N : Nat) -> {L : Nat} -> Fin (2 ^ L) -> Bool
  | 0, _, _ => false
  | N + 1, _, w => decide (subwordAt f _ T0 = w) || hasWindowOcc f (T0 + 1) N w

def windowFactorCount (f : Nat -> Bool) (T0 N L : Nat) : Nat :=
  ((allFin (2 ^ L)).filter (hasWindowOcc f T0 N)).length

private theorem hasWindowOcc_iff (f : Nat -> Bool) : forall (N T0 : Nat) {L : Nat} (w : Fin (2 ^ L)),
    hasWindowOcc f T0 N w = true ↔ exists j : Nat, j < N ∧ subwordAt f L (T0 + j) = w
  | 0, _, _, _ => ⟨(fun h => by nomatch h), (fun ⟨_, hj, _⟩ => by omega)⟩
  | N + 1, T0, L, w => by
    dsimp only [hasWindowOcc]; rw [Bool.or_eq_true, decide_eq_true_eq, hasWindowOcc_iff f N (T0 + 1) w]
    constructor
    · rintro (h0 | ⟨j, hj, hsub⟩)
      · exact ⟨0, by omega, by rwa [Nat.add_zero]⟩
      · exact ⟨j + 1, by omega, by rwa [show T0 + (j + 1) = (T0 + 1) + j by omega]⟩
    · rintro ⟨j, hj, hsub⟩; cases j with
      | zero => rw [Nat.add_zero] at hsub; exact Or.inl hsub
      | succ u => exact Or.inr ⟨u, by omega, by rwa [show (T0 + 1) + u = T0 + (u + 1) by omega]⟩

/-- Computable finite-horizon factor complexity dichotomy: `EventuallyPeriodic f` (`T0, P >= 1`)
caps `windowFactorCount f 0 N L <= T0 + P` uniformly across all `N` and `L`, whereas under
`Problem1`, every tail `T0` and length `L` achieves `L + 1 <= windowFactorCount center T0 N L`
for some finite horizon `N`. -/
theorem computable_window_complexity_dichotomy :
    (forall (f : Nat -> Bool) (T0 P : Nat), 1 ≤ P -> (forall t : Nat, T0 ≤ t -> f (t + P) = f t) ->
      forall N L : Nat, windowFactorCount f 0 N L ≤ T0 + P) ∧
    (Problem1 -> forall T0 L : Nat, exists N : Nat, L + 1 ≤ windowFactorCount center T0 N L) := by
  refine ⟨fun f T0 P hP hper N L => ?_, fun hp1 T0 L => ?_⟩
  · let cover : List (Fin (2 ^ L)) := (List.range (T0 + P)).map (fun s => subwordAt f L s)
    have hper_mul : forall (q x : Nat), T0 ≤ x -> f (x + q * P) = f x := by
      intro q; induction q with
      | zero => intro x _; simp
      | succ u ih => intro x hx; rw [show x + (u + 1) * P = (x + u * P) + P by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc], hper (x + u * P) (by omega), ih x hx]
    have hsub_mul : forall (q len x : Nat), T0 ≤ x -> subwordAt f len (x + q * P) = subwordAt f len x := by
      intro q len; induction len with
      | zero => intros; rfl
      | succ m ihm => intro x hx; dsimp only [subwordAt]; rw [hper_mul q x hx, show x + q * P + 1 = (x + 1) + q * P by omega, ihm (x + 1) (by omega)]
    have hsub_cover : forall w : Fin (2 ^ L), w ∈ (allFin (2 ^ L)).filter (hasWindowOcc f 0 N) -> w ∈ cover := by
      intro w hw
      obtain ⟨t, _, rfl⟩ := (hasWindowOcc_iff f N 0 w).mp (List.mem_filter.mp hw).2
      rw [Nat.zero_add]
      by_cases ht : t < T0
      · exact List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩
      · let r := (t - T0) % P
        let q := (t - T0) / P
        have hr_lt : r < P := Nat.mod_lt _ hP
        have ht_eq : t = (T0 + r) + q * P := by have hm := Nat.mod_add_div (t - T0) P; dsimp only [r, q]; rw [Nat.mul_comm] at hm; omega
        refine List.mem_map.mpr ⟨T0 + r, List.mem_range.mpr (by omega), ?_⟩
        rw [ht_eq, hsub_mul q L (T0 + r) (by omega)]
    have hle := noDup_subset_len_le _ cover (noDup_filter _ (noDup_allFin _)) hsub_cover
    dsimp only [windowFactorCount]; dsimp only [cover] at hle; rw [List.length_map, List.length_range] at hle; exact hle
  · obtain ⟨lk, hnd_k, hiff_k⟩ := exists_exact_occ_list center T0 L
    have hgt_L : L + 1 ≤ lk.length := by
      refine Classical.byContradiction fun hle => ?_
      have hatm : AtMostFactorsFrom center T0 L L := ⟨lk, by omega, fun t ht => (hiff_k _).mpr ⟨t, ht, rfl⟩⟩
      exact morse_hedlund_characterization_and_problem1_iff.2.2.1.mp hp1 T0 L hatm
    -- Since lk is finite and every w ∈ lk occurs at some t >= T0, find a common horizon N covering all of lk!
    have hex_N : forall xs : List (Fin (2 ^ L)), (forall w, w ∈ xs -> OccursFrom center T0 w) ->
        exists N : Nat, forall w, w ∈ xs -> hasWindowOcc center T0 N w = true := by
      intro xs; induction xs with
      | nil => intros; exact ⟨0, fun _ h => nomatch h⟩
      | cons x rest ih =>
        intro hall
        obtain ⟨tx, htx_ge, htx_eq⟩ := hall x List.mem_cons_self
        obtain ⟨N_rest, hN_rest⟩ := ih (fun w hw => hall w (List.mem_cons_of_mem x hw))
        let N := (tx - T0 + 1) + N_rest
        refine ⟨N, fun w hw => (hasWindowOcc_iff center N T0 w).mpr ?_⟩
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact ⟨tx - T0, by dsimp only [N]; omega, by rwa [show T0 + (tx - T0) = tx by omega]⟩
        · obtain ⟨j, hj, hsub⟩ := (hasWindowOcc_iff center N_rest T0 w).mp (hN_rest w hmem)
          exact ⟨j, by dsimp only [N]; omega, hsub⟩
    obtain ⟨N, hN⟩ := hex_N lk (fun w hw => (hiff_k w).mp hw)
    refine ⟨N, ?_⟩
    have hsub : lk.length ≤ windowFactorCount center T0 N L :=
      noDup_subset_len_le lk ((allFin (2 ^ L)).filter (hasWindowOcc center T0 N)) hnd_k
        (fun w hw => List.mem_filter.mpr ⟨mem_allFin _ w, hN w hw⟩)
    omega

/-! ### 4. Cobham's `O(L)` Linear Subword Complexity Bound for `MSBAutomaton` Sequences -/

structure MSBAutomaton where
  q : Nat
  init : Fin (q + 1)
  step : Fin (q + 1) -> Bool -> Fin (q + 1)
  out : Fin (q + 1) -> Bool
  norm_zero : step init false = init

def MSBAutomaton.runMSB (A : MSBAutomaton) : Nat -> Fin (A.q + 1)
  | 0 => A.init
  | n + 1 => A.step (A.runMSB ((n + 1) / 2)) (decide ((n + 1) % 2 = 1))
termination_by n => n
decreasing_by omega

def MSBAutomaton.eval (A : MSBAutomaton) (n : Nat) : Bool := A.out (A.runMSB n)

def feedMSB (A : MSBAutomaton) : {m : Nat} -> Fin (A.q + 1) -> Fin (2 ^ m) -> Fin (A.q + 1)
  | 0, st, _ => st
  | _ + 1, st, u => A.step (feedMSB A st (edgeSrc u)) (lastBit u)

private theorem runMSB_double_bit (A : MSBAutomaton) (x : Nat) (b : Bool) :
    A.runMSB (2 * x + (if b then 1 else 0)) = A.step (A.runMSB x) b := by
  by_cases hx0 : x = 0 ∧ b = false
  · rcases hx0 with ⟨rfl, rfl⟩; simp [MSBAutomaton.runMSB, A.norm_zero]
  · have hpos : 1 ≤ 2 * x + (if b then 1 else 0) := by cases b <;> simp at hx0 ⊢ <;> omega
    let k := 2 * x + (if b then 1 else 0) - 1
    have hk : 2 * x + (if b then 1 else 0) = k + 1 := by omega
    rw [hk, MSBAutomaton.runMSB]
    have hdiv : (k + 1) / 2 = x := by rw [← hk]; cases b <;> simp <;> omega
    have hmod : decide ((k + 1) % 2 = 1) = b := by rw [← hk]; cases b <;> simp <;> omega
    rw [hdiv, hmod]

theorem runMSB_shift_add (A : MSBAutomaton) : forall (m n : Nat) (u : Fin (2 ^ m)),
    A.runMSB (2 ^ m * n + u.val) = feedMSB A (A.runMSB n) u
  | 0, n, u => by
    have hu0 : u.val = 0 := by have := u.isLt; omega
    rw [hu0, show 2 ^ 0 * n + 0 = n by omega]; rfl
  | m + 1, n, u => by
    conv => lhs; rw [← append_src_last u]
    dsimp only [appendBit, feedMSB]
    have harith : 2 ^ (m + 1) * n + (2 * (edgeSrc u).val + (if lastBit u then 1 else 0)) =
        2 * (2 ^ m * n + (edgeSrc u).val) + (if lastBit u then 1 else 0) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]; omega
    rw [harith, runMSB_double_bit, runMSB_shift_add A m n (edgeSrc u)]

def autoBlockWord (A : MSBAutomaton) (m : Nat) (s0 s1 : Fin (A.q + 1)) (r : Fin (2 ^ m)) : Fin (2 ^ (2 ^ m)) :=
  subwordAt (fun j =>
    if hrj : r.val + j < 2 ^ m then A.out (feedMSB A s0 ⟨r.val + j, hrj⟩)
    else A.out (feedMSB A s1 ⟨(r.val + j) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩)) (2 ^ m) 0

private theorem subwordAt_congr {f g : Nat -> Bool} : forall (L t1 t2 : Nat),
    (forall j : Nat, j < L -> f (t1 + j) = g (t2 + j)) -> subwordAt f L t1 = subwordAt g L t2
  | 0, _, _, _ => rfl
  | L + 1, t1, t2, h => by
    dsimp only [subwordAt]
    have h0 := h 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at h0
    rw [h0, subwordAt_congr L (t1 + 1) (t2 + 1) (fun j hj => by
      have hj1 := h (j + 1) (by omega)
      rwa [show t1 + (j + 1) = (t1 + 1) + j by omega, show t2 + (j + 1) = (t2 + 1) + j by omega] at hj1)]

/-- Cobham's linear subword complexity bound for `MSBAutomaton` sequences: for every `m : Nat`,
`A.eval` exhibits at most `(A.q + 1) * (A.q + 1) * 2 ^ m` distinct subwords of length `2 ^ m`
across all of `Nat`. -/
theorem cobham_msb_automatic_linear_complexity_bound (A : MSBAutomaton) (m : Nat) :
    AtMostFactorsFrom A.eval 0 (2 ^ m) ((A.q + 1) * (A.q + 1) * 2 ^ m) ∧
    forall N : Nat, windowFactorCount A.eval 0 N (2 ^ m) ≤ (A.q + 1) * (A.q + 1) * 2 ^ m := by
  let pairs := mapProd Prod.mk (allFin (A.q + 1)) (allFin (A.q + 1))
  let S_auto := mapProd (fun p r => autoBlockWord A m p.1 p.2 r) pairs (allFin (2 ^ m))
  have hlen_S : S_auto.length = (A.q + 1) * (A.q + 1) * 2 ^ m := by
    dsimp only [S_auto, pairs]; rw [mapProd_length, mapProd_length, allFin_length, allFin_length]
  have hmem_S : forall t : Nat, subwordAt A.eval (2 ^ m) t ∈ S_auto := by
    intro t
    let q := t / 2 ^ m
    let r : Fin (2 ^ m) := ⟨t % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩
    have ht_eq : t = 2 ^ m * q + r.val := by
      have hm := Nat.mod_add_div t (2 ^ m); dsimp only [q, r]; omega
    have hword_eq : subwordAt A.eval (2 ^ m) t = autoBlockWord A m (A.runMSB q) (A.runMSB (q + 1)) r := by
      dsimp only [autoBlockWord]
      refine subwordAt_congr (2 ^ m) t 0 (fun j hj => ?_)
      rw [Nat.zero_add]; dsimp only [MSBAutomaton.eval]
      by_cases hrj : r.val + j < 2 ^ m
      · simp only [hrj, ↓reduceDIte]
        have htj : t + j = 2 ^ m * q + (r.val + j) := by omega
        rw [htj, runMSB_shift_add A m q ⟨r.val + j, hrj⟩]
      · simp only [hrj, ↓reduceDIte]
        let u_val := (r.val + j) - 2 ^ m
        have hu_lt : u_val < 2 ^ m := by have := r.isLt; omega
        have hmod_eq : (r.val + j) % 2 ^ m = u_val := by
          exact (div_mod_unique (n := r.val + j) (d := 2 ^ m) (q := 1) (r := u_val) hu_lt (by omega)).1
        have htj : t + j = 2 ^ m * (q + 1) + u_val := by rw [Nat.mul_add, Nat.mul_one]; omega
        have hfin_eq : (⟨(r.val + j) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m)) = ⟨u_val, hu_lt⟩ := Fin.ext hmod_eq
        rw [hfin_eq, htj, runMSB_shift_add A m (q + 1) ⟨u_val, hu_lt⟩]
    rw [hword_eq]
    exact mem_mapProd _ (mem_mapProd _ (mem_allFin _ _) (mem_allFin _ _)) (mem_allFin _ _)
  refine ⟨⟨S_auto, by rw [hlen_S]; exact Nat.le_refl _, fun t _ => hmem_S t⟩, fun N => ?_⟩
  have hle := noDup_subset_len_le ((allFin (2 ^ (2 ^ m))).filter (hasWindowOcc A.eval 0 N)) S_auto
    (noDup_filter _ (noDup_allFin _)) (fun w hw => by
      obtain ⟨j, _, rfl⟩ := (hasWindowOcc_iff A.eval N 0 w).mp (List.mem_filter.mp hw).2
      exact hmem_S (0 + j))
  dsimp only [windowFactorCount]; rwa [hlen_S] at hle

/-! ### 5. Rule 30 Westward Subword Inversion & Column Factor-Complexity Product -/

def colSeq (i : Int) (t : Nat) : Bool := cell t i

def invertWestSubword : (L : Nat) -> Fin (2 ^ (L + 1)) -> Fin (2 ^ L) -> Fin (2 ^ L)
  | 0, _, _ => ⟨0, by decide⟩
  | L + 1, wi, wi1 =>
    prependBit (headBit (edgeDst wi) ^^ (headBit wi || headBit wi1))
      (invertWestSubword L (edgeDst wi) (edgeDst wi1))

private theorem invertWestSubword_spec (i : Int) : forall (L t : Nat),
    invertWestSubword L (subwordAt (colSeq i) (L + 1) t) (subwordAt (colSeq (i + 1)) L t) =
      subwordAt (colSeq (i - 1)) L t
  | 0, _ => rfl
  | L + 1, t => by
    change prependBit (headBit (edgeDst (subwordAt (colSeq i) (L + 2) t)) ^^
        (headBit (subwordAt (colSeq i) (L + 2) t) || headBit (subwordAt (colSeq (i + 1)) (L + 1) t)))
      (invertWestSubword L (edgeDst (subwordAt (colSeq i) (L + 2) t)) (edgeDst (subwordAt (colSeq (i + 1)) (L + 1) t))) =
      prependBit (colSeq (i - 1) t) (subwordAt (colSeq (i - 1)) L (t + 1))
    have h1 : edgeDst (subwordAt (colSeq i) (L + 2) t) = subwordAt (colSeq i) (L + 1) (t + 1) := edgeDst_prepend _ _
    have h2 : headBit (subwordAt (colSeq i) (L + 2) t) = colSeq i t := headBit_prepend _ _
    have h3 : headBit (subwordAt (colSeq i) (L + 1) (t + 1)) = colSeq i (t + 1) := headBit_prepend _ _
    have h4 : headBit (subwordAt (colSeq (i + 1)) (L + 1) t) = colSeq (i + 1) t := headBit_prepend _ _
    have h5 : edgeDst (subwordAt (colSeq (i + 1)) (L + 1) t) = subwordAt (colSeq (i + 1)) L (t + 1) := edgeDst_prepend _ _
    rw [h1, h2, h3, h4, h5, invertWestSubword_spec i L (t + 1)]
    congr 1; dsimp only [colSeq, cell, rule]
    rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Universal westward subword-complexity product bound across Rule 30 spacetime columns:
`subwordAt (colSeq (i - 1)) L t` is deterministically decoded from `(colSeq i, colSeq (i + 1))`,
bounding both computable `windowFactorCount` and tail `AtMostFactorsFrom` by the product
of the two adjacent eastern column complexities. -/
theorem rule30_westward_factor_product_and_column_bridge (i : Int) :
    (forall (L t : Nat),
      invertWestSubword L (subwordAt (colSeq i) (L + 1) t) (subwordAt (colSeq (i + 1)) L t) =
        subwordAt (colSeq (i - 1)) L t) ∧
    (forall (T0 N L : Nat),
      windowFactorCount (colSeq (i - 1)) T0 N L ≤
        windowFactorCount (colSeq i) T0 N (L + 1) * windowFactorCount (colSeq (i + 1)) T0 N L) ∧
    (forall (T0 L M1 M2 : Nat),
      AtMostFactorsFrom (colSeq i) T0 (L + 1) M1 ->
      AtMostFactorsFrom (colSeq (i + 1)) T0 L M2 ->
      AtMostFactorsFrom (colSeq (i - 1)) T0 L (M1 * M2)) := by
  refine ⟨invertWestSubword_spec i, fun T0 N L => ?_, fun T0 L M1 M2 ⟨S1, hlen1, hmem1⟩ ⟨S2, hlen2, hmem2⟩ => ?_⟩
  · let F0 := (allFin (2 ^ (L + 1))).filter (hasWindowOcc (colSeq i) T0 N)
    let F1 := (allFin (2 ^ L)).filter (hasWindowOcc (colSeq (i + 1)) T0 N)
    let Fprod := mapProd (invertWestSubword L) F0 F1
    have hsub : forall w : Fin (2 ^ L), w ∈ (allFin (2 ^ L)).filter (hasWindowOcc (colSeq (i - 1)) T0 N) -> w ∈ Fprod := by
      intro w hw
      obtain ⟨j, hj, rfl⟩ := (hasWindowOcc_iff (colSeq (i - 1)) N T0 w).mp (List.mem_filter.mp hw).2
      rw [← invertWestSubword_spec i L (T0 + j)]
      have hm0 : subwordAt (colSeq i) (L + 1) (T0 + j) ∈ F0 := List.mem_filter.mpr
        ⟨mem_allFin _ _, (hasWindowOcc_iff (colSeq i) N T0 _).mpr ⟨j, hj, rfl⟩⟩
      have hm1 : subwordAt (colSeq (i + 1)) L (T0 + j) ∈ F1 := List.mem_filter.mpr
        ⟨mem_allFin _ _, (hasWindowOcc_iff (colSeq (i + 1)) N T0 _).mpr ⟨j, hj, rfl⟩⟩
      exact mem_mapProd (invertWestSubword L) hm0 hm1
    have hle := noDup_subset_len_le _ Fprod (noDup_filter _ (noDup_allFin _)) hsub
    dsimp only [windowFactorCount]; dsimp only [Fprod] at hle; rwa [mapProd_length] at hle
  · let Sprod := mapProd (invertWestSubword L) S1 S2
    refine ⟨Sprod, ?_, fun t ht => ?_⟩
    · dsimp only [Sprod]; rw [mapProd_length]; exact Nat.mul_le_mul hlen1 hlen2
    · rw [← invertWestSubword_spec i L t]
      exact mem_mapProd (invertWestSubword L) (hmem1 t ht) (hmem2 t ht)

end Ruliology.CellularAutomata.Rule30MorseHedlund
