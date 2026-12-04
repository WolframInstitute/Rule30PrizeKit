module

public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# Chiral lightcone closing borders, `2 ^ (-t)` eastern influence, and Boolean circuit bounds

This module proves the exact western vs eastern closing-border law on Rule 30 spacetime
lightcones (with unconditional odd-time eastern corner shielding on the single-seed pattern),
proves exact `2 ^ (2 * t + 1)` western vs `2 ^ (t + 1)` eastern sensitivity counts across
all lightcone seeds, synthesizes exact `2 * t ^ 2`-gate (`t ^ 2` OR-gate) straight-line
Boolean circuits, rules out `0`-OR affine circuits of any size, and proves the `t + 2 <= 2 ^ depth`
logarithmic circuit-depth lower bound and bounded-fan-in periodicity bridge.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ChiralConeCircuits
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
/-! ### 0. Spacetime Cone Evolution & `Fin (2 ^ m)` Chiral Word Algebra -/

def coneEvol (x : Int -> Bool) : Nat -> Int -> Bool
  | 0, p => x p
  | t + 1, p => rule (coneEvol x t (p - 1)) (coneEvol x t p) (coneEvol x t (p + 1))

def seedRow (q : Int) : Bool := decide (q = 0)

def flipAt (x : Int -> Bool) (q0 q : Int) : Bool :=
  if q = q0 then !(x q) else x q

private theorem coneEvol_seed : forall (t : Nat) (p : Int), coneEvol seedRow t p = cell t p
  | 0, _ => rfl
  | t + 1, p => by
    dsimp only [coneEvol, cell]
    rw [coneEvol_seed t (p - 1), coneEvol_seed t p, coneEvol_seed t (p + 1)]

private theorem coneEvol_add (s : Nat) : forall (t : Nat) (x : Int -> Bool) (p : Int),
    coneEvol (coneEvol x s) t p = coneEvol x (s + t) p
  | 0, _, _ => by rw [Nat.add_zero]; rfl
  | t + 1, x, p => by
    rw [show s + (t + 1) = (s + t) + 1 by omega]
    dsimp only [coneEvol]
    rw [coneEvol_add s t x (p - 1), coneEvol_add s t x p, coneEvol_add s t x (p + 1)]

private theorem coneEvol_congr : forall {t : Nat} {x y : Int -> Bool} {p : Int},
    (forall q : Int, p - (t : Int) ≤ q -> q ≤ p + (t : Int) -> x q = y q) ->
    coneEvol x t p = coneEvol y t p
  | 0, _, _, p, h => h p (by omega) (by omega)
  | t + 1, _, _, p, h => by
    dsimp only [coneEvol]
    rw [coneEvol_congr (fun q h1 h2 => h q (by omega) (by omega)),
        coneEvol_congr (fun q h1 h2 => h q (by omega) (by omega)),
        coneEvol_congr (fun q h1 h2 => h q (by omega) (by omega))]

private theorem cell_gt_right : forall (r : Nat) (q : Int), (r : Int) < q -> cell r q = false
  | 0, q, hq => by dsimp only [cell]; exact decide_eq_false (by omega)
  | r + 1, q, hq => by
    dsimp only [cell]
    rw [cell_gt_right r (q - 1) (by omega), cell_gt_right r q (by omega), cell_gt_right r (q + 1) (by omega)]
    rfl

private theorem cell_right_edge : forall r : Nat, cell r (r : Int) = true
  | 0 => rfl
  | r + 1 => by
    dsimp only [cell]
    have h1 : (((r + 1 : Nat) : Int) - 1) = (r : Int) := by omega
    rw [h1, cell_right_edge r, cell_gt_right r ((r + 1 : Nat) : Int) (by omega),
        cell_gt_right r (((r + 1 : Nat) : Int) + 1) (by omega)]
    rfl

/-! ### 1. Chiral Closing-Border Criterion & Odd-Generation Single-Seed Shielding -/

private theorem rule_not_left (a b c : Bool) : rule (!a) b c = !(rule a b c) := by
  dsimp only [rule]; cases a <;> cases (b || c) <;> rfl

private theorem rule_xor_east (a b c d : Bool) :
    rule a b (c ^^ d) = (rule a b c ^^ (d && (!b))) := by
  dsimp only [rule]; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem coneEvol_flip_west : forall (t : Nat) (x : Int -> Bool) (p : Int),
    coneEvol (flipAt x (p - (t : Int))) t p = !(coneEvol x t p)
  | 0, x, p => by
    dsimp only [coneEvol, flipAt]
    rw [show p - ((0 : Nat) : Int) = p by omega, ite_eq_left rfl]
  | t + 1, x, p => by
    dsimp only [coneEvol]
    have hwest : p - ((t + 1 : Nat) : Int) = (p - 1) - (t : Int) := by omega
    have hmid : coneEvol (flipAt x (p - ((t + 1 : Nat) : Int))) t p = coneEvol x t p :=
      coneEvol_congr (fun q h1 _ => by dsimp only [flipAt]; exact ite_eq_right (by omega))
    have heast : coneEvol (flipAt x (p - ((t + 1 : Nat) : Int))) t (p + 1) = coneEvol x t (p + 1) :=
      coneEvol_congr (fun q h1 _ => by dsimp only [flipAt]; exact ite_eq_right (by omega))
    rw [hmid, heast, hwest, coneEvol_flip_west t x (p - 1), rule_not_left]

private theorem coneEvol_flip_east_ray : forall (s : Nat) (x : Int -> Bool) (Q : Int),
    coneEvol (flipAt x Q) s (Q - (s : Int)) =
      (coneEvol x s (Q - (s : Int)) ^^
        decide (forall r : Nat, r < s -> coneEvol x r (Q - 1 - (r : Int)) = false))
  | 0, x, Q => by
    dsimp only [coneEvol, flipAt]
    have hQ : Q - ((0 : Nat) : Int) = Q := by omega
    have hall : forall r : Nat, r < 0 -> coneEvol x r (Q - 1 - (r : Int)) = false := fun _ hr => by omega
    rw [hQ, ite_eq_left rfl, decide_eq_true hall]; cases x Q <;> rfl
  | s + 1, x, Q => by
    dsimp only [coneEvol]
    have hL : coneEvol (flipAt x Q) s (Q - ((s + 1 : Nat) : Int) - 1) = coneEvol x s (Q - ((s + 1 : Nat) : Int) - 1) :=
      coneEvol_congr (fun q _ h2 => by dsimp only [flipAt]; exact ite_eq_right (by omega))
    have hM : coneEvol (flipAt x Q) s (Q - ((s + 1 : Nat) : Int)) = coneEvol x s (Q - ((s + 1 : Nat) : Int)) :=
      coneEvol_congr (fun q _ h2 => by dsimp only [flipAt]; exact ite_eq_right (by omega))
    have hR_idx : Q - ((s + 1 : Nat) : Int) + 1 = Q - (s : Int) := by omega
    have hM_idx : Q - ((s + 1 : Nat) : Int) = Q - 1 - (s : Int) := by omega
    rw [hL, hM, hR_idx, coneEvol_flip_east_ray s x Q, rule_xor_east, hM_idx]
    congr 1
    by_cases hall : forall r : Nat, r < s -> coneEvol x r (Q - 1 - (r : Int)) = false
    · rw [decide_eq_true hall, Bool.true_and]
      cases hb : coneEvol x s (Q - 1 - (s : Int))
      · have hall' : forall r : Nat, r < s + 1 -> coneEvol x r (Q - 1 - (r : Int)) = false := by
          intro r hr; by_cases hrs : r < s
          · exact hall r hrs
          · have hreq : r = s := by omega
            rw [hreq]; exact hb
        rw [decide_eq_true hall']; rfl
      · have hnot' : ¬ (forall r : Nat, r < s + 1 -> coneEvol x r (Q - 1 - (r : Int)) = false) := by
          intro h; have hs := h s (by omega); rw [hb] at hs; nomatch hs
        rw [decide_eq_false hnot']; rfl
    · have hnot' : ¬ (forall r : Nat, r < s + 1 -> coneEvol x r (Q - 1 - (r : Int)) = false) := by
        intro h; exact hall (fun r hr => h r (by omega))
      rw [decide_eq_false hall, Bool.false_and, decide_eq_false hnot']

/-- Exact chiral closing-border criterion on spacetime lightcones (`100%` western flip vs
sub-eastern white-diagonal gate condition) and universal odd-time eastern corner shielding
of `center (2 * r + 1)` on the single-seed Rule 30 pattern. -/
theorem chiral_closing_border_and_odd_seed_shielding :
    (forall (x : Int -> Bool) (t : Nat) (p : Int),
      coneEvol (flipAt x (p - (t : Int))) t p = !(coneEvol x t p) ∧
      coneEvol (flipAt x (p + (t : Int))) t p =
        (coneEvol x t p ^^ decide (forall s : Nat, s < t -> coneEvol x s (p + (t : Int) - 1 - (s : Int)) = false))) ∧
    (forall r : Nat,
      coneEvol (flipAt seedRow (((2 * r + 1 : Nat) : Int))) (2 * r + 1) 0 = center (2 * r + 1) ∧
      coneEvol (flipAt seedRow (-(((2 * r + 1 : Nat) : Int)))) (2 * r + 1) 0 = !(center (2 * r + 1))) := by
  have hchiral : forall (x : Int -> Bool) (t : Nat) (p : Int),
      coneEvol (flipAt x (p - (t : Int))) t p = !(coneEvol x t p) ∧
      coneEvol (flipAt x (p + (t : Int))) t p =
        (coneEvol x t p ^^ decide (forall s : Nat, s < t -> coneEvol x s (p + (t : Int) - 1 - (s : Int)) = false)) := by
    intro x t p
    refine ⟨coneEvol_flip_west t x p, ?_⟩
    have hray := coneEvol_flip_east_ray t x (p + (t : Int))
    rwa [show p + (t : Int) - (t : Int) = p by omega] at hray
  refine ⟨hchiral, fun r => ?_⟩
  have hc_eq : coneEvol seedRow (2 * r + 1) 0 = center (2 * r + 1) := coneEvol_seed (2 * r + 1) 0
  obtain ⟨hw, he⟩ := hchiral seedRow (2 * r + 1) 0
  rw [show (0 : Int) - ((2 * r + 1 : Nat) : Int) = -(((2 * r + 1 : Nat) : Int)) by omega, hc_eq] at hw
  rw [Int.zero_add, hc_eq] at he
  have hnot_white : ¬ (forall s : Nat, s < 2 * r + 1 -> coneEvol seedRow s (((2 * r + 1 : Nat) : Int) - 1 - (s : Int)) = false) := by
    intro hall
    have hr := hall r (by omega)
    rw [coneEvol_seed, show ((2 * r + 1 : Nat) : Int) - 1 - (r : Int) = (r : Int) by omega, cell_right_edge r] at hr
    nomatch hr
  rw [decide_eq_false hnot_white, Bool.xor_false] at he
  exact ⟨he, hw⟩

/-! ### 2. Exact `2 ^ (2 * t + 1)` Western vs `2 ^ (t + 1)` Eastern Influence Counts -/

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

private theorem filter_neq_exact_len {α : Type} [DecidableEq α] :
    forall {xs : List α} {a : α}, NoDup xs -> a ∈ xs ->
      NoDup (xs.filter (fun z => !decide (z = a))) ∧
      (xs.filter (fun z => !decide (z = a))).length + 1 = xs.length
  | [], _, _, h => nomatch h
  | x :: xs, a, ⟨hnx, hnd⟩, hmem => by
    by_cases hxa : x = a
    · subst hxa; simp only [List.filter, decide_true, Bool.not_true, List.length]
      have hid : forall (ys : List α), x ∉ ys -> ys.filter (fun z => !decide (z = x)) = ys := by
        intro ys; induction ys with
        | nil => intros; rfl
        | cons y rest ih =>
          intro hny; have hyx : y ≠ x := fun heq => hny (heq ▸ List.mem_cons_self)
          simp only [List.filter, decide_eq_false hyx, Bool.not_false]
          rw [ih (fun hm => hny (List.mem_cons_of_mem y hm))]
      rw [hid xs hnx]; exact ⟨hnd, rfl⟩
    · rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd rfl hxa
      · obtain ⟨nd1, len1⟩ := filter_neq_exact_len hnd hm
        simp only [List.filter, decide_eq_false hxa, Bool.not_false, List.length]
        refine ⟨⟨fun hm1 => hnx (mem_of_filter hm1), nd1⟩, by omega⟩

private theorem filter_not_mem_exact_len {α : Type} [DecidableEq α] :
    forall (os xs : List α), NoDup os -> NoDup xs -> (forall y, y ∈ os -> y ∈ xs) ->
      NoDup (xs.filter (fun z => !decide (z ∈ os))) ∧
      (xs.filter (fun z => !decide (z ∈ os))).length + os.length = xs.length
  | [], xs, _, hndx, _ => by
    have hid : forall ws : List α, ws.filter (fun z => !decide (z ∈ ([] : List α))) = ws := by
      intro ws; induction ws with
      | nil => rfl
      | cons w rest ih =>
        have hnw : w ∉ ([] : List α) := fun h => nomatch h
        simp only [List.filter, decide_eq_false hnw, Bool.not_false]; rw [ih]
    rw [hid xs]; exact ⟨hndx, by simp⟩
  | a :: os, xs, ⟨hna, hndo⟩, hndx, hsub => by
    obtain ⟨nd1, len1⟩ := filter_neq_exact_len hndx (hsub a List.mem_cons_self)
    have hsub1 : forall y, y ∈ os -> y ∈ xs.filter (fun z => !decide (z = a)) := by
      intro y hy; refine List.mem_filter.mpr ⟨hsub y (List.mem_cons_of_mem a hy), ?_⟩
      simp [show y ≠ a from fun heq => hna (heq ▸ hy)]
    obtain ⟨nd2, len2⟩ := filter_not_mem_exact_len os (xs.filter (fun z => !decide (z = a))) hndo nd1 hsub1
    have hfeq : forall ws : List α, ws.filter (fun z => !decide (z ∈ a :: os)) =
        (ws.filter (fun z => !decide (z = a))).filter (fun z => !decide (z ∈ os)) := by
      intro ws; induction ws with
      | nil => rfl
      | cons w rest ih =>
        by_cases hwa : w = a
        · have hm1 : w ∈ a :: os := hwa ▸ List.mem_cons_self
          simp only [List.filter, decide_eq_true hm1, decide_eq_true hwa, Bool.not_true]; exact ih
        · by_cases hwo : w ∈ os
          · have hm1 : w ∈ a :: os := List.mem_cons_of_mem a hwo
            simp only [List.filter, decide_eq_true hm1, decide_eq_false hwa, decide_eq_true hwo, Bool.not_true, Bool.not_false]; exact ih
          · have hm1 : w ∉ a :: os := fun h => (List.mem_cons.mp h).elim hwa hwo
            simp only [List.filter, decide_eq_false hm1, decide_eq_false hwa, decide_eq_false hwo, Bool.not_false]; rw [ih]
    rw [hfeq xs]; dsimp only [List.length]; exact ⟨nd2, by omega⟩

private theorem noDup_eq_len {α : Type} [DecidableEq α] {xs ys : List α}
    (hndx : NoDup xs) (hndy : NoDup ys) (hiff : forall a : α, a ∈ xs ↔ a ∈ ys) : xs.length = ys.length := by
  obtain ⟨_, l1⟩ := filter_not_mem_exact_len xs ys hndx hndy (fun a ha => (hiff a).mp ha)
  obtain ⟨_, l2⟩ := filter_not_mem_exact_len ys xs hndy hndx (fun a ha => (hiff a).mpr ha)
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

def flipWest {k : Nat} (u : Fin (2 ^ (k + 1))) : Fin (2 ^ (k + 1)) :=
  prependBit (!headBit u) (edgeDst u)

def flipEast {k : Nat} (u : Fin (2 ^ (k + 1))) : Fin (2 ^ (k + 1)) :=
  appendBit (edgeSrc u) (!lastBit u)

def countFin {M : Nat} (p : Fin M -> Bool) : Nat := ((allFin M).filter p).length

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

private theorem mul_two_add_bit_testBit_zero (a : Nat) (b : Bool) :
    (2 * a + (if b then 1 else 0)).testBit 0 = b := by
  rw [Nat.testBit_zero]; cases b <;> simp <;> omega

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

private theorem prepend_head_edgeDst_nat (m v : Nat) (hv : v < 2 ^ (m + 1)) :
    (if decide (2 ^ m ≤ v) = true then 2 ^ m else 0) + v % 2 ^ m = v := by
  rw [Nat.pow_succ] at hv; have hm := Nat.mod_add_div v (2 ^ m)
  by_cases hb : 2 ^ m ≤ v
  · rw [decide_eq_true hb, ite_eq_left rfl]
    have hq1 : v / 2 ^ m = 1 := by
      rcases hq_eq : v / 2 ^ m with _ | _ | d
      · rw [hq_eq] at hm; have := Nat.mod_lt v (Nat.two_pow_pos m); omega
      · rfl
      · exfalso; rw [hq_eq] at hm; have hmul := Nat.mul_le_mul_left (2 ^ m) (by omega : 2 ≤ d + 1 + 1); omega
    rw [hq1] at hm; omega
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)

private theorem prepend_head_edgeDst {m : Nat} (u : Fin (2 ^ (m + 1))) : prependBit (headBit u) (edgeDst u) = u := by
  apply Fin.ext; dsimp only [prependBit, headBit, edgeDst]; exact prepend_head_edgeDst_nat m u.val u.isLt

private theorem prepend_append_comm {m : Nat} (a : Bool) (w : Fin (2 ^ m)) (d : Bool) :
    prependBit a (appendBit w d) = appendBit (prependBit a w) d := by
  apply Fin.ext; dsimp only [prependBit, appendBit]; rw [Nat.pow_succ]; cases a <;> cases d <;> simp <;> omega

private theorem headBit_append_nat (m v : Nat) (d : Bool) :
    decide (2 ^ (m + 1) ≤ 2 * v + (if d then 1 else 0)) = decide (2 ^ m ≤ v) := by
  rw [Nat.pow_succ]; by_cases h : 2 ^ m ≤ v <;> cases d <;> simp [h] <;> omega

private theorem headBit_append {m : Nat} (w : Fin (2 ^ (m + 1))) (d : Bool) :
    headBit (appendBit w d) = headBit w := by
  dsimp only [headBit, appendBit]; exact headBit_append_nat m w.val d

private theorem edgeDst_append {m : Nat} (w : Fin (2 ^ (m + 1))) (d : Bool) :
    edgeDst (appendBit w d) = appendBit (edgeDst w) d := by
  conv => lhs; rw [← prepend_head_edgeDst w, ← prepend_append_comm, edgeDst_prepend]

def spatialWordAt (x : Int -> Bool) : (k : Nat) -> Int -> Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, p => prependBit (x p) (spatialWordAt x k (p + 1))

def spatialStepWord : (k : Nat) -> Fin (2 ^ (k + 2)) -> Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, u =>
    let u1 := edgeDst u
    let u2 := edgeDst u1
    prependBit (rule (headBit u) (headBit u1) (headBit u2)) (spatialStepWord k u1)

def rightBorder : (k : Nat) -> Fin (2 ^ (k + 2)) -> Fin (2 ^ 2)
  | 0, u => u
  | k + 1, u => rightBorder k (edgeDst u)

def spatialPreimage : (k : Nat) -> Fin (2 ^ k) -> Fin (2 ^ 2) -> Fin (2 ^ (k + 2))
  | 0, _, r => r
  | k + 1, w, r =>
    let u1 := spatialPreimage k (edgeDst w) r
    prependBit (headBit w ^^ (headBit u1 || headBit (edgeDst u1))) u1

def coneApex : (t : Nat) -> Fin (2 ^ (2 * t + 1)) -> Bool
  | 0, u => headBit u
  | t + 1, u => coneApex t (spatialStepWord (2 * t + 1) u)

private theorem spatialStepWord_evol (x : Int -> Bool) : forall (k : Nat) (p : Int),
    spatialStepWord k (spatialWordAt x (k + 2) p) = spatialWordAt (coneEvol x 1) k (p + 1)
  | 0, _ => rfl
  | k + 1, p => by
    have h1 : edgeDst (spatialWordAt x (k + 3) p) = spatialWordAt x (k + 2) (p + 1) := edgeDst_prepend _ _
    have h2 : edgeDst (spatialWordAt x (k + 2) (p + 1)) = spatialWordAt x (k + 1) (p + 1 + 1) := edgeDst_prepend _ _
    have hb0 : headBit (spatialWordAt x (k + 3) p) = x p := headBit_prepend _ _
    have hb1 : headBit (spatialWordAt x (k + 2) (p + 1)) = x (p + 1) := headBit_prepend _ _
    have hb2 : headBit (spatialWordAt x (k + 1) (p + 1 + 1)) = x (p + 1 + 1) := headBit_prepend _ _
    dsimp only [spatialStepWord]; rw [h1, h2, hb0, hb1, hb2, spatialStepWord_evol x k (p + 1)]
    dsimp only [spatialWordAt, coneEvol]; congr 1
    rw [show p + 1 - 1 = p by omega]

private theorem coneApex_eq_coneEvol : forall (t : Nat) (x : Int -> Bool) (p : Int),
    coneApex t (spatialWordAt x (2 * t + 1) (p - (t : Int))) = coneEvol x t p
  | 0, x, p => by
    dsimp only [coneApex, spatialWordAt, coneEvol]
    rw [headBit_prepend, show p - ((0 : Nat) : Int) = p by omega]
  | t + 1, x, p => by
    dsimp only [coneApex]
    have hw : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    have hstep := spatialStepWord_evol x (2 * t + 1) (p - ((t + 1 : Nat) : Int))
    have hp : p - ((t + 1 : Nat) : Int) + 1 = p - (t : Int) := by omega
    rw [hp] at hstep
    have hcast : spatialStepWord (2 * t + 1) (spatialWordAt x (2 * (t + 1) + 1) (p - ((t + 1 : Nat) : Int))) =
        spatialWordAt (coneEvol x 1) (2 * t + 1) (p - (t : Int)) := hstep
    rw [hcast, coneApex_eq_coneEvol t (coneEvol x 1) p, coneEvol_add 1 t x p, show 1 + t = t + 1 by omega]

private theorem spatialPreimage_spec : forall (k : Nat) (w : Fin (2 ^ k)) (r : Fin (2 ^ 2)),
    spatialStepWord k (spatialPreimage k w r) = w ∧ rightBorder k (spatialPreimage k w r) = r
  | 0, w, _ => ⟨Fin.ext (by have := w.isLt; omega), rfl⟩
  | k + 1, w, r => by
    obtain ⟨ih_s, ih_r⟩ := spatialPreimage_spec k (edgeDst w) r
    dsimp only [spatialPreimage, spatialStepWord, rightBorder]
    rw [edgeDst_prepend, headBit_prepend, ih_s, ih_r]
    refine ⟨?_, rfl⟩
    have hrule : rule (headBit w ^^ (headBit (spatialPreimage k (edgeDst w) r) || headBit (edgeDst (spatialPreimage k (edgeDst w) r))))
        (headBit (spatialPreimage k (edgeDst w) r)) (headBit (edgeDst (spatialPreimage k (edgeDst w) r))) = headBit w := by
      dsimp only [rule]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    rw [hrule, prepend_head_edgeDst]

private theorem spatialPreimage_unique : forall (k : Nat) (u : Fin (2 ^ (k + 2))) (w : Fin (2 ^ k)) (r : Fin (2 ^ 2)),
    spatialStepWord k u = w -> rightBorder k u = r -> u = spatialPreimage k w r
  | 0, _, _, _, _, hr => hr
  | k + 1, u, w, r, hs, hr => by
    dsimp only [spatialStepWord] at hs; dsimp only [rightBorder] at hr
    have hdst : spatialStepWord k (edgeDst u) = edgeDst w := by rw [← hs, edgeDst_prepend]
    have hu1 : edgeDst u = spatialPreimage k (edgeDst w) r := spatialPreimage_unique k (edgeDst u) (edgeDst w) r hdst hr
    have hhd : rule (headBit u) (headBit (edgeDst u)) (headBit (edgeDst (edgeDst u))) = headBit w := by rw [← hs, headBit_prepend]
    have ha0 : headBit u = (headBit w ^^ (headBit (edgeDst u) || headBit (edgeDst (edgeDst u)))) := by
      rw [← hhd]; dsimp only [rule]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    conv => lhs; rw [← prepend_head_edgeDst u]
    dsimp only [spatialPreimage]; rw [ha0, hu1]

private theorem rightBorder_append_two : forall (k : Nat) (v : Fin (2 ^ k)) (b1 b0 : Bool),
    rightBorder k (appendBit (appendBit v b1) b0) = appendBit (appendBit ⟨0, by decide⟩ b1) b0
  | 0, v, b1, b0 => by
    have hv0 : v = ⟨0, by decide⟩ := Fin.ext (by have := v.isLt; omega)
    rw [hv0]; rfl
  | k + 1, v, b1, b0 => by
    dsimp only [rightBorder]
    rw [edgeDst_append, edgeDst_append, rightBorder_append_two k (edgeDst v) b1 b0]

private theorem coneApex_flipWest : forall (t : Nat) (u : Fin (2 ^ (2 * t + 1))),
    coneApex t (flipWest u) = !(coneApex t u)
  | 0, u => by dsimp only [coneApex, flipWest]; rw [headBit_prepend]
  | t + 1, u => by
    have hstep : forall (m : Nat) (x : Fin (2 ^ (m + 3))),
        spatialStepWord (m + 1) (flipWest x) = flipWest (spatialStepWord (m + 1) x) := by
      intro m x; dsimp only [spatialStepWord, flipWest]
      rw [headBit_prepend, edgeDst_prepend, headBit_prepend, edgeDst_prepend, rule_not_left]
    dsimp only [coneApex]
    rw [hstep (2 * t) u, coneApex_flipWest t]

private theorem prepend_src_last {k : Nat} (a : Bool) (w : Fin (2 ^ (k + 1))) :
    edgeSrc (prependBit a w) = prependBit a (edgeSrc w) ∧ lastBit (prependBit a w) = lastBit w := by
  conv => lhs; arg 1; rw [← append_src_last w, prepend_append_comm, edgeSrc_append]
  conv => rhs; arg 1; rw [← append_src_last w, prepend_append_comm, lastBit_append]
  exact ⟨rfl, rfl⟩

private theorem stepWord_east_border : forall (m : Nat) (v : Fin (2 ^ (m + 1))) (b0 : Bool),
    spatialStepWord (m + 1) (appendBit (appendBit v true) (!b0)) =
      spatialStepWord (m + 1) (appendBit (appendBit v true) b0) ∧
    spatialStepWord (m + 1) (appendBit (appendBit v false) (!b0)) =
      flipEast (spatialStepWord (m + 1) (appendBit (appendBit v false) b0))
  | 0, v, b0 => by
    have hb2_fn : forall (x : Fin (2 ^ (0 + 1))) (c1 c0 : Bool),
        spatialStepWord 1 (appendBit (appendBit x c1) c0) = appendBit ⟨0, by decide⟩ (rule (headBit x) c1 c0) := by
      intro x c1 c0; apply Fin.ext; have hx := x.isLt
      rcases hxv : x.val with _ | _ | d
      · have hx0 : x = ⟨0, by decide⟩ := Fin.ext hxv
        rw [hx0]; cases c1 <;> cases c0 <;> decide
      · have hx1 : x = ⟨1, by decide⟩ := Fin.ext hxv
        rw [hx1]; cases c1 <;> cases c0 <;> decide
      · omega
    rw [hb2_fn v true (!b0), hb2_fn v true b0, hb2_fn v false (!b0), hb2_fn v false b0]
    dsimp only [flipEast]; rw [edgeSrc_append, lastBit_append]
    constructor <;> congr 1 <;> dsimp only [rule] <;> cases headBit v <;> cases b0 <;> rfl
  | m + 1, v, b0 => by
    obtain ⟨ih_t, ih_f⟩ := stepWord_east_border m (edgeDst v) b0
    have step_unfold : forall (c1 c0 : Bool),
        spatialStepWord (m + 2) (appendBit (appendBit v c1) c0) =
          prependBit (rule (headBit v) (headBit (edgeDst v)) (headBit (edgeDst (edgeDst (appendBit (appendBit v c1) c0)))))
            (spatialStepWord (m + 1) (appendBit (appendBit (edgeDst v) c1) c0)) := by
      intro c1 c0; dsimp only [spatialStepWord]
      rw [headBit_append, headBit_append, edgeDst_append, edgeDst_append, headBit_append, headBit_append]
    have h2_eq : forall (c1 c0 : Bool),
        headBit (edgeDst (edgeDst (appendBit (appendBit v c1) c0))) =
          headBit (appendBit (edgeDst (edgeDst v)) c1) := by
      intro c1 c0; rw [edgeDst_append, edgeDst_append, edgeDst_append, edgeDst_append, headBit_append]
    constructor
    · rw [step_unfold true (!b0), step_unfold true b0, h2_eq, h2_eq, ih_t]
    · rw [step_unfold false (!b0), step_unfold false b0, h2_eq, h2_eq, ih_f]
      dsimp only [flipEast]
      rw [prepend_append_comm, (prepend_src_last _ _).1, (prepend_src_last _ _).2]

private theorem countFin_appendBit_split {m : Nat} (p : Fin (2 ^ (m + 1)) -> Bool) :
    countFin p = countFin (fun v : Fin (2 ^ m) => p (appendBit v false)) +
      countFin (fun v : Fin (2 ^ m) => p (appendBit v true)) := by
  let F := (allFin (2 ^ (m + 1))).filter p
  let L0 := ((allFin (2 ^ m)).filter (fun v => p (appendBit v false))).map (fun v => appendBit v false)
  let L1 := ((allFin (2 ^ m)).filter (fun v => p (appendBit v true))).map (fun v => appendBit v true)
  have hnd0 : NoDup L0 := noDup_map_inj (fun _ _ h => (appendBit_inj.mp h).1) (noDup_filter _ (noDup_allFin _))
  have hnd1 : NoDup L1 := noDup_map_inj (fun _ _ h => (appendBit_inj.mp h).1) (noDup_filter _ (noDup_allFin _))
  have hdisj : forall u, u ∈ L0 -> u ∉ L1 := by
    intro u hu0 hu1
    rcases List.mem_map.mp hu0 with ⟨v0, _, heq0⟩
    rcases List.mem_map.mp hu1 with ⟨v1, _, heq1⟩
    rw [← heq0] at heq1; exact absurd (appendBit_inj.mp heq1).2 (by decide)
  have hnd_app : NoDup (L0 ++ L1) := noDup_append_disjoint hnd0 hnd1 hdisj
  have hndF : NoDup F := noDup_filter _ (noDup_allFin _)
  have hlen : F.length = (L0 ++ L1).length := by
    refine noDup_eq_len hndF hnd_app (fun u => ⟨?_, ?_⟩)
    · intro hu; have hpu := (List.mem_filter.mp hu).2
      conv at hpu => arg 1; rw [← append_src_last u]
      cases hb : lastBit u
      · rw [hb] at hpu; exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨edgeSrc u, List.mem_filter.mpr ⟨mem_allFin _ _, hpu⟩, by rw [← hb, append_src_last]⟩))
      · rw [hb] at hpu; exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨edgeSrc u, List.mem_filter.mpr ⟨mem_allFin _ _, hpu⟩, by rw [← hb, append_src_last]⟩))
    · intro hu; rcases List.mem_append.mp hu with h0 | h1
      · rcases List.mem_map.mp h0 with ⟨v, hv, rfl⟩
        exact List.mem_filter.mpr ⟨mem_allFin _ _, (List.mem_filter.mp hv).2⟩
      · rcases List.mem_map.mp h1 with ⟨v, hv, rfl⟩
        exact List.mem_filter.mpr ⟨mem_allFin _ _, (List.mem_filter.mp hv).2⟩
  dsimp only [countFin]; change F.length = _; rw [hlen, List.length_append]
  dsimp only [L0, L1]; rw [List.length_map, List.length_map]

private theorem countFin_bij {M : Nat} (p : Fin M -> Bool) (φ ψ : Fin M -> Fin M)
    (h1 : forall x, ψ (φ x) = x) (h2 : forall y, φ (ψ y) = y) :
    countFin (fun x => p (φ x)) = countFin p := by
  let Fsrc := (allFin M).filter (fun x => p (φ x))
  let Fdst := (allFin M).filter p
  have hinj : forall a b, φ a = φ b -> a = b := fun a b h => by rw [← h1 a, ← h1 b, h]
  have hnd_map : NoDup (Fsrc.map φ) := noDup_map_inj hinj (noDup_filter _ (noDup_allFin _))
  have hnd_dst : NoDup Fdst := noDup_filter _ (noDup_allFin _)
  have heq : (Fsrc.map φ).length = Fdst.length := by
    refine noDup_eq_len hnd_map hnd_dst (fun y => ⟨?_, ?_⟩)
    · intro hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact List.mem_filter.mpr ⟨mem_allFin _ _, (List.mem_filter.mp hx).2⟩
    · intro hy; have hpy := (List.mem_filter.mp hy).2
      refine List.mem_map.mpr ⟨ψ y, List.mem_filter.mpr ⟨mem_allFin _ _, ?_⟩, h2 y⟩
      rwa [h2 y]
  dsimp only [countFin]; change Fsrc.length = Fdst.length
  have hlm : (Fsrc.map φ).length = Fsrc.length := List.length_map _
  omega

private theorem countFin_false (M : Nat) : countFin (fun (_ : Fin M) => false) = 0 := by
  dsimp only [countFin]
  have h : forall xs : List (Fin M), (xs.filter (fun _ => false)).length = 0 := by
    intro xs; induction xs with | nil => rfl | cons _ rest ih => exact ih
  exact h _

private theorem eastFlipCount_eq : forall t : Nat, 1 ≤ t ->
    countFin (fun u : Fin (2 ^ (2 * t + 1)) => decide (coneApex t (flipEast u) ≠ coneApex t u)) = 2 ^ (t + 1)
  | 0, ht => by omega
  | 1, _ => rfl
  | t + 2, _ => by
    have ih := eastFlipCount_eq (t + 1) (by omega)
    let K := 2 * (t + 1) + 1
    let P : Fin (2 ^ (K + 1 + 1)) -> Bool := fun u =>
      decide (coneApex (t + 1) (spatialStepWord K (flipEast u)) ≠ coneApex (t + 1) (spatialStepWord K u))
    have hgoal_eq : countFin (fun u : Fin (2 ^ (2 * (t + 2) + 1)) => decide (coneApex (t + 2) (flipEast u) ≠ coneApex (t + 2) u)) =
        countFin P := rfl
    have hs_top := countFin_appendBit_split P
    have hs0 := countFin_appendBit_split (fun w : Fin (2 ^ (K + 1)) => P (appendBit w false))
    have hs1 := countFin_appendBit_split (fun w : Fin (2 ^ (K + 1)) => P (appendBit w true))
    rw [hgoal_eq, hs_top, hs0, hs1]
    have hflip_app : forall (v : Fin (2 ^ K)) (b1 b0 : Bool),
        flipEast (appendBit (appendBit v b1) b0) = appendBit (appendBit v b1) (!b0) := by
      intro v b1 b0; dsimp only [flipEast]; rw [edgeSrc_append, lastBit_append]
    have ht0 : countFin (fun v : Fin (2 ^ K) => P (appendBit (appendBit v true) false)) = 0 := by
      have hc : (fun v : Fin (2 ^ K) => P (appendBit (appendBit v true) false)) = (fun _ => false) := by
        funext v; dsimp only [P]; rw [hflip_app, (stepWord_east_border (2 * (t + 1)) v false).1]; simp; rfl
      rw [hc, countFin_false]
    have ht1 : countFin (fun v : Fin (2 ^ K) => P (appendBit (appendBit v true) true)) = 0 := by
      have hc : (fun v : Fin (2 ^ K) => P (appendBit (appendBit v true) true)) = (fun _ => false) := by
        funext v; dsimp only [P]; rw [hflip_app, (stepWord_east_border (2 * (t + 1)) v true).1]; simp; rfl
      rw [hc, countFin_false]
    have hf_branch : forall b0 : Bool,
        countFin (fun v : Fin (2 ^ K) => P (appendBit (appendBit v false) b0)) = 2 ^ (t + 2) := by
      intro b0
      let r_b0 : Fin (2 ^ 2) := appendBit (appendBit ⟨0, by decide⟩ false) b0
      let φ : Fin (2 ^ K) -> Fin (2 ^ K) := fun v => spatialStepWord K (appendBit (appendBit v false) b0)
      let ψ : Fin (2 ^ K) -> Fin (2 ^ K) := fun w => edgeSrc (edgeSrc (spatialPreimage K w r_b0))
      have h1 : forall v, ψ (φ v) = v := by
        intro v; dsimp only [ψ, φ]
        have hrb : rightBorder K (appendBit (appendBit v false) b0) = r_b0 := rightBorder_append_two K v false b0
        have hu := spatialPreimage_unique K (appendBit (appendBit v false) b0) (spatialStepWord K (appendBit (appendBit v false) b0)) r_b0 rfl hrb
        rw [← hu, edgeSrc_append, edgeSrc_append]
      have h2 : forall w, φ (ψ w) = w := by
        intro w; dsimp only [ψ, φ]
        obtain ⟨hs, hr⟩ := spatialPreimage_spec K w r_b0
        let U := spatialPreimage K w r_b0
        have hU_decomp : appendBit (appendBit (edgeSrc (edgeSrc U)) false) b0 = U := by
          have hrb_U : rightBorder K (appendBit (appendBit (edgeSrc (edgeSrc U)) (lastBit (edgeSrc U))) (lastBit U)) = r_b0 := by
            rwa [append_src_last, append_src_last]
          rw [rightBorder_append_two] at hrb_U
          have hb0_eq : lastBit U = b0 := (appendBit_inj.mp hrb_U).2
          have hb1_eq : lastBit (edgeSrc U) = false := (appendBit_inj.mp (appendBit_inj.mp hrb_U).1).2
          conv => rhs; rw [← append_src_last U, ← append_src_last (edgeSrc U)]
          rw [hb0_eq, hb1_eq]
        rw [hU_decomp]; exact hs
      let Q : Fin (2 ^ K) -> Bool := fun w => decide (coneApex (t + 1) (flipEast w) ≠ coneApex (t + 1) w)
      have hpred : (fun v : Fin (2 ^ K) => P (appendBit (appendBit v false) b0)) = (fun v => Q (φ v)) := by
        funext v; dsimp only [P, Q, φ]; rw [hflip_app, (stepWord_east_border (2 * (t + 1)) v b0).2]
      rw [hpred, countFin_bij Q φ ψ h1 h2]; exact ih
    dsimp only [K] at ht0 ht1 hf_branch ⊢
    rw [ht0, ht1, hf_branch false, hf_branch true, Nat.pow_succ 2 (t + 2)]; omega

/-- Exact chiral influence counts across all `2 ^ (2 * t + 1)` lightcone configurations:
`2 ^ (2 * t + 1)` sensitive configurations (`100%`) on the western border vs `2 ^ (t + 1)`
sensitive configurations (`2 ^ (-t)`) on the eastern border for every `t >= 1`. -/
theorem chiral_border_influence_counts :
    (forall (t : Nat) (x : Int -> Bool) (p : Int),
      coneApex t (spatialWordAt x (2 * t + 1) (p - (t : Int))) = coneEvol x t p) ∧
    (forall t : Nat,
      countFin (fun u : Fin (2 ^ (2 * t + 1)) => decide (coneApex t (flipWest u) ≠ coneApex t u)) = 2 ^ (2 * t + 1)) ∧
    (forall t : Nat, 1 ≤ t ->
      countFin (fun u : Fin (2 ^ (2 * t + 1)) => decide (coneApex t (flipEast u) ≠ coneApex t u)) = 2 ^ (t + 1)) := by
  refine ⟨coneApex_eq_coneEvol, fun t => ?_, eastFlipCount_eq⟩
  dsimp only [countFin]
  have hall : (allFin (2 ^ (2 * t + 1))).filter (fun u => decide (coneApex t (flipWest u) ≠ coneApex t u)) =
      allFin (2 ^ (2 * t + 1)) := by
    have htr : forall u : Fin (2 ^ (2 * t + 1)), decide (coneApex t (flipWest u) ≠ coneApex t u) = true := by
      intro u; rw [coneApex_flipWest]; cases coneApex t u <;> decide
    induction allFin (2 ^ (2 * t + 1)) with
    | nil => rfl
    | cons a as ih => simp only [List.filter, htr a]; rw [ih]
  rw [hall, allFin_length]

/-! ### 3. Straight-Line `{NOT, XOR, OR}` Boolean Circuits & Exact `2 * t ^ 2` Cone Synthesis -/

inductive GateOp where
  | notOp : Nat -> GateOp
  | xorOp : Nat -> Nat -> GateOp
  | orOp  : Nat -> Nat -> GateOp

structure SLCircuit (n : Nat) where
  gates : List GateOp
  outWire : Nat

def evalGates (n : Nat) (u : Fin (2 ^ n)) : List GateOp -> Nat -> Bool
  | [], w => if w < n then u.val.testBit w else false
  | g :: gs, w =>
    if w = n + gs.length then
      match g with
      | .notOp a => !(evalGates n u gs a)
      | .xorOp a b => evalGates n u gs a ^^ evalGates n u gs b
      | .orOp a b => evalGates n u gs a || evalGates n u gs b
    else
      evalGates n u gs w

def SLCircuit.eval {n : Nat} (C : SLCircuit n) (u : Fin (2 ^ n)) : Bool :=
  evalGates n u C.gates C.outWire

def orGateCount : List GateOp -> Nat
  | [] => 0
  | .orOp _ _ :: gs => 1 + orGateCount gs
  | _ :: gs => orGateCount gs

def addRule30Layer (n : Nat) : (m : Nat) -> (Nat -> Nat) -> List GateOp -> List GateOp × (Nat -> Nat)
  | 0, _, gs => (gs, fun _ => 0)
  | m + 1, wires, gs =>
    let (gs1, nw) := addRule30Layer n m wires gs
    let wOr := n + gs1.length
    let gs2 := GateOp.orOp (wires (m + 1)) (wires m) :: gs1
    let wXor := n + gs2.length
    let gs3 := GateOp.xorOp (wires (m + 2)) wOr :: gs2
    (gs3, fun j => if j = m then wXor else nw j)

def buildConeDown (n : Nat) : (rem : Nat) -> (Nat -> Nat) -> List GateOp -> List GateOp × (Nat -> Nat)
  | 0, wires, gs => (gs, wires)
  | rem + 1, wires, gs =>
    let (gs1, nw) := addRule30Layer n (2 * rem + 1) wires gs
    buildConeDown n rem nw gs1

def rule30ConeCircuit (t : Nat) : SLCircuit (2 * t + 1) :=
  let (gs, wires) := buildConeDown (2 * t + 1) t (fun j => j) []
  { gates := gs, outWire := wires 0 }

private theorem prependBit_testBit : forall {m : Nat} (b : Bool) (w : Fin (2 ^ m)) (j : Nat),
    j < m + 1 -> (prependBit b w).val.testBit j = (if j = m then b else w.val.testBit j)
  | 0, b, w, j, hj => by
    have hj0 : j = 0 := by omega
    have hw0 : w.val = 0 := by have := w.isLt; omega
    rw [hj0, ite_eq_left rfl]; dsimp only [prependBit]; rw [hw0]; cases b <;> decide
  | m + 1, b, w, 0, _ => by
    rw [ite_eq_right (by omega : 0 ≠ m + 1)]
    have hw_eq := append_src_last w
    conv => lhs; arg 1; rw [← hw_eq, prepend_append_comm]
    conv => rhs; arg 1; rw [← hw_eq]
    dsimp only [appendBit]; rw [mul_two_add_bit_testBit_zero, mul_two_add_bit_testBit_zero]
  | m + 1, b, w, j + 1, hj => by
    have hw_eq := append_src_last w
    conv => lhs; arg 1; rw [← hw_eq, prepend_append_comm]
    dsimp only [appendBit]; rw [Nat.testBit_succ]
    have hdiv1 : (2 * (prependBit b (edgeSrc w)).val + (if lastBit w then 1 else 0)) / 2 = (prependBit b (edgeSrc w)).val := by
      cases lastBit w <;> simp <;> omega
    rw [hdiv1, prependBit_testBit b (edgeSrc w) j (by omega)]
    by_cases hjm : j = m
    · rw [hjm, ite_eq_left rfl, ite_eq_left rfl]
    · have hj1 : j + 1 ≠ m + 1 := by omega
      rw [ite_eq_right hjm, ite_eq_right hj1]
      conv => rhs; arg 1; rw [← hw_eq]
      dsimp only [appendBit]; rw [Nat.testBit_succ]
      have hdiv2 : (2 * (edgeSrc w).val + (if lastBit w then 1 else 0)) / 2 = (edgeSrc w).val := by
        cases lastBit w <;> simp <;> omega
      rw [hdiv2]

private theorem edgeDst_testBit {m : Nat} (u : Fin (2 ^ (m + 1))) (j : Nat) (hj : j < m) :
    (edgeDst u).val.testBit j = u.val.testBit j := by
  conv => rhs; arg 1; rw [← prepend_head_edgeDst u]
  rw [prependBit_testBit (headBit u) (edgeDst u) j (by omega), ite_eq_right (by omega : j ≠ m)]

private theorem headBit_eq_testBit {m : Nat} (u : Fin (2 ^ (m + 1))) :
    headBit u = u.val.testBit m := by
  conv => rhs; arg 1; rw [← prepend_head_edgeDst u]
  rw [prependBit_testBit (headBit u) (edgeDst u) m (by omega), ite_eq_left rfl]

private theorem spatialStepWord_testBit : forall (m : Nat) (u : Fin (2 ^ (m + 2))) (j : Nat),
    j < m -> (spatialStepWord m u).val.testBit j =
      rule (u.val.testBit (j + 2)) (u.val.testBit (j + 1)) (u.val.testBit j)
  | 0, _, _, hj => by omega
  | m + 1, u, j, hj => by
    dsimp only [spatialStepWord]
    rw [prependBit_testBit _ _ j hj]
    by_cases hjm : j = m
    · rw [hjm, ite_eq_left rfl]
      rw [headBit_eq_testBit u, headBit_eq_testBit (edgeDst u), headBit_eq_testBit (edgeDst (edgeDst u))]
      rw [edgeDst_testBit u (m + 1) (by omega), edgeDst_testBit (edgeDst u) m (by omega), edgeDst_testBit u m (by omega)]
    · rw [ite_eq_right hjm, spatialStepWord_testBit m (edgeDst u) j (by omega)]
      rw [edgeDst_testBit u (j + 2) (by omega), edgeDst_testBit u (j + 1) (by omega), edgeDst_testBit u j (by omega)]

private theorem addRule30Layer_spec (n : Nat) (u0 : Fin (2 ^ n)) :
    forall (m : Nat) (wires : Nat -> Nat) (gs : List GateOp) (cur : Fin (2 ^ (m + 2))),
      (forall j, j < m + 2 -> wires j < n + gs.length ∧ evalGates n u0 gs (wires j) = cur.val.testBit j) ->
      let (gs', nw) := addRule30Layer n m wires gs
      gs'.length = gs.length + 2 * m ∧
      orGateCount gs' = orGateCount gs + m ∧
      (forall w, w < n + gs.length -> evalGates n u0 gs' w = evalGates n u0 gs w) ∧
      (forall j, j < m -> nw j < n + gs'.length ∧ evalGates n u0 gs' (nw j) = (spatialStepWord m cur).val.testBit j)
  | 0, _, gs, _, _ => ⟨by omega, by omega, fun _ _ => rfl, fun _ hj => by omega⟩
  | m + 1, wires, gs, cur, hwires => by
    have ih := addRule30Layer_spec n u0 m wires gs (edgeDst cur) (fun j hj => by
      obtain ⟨h1, h2⟩ := hwires j (by omega)
      exact ⟨h1, by rw [h2, edgeDst_testBit cur j (by omega)]⟩)
    dsimp only [addRule30Layer] at ih ⊢
    rcases h1 : addRule30Layer n m wires gs with ⟨gs1, nw⟩
    rw [h1] at ih; dsimp only at ih ⊢
    rcases ih with ⟨hlen1, hor1, hpres1, hnw1⟩
    let wOr := n + gs1.length
    let gs2 := GateOp.orOp (wires (m + 1)) (wires m) :: gs1
    let wXor := n + gs2.length
    let gs3 := GateOp.xorOp (wires (m + 2)) wOr :: gs2
    have hlen3 : gs3.length = gs.length + 2 * (m + 1) := by dsimp only [gs3, gs2, List.length]; omega
    have hor3 : orGateCount gs3 = orGateCount gs + (m + 1) := by dsimp only [gs3, gs2, orGateCount]; omega
    have hpres_gs1_gs3 : forall w, w < n + gs1.length -> evalGates n u0 gs3 w = evalGates n u0 gs1 w := by
      intro w hw; dsimp only [gs3, gs2, evalGates, List.length]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨hlen3, hor3, fun w hw => by rw [hpres_gs1_gs3 w (by omega), hpres1 w hw], fun j hj => ?_⟩
    by_cases hjm : j = m
    · rw [hjm, ite_eq_left rfl]
      refine ⟨by dsimp only [wXor, gs3, gs2, List.length]; omega, ?_⟩
      obtain ⟨hw_m2, he_m2⟩ := hwires (m + 2) (by omega)
      obtain ⟨hw_m1, he_m1⟩ := hwires (m + 1) (by omega)
      obtain ⟨hw_m0, he_m0⟩ := hwires m (by omega)
      have htop_xor : evalGates n u0 gs3 wXor = (evalGates n u0 gs2 (wires (m + 2)) ^^ evalGates n u0 gs2 wOr) := by
        change (if wXor = n + gs2.length then evalGates n u0 gs2 (wires (m + 2)) ^^ evalGates n u0 gs2 wOr else _) = _
        rw [ite_eq_left rfl]
      have hev_a : evalGates n u0 gs2 (wires (m + 2)) = cur.val.testBit (m + 2) := by
        dsimp only [gs2, evalGates]; rw [ite_eq_right (by omega), hpres1 _ hw_m2, he_m2]
      have hev_or : evalGates n u0 gs2 wOr = (cur.val.testBit (m + 1) || cur.val.testBit m) := by
        dsimp only [gs2, wOr, evalGates]; rw [ite_eq_left rfl, hpres1 _ hw_m1, hpres1 _ hw_m0, he_m1, he_m0]
      rw [htop_xor, hev_a, hev_or, spatialStepWord_testBit (m + 1) cur m (by omega)]; rfl
    · rw [ite_eq_right hjm]
      obtain ⟨hnw_lt, hnw_ev⟩ := hnw1 j (by omega)
      refine ⟨by dsimp only [gs3, gs2, List.length]; omega, ?_⟩
      rw [hpres_gs1_gs3 _ hnw_lt, hnw_ev, spatialStepWord_testBit (m + 1) cur j (by omega),
          spatialStepWord_testBit m (edgeDst cur) j (by omega),
          edgeDst_testBit cur (j + 2) (by omega), edgeDst_testBit cur (j + 1) (by omega), edgeDst_testBit cur j (by omega)]

private theorem buildConeDown_spec (n : Nat) (u0 : Fin (2 ^ n)) :
    forall (rem : Nat) (wires : Nat -> Nat) (gs : List GateOp) (cur : Fin (2 ^ (2 * rem + 1))),
      (forall j, j < 2 * rem + 1 -> wires j < n + gs.length ∧ evalGates n u0 gs (wires j) = cur.val.testBit j) ->
      let (gs_f, nw_f) := buildConeDown n rem wires gs
      gs_f.length = gs.length + 2 * rem * rem ∧
      orGateCount gs_f = orGateCount gs + rem * rem ∧
      evalGates n u0 gs_f (nw_f 0) = coneApex rem cur
  | 0, wires, gs, cur, hwires => by
    dsimp only [buildConeDown, coneApex]
    obtain ⟨_, he0⟩ := hwires 0 (by omega)
    refine ⟨by omega, by omega, ?_⟩
    rw [he0, headBit_eq_testBit cur]
  | rem + 1, wires, gs, cur, hwires => by
    have hcur_cast : 2 * (rem + 1) + 1 = (2 * rem + 1) + 2 := by omega
    have hlay := addRule30Layer_spec n u0 (2 * rem + 1) wires gs cur hwires
    dsimp only [buildConeDown] at hlay ⊢
    rcases h1 : addRule30Layer n (2 * rem + 1) wires gs with ⟨gs1, nw1⟩
    rw [h1] at hlay; dsimp only at hlay
    rcases hlay with ⟨hlen1, hor1, _, hnw1⟩
    have ih := buildConeDown_spec n u0 rem nw1 gs1 (spatialStepWord (2 * rem + 1) cur) hnw1
    rcases h2 : buildConeDown n rem nw1 gs1 with ⟨gs_f, nw_f⟩
    rw [h2] at ih; dsimp only at ih ⊢
    rcases ih with ⟨hlen2, hor2, hev2⟩
    have hsq1 : rem * rem + (2 * rem + 1) = (rem + 1) * (rem + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    have hsq2 : 2 * rem * rem + 2 * (2 * rem + 1) = 2 * (rem + 1) * (rem + 1) := by
      have := congrArg (2 * ·) hsq1
      rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc] at this; omega
    exact ⟨by omega, by omega, hev2⟩

/-- Explicit straight-line `{NOT, XOR, OR}` Boolean circuit synthesis `rule30ConeCircuit t`
evaluating `coneApex t`, `coneEvol x t p`, and `center t` with exact total gate count
`2 * t ^ 2` and exact nonlinear `OR`-gate count `t ^ 2`. -/
theorem rule30_cone_circuit_synthesis (t : Nat) :
    (rule30ConeCircuit t).gates.length = 2 * t * t ∧
    orGateCount (rule30ConeCircuit t).gates = t * t ∧
    (forall u : Fin (2 ^ (2 * t + 1)), (rule30ConeCircuit t).eval u = coneApex t u) ∧
    (forall (x : Int -> Bool) (p : Int),
      (rule30ConeCircuit t).eval (spatialWordAt x (2 * t + 1) (p - (t : Int))) = coneEvol x t p) ∧
    (rule30ConeCircuit t).eval (spatialWordAt seedRow (2 * t + 1) (-(t : Int))) = center t := by
  have hmain : forall u : Fin (2 ^ (2 * t + 1)),
      (rule30ConeCircuit t).gates.length = 2 * t * t ∧
      orGateCount (rule30ConeCircuit t).gates = t * t ∧
      (rule30ConeCircuit t).eval u = coneApex t u := by
    intro u
    have h := buildConeDown_spec (2 * t + 1) u t (fun j => j) [] u (fun j hj => by
      dsimp only [evalGates, List.length]; exact ⟨by omega, by rw [ite_eq_left hj]⟩)
    dsimp only [rule30ConeCircuit, SLCircuit.eval]
    rcases hb : buildConeDown (2 * t + 1) t (fun j => j) [] with ⟨gs_f, nw_f⟩
    rw [hb] at h; dsimp only [List.length, orGateCount] at h ⊢
    exact ⟨by omega, by omega, h.2.2⟩
  have h0 := hmain ⟨0, Nat.two_pow_pos _⟩
  refine ⟨h0.1, h0.2.1, fun u => (hmain u).2.2, fun x p => ?_, ?_⟩
  · rw [(hmain _).2.2, coneApex_eq_coneEvol]
  · rw [(hmain _).2.2]
    have hc := coneApex_eq_coneEvol t seedRow 0
    rw [show (0 : Int) - (t : Int) = -(t : Int) by omega, coneEvol_seed] at hc
    exact hc

/-! ### 4. Impossibility of `0`-OR (`XOR`/`NOT`-Only Affine `F_2`) Circuits for Rule 30 Cones -/

private theorem flipEast_testBit {m : Nat} (u : Fin (2 ^ (m + 1))) (w : Nat) :
    (flipEast u).val.testBit w = (if w = 0 then !(u.val.testBit 0) else u.val.testBit w) := by
  conv => rhs; arg 2; arg 1; rw [← append_src_last u]
  conv => rhs; arg 3; arg 1; rw [← append_src_last u]
  dsimp only [flipEast, appendBit]
  cases w with
  | zero => rw [ite_eq_left rfl, mul_two_add_bit_testBit_zero, mul_two_add_bit_testBit_zero]
  | succ k =>
    rw [ite_eq_right (by omega : k + 1 ≠ 0), Nat.testBit_succ, Nat.testBit_succ]
    have hd1 : (2 * (edgeSrc u).val + (if !lastBit u then 1 else 0)) / 2 = (edgeSrc u).val := by
      cases lastBit u <;> simp <;> omega
    have hd2 : (2 * (edgeSrc u).val + (if lastBit u then 1 else 0)) / 2 = (edgeSrc u).val := by
      cases lastBit u <;> simp <;> omega
    rw [hd1, hd2]

private theorem affine_flipEast_const {m : Nat} (u v : Fin (2 ^ (m + 1))) :
    forall (gs : List GateOp), orGateCount gs = 0 ->
      forall w : Nat,
        (evalGates (m + 1) (flipEast u) gs w ^^ evalGates (m + 1) u gs w) =
        (evalGates (m + 1) (flipEast v) gs w ^^ evalGates (m + 1) v gs w)
  | [], _, w => by
    dsimp only [evalGates]
    by_cases hw : w < m + 1
    · rw [ite_eq_left hw, ite_eq_left hw, ite_eq_left hw, ite_eq_left hw, flipEast_testBit, flipEast_testBit]
      by_cases hw0 : w = 0
      · rw [hw0, ite_eq_left rfl, ite_eq_left rfl]
        cases u.val.testBit 0 <;> cases v.val.testBit 0 <;> rfl
      · rw [ite_eq_right hw0, ite_eq_right hw0, Bool.xor_self, Bool.xor_self]
    · rw [ite_eq_right hw, ite_eq_right hw, ite_eq_right hw, ite_eq_right hw]
  | g :: gs, hor, w => by
    dsimp only [evalGates]
    by_cases htop : w = (m + 1) + gs.length
    · rw [ite_eq_left htop, ite_eq_left htop, ite_eq_left htop, ite_eq_left htop]
      cases g with
      | notOp a =>
        dsimp only [orGateCount] at hor; dsimp only
        have ih := affine_flipEast_const u v gs hor a
        have hnot : forall x y : Bool, ((!x) ^^ (!y)) = (x ^^ y) := by intros x y; cases x <;> cases y <;> rfl
        rw [hnot, hnot, ih]
      | xorOp a b =>
        dsimp only [orGateCount] at hor; dsimp only
        have iha := affine_flipEast_const u v gs hor a
        have ihb := affine_flipEast_const u v gs hor b
        have h4 : forall p1 q1 p2 q2 : Bool, ((p1 ^^ q1) ^^ (p2 ^^ q2)) = ((p1 ^^ p2) ^^ (q1 ^^ q2)) := by
          intros p1 q1 p2 q2; cases p1 <;> cases q1 <;> cases p2 <;> cases q2 <;> rfl
        conv => lhs; rw [h4]
        conv => rhs; rw [h4]
        rw [iha, ihb]
      | orOp a b => dsimp only [orGateCount] at hor; omega
    · rw [ite_eq_right htop, ite_eq_right htop, ite_eq_right htop, ite_eq_right htop]
      cases g <;> dsimp only [orGateCount] at hor
      · exact affine_flipEast_const u v gs hor w
      · exact affine_flipEast_const u v gs hor w
      · omega

/-- No `0`-OR (`XOR`/`NOT`-only affine `F_2`) straight-line circuit of any size can compute
`coneApex t` at any depth `t >= 1` (`1 <= orGateCount C.gates`). -/
theorem no_affine_xor_not_circuit_computes_cone (t : Nat) (ht : 1 ≤ t)
    (C : SLCircuit (2 * t + 1)) (hcomp : forall u : Fin (2 ^ (2 * t + 1)), C.eval u = coneApex t u) :
    1 ≤ orGateCount C.gates := by
  refine Classical.byContradiction fun h0 => ?_
  have hor0 : orGateCount C.gates = 0 := by omega
  let u0 : Fin (2 ^ (2 * t + 1)) := ⟨0, Nat.two_pow_pos _⟩
  have hconst : forall u : Fin (2 ^ (2 * t + 1)),
      (coneApex t (flipEast u) ^^ coneApex t u) = (coneApex t (flipEast u0) ^^ coneApex t u0) := by
    intro u; rw [← hcomp (flipEast u), ← hcomp u, ← hcomp (flipEast u0), ← hcomp u0]
    exact affine_flipEast_const u u0 C.gates hor0 C.outWire
  have heast := eastFlipCount_eq t ht
  cases hd0 : (coneApex t (flipEast u0) ^^ coneApex t u0)
  · have hzero : countFin (fun u : Fin (2 ^ (2 * t + 1)) => decide (coneApex t (flipEast u) ≠ coneApex t u)) = 0 := by
      have hp : (fun u : Fin (2 ^ (2 * t + 1)) => decide (coneApex t (flipEast u) ≠ coneApex t u)) = (fun _ => false) := by
        funext u; have hu := hconst u; rw [hd0] at hu
        revert hu; cases coneApex t (flipEast u) <;> cases coneApex t u <;> decide
      rw [hp, countFin_false]
    rw [hzero] at heast; have := Nat.two_pow_pos (t + 1); omega
  · have hall : countFin (fun u : Fin (2 ^ (2 * t + 1)) => decide (coneApex t (flipEast u) ≠ coneApex t u)) = 2 ^ (2 * t + 1) := by
      dsimp only [countFin]
      have htr : forall u : Fin (2 ^ (2 * t + 1)), decide (coneApex t (flipEast u) ≠ coneApex t u) = true := by
        intro u; have hu := hconst u; rw [hd0] at hu
        revert hu; cases coneApex t (flipEast u) <;> cases coneApex t u <;> decide
      have hfeq : (allFin (2 ^ (2 * t + 1))).filter (fun u => decide (coneApex t (flipEast u) ≠ coneApex t u)) =
          allFin (2 ^ (2 * t + 1)) := by
        induction allFin (2 ^ (2 * t + 1)) with | nil => rfl | cons a as ih => simp only [List.filter, htr a]; rw [ih]
      rw [hfeq, allFin_length]
    rw [hall] at heast
    have hlt_pow : 2 ^ (t + 1) < 2 ^ (2 * t + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega

/-! ### 5. Logarithmic Circuit Depth Bound (`t + 2 <= 2 ^ depth`) & Problem 3 Fan-In Bridge -/

def wireDepth (n : Nat) : List GateOp -> Nat -> Nat
  | [], _ => 0
  | g :: gs, w =>
    if w = n + gs.length then
      match g with
      | .notOp a => wireDepth n gs a + 1
      | .xorOp a b => max (wireDepth n gs a) (wireDepth n gs b) + 1
      | .orOp a b => max (wireDepth n gs a) (wireDepth n gs b) + 1
    else
      wireDepth n gs w

def SLCircuit.depth {n : Nat} (C : SLCircuit n) : Nat := wireDepth n C.gates C.outWire

def wireDeps (n : Nat) : List GateOp -> Nat -> List Nat
  | [], w => if w < n then [w] else []
  | g :: gs, w =>
    if w = n + gs.length then
      match g with
      | .notOp a => wireDeps n gs a
      | .xorOp a b => wireDeps n gs a ++ wireDeps n gs b
      | .orOp a b => wireDeps n gs a ++ wireDeps n gs b
    else
      wireDeps n gs w

private theorem wireDeps_len_le (n : Nat) : forall (gs : List GateOp) (w : Nat),
    (wireDeps n gs w).length ≤ 2 ^ (wireDepth n gs w)
  | [], w => by dsimp only [wireDeps, wireDepth]; by_cases hw : w < n <;> simp [hw]
  | g :: gs, w => by
    dsimp only [wireDeps, wireDepth]
    by_cases htop : w = n + gs.length
    · rw [ite_eq_left htop, ite_eq_left htop]
      cases g with
      | notOp a =>
        dsimp only; have iha := wireDeps_len_le n gs a
        rw [Nat.pow_succ]; omega
      | xorOp a b =>
        dsimp only
        have iha := wireDeps_len_le n gs a
        have ihb := wireDeps_len_le n gs b
        have hm1 : 2 ^ wireDepth n gs a ≤ 2 ^ max (wireDepth n gs a) (wireDepth n gs b) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        have hm2 : 2 ^ wireDepth n gs b ≤ 2 ^ max (wireDepth n gs a) (wireDepth n gs b) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
        rw [List.length_append, Nat.pow_succ]; omega
      | orOp a b =>
        dsimp only
        have iha := wireDeps_len_le n gs a
        have ihb := wireDeps_len_le n gs b
        have hm1 : 2 ^ wireDepth n gs a ≤ 2 ^ max (wireDepth n gs a) (wireDepth n gs b) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        have hm2 : 2 ^ wireDepth n gs b ≤ 2 ^ max (wireDepth n gs a) (wireDepth n gs b) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
        rw [List.length_append, Nat.pow_succ]; omega
    · rw [ite_eq_right htop, ite_eq_right htop]; exact wireDeps_len_le n gs w

private theorem evalGates_congr_deps (n : Nat) {u v : Fin (2 ^ n)} :
    forall (gs : List GateOp) (w : Nat),
      (forall j, j ∈ wireDeps n gs w -> u.val.testBit j = v.val.testBit j) ->
      evalGates n u gs w = evalGates n v gs w
  | [], w, h => by
    dsimp only [evalGates]; by_cases hw : w < n
    · rw [ite_eq_left hw, ite_eq_left hw]
      exact h w (by dsimp only [wireDeps]; rw [ite_eq_left hw]; exact List.mem_cons_self)
    · rw [ite_eq_right hw, ite_eq_right hw]
  | g :: gs, w, h => by
    dsimp only [evalGates]; by_cases htop : w = n + gs.length
    · rw [ite_eq_left htop, ite_eq_left htop]
      dsimp only [wireDeps] at h; rw [ite_eq_left htop] at h
      cases g with
      | notOp a => dsimp only at h ⊢; rw [evalGates_congr_deps n gs a h]
      | xorOp a b =>
        dsimp only at h ⊢
        rw [evalGates_congr_deps n gs a (fun j hj => h j (List.mem_append.mpr (Or.inl hj))),
            evalGates_congr_deps n gs b (fun j hj => h j (List.mem_append.mpr (Or.inr hj)))]
      | orOp a b =>
        dsimp only at h ⊢
        rw [evalGates_congr_deps n gs a (fun j hj => h j (List.mem_append.mpr (Or.inl hj))),
            evalGates_congr_deps n gs b (fun j hj => h j (List.mem_append.mpr (Or.inr hj)))]
    · rw [ite_eq_right htop, ite_eq_right htop]
      dsimp only [wireDeps] at h; rw [ite_eq_right htop] at h
      exact evalGates_congr_deps n gs w h

def dedupNat : List Nat -> List Nat
  | [] => []
  | x :: xs => let r := dedupNat xs; if decide (x ∈ r) then r else x :: r

private theorem dedupNat_spec : forall xs : List Nat,
    NoDup (dedupNat xs) ∧ (dedupNat xs).length ≤ xs.length ∧ (forall a, a ∈ dedupNat xs ↔ a ∈ xs)
  | [] => ⟨trivial, Nat.le_refl 0, fun _ => Iff.rfl⟩
  | x :: xs => by
    obtain ⟨hnd, hlen, hmem⟩ := dedupNat_spec xs
    dsimp only [dedupNat]
    by_cases hx : x ∈ dedupNat xs
    · simp only [decide_eq_true hx, ↓reduceIte]; dsimp only [List.length]
      refine ⟨hnd, by omega, fun a => ⟨fun ha => List.mem_cons_of_mem x ((hmem a).mp ha), ?_⟩⟩
      intro ha; rcases List.mem_cons.mp ha with rfl | hrest
      · exact hx
      · exact (hmem a).mpr hrest
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, NoDup, List.length]
      refine ⟨⟨hx, hnd⟩, by omega, fun a => ⟨?_, ?_⟩⟩
      · intro ha; rcases List.mem_cons.mp ha with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x ((hmem a).mp hrest)
      · intro ha; rcases List.mem_cons.mp ha with rfl | hrest
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x ((hmem a).mpr hrest)

def setBitFin : {n : Nat} -> Fin (2 ^ n) -> Nat -> Bool -> Fin (2 ^ n)
  | 0, u, _, _ => u
  | _ + 1, u, 0, b => appendBit (edgeSrc u) b
  | _ + 1, u, k + 1, b => appendBit (setBitFin (edgeSrc u) k b) (lastBit u)

private theorem setBitFin_testBit : forall {n : Nat} (u : Fin (2 ^ n)) (idx j : Nat) (b : Bool),
    idx < n -> (setBitFin u idx b).val.testBit j = (if j = idx then b else u.val.testBit j)
  | 0, _, _, _, _, h => by omega
  | m + 1, u, 0, 0, b, _ => by dsimp only [setBitFin, appendBit]; rw [ite_eq_left rfl, mul_two_add_bit_testBit_zero]
  | m + 1, u, 0, j + 1, b, _ => by
    rw [ite_eq_right (by omega : j + 1 ≠ 0)]
    conv => rhs; arg 1; rw [← append_src_last u]
    dsimp only [setBitFin, appendBit]; rw [Nat.testBit_succ, Nat.testBit_succ]
    have d1 : (2 * (edgeSrc u).val + (if b then 1 else 0)) / 2 = (edgeSrc u).val := by cases b <;> simp <;> omega
    have d2 : (2 * (edgeSrc u).val + (if lastBit u then 1 else 0)) / 2 = (edgeSrc u).val := by cases lastBit u <;> simp <;> omega
    rw [d1, d2]
  | m + 1, u, k + 1, 0, b, _ => by
    rw [ite_eq_right (by omega : 0 ≠ k + 1)]
    conv => rhs; arg 1; rw [← append_src_last u]
    dsimp only [setBitFin, appendBit]; rw [mul_two_add_bit_testBit_zero, mul_two_add_bit_testBit_zero]
  | m + 1, u, k + 1, j + 1, b, _ => by
    conv => rhs; arg 3; arg 1; rw [← append_src_last u]
    dsimp only [setBitFin, appendBit]; rw [Nat.testBit_succ, Nat.testBit_succ]
    have d1 : (2 * (setBitFin (edgeSrc u) k b).val + (if lastBit u then 1 else 0)) / 2 = (setBitFin (edgeSrc u) k b).val := by
      cases lastBit u <;> simp <;> omega
    have d2 : (2 * (edgeSrc u).val + (if lastBit u then 1 else 0)) / 2 = (edgeSrc u).val := by
      cases lastBit u <;> simp <;> omega
    rw [d1, d2, setBitFin_testBit (edgeSrc u) k j b (by omega)]
    by_cases hjk : j = k
    · rw [hjk, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hjk, ite_eq_right (by omega : j + 1 ≠ k + 1)]

private theorem fin_ext_testBit : forall {n : Nat} (u v : Fin (2 ^ n)),
    (forall j, j < n -> u.val.testBit j = v.val.testBit j) -> u = v
  | 0, u, v, _ => Fin.ext (by have := u.isLt; have := v.isLt; omega)
  | m + 1, u, v, h => by
    rw [← append_src_last u, ← append_src_last v]
    have h0 := h 0 (by omega)
    have hb_eq : lastBit u = lastBit v := by
      conv at h0 => lhs; arg 1; rw [← append_src_last u]
      conv at h0 => rhs; arg 1; rw [← append_src_last v]
      dsimp only [appendBit] at h0; rw [mul_two_add_bit_testBit_zero, mul_two_add_bit_testBit_zero] at h0
      exact h0
    have hsrc_eq : edgeSrc u = edgeSrc v := fin_ext_testBit (edgeSrc u) (edgeSrc v) (fun j hj => by
      have hj1 := h (j + 1) (by omega)
      conv at hj1 => lhs; arg 1; rw [← append_src_last u]
      conv at hj1 => rhs; arg 1; rw [← append_src_last v]
      dsimp only [appendBit] at hj1; rw [Nat.testBit_succ, Nat.testBit_succ] at hj1
      have d1 : (2 * (edgeSrc u).val + (if lastBit u then 1 else 0)) / 2 = (edgeSrc u).val := by cases lastBit u <;> simp <;> omega
      have d2 : (2 * (edgeSrc v).val + (if lastBit v then 1 else 0)) / 2 = (edgeSrc v).val := by cases lastBit v <;> simp <;> omega
      rwa [d1, d2] at hj1)
    rw [hb_eq, hsrc_eq]

private theorem flipWest_testBit {m : Nat} (u : Fin (2 ^ (m + 1))) (j : Nat) (hj : j < m + 1) :
    (flipWest u).val.testBit j = (if j = m then !(u.val.testBit m) else u.val.testBit j) := by
  dsimp only [flipWest]; rw [prependBit_testBit _ _ j hj]
  by_cases hjm : j = m
  · rw [hjm, ite_eq_left rfl, ite_eq_left rfl, headBit_eq_testBit]
  · rw [ite_eq_right hjm, ite_eq_right hjm, edgeDst_testBit u j (by omega)]

private theorem filter_pos_len_lt : forall {xs : List Nat}, 0 ∈ xs ->
    (xs.filter (fun j => decide (0 < j))).length < xs.length
  | [], h => nomatch h
  | x :: xs, h => by
    by_cases hx0 : x = 0
    · subst hx0; simp only [List.filter, Nat.lt_irrefl, decide_false, List.length]
      have hle : forall ys : List Nat, (ys.filter (fun j => decide (0 < j))).length ≤ ys.length := by
        intro ys; induction ys with | nil => simp | cons y rest ih => dsimp only [List.filter]; cases decide (0 < y) <;> dsimp only [List.length] <;> omega
      have := hle xs; omega
    · rcases List.mem_cons.mp h with rfl | hm
      · exact absurd rfl hx0
      · simp only [List.filter, decide_eq_true (by omega : 0 < x), List.length]
        have := filter_pos_len_lt hm; omega

private theorem coset_count_lower_bound : forall (N : Nat) (L : List Nat) (D : Fin (2 ^ N) -> Bool) (u0 : Fin (2 ^ N)),
    (forall v : Fin (2 ^ N), (forall j, j ∈ L -> v.val.testBit j = u0.val.testBit j) -> D v = true) ->
    2 ^ (N - L.length) ≤ countFin D
  | 0, L, D, u0, hcoset => by
    rw [Nat.zero_sub]; dsimp only [countFin]
    have hu0 : D u0 = true := hcoset u0 (fun _ _ => rfl)
    have hmem : u0 ∈ (allFin 1).filter D := List.mem_filter.mpr ⟨mem_allFin 1 u0, hu0⟩
    cases hfl : (allFin 1).filter D with
    | nil => rw [hfl] at hmem; nomatch hmem
    | cons _ _ => dsimp only [List.length]; omega
  | m + 1, L, D, u0, hcoset => by
    rw [countFin_appendBit_split]
    let L' := (L.filter (fun j => decide (0 < j))).map (fun j => j - 1)
    have hlen_le : forall ys : List Nat, (ys.filter (fun j => decide (0 < j))).length ≤ ys.length := by
      intro ys; induction ys with | nil => simp | cons y rest ih => dsimp only [List.filter]; cases decide (0 < y) <;> dsimp only [List.length] <;> omega
    by_cases h0 : 0 ∈ L
    · have hlt := filter_pos_len_lt h0
      have hL'_len : L'.length + 1 ≤ L.length := by dsimp only [L']; rw [List.length_map]; omega
      let b0 := lastBit u0
      let w0 := edgeSrc u0
      have hsub : forall w : Fin (2 ^ m),
          (forall k, k ∈ L' -> w.val.testBit k = w0.val.testBit k) -> D (appendBit w b0) = true := by
        intro w hw; refine hcoset (appendBit w b0) (fun j hj => ?_)
        conv => rhs; arg 1; rw [← append_src_last u0]
        cases j with
        | zero => dsimp only [appendBit, b0]; rw [mul_two_add_bit_testBit_zero, mul_two_add_bit_testBit_zero]
        | succ k =>
          have hkL' : k ∈ L' := List.mem_map.mpr ⟨k + 1, List.mem_filter.mpr ⟨hj, decide_eq_true (by omega)⟩, by omega⟩
          dsimp only [appendBit]; rw [Nat.testBit_succ, Nat.testBit_succ]
          have d1 : (2 * w.val + (if b0 then 1 else 0)) / 2 = w.val := by cases b0 <;> simp <;> omega
          have d2 : (2 * (edgeSrc u0).val + (if lastBit u0 then 1 else 0)) / 2 = w0.val := by dsimp only [w0]; cases lastBit u0 <;> simp <;> omega
          rw [d1, d2]; exact hw k hkL'
      have ih := coset_count_lower_bound m L' (fun w => D (appendBit w b0)) w0 hsub
      have hpow : 2 ^ ((m + 1) - L.length) ≤ 2 ^ (m - L'.length) := Nat.pow_le_pow_right (by omega) (by omega)
      cases hb0 : b0 <;> rw [hb0] at ih <;> omega
    · have hL'_len : L'.length ≤ L.length := by dsimp only [L']; rw [List.length_map]; exact hlen_le L
      let w0 := edgeSrc u0
      have hboth : forall (b : Bool) (w : Fin (2 ^ m)),
          (forall k, k ∈ L' -> w.val.testBit k = w0.val.testBit k) -> D (appendBit w b) = true := by
        intro b w hw; refine hcoset (appendBit w b) (fun j hj => ?_)
        cases j with
        | zero => exact absurd hj h0
        | succ k =>
          conv => rhs; arg 1; rw [← append_src_last u0]
          have hkL' : k ∈ L' := List.mem_map.mpr ⟨k + 1, List.mem_filter.mpr ⟨hj, decide_eq_true (by omega)⟩, by omega⟩
          dsimp only [appendBit]; rw [Nat.testBit_succ, Nat.testBit_succ]
          have d1 : (2 * w.val + (if b then 1 else 0)) / 2 = w.val := by cases b <;> simp <;> omega
          have d2 : (2 * (edgeSrc u0).val + (if lastBit u0 then 1 else 0)) / 2 = w0.val := by dsimp only [w0]; cases lastBit u0 <;> simp <;> omega
          rw [d1, d2]; exact hw k hkL'
      have ih0 := coset_count_lower_bound m L' (fun w => D (appendBit w false)) w0 (hboth false)
      have ih1 := coset_count_lower_bound m L' (fun w => D (appendBit w true)) w0 (hboth true)
      have hpow : 2 ^ (m - L.length) ≤ 2 ^ (m - L'.length) := Nat.pow_le_pow_right (by omega) (by omega)
      by_cases hle : L.length ≤ m
      · rw [show (m + 1) - L.length = (m - L.length) + 1 by omega, Nat.pow_succ]; omega
      · rw [show (m + 1) - L.length = 0 by omega]; have := Nat.two_pow_pos (m - L'.length); omega

def packLowBits : (B : Nat) -> Nat -> Fin (2 ^ B)
  | 0, _ => ⟨0, by decide⟩
  | B + 1, n => appendBit (packLowBits B (n / 2)) (decide (n % 2 = 1))

private theorem packLowBits_period : forall (B n : Nat), packLowBits B (n + 2 ^ B) = packLowBits B n
  | 0, _ => rfl
  | B + 1, n => by
    have hpow : 2 ^ (B + 1) = 2 ^ B * 2 := Nat.pow_succ 2 B
    have hdiv : (n + 2 ^ (B + 1)) / 2 = n / 2 + 2 ^ B := by rw [hpow]; omega
    have hmod : (n + 2 ^ (B + 1)) % 2 = n % 2 := by rw [hpow]; omega
    dsimp only [packLowBits]; rw [hdiv, hmod, packLowBits_period B (n / 2)]

/-- Every `{NOT, XOR, OR}` circuit computing `coneApex t` (`t >= 1`) depends on at least
`t + 2` distinct input wires and has logarithmic depth `t + 2 <= 2 ^ C.depth`; moreover,
any circuit reading only the lowest `B` binary bits of `n` computes a `2 ^ B`-periodic predicate
(ruling out bounded input-bit fan-in for `center` under `Problem1`). -/
theorem circuit_depth_lower_bound_and_problem3_bridge :
    (forall (t : Nat), 1 ≤ t -> forall C : SLCircuit (2 * t + 1),
      (forall u : Fin (2 ^ (2 * t + 1)), C.eval u = coneApex t u) ->
      t + 2 ≤ (dedupNat (wireDeps (2 * t + 1) C.gates C.outWire)).length ∧
      t + 2 ≤ 2 ^ C.depth) ∧
    (forall (B : Nat) (C : SLCircuit B) (n : Nat),
      C.eval (packLowBits B (n + 2 ^ B)) = C.eval (packLowBits B n)) ∧
    (Problem1 -> forall (B T0 : Nat) (C : SLCircuit B),
      exists n : Nat, T0 ≤ n ∧ C.eval (packLowBits B n) ≠ center n) := by
  refine ⟨fun t ht C hcomp => ?_, fun B C n => by rw [packLowBits_period], fun hp1 B T0 C => ?_⟩
  · let N := 2 * t + 1
    let S0 := dedupNat (wireDeps N C.gates C.outWire)
    obtain ⟨hnd0, hlen0, hmem0⟩ := dedupNat_spec (wireDeps N C.gates C.outWire)
    have hdep_le : S0.length ≤ 2 ^ C.depth := Nat.le_trans hlen0 (wireDeps_len_le N C.gates C.outWire)
    let D : Fin (2 ^ N) -> Bool := fun u => decide (coneApex t (flipEast u) ≠ coneApex t u)
    have heast := eastFlipCount_eq t ht
    have hex_u0 : exists u0 : Fin (2 ^ N), D u0 = true := by
      refine Classical.byContradiction fun hno => ?_
      have hp : D = (fun _ => false) := by
        funext u; cases hdu : D u
        · rfl
        · exact absurd ⟨u, hdu⟩ hno
      have hz : countFin D = 0 := by rw [hp, countFin_false]
      dsimp only [D] at hz; rw [hz] at heast; have := Nat.two_pow_pos (t + 1); omega
    obtain ⟨u0, hu0⟩ := hex_u0
    have h0_mem : 0 ∈ S0 := by
      refine Classical.byContradiction fun hn0 => ?_
      have heq_eval : C.eval (flipEast u0) = C.eval u0 := evalGates_congr_deps N C.gates C.outWire (fun j hj => by
        have hj0 : j ≠ 0 := fun h => hn0 (h ▸ (hmem0 j).mpr hj)
        rw [flipEast_testBit, ite_eq_right hj0])
      rw [hcomp, hcomp] at heq_eval; dsimp only [D] at hu0; simp [heq_eval] at hu0
    have hW_mem : 2 * t ∈ S0 := by
      refine Classical.byContradiction fun hnW => ?_
      have heq_eval : C.eval (flipWest u0) = C.eval u0 := evalGates_congr_deps N C.gates C.outWire (fun j hj => by
        have hjW : j ≠ 2 * t := fun h => hnW (h ▸ (hmem0 j).mpr hj)
        by_cases hjN : j < 2 * t + 1
        · rw [flipWest_testBit u0 j hjN, ite_eq_right hjW]
        · rw [Nat.testBit_lt_two_pow (by have := (flipWest u0).isLt; exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))),
              Nat.testBit_lt_two_pow (by have := u0.isLt; exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega)))])
      rw [hcomp, hcomp, coneApex_flipWest] at heq_eval
      revert heq_eval; cases coneApex t u0 <;> decide
    obtain ⟨nd1, len1⟩ := filter_neq_exact_len hnd0 h0_mem
    let S1 := S0.filter (fun z => !decide (z = 0))
    have hW_S1 : 2 * t ∈ S1 := List.mem_filter.mpr ⟨hW_mem, by simp [show 2 * t ≠ 0 by omega]⟩
    obtain ⟨_, len2⟩ := filter_neq_exact_len nd1 hW_S1
    let S' := S1.filter (fun z => !decide (z = 2 * t))
    have hS'_len : S'.length + 2 = S0.length := by dsimp only [S', S1, S0] at len1 len2 ⊢; omega
    have hD_step : forall (u : Fin (2 ^ N)) (idx : Nat) (b : Bool), idx < N -> idx ∉ S' ->
        D (setBitFin u idx b) = D u := by
      intro u idx b hidx hnS'
      by_cases hidx0 : idx = 0
      · subst hidx0
        by_cases hbu : b = u.val.testBit 0
        · have heq : setBitFin u 0 b = u := fin_ext_testBit _ _ (fun j hj => by
            rw [setBitFin_testBit u 0 j b hidx]; by_cases hj0 : j = 0
            · rw [hj0, ite_eq_left rfl, hbu]
            · rw [ite_eq_right hj0])
          rw [heq]
        · have heq : setBitFin u 0 b = flipEast u := fin_ext_testBit _ _ (fun j hj => by
            rw [setBitFin_testBit u 0 j b hidx, flipEast_testBit]
            by_cases hj0 : j = 0
            · rw [hj0, ite_eq_left rfl, ite_eq_left rfl]; cases hb_v : b <;> cases hu_v : u.val.testBit 0 <;> simp [hb_v, hu_v] at hbu ⊢
            · rw [ite_eq_right hj0, ite_eq_right hj0])
          have hff : flipEast (flipEast u) = u := by
            dsimp only [flipEast]; rw [edgeSrc_append, lastBit_append, Bool.not_not, append_src_last]
          rw [heq]; dsimp only [D]; rw [hff]
          cases coneApex t (flipEast u) <;> cases coneApex t u <;> decide
      · by_cases hidxW : idx = 2 * t
        · subst hidxW
          by_cases hbu : b = u.val.testBit (2 * t)
          · have heq : setBitFin u (2 * t) b = u := fin_ext_testBit _ _ (fun j hj => by
              rw [setBitFin_testBit u (2 * t) j b hidx]; by_cases hjW : j = 2 * t
              · rw [hjW, ite_eq_left rfl, hbu]
              · rw [ite_eq_right hjW])
            rw [heq]
          · have heq : setBitFin u (2 * t) b = flipWest u := fin_ext_testBit _ _ (fun j hj => by
              rw [setBitFin_testBit u (2 * t) j b hidx, flipWest_testBit u j hj]
              by_cases hjW : j = 2 * t
              · rw [hjW, ite_eq_left rfl, ite_eq_left rfl]; cases hb_v : b <;> cases hu_v : u.val.testBit (2 * t) <;> simp [hb_v, hu_v] at hbu ⊢
              · rw [ite_eq_right hjW, ite_eq_right hjW])
            have hcomm : flipEast (flipWest u) = flipWest (flipEast u) := fin_ext_testBit _ _ (fun j hj => by
              rw [flipEast_testBit, flipWest_testBit (flipEast u) j hj]
              by_cases hj0 : j = 0
              · rw [hj0, ite_eq_left rfl, ite_eq_right (by omega : 0 ≠ 2 * t), flipWest_testBit u 0 (by omega), ite_eq_right (by omega : 0 ≠ 2 * t), flipEast_testBit, ite_eq_left rfl]
              · rw [ite_eq_right hj0, flipWest_testBit u j hj]
                by_cases hjW : j = 2 * t
                · rw [hjW, ite_eq_left rfl, ite_eq_left rfl, flipEast_testBit, ite_eq_right (by omega : 2 * t ≠ 0)]
                · rw [ite_eq_right hjW, ite_eq_right hjW, flipEast_testBit, ite_eq_right hj0])
            rw [heq]; dsimp only [D]; rw [hcomm, coneApex_flipWest, coneApex_flipWest]
            cases coneApex t (flipEast u) <;> cases coneApex t u <;> decide
        · have hnS0 : idx ∉ S0 := fun hm => hnS' (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hm, by simp [hidx0]⟩, by simp [hidxW]⟩)
          have hev1 : coneApex t (setBitFin u idx b) = coneApex t u := by
            rw [← hcomp, ← hcomp]
            exact evalGates_congr_deps N C.gates C.outWire (fun j hj => by
              have hj_ne : j ≠ idx := fun h => hnS0 (h ▸ (hmem0 j).mpr hj)
              rw [setBitFin_testBit u idx j b hidx, ite_eq_right hj_ne])
          have hev2 : coneApex t (flipEast (setBitFin u idx b)) = coneApex t (flipEast u) := by
            rw [← hcomp, ← hcomp]
            exact evalGates_congr_deps N C.gates C.outWire (fun j hj => by
              have hj_ne : j ≠ idx := fun h => hnS0 (h ▸ (hmem0 j).mpr hj)
              rw [flipEast_testBit, flipEast_testBit, setBitFin_testBit u idx j b hidx, setBitFin_testBit u idx 0 b hidx]
              rw [ite_eq_right (show 0 ≠ idx by omega), ite_eq_right hj_ne])
          dsimp only [D]; rw [hev1, hev2]
    have hcoset : forall v : Fin (2 ^ N), (forall j, j ∈ S' -> v.val.testBit j = u0.val.testBit j) -> D v = true := by
      intro v hv
      have hwalk : forall k : Nat, k ≤ N -> forall w : Fin (2 ^ N),
          (forall j, j ∈ S' -> w.val.testBit j = u0.val.testBit j) ->
          (forall j, k ≤ j -> j < N -> w.val.testBit j = u0.val.testBit j) -> D w = true := by
        intro k; induction k with
        | zero =>
          intro _ w _ hhi
          have hw_eq : w = u0 := fin_ext_testBit w u0 (fun j hj => hhi j (Nat.zero_le j) hj)
          rwa [hw_eq]
        | succ r ihr =>
          intro hrN w hwS hhi
          by_cases hrS : r ∈ S'
          · exact ihr (by omega) w hwS (fun j hj1 hj2 => by
              by_cases hjr : j = r
              · rw [hjr]; exact hwS r hrS
              · exact hhi j (by omega) hj2)
          · let w' := setBitFin w r (u0.val.testBit r)
            have hDw : D w' = D w := hD_step w r (u0.val.testBit r) (by omega) hrS
            rw [← hDw]
            refine ihr (by omega) w' (fun j hj => ?_) (fun j hj1 hj2 => ?_)
            · rw [setBitFin_testBit w r j _ (by omega), ite_eq_right (fun (heq : j = r) => hrS (heq ▸ hj))]; exact hwS j hj
            · rw [setBitFin_testBit w r j _ (by omega)]
              by_cases hjr : j = r
              · rw [hjr, ite_eq_left rfl]
              · rw [ite_eq_right hjr]; exact hhi j (by omega) hj2
      exact hwalk N (Nat.le_refl N) v hv (fun _ h1 h2 => by omega)
    have hcb := coset_count_lower_bound N S' D u0 hcoset
    dsimp only [D] at hcb; rw [heast] at hcb
    have hexp_le : N - S'.length ≤ t + 1 := by
      refine Classical.byContradiction fun hgt => ?_
      have hlt_pow : 2 ^ (t + 1) < 2 ^ (N - S'.length) := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    dsimp only [N, S', S1, S0] at hS'_len hdep_le hexp_le ⊢; omega
  · refine Classical.byContradiction fun hno => hp1 ⟨T0, 2 ^ B, Nat.two_pow_pos B, fun n hn => ?_⟩
    have heq1 : C.eval (packLowBits B n) = center n := by
      refine Classical.byContradiction fun hne => hno ⟨n, hn, hne⟩
    have heq2 : C.eval (packLowBits B (n + 2 ^ B)) = center (n + 2 ^ B) := by
      have hpB := Nat.two_pow_pos B
      refine Classical.byContradiction fun hne => hno ⟨n + 2 ^ B, by omega, hne⟩
    rw [packLowBits_period] at heq2; rw [← heq1, ← heq2]

end Ruliology.CellularAutomata.Rule30ChiralConeCircuits
