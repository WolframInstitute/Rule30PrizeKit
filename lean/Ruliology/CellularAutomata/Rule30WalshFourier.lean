module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Walsh-Hadamard spectral borders, Parseval-Poincaré conservation, and `2 ^ t` nonlinearity

This module formalizes the exact integer Walsh-Hadamard transform on `Fin (2 ^ n) -> Bool`,
proving butterfly decomposition, Walsh inversion, and `4 ^ n` Parseval energy conservation;
proves vanishing of all `2 ^ (2 * t)` non-western Walsh coefficients and exact `50/50`
balance of `coneApex t`; proves the discrete Poincaré-Walsh directional energy law (`2 ^ (3 * t + 2)`
eastern energy vs `4 ^ (2 * t + 1)` western energy); proves sharp `2 ^ t` affine nonlinearity
(tight at `t = 1` and `t = 2`); and proves Vazirani's XOR-Lemma and `4 ^ t` block uniformity.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WalshFourier
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
/-! ### 0. Dyadic Word Algebra, `allFin` Enumeration, & Recursive `sumPow2`Sums -/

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

private theorem prepend_src_last {k : Nat} (a : Bool) (w : Fin (2 ^ (k + 1))) :
    edgeSrc (prependBit a w) = prependBit a (edgeSrc w) ∧ lastBit (prependBit a w) = lastBit w := by
  conv => lhs; arg 1; rw [← append_src_last w, prepend_append_comm, edgeSrc_append]
  conv => rhs; arg 1; rw [← append_src_last w, prepend_append_comm, lastBit_append]
  exact ⟨rfl, rfl⟩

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

def sumPow2 : {n : Nat} -> (Fin (2 ^ n) -> Int) -> Int
  | 0, g => g ⟨0, by decide⟩
  | _ + 1, g => sumPow2 (fun w => g (appendBit w false)) + sumPow2 (fun w => g (appendBit w true))

private theorem sumPow2_add : forall {n : Nat} (g h : Fin (2 ^ n) -> Int),
    sumPow2 (fun u => g u + h u) = sumPow2 g + sumPow2 h
  | 0, _, _ => rfl
  | m + 1, g, h => by
    dsimp only [sumPow2]
    rw [sumPow2_add (fun w => g (appendBit w false)) (fun w => h (appendBit w false)),
        sumPow2_add (fun w => g (appendBit w true)) (fun w => h (appendBit w true))]
    omega

private theorem sumPow2_const_mul : forall {n : Nat} (c : Int) (g : Fin (2 ^ n) -> Int),
    sumPow2 (fun u => c * g u) = c * sumPow2 g
  | 0, _, _ => rfl
  | m + 1, c, g => by
    dsimp only [sumPow2]
    rw [sumPow2_const_mul c (fun w => g (appendBit w false)),
        sumPow2_const_mul c (fun w => g (appendBit w true)), Int.mul_add]

private theorem sumPow2_zero : forall n : Nat, sumPow2 (fun (_ : Fin (2 ^ n)) => (0 : Int)) = 0
  | 0 => rfl
  | m + 1 => by dsimp only [sumPow2]; rw [sumPow2_zero m]; rfl

private theorem sumPow2_const : forall (n : Nat) (c : Int), sumPow2 (fun (_ : Fin (2 ^ n)) => c) = ((2 ^ n : Nat) : Int) * c
  | 0, c => by dsimp only [sumPow2]; simp
  | m + 1, c => by
    dsimp only [sumPow2]; rw [sumPow2_const m c, Nat.pow_succ]
    rw [show ((2 ^ m * 2 : Nat) : Int) = ((2 ^ m : Nat) : Int) + ((2 ^ m : Nat) : Int) by omega, Int.add_mul]

/-! ### 1. Exact Walsh-Hadamard Butterfly, Inversion, & Parseval Energy Conservation -/

def pm1 (b : Bool) : Int := if b then -1 else 1

def bitDot : {n : Nat} -> Fin (2 ^ n) -> Fin (2 ^ n) -> Bool
  | 0, _, _ => false
  | _ + 1, s, u => (lastBit s && lastBit u) ^^ bitDot (edgeSrc s) (edgeSrc u)

def walshInt {n : Nat} (g : Fin (2 ^ n) -> Int) (s : Fin (2 ^ n)) : Int :=
  sumPow2 (fun u => pm1 (bitDot s u) * g u)

def walshCoeff {n : Nat} (f : Fin (2 ^ n) -> Bool) (s : Fin (2 ^ n)) : Int :=
  sumPow2 (fun u => pm1 (f u ^^ bitDot s u))

private theorem pm1_xor (a b : Bool) : pm1 (a ^^ b) = pm1 a * pm1 b := by
  cases a <;> cases b <;> rfl

private theorem pm1_sq (a : Bool) : pm1 a * pm1 a = 1 := by
  cases a <;> rfl

private theorem walshCoeff_eq_walshInt {n : Nat} (f : Fin (2 ^ n) -> Bool) (s : Fin (2 ^ n)) :
    walshCoeff f s = walshInt (fun u => pm1 (f u)) s := by
  dsimp only [walshCoeff, walshInt]; congr 1; funext u; rw [pm1_xor, Int.mul_comm]

private theorem bitDot_append {m : Nat} (s' u' : Fin (2 ^ m)) (bs bu : Bool) :
    bitDot (appendBit s' bs) (appendBit u' bu) = ((bs && bu) ^^ bitDot s' u') := by
  dsimp only [bitDot]; rw [lastBit_append, lastBit_append, edgeSrc_append, edgeSrc_append]

private theorem walshInt_butterfly {m : Nat} (g : Fin (2 ^ (m + 1)) -> Int) (s' : Fin (2 ^ m)) :
    walshInt g (appendBit s' false) =
      walshInt (fun w => g (appendBit w false)) s' + walshInt (fun w => g (appendBit w true)) s' ∧
    walshInt g (appendBit s' true) =
      walshInt (fun w => g (appendBit w false)) s' - walshInt (fun w => g (appendBit w true)) s' := by
  dsimp only [walshInt, sumPow2]
  have h00 : (fun w => pm1 (bitDot (appendBit s' false) (appendBit w false)) * g (appendBit w false)) =
      (fun w => pm1 (bitDot s' w) * g (appendBit w false)) := by
    funext w; rw [bitDot_append]; cases bitDot s' w <;> rfl
  have h01 : (fun w => pm1 (bitDot (appendBit s' false) (appendBit w true)) * g (appendBit w true)) =
      (fun w => pm1 (bitDot s' w) * g (appendBit w true)) := by
    funext w; rw [bitDot_append]; cases bitDot s' w <;> rfl
  have h10 : (fun w => pm1 (bitDot (appendBit s' true) (appendBit w false)) * g (appendBit w false)) =
      (fun w => pm1 (bitDot s' w) * g (appendBit w false)) := by
    funext w; rw [bitDot_append]; cases bitDot s' w <;> rfl
  have h11 : (fun w => pm1 (bitDot (appendBit s' true) (appendBit w true)) * g (appendBit w true)) =
      (fun w => (-1 : Int) * (pm1 (bitDot s' w) * g (appendBit w true))) := by
    funext w; rw [bitDot_append]; cases bitDot s' w <;> simp [pm1] <;> omega
  rw [h00, h01, h10, h11, sumPow2_const_mul (-1 : Int)]
  exact ⟨rfl, by omega⟩

private theorem walshInt_parseval : forall {n : Nat} (g : Fin (2 ^ n) -> Int),
    sumPow2 (fun s => walshInt g s * walshInt g s) = ((2 ^ n : Nat) : Int) * sumPow2 (fun u => g u * g u)
  | 0, g => by dsimp only [walshInt, sumPow2, bitDot, pm1]; simp
  | m + 1, g => by
    dsimp only [sumPow2]
    let g0 : Fin (2 ^ m) -> Int := fun w => g (appendBit w false)
    let g1 : Fin (2 ^ m) -> Int := fun w => g (appendBit w true)
    have hbf0 : (fun w => walshInt g (appendBit w false) * walshInt g (appendBit w false)) =
        (fun w => (walshInt g0 w + walshInt g1 w) * (walshInt g0 w + walshInt g1 w)) := by
      funext w; rw [(walshInt_butterfly g w).1]
    have hbf1 : (fun w => walshInt g (appendBit w true) * walshInt g (appendBit w true)) =
        (fun w => (walshInt g0 w - walshInt g1 w) * (walshInt g0 w - walshInt g1 w)) := by
      funext w; rw [(walshInt_butterfly g w).2]
    rw [hbf0, hbf1, ← sumPow2_add]
    have hquad : forall a b : Int, (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a) + 2 * (b * b) := by
      intro a b
      have e1 : (a + b) * (a + b) = a * a + a * b + (b * a + b * b) := by rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have e2 : (a - b) * (a - b) = a * a - a * b - (b * a - b * b) := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have e3 : b * a = a * b := Int.mul_comm b a
      rw [e1, e2, e3]; omega
    have hfn : (fun u => (walshInt g0 u + walshInt g1 u) * (walshInt g0 u + walshInt g1 u) +
        (walshInt g0 u - walshInt g1 u) * (walshInt g0 u - walshInt g1 u)) =
        (fun u => 2 * (walshInt g0 u * walshInt g0 u) + 2 * (walshInt g1 u * walshInt g1 u)) := by
      funext u; exact hquad _ _
    rw [hfn, sumPow2_add, sumPow2_const_mul, sumPow2_const_mul, walshInt_parseval g0, walshInt_parseval g1]
    rw [Nat.pow_succ, show ((2 ^ m * 2 : Nat) : Int) = 2 * ((2 ^ m : Nat) : Int) by omega]
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]

private theorem walshInt_inversion : forall {n : Nat} (g : Fin (2 ^ n) -> Int) (u : Fin (2 ^ n)),
    sumPow2 (fun s => pm1 (bitDot s u) * walshInt g s) = ((2 ^ n : Nat) : Int) * g u
  | 0, g, u => by
    have hu0 : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; omega)
    rw [hu0]; dsimp only [walshInt, sumPow2, bitDot, pm1]; simp
  | m + 1, g, u => by
    conv => lhs; rw [← append_src_last u]
    conv => rhs; rw [← append_src_last u]
    dsimp only [sumPow2]
    let g0 : Fin (2 ^ m) -> Int := fun w => g (appendBit w false)
    let g1 : Fin (2 ^ m) -> Int := fun w => g (appendBit w true)
    let u' := edgeSrc u
    cases hbu : lastBit u
    · have hp0 : (fun w => pm1 (bitDot (appendBit w false) (appendBit u' false)) * walshInt g (appendBit w false)) =
          (fun w => pm1 (bitDot w u') * walshInt g0 w + pm1 (bitDot w u') * walshInt g1 w) := by
        funext w; rw [bitDot_append, (walshInt_butterfly g w).1]; dsimp only [g0, g1]; cases bitDot w u' <;> simp [pm1] <;> omega
      have hp1 : (fun w => pm1 (bitDot (appendBit w true) (appendBit u' false)) * walshInt g (appendBit w true)) =
          (fun w => pm1 (bitDot w u') * walshInt g0 w + (-1 : Int) * (pm1 (bitDot w u') * walshInt g1 w)) := by
        funext w; rw [bitDot_append, (walshInt_butterfly g w).2]; dsimp only [g0, g1]; cases bitDot w u' <;> simp [pm1] <;> omega
      rw [hp0, hp1, sumPow2_add, sumPow2_add, sumPow2_const_mul, walshInt_inversion g0 u', walshInt_inversion g1 u']
      rw [Nat.pow_succ, show ((2 ^ m * 2 : Nat) : Int) = ((2 ^ m : Nat) : Int) + ((2 ^ m : Nat) : Int) by omega, Int.add_mul]
      dsimp only [g0, u']; omega
    · have hp0 : (fun w => pm1 (bitDot (appendBit w false) (appendBit u' true)) * walshInt g (appendBit w false)) =
          (fun w => pm1 (bitDot w u') * walshInt g0 w + pm1 (bitDot w u') * walshInt g1 w) := by
        funext w; rw [bitDot_append, (walshInt_butterfly g w).1]; dsimp only [g0, g1]; cases bitDot w u' <;> simp [pm1] <;> omega
      have hp1 : (fun w => pm1 (bitDot (appendBit w true) (appendBit u' true)) * walshInt g (appendBit w true)) =
          (fun w => (-1 : Int) * (pm1 (bitDot w u') * walshInt g0 w) + pm1 (bitDot w u') * walshInt g1 w) := by
        funext w; rw [bitDot_append, (walshInt_butterfly g w).2]; dsimp only [g0, g1]; cases bitDot w u' <;> simp [pm1] <;> omega
      rw [hp0, hp1, sumPow2_add, sumPow2_add, sumPow2_const_mul, walshInt_inversion g0 u', walshInt_inversion g1 u']
      rw [Nat.pow_succ, show ((2 ^ m * 2 : Nat) : Int) = ((2 ^ m : Nat) : Int) + ((2 ^ m : Nat) : Int) by omega, Int.add_mul]
      dsimp only [g1, u']; omega

private theorem pow_four_eq_mul_two : forall n : Nat, ((4 ^ n : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int)
  | 0 => rfl
  | m + 1 => by
    rw [Nat.pow_succ 4 m, Nat.pow_succ 2 m]
    have ih := pow_four_eq_mul_two m
    have h4 : ((4 ^ m * 4 : Nat) : Int) = 4 * ((4 ^ m : Nat) : Int) := by omega
    have h2 : ((2 ^ m * 2 : Nat) : Int) = 2 * ((2 ^ m : Nat) : Int) := by omega
    rw [h4, h2, ih]
    rw [show (2 * ((2 ^ m : Nat) : Int)) * (2 * ((2 ^ m : Nat) : Int)) = 4 * (((2 ^ m : Nat) : Int) * ((2 ^ m : Nat) : Int)) by
      rw [← Int.mul_assoc, Int.mul_comm (2 * ((2 ^ m : Nat) : Int)) 2, ← Int.mul_assoc, Int.mul_assoc]; rfl]

/-- Exact Walsh-Hadamard butterfly decomposition, Walsh-Fourier inversion, and Parseval
`4 ^ n` energy conservation for arbitrary Boolean functions `f : Fin (2 ^ n) -> Bool`. -/
theorem walsh_butterfly_inversion_and_parseval :
    (forall {m : Nat} (f : Fin (2 ^ (m + 1)) -> Bool) (s' : Fin (2 ^ m)),
      walshCoeff f (appendBit s' false) =
        walshCoeff (fun w => f (appendBit w false)) s' + walshCoeff (fun w => f (appendBit w true)) s' ∧
      walshCoeff f (appendBit s' true) =
        walshCoeff (fun w => f (appendBit w false)) s' - walshCoeff (fun w => f (appendBit w true)) s') ∧
    (forall {n : Nat} (f : Fin (2 ^ n) -> Bool) (u : Fin (2 ^ n)),
      sumPow2 (fun s => pm1 (bitDot s u) * walshCoeff f s) = ((2 ^ n : Nat) : Int) * pm1 (f u)) ∧
    (forall {n : Nat} (f : Fin (2 ^ n) -> Bool),
      sumPow2 (fun s => walshCoeff f s * walshCoeff f s) = ((4 ^ n : Nat) : Int)) := by
  refine ⟨fun f s' => ?_, fun f u => ?_, fun {n} f => ?_⟩
  · simp only [walshCoeff_eq_walshInt]; exact walshInt_butterfly (fun u => pm1 (f u)) s'
  · have hfn : (fun s => pm1 (bitDot s u) * walshCoeff f s) = (fun s => pm1 (bitDot s u) * walshInt (fun v => pm1 (f v)) s) := by
      funext s; rw [walshCoeff_eq_walshInt]
    rw [hfn, walshInt_inversion]
  · have hfn : (fun s => walshCoeff f s * walshCoeff f s) = (fun s => walshInt (fun v => pm1 (f v)) s * walshInt (fun v => pm1 (f v)) s) := by
      funext s; rw [walshCoeff_eq_walshInt]
    have hsq : (fun u : Fin (2 ^ n) => pm1 (f u) * pm1 (f u)) = (fun _ => (1 : Int)) := by funext u; exact pm1_sq (f u)
    rw [hfn, walshInt_parseval, hsq, sumPow2_const, Int.mul_one, pow_four_eq_mul_two]

/-! ### 2. Chiral Western Spectrum Annihilation & Exact `50/50` Lightcone Balance -/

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

private theorem rule_not_left (a b c : Bool) : rule (!a) b c = !(rule a b c) := by
  dsimp only [rule]; cases a <;> cases (b || c) <;> rfl

private theorem coneApex_flipWest : forall (t : Nat) (u : Fin (2 ^ (2 * t + 1))),
    coneApex t (flipWest u) = !(coneApex t u)
  | 0, u => by dsimp only [coneApex, flipWest]; rw [headBit_prepend]
  | t + 1, u => by
    have hstep : forall (m : Nat) (x : Fin (2 ^ (m + 3))),
        spatialStepWord (m + 1) (flipWest x) = flipWest (spatialStepWord (m + 1) x) := by
      intro m x; dsimp only [spatialStepWord, flipWest]
      rw [headBit_prepend, edgeDst_prepend, headBit_prepend, edgeDst_prepend, rule_not_left]
    dsimp only [coneApex]; rw [hstep (2 * t) u, coneApex_flipWest t]

private theorem flipWest_append {m : Nat} (w : Fin (2 ^ (m + 1))) (b : Bool) :
    flipWest (appendBit w b) = appendBit (flipWest w) b := by
  dsimp only [flipWest]; rw [headBit_append, edgeDst_append, prepend_append_comm]

private theorem sumPow2_flipWest : forall {m : Nat} (g : Fin (2 ^ (m + 1)) -> Int),
    sumPow2 (fun u => g (flipWest u)) = sumPow2 g
  | 0, g => by
    change sumPow2 (fun w : Fin (2 ^ 0) => g (flipWest (appendBit w false))) +
        sumPow2 (fun w : Fin (2 ^ 0) => g (flipWest (appendBit w true))) =
      sumPow2 (fun w : Fin (2 ^ 0) => g (appendBit w false)) +
        sumPow2 (fun w : Fin (2 ^ 0) => g (appendBit w true))
    dsimp only [sumPow2]
    have hf0 : flipWest (appendBit (⟨0, by decide⟩ : Fin (2 ^ 0)) false) = appendBit (⟨0, by decide⟩ : Fin (2 ^ 0)) true := by decide
    have hf1 : flipWest (appendBit (⟨0, by decide⟩ : Fin (2 ^ 0)) true) = appendBit (⟨0, by decide⟩ : Fin (2 ^ 0)) false := by decide
    rw [hf0, hf1]; omega
  | m + 1, g => by
    change sumPow2 (fun w : Fin (2 ^ (m + 1)) => g (flipWest (appendBit w false))) +
        sumPow2 (fun w : Fin (2 ^ (m + 1)) => g (flipWest (appendBit w true))) =
      sumPow2 (fun w : Fin (2 ^ (m + 1)) => g (appendBit w false)) +
        sumPow2 (fun w : Fin (2 ^ (m + 1)) => g (appendBit w true))
    have h0 : (fun w : Fin (2 ^ (m + 1)) => g (flipWest (appendBit w false))) = (fun w => g (appendBit (flipWest w) false)) := by
      funext w; rw [flipWest_append]
    have h1 : (fun w : Fin (2 ^ (m + 1)) => g (flipWest (appendBit w true))) = (fun w => g (appendBit (flipWest w) true)) := by
      funext w; rw [flipWest_append]
    rw [h0, h1, sumPow2_flipWest (fun w => g (appendBit w false)), sumPow2_flipWest (fun w => g (appendBit w true))]

private theorem bitDot_prepend : forall {m : Nat} (bs bu : Bool) (s' u' : Fin (2 ^ m)),
    bitDot (prependBit bs s') (prependBit bu u') = ((bs && bu) ^^ bitDot s' u')
  | 0, bs, bu, s', u' => by
    have hs0 : s' = ⟨0, by decide⟩ := Fin.ext (by have := s'.isLt; omega)
    have hu0 : u' = ⟨0, by decide⟩ := Fin.ext (by have := u'.isLt; omega)
    rw [hs0, hu0]; cases bs <;> cases bu <;> decide
  | m + 1, bs, bu, s', u' => by
    change ((lastBit (prependBit bs s') && lastBit (prependBit bu u')) ^^
      bitDot (edgeSrc (prependBit bs s')) (edgeSrc (prependBit bu u'))) =
      ((bs && bu) ^^ ((lastBit s' && lastBit u') ^^ bitDot (edgeSrc s') (edgeSrc u')))
    rw [(prepend_src_last bs s').1, (prepend_src_last bs s').2,
        (prepend_src_last bu u').1, (prepend_src_last bu u').2,
        bitDot_prepend bs bu (edgeSrc s') (edgeSrc u')]
    cases (lastBit s' && lastBit u') <;> cases (bs && bu) <;> cases bitDot (edgeSrc s') (edgeSrc u') <;> rfl

private theorem sumPow2_pm1_eq_countFin : forall {n : Nat} (p : Fin (2 ^ n) -> Bool),
    sumPow2 (fun u => pm1 (p u)) = ((2 ^ n : Nat) : Int) - 2 * ((countFin p : Nat) : Int)
  | 0, p => by
    have ha0 : allFin (2 ^ 0) = [⟨0, by decide⟩] := rfl
    dsimp only [sumPow2, countFin]; rw [ha0]; dsimp only [List.filter]
    cases p ⟨0, by decide⟩ <;> simp [pm1]
  | m + 1, p => by
    dsimp only [sumPow2]
    rw [countFin_appendBit_split, sumPow2_pm1_eq_countFin (fun w => p (appendBit w false)),
        sumPow2_pm1_eq_countFin (fun w => p (appendBit w true)), Nat.pow_succ]
    omega

private theorem bitDot_zero : forall {n : Nat} (u : Fin (2 ^ n)), bitDot ⟨0, Nat.two_pow_pos n⟩ u = false
  | 0, _ => rfl
  | m + 1, u => by
    have hz : (⟨0, Nat.two_pow_pos (m + 1)⟩ : Fin (2 ^ (m + 1))) = appendBit ⟨0, Nat.two_pow_pos m⟩ false := by apply Fin.ext; rfl
    rw [hz]; conv => lhs; arg 2; rw [← append_src_last u]
    rw [bitDot_append, Bool.false_and, Bool.false_xor, bitDot_zero (edgeSrc u)]

/-- For every `t : Nat`, all `2 ^ (2 * t)` frequency masks omitting the western border bit
(`headBit s = false`) have `walshCoeff (coneApex t) s = 0`; at `s = 0`, `coneApex t` hits `true`
on exact half (`2 ^ (2 * t)`) of all `2 ^ (2 * t + 1)` configurations. -/
theorem chiral_western_spectrum_annihilation_and_balance :
    (forall (t : Nat) (s : Fin (2 ^ (2 * t + 1))), headBit s = false -> walshCoeff (coneApex t) s = 0) ∧
    (forall t : Nat, walshCoeff (coneApex t) ⟨0, Nat.two_pow_pos _⟩ = 0 ∧ countFin (coneApex t) = 2 ^ (2 * t)) := by
  have hvanish : forall (t : Nat) (s : Fin (2 ^ (2 * t + 1))), headBit s = false -> walshCoeff (coneApex t) s = 0 := by
    intro t s hhs
    let g : Fin (2 ^ (2 * t + 1)) -> Int := fun u => pm1 (coneApex t u ^^ bitDot s u)
    have hinv := sumPow2_flipWest g
    have hneg : (fun u => g (flipWest u)) = (fun u => (-1 : Int) * g u) := by
      funext u; dsimp only [g]
      have hbd : bitDot s (flipWest u) = bitDot s u := by
        conv => lhs; arg 1; rw [← prepend_head_edgeDst s]
        conv => rhs; arg 1; rw [← prepend_head_edgeDst s]
        conv => rhs; arg 2; rw [← prepend_head_edgeDst u]
        dsimp only [flipWest]; rw [hhs, bitDot_prepend, bitDot_prepend, Bool.false_and, Bool.false_and]
      rw [coneApex_flipWest, hbd]
      cases coneApex t u <;> cases bitDot s u <;> rfl
    rw [hneg, sumPow2_const_mul] at hinv
    dsimp only [walshCoeff]; change sumPow2 g = 0; omega
  refine ⟨hvanish, fun t => ?_⟩
  have hz_hd : headBit (⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Fin (2 ^ (2 * t + 1))) = false := by
    dsimp only [headBit]; simp
  have hw0 := hvanish t ⟨0, Nat.two_pow_pos _⟩ hz_hd
  refine ⟨hw0, ?_⟩
  have hsum := hw0
  dsimp only [walshCoeff] at hsum
  have hbd0 : (fun u : Fin (2 ^ (2 * t + 1)) => pm1 (coneApex t u ^^ bitDot ⟨0, Nat.two_pow_pos _⟩ u)) =
      (fun u => pm1 (coneApex t u)) := by funext u; rw [bitDot_zero, Bool.xor_false]
  rw [hbd0, sumPow2_pm1_eq_countFin] at hsum
  have hp2 : ((2 ^ (2 * t + 1) : Nat) : Int) = 2 * ((2 ^ (2 * t) : Nat) : Int) := by rw [Nat.pow_succ]; omega
  omega

/-! ### 3. Discrete Poincaré-Walsh Derivative Identity & `2 ^ (3 * t + 2)` Eastern Energy -/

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
    intro xs; induction xs with | nil => rfl | cons _ _ ih => exact ih
  exact h _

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

private theorem flipEast_append {m : Nat} (v : Fin (2 ^ m)) (b : Bool) :
    flipEast (appendBit v b) = appendBit v (!b) := by
  dsimp only [flipEast]; rw [edgeSrc_append, lastBit_append]

def eastFlipCount {m : Nat} (f : Fin (2 ^ (m + 1)) -> Bool) : Nat :=
  countFin (fun u => decide (f (flipEast u) ≠ f u))

private theorem sumPow2_indicator_four : forall {n : Nat} (p : Fin (2 ^ n) -> Bool),
    sumPow2 (fun w => if p w then (4 : Int) else 0) = 4 * ((countFin p : Nat) : Int)
  | 0, p => by
    have ha0 : allFin (2 ^ 0) = [⟨0, by decide⟩] := rfl
    dsimp only [sumPow2, countFin]; rw [ha0]; dsimp only [List.filter]
    cases p ⟨0, by decide⟩ <;> simp
  | m + 1, p => by
    dsimp only [sumPow2]; rw [countFin_appendBit_split,
      sumPow2_indicator_four (fun w => p (appendBit w false)),
      sumPow2_indicator_four (fun w => p (appendBit w true))]; omega

private theorem poincare_east_general {m : Nat} (f : Fin (2 ^ (m + 1)) -> Bool) :
    sumPow2 (fun s : Fin (2 ^ (m + 1)) => if lastBit s then walshCoeff f s * walshCoeff f s else 0) =
      ((2 ^ (m + 1) : Nat) : Int) * ((eastFlipCount f : Nat) : Int) := by
  dsimp only [sumPow2]
  have h0 : (fun w : Fin (2 ^ m) => if lastBit (appendBit w false) then walshCoeff f (appendBit w false) * walshCoeff f (appendBit w false) else 0) =
      (fun _ => (0 : Int)) := by funext w; rw [lastBit_append]; rfl
  let d : Fin (2 ^ m) -> Int := fun w => pm1 (f (appendBit w false)) - pm1 (f (appendBit w true))
  have h1 : (fun w : Fin (2 ^ m) => if lastBit (appendBit w true) then walshCoeff f (appendBit w true) * walshCoeff f (appendBit w true) else 0) =
      (fun w => walshInt d w * walshInt d w) := by
    funext w; rw [lastBit_append, ite_eq_left rfl, walshCoeff_eq_walshInt, (walshInt_butterfly (fun u => pm1 (f u)) w).2]
    have hlin : walshInt (fun u => pm1 (f (appendBit u false))) w - walshInt (fun u => pm1 (f (appendBit u true))) w = walshInt d w := by
      dsimp only [walshInt, d]
      have hsub : (fun u => pm1 (bitDot w u) * (pm1 (f (appendBit u false)) - pm1 (f (appendBit u true)))) =
          (fun u => pm1 (bitDot w u) * pm1 (f (appendBit u false)) + (-1 : Int) * (pm1 (bitDot w u) * pm1 (f (appendBit u true)))) := by
        funext u; rw [Int.mul_sub]; omega
      rw [hsub, sumPow2_add, sumPow2_const_mul]; omega
    rw [hlin]
  rw [h0, h1, sumPow2_zero, Int.zero_add, walshInt_parseval d]
  have hdsq : (fun u : Fin (2 ^ m) => d u * d u) = (fun u => if decide (f (appendBit u false) ≠ f (appendBit u true)) then (4 : Int) else 0) := by
    funext u; dsimp only [d]; cases f (appendBit u false) <;> cases f (appendBit u true) <;> rfl
  rw [hdsq, sumPow2_indicator_four]
  have heast_split : eastFlipCount f = 2 * countFin (fun u : Fin (2 ^ m) => decide (f (appendBit u false) ≠ f (appendBit u true))) := by
    dsimp only [eastFlipCount]; rw [countFin_appendBit_split]
    have hs0 : (fun v : Fin (2 ^ m) => decide (f (flipEast (appendBit v false)) ≠ f (appendBit v false))) =
        (fun v => decide (f (appendBit v false) ≠ f (appendBit v true))) := by
      funext v; rw [flipEast_append]; simp only [Bool.not_false]; cases f (appendBit v false) <;> cases f (appendBit v true) <;> rfl
    have hs1 : (fun v : Fin (2 ^ m) => decide (f (flipEast (appendBit v true)) ≠ f (appendBit v true))) =
        (fun v => decide (f (appendBit v false) ≠ f (appendBit v true))) := by
      funext v; rw [flipEast_append]; simp only [Bool.not_true]
    rw [hs0, hs1]; omega
  rw [heast_split, Nat.pow_succ]
  let A := ((2 ^ m : Nat) : Int)
  let X := ((countFin (fun u => decide (f (appendBit u false) ≠ f (appendBit u true))) : Nat) : Int)
  have hpow_c : ((2 ^ m * 2 : Nat) : Int) = 2 * A := by dsimp only [A]; omega
  have hcnt_c : ((2 * countFin (fun u => decide (f (appendBit u false) ≠ f (appendBit u true))) : Nat) : Int) = 2 * X := by dsimp only [X]; omega
  rw [hpow_c, hcnt_c]
  change A * (4 * X) = (2 * A) * (2 * X)
  rw [show (4 : Int) * X = 2 * (2 * X) by omega, ← Int.mul_assoc, Int.mul_comm A 2]

/-- Discrete Poincaré-Walsh directional energy identity and exact chiral spectral energy split
on `coneApex t` (`t >= 1`): eastern-border energy `2 ^ (3 * t + 2)` vs western-border energy `4 ^ (2 * t + 1)`. -/
theorem poincare_walsh_derivative_and_eastern_energy :
    (forall {m : Nat} (f : Fin (2 ^ (m + 1)) -> Bool),
      sumPow2 (fun s => if lastBit s then walshCoeff f s * walshCoeff f s else 0) =
        ((2 ^ (m + 1) : Nat) : Int) * ((eastFlipCount f : Nat) : Int)) ∧
    (forall t : Nat, 1 ≤ t ->
      sumPow2 (fun s : Fin (2 ^ (2 * t + 1)) => if lastBit s then walshCoeff (coneApex t) s * walshCoeff (coneApex t) s else 0) =
        ((2 ^ (3 * t + 2) : Nat) : Int) ∧
      sumPow2 (fun s : Fin (2 ^ (2 * t + 1)) => if headBit s then walshCoeff (coneApex t) s * walshCoeff (coneApex t) s else 0) =
        ((4 ^ (2 * t + 1) : Nat) : Int)) := by
  refine ⟨fun f => poincare_east_general f, fun t ht => ⟨?_, ?_⟩⟩
  · rw [poincare_east_general (coneApex t)]
    dsimp only [eastFlipCount]; rw [eastFlipCount_eq t ht]
    have hexp : 2 ^ (2 * t + 1) * 2 ^ (t + 1) = 2 ^ (3 * t + 2) := by
      rw [← Nat.pow_add, show (2 * t + 1) + (t + 1) = 3 * t + 2 by omega]
    rw [← Int.natCast_mul, hexp]
  · have hwest_eq : (fun s : Fin (2 ^ (2 * t + 1)) => if headBit s then walshCoeff (coneApex t) s * walshCoeff (coneApex t) s else 0) =
        (fun s => walshCoeff (coneApex t) s * walshCoeff (coneApex t) s) := by
      funext s; cases hhs : headBit s
      · rw [ite_eq_right (by decide), chiral_western_spectrum_annihilation_and_balance.1 t s hhs]; rfl
      · rw [ite_eq_left rfl]
    rw [hwest_eq, walsh_butterfly_inversion_and_parseval.2.2]

/-! ### 4. Sharp `2 ^ (t + 1)` Eastern Correlation Cap & `2 ^ t` Nonlinearity Bound -/

def affineFn {n : Nat} (s : Fin (2 ^ n)) (c : Bool) (u : Fin (2 ^ n)) : Bool := c ^^ bitDot s u

def hammingDist {n : Nat} (f g : Fin (2 ^ n) -> Bool) : Nat :=
  countFin (fun u => decide (f u ≠ g u))

private theorem sumPow2_abs_le_indicator : forall {n : Nat} (g : Fin (2 ^ n) -> Int) (p : Fin (2 ^ n) -> Bool) (B : Nat),
    (forall u, -(if p u then (B : Int) else 0) ≤ g u ∧ g u ≤ (if p u then (B : Int) else 0)) ->
    -(((B * countFin p : Nat) : Int)) ≤ sumPow2 g ∧ sumPow2 g ≤ ((B * countFin p : Nat) : Int)
  | 0, g, p, B, h => by
    have ha0 : allFin (2 ^ 0) = [⟨0, by decide⟩] := rfl
    dsimp only [sumPow2, countFin]; rw [ha0]; dsimp only [List.filter]
    have h0 := h ⟨0, by decide⟩
    cases hp0 : p ⟨0, by decide⟩ <;> rw [hp0] at h0 <;> simp at h0 ⊢ <;> omega
  | m + 1, g, p, B, h => by
    dsimp only [sumPow2]
    obtain ⟨l0, r0⟩ := sumPow2_abs_le_indicator (fun w => g (appendBit w false)) (fun w => p (appendBit w false)) B (fun w => h (appendBit w false))
    obtain ⟨l1, r1⟩ := sumPow2_abs_le_indicator (fun w => g (appendBit w true)) (fun w => p (appendBit w true)) B (fun w => h (appendBit w true))
    rw [countFin_appendBit_split, Nat.mul_add]
    omega

private theorem natAbs_le_of_int_bounds {z : Int} {B : Nat} (h1 : -((B : Int)) ≤ z) (h2 : z ≤ (B : Int)) :
    z.natAbs ≤ B := by omega

private theorem pm1_pair_same_bound (a b d : Bool) :
    -(if !decide (a ≠ b) then (2 : Int) else 0) ≤ pm1 (a ^^ d) + pm1 (b ^^ d) ∧
    pm1 (a ^^ d) + pm1 (b ^^ d) ≤ (if !decide (a ≠ b) then (2 : Int) else 0) := by
  cases a <;> cases b <;> cases d <;> decide

private theorem pm1_pair_flip_bound (a b d : Bool) :
    -(if decide (a ≠ b) then (2 : Int) else 0) ≤ pm1 (a ^^ d) + (-1 : Int) * pm1 (b ^^ d) ∧
    pm1 (a ^^ d) + (-1 : Int) * pm1 (b ^^ d) ≤ (if decide (a ≠ b) then (2 : Int) else 0) := by
  cases a <;> cases b <;> cases d <;> decide

private theorem pm1_ne_affine (a c d : Bool) :
    pm1 (decide (a ≠ (c ^^ d))) = pm1 c * pm1 (a ^^ d) := by
  cases a <;> cases c <;> cases d <;> decide

/-- Sharp chiral correlation and cryptographic nonlinearity bounds on `coneApex t` (`t >= 1`):
masks with `lastBit s = true` satisfy `|W(s)| <= 2 ^ (t + 1)`, all masks satisfy
`|W(s)| <= 2 ^ (2 * t + 1) - 2 ^ (t + 1)`, every affine function has Hamming distance
`>= 2 ^ t` from `coneApex t`, and `2 ^ t` is attained with equality at `t = 1` and `t = 2`. -/
theorem sharp_chiral_correlation_and_nonlinearity_bounds :
    (forall (t : Nat), 1 ≤ t -> forall s : Fin (2 ^ (2 * t + 1)),
      (lastBit s = true -> (walshCoeff (coneApex t) s).natAbs ≤ 2 ^ (t + 1)) ∧
      (walshCoeff (coneApex t) s).natAbs ≤ 2 ^ (2 * t + 1) - 2 ^ (t + 1) ∧
      (forall c : Bool, 2 ^ t ≤ hammingDist (coneApex t) (affineFn s c))) ∧
    (exists (s1 : Fin (2 ^ 3)) (c1 : Bool), hammingDist (coneApex 1) (affineFn s1 c1) = 2) ∧
    (exists (s2 : Fin (2 ^ 5)) (c2 : Bool), hammingDist (coneApex 2) (affineFn s2 c2) = 4) := by
  refine ⟨fun t ht s => ?_, ⟨⟨4, by decide⟩, true, by decide⟩, ⟨⟨28, by decide⟩, true, by decide⟩⟩
  let m := 2 * t
  let flipP : Fin (2 ^ m) -> Bool := fun w => decide (coneApex t (appendBit w false) ≠ coneApex t (appendBit w true))
  have hflipP_cnt : 2 * countFin flipP = 2 ^ (t + 1) := by
    have he := eastFlipCount_eq t ht
    rw [countFin_appendBit_split] at he
    have hs0 : (fun v : Fin (2 ^ m) => decide (coneApex t (flipEast (appendBit v false)) ≠ coneApex t (appendBit v false))) = flipP := by
      funext v; dsimp only [flipP]; rw [flipEast_append]; simp only [Bool.not_false]; cases coneApex t (appendBit v false) <;> cases coneApex t (appendBit v true) <;> rfl
    have hs1 : (fun v : Fin (2 ^ m) => decide (coneApex t (flipEast (appendBit v true)) ≠ coneApex t (appendBit v true))) = flipP := by
      funext v; dsimp only [flipP]; rw [flipEast_append]; simp only [Bool.not_true]
    rw [hs0, hs1] at he; omega
  let s' := edgeSrc s
  have hs_decomp : s = appendBit s' (lastBit s) := (append_src_last s).symm
  have hpow_le : 2 ^ (t + 1) ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_2t1 : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ]; omega
  have hpow_t1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [Nat.pow_succ]; omega
  have hbnds : -(((2 ^ (2 * t + 1) - 2 ^ (t + 1) : Nat) : Int)) ≤ walshCoeff (coneApex t) s ∧
      walshCoeff (coneApex t) s ≤ ((2 ^ (2 * t + 1) - 2 ^ (t + 1) : Nat) : Int) ∧
      (lastBit s = true -> (walshCoeff (coneApex t) s).natAbs ≤ 2 ^ (t + 1)) := by
    cases hbs : lastBit s
    · have hs_eq : s = appendBit s' false := by rw [hs_decomp, hbs]
      rw [hs_eq, (walsh_butterfly_inversion_and_parseval.1 (coneApex t) s').1]
      dsimp only [walshCoeff]; rw [← sumPow2_add]
      let sameP : Fin (2 ^ m) -> Bool := fun w => !flipP w
      have hsame_cnt : countFin sameP + countFin flipP = 2 ^ m := by
        have htot : forall (M : Nat) (q : Fin M -> Bool), countFin (fun x => !q x) + countFin q = M := by
          intro M q; dsimp only [countFin]
          have haux : forall xs : List (Fin M), (xs.filter (fun x => !q x)).length + (xs.filter q).length = xs.length := by
            intro xs; induction xs with
            | nil => rfl
            | cons x rest ih => cases hqx : q x <;> simp only [List.filter, hqx, Bool.not_false, Bool.not_true, List.length] <;> omega
          rw [haux, allFin_length]
        exact htot (2 ^ m) flipP
      have hterm : forall w : Fin (2 ^ m),
          -(if sameP w then (2 : Int) else 0) ≤ pm1 (coneApex t (appendBit w false) ^^ bitDot s' w) + pm1 (coneApex t (appendBit w true) ^^ bitDot s' w) ∧
          pm1 (coneApex t (appendBit w false) ^^ bitDot s' w) + pm1 (coneApex t (appendBit w true) ^^ bitDot s' w) ≤ (if sameP w then (2 : Int) else 0) := by
        intro w; exact pm1_pair_same_bound (coneApex t (appendBit w false)) (coneApex t (appendBit w true)) (bitDot s' w)
      obtain ⟨hl, hr⟩ := sumPow2_abs_le_indicator (fun w => pm1 (coneApex t (appendBit w false) ^^ bitDot s' w) + pm1 (coneApex t (appendBit w true) ^^ bitDot s' w)) sameP 2 hterm
      have h2same : 2 * countFin sameP = 2 ^ (2 * t + 1) - 2 ^ (t + 1) := by dsimp only [m] at hsame_cnt; omega
      rw [h2same] at hl hr
      exact ⟨hl, hr, fun h => by nomatch h⟩
    · have hs_eq : s = appendBit s' true := by rw [hs_decomp, hbs]
      rw [hs_eq, (walsh_butterfly_inversion_and_parseval.1 (coneApex t) s').2]
      have hsub : walshCoeff (fun w => coneApex t (appendBit w false)) s' - walshCoeff (fun w => coneApex t (appendBit w true)) s' =
          sumPow2 (fun w => pm1 (coneApex t (appendBit w false) ^^ bitDot s' w) + (-1 : Int) * pm1 (coneApex t (appendBit w true) ^^ bitDot s' w)) := by
        dsimp only [walshCoeff]; rw [sumPow2_add, sumPow2_const_mul]; omega
      rw [hsub]
      have hterm : forall w : Fin (2 ^ m),
          -(if flipP w then (2 : Int) else 0) ≤ pm1 (coneApex t (appendBit w false) ^^ bitDot s' w) + (-1 : Int) * pm1 (coneApex t (appendBit w true) ^^ bitDot s' w) ∧
          pm1 (coneApex t (appendBit w false) ^^ bitDot s' w) + (-1 : Int) * pm1 (coneApex t (appendBit w true) ^^ bitDot s' w) ≤ (if flipP w then (2 : Int) else 0) := by
        intro w; exact pm1_pair_flip_bound (coneApex t (appendBit w false)) (coneApex t (appendBit w true)) (bitDot s' w)
      obtain ⟨hl, hr⟩ := sumPow2_abs_le_indicator (fun w => pm1 (coneApex t (appendBit w false) ^^ bitDot s' w) + (-1 : Int) * pm1 (coneApex t (appendBit w true) ^^ bitDot s' w)) flipP 2 hterm
      rw [hflipP_cnt] at hl hr
      have hgap : ((2 ^ (t + 1) : Nat) : Int) ≤ ((2 ^ (2 * t + 1) - 2 ^ (t + 1) : Nat) : Int) := by omega
      exact ⟨by omega, by omega, fun _ => natAbs_le_of_int_bounds hl hr⟩
  rcases hbnds with ⟨hl, hr, heast_cap⟩
  refine ⟨heast_cap, natAbs_le_of_int_bounds hl hr, fun c => ?_⟩
  have hhd_eq : ((2 ^ (2 * t + 1) : Nat) : Int) - 2 * ((hammingDist (coneApex t) (affineFn s c) : Nat) : Int) =
      pm1 c * walshCoeff (coneApex t) s := by
    have hsum := sumPow2_pm1_eq_countFin (fun u => decide (coneApex t u ≠ affineFn s c u))
    have hpm : (fun u : Fin (2 ^ (2 * t + 1)) => pm1 (decide (coneApex t u ≠ affineFn s c u))) =
        (fun u => pm1 c * pm1 (coneApex t u ^^ bitDot s u)) := by
      funext u; exact pm1_ne_affine (coneApex t u) c (bitDot s u)
    rw [hpm, sumPow2_const_mul] at hsum; dsimp only [walshCoeff, hammingDist]; omega
  have hint_bnds : -(2 * ((2 ^ (2 * t) : Nat) : Int) - 2 * ((2 ^ t : Nat) : Int)) ≤ walshCoeff (coneApex t) s ∧
      walshCoeff (coneApex t) s ≤ 2 * ((2 ^ (2 * t) : Nat) : Int) - 2 * ((2 ^ t : Nat) : Int) := by
    have hsub_cast : ((2 ^ (2 * t + 1) - 2 ^ (t + 1) : Nat) : Int) = 2 * ((2 ^ (2 * t) : Nat) : Int) - 2 * ((2 ^ t : Nat) : Int) := by omega
    rw [hsub_cast] at hl hr; exact ⟨hl, hr⟩
  have h2t1_cast : ((2 ^ (2 * t + 1) : Nat) : Int) = 2 * ((2 ^ (2 * t) : Nat) : Int) := by omega
  rw [h2t1_cast] at hhd_eq
  by_cases hc_tr : c = true
  · rw [hc_tr] at hhd_eq ⊢; have hp : pm1 true = -1 := rfl; rw [hp] at hhd_eq; omega
  · have hc_fl : c = false := by cases c <;> simp at hc_tr ⊢
    rw [hc_fl] at hhd_eq ⊢; have hp : pm1 false = 1 := rfl; rw [hp] at hhd_eq; omega

/-! ### 5. Vazirani's XOR-Lemma on `Fin (2 ^ k)` & `4 ^ t` Horizontal Block Uniformity -/

theorem coneBlock_zero_lt {k : Nat} {v : Nat} (hv : v < 2 ^ (2 * 0 + k)) : v < 2 ^ k := by
  rwa [show 2 * 0 + k = k by omega] at hv

theorem coneBlock_succ_lt {k t : Nat} {v : Nat} (hv : v < 2 ^ (2 * (t + 1) + k)) : v < 2 ^ ((2 * t + k) + 2) := by
  rwa [show 2 * (t + 1) + k = (2 * t + k) + 2 by omega] at hv

def coneBlock (k : Nat) : (t : Nat) -> Fin (2 ^ (2 * t + k)) -> Fin (2 ^ k)
  | 0, u => ⟨u.val, coneBlock_zero_lt u.isLt⟩
  | t + 1, u => coneBlock k t (spatialStepWord (2 * t + k) ⟨u.val, coneBlock_succ_lt u.isLt⟩)

private theorem char_orthogonality : forall {k : Nat} (x w : Fin (2 ^ k)),
    sumPow2 (fun c : Fin (2 ^ k) => pm1 (bitDot c x ^^ bitDot c w)) =
      if x = w then ((2 ^ k : Nat) : Int) else 0
  | 0, x, w => by
    have hx : x = ⟨0, by decide⟩ := Fin.ext (by have := x.isLt; omega)
    have hw : w = ⟨0, by decide⟩ := Fin.ext (by have := w.isLt; omega)
    rw [hx, hw, ite_eq_left rfl]; rfl
  | m + 1, x, w => by
    let x' := edgeSrc x; let w' := edgeSrc w
    let bx := lastBit x; let bw := lastBit w
    have hx_eq : x = appendBit x' bx := (append_src_last x).symm
    have hw_eq : w = appendBit w' bw := (append_src_last w).symm
    conv => lhs; rw [hx_eq, hw_eq]
    dsimp only [sumPow2]
    have h0 : (fun c' : Fin (2 ^ m) => pm1 (bitDot (appendBit c' false) (appendBit x' bx) ^^ bitDot (appendBit c' false) (appendBit w' bw))) =
        (fun c' => pm1 (bitDot c' x' ^^ bitDot c' w')) := by
      funext c'; rw [bitDot_append, bitDot_append, Bool.false_and, Bool.false_and, Bool.false_xor, Bool.false_xor]
    have h1 : (fun c' : Fin (2 ^ m) => pm1 (bitDot (appendBit c' true) (appendBit x' bx) ^^ bitDot (appendBit c' true) (appendBit w' bw))) =
        (fun c' => pm1 (bx ^^ bw) * pm1 (bitDot c' x' ^^ bitDot c' w')) := by
      funext c'; rw [bitDot_append, bitDot_append, Bool.true_and, Bool.true_and]
      have hx4 : ((bx ^^ bitDot c' x') ^^ (bw ^^ bitDot c' w')) = ((bx ^^ bw) ^^ (bitDot c' x' ^^ bitDot c' w')) := by
        cases bx <;> cases bw <;> cases bitDot c' x' <;> cases bitDot c' w' <;> rfl
      rw [hx4, pm1_xor]
    rw [h0, h1, sumPow2_const_mul, char_orthogonality x' w']
    by_cases hxw : x = w
    · rw [ite_eq_left hxw]
      have hsub_eq : x' = w' ∧ bx = bw := appendBit_inj.mp (by rw [← hx_eq, ← hw_eq, hxw])
      have hpf : pm1 false = 1 := rfl
      rw [ite_eq_left hsub_eq.1, hsub_eq.2, Bool.xor_self, hpf, Nat.pow_succ]; omega
    · rw [ite_eq_right hxw]
      by_cases hx' : x' = w'
      · have hbne : bx ≠ bw := fun hbe => hxw (by rw [hx_eq, hw_eq, hx', hbe])
        have hbxw : (bx ^^ bw) = true := by cases h1_v : bx <;> cases h2_v : bw <;> simp [h1_v, h2_v] at hbne ⊢
        have hpt : pm1 true = -1 := rfl
        rw [ite_eq_left hx', hbxw, hpt]; omega
      · rw [ite_eq_right hx']; omega

private theorem sumPow2_comm : forall {a b : Nat} (F : Fin (2 ^ a) -> Fin (2 ^ b) -> Int),
    sumPow2 (fun x => sumPow2 (fun y => F x y)) = sumPow2 (fun y => sumPow2 (fun x => F x y))
  | 0, _, _ => rfl
  | m + 1, _, F => by
    dsimp only [sumPow2]
    rw [sumPow2_comm (fun x y => F (appendBit x false) y),
        sumPow2_comm (fun x y => F (appendBit x true) y), ← sumPow2_add]

private theorem sumPow2_prepend_split : forall {m : Nat} (g : Fin (2 ^ (m + 1)) -> Int),
    sumPow2 g = sumPow2 (fun w => g (prependBit false w)) + sumPow2 (fun w => g (prependBit true w))
  | 0, g => by
    change sumPow2 (fun w : Fin (2 ^ 0) => g (appendBit w false)) +
        sumPow2 (fun w : Fin (2 ^ 0) => g (appendBit w true)) =
      sumPow2 (fun w : Fin (2 ^ 0) => g (prependBit false w)) +
        sumPow2 (fun w : Fin (2 ^ 0) => g (prependBit true w))
    dsimp only [sumPow2]
    have hp0 : prependBit false (⟨0, by decide⟩ : Fin (2 ^ 0)) = appendBit (⟨0, by decide⟩ : Fin (2 ^ 0)) false := rfl
    have hp1 : prependBit true (⟨0, by decide⟩ : Fin (2 ^ 0)) = appendBit (⟨0, by decide⟩ : Fin (2 ^ 0)) true := rfl
    rw [hp0, hp1]
  | m + 1, g => by
    have lhs_sp : sumPow2 g = sumPow2 (fun w : Fin (2 ^ (m + 1)) => g (appendBit w false)) +
        sumPow2 (fun w : Fin (2 ^ (m + 1)) => g (appendBit w true)) := rfl
    have rhs0 : sumPow2 (fun w : Fin (2 ^ (m + 1)) => g (prependBit false w)) =
        sumPow2 (fun w : Fin (2 ^ m) => g (prependBit false (appendBit w false))) +
        sumPow2 (fun w : Fin (2 ^ m) => g (prependBit false (appendBit w true))) := rfl
    have rhs1 : sumPow2 (fun w : Fin (2 ^ (m + 1)) => g (prependBit true w)) =
        sumPow2 (fun w : Fin (2 ^ m) => g (prependBit true (appendBit w false))) +
        sumPow2 (fun w : Fin (2 ^ m) => g (prependBit true (appendBit w true))) := rfl
    rw [lhs_sp, rhs0, rhs1,
        sumPow2_prepend_split (fun w => g (appendBit w false)),
        sumPow2_prepend_split (fun w => g (appendBit w true))]
    have hc00 : (fun w : Fin (2 ^ m) => g (appendBit (prependBit false w) false)) = (fun w => g (prependBit false (appendBit w false))) := by
      funext w; rw [prepend_append_comm]
    have hc01 : (fun w : Fin (2 ^ m) => g (appendBit (prependBit true w) false)) = (fun w => g (prependBit true (appendBit w false))) := by
      funext w; rw [prepend_append_comm]
    have hc10 : (fun w : Fin (2 ^ m) => g (appendBit (prependBit false w) true)) = (fun w => g (prependBit false (appendBit w true))) := by
      funext w; rw [prepend_append_comm]
    have hc11 : (fun w : Fin (2 ^ m) => g (appendBit (prependBit true w) true)) = (fun w => g (prependBit true (appendBit w true))) := by
      funext w; rw [prepend_append_comm]
    rw [hc00, hc01, hc10, hc11]; omega

private theorem flipWest_cast {a b : Nat} (hab : a = b) (u : Fin (2 ^ (a + 1))) :
    (⟨(flipWest u).val, by rw [← hab]; exact (flipWest u).isLt⟩ : Fin (2 ^ (b + 1))) =
      flipWest (⟨u.val, by rw [← hab]; exact u.isLt⟩ : Fin (2 ^ (b + 1))) := by
  subst hab; rfl

private theorem edgeDst_cast {a b : Nat} (hab : a = b) (u : Fin (2 ^ (a + 1))) :
    (⟨(edgeDst u).val, by rw [← hab]; exact (edgeDst u).isLt⟩ : Fin (2 ^ b)) =
      edgeDst (⟨u.val, by rw [← hab]; exact u.isLt⟩ : Fin (2 ^ (b + 1))) := by
  subst hab; rfl

private theorem coneBlock_flipWest : forall (m t : Nat) (u : Fin (2 ^ (2 * t + (m + 1)))),
    coneBlock (m + 1) t (flipWest u) = flipWest (coneBlock (m + 1) t u)
  | m, 0, u => by
    dsimp only [coneBlock]
    exact flipWest_cast (by omega : 2 * 0 + m = m) u
  | m, t + 1, u => by
    dsimp only [coneBlock]
    have hcast := flipWest_cast (by omega : 2 * (t + 1) + m = (2 * t + (m + 1)) + 1) u
    rw [hcast]
    have hstep : spatialStepWord ((2 * t + m) + 1) (flipWest (⟨u.val, coneBlock_succ_lt u.isLt⟩ : Fin (2 ^ ((2 * t + (m + 1)) + 2)))) =
        flipWest (spatialStepWord ((2 * t + m) + 1) ⟨u.val, coneBlock_succ_lt u.isLt⟩) := by
      dsimp only [spatialStepWord, flipWest]
      rw [headBit_prepend, edgeDst_prepend, headBit_prepend, edgeDst_prepend, rule_not_left]
    have h_eq : spatialStepWord (2 * t + (m + 1)) (flipWest ⟨u.val, coneBlock_succ_lt u.isLt⟩) =
        flipWest (spatialStepWord (2 * t + (m + 1)) ⟨u.val, coneBlock_succ_lt u.isLt⟩) := hstep
    rw [h_eq, coneBlock_flipWest m t]

private theorem edgeDst_coneBlock : forall (m t : Nat) (u : Fin (2 ^ (2 * t + (m + 1)))),
    edgeDst (coneBlock (m + 1) t u) = coneBlock m t (edgeDst u)
  | m, 0, u => by
    dsimp only [coneBlock]
    exact (edgeDst_cast (by omega : 2 * 0 + m = m) u).symm
  | m, t + 1, u => by
    dsimp only [coneBlock]; rw [edgeDst_coneBlock m t]
    congr 1
    have hcast := edgeDst_cast (by omega : 2 * (t + 1) + m = (2 * t + m) + 2) u
    rw [hcast]; dsimp only [spatialStepWord]; rw [edgeDst_prepend]; rfl

private theorem coneBlock_char_zero : forall (k t : Nat) (c : Fin (2 ^ k)), 1 ≤ c.val ->
    sumPow2 (fun u : Fin (2 ^ (2 * t + k)) => pm1 (bitDot c (coneBlock k t u))) = 0
  | 0, _, c, hc => by have := c.isLt; omega
  | m + 1, t, c, hc => by
    cases hhc : headBit c
    · have hc_val : (edgeDst c).val = c.val := by
        conv => rhs; rw [← prepend_head_edgeDst c]
        rw [hhc]; dsimp only [prependBit]; simp
      have ih := coneBlock_char_zero m t (edgeDst c) (by omega)
      rw [sumPow2_prepend_split]
      have hdrop : forall (b : Bool) (w : Fin (2 ^ (2 * t + m))),
          bitDot c (coneBlock (m + 1) t (prependBit b w)) = bitDot (edgeDst c) (coneBlock m t w) := by
        intro b w
        conv => lhs; arg 1; rw [← prepend_head_edgeDst c]
        conv => lhs; arg 2; rw [← prepend_head_edgeDst (coneBlock (m + 1) t (prependBit b w))]
        rw [hhc, bitDot_prepend, Bool.false_and, Bool.false_xor, edgeDst_coneBlock, edgeDst_prepend]
      have hf0 : (fun w => pm1 (bitDot c (coneBlock (m + 1) t (prependBit false w)))) = (fun w => pm1 (bitDot (edgeDst c) (coneBlock m t w))) := by
        funext w; rw [hdrop false w]
      have hf1 : (fun w => pm1 (bitDot c (coneBlock (m + 1) t (prependBit true w)))) = (fun w => pm1 (bitDot (edgeDst c) (coneBlock m t w))) := by
        funext w; rw [hdrop true w]
      rw [hf0, hf1, ih]; rfl
    · let g : Fin (2 ^ (2 * t + (m + 1))) -> Int := fun u => pm1 (bitDot c (coneBlock (m + 1) t u))
      have hinv := sumPow2_flipWest g
      have hneg : (fun u => g (flipWest u)) = (fun u => (-1 : Int) * g u) := by
        funext u; dsimp only [g]; rw [coneBlock_flipWest]
        let y := coneBlock (m + 1) t u
        have hbd : bitDot c (flipWest y) = !(bitDot c y) := by
          conv => lhs; arg 1; rw [← prepend_head_edgeDst c]
          conv => rhs; arg 1; arg 1; rw [← prepend_head_edgeDst c]
          conv => rhs; arg 1; arg 2; rw [← prepend_head_edgeDst y]
          dsimp only [flipWest]; rw [hhc, bitDot_prepend, bitDot_prepend, Bool.true_and, Bool.true_and]
          cases headBit y <;> cases bitDot (edgeDst c) (edgeDst y) <;> rfl
        rw [hbd]; cases bitDot c y <;> rfl
      rw [hneg, sumPow2_const_mul (-1 : Int) g] at hinv; change sumPow2 g = 0; omega

/-- Vazirani's XOR-Lemma on `Fin (2 ^ k)` via Walsh character orthogonality and exact `4 ^ t`
preimage multiplicity for every `k`-cell horizontal Rule 30 lightcone block `coneBlock k t`. -/
theorem walsh_xor_lemma_and_horizontal_block_uniformity :
    (forall {N k : Nat} (G : Fin (2 ^ (N + k)) -> Fin (2 ^ k)),
      (forall c : Fin (2 ^ k), 1 ≤ c.val -> sumPow2 (fun u => pm1 (bitDot c (G u))) = 0) ->
      forall w : Fin (2 ^ k), countFin (fun u => decide (G u = w)) = 2 ^ N) ∧
    (forall (k t : Nat) (c : Fin (2 ^ k)), 1 ≤ c.val ->
      sumPow2 (fun u : Fin (2 ^ (2 * t + k)) => pm1 (bitDot c (coneBlock k t u))) = 0) ∧
    (forall (k t : Nat) (w : Fin (2 ^ k)),
      countFin (fun u : Fin (2 ^ (2 * t + k)) => decide (coneBlock k t u = w)) = 4 ^ t) := by
  have hxor : forall {N k : Nat} (G : Fin (2 ^ (N + k)) -> Fin (2 ^ k)),
      (forall c : Fin (2 ^ k), 1 ≤ c.val -> sumPow2 (fun u => pm1 (bitDot c (G u))) = 0) ->
      forall w : Fin (2 ^ k), countFin (fun u => decide (G u = w)) = 2 ^ N := by
    intro N k G hchar w
    have hind_sum : forall {M : Nat} (p : Fin (2 ^ M) -> Bool) (C : Int),
        sumPow2 (fun u => if p u then C else 0) = C * ((countFin p : Nat) : Int) := by
      intro M p C; induction M with
      | zero =>
        have ha0 : allFin (2 ^ 0) = [⟨0, by decide⟩] := rfl
        dsimp only [sumPow2, countFin]; rw [ha0]; dsimp only [List.filter]
        cases p ⟨0, by decide⟩ <;> simp
      | succ m ih =>
        dsimp only [sumPow2]; rw [countFin_appendBit_split,
          ih (fun v => p (appendBit v false)), ih (fun v => p (appendBit v true)), Int.natCast_add, Int.mul_add]
    have hlhs : ((2 ^ k : Nat) : Int) * ((countFin (fun u => decide (G u = w)) : Nat) : Int) =
        sumPow2 (fun u => sumPow2 (fun c : Fin (2 ^ k) => pm1 (bitDot c (G u) ^^ bitDot c w))) := by
      have h1 : (fun u : Fin (2 ^ (N + k)) => sumPow2 (fun c : Fin (2 ^ k) => pm1 (bitDot c (G u) ^^ bitDot c w))) =
          (fun u => if decide (G u = w) then ((2 ^ k : Nat) : Int) else 0) := by
        funext u; rw [char_orthogonality (G u) w]; by_cases heq : G u = w <;> simp [heq]
      rw [h1, hind_sum]
    rw [sumPow2_comm] at hlhs
    have hsplit_c : forall {M : Nat} (h : Fin (2 ^ M) -> Int),
        (forall c : Fin (2 ^ M), 1 ≤ c.val -> h c = 0) -> sumPow2 h = h ⟨0, Nat.two_pow_pos M⟩ := by
      intro M; induction M with
      | zero => intro h _; rfl
      | succ m ih =>
        intro h hzero; dsimp only [sumPow2]
        have h1_z : (fun v : Fin (2 ^ m) => h (appendBit v true)) = (fun _ => 0) := by
          funext v; exact hzero (appendBit v true) (by dsimp only [appendBit]; simp)
        rw [h1_z, sumPow2_zero, Int.add_zero]
        rw [ih (fun v => h (appendBit v false)) (fun v hv => hzero (appendBit v false) (by dsimp only [appendBit]; simp; omega))]
        congr 1
    have hrhs_fn : (fun c : Fin (2 ^ k) => sumPow2 (fun u => pm1 (bitDot c (G u) ^^ bitDot c w))) =
        (fun c => pm1 (bitDot c w) * sumPow2 (fun u => pm1 (bitDot c (G u)))) := by
      funext c; have heq : (fun u => pm1 (bitDot c (G u) ^^ bitDot c w)) = (fun u => pm1 (bitDot c w) * pm1 (bitDot c (G u))) := by
        funext u; rw [pm1_xor, Int.mul_comm]
      rw [heq, sumPow2_const_mul]
    rw [hrhs_fn, hsplit_c _ (fun c hc => by rw [hchar c hc, Int.mul_zero])] at hlhs
    rw [bitDot_zero, show (fun u : Fin (2 ^ (N + k)) => pm1 (bitDot ⟨0, Nat.two_pow_pos k⟩ (G u))) = (fun _ => (1 : Int)) by
      funext u; rw [bitDot_zero]; rfl] at hlhs
    have hpm0 : pm1 false = 1 := rfl
    have hpk : ((2 ^ (N + k) : Nat) : Int) = ((2 ^ k : Nat) : Int) * ((2 ^ N : Nat) : Int) := by
      rw [Nat.pow_add, Nat.mul_comm, Int.natCast_mul]
    rw [hpm0, sumPow2_const, Int.mul_one, Int.one_mul, hpk] at hlhs
    have hk_pos := Nat.two_pow_pos k
    have hinj_mul : ((countFin (fun u => decide (G u = w)) : Nat) : Int) = ((2 ^ N : Nat) : Int) :=
      Int.eq_of_mul_eq_mul_left (by omega : ((2 ^ k : Nat) : Int) ≠ 0) hlhs
    omega
  have h4t : forall r : Nat, 2 ^ (2 * r) = 4 ^ r := by
    intro r; induction r with
    | zero => rfl
    | succ u ih => rw [show 2 * (u + 1) = 2 * u + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ, ih, Nat.pow_succ]; omega
  refine ⟨hxor, coneBlock_char_zero, fun k t w => ?_⟩
  have h := hxor (coneBlock k t) (coneBlock_char_zero k t) w
  rwa [h4t t] at h

end Ruliology.CellularAutomata.Rule30WalshFourier
