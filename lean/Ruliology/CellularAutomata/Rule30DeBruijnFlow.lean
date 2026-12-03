module

public import Ruliology.CellularAutomata.Rule30CenterRuns

/-!
# De Bruijn Eulerian shift-balance, cut-set flows, remainder-free run spectra, and spatial preimages

This module establishes universal order-`k` de Bruijn Kirchhoff shift-balance and periodic
Eulerian circulations, cut-set flow conservation across arbitrary vertex subsets `S`,
arbitrary-order `K` run-tail discrepancy expansions, exact remainder-free run-exit formulas
for Rule 30's `center` column and `Problem2`, and Hedlund's `4`-to-`1` spatial `(k + 2)`-to-`k`
Rule 30 preimage bijection.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DeBruijnFlow
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
/-! ### 0. Finite Summations, `Fin (2 ^ k)` Word Algebra, & De Bruijn Edges -/

def sum1To : Nat -> (Nat -> Int) -> Int
  | 0, _ => 0
  | n + 1, g => sum1To n g + g (n + 1)

def sumList {α : Type} : List α -> (α -> Int) -> Int
  | [], _ => 0
  | x :: xs, g => g x + sumList xs g

def NoDup {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def allFin : (M : Nat) -> List (Fin M)
  | 0 => []
  | M + 1 => ⟨0, Nat.succ_pos M⟩ :: (allFin M).map (fun x => ⟨x.val + 1, by omega⟩)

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
      clear noDup_allFin; revert ih
      generalize allFin M = xs
      intro ih; induction xs with
      | nil => trivial
      | cons a as ihas =>
        rcases ih with ⟨hna, hnd⟩
        refine ⟨?_, ihas hnd⟩
        intro hm; rcases List.mem_map.mp hm with ⟨b, hb, heq⟩
        injection heq with hv; have hab : b = a := Fin.ext (by omega)
        exact hna (hab ▸ hb)

private theorem sumList_zero {α : Type} : forall xs : List α, sumList xs (fun _ => 0) = 0
  | [] => rfl
  | _ :: xs => by dsimp only [sumList]; rw [sumList_zero xs]; omega

private theorem sumList_add {α : Type} (f g : α -> Int) : forall xs : List α,
    sumList xs (fun x => f x + g x) = sumList xs f + sumList xs g
  | [] => rfl
  | x :: xs => by dsimp only [sumList]; rw [sumList_add f g xs]; omega

private theorem sumList_congr {α : Type} {xs : List α} {f g : α -> Int}
    (h : forall x, x ∈ xs -> f x = g x) : sumList xs f = sumList xs g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    dsimp only [sumList]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sumList_single {α : Type} [DecidableEq α] (v : Int) :
    forall {xs : List α} {a : α}, NoDup xs -> a ∈ xs ->
      sumList xs (fun x => if x = a then v else 0) = v
  | [], _, _, h => nomatch h
  | x :: xs, a, ⟨hnx, hnd⟩, hmem => by
    dsimp only [sumList]
    by_cases hxa : x = a
    · subst hxa; rw [ite_eq_left rfl]
      have hz : sumList xs (fun y => if y = x then v else 0) = sumList xs (fun _ => 0) := by
        apply sumList_congr; intro y hy; exact ite_eq_right (fun (heq : y = x) => hnx (heq ▸ hy))
      rw [hz, sumList_zero]; omega
    · rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd rfl hxa
      · rw [ite_eq_right hxa, sumList_single v hnd hm]; omega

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

def wordAt (f : Nat -> Bool) : (k : Nat) -> Nat -> Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, t => appendBit (wordAt f k t) (f (t + k))

def wordCount (f : Nat -> Bool) (k : Nat) : Nat -> Fin (2 ^ k) -> Int
  | 0, _ => 0
  | N + 1, w => wordCount f k N w + (if wordAt f k N = w then 1 else 0)

def outFlow (f : Nat -> Bool) (k N : Nat) (w : Fin (2 ^ k)) : Int :=
  wordCount f (k + 1) N (appendBit w false) + wordCount f (k + 1) N (appendBit w true)

def inFlow (f : Nat -> Bool) (k N : Nat) (w : Fin (2 ^ k)) : Int :=
  wordCount f (k + 1) N (prependBit false w) + wordCount f (k + 1) N (prependBit true w)

private theorem appendBit_inj {k : Nat} {w1 w2 : Fin (2 ^ k)} {b1 b2 : Bool} :
    appendBit w1 b1 = appendBit w2 b2 ↔ w1 = w2 ∧ b1 = b2 := by
  constructor
  · intro h; have hv : (appendBit w1 b1).val = (appendBit w2 b2).val := congrArg Fin.val h
    dsimp only [appendBit] at hv
    cases b1 <;> cases b2 <;> simp at hv
    · exact ⟨Fin.ext (by omega), rfl⟩
    · omega
    · omega
    · exact ⟨Fin.ext (by omega), rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem prependBit_inj {k : Nat} {b1 b2 : Bool} {w1 w2 : Fin (2 ^ k)} :
    prependBit b1 w1 = prependBit b2 w2 ↔ b1 = b2 ∧ w1 = w2 := by
  constructor
  · intro h; have hv : (prependBit b1 w1).val = (prependBit b2 w2).val := congrArg Fin.val h
    dsimp only [prependBit] at hv; have hw1 := w1.isLt; have hw2 := w2.isLt
    cases b1 <;> cases b2 <;> simp at hv
    · exact ⟨rfl, Fin.ext hv⟩
    · omega
    · omega
    · exact ⟨rfl, Fin.ext (by omega)⟩
  · rintro ⟨rfl, rfl⟩; rfl

private theorem wordAt_eq_prepend (f : Nat -> Bool) : forall (k t : Nat),
    wordAt f (k + 1) t = prependBit (f t) (wordAt f k (t + 1))
  | 0, t => by apply Fin.ext; dsimp only [wordAt, appendBit, prependBit]; cases f t <;> simp
  | k + 1, t => by
    have ih := wordAt_eq_prepend f k t
    have hv := congrArg Fin.val ih; dsimp only [prependBit] at hv
    change appendBit (wordAt f (k + 1) t) (f (t + (k + 1))) = prependBit (f t) (appendBit (wordAt f k (t + 1)) (f ((t + 1) + k)))
    apply Fin.ext; dsimp only [appendBit, prependBit]
    rw [hv, show t + (k + 1) = (t + 1) + k by omega, Nat.pow_succ]
    cases f t <;> cases f ((t + 1) + k) <;> simp <;> omega

private theorem edgeSrc_wordAt (f : Nat -> Bool) (k t : Nat) :
    edgeSrc (wordAt f (k + 1) t) = wordAt f k t := by
  apply Fin.ext; dsimp only [wordAt, appendBit, edgeSrc]
  cases f (t + k) <;> simp <;> omega

private theorem edgeDst_wordAt (f : Nat -> Bool) (k t : Nat) :
    edgeDst (wordAt f (k + 1) t) = wordAt f k (t + 1) := by
  rw [wordAt_eq_prepend]; apply Fin.ext; dsimp only [prependBit, edgeDst]
  have hw := (wordAt f k (t + 1)).isLt
  cases f t
  · simp [Nat.mod_eq_of_lt hw]
  · simp only [↓reduceIte]
    exact (div_mod_unique (n := 2 ^ k + (wordAt f k (t + 1)).val) (d := 2 ^ k) (q := 1) (r := (wordAt f k (t + 1)).val) hw (by omega)).1

/-! ### 1. Kirchhoff Shift-Balance & Periodic Eulerian Circulations -/

private theorem outFlow_eq_wordCount (f : Nat -> Bool) (k : Nat) (w : Fin (2 ^ k)) :
    forall N : Nat, outFlow f k N w = wordCount f k N w
  | 0 => rfl
  | N + 1 => by
    have ih := outFlow_eq_wordCount f k w N
    dsimp only [outFlow, wordCount] at ih ⊢
    rw [show wordAt f (k + 1) N = appendBit (wordAt f k N) (f (N + k)) from rfl]
    by_cases hw : wordAt f k N = w
    · rw [hw, ite_eq_left rfl]
      by_cases hbit : f (N + k) = true
      · rw [hbit]
        have hne : appendBit w true ≠ appendBit w false := fun heq => absurd (appendBit_inj.mp heq).2 (by decide)
        rw [ite_eq_right hne, ite_eq_left rfl]; omega
      · have hbf : f (N + k) = false := by cases hfn : f (N + k) <;> simp [hfn] at hbit ⊢
        rw [hbf]
        have hne : appendBit w false ≠ appendBit w true := fun heq => absurd (appendBit_inj.mp heq).2 (by decide)
        rw [ite_eq_left rfl, ite_eq_right hne]; omega
    · have h1 : appendBit (wordAt f k N) (f (N + k)) ≠ appendBit w false := fun heq => hw (appendBit_inj.mp heq).1
      have h2 : appendBit (wordAt f k N) (f (N + k)) ≠ appendBit w true := fun heq => hw (appendBit_inj.mp heq).1
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hw]; omega

private theorem inFlow_eq_shifted_wordCount (f : Nat -> Bool) (k : Nat) (w : Fin (2 ^ k)) :
    forall N : Nat, inFlow f k N w = wordCount (fun t => f (t + 1)) k N w
  | 0 => rfl
  | N + 1 => by
    have ih := inFlow_eq_shifted_wordCount f k w N
    have hshift_w : forall m t : Nat, wordAt (fun s => f (s + 1)) m t = wordAt f m (t + 1) := by
      intro m; induction m with
      | zero => intros; rfl
      | succ r ihr =>
        intro t; dsimp only [wordAt]; rw [ihr t, show t + r + 1 = (t + 1) + r by omega]
    dsimp only [inFlow, wordCount] at ih ⊢
    rw [wordAt_eq_prepend f k N, hshift_w k N]
    by_cases hw : wordAt f k (N + 1) = w
    · rw [hw, ite_eq_left rfl]
      cases hbit : f N
      · have h2 : prependBit false w ≠ prependBit true w := fun heq => absurd (prependBit_inj.mp heq).1 (by decide)
        rw [ite_eq_left rfl, ite_eq_right h2]; omega
      · have h1 : prependBit true w ≠ prependBit false w := fun heq => absurd (prependBit_inj.mp heq).1 (by decide)
        rw [ite_eq_right h1, ite_eq_left rfl]; omega
    · have h1 : prependBit (f N) (wordAt f k (N + 1)) ≠ prependBit false w := fun heq => hw (prependBit_inj.mp heq).2
      have h2 : prependBit (f N) (wordAt f k (N + 1)) ≠ prependBit true w := fun heq => hw (prependBit_inj.mp heq).2
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hw]; omega

private theorem shifted_wordCount_diff (f : Nat -> Bool) (k : Nat) (w : Fin (2 ^ k)) :
    forall N : Nat,
      wordCount (fun t => f (t + 1)) k N w - wordCount f k N w =
        (if wordAt f k N = w then 1 else 0) - (if wordAt f k 0 = w then 1 else 0)
  | 0 => by simp [wordCount]
  | N + 1 => by
    have ih := shifted_wordCount_diff f k w N
    have hshift_w : forall m t : Nat, wordAt (fun s => f (s + 1)) m t = wordAt f m (t + 1) := by
      intro m; induction m with
      | zero => intros; rfl
      | succ r ihr => intro t; dsimp only [wordAt]; rw [ihr t, show t + r + 1 = (t + 1) + r by omega]
    dsimp only [wordCount]; rw [hshift_w k N]; omega

private theorem sum_wordCount_eq_N (f : Nat -> Bool) (k : Nat) : forall N : Nat,
    sumList (allFin (2 ^ k)) (fun w => wordCount f k N w) = (N : Int)
  | 0 => sumList_zero _
  | N + 1 => by
    have ih := sum_wordCount_eq_N f k N
    have hstep : sumList (allFin (2 ^ k)) (fun w => wordCount f k (N + 1) w) =
        sumList (allFin (2 ^ k)) (fun w => wordCount f k N w) +
          sumList (allFin (2 ^ k)) (fun w => if w = wordAt f k N then 1 else 0) := by
      rw [← sumList_add]; apply sumList_congr; intro w _
      dsimp only [wordCount]; by_cases h : wordAt f k N = w
      · subst h; simp
      · have hne : w ≠ wordAt f k N := fun heq => h heq.symm
        rw [ite_eq_right h, ite_eq_right hne]
    rw [hstep, ih, sumList_single 1 (noDup_allFin _) (mem_allFin _ _)]; omega

/-- Universal order-`k` de Bruijn Kirchhoff shift-balance, total simplex partition of unity,
and exact zero-defect Eulerian circulation on periodic orbits (giving a `Problem1` criterion). -/
theorem debruijn_kirchhoff_and_periodic_eulerian :
    (forall (f : Nat -> Bool) (k N : Nat),
      sumList (allFin (2 ^ k)) (fun w => wordCount f k N w) = (N : Int)) ∧
    (forall (f : Nat -> Bool) (k N : Nat) (w : Fin (2 ^ k)),
      outFlow f k N w = wordCount f k N w ∧
      inFlow f k N w - outFlow f k N w =
        (if wordAt f k N = w then 1 else 0) - (if wordAt f k 0 = w then 1 else 0) ∧
      (inFlow f k N w - outFlow f k N w).natAbs ≤ 1) ∧
    (forall (f : Nat -> Bool) (T P k : Nat) (w : Fin (2 ^ k)),
      (forall t : Nat, T ≤ t -> f (t + P) = f t) ->
      inFlow (fun t => f (T + t)) k P w = outFlow (fun t => f (T + t)) k P w) ∧
    ((forall T P : Nat, 0 < P -> exists (k : Nat) (w : Fin (2 ^ k)),
        inFlow (fun t => center (T + t)) k P w ≠ outFlow (fun t => center (T + t)) k P w) ->
      Problem1) := by
  have hkirch : forall (f : Nat -> Bool) (k N : Nat) (w : Fin (2 ^ k)),
      inFlow f k N w - outFlow f k N w =
        (if wordAt f k N = w then 1 else 0) - (if wordAt f k 0 = w then 1 else 0) := by
    intro f k N w; rw [inFlow_eq_shifted_wordCount, outFlow_eq_wordCount, shifted_wordCount_diff]
  have hper : forall (f : Nat -> Bool) (T P k : Nat) (w : Fin (2 ^ k)),
      (forall t : Nat, T ≤ t -> f (t + P) = f t) ->
      inFlow (fun t => f (T + t)) k P w = outFlow (fun t => f (T + t)) k P w := by
    intro f T P k w hp
    have hw_eq : forall m : Nat, wordAt (fun t => f (T + t)) m P = wordAt (fun t => f (T + t)) m 0 := by
      intro m; induction m with
      | zero => rfl
      | succ r ihr =>
        dsimp only [wordAt]; rw [ihr, Nat.zero_add]
        have hbit : f (T + (P + r)) = f (T + r) := by
          rw [show T + (P + r) = (T + r) + P by omega]; exact hp (T + r) (by omega)
        rw [hbit]
    have hk := hkirch (fun t => f (T + t)) k P w
    rw [hw_eq k] at hk; omega
  refine ⟨sum_wordCount_eq_N, fun f k N w => ⟨outFlow_eq_wordCount f k w N, hkirch f k N w, ?_⟩, hper, ?_⟩
  · rw [hkirch f k N w]
    by_cases h1 : wordAt f k N = w <;> by_cases h0 : wordAt f k 0 = w <;> simp [h1, h0]
  · rintro hall ⟨T, P, hP, hp⟩
    obtain ⟨k, w, hne⟩ := hall T P hP
    exact hne (hper center T P k w hp)

/-! ### 2. Universal Cut-Set Flow Conservation & Chiral Singleton Cut Bounds -/

def cutEnterFlow (f : Nat -> Bool) (k N : Nat) (S : Fin (2 ^ k) -> Bool) : Int :=
  sumList (allFin (2 ^ (k + 1))) (fun e =>
    if (!S (edgeSrc e)) && S (edgeDst e) then wordCount f (k + 1) N e else 0)

def cutExitFlow (f : Nat -> Bool) (k N : Nat) (S : Fin (2 ^ k) -> Bool) : Int :=
  sumList (allFin (2 ^ (k + 1))) (fun e =>
    if S (edgeSrc e) && (!S (edgeDst e)) then wordCount f (k + 1) N e else 0)

def allZerosFin (k : Nat) : Fin (2 ^ k) := ⟨0, Nat.two_pow_pos k⟩

def allOnesFin : (k : Nat) -> Fin (2 ^ k)
  | 0 => ⟨0, by decide⟩
  | k + 1 => appendBit (allOnesFin k) true

private theorem allOnesFin_val : forall k : Nat, (allOnesFin k).val = 2 ^ k - 1
  | 0 => rfl
  | k + 1 => by
    dsimp only [allOnesFin, appendBit]; rw [allOnesFin_val k, Nat.pow_succ]
    have := Nat.two_pow_pos k; simp; omega

private theorem cut_flow_induction (f : Nat -> Bool) (k : Nat) (S : Fin (2 ^ k) -> Bool) :
    forall N : Nat,
      cutEnterFlow f k N S - cutExitFlow f k N S =
        (if S (wordAt f k N) then 1 else 0) - (if S (wordAt f k 0) then 1 else 0)
  | 0 => by
    have hz1 : cutEnterFlow f k 0 S = 0 := by
      dsimp only [cutEnterFlow, wordCount]
      have h : sumList (allFin (2 ^ (k + 1))) (fun e => if (!S (edgeSrc e)) && S (edgeDst e) then (0 : Int) else 0) =
          sumList (allFin (2 ^ (k + 1))) (fun _ => 0) :=
        sumList_congr (fun e _ => by cases (!S (edgeSrc e)) && S (edgeDst e) <;> rfl)
      rw [h, sumList_zero]
    have hz2 : cutExitFlow f k 0 S = 0 := by
      dsimp only [cutExitFlow, wordCount]
      have h : sumList (allFin (2 ^ (k + 1))) (fun e => if S (edgeSrc e) && (!S (edgeDst e)) then (0 : Int) else 0) =
          sumList (allFin (2 ^ (k + 1))) (fun _ => 0) :=
        sumList_congr (fun e _ => by cases S (edgeSrc e) && (!S (edgeDst e)) <;> rfl)
      rw [h, sumList_zero]
    rw [hz1, hz2]; omega
  | N + 1 => by
    have ih := cut_flow_induction f k S N
    let eN := wordAt f (k + 1) N
    have henter : cutEnterFlow f k (N + 1) S = cutEnterFlow f k N S +
        (if (!S (edgeSrc eN)) && S (edgeDst eN) then 1 else 0) := by
      dsimp only [cutEnterFlow]
      have hsplit : sumList (allFin (2 ^ (k + 1))) (fun e => if (!S (edgeSrc e)) && S (edgeDst e) then wordCount f (k + 1) (N + 1) e else 0) =
          sumList (allFin (2 ^ (k + 1))) (fun e => (if (!S (edgeSrc e)) && S (edgeDst e) then wordCount f (k + 1) N e else 0) +
            (if e = eN then (if (!S (edgeSrc eN)) && S (edgeDst eN) then 1 else 0) else 0)) := by
        apply sumList_congr; intro e _; dsimp only [wordCount]
        by_cases he : e = eN
        · rw [he, ite_eq_left rfl, ite_eq_left rfl]; cases (!S (edgeSrc eN)) && S (edgeDst eN) <;> simp
        · have hne : eN ≠ e := fun h => he h.symm
          rw [ite_eq_right hne, ite_eq_right he]; cases (!S (edgeSrc e)) && S (edgeDst e) <;> simp
      rw [hsplit, sumList_add, sumList_single _ (noDup_allFin _) (mem_allFin _ _)]
    have hexit : cutExitFlow f k (N + 1) S = cutExitFlow f k N S +
        (if S (edgeSrc eN) && (!S (edgeDst eN)) then 1 else 0) := by
      dsimp only [cutExitFlow]
      have hsplit : sumList (allFin (2 ^ (k + 1))) (fun e => if S (edgeSrc e) && (!S (edgeDst e)) then wordCount f (k + 1) (N + 1) e else 0) =
          sumList (allFin (2 ^ (k + 1))) (fun e => (if S (edgeSrc e) && (!S (edgeDst e)) then wordCount f (k + 1) N e else 0) +
            (if e = eN then (if S (edgeSrc eN) && (!S (edgeDst eN)) then 1 else 0) else 0)) := by
        apply sumList_congr; intro e _; dsimp only [wordCount]
        by_cases he : e = eN
        · rw [he, ite_eq_left rfl, ite_eq_left rfl]; cases S (edgeSrc eN) && (!S (edgeDst eN)) <;> simp
        · have hne : eN ≠ e := fun h => he h.symm
          rw [ite_eq_right hne, ite_eq_right he]; cases S (edgeSrc e) && (!S (edgeDst e)) <;> simp
      rw [hsplit, sumList_add, sumList_single _ (noDup_allFin _) (mem_allFin _ _)]
    rw [henter, hexit]; dsimp only [eN]; rw [edgeSrc_wordAt, edgeDst_wordAt]
    cases h1 : S (wordAt f k N) <;> cases h2 : S (wordAt f k (N + 1)) <;> simp [h1] at ih <;> simp <;> omega

/-- Universal cut-set circulation conservation across any vertex subset `S : Fin (2 ^ k) -> Bool`,
and exact chiral singleton run-boundary balance `|C(0 1^k) - C(1^k 0)| <= 1` and `|C(1 0^k) - C(0^k 1)| <= 1`. -/
theorem debruijn_universal_cut_flow_conservation :
    (forall (f : Nat -> Bool) (k N : Nat) (S : Fin (2 ^ k) -> Bool),
      cutEnterFlow f k N S - cutExitFlow f k N S =
        (if S (wordAt f k N) then 1 else 0) - (if S (wordAt f k 0) then 1 else 0) ∧
      (cutEnterFlow f k N S - cutExitFlow f k N S).natAbs ≤ 1) ∧
    (forall (f : Nat -> Bool) (k N : Nat), 1 ≤ k ->
      (wordCount f (k + 1) N (prependBit false (allOnesFin k)) -
        wordCount f (k + 1) N (appendBit (allOnesFin k) false)).natAbs ≤ 1 ∧
      (wordCount f (k + 1) N (prependBit true (allZerosFin k)) -
        wordCount f (k + 1) N (appendBit (allZerosFin k) true)).natAbs ≤ 1) := by
  refine ⟨fun f k N S => ⟨cut_flow_induction f k S N, ?_⟩, fun f k N _ => ⟨?_, ?_⟩⟩
  · rw [cut_flow_induction f k S N]
    cases S (wordAt f k N) <;> cases S (wordAt f k 0) <;> decide
  · have hbal := (debruijn_kirchhoff_and_periodic_eulerian.2.1 f k N (allOnesFin k)).2.2
    dsimp only [inFlow, outFlow] at hbal
    have hself : prependBit true (allOnesFin k) = appendBit (allOnesFin k) true := by
      apply Fin.ext; dsimp only [prependBit, appendBit]; rw [allOnesFin_val k]
      have := Nat.two_pow_pos k; simp; omega
    rw [hself] at hbal
    have heq : wordCount f (k + 1) N (prependBit false (allOnesFin k)) + wordCount f (k + 1) N (appendBit (allOnesFin k) true) -
        (wordCount f (k + 1) N (appendBit (allOnesFin k) false) + wordCount f (k + 1) N (appendBit (allOnesFin k) true)) =
        wordCount f (k + 1) N (prependBit false (allOnesFin k)) - wordCount f (k + 1) N (appendBit (allOnesFin k) false) := by omega
    rwa [heq] at hbal
  · have hbal := (debruijn_kirchhoff_and_periodic_eulerian.2.1 f k N (allZerosFin k)).2.2
    dsimp only [inFlow, outFlow] at hbal
    have hself : prependBit false (allZerosFin k) = appendBit (allZerosFin k) false := by
      apply Fin.ext; dsimp only [prependBit, appendBit, allZerosFin]; simp
    rw [hself] at hbal
    have heq : wordCount f (k + 1) N (appendBit (allZerosFin k) false) + wordCount f (k + 1) N (prependBit true (allZerosFin k)) -
        (wordCount f (k + 1) N (appendBit (allZerosFin k) false) + wordCount f (k + 1) N (appendBit (allZerosFin k) true)) =
        wordCount f (k + 1) N (prependBit true (allZerosFin k)) - wordCount f (k + 1) N (appendBit (allZerosFin k) true) := by omega
    rwa [heq] at hbal

/-! ### 3. Arbitrary-Order `K` Run-Tail Telescoping Discrepancy Identity -/

def onesCountInt (f : Nat -> Bool) : Nat -> Int
  | 0 => 0
  | N + 1 => onesCountInt f N + (if f N then 1 else 0)

def blackRunExit (f : Nat -> Bool) (m N : Nat) : Int :=
  wordCount f (m + 1) N (appendBit (allOnesFin m) false)

def whiteRunExit (f : Nat -> Bool) (m N : Nat) : Int :=
  wordCount f (m + 1) N (appendBit (allZerosFin m) true)

private theorem allZerosFin_succ (k : Nat) : allZerosFin (k + 1) = appendBit (allZerosFin k) false := by
  apply Fin.ext; dsimp only [allZerosFin, appendBit]; simp

private theorem wordCount_one_ones (f : Nat -> Bool) : forall N : Nat,
    wordCount f 1 N (allOnesFin 1) = onesCountInt f N
  | 0 => rfl
  | N + 1 => by
    have ih := wordCount_one_ones f N
    dsimp only [wordCount, onesCountInt]; rw [ih]
    have hbit : (wordAt f 1 N = allOnesFin 1) ↔ (f N = true) := by
      dsimp only [wordAt, allOnesFin]; rw [appendBit_inj]; simp [Nat.add_zero]
    by_cases hf : f N = true
    · rw [ite_eq_left (hbit.mpr hf), ite_eq_left hf]
    · rw [ite_eq_right (fun h => hf (hbit.mp h)), ite_eq_right hf]

private theorem wordCount_one_zeros (f : Nat -> Bool) : forall N : Nat,
    wordCount f 1 N (allZerosFin 1) = (N : Int) - onesCountInt f N
  | 0 => rfl
  | N + 1 => by
    have ih := wordCount_one_zeros f N
    dsimp only [wordCount, onesCountInt]
    have hbit : (wordAt f 1 N = allZerosFin 1) ↔ (f N = false) := by
      rw [allZerosFin_succ 0]; dsimp only [wordAt, allZerosFin]; rw [appendBit_inj]; simp [Nat.add_zero]
    by_cases hf : f N = false
    · have hnt : ¬ (f N = true) := by rw [hf]; decide
      rw [ite_eq_left (hbit.mpr hf), ite_eq_right hnt]; omega
    · have ht : f N = true := by cases hfn : f N <;> simp [hfn] at hf ⊢
      rw [ite_eq_right (fun h => hf (hbit.mp h)), ite_eq_left ht]; omega

private theorem black_run_tail_ind (f : Nat -> Bool) (N : Nat) : forall K : Nat,
    onesCountInt f N = sum1To K (fun m => blackRunExit f m N) + wordCount f (K + 1) N (allOnesFin (K + 1))
  | 0 => by dsimp only [sum1To]; rw [Int.zero_add, wordCount_one_ones]
  | K + 1 => by
    have ih := black_run_tail_ind f N K
    have hout := outFlow_eq_wordCount f (K + 1) (allOnesFin (K + 1)) N
    dsimp only [outFlow] at hout
    have hstep : wordCount f (K + 1) N (allOnesFin (K + 1)) =
        blackRunExit f (K + 1) N + wordCount f (K + 1 + 1) N (allOnesFin (K + 1 + 1)) := by
      rw [← hout]; rfl
    dsimp only [sum1To]; rw [ih, hstep]; omega

private theorem white_run_tail_ind (f : Nat -> Bool) (N : Nat) : forall K : Nat,
    (N : Int) - onesCountInt f N = sum1To K (fun m => whiteRunExit f m N) + wordCount f (K + 1) N (allZerosFin (K + 1))
  | 0 => by dsimp only [sum1To]; rw [Int.zero_add, wordCount_one_zeros]
  | K + 1 => by
    have ih := white_run_tail_ind f N K
    have hout := outFlow_eq_wordCount f (K + 1) (allZerosFin (K + 1)) N
    dsimp only [outFlow] at hout
    have hstep : wordCount f (K + 1) N (allZerosFin (K + 1)) =
        whiteRunExit f (K + 1) N + wordCount f (K + 1 + 1) N (allZerosFin (K + 1 + 1)) := by
      rw [← hout, allZerosFin_succ (K + 1)]; dsimp only [whiteRunExit]; omega
    dsimp only [sum1To]; rw [ih, hstep]; omega

private theorem sum1To_sub (f g : Nat -> Int) : forall K : Nat,
    sum1To K f - sum1To K g = sum1To K (fun m => f m - g m)
  | 0 => rfl
  | K + 1 => by dsimp only [sum1To]; rw [← sum1To_sub f g K]; omega

/-- Universal order-`K` run-tail expansions of `onesCountInt f N`, `(N : Int) - onesCountInt f N`,
and signed discrepancy `2 * onesCountInt f N - N` for any binary stream `f`. -/
theorem arbitrary_order_run_tail_discrepancy (f : Nat -> Bool) (K N : Nat) :
    onesCountInt f N = sum1To K (fun m => blackRunExit f m N) + wordCount f (K + 1) N (allOnesFin (K + 1)) ∧
    (N : Int) - onesCountInt f N = sum1To K (fun m => whiteRunExit f m N) + wordCount f (K + 1) N (allZerosFin (K + 1)) ∧
    2 * onesCountInt f N - (N : Int) =
      sum1To K (fun m => blackRunExit f m N - whiteRunExit f m N) +
        (wordCount f (K + 1) N (allOnesFin (K + 1)) - wordCount f (K + 1) N (allZerosFin (K + 1))) := by
  have hb := black_run_tail_ind f N K
  have hw := white_run_tail_ind f N K
  refine ⟨hb, hw, ?_⟩
  rw [← sum1To_sub]; omega

/-! ### 4. Remainder-Free Run Spectrum of `center` & Exact `Problem2` Equivalence -/

private theorem wordAt_eq_allOnes_iff (f : Nat -> Bool) : forall (k t : Nat),
    wordAt f k t = allOnesFin k ↔ (forall j : Nat, j < k -> f (t + j) = true)
  | 0, t => ⟨fun _ _ hj => by omega, fun _ => Fin.ext (by omega)⟩
  | k + 1, t => by
    dsimp only [wordAt, allOnesFin]; rw [appendBit_inj, wordAt_eq_allOnes_iff f k t]
    constructor
    · rintro ⟨hlow, htop⟩ j hj
      by_cases hjk : j < k
      · exact hlow j hjk
      · have hjeq : j = k := by omega
        rw [hjeq]; exact htop
    · intro hall; exact ⟨fun j hj => hall j (by omega), hall k (by omega)⟩

private theorem wordAt_eq_allZeros_iff (f : Nat -> Bool) : forall (k t : Nat),
    wordAt f k t = allZerosFin k ↔ (forall j : Nat, j < k -> f (t + j) = false)
  | 0, t => ⟨fun _ _ hj => by omega, fun _ => Fin.ext (by omega)⟩
  | k + 1, t => by
    rw [allZerosFin_succ k]; dsimp only [wordAt]; rw [appendBit_inj, wordAt_eq_allZeros_iff f k t]
    constructor
    · rintro ⟨hlow, htop⟩ j hj
      by_cases hjk : j < k
      · exact hlow j hjk
      · have hjeq : j = k := by omega
        rw [hjeq]; exact htop
    · intro hall; exact ⟨fun j hj => hall j (by omega), hall k (by omega)⟩

private theorem wordCount_eq_zero_of_none {f : Nat -> Bool} {k : Nat} {w : Fin (2 ^ k)} :
    forall {N : Nat}, (forall t, t < N -> wordAt f k t ≠ w) -> wordCount f k N w = 0
  | 0, _ => rfl
  | N + 1, hnone => by
    dsimp only [wordCount]
    rw [wordCount_eq_zero_of_none (fun t ht => hnone t (by omega)), ite_eq_right (hnone N (by omega))]; rfl

private theorem onesCountInt_center_eq_blackCount : forall N : Nat,
    onesCountInt center N = (blackCount N : Int)
  | 0 => rfl
  | N + 1 => by
    have ih := onesCountInt_center_eq_blackCount N
    have hbc : blackCount (N + 1) = blackCount N + (if center N then 1 else 0) := by
      simp only [blackCount, List.range_succ, List.filter_append, List.length_append, List.filter]
      cases center N <;> simp
    dsimp only [onesCountInt]; rw [ih, hbc]; cases center N <;> simp <;> omega

/-- Vanishing homogeneous tails `1^(N + 2)` and `0^(N + 2)` on `center`, exact remainder-free
run-exit identities for `blackCount N`, `N - blackCount N`, and `2 * blackCount N - N`,
and exact chiral run-spectrum characterization of `Problem2`. -/
theorem center_remainder_free_run_spectrum_and_problem2 :
    (forall N : Nat,
      wordCount center (N + 2) N (allOnesFin (N + 2)) = 0 ∧
      wordCount center (N + 2) N (allZerosFin (N + 2)) = 0) ∧
    (forall N : Nat,
      (blackCount N : Int) = sum1To (N + 1) (fun m => blackRunExit center m N) ∧
      (N : Int) - (blackCount N : Int) = sum1To (N + 1) (fun m => whiteRunExit center m N) ∧
      2 * (blackCount N : Int) - (N : Int) =
        sum1To (N + 1) (fun m => blackRunExit center m N - whiteRunExit center m N)) ∧
    (Problem2 ↔
      forall k : Nat, 0 < k -> exists M : Nat, forall N : Nat, M ≤ N ->
        k * (sum1To (N + 1) (fun m => blackRunExit center m N - whiteRunExit center m N)).natAbs ≤ N) := by
  have htails : forall N : Nat,
      wordCount center (N + 2) N (allOnesFin (N + 2)) = 0 ∧
      wordCount center (N + 2) N (allZerosFin (N + 2)) = 0 := by
    intro N; constructor
    · refine wordCount_eq_zero_of_none (fun t ht heq => ?_)
      have hall := (wordAt_eq_allOnes_iff center (N + 2) t).mp heq
      obtain ⟨tw, htw1, htw2, hcw⟩ := Rule30CenterRuns.exists_white (t + 1) (by omega)
      have hj : tw - t < N + 2 := by omega
      have htr := hall (tw - t) hj
      rw [show t + (tw - t) = tw by omega, hcw] at htr; nomatch htr
    · refine wordCount_eq_zero_of_none (fun t ht heq => ?_)
      have hall := (wordAt_eq_allZeros_iff center (N + 2) t).mp heq
      obtain ⟨tb, htb1, htb2, hcb⟩ := Rule30CenterRuns.exists_black' (t + 1) (by omega)
      have hj : tb - t < N + 2 := by omega
      have hfl := hall (tb - t) hj
      rw [show t + (tb - t) = tb by omega, hcb] at hfl; nomatch hfl
  have hspec : forall N : Nat,
      (blackCount N : Int) = sum1To (N + 1) (fun m => blackRunExit center m N) ∧
      (N : Int) - (blackCount N : Int) = sum1To (N + 1) (fun m => whiteRunExit center m N) ∧
      2 * (blackCount N : Int) - (N : Int) =
        sum1To (N + 1) (fun m => blackRunExit center m N - whiteRunExit center m N) := by
    intro N
    obtain ⟨t1, t0⟩ := htails N
    obtain ⟨hb, hw, hd⟩ := arbitrary_order_run_tail_discrepancy center (N + 1) N
    rw [onesCountInt_center_eq_blackCount N, t1, Int.add_zero] at hb
    rw [onesCountInt_center_eq_blackCount N, t0, Int.add_zero] at hw
    rw [onesCountInt_center_eq_blackCount N, t1, t0] at hd
    exact ⟨hb, hw, by omega⟩
  refine ⟨htails, hspec, ?_⟩
  dsimp only [Problem2]
  constructor <;> intro h k hk <;> obtain ⟨M, hM⟩ := h k hk <;> refine ⟨M, fun N hN => ?_⟩
  · rw [← (hspec N).2.2]; exact hM N hN
  · rw [(hspec N).2.2]; exact hM N hN

/-! ### 5. Spatial `(k + 2)`-to-`k` Rule 30 De Bruijn Preimage Bijection & `4`-to-`1` Uniformity -/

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

private theorem headBit_prepend {m : Nat} (b : Bool) (w : Fin (2 ^ m)) :
    headBit (prependBit b w) = b := by
  dsimp only [headBit, prependBit]; have hw := w.isLt; cases b <;> simp <;> omega

private theorem edgeDst_prepend {m : Nat} (b : Bool) (w : Fin (2 ^ m)) :
    edgeDst (prependBit b w) = w := by
  apply Fin.ext; dsimp only [edgeDst, prependBit]; have hw := w.isLt
  cases b
  · simp [Nat.mod_eq_of_lt hw]
  · simp only [↓reduceIte]
    exact (div_mod_unique (n := 2 ^ m + w.val) (d := 2 ^ m) (q := 1) (r := w.val) hw (by omega)).1

private theorem prepend_head_edgeDst_nat (m v : Nat) (hv : v < 2 ^ (m + 1)) :
    (if decide (2 ^ m ≤ v) = true then 2 ^ m else 0) + v % 2 ^ m = v := by
  rw [Nat.pow_succ] at hv
  have hm := Nat.mod_add_div v (2 ^ m)
  by_cases hb : 2 ^ m ≤ v
  · rw [decide_eq_true hb, ite_eq_left rfl]
    have hq1 : v / 2 ^ m = 1 := by
      rcases hq_eq : v / 2 ^ m with _ | _ | d
      · rw [hq_eq] at hm; have := Nat.mod_lt v (Nat.two_pow_pos m); omega
      · rfl
      · exfalso; rw [hq_eq] at hm
        have hmul := Nat.mul_le_mul_left (2 ^ m) (by omega : 2 ≤ d + 1 + 1); omega
    rw [hq1] at hm; omega
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact Nat.mod_eq_of_lt (by omega)

private theorem prepend_head_edgeDst {m : Nat} (u : Fin (2 ^ (m + 1))) :
    prependBit (headBit u) (edgeDst u) = u := by
  apply Fin.ext; dsimp only [prependBit, headBit, edgeDst]
  exact prepend_head_edgeDst_nat m u.val u.isLt

private theorem spatialStepWord_evol (x : Int -> Bool) : forall (k : Nat) (p : Int),
    spatialStepWord k (spatialWordAt x (k + 2) p) = spatialWordAt (Rule30Realization.evol x 1) k (p + 1)
  | 0, _ => rfl
  | k + 1, p => by
    have h1 : edgeDst (spatialWordAt x (k + 3) p) = spatialWordAt x (k + 2) (p + 1) := by
      dsimp only [spatialWordAt]; exact edgeDst_prepend _ _
    have h2 : edgeDst (spatialWordAt x (k + 2) (p + 1)) = spatialWordAt x (k + 1) (p + 1 + 1) := by
      dsimp only [spatialWordAt]; exact edgeDst_prepend _ _
    have hb0 : headBit (spatialWordAt x (k + 3) p) = x p := by
      dsimp only [spatialWordAt]; exact headBit_prepend _ _
    have hb1 : headBit (spatialWordAt x (k + 2) (p + 1)) = x (p + 1) := by
      dsimp only [spatialWordAt]; exact headBit_prepend _ _
    have hb2 : headBit (spatialWordAt x (k + 1) (p + 1 + 1)) = x (p + 1 + 1) := by
      dsimp only [spatialWordAt]; exact headBit_prepend _ _
    dsimp only [spatialStepWord]; rw [h1, h2, hb0, hb1, hb2, spatialStepWord_evol x k (p + 1)]
    dsimp only [spatialWordAt]; congr 1
    change rule (x p) (x (p + 1)) (x (p + 1 + 1)) = rule (x (p + 1 - 1)) (x (p + 1)) (x (p + 1 + 1))
    rw [show p + 1 - 1 = p by omega]

private theorem spatialPreimage_spec : forall (k : Nat) (w : Fin (2 ^ k)) (r : Fin (2 ^ 2)),
    spatialStepWord k (spatialPreimage k w r) = w ∧ rightBorder k (spatialPreimage k w r) = r
  | 0, w, r => ⟨Fin.ext (by have := w.isLt; omega), rfl⟩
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
  | 0, u, _, r, _, hr => hr
  | k + 1, u, w, r, hs, hr => by
    dsimp only [spatialStepWord] at hs; dsimp only [rightBorder] at hr
    have hdst : spatialStepWord k (edgeDst u) = edgeDst w := by
      rw [← hs, edgeDst_prepend]
    have hu1 : edgeDst u = spatialPreimage k (edgeDst w) r := spatialPreimage_unique k (edgeDst u) (edgeDst w) r hdst hr
    have hhd : rule (headBit u) (headBit (edgeDst u)) (headBit (edgeDst (edgeDst u))) = headBit w := by
      rw [← hs, headBit_prepend]
    have ha0 : headBit u = (headBit w ^^ (headBit (edgeDst u) || headBit (edgeDst (edgeDst u)))) := by
      rw [← hhd]; dsimp only [rule]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    conv => lhs; rw [← prepend_head_edgeDst u]
    dsimp only [spatialPreimage]; rw [ha0, hu1]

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
      · obtain ⟨nd', len'⟩ := filter_neq_exact_len hnd hm
        simp only [List.filter, decide_eq_false hxa, Bool.not_false, List.length]
        refine ⟨⟨fun hm' => hnx (mem_of_filter hm'), nd'⟩, by omega⟩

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

/-- Spatial `(k + 2)`-to-`k` Rule 30 de Bruijn evolution compatibility with `evol`,
right-border preimage bijection `spatialPreimage`, and exact `4`-to-`1` Hedlund preimage count
preserving uniform Bernoulli block distributions across all widths `k`. -/
theorem spatial_debruijn_four_to_one_and_bernoulli :
    (forall (x : Int -> Bool) (k : Nat) (p : Int),
      spatialStepWord k (spatialWordAt x (k + 2) p) = spatialWordAt (Rule30Realization.evol x 1) k (p + 1)) ∧
    (forall (k : Nat) (w : Fin (2 ^ k)) (r : Fin (2 ^ 2)),
      spatialStepWord k (spatialPreimage k w r) = w ∧
      rightBorder k (spatialPreimage k w r) = r ∧
      forall u : Fin (2 ^ (k + 2)), spatialStepWord k u = w -> rightBorder k u = r -> u = spatialPreimage k w r) ∧
    (forall (k : Nat) (w : Fin (2 ^ k)),
      ((allFin (2 ^ (k + 2))).filter (fun u => decide (spatialStepWord k u = w))).length = 4) := by
  refine ⟨spatialStepWord_evol, fun k w r => ⟨(spatialPreimage_spec k w r).1, (spatialPreimage_spec k w r).2, fun u hs hr => spatialPreimage_unique k u w r hs hr⟩, fun k w => ?_⟩
  let r0 : Fin (2 ^ 2) := ⟨0, by decide⟩
  let r1 : Fin (2 ^ 2) := ⟨1, by decide⟩
  let r2 : Fin (2 ^ 2) := ⟨2, by decide⟩
  let r3 : Fin (2 ^ 2) := ⟨3, by decide⟩
  let P4 := [spatialPreimage k w r0, spatialPreimage k w r1, spatialPreimage k w r2, spatialPreimage k w r3]
  have hne : forall a b : Fin (2 ^ 2), a ≠ b -> spatialPreimage k w a ≠ spatialPreimage k w b := by
    intro a b hab heq
    have hra := (spatialPreimage_spec k w a).2
    have hrb := (spatialPreimage_spec k w b).2
    rw [heq, hrb] at hra; exact hab hra.symm
  have hnd4 : NoDup P4 := by
    dsimp only [P4, NoDup]
    refine ⟨?_, ⟨?_, ⟨?_, ⟨(fun h => nomatch h), trivial⟩⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h)
      · exact hne r0 r1 (by decide) h
      · exact hne r0 r2 (by decide) h
      · exact hne r0 r3 (by decide) h
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h)
      · exact hne r1 r2 (by decide) h
      · exact hne r1 r3 (by decide) h
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact hne r2 r3 (by decide)
  let F := (allFin (2 ^ (k + 2))).filter (fun u => decide (spatialStepWord k u = w))
  have hndF : NoDup F := noDup_filter _ (noDup_allFin _)
  have hsub1 : forall u, u ∈ P4 -> u ∈ F := by
    intro u hu; dsimp only [P4] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;>
      exact List.mem_filter.mpr ⟨mem_allFin _ _, decide_eq_true (spatialPreimage_spec k w _).1⟩
  have hsub2 : forall u, u ∈ F -> u ∈ P4 := by
    intro u hu; have hs := of_decide_eq_true (List.mem_filter.mp hu).2
    have hr_val := (rightBorder k u).isLt
    have heq_u := spatialPreimage_unique k u w (rightBorder k u) hs rfl
    dsimp only [P4]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases hrv : (rightBorder k u).val with _ | _ | _ | _ | d
    · left; rw [heq_u]; congr 1; exact Fin.ext hrv
    · right; left; rw [heq_u]; congr 1; exact Fin.ext hrv
    · right; right; left; rw [heq_u]; congr 1; exact Fin.ext hrv
    · right; right; right; rw [heq_u]; congr 1; exact Fin.ext hrv
    · omega
  obtain ⟨_, l1⟩ := filter_not_mem_exact_len P4 F hnd4 hndF hsub1
  obtain ⟨_, l2⟩ := filter_not_mem_exact_len F P4 hndF hnd4 hsub2
  have hp4 : P4.length = 4 := rfl
  change F.length = 4; omega

end Ruliology.CellularAutomata.Rule30DeBruijnFlow
