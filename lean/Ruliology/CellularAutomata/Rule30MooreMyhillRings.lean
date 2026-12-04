module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Moore-Myhill pre-injectivity, closed-ring `4`-state monodromy, and Wiener-Khinchin bounds

This module proves global pre-injectivity and `4`-to-`1` finite-strip surjectivity of
Rule 30, proves Moore's (`1962`) half of the Garden of Eden theorem, that mutually erasable pairs force finite
Gardens of Eden for arbitrary radius-`r` cellular automata, proves the exact `4`-state
westward monodromy formula and universal `<= 3` preimage cap on closed Rule 30 rings,
exhibits explicit Gardens of Eden at every closed ring circumference `N >= 1`, and proves
closed-ring Wiener-Khinchin autocorrelation identities and bounds.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MooreMyhillRings
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
/-! ### 0. Finite Combinatorics, `Fin (2 ^ k)` Word Slicing, & `countFin` Bijections -/

def NoDup {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

def allFin : (M : Nat) -> List (Fin M)
  | 0 => []
  | M + 1 => ⟨0, Nat.succ_pos M⟩ :: (allFin M).map (fun x => ⟨x.val + 1, by omega⟩)

def countFin {M : Nat} (p : Fin M -> Bool) : Nat := ((allFin M).filter p).length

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

private theorem noDup_filter {α : Type} (p : α -> Bool) : forall {xs : List α}, NoDup xs -> NoDup (xs.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hnx, hnd⟩ => by
    dsimp only [List.filter]; cases p x
    · exact noDup_filter p hnd
    · exact ⟨fun hm => hnx (List.mem_filter.mp hm).1, noDup_filter p hnd⟩

private theorem noDup_map_inj {α β : Type} {f : α -> β} (hinj : forall a b, f a = f b -> a = b) :
    forall {xs : List α}, NoDup xs -> NoDup (xs.map f)
  | [], _ => trivial
  | x :: xs, ⟨hnx, hnd⟩ => by
    refine ⟨?_, noDup_map_inj hinj hnd⟩
    intro hm; rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
    exact hnx (hinj y x heq ▸ hy)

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

private theorem countFin_bij {A B : Nat} (p : Fin A -> Bool) (q : Fin B -> Bool)
    (fwd : Fin A -> Fin B) (hinj : forall x y, p x = true -> p y = true -> fwd x = fwd y -> x = y)
    (hmap : forall x, p x = true -> q (fwd x) = true)
    (hsurj : forall b, q b = true -> exists a, p a = true ∧ fwd a = b) :
    countFin p = countFin q := by
  let lp := (allFin A).filter p
  let lq := (allFin B).filter q
  have hnd_lp : NoDup lp := noDup_filter p (noDup_allFin A)
  have hnd_lq : NoDup lq := noDup_filter q (noDup_allFin B)
  have hnd_map : NoDup (lp.map fwd) := by
    have haux : forall xs : List (Fin A), NoDup xs -> (forall x, x ∈ xs -> p x = true) -> NoDup (xs.map fwd) := by
      intro xs; induction xs with
      | nil => intros; trivial
      | cons x rest ih =>
        intro ⟨hnx, hnd⟩ hall; refine ⟨?_, ih hnd (fun z hz => hall z (List.mem_cons_of_mem x hz))⟩
        intro hm; rcases List.mem_map.mp hm with ⟨y, hy, heq⟩
        exact hnx (hinj y x (hall y (List.mem_cons_of_mem x hy)) (hall x List.mem_cons_self) heq ▸ hy)
    exact haux lp hnd_lp (fun x hx => (List.mem_filter.mp hx).2)
  have heq := noDup_eq_len hnd_map hnd_lq (fun b => ⟨?_, ?_⟩)
  · dsimp only [countFin]; rw [← heq, List.length_map]
  · intro hb; rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
    exact List.mem_filter.mpr ⟨mem_allFin B _, hmap a (List.mem_filter.mp ha).2⟩
  · intro hb; obtain ⟨a, hpa, rfl⟩ := hsurj b (List.mem_filter.mp hb).2
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨mem_allFin A a, hpa⟩, rfl⟩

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

theorem prependBit_lt {k : Nat} (b : Bool) (w : Fin (2 ^ k)) : (if b then 2 ^ k else 0) + w.val < 2 ^ (k + 1) := by
  have hw := w.isLt; rw [Nat.pow_succ]; cases b <;> simp <;> omega

def prependBit {k : Nat} (b : Bool) (w : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨(if b then 2 ^ k else 0) + w.val, prependBit_lt b w⟩

theorem appendBit_lt {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : 2 * w.val + (if b then 1 else 0) < 2 ^ (k + 1) := by
  have hw := w.isLt; rw [Nat.pow_succ]; cases b <;> simp <;> omega

def appendBit {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : Fin (2 ^ (k + 1)) :=
  ⟨2 * w.val + (if b then 1 else 0), appendBit_lt w b⟩

theorem edgeSrc_lt {k : Nat} (v : Nat) (hv : v < 2 ^ (k + 1)) : v / 2 < 2 ^ k := by
  rw [Nat.pow_succ] at hv; omega

def edgeSrc {k : Nat} (e : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨e.val / 2, edgeSrc_lt e.val e.isLt⟩

def edgeDst {k : Nat} (e : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨e.val % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩

def headBit {k : Nat} (e : Fin (2 ^ (k + 1))) : Bool := decide (2 ^ k ≤ e.val)

def lastBit {k : Nat} (e : Fin (2 ^ (k + 1))) : Bool := decide (e.val % 2 = 1)

private theorem headBit_prepend {m : Nat} (b : Bool) (w : Fin (2 ^ m)) : headBit (prependBit b w) = b := by
  dsimp only [headBit, prependBit]; have hw := w.isLt; cases b <;> simp <;> omega

private theorem edgeDst_prepend {m : Nat} (b : Bool) (w : Fin (2 ^ m)) : edgeDst (prependBit b w) = w := by
  apply Fin.ext; dsimp only [edgeDst, prependBit]; have hw := w.isLt
  cases b
  · simp [Nat.mod_eq_of_lt hw]
  · simp only [↓reduceIte]
    exact (div_mod_unique (n := 2 ^ m + w.val) (d := 2 ^ m) (q := 1) (r := w.val) hw (by omega)).1

private theorem edgeSrc_append {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : edgeSrc (appendBit w b) = w := by
  apply Fin.ext; dsimp only [edgeSrc, appendBit]; cases b <;> simp <;> omega

private theorem lastBit_append {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : lastBit (appendBit w b) = b := by
  dsimp only [lastBit, appendBit]; cases b <;> simp <;> omega

private theorem prepend_append_comm {m : Nat} (a : Bool) (w : Fin (2 ^ m)) (d : Bool) :
    prependBit a (appendBit w d) = appendBit (prependBit a w) d := by
  apply Fin.ext; dsimp only [prependBit, appendBit]; rw [Nat.pow_succ]; cases a <;> cases d <;> simp <;> omega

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

private theorem append_src_last_nat (v : Nat) :
    2 * (v / 2) + (if decide (v % 2 = 1) = true then 1 else 0) = v := by
  by_cases h : v % 2 = 1 <;> simp [h] <;> omega

private theorem append_src_last {k : Nat} (u : Fin (2 ^ (k + 1))) : appendBit (edgeSrc u) (lastBit u) = u := by
  apply Fin.ext; dsimp only [appendBit, edgeSrc, lastBit]; exact append_src_last_nat u.val

/-! ### 1. Open-Lattice Pre-Injectivity & Exact `4`-to-`1` Open-Strip Surjectivity -/

def stepCfg (x : Int -> Bool) (i : Int) : Bool := rule (x (i - 1)) (x i) (x (i + 1))

def evolOp : Nat -> (Int -> Bool) -> (Int -> Bool)
  | 0, x => x
  | t + 1, x => evolOp t (stepCfg x)

def spatialStepWord : (L : Nat) -> Fin (2 ^ (L + 2)) -> Fin (2 ^ L)
  | 0, _ => ⟨0, by decide⟩
  | L + 1, u =>
    let u1 := edgeDst u
    let u2 := edgeDst u1
    prependBit (rule (headBit u) (headBit u1) (headBit u2)) (spatialStepWord L u1)

def westStripLift : (L : Nat) -> Fin (2 ^ L) -> Fin (2 ^ 2) -> Fin (2 ^ (L + 2))
  | 0, _, s => s
  | L + 1, z, s =>
    let u_tail := westStripLift L (edgeDst z) s
    let b_prev := headBit z ^^ (headBit u_tail || headBit (edgeDst u_tail))
    prependBit b_prev u_tail

def eastTwoBits : (L : Nat) -> Fin (2 ^ (L + 2)) -> Fin (2 ^ 2)
  | 0, u => u
  | L + 1, u => eastTwoBits L (edgeDst u)

private theorem stepCfg_preinjective_east {x y : Int -> Bool} {B : Int}
    (heast : forall i : Int, B < i -> x i = y i)
    (hstep : forall i : Int, stepCfg x i = stepCfg y i) : forall i : Int, x i = y i := by
  have hback : forall (d : Nat) (i : Int), B - (d : Int) < i -> x i = y i := by
    intro d; induction d with
    | zero => intro i hi; exact heast i (by omega)
    | succ u ih =>
      intro i hi
      by_cases hgt : B - (u : Int) < i
      · exact ih i hgt
      · have hieq : i = B - (u : Int) := by omega
        subst hieq
        have hs := hstep (B - (u : Int) + 1)
        dsimp only [stepCfg, rule] at hs
        have h1 : B - (u : Int) + 1 - 1 = B - (u : Int) := by omega
        rw [h1, ih (B - (u : Int) + 1) (by omega), ih (B - (u : Int) + 1 + 1) (by omega)] at hs
        have hxor_inj : forall a b c : Bool, (a ^^ c) = (b ^^ c) -> a = b := by
          intro a b c; cases a <;> cases b <;> cases c <;> decide
        exact hxor_inj _ _ _ hs
  intro i
  by_cases hi : B < i
  · exact heast i hi
  · let d := (B - i).toNat + 1
    exact hback d i (by dsimp only [d]; omega)

private theorem evolOp_preinjective_east : forall (t : Nat) {x y : Int -> Bool} (B : Int),
    (forall i : Int, B < i -> x i = y i) ->
    (forall i : Int, evolOp t x i = evolOp t y i) -> forall i : Int, x i = y i
  | 0, _, _, _, _, hev, i => hev i
  | t + 1, x, y, B, heast, hev, i => by
    have heast_step : forall j : Int, B + 1 < j -> stepCfg x j = stepCfg y j := by
      intro j hj; dsimp only [stepCfg]
      rw [heast (j - 1) (by omega), heast j (by omega), heast (j + 1) (by omega)]
    have hstep_eq : forall j : Int, stepCfg x j = stepCfg y j :=
      evolOp_preinjective_east t (B + 1) heast_step hev
    exact stepCfg_preinjective_east heast hstep_eq i

private theorem spatialStepWord_westStripLift : forall (L : Nat) (z : Fin (2 ^ L)) (s : Fin (2 ^ 2)),
    spatialStepWord L (westStripLift L z s) = z
  | 0, z, _ => Fin.ext (by have := z.isLt; omega)
  | L + 1, z, s => by
    dsimp only [westStripLift, spatialStepWord]
    rw [headBit_prepend, edgeDst_prepend, spatialStepWord_westStripLift L (edgeDst z) s]
    have hrule_inv : forall hz a b : Bool, rule (hz ^^ (a || b)) a b = hz := by
      intro hz a b; dsimp only [rule]; cases hz <;> cases (a || b) <;> rfl
    rw [hrule_inv, prepend_head_edgeDst]

private theorem eastTwoBits_westStripLift : forall (L : Nat) (z : Fin (2 ^ L)) (s : Fin (2 ^ 2)),
    eastTwoBits L (westStripLift L z s) = s
  | 0, _, _ => rfl
  | L + 1, z, s => by
    dsimp only [westStripLift, eastTwoBits]; rw [edgeDst_prepend, eastTwoBits_westStripLift L (edgeDst z) s]

private theorem westStripLift_eastTwoBits : forall (L : Nat) {u : Fin (2 ^ (L + 2))} {z : Fin (2 ^ L)},
    spatialStepWord L u = z -> westStripLift L z (eastTwoBits L u) = u
  | 0, _, _, _ => rfl
  | L + 1, u, z, h => by
    subst h
    dsimp only [spatialStepWord, westStripLift, eastTwoBits]
    rw [headBit_prepend, edgeDst_prepend, westStripLift_eastTwoBits L (u := edgeDst u) rfl]
    have hxor_inv : forall a b c : Bool, (rule a b c ^^ (b || c)) = a := by
      intro a b c; dsimp only [rule]; cases a <;> cases (b || c) <;> rfl
    rw [hxor_inv, prepend_head_edgeDst]

/-- Open-lattice pre-injectivity (zero mutually erasable patterns at all horizons `t`) and
exact `4`-to-`1` finite-strip surjectivity (`countFin ... = 4`, zero finite-strip Gardens of Eden) for Rule 30. -/
theorem open_lattice_preinjectivity_and_four_to_one_strips :
    (forall (t : Nat) (x y : Int -> Bool) (B : Int),
      (forall i : Int, B < i -> x i = y i) ->
      (forall i : Int, evolOp t x i = evolOp t y i) -> x = y) ∧
    (forall (L : Nat) (z : Fin (2 ^ L)),
      (forall s : Fin (2 ^ 2), spatialStepWord L (westStripLift L z s) = z ∧ eastTwoBits L (westStripLift L z s) = s) ∧
      countFin (fun u : Fin (2 ^ (L + 2)) => decide (spatialStepWord L u = z)) = 4) := by
  refine ⟨fun t x y B heast hev => funext (evolOp_preinjective_east t B heast hev), fun L z => ⟨fun s => ⟨spatialStepWord_westStripLift L z s, eastTwoBits_westStripLift L z s⟩, ?_⟩⟩
  have hbij := countFin_bij
    (fun _ : Fin (2 ^ 2) => true)
    (fun u : Fin (2 ^ (L + 2)) => decide (spatialStepWord L u = z))
    (westStripLift L z)
    (fun s1 s2 _ _ heq => by
      have h := congrArg (eastTwoBits L) heq
      rwa [eastTwoBits_westStripLift, eastTwoBits_westStripLift] at h)
    (fun s _ => decide_eq_true (spatialStepWord_westStripLift L z s))
    (fun u hu => ⟨eastTwoBits L u, rfl, westStripLift_eastTwoBits L (of_decide_eq_true hu)⟩)
  have h4 : countFin (fun _ : Fin (2 ^ 2) => true) = 4 := by decide
  rw [← hbij, h4]

/-! ### 2. Moore's Theorem (`1962`): Mutually Erasable Pairs Force Finite Gardens of Eden -/

def wordBit : {k : Nat} -> Fin (2 ^ k) -> Nat -> Bool
  | 0, _, _ => false
  | _ + 1, w, 0 => headBit w
  | _ + 1, w, j + 1 => wordBit (edgeDst w) j

def windowWord : (k : Nat) -> (Int -> Bool) -> Int -> Fin (2 ^ k)
  | 0, _, _ => ⟨0, by decide⟩
  | k + 1, x, p => prependBit (x p) (windowWord k x (p + 1))

def slidingBlock (r : Nat) (k : Fin (2 ^ (2 * r + 1)) -> Bool) (x : Int -> Bool) (i : Int) : Bool :=
  k (windowWord (2 * r + 1) x (i - (r : Int)))

def cfgOfWord (M : Nat) (u : Fin (2 ^ M)) (i : Int) : Bool :=
  if 0 ≤ i ∧ i < (M : Int) then wordBit u i.toNat else false

def blockMap (r : Nat) (k : Fin (2 ^ (2 * r + 1)) -> Bool) (L : Nat) (u : Fin (2 ^ (L + 2 * r))) : Fin (2 ^ L) :=
  windowWord L (slidingBlock r k (cfgOfWord (L + 2 * r) u)) (r : Int)

private theorem windowWord_congr : forall (k : Nat) {x y : Int -> Bool} (p : Int),
    (forall j : Int, p ≤ j -> j < p + (k : Int) -> x j = y j) -> windowWord k x p = windowWord k y p
  | 0, _, _, _, _ => rfl
  | k + 1, x, y, p, h => by
    dsimp only [windowWord]
    rw [h p (Int.le_refl p) (by omega), windowWord_congr k (p + 1) (fun j hj1 hj2 => h j (by omega) (by omega))]

private theorem wordBit_windowWord : forall (k : Nat) (x : Int -> Bool) (p : Int) (j : Nat),
    j < k -> wordBit (windowWord k x p) j = x (p + (j : Int))
  | 0, _, _, _, hj => by omega
  | k + 1, x, p, 0, _ => by dsimp only [windowWord, wordBit]; rw [headBit_prepend]; congr 1; omega
  | k + 1, x, p, j + 1, hj => by
    dsimp only [windowWord, wordBit]; rw [edgeDst_prepend, wordBit_windowWord k x (p + 1) j (by omega)]
    congr 1; omega

private theorem windowWord_wordBit : forall (k : Nat) (w : Fin (2 ^ k)) (a : Int) (f : Int -> Bool),
    (forall j : Nat, j < k -> f (a + (j : Int)) = wordBit w j) -> windowWord k f a = w
  | 0, w, _, _, _ => Fin.ext (by have := w.isLt; omega)
  | k + 1, w, a, f, h => by
    dsimp only [windowWord]
    have h0 := h 0 (by omega); rw [show a + ((0 : Nat) : Int) = a by omega] at h0; dsimp only [wordBit] at h0
    have hrest := windowWord_wordBit k (edgeDst w) (a + 1) f (fun j hj => by
      have hj1 := h (j + 1) (by omega); dsimp only [wordBit] at hj1
      rwa [show a + ((j + 1 : Nat) : Int) = (a + 1) + (j : Int) by omega] at hj1)
    rw [h0, hrest, prepend_head_edgeDst]

private theorem bernoulli_pow_gap (A : Nat) : forall m : Nat, A ^ m * (A + m) ≤ (A + 1) ^ m * A
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_pow_gap A m
    have hmul := Nat.mul_le_mul_right (A + 1) ih
    have hrhs : (A + 1) ^ m * A * (A + 1) = (A + 1) ^ (m + 1) * A := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm A (A + 1), ← Nat.mul_assoc]
    have hlhs : A ^ (m + 1) * (A + (m + 1)) ≤ A ^ m * (A + m) * (A + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]; refine Nat.mul_le_mul_left (A ^ m) ?_
      have e1 : A * (A + (m + 1)) = A * A + A * m + A := by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
      have e2 : (A + m) * (A + 1) = A * A + A + m * A + m := by rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one, ← Nat.add_assoc]
      have e3 : m * A = A * m := Nat.mul_comm m A
      rw [e1, e2, e3]; omega
    omega

private theorem wordBit_cast {a b : Nat} (hab : a = b) (u : Fin (2 ^ a)) (j : Nat) :
    wordBit (⟨u.val, by rw [← hab]; exact u.isLt⟩ : Fin (2 ^ b)) j = wordBit u j := by
  subst hab; rfl

private theorem cfgOfWord_cast {a b : Nat} (hab : a = b) (u : Fin (2 ^ a)) :
    cfgOfWord b (⟨u.val, by rw [← hab]; exact u.isLt⟩ : Fin (2 ^ b)) = cfgOfWord a u := by
  subst hab; rfl

private theorem cfgOfWord_windowWord {M K : Nat} (u : Fin (2 ^ M)) (a p : Int)
    (ha0 : 0 ≤ a) (haK : a + (K : Int) ≤ (M : Int)) (hp0 : 0 ≤ p) (hpK : p < (K : Int)) :
    cfgOfWord K (windowWord K (cfgOfWord M u) a) p = cfgOfWord M u (a + p) := by
  dsimp only [cfgOfWord]; rw [ite_eq_left ⟨hp0, hpK⟩, wordBit_windowWord K _ a p.toNat (by omega)]
  dsimp only [cfgOfWord]
  have hin1 : 0 ≤ a + (p.toNat : Int) ∧ a + (p.toNat : Int) < (M : Int) := ⟨by omega, by omega⟩
  have hin2 : 0 ≤ a + p ∧ a + p < (M : Int) := ⟨by omega, by omega⟩
  rw [ite_eq_left hin1, ite_eq_left hin2]; congr 1; omega

def concatWords {a b : Nat} (wa : Fin (2 ^ a)) (wb : Fin (2 ^ b)) : Fin (2 ^ (a + b)) :=
  windowWord (a + b) (fun i => if i < (a : Int) then cfgOfWord a wa i else cfgOfWord b wb (i - (a : Int))) 0

private theorem cfgOfWord_concat {a b : Nat} (wa : Fin (2 ^ a)) (wb : Fin (2 ^ b)) (i : Int)
    (hi0 : 0 ≤ i) (hi_lt : i < ((a + b : Nat) : Int)) :
    cfgOfWord (a + b) (concatWords wa wb) i =
      if i < (a : Int) then cfgOfWord a wa i else cfgOfWord b wb (i - (a : Int)) := by
  have hbit := wordBit_windowWord (a + b) (fun p => if p < (a : Int) then cfgOfWord a wa p else cfgOfWord b wb (p - (a : Int))) 0 i.toNat (by omega)
  change (if 0 ≤ i ∧ i < ((a + b : Nat) : Int) then wordBit (concatWords wa wb) i.toNat else false) = _
  rw [ite_eq_left ⟨hi0, hi_lt⟩]; dsimp only [concatWords]
  rw [hbit, show (0 : Int) + (i.toNat : Int) = i by omega]

/-- Moore's theorem (`1962`) for arbitrary radius-`r` cellular automata: if `slidingBlock r k`
admits a mutually erasable pair (`x ≠ y` agreeing outside `[0, W)` with identical global output),
then there exists a concrete strip width `L` and a finite Garden-of-Eden word `z : Fin (2 ^ L)`
with `countFin (fun u => decide (blockMap r k L u = z)) = 0`. -/
theorem myhill_mutually_erasable_implies_garden_of_eden
    (r W : Nat) (k : Fin (2 ^ (2 * r + 1)) -> Bool) (x y : Int -> Bool)
    (hW : 1 ≤ W)
    (hne : exists i0 : Int, 0 ≤ i0 ∧ i0 < (W : Int) ∧ x i0 ≠ y i0)
    (hout_eq : forall i : Int, (i < 0 ∨ (W : Int) ≤ i) -> x i = y i)
    (himg_eq : forall i : Int, slidingBlock r k x i = slidingBlock r k y i) :
    exists (L : Nat) (z : Fin (2 ^ L)),
      countFin (fun u : Fin (2 ^ (L + 2 * r)) => decide (blockMap r k L u = z)) = 0 := by
  let B := W + 4 * r
  have hB_pos : 1 ≤ B := by dsimp only [B]; omega
  let wx : Fin (2 ^ B) := windowWord B x (-2 * (r : Int))
  let wy : Fin (2 ^ B) := windowWord B y (-2 * (r : Int))
  have hwx_ne_wy : wx ≠ wy := by
    intro heq; obtain ⟨i0, hi0_ge, hi0_lt, hxy_ne⟩ := hne
    let j := (i0 + 2 * (r : Int)).toNat
    have hj_lt : j < B := by dsimp only [j, B]; omega
    have hbx := wordBit_windowWord B x (-2 * (r : Int)) j hj_lt
    have hby := wordBit_windowWord B y (-2 * (r : Int)) j hj_lt
    have hbit_eq : wordBit wx j = wordBit wy j := congrArg (fun w => wordBit w j) heq
    dsimp only [wx, wy] at hbit_eq
    rw [hbx, hby, show -2 * (r : Int) + (j : Int) = i0 by dsimp only [j]; omega] at hbit_eq
    exact hxy_ne hbit_eq
  let alts : List (Fin (2 ^ B)) := (allFin (2 ^ B)).filter (fun w => !decide (w = wy))
  have halts_len : alts.length = 2 ^ B - 1 := by
    have hlt := filter_neq_len_lt (mem_allFin (2 ^ B) wy)
    have hcov : forall w : Fin (2 ^ B), w ∈ wy :: alts := by
      intro w; by_cases hw : w = wy
      · subst hw; exact List.mem_cons_self
      · exact List.mem_cons_of_mem wy (List.mem_filter.mpr ⟨mem_allFin _ w, by simp [hw]⟩)
    have hle := noDup_subset_len_le (allFin (2 ^ B)) (wy :: alts) (noDup_allFin _) (fun w _ => hcov w)
    rw [allFin_length] at hlt hle; dsimp only [List.length, alts] at hle ⊢; omega
  let A := 2 ^ B - 1
  have hA_pos : 1 ≤ A := by
    have hp : 2 ≤ 2 ^ B := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hB_pos; simpa using this
    dsimp only [A]; omega
  let m := A * 2 ^ (2 * r) + 1
  have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  have hex_avoid : forall n : Nat, exists S : List (Fin (2 ^ (n * B))),
      S.length = A ^ n ∧
      forall u : Fin (2 ^ (n * B)), exists u' : Fin (2 ^ (n * B)), u' ∈ S ∧
        (forall i : Int, (0 ≤ i ∧ i < (2 * r : Int)) ∨ (((n * B : Nat) : Int) - (2 * r : Int) ≤ i ∧ i < ((n * B : Nat) : Int)) ->
          cfgOfWord (n * B) u' i = cfgOfWord (n * B) u i) ∧
        (forall i : Int, (r : Int) ≤ i -> i < ((n * B : Nat) : Int) - (r : Int) ->
          slidingBlock r k (cfgOfWord (n * B) u') i = slidingBlock r k (cfgOfWord (n * B) u) i) := by
    intro n; induction n with
    | zero =>
      refine ⟨[⟨0, Nat.two_pow_pos _⟩], by simp, fun u => ⟨⟨0, Nat.two_pow_pos _⟩, List.mem_cons_self, ?_, ?_⟩⟩
      · intro i _; rcases u with ⟨uv, huv⟩; have hu0 : uv = 0 := by rw [Nat.zero_mul] at huv; omega
        subst hu0; rfl
      · intro i hi1 hi2; simp at hi2; omega
    | succ v ih =>
      obtain ⟨Sv, hSv_len, hSv_rep⟩ := ih
      have hmul_eq : (v + 1) * B = B + v * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      let joinFn : Fin (2 ^ B) -> Fin (2 ^ (v * B)) -> Fin (2 ^ ((v + 1) * B)) := fun w rest =>
        ⟨(concatWords w rest).val, by rw [hmul_eq]; exact (concatWords w rest).isLt⟩
      let S1 := mapProd joinFn alts Sv
      refine ⟨S1, by dsimp only [S1]; rw [mapProd_length, halts_len, hSv_len, Nat.pow_succ, Nat.mul_comm], fun u => ?_⟩
      let u_head : Fin (2 ^ B) := windowWord B (cfgOfWord ((v + 1) * B) u) 0
      let u_tail : Fin (2 ^ (v * B)) := windowWord (v * B) (cfgOfWord ((v + 1) * B) u) (B : Int)
      obtain ⟨u_tail', htail_mem, htail_bdr, htail_sb⟩ := hSv_rep u_tail
      let u_head' : Fin (2 ^ B) := if u_head = wy then wx else u_head
      have hhead_mem : u_head' ∈ alts := by
        dsimp only [u_head', alts]; refine List.mem_filter.mpr ⟨mem_allFin _ _, ?_⟩
        by_cases he : u_head = wy <;> simp [he, hwx_ne_wy]
      let u' := joinFn u_head' u_tail'
      have hcfg_split : forall (wh : Fin (2 ^ B)) (wt : Fin (2 ^ (v * B))) (p : Int),
          cfgOfWord ((v + 1) * B) (joinFn wh wt) p =
            if 0 ≤ p ∧ p < (((v + 1) * B : Nat) : Int) then
              (if p < (B : Int) then cfgOfWord B wh p else cfgOfWord (v * B) wt (p - (B : Int)))
            else false := by
        intro wh wt p
        by_cases hp : 0 ≤ p ∧ p < (((v + 1) * B : Nat) : Int)
        · rw [ite_eq_left hp]
          have hp2 : 0 ≤ p ∧ p < ((B + v * B : Nat) : Int) := ⟨hp.1, by rw [← hmul_eq]; exact hp.2⟩
          have h_eq_c : cfgOfWord ((v + 1) * B) (joinFn wh wt) p = cfgOfWord (B + v * B) (concatWords wh wt) p := by
            dsimp only [cfgOfWord, joinFn]; rw [ite_eq_left hp, ite_eq_left hp2]
            exact wordBit_cast hmul_eq.symm (concatWords wh wt) p.toNat
          rw [h_eq_c, cfgOfWord_concat wh wt p hp2.1 hp2.2]
        · dsimp only [cfgOfWord]; rw [ite_eq_right hp, ite_eq_right hp]
      have hu_eq_join : u = joinFn u_head u_tail := by
        have hcw : windowWord ((v + 1) * B) (cfgOfWord ((v + 1) * B) u) 0 = u := by
          refine windowWord_wordBit ((v + 1) * B) u 0 (cfgOfWord ((v + 1) * B) u) (fun j hj => ?_)
          dsimp only [cfgOfWord]; rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1; omega
        have hcw2 : windowWord ((v + 1) * B) (cfgOfWord ((v + 1) * B) (joinFn u_head u_tail)) 0 = joinFn u_head u_tail := by
          refine windowWord_wordBit ((v + 1) * B) (joinFn u_head u_tail) 0 _ (fun j hj => ?_)
          dsimp only [cfgOfWord]; rw [ite_eq_left ⟨by omega, by omega⟩]; congr 1; omega
        have h_same_cfg : windowWord ((v + 1) * B) (cfgOfWord ((v + 1) * B) u) 0 =
            windowWord ((v + 1) * B) (cfgOfWord ((v + 1) * B) (joinFn u_head u_tail)) 0 := by
          refine windowWord_congr ((v + 1) * B) 0 (fun p hp0 hp1 => ?_)
          have hp_lt : p < (((v + 1) * B : Nat) : Int) := by omega
          rw [hcfg_split u_head u_tail p, ite_eq_left ⟨hp0, hp_lt⟩]
          by_cases hpB : p < (B : Int)
          · rw [ite_eq_left hpB]; dsimp only [u_head]
            rw [cfgOfWord_windowWord u 0 p (by omega) (by rw [hmul_eq]; omega) hp0 hpB, Int.zero_add]
          · rw [ite_eq_right hpB]; dsimp only [u_tail]
            rw [cfgOfWord_windowWord u (B : Int) (p - (B : Int)) (by omega) (by rw [hmul_eq]; omega) (by omega) (by rw [hmul_eq] at hp_lt; omega)]
            congr 1; omega

        rw [← hcw, ← hcw2, h_same_cfg]
      have hhead_bdr : forall p : Int, ((0 ≤ p ∧ p < (2 * r : Int)) ∨ ((B : Int) - (2 * r : Int) ≤ p ∧ p < (B : Int))) ->
          cfgOfWord B u_head' p = cfgOfWord B u_head p := by
        intro p hp_bdr; dsimp only [u_head']
        by_cases he : u_head = wy
        · rw [ite_eq_left he, he]; dsimp only [cfgOfWord, wx, wy]
          have hp_in : 0 ≤ p ∧ p < (B : Int) := by dsimp only [B] at hp_bdr ⊢; omega
          rw [ite_eq_left hp_in, ite_eq_left hp_in]
          rw [wordBit_windowWord B x (-2 * (r : Int)) p.toNat (by omega), wordBit_windowWord B y (-2 * (r : Int)) p.toNat (by omega)]
          exact hout_eq (-2 * (r : Int) + (p.toNat : Int)) (by dsimp only [B] at hp_bdr; omega)
        · rw [ite_eq_right he]
      let u_mid := joinFn u_head u_tail'
      have hmid_bdr : forall p : Int, (0 ≤ p ∧ p < (2 * r : Int)) ∨ ((((v + 1) * B : Nat) : Int) - (2 * r : Int) ≤ p ∧ p < (((v + 1) * B : Nat) : Int)) ->
          cfgOfWord ((v + 1) * B) u' p = cfgOfWord ((v + 1) * B) u p := by
        intro p hp_or; conv => rhs; rw [hu_eq_join]
        have hp_in : 0 ≤ p ∧ p < (((v + 1) * B : Nat) : Int) := by
          rcases hp_or with hl | hr
          · refine ⟨hl.1, ?_⟩; rw [hmul_eq]; dsimp only [B]; omega
          · refine ⟨?_, hr.2⟩; rw [hmul_eq] at hr; have : 2 * r ≤ B := by dsimp only [B]; omega
            omega
        rw [hcfg_split u_head' u_tail' p, hcfg_split u_head u_tail p, ite_eq_left hp_in, ite_eq_left hp_in]
        by_cases hpB : p < (B : Int)
        · rw [ite_eq_left hpB, ite_eq_left hpB]
          rcases hp_or with hleft | hright
          · exact hhead_bdr p (Or.inl hleft)
          · cases v with
            | zero => rw [show (0 + 1) * B = B by omega] at hright; exact hhead_bdr p (Or.inr ⟨hright.1, hpB⟩)
            | succ w =>
              exfalso; have h2B : 2 * B ≤ (w + 1 + 1) * B := Nat.mul_le_mul_right B (by omega)
              have hBr : 2 * r ≤ B := by dsimp only [B]; omega
              omega
        · rw [ite_eq_right hpB, ite_eq_right hpB]
          rcases hp_or with hleft | hright
          · exfalso; dsimp only [B] at hpB hleft; omega
          · exact htail_bdr (p - (B : Int)) (Or.inr ⟨by rw [hmul_eq] at hright; omega, by rw [hmul_eq] at hright; omega⟩)
      refine ⟨u', mem_mapProd joinFn hhead_mem htail_mem, hmid_bdr, fun i hi1 hi2 => ?_⟩
      have hstep1 : slidingBlock r k (cfgOfWord ((v + 1) * B) u') i = slidingBlock r k (cfgOfWord ((v + 1) * B) u_mid) i := by
        by_cases he : u_head = wy
        · by_cases hi_in : i < (B : Int) - (r : Int)
          · have h_ux : slidingBlock r k (cfgOfWord ((v + 1) * B) u') i = slidingBlock r k x (i - 2 * (r : Int)) := by
              dsimp only [slidingBlock]
              have hweq : windowWord (2 * r + 1) (cfgOfWord ((v + 1) * B) u') (i - (r : Int)) =
                  windowWord (2 * r + 1) x (i - 2 * (r : Int) - (r : Int)) := by
                refine windowWord_wordBit (2 * r + 1) _ (i - (r : Int)) _ (fun j hj => ?_)
                rw [wordBit_windowWord (2 * r + 1) x _ j hj]
                let p := i - (r : Int) + (j : Int)
                have hpB : p < (B : Int) := by dsimp only [p]; omega
                have hp_in : 0 ≤ p ∧ p < (((v + 1) * B : Nat) : Int) := ⟨by dsimp only [p]; omega, by rw [hmul_eq]; omega⟩
                change cfgOfWord ((v + 1) * B) u' p = _
                rw [hcfg_split u_head' u_tail' p, ite_eq_left hp_in, ite_eq_left hpB]
                dsimp only [u_head']; rw [ite_eq_left he]; dsimp only [cfgOfWord, wx]
                rw [ite_eq_left ⟨hp_in.1, hpB⟩, wordBit_windowWord B x (-2 * (r : Int)) p.toNat (by omega)]
                congr 1; dsimp only [p]; omega
              rw [hweq]
            have h_uy : slidingBlock r k (cfgOfWord ((v + 1) * B) u_mid) i = slidingBlock r k y (i - 2 * (r : Int)) := by
              dsimp only [slidingBlock]
              have hweq : windowWord (2 * r + 1) (cfgOfWord ((v + 1) * B) u_mid) (i - (r : Int)) =
                  windowWord (2 * r + 1) y (i - 2 * (r : Int) - (r : Int)) := by
                refine windowWord_wordBit (2 * r + 1) _ (i - (r : Int)) _ (fun j hj => ?_)
                rw [wordBit_windowWord (2 * r + 1) y _ j hj]
                let p := i - (r : Int) + (j : Int)
                have hpB : p < (B : Int) := by dsimp only [p]; omega
                have hp_in : 0 ≤ p ∧ p < (((v + 1) * B : Nat) : Int) := ⟨by dsimp only [p]; omega, by rw [hmul_eq]; omega⟩
                change cfgOfWord ((v + 1) * B) u_mid p = _
                rw [hcfg_split u_head u_tail' p, ite_eq_left hp_in, ite_eq_left hpB, he]
                dsimp only [cfgOfWord, wy]
                rw [ite_eq_left ⟨hp_in.1, hpB⟩, wordBit_windowWord B y (-2 * (r : Int)) p.toNat (by omega)]
                congr 1; dsimp only [p]; omega
              rw [hweq]
            rw [h_ux, h_uy, himg_eq]
          · dsimp only [slidingBlock]; congr 1
            refine windowWord_congr (2 * r + 1) (i - (r : Int)) (fun p hp1 hp2 => ?_)
            have hp_in : 0 ≤ p ∧ p < (((v + 1) * B : Nat) : Int) := ⟨by omega, by omega⟩
            rw [hcfg_split u_head' u_tail' p, hcfg_split u_head u_tail' p, ite_eq_left hp_in, ite_eq_left hp_in]
            by_cases hpB : p < (B : Int)
            · rw [ite_eq_left hpB, ite_eq_left hpB]; exact hhead_bdr p (Or.inr ⟨by omega, hpB⟩)
            · rw [ite_eq_right hpB, ite_eq_right hpB]
        · have hu_same : u' = u_mid := by dsimp only [u', u_mid, u_head']; rw [ite_eq_right he]
          rw [hu_same]
      have hstep2 : slidingBlock r k (cfgOfWord ((v + 1) * B) u_mid) i = slidingBlock r k (cfgOfWord ((v + 1) * B) u) i := by
        conv => rhs; rw [hu_eq_join]
        by_cases hi_tail : (B : Int) + (r : Int) ≤ i
        · have h_sh1 : slidingBlock r k (cfgOfWord ((v + 1) * B) u_mid) i = slidingBlock r k (cfgOfWord (v * B) u_tail') (i - (B : Int)) := by
            dsimp only [slidingBlock]; congr 1
            refine windowWord_wordBit (2 * r + 1) _ (i - (r : Int)) _ (fun j hj => ?_)
            rw [wordBit_windowWord (2 * r + 1) (cfgOfWord (v * B) u_tail') _ j hj]
            let p := i - (r : Int) + (j : Int)
            have hp_in : 0 ≤ p ∧ p < (((v + 1) * B : Nat) : Int) := ⟨by dsimp only [p]; omega, by dsimp only [p]; omega⟩
            have hnpB : ¬ (p < (B : Int)) := by dsimp only [p]; omega
            change cfgOfWord ((v + 1) * B) u_mid p = _
            rw [hcfg_split u_head u_tail' p, ite_eq_left hp_in, ite_eq_right hnpB]
            congr 1; dsimp only [p]; omega
          have h_sh2 : slidingBlock r k (cfgOfWord ((v + 1) * B) (joinFn u_head u_tail)) i = slidingBlock r k (cfgOfWord (v * B) u_tail) (i - (B : Int)) := by
            dsimp only [slidingBlock]; congr 1
            refine windowWord_wordBit (2 * r + 1) _ (i - (r : Int)) _ (fun j hj => ?_)
            rw [wordBit_windowWord (2 * r + 1) (cfgOfWord (v * B) u_tail) _ j hj]
            let p := i - (r : Int) + (j : Int)
            have hp_in : 0 ≤ p ∧ p < (((v + 1) * B : Nat) : Int) := ⟨by dsimp only [p]; omega, by dsimp only [p]; omega⟩
            have hnpB : ¬ (p < (B : Int)) := by dsimp only [p]; omega
            change cfgOfWord ((v + 1) * B) (joinFn u_head u_tail) p = _
            rw [hcfg_split u_head u_tail p, ite_eq_left hp_in, ite_eq_right hnpB]
            congr 1; dsimp only [p]; omega
          rw [h_sh1, h_sh2, htail_sb (i - (B : Int)) (by omega) (by rw [hmul_eq] at hi2; omega)]
        · dsimp only [slidingBlock]; congr 1
          refine windowWord_congr (2 * r + 1) (i - (r : Int)) (fun p hp1 hp2 => ?_)
          have hp_in : 0 ≤ p ∧ p < (((v + 1) * B : Nat) : Int) := ⟨by omega, by omega⟩
          rw [hcfg_split u_head u_tail' p, hcfg_split u_head u_tail p, ite_eq_left hp_in, ite_eq_left hp_in]
          by_cases hpB : p < (B : Int)
          · rw [ite_eq_left hpB, ite_eq_left hpB]
          · rw [ite_eq_right hpB, ite_eq_right hpB]
            have h4r : 4 * r ≤ v * B := by
              cases v with
              | zero => exfalso; rw [show (0 + 1) * B = B by omega] at hi2; omega
              | succ w =>
                have hB4 : 4 * r ≤ B := by dsimp only [B]; omega
                have h1B : 1 * B ≤ (w + 1) * B := Nat.mul_le_mul_right B (by omega)
                omega
            exact htail_bdr (p - (B : Int)) (Or.inl ⟨by omega, by omega⟩)
      rw [hstep1, hstep2]
  obtain ⟨Sm, hSm_len, hSm_rep⟩ := hex_avoid m
  have hmB_ge : 2 * r ≤ m * B := by
    have h1 : 1 * B ≤ m * B := Nat.mul_le_mul_right B hm_pos
    dsimp only [B] at h1 ⊢; omega
  let L := m * B - 2 * r
  have hL_eq : L + 2 * r = m * B := by omega
  let castIn : Fin (2 ^ (m * B)) -> Fin (2 ^ (L + 2 * r)) := fun u => ⟨u.val, by rw [hL_eq]; exact u.isLt⟩
  let imgList : List (Fin (2 ^ L)) := Sm.map (fun u => blockMap r k L (castIn u))
  have himg_lt : imgList.length < 2 ^ L := by
    dsimp only [imgList]; rw [List.length_map, hSm_len]
    let Am := A ^ m
    have hbern : Am * (A + m) ≤ (A + 1) ^ m * A := bernoulli_pow_gap A m
    have hA1 : A + 1 = 2 ^ B := by have hp := Nat.two_pow_pos B; dsimp only [A]; omega
    have hpow_mB : (A + 1) ^ m = 2 ^ L * 2 ^ (2 * r) := by
      rw [hA1, ← Nat.pow_mul, Nat.mul_comm B m, ← hL_eq, Nat.pow_add]
    rw [hpow_mB] at hbern
    have hAm_add : A + m = A * 2 ^ (2 * r) + (A + 1) := by dsimp only [m]; omega
    rw [hAm_add, Nat.mul_add] at hbern
    have hpos_term : 1 ≤ Am * (A + 1) := Nat.mul_pos (Nat.pow_pos hA_pos) (by omega)
    have hstrict : (Am * 2 ^ (2 * r)) * A < (2 ^ L * 2 ^ (2 * r)) * A := by
      have hl : (Am * 2 ^ (2 * r)) * A = Am * (A * 2 ^ (2 * r)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (2 * r)) A]
      omega
    have hlt2 : Am * 2 ^ (2 * r) < 2 ^ L * 2 ^ (2 * r) := by
      refine Classical.byContradiction fun hge => ?_
      have hm1 := Nat.mul_le_mul_right A (show 2 ^ L * 2 ^ (2 * r) ≤ Am * 2 ^ (2 * r) by omega)
      omega
    refine Classical.byContradiction fun hge2 => ?_
    have hm2 := Nat.mul_le_mul_right (2 ^ (2 * r)) (show 2 ^ L ≤ Am by dsimp only [Am]; omega)
    omega
  have hex_z : exists z : Fin (2 ^ L), z ∉ imgList := by
    refine Classical.byContradiction fun hall => ?_
    have hle := noDup_subset_len_le (allFin (2 ^ L)) imgList (noDup_allFin _) (fun z _ => Classical.byContradiction fun hnz => hall ⟨z, hnz⟩)
    rw [allFin_length] at hle; omega
  obtain ⟨z, hnz⟩ := hex_z
  refine ⟨L, z, ?_⟩
  dsimp only [countFin]
  cases hfl : (allFin (2 ^ (L + 2 * r))).filter (fun u => decide (blockMap r k L u = z)) with
  | nil => rfl
  | cons u0 _ =>
    exfalso
    have hm0 : u0 ∈ (allFin (2 ^ (L + 2 * r))).filter (fun u => decide (blockMap r k L u = z)) := by
      rw [hfl]; exact List.mem_cons_self
    have hu0_eq : blockMap r k L u0 = z := of_decide_eq_true (List.mem_filter.mp hm0).2
    let u0_mB : Fin (2 ^ (m * B)) := ⟨u0.val, by rw [← hL_eq]; exact u0.isLt⟩
    obtain ⟨u', hu'_mem, _, hu'_sb⟩ := hSm_rep u0_mB
    have hbm_eq : blockMap r k L (castIn u') = blockMap r k L u0 := by
      dsimp only [blockMap]
      refine windowWord_congr L (r : Int) (fun p hp1 hp2 => ?_)
      have hcfg_u0 : cfgOfWord (m * B) u0_mB = cfgOfWord (L + 2 * r) u0 := cfgOfWord_cast hL_eq u0
      have hcfg_u' : cfgOfWord (L + 2 * r) (castIn u') = cfgOfWord (m * B) u' := cfgOfWord_cast hL_eq.symm u'
      rw [← hcfg_u0, hcfg_u']; exact hu'_sb p hp1 (by omega)
    rw [← hu0_eq, ← hbm_eq] at hnz
    exact hnz (List.mem_map.mpr ⟨u', hu'_mem, rfl⟩)

/-! ### 3. Closed-Ring `4`-State Westward Monodromy & Universal `<= 3` Preimage Cap -/

def ringWrap (m : Nat) (x : Fin (2 ^ (m + 1))) : Fin (2 ^ (m + 3)) :=
  prependBit (lastBit x) (appendBit x (headBit x))

def stepRing (m : Nat) (x : Fin (2 ^ (m + 1))) : Fin (2 ^ (m + 1)) :=
  spatialStepWord (m + 1) (ringWrap m x)

def westTwoBits {m : Nat} (u : Fin (2 ^ (m + 3))) : Fin (2 ^ 2) :=
  prependBit (headBit u) (prependBit (headBit (edgeDst u)) (⟨0, by decide⟩ : Fin (2 ^ 0)))

def ringMonodromy (m : Nat) (z : Fin (2 ^ (m + 1))) (s : Fin (2 ^ 2)) : Fin (2 ^ 2) :=
  westTwoBits (westStripLift (m + 1) z s)

def monoStep (zb : Bool) (p : Fin (2 ^ 2)) : Fin (2 ^ 2) :=
  let b0 := headBit p
  let b1 := headBit (edgeDst p)
  prependBit (zb ^^ (b0 || b1)) (prependBit b0 (⟨0, by decide⟩ : Fin (2 ^ 0)))

private theorem westTwoBits_step (L : Nat) (z : Fin (2 ^ (L + 1))) (s : Fin (2 ^ 2)) :
    westTwoBits (m := L) (westStripLift (L + 1) z s) =
      monoStep (headBit z) (prependBit (headBit (westStripLift L (edgeDst z) s)) (prependBit (headBit (edgeDst (westStripLift L (edgeDst z) s))) (⟨0, by decide⟩ : Fin (2 ^ 0)))) := by
  dsimp only [westTwoBits, westStripLift, monoStep]
  simp only [headBit_prepend, edgeDst_prepend]

private theorem eastTwoBits_append2 : forall (k : Nat) (w : Fin (2 ^ k)) (b0 b1 : Bool),
    eastTwoBits k (appendBit (appendBit w b0) b1) = prependBit b0 (prependBit b1 (⟨0, by decide⟩ : Fin (2 ^ 0)))
  | 0, w, b0, b1 => by
    have hw0 : w = ⟨0, by decide⟩ := Fin.ext (by have := w.isLt; omega)
    rw [hw0]; cases b0 <;> cases b1 <;> decide
  | k + 1, w, b0, b1 => by
    have hw_eq : w = prependBit (headBit w) (edgeDst w) := (prepend_head_edgeDst w).symm
    conv => lhs; rw [hw_eq]
    rw [← prepend_append_comm, ← prepend_append_comm]
    dsimp only [eastTwoBits]; rw [edgeDst_prepend, eastTwoBits_append2 k (edgeDst w) b0 b1]

private theorem headBit_append {m : Nat} (x : Fin (2 ^ (m + 1))) (d : Bool) : headBit (appendBit x d) = headBit x := by
  have hx : x = prependBit (headBit x) (edgeDst x) := (prepend_head_edgeDst x).symm
  conv => lhs; rw [hx]
  rw [← prepend_append_comm, headBit_prepend]

private theorem ringWrap_twoBits (m : Nat) (x : Fin (2 ^ (m + 1))) :
    westTwoBits (ringWrap m x) = prependBit (lastBit x) (prependBit (headBit x) (⟨0, by decide⟩ : Fin (2 ^ 0))) ∧
    eastTwoBits (m + 1) (ringWrap m x) = prependBit (lastBit x) (prependBit (headBit x) (⟨0, by decide⟩ : Fin (2 ^ 0))) := by
  refine ⟨?_, ?_⟩
  · dsimp only [westTwoBits, ringWrap]; rw [headBit_prepend, edgeDst_prepend, headBit_append]
  · dsimp only [ringWrap]
    have heq : prependBit (lastBit x) (appendBit x (headBit x)) =
        appendBit (appendBit (prependBit (lastBit x) (edgeSrc x)) (lastBit x)) (headBit x) := by
      rw [← prepend_append_comm, ← prepend_append_comm, append_src_last]
    rw [heq, eastTwoBits_append2]

private theorem eq_ringWrap_of_twoBits_eq (m : Nat) (u : Fin (2 ^ (m + 3)))
    (hwe : westTwoBits u = eastTwoBits (m + 1) u) :
    ringWrap m (edgeSrc (edgeDst u)) = u := by
  let x := edgeSrc (edgeDst u)
  let b_first := headBit u
  let b_last := lastBit (edgeDst u)
  have hu_form : u = prependBit b_first (appendBit x b_last) := by
    dsimp only [b_first, x, b_last]; rw [append_src_last, prepend_head_edgeDst]
  have hw_u : westTwoBits u = prependBit b_first (prependBit (headBit x) (⟨0, by decide⟩ : Fin (2 ^ 0))) := by
    rw [hu_form]; dsimp only [westTwoBits]; rw [headBit_prepend, edgeDst_prepend, headBit_append]
  have he_u : eastTwoBits (m + 1) u = prependBit (lastBit x) (prependBit b_last (⟨0, by decide⟩ : Fin (2 ^ 0))) := by
    have hu2 : u = appendBit (appendBit (prependBit b_first (edgeSrc x)) (lastBit x)) b_last := by
      rw [hu_form]; conv => rhs; rw [← prepend_append_comm, ← prepend_append_comm, append_src_last]
    rw [hu2, eastTwoBits_append2]
  rw [hw_u, he_u] at hwe
  have hfst : b_first = lastBit x := by
    have h := congrArg headBit hwe; rwa [headBit_prepend, headBit_prepend] at h
  have hsnd : headBit x = b_last := by
    have h := congrArg (fun w => headBit (edgeDst w)) hwe
    rwa [edgeDst_prepend, headBit_prepend, edgeDst_prepend, headBit_prepend] at h
  change ringWrap m x = u
  dsimp only [ringWrap]; rw [hu_form, hfst, hsnd]

/-- On every closed ring of circumference `N = m + 1 >= 1`, the number of `stepRing m` preimages
of `z` equals the fixed-point count of `ringMonodromy m z : Fin (2 ^ 2) -> Fin (2 ^ 2)`, and is
universally at most `3` (strictly below the open-strip count `4`). -/
theorem closed_ring_monodromy_bijection_and_cap_three (m : Nat) (z : Fin (2 ^ (m + 1))) :
    countFin (fun x : Fin (2 ^ (m + 1)) => decide (stepRing m x = z)) =
      countFin (fun s : Fin (2 ^ 2) => decide (ringMonodromy m z s = s)) ∧
    countFin (fun x : Fin (2 ^ (m + 1)) => decide (stepRing m x = z)) ≤ 3 := by
  have hbij : countFin (fun x : Fin (2 ^ (m + 1)) => decide (stepRing m x = z)) =
      countFin (fun s : Fin (2 ^ 2) => decide (ringMonodromy m z s = s)) := by
    refine countFin_bij
      (fun x : Fin (2 ^ (m + 1)) => decide (stepRing m x = z))
      (fun s : Fin (2 ^ 2) => decide (ringMonodromy m z s = s))
      (fun x => eastTwoBits (m + 1) (ringWrap m x))
      (fun x1 x2 hx1 hx2 heq => ?_)
      (fun x hx => ?_)
      (fun s hs => ?_)
    · have hu1 := westStripLift_eastTwoBits (m + 1) (of_decide_eq_true hx1)
      have hu2 := westStripLift_eastTwoBits (m + 1) (of_decide_eq_true hx2)
      rw [heq] at hu1
      have hrw : ringWrap m x1 = ringWrap m x2 := hu1.symm.trans hu2
      have hd := congrArg (fun u => edgeSrc (edgeDst u)) hrw
      dsimp only [ringWrap] at hd; rwa [edgeDst_prepend, edgeSrc_append, edgeDst_prepend, edgeSrc_append] at hd
    · have hu := westStripLift_eastTwoBits (m + 1) (of_decide_eq_true hx)
      refine decide_eq_true ?_
      dsimp only [ringMonodromy]; rw [hu, (ringWrap_twoBits m x).1, (ringWrap_twoBits m x).2]
    · have hfix : ringMonodromy m z s = s := of_decide_eq_true hs
      let u := westStripLift (m + 1) z s
      have hwe : westTwoBits u = eastTwoBits (m + 1) u := by
        dsimp only [u]; rw [eastTwoBits_westStripLift]; exact hfix
      let x := edgeSrc (edgeDst u)
      have hrw : ringWrap m x = u := eq_ringWrap_of_twoBits_eq m u hwe
      refine ⟨x, decide_eq_true ?_, ?_⟩
      · dsimp only [stepRing]; rw [hrw, spatialStepWord_westStripLift]
      · rw [hrw]; exact eastTwoBits_westStripLift (m + 1) z s
  refine ⟨hbij, ?_⟩
  rw [hbij]
  have hex_unfixed : exists s0 : Fin (2 ^ 2), ringMonodromy m z s0 ≠ s0 := by
    cases hzb : headBit z
    · refine ⟨⟨1, by decide⟩, ?_⟩
      dsimp only [ringMonodromy]; rw [westTwoBits_step m z, hzb]
      let q : Fin (2 ^ 2) := prependBit (headBit (westStripLift m (edgeDst z) ⟨1, by decide⟩))
        (prependBit (headBit (edgeDst (westStripLift m (edgeDst z) ⟨1, by decide⟩))) (⟨0, by decide⟩ : Fin (2 ^ 0)))
      have hnot1 : forall p : Fin (2 ^ 2), monoStep false p ≠ ⟨1, by decide⟩ := by decide
      exact hnot1 q
    · refine ⟨⟨3, by decide⟩, ?_⟩
      dsimp only [ringMonodromy]; rw [westTwoBits_step m z, hzb]
      let q : Fin (2 ^ 2) := prependBit (headBit (westStripLift m (edgeDst z) ⟨3, by decide⟩))
        (prependBit (headBit (edgeDst (westStripLift m (edgeDst z) ⟨3, by decide⟩))) (⟨0, by decide⟩ : Fin (2 ^ 0)))
      have hnot3 : forall p : Fin (2 ^ 2), monoStep true p ≠ ⟨3, by decide⟩ := by decide
      exact hnot3 q
  obtain ⟨s0, hs0⟩ := hex_unfixed
  have hlt := filter_neq_len_lt (mem_allFin (2 ^ 2) s0)
  have hsub : countFin (fun s : Fin (2 ^ 2) => decide (ringMonodromy m z s = s)) ≤
      ((allFin (2 ^ 2)).filter (fun s => !decide (s = s0))).length :=
    noDup_subset_len_le _ _ (noDup_filter _ (noDup_allFin (2 ^ 2))) (fun s hs => by
      have hfs : ringMonodromy m z s = s := of_decide_eq_true (List.mem_filter.mp hs).2
      refine List.mem_filter.mpr ⟨mem_allFin (2 ^ 2) s, ?_⟩
      have hne : s ≠ s0 := fun heq => hs0 (heq ▸ hfs)
      simp [hne])
  rw [allFin_length (2 ^ 2)] at hlt; omega

/-! ### 4. Explicit Closed-Ring Gardens of Eden at Every Circumference `N = m + 1 >= 1` -/

def allOnes : (L : Nat) -> Fin (2 ^ L)
  | 0 => ⟨0, by decide⟩
  | L + 1 => prependBit true (allOnes L)

def explicitRingGoE (m : Nat) : Fin (2 ^ (m + 1)) :=
  if (m + 1) % 3 = 0 then prependBit false (allOnes m) else allOnes (m + 1)

def iterMono1 : Nat -> Fin (2 ^ 2) -> Fin (2 ^ 2)
  | 0, s => s
  | L + 1, s => monoStep true (iterMono1 L s)

private theorem twoBits_lift_allOnes : forall (L : Nat) (s : Fin (2 ^ 2)),
    prependBit (headBit (westStripLift L (allOnes L) s))
      (prependBit (headBit (edgeDst (westStripLift L (allOnes L) s))) (⟨0, by decide⟩ : Fin (2 ^ 0))) =
      iterMono1 L s
  | 0, s => by
    have h0 : forall p : Fin (2 ^ 2), prependBit (headBit (westStripLift 0 (allOnes 0) p))
        (prependBit (headBit (edgeDst (westStripLift 0 (allOnes 0) p))) (⟨0, by decide⟩ : Fin (2 ^ 0))) =
        iterMono1 0 p := by decide
    exact h0 s
  | L + 1, s => by
    have hw := westTwoBits_step L (allOnes (L + 1)) s
    dsimp only [westTwoBits] at hw
    rw [hw]; dsimp only [allOnes, iterMono1]
    rw [headBit_prepend, edgeDst_prepend, twoBits_lift_allOnes L s]

private theorem iterMono1_period3 : forall (n : Nat), 1 ≤ n -> forall s : Fin (2 ^ 2), iterMono1 (n + 3) s = iterMono1 n s
  | 0, h, _ => by omega
  | 1, _, s => by
    have h41 : forall p : Fin (2 ^ 2), iterMono1 4 p = iterMono1 1 p := by decide
    exact h41 s
  | k + 2, _, s => by
    change monoStep true (iterMono1 ((k + 1) + 3) s) = monoStep true (iterMono1 (k + 1) s)
    rw [iterMono1_period3 (k + 1) (by omega) s]

/-- Every closed Rule 30 ring of circumference `N = m + 1 >= 1` admits an explicit Garden-of-Eden
state `explicitRingGoE m` with `0` preimages (and hence is neither surjective nor injective). -/
theorem closed_ring_explicit_gardens_of_eden_all_widths (m : Nat) :
    countFin (fun x : Fin (2 ^ (m + 1)) => decide (stepRing m x = explicitRingGoE m)) = 0 ∧
    (forall x : Fin (2 ^ (m + 1)), stepRing m x ≠ explicitRingGoE m) ∧
    (exists x1 x2 : Fin (2 ^ (m + 1)), x1 ≠ x2 ∧ stepRing m x1 = stepRing m x2) := by
  have hno_fix : forall s : Fin (2 ^ 2), ringMonodromy m (explicitRingGoE m) s ≠ s := by
    intro s
    have hmod_red : forall n : Nat, 1 ≤ n -> iterMono1 n s = iterMono1 ((n - 1) % 3 + 1) s := by
      intro n; induction n using Nat.strongRecOn with
      | ind n ih =>
        intro hn1
        by_cases hle3 : n ≤ 3
        · have heq_n : (n - 1) % 3 + 1 = n := by omega
          rw [heq_n]
        · have hn_sub : n = (n - 3) + 3 := by omega
          conv => lhs; rw [hn_sub]
          rw [iterMono1_period3 (n - 3) (by omega) s, ih (n - 3) (by omega) (by omega)]
          have hmod3 : (n - 1) % 3 = (n - 3 - 1) % 3 := by
            have he : n - 1 = (n - 3 - 1) + 3 := by omega
            rw [he, Nat.add_mod_right]
          rw [hmod3]
    dsimp only [explicitRingGoE]
    by_cases hm3 : (m + 1) % 3 = 0
    · rw [ite_eq_left hm3]; dsimp only [ringMonodromy]
      rw [westTwoBits_step m (prependBit false (allOnes m)) s, headBit_prepend, edgeDst_prepend, twoBits_lift_allOnes m s]
      rw [hmod_red m (by omega), show (m - 1) % 3 + 1 = 2 by omega]
      have hchk : forall p : Fin (2 ^ 2), monoStep false (iterMono1 2 p) ≠ p := by decide
      exact hchk s
    · rw [ite_eq_right hm3]; dsimp only [ringMonodromy, westTwoBits]
      rw [twoBits_lift_allOnes (m + 1) s, hmod_red (m + 1) (by omega), Nat.add_sub_cancel]
      have hrem12 : m % 3 + 1 = 1 ∨ m % 3 + 1 = 2 := by omega
      rcases hrem12 with h1 | h2
      · rw [h1]
        have hchk1 : forall p : Fin (2 ^ 2), iterMono1 1 p ≠ p := by decide
        exact hchk1 s
      · rw [h2]
        have hchk2 : forall p : Fin (2 ^ 2), iterMono1 2 p ≠ p := by decide
        exact hchk2 s
  have hcnt0 : countFin (fun x : Fin (2 ^ (m + 1)) => decide (stepRing m x = explicitRingGoE m)) = 0 := by
    rw [(closed_ring_monodromy_bijection_and_cap_three m (explicitRingGoE m)).1]
    dsimp only [countFin]
    cases hfl : (allFin (2 ^ 2)).filter (fun s => decide (ringMonodromy m (explicitRingGoE m) s = s)) with
    | nil => rfl
    | cons s0 _ =>
      have hm0 : s0 ∈ (allFin (2 ^ 2)).filter (fun s => decide (ringMonodromy m (explicitRingGoE m) s = s)) := by rw [hfl]; exact List.mem_cons_self
      have hs0 := of_decide_eq_true (List.mem_filter.mp hm0).2
      exact absurd hs0 (hno_fix s0)
  have hall_ne : forall x : Fin (2 ^ (m + 1)), stepRing m x ≠ explicitRingGoE m := by
    intro x heq
    have hmem : x ∈ (allFin (2 ^ (m + 1))).filter (fun y => decide (stepRing m y = explicitRingGoE m)) :=
      List.mem_filter.mpr ⟨mem_allFin _ x, decide_eq_true heq⟩
    dsimp only [countFin] at hcnt0
    cases hfl : (allFin (2 ^ (m + 1))).filter (fun y => decide (stepRing m y = explicitRingGoE m)) with
    | nil => rw [hfl] at hmem; nomatch hmem
    | cons _ _ => rw [hfl] at hcnt0; nomatch hcnt0
  refine ⟨hcnt0, hall_ne, ?_⟩
  refine Classical.byContradiction fun h_inj_neg => ?_
  have hinj : forall a b : Fin (2 ^ (m + 1)), stepRing m a = stepRing m b -> a = b := fun a b hab =>
    Classical.byContradiction fun hne => h_inj_neg ⟨a, b, hne, hab⟩
  let imgs := (allFin (2 ^ (m + 1))).map (stepRing m)
  let rest := (allFin (2 ^ (m + 1))).filter (fun z => !decide (z = explicitRingGoE m))
  have hnd_imgs : NoDup imgs := noDup_map_inj hinj (noDup_allFin _)
  have hsub : forall z, z ∈ imgs -> z ∈ rest := by
    intro z hz; rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
    refine List.mem_filter.mpr ⟨mem_allFin _ _, ?_⟩
    simp [hall_ne x]
  have hle := noDup_subset_len_le imgs rest hnd_imgs hsub
  have hlt := filter_neq_len_lt (mem_allFin (2 ^ (m + 1)) (explicitRingGoE m))
  dsimp only [imgs] at hle; rw [List.length_map, allFin_length] at hle
  rw [allFin_length] at hlt; dsimp only [rest] at hle; omega

/-! ### 5. Closed-Ring Wiener-Khinchin Bias-Autocorrelation Identity & Bounds -/

def pm1 (b : Bool) : Int := if b then -1 else 1

def sumFinInt : {N : Nat} -> (Fin N -> Int) -> Int
  | 0, _ => 0
  | m + 1, g => g ⟨0, Nat.succ_pos m⟩ + sumFinInt (fun j : Fin m => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

def ringBias (N : Nat) (z : Fin N -> Bool) : Int := sumFinInt (fun i => pm1 (z i))

def ringAutocorr {N : Nat} (hN : 0 < N) (z : Fin N -> Bool) (h : Fin N) : Int :=
  sumFinInt (fun i => pm1 (z i) * pm1 (z ⟨(i.val + h.val) % N, Nat.mod_lt _ hN⟩))

def offDiagAutocorrSum {N : Nat} (hN : 0 < N) (z : Fin N -> Bool) : Int :=
  sumFinInt (fun h : Fin N => if h.val = 0 then 0 else ringAutocorr hN z h)

private theorem sumFinInt_add : forall {N : Nat} (f g : Fin N -> Int),
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by dsimp only [sumFinInt]; rw [sumFinInt_add]; omega

private theorem sumFinInt_const_mul : forall {N : Nat} (c : Int) (f : Fin N -> Int),
    sumFinInt (fun i => c * f i) = c * sumFinInt f
  | 0, _, _ => by dsimp only [sumFinInt]; omega
  | _ + 1, c, f => by dsimp only [sumFinInt]; rw [sumFinInt_const_mul, Int.mul_add]

private theorem sumFinInt_const : forall (N : Nat) (c : Int), sumFinInt (fun _ : Fin N => c) = (N : Int) * c
  | 0, _ => by dsimp only [sumFinInt]; omega
  | m + 1, c => by dsimp only [sumFinInt]; rw [sumFinInt_const m c, show ((m + 1 : Nat) : Int) = (m : Int) + 1 by omega, Int.add_mul, Int.one_mul]; omega

private theorem countFin_succ_cons : forall {m : Nat} (z : Fin (m + 1) -> Bool),
    countFin z = (if z ⟨0, Nat.succ_pos m⟩ then 1 else 0) + countFin (fun j : Fin m => z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
  intro m z; dsimp only [countFin, allFin, List.filter]; rw [List.filter_map]
  have hcomp : (z ∘ fun x : Fin m => (⟨x.val + 1, by omega⟩ : Fin (m + 1))) = (fun x : Fin m => z ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩) := rfl
  rw [hcomp]; cases z ⟨0, Nat.succ_pos m⟩ <;> simp [List.length_map] <;> omega

private theorem sumFinInt_pm1_eq_count : forall {N : Nat} (z : Fin N -> Bool),
    ringBias N z = (N : Int) - 2 * ((countFin z : Nat) : Int)
  | 0, _ => rfl
  | m + 1, z => by
    have ih := sumFinInt_pm1_eq_count (fun x : Fin m => z ⟨x.val + 1, Nat.succ_lt_succ x.isLt⟩)
    dsimp only [ringBias, sumFinInt]
    dsimp only [ringBias] at ih
    rw [ih, countFin_succ_cons z]
    cases z ⟨0, Nat.succ_pos m⟩ <;> simp only [pm1, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem sumFinInt_shift_mod : forall (N : Nat) (hN : 0 < N) (g : Fin N -> Int) (a : Nat),
    sumFinInt (fun h : Fin N => g ⟨(a + h.val) % N, Nat.mod_lt _ hN⟩) = sumFinInt g := by
  have hpeel_last : forall (K : Nat) (q : Fin (K + 1) -> Int),
      sumFinInt q = sumFinInt (fun j : Fin K => q ⟨j.val, by omega⟩) + q ⟨K, by omega⟩ := by
    intro K; induction K with
    | zero => intro q; dsimp only [sumFinInt]; omega
    | succ u ih =>
      intro q
      change q ⟨0, Nat.succ_pos (u + 1)⟩ + sumFinInt (fun j : Fin (u + 1) => q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
        (q ⟨0, Nat.succ_pos (u + 1)⟩ + sumFinInt (fun j : Fin u => q ⟨j.val + 1, by omega⟩)) + q ⟨u + 1, by omega⟩
      have h_sub : sumFinInt (fun j : Fin (u + 1) => q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
          sumFinInt (fun j : Fin u => q ⟨j.val + 1, by omega⟩) + q ⟨u + 1, by omega⟩ :=
        ih (fun j : Fin (u + 1) => q ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      omega
  have hstep1 : forall (M : Nat) (hM : 0 < M) (f : Fin M -> Int),
      sumFinInt (fun h : Fin M => f ⟨(h.val + 1) % M, Nat.mod_lt _ hM⟩) = sumFinInt f := by
    intro M hM f
    rcases M with _ | K
    · omega
    · rw [hpeel_last K (fun h : Fin (K + 1) => f ⟨(h.val + 1) % (K + 1), Nat.mod_lt _ hM⟩)]
      have hlast : (⟨(K + 1) % (K + 1), Nat.mod_lt _ hM⟩ : Fin (K + 1)) = ⟨0, Nat.succ_pos K⟩ := Fin.ext (Nat.mod_self (K + 1))
      have hinit : (fun j : Fin K => f ⟨(j.val + 1) % (K + 1), Nat.mod_lt _ hM⟩) = (fun j : Fin K => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := by
        funext j; congr 1; exact Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt))
      rw [hlast, hinit]; dsimp only [sumFinInt]; omega
  intro N hN g a; induction a with
  | zero =>
    have hid : (fun h : Fin N => g ⟨(0 + h.val) % N, Nat.mod_lt _ hN⟩) = g := by
      funext h; congr 1; exact Fin.ext (by rw [Nat.zero_add]; exact Nat.mod_eq_of_lt h.isLt)
    rw [hid]
  | succ u ih =>
    have h1 := hstep1 N hN (fun x : Fin N => g ⟨(u + x.val) % N, Nat.mod_lt _ hN⟩)
    have heq_fn : (fun h : Fin N => g ⟨(u + 1 + h.val) % N, Nat.mod_lt _ hN⟩) =
        (fun h : Fin N => g ⟨(u + ((h.val + 1) % N)) % N, Nat.mod_lt _ hN⟩) := by
      funext h; congr 1; apply Fin.ext; dsimp only
      by_cases htop : h.val + 1 = N
      · have hmod0 : (h.val + 1) % N = 0 := by rw [htop, Nat.mod_self]
        have hlhs : u + 1 + h.val = u + N := by omega
        rw [hmod0, Nat.add_zero, hlhs, Nat.add_mod_right]; simp
      · have hlt : h.val + 1 < N := by omega
        rw [Nat.mod_eq_of_lt hlt, show u + 1 + h.val = u + (h.val + 1) by omega]
    rw [heq_fn, h1, ih]

private theorem sumFinInt_comm : forall {A B : Nat} (F : Fin A -> Fin B -> Int),
    sumFinInt (fun i => sumFinInt (fun j => F i j)) = sumFinInt (fun j => sumFinInt (fun i => F i j))
  | 0, B, _ => by dsimp only [sumFinInt]; symm; exact (sumFinInt_const B 0).trans (Int.mul_zero (B : Int))
  | _ + 1, _, F => by dsimp only [sumFinInt]; rw [sumFinInt_comm, ← sumFinInt_add]

/-- Exact closed-ring Wiener-Khinchin autocorrelation identity and bounding laws:
`ringBias N z ^ 2 = N + offDiagAutocorrSum hN z`, Welch's `-N` lower bound (with equality
iff `2 * countFin z = N`), forced negative lag autocorrelation `<= -2` on every balanced
closed ring (`N >= 2`), and strict `1 - N` lower bound on odd rings (`N % 2 = 1`). -/
theorem closed_ring_wiener_khinchin_autocorrelation_bounds
    {N : Nat} (hN : 0 < N) (z : Fin N -> Bool) :
    ringBias N z * ringBias N z = (N : Int) + offDiagAutocorrSum hN z ∧
    (-(N : Int) ≤ offDiagAutocorrSum hN z ∧ (offDiagAutocorrSum hN z = -(N : Int) ↔ 2 * countFin z = N)) ∧
    (2 ≤ N -> 2 * countFin z = N -> exists h : Fin N, 1 ≤ h.val ∧ ringAutocorr hN z h ≤ -2) ∧
    (N % 2 = 1 -> 1 - (N : Int) ≤ offDiagAutocorrSum hN z) := by
  have hwk : ringBias N z * ringBias N z = (N : Int) + offDiagAutocorrSum hN z := by
    have htot : sumFinInt (ringAutocorr hN z) = ringBias N z * ringBias N z := by
      have h_unf : ringAutocorr hN z = (fun h : Fin N => sumFinInt (fun i : Fin N => pm1 (z i) * pm1 (z ⟨(i.val + h.val) % N, Nat.mod_lt _ hN⟩))) := rfl
      rw [h_unf, sumFinInt_comm]
      have hinner : (fun i : Fin N => sumFinInt (fun h : Fin N => pm1 (z i) * pm1 (z ⟨(i.val + h.val) % N, Nat.mod_lt _ hN⟩))) =
          (fun i : Fin N => pm1 (z i) * ringBias N z) := by
        funext i; rw [sumFinInt_const_mul, sumFinInt_shift_mod N hN (fun x => pm1 (z x)) i.val]; rfl
      rw [hinner]
      have hcomm_mul : (fun i : Fin N => pm1 (z i) * ringBias N z) = (fun i => ringBias N z * pm1 (z i)) := by
        funext i; rw [Int.mul_comm]
      rw [hcomm_mul, sumFinInt_const_mul, Int.mul_comm]; rfl
    have hsplit : forall (M : Nat) (hM : 0 < M) (f : Fin M -> Int),
        sumFinInt f = f ⟨0, hM⟩ + sumFinInt (fun h : Fin M => if h.val = 0 then 0 else f h) := by
      intro M hM f; rcases M with _ | K
      · omega
      · change f ⟨0, Nat.succ_pos K⟩ + sumFinInt (fun j : Fin K => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
          f ⟨0, Nat.succ_pos K⟩ + ((if (0 : Nat) = 0 then 0 else f ⟨0, Nat.succ_pos K⟩) +
            sumFinInt (fun j : Fin K => if j.val + 1 = 0 then 0 else f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
        rw [ite_eq_left rfl, Int.zero_add]
        refine congrArg (fun s => f ⟨0, Nat.succ_pos K⟩ + sumFinInt s) ?_
        funext j; rw [ite_eq_right (by omega)]
    have h0_eq : ringAutocorr hN z ⟨0, hN⟩ = (N : Int) := by
      unfold ringAutocorr
      have hsq : (fun i : Fin N => pm1 (z i) * pm1 (z ⟨(i.val + 0) % N, Nat.mod_lt _ hN⟩)) = (fun _ => (1 : Int)) := by
        funext i
        have hi_eq : (⟨(i.val + 0) % N, Nat.mod_lt _ hN⟩ : Fin N) = i := Fin.ext (by rw [Nat.add_zero]; exact Nat.mod_eq_of_lt i.isLt)
        rw [hi_eq]; cases z i <;> rfl
      rw [hsq, sumFinInt_const N 1, Int.mul_one]
    dsimp only [offDiagAutocorrSum]
    rw [← htot, hsplit N hN (ringAutocorr hN z), h0_eq]
  have hbias_cnt := sumFinInt_pm1_eq_count z
  have hsq_nonneg : forall x : Int, 0 ≤ x * x := fun x => by
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · have hnx : 0 ≤ -x := by omega
      have hm := Int.mul_nonneg hnx hnx
      rwa [Int.neg_mul_neg] at hm
  have hwelch : -(N : Int) ≤ offDiagAutocorrSum hN z := by
    have h0 := hsq_nonneg (ringBias N z); omega
  have heq_bal : offDiagAutocorrSum hN z = -(N : Int) ↔ 2 * countFin z = N := by
    constructor
    · intro hoff
      have hsq0 : ringBias N z * ringBias N z = 0 := by omega
      rcases Int.mul_eq_zero.mp hsq0 with hb0 | hb0 <;> omega
    · intro hbal
      have hb0 : ringBias N z = 0 := by omega
      rw [hb0] at hwk; omega
  refine ⟨hwk, ⟨hwelch, heq_bal⟩, fun hN2 hbal => ?_, fun hodd => ?_⟩
  · have hpar : forall h : Fin N, (ringAutocorr hN z h + (N : Int)) % 2 = 0 := by
      intro h; dsimp only [ringAutocorr]
      have hterm_odd : forall K : Nat, forall f : Fin K -> Bool, (sumFinInt (fun i => pm1 (f i)) + (K : Int)) % 2 = 0 := by
        intro K f; rw [show sumFinInt (fun i => pm1 (f i)) = ringBias K f from rfl, sumFinInt_pm1_eq_count]; omega
      have hprod_xor : (fun i : Fin N => pm1 (z i) * pm1 (z ⟨(i.val + h.val) % N, Nat.mod_lt _ hN⟩)) =
          (fun i : Fin N => pm1 (z i ^^ z ⟨(i.val + h.val) % N, Nat.mod_lt _ hN⟩)) := by
        funext i; cases z i <;> cases z ⟨(i.val + h.val) % N, Nat.mod_lt _ hN⟩ <;> rfl
      rw [hprod_xor]; exact hterm_odd N _
    have heven_N : (N : Int) % 2 = 0 := by omega
    refine Classical.byContradiction fun hnone => ?_
    have hall_nonneg : forall h : Fin N, 1 ≤ h.val -> 0 ≤ ringAutocorr hN z h := by
      intro h hh1
      have hp := hpar h
      by_cases hle2 : ringAutocorr hN z h ≤ -2
      · exact absurd ⟨h, hh1, hle2⟩ hnone
      · omega
    have hsum_nonneg : forall {K : Nat} (g : Fin K -> Int), (forall j : Fin K, 0 ≤ g j) -> 0 ≤ sumFinInt g := by
      intro K; induction K with
      | zero => intros; dsimp only [sumFinInt]; omega
      | succ u ih => intro g hg; dsimp only [sumFinInt]; have := hg ⟨0, Nat.succ_pos u⟩; have := ih (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (fun j => hg _); omega
    have hoff_nonneg : 0 ≤ offDiagAutocorrSum hN z := by
      dsimp only [offDiagAutocorrSum]
      refine hsum_nonneg _ (fun h => ?_)
      by_cases hh0 : h.val = 0
      · rw [ite_eq_left hh0]; omega
      · rw [ite_eq_right hh0]; exact hall_nonneg h (by omega)
    have hoff_eq := heq_bal.mpr hbal
    omega
  · have hne0 : ringBias N z ≠ 0 := by omega
    have hsq1 : 1 ≤ ringBias N z * ringBias N z := by
      by_cases hpos : 1 ≤ ringBias N z
      · exact Int.mul_le_mul hpos hpos (by omega) (by omega)
      · have hneg : 1 ≤ -(ringBias N z) := by omega
        have hm := Int.mul_le_mul hneg hneg (by omega) (by omega)
        rwa [Int.neg_mul_neg] at hm
    omega

end Ruliology.CellularAutomata.Rule30MooreMyhillRings
