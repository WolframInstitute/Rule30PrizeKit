module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Hypercube Poincare inequality, noise stability, and eastern OR-collapse for Rule 30 cones

This module proves the multi-coordinate Fourier-Influence identity and discrete
hypercube Poincare inequality, O'Donnell's exact integer Fourier noise-stability
theorem, the eastern OR-collapse and exact `2 ^ (t + 1)` penultimate/eastern
influence laws for `coneApex t`, exponential high-degree Walsh energy and strict
sub-dictator noise decay, and pointwise sensitivity bounds.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ConeNoiseStability
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
/-! ### 0. Dyadic Hypercube Algebra (`prependBit`, `appendBit`, `sumPow2`, & `countPow2`) -/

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

private theorem append_src_last {k : Nat} (u : Fin (2 ^ (k + 1))) : appendBit (edgeSrc u) (lastBit u) = u := by
  apply Fin.ext; dsimp only [appendBit, edgeSrc, lastBit]
  by_cases h : u.val % 2 = 1 <;> simp [h] <;> omega

private theorem headBit_append {m : Nat} (x : Fin (2 ^ (m + 1))) (d : Bool) : headBit (appendBit x d) = headBit x := by
  have hx : x = prependBit (headBit x) (edgeDst x) := (prepend_head_edgeDst x).symm
  conv => lhs; rw [hx]
  rw [← prepend_append_comm, headBit_prepend]

def sumPow2 : (L : Nat) -> (Fin (2 ^ L) -> Int) -> Int
  | 0, g => g ⟨0, by decide⟩
  | L + 1, g => sumPow2 L (fun u => g (prependBit false u)) + sumPow2 L (fun u => g (prependBit true u))

def countPow2 : (L : Nat) -> (Fin (2 ^ L) -> Bool) -> Nat
  | 0, p => if p ⟨0, by decide⟩ then 1 else 0
  | L + 1, p => countPow2 L (fun u => p (prependBit false u)) + countPow2 L (fun u => p (prependBit true u))

def sumCoords : (L : Nat) -> (Fin L -> Int) -> Int
  | 0, _ => 0
  | m + 1, g => g ⟨0, Nat.succ_pos m⟩ + sumCoords m (fun j : Fin m => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

def sumCoordsNat : (L : Nat) -> (Fin L -> Nat) -> Nat
  | 0, _ => 0
  | m + 1, g => g ⟨0, Nat.succ_pos m⟩ + sumCoordsNat m (fun j : Fin m => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

private theorem sumPow2_add : forall (L : Nat) (f g : Fin (2 ^ L) -> Int),
    sumPow2 L (fun u => f u + g u) = sumPow2 L f + sumPow2 L g
  | 0, _, _ => rfl
  | L + 1, f, g => by dsimp only [sumPow2]; rw [sumPow2_add L, sumPow2_add L]; omega

private theorem sumPow2_sub : forall (L : Nat) (f g : Fin (2 ^ L) -> Int),
    sumPow2 L (fun u => f u - g u) = sumPow2 L f - sumPow2 L g
  | 0, _, _ => rfl
  | L + 1, f, g => by dsimp only [sumPow2]; rw [sumPow2_sub L, sumPow2_sub L]; omega

private theorem sumPow2_const_mul : forall (L : Nat) (c : Int) (f : Fin (2 ^ L) -> Int),
    sumPow2 L (fun u => c * f u) = c * sumPow2 L f
  | 0, _, _ => rfl
  | L + 1, c, f => by dsimp only [sumPow2]; rw [sumPow2_const_mul L, sumPow2_const_mul L, Int.mul_add]

private theorem sumPow2_const : forall (L : Nat) (c : Int), sumPow2 L (fun _ => c) = (2 ^ L : Nat) * c
  | 0, c => by dsimp only [sumPow2]; simp
  | L + 1, c => by
    dsimp only [sumPow2]; rw [sumPow2_const L c, Nat.pow_succ]
    rw [show (((2 ^ L * 2 : Nat) : Int)) = ((2 ^ L : Nat) : Int) + ((2 ^ L : Nat) : Int) by omega, Int.add_mul]

private theorem sumPow2_le : forall (L : Nat) {f g : Fin (2 ^ L) -> Int},
    (forall u : Fin (2 ^ L), f u ≤ g u) -> sumPow2 L f ≤ sumPow2 L g
  | 0, _, _, h => h ⟨0, by decide⟩
  | L + 1, _, _, h => by
    dsimp only [sumPow2]
    have h0 := sumPow2_le L (fun u => h (prependBit false u))
    have h1 := sumPow2_le L (fun u => h (prependBit true u))
    omega

private theorem sumPow2_eq_zero_iff_nonneg : forall (L : Nat) {f : Fin (2 ^ L) -> Int},
    (forall u : Fin (2 ^ L), 0 ≤ f u) -> (sumPow2 L f = 0 ↔ forall u : Fin (2 ^ L), f u = 0)
  | 0, f, _ => ⟨fun h u => by have hu : u = ⟨0, by decide⟩ := Fin.ext (by have := u.isLt; omega); rw [hu]; exact h, fun h => h ⟨0, by decide⟩⟩
  | L + 1, f, hnn => by
    dsimp only [sumPow2]
    have h0_nn : 0 ≤ sumPow2 L (fun u => f (prependBit false u)) := by
      rw [← show sumPow2 L (fun _ => (0 : Int)) = 0 by rw [sumPow2_const, Int.mul_zero]]
      exact sumPow2_le L (fun u => hnn (prependBit false u))
    have h1_nn : 0 ≤ sumPow2 L (fun u => f (prependBit true u)) := by
      rw [← show sumPow2 L (fun _ => (0 : Int)) = 0 by rw [sumPow2_const, Int.mul_zero]]
      exact sumPow2_le L (fun u => hnn (prependBit true u))
    have ih0 := sumPow2_eq_zero_iff_nonneg L (fun u => hnn (prependBit false u))
    have ih1 := sumPow2_eq_zero_iff_nonneg L (fun u => hnn (prependBit true u))
    constructor
    · intro hsum u
      have hs0 : sumPow2 L (fun v => f (prependBit false v)) = 0 := by omega
      have hs1 : sumPow2 L (fun v => f (prependBit true v)) = 0 := by omega
      rw [← prepend_head_edgeDst u]
      cases headBit u
      · exact ih0.mp hs0 (edgeDst u)
      · exact ih1.mp hs1 (edgeDst u)
    · intro hall; rw [ih0.mpr (fun v => hall _), ih1.mpr (fun v => hall _)]; rfl

private theorem sumPow2_comm_coords : forall (K L : Nat) (F : Fin K -> Fin (2 ^ L) -> Int),
    sumCoords K (fun j => sumPow2 L (fun w => F j w)) = sumPow2 L (fun w => sumCoords K (fun j => F j w))
  | 0, L, _ => by dsimp only [sumCoords]; symm; rw [sumPow2_const L 0, Int.mul_zero]
  | m + 1, L, F => by dsimp only [sumCoords]; rw [sumPow2_comm_coords m L, ← sumPow2_add]

private theorem countPow2_compl : forall (L : Nat) (p : Fin (2 ^ L) -> Bool),
    countPow2 L p + countPow2 L (fun u => !(p u)) = 2 ^ L
  | 0, p => by dsimp only [countPow2]; simp; by_cases h : p 0 = true <;> simp [h]
  | L + 1, p => by
    dsimp only [countPow2]
    have ih0 := countPow2_compl L (fun u => p (prependBit false u))
    have ih1 := countPow2_compl L (fun u => p (prependBit true u))
    rw [Nat.pow_succ]; omega

private theorem countPow2_append : forall (L : Nat) (p : Fin (2 ^ (L + 1)) -> Bool),
    countPow2 (L + 1) p = countPow2 L (fun w => p (appendBit w false)) + countPow2 L (fun w => p (appendBit w true))
  | 0, p => by dsimp only [countPow2]; rfl
  | L + 1, p => by
    change countPow2 (L + 1) (fun u => p (prependBit false u)) + countPow2 (L + 1) (fun u => p (prependBit true u)) =
      (countPow2 L (fun u => p (appendBit (prependBit false u) false)) + countPow2 L (fun u => p (appendBit (prependBit true u) false))) +
      (countPow2 L (fun u => p (appendBit (prependBit false u) true)) + countPow2 L (fun u => p (appendBit (prependBit true u) true)))
    rw [countPow2_append L (fun u => p (prependBit false u)), countPow2_append L (fun u => p (prependBit true u))]
    have h00 : (fun w => p (prependBit false (appendBit w false))) = (fun u => p (appendBit (prependBit false u) false)) := by funext u; rw [prepend_append_comm]
    have h01 : (fun w => p (prependBit false (appendBit w true))) = (fun u => p (appendBit (prependBit false u) true)) := by funext u; rw [prepend_append_comm]
    have h10 : (fun w => p (prependBit true (appendBit w false))) = (fun u => p (appendBit (prependBit true u) false)) := by funext u; rw [prepend_append_comm]
    have h11 : (fun w => p (prependBit true (appendBit w true))) = (fun u => p (appendBit (prependBit true u) true)) := by funext u; rw [prepend_append_comm]
    rw [h00, h01, h10, h11]; omega

/-! ### 1. Full Multi-Coordinate Fourier-Influence Identity & Hypercube Poincare Inequality -/

def pm1 (b : Bool) : Int := if b then -1 else 1

def walshCoeff : (L : Nat) -> (Fin (2 ^ L) -> Bool) -> Fin (2 ^ L) -> Int
  | 0, f, _ => pm1 (f ⟨0, by decide⟩)
  | L + 1, f, w =>
    let f0 : Fin (2 ^ L) -> Bool := fun u => f (prependBit false u)
    let f1 : Fin (2 ^ L) -> Bool := fun u => f (prependBit true u)
    if headBit w then walshCoeff L f0 (edgeDst w) - walshCoeff L f1 (edgeDst w)
    else walshCoeff L f0 (edgeDst w) + walshCoeff L f1 (edgeDst w)

def flipCoord : {L : Nat} -> Fin L -> Fin (2 ^ L) -> Fin (2 ^ L)
  | 0, j, _ => nomatch j
  | _ + 1, ⟨0, _⟩, u => prependBit (!headBit u) (edgeDst u)
  | _ + 1, ⟨j + 1, hj⟩, u => prependBit (headBit u) (flipCoord ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (edgeDst u))

def wordBitFin : {L : Nat} -> Fin (2 ^ L) -> Fin L -> Bool
  | 0, _, j => nomatch j
  | _ + 1, w, ⟨0, _⟩ => headBit w
  | _ + 1, w, ⟨j + 1, hj⟩ => wordBitFin (edgeDst w) ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def hammingWeight : (L : Nat) -> Fin (2 ^ L) -> Nat
  | 0, _ => 0
  | L + 1, w => (if headBit w then 1 else 0) + hammingWeight L (edgeDst w)

def coordInfluence (L : Nat) (f : Fin (2 ^ L) -> Bool) (j : Fin L) : Nat :=
  countPow2 L (fun u => decide (f (flipCoord j u) ≠ f u))

def totalInfluence (L : Nat) (f : Fin (2 ^ L) -> Bool) : Nat :=
  sumCoordsNat L (coordInfluence L f)

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hnx hnx
    rwa [Int.neg_mul_neg] at hm

private theorem plancherel_walsh : forall (L : Nat) (f g : Fin (2 ^ L) -> Bool),
    sumPow2 L (fun w => walshCoeff L f w * walshCoeff L g w) =
      ((2 ^ L : Nat) : Int) * sumPow2 L (fun u => pm1 (f u) * pm1 (g u))
  | 0, f, g => by dsimp only [sumPow2, walshCoeff]; simp
  | L + 1, f, g => by
    let f0 : Fin (2 ^ L) -> Bool := fun u => f (prependBit false u)
    let f1 : Fin (2 ^ L) -> Bool := fun u => f (prependBit true u)
    let g0 : Fin (2 ^ L) -> Bool := fun u => g (prependBit false u)
    let g1 : Fin (2 ^ L) -> Bool := fun u => g (prependBit true u)
    dsimp only [sumPow2]
    have hw0 : (fun w => walshCoeff (L + 1) f (prependBit false w) * walshCoeff (L + 1) g (prependBit false w)) =
        (fun w => (walshCoeff L f0 w + walshCoeff L f1 w) * (walshCoeff L g0 w + walshCoeff L g1 w)) := by
      funext w; dsimp only [walshCoeff]; rw [headBit_prepend, edgeDst_prepend]; rfl
    have hw1 : (fun w => walshCoeff (L + 1) f (prependBit true w) * walshCoeff (L + 1) g (prependBit true w)) =
        (fun w => (walshCoeff L f0 w - walshCoeff L f1 w) * (walshCoeff L g0 w - walshCoeff L g1 w)) := by
      funext w; dsimp only [walshCoeff]; rw [headBit_prepend, edgeDst_prepend]; rfl
    rw [hw0, hw1, ← sumPow2_add]
    have halg : forall a b c d : Int, (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d) := fun a b c d => by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hpair : (fun w => (walshCoeff L f0 w + walshCoeff L f1 w) * (walshCoeff L g0 w + walshCoeff L g1 w) +
        (walshCoeff L f0 w - walshCoeff L f1 w) * (walshCoeff L g0 w - walshCoeff L g1 w)) =
        (fun w => 2 * (walshCoeff L f0 w * walshCoeff L g0 w + walshCoeff L f1 w * walshCoeff L g1 w)) := by
      funext w; exact halg _ _ _ _
    rw [hpair, sumPow2_const_mul, sumPow2_add, plancherel_walsh L f0 g0, plancherel_walsh L f1 g1]
    rw [← Int.mul_add, ← Int.mul_assoc, Nat.pow_succ]
    congr 1; omega

private theorem int_ofNat_mul : forall a b : Nat, ((a * b : Nat) : Int) = ((a : Nat) : Int) * ((b : Nat) : Int)
  | 0, _ => by simp
  | a + 1, b => by
    rw [Nat.add_mul, Nat.one_mul]
    have ih := int_ofNat_mul a b
    have h1 : (((a + 1 : Nat) : Int)) = ((a : Nat) : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul, ← ih]; omega

private theorem four_pow_eq_mul_self : forall k : Nat, 4 ^ k = 2 ^ k * 2 ^ k
  | 0 => rfl
  | u + 1 => by
    rw [Nat.pow_succ 4 u, Nat.pow_succ 2 u, four_pow_eq_mul_self u]
    rw [Nat.mul_assoc (2 ^ u) 2 (2 ^ u * 2), Nat.mul_left_comm 2 (2 ^ u) 2, ← Nat.mul_assoc]

private theorem parseval_walsh (L : Nat) (f : Fin (2 ^ L) -> Bool) :
    sumPow2 L (fun w => walshCoeff L f w * walshCoeff L f w) = ((4 ^ L : Nat) : Int) := by
  rw [plancherel_walsh L f f]
  have h1 : (fun u : Fin (2 ^ L) => pm1 (f u) * pm1 (f u)) = (fun _ => (1 : Int)) := by
    funext u; cases f u <;> rfl
  rw [h1, sumPow2_const L 1, Int.mul_one, ← int_ofNat_mul, ← four_pow_eq_mul_self L]

private theorem walsh_zero_eq_bias : forall (L : Nat) (f : Fin (2 ^ L) -> Bool),
    walshCoeff L f ⟨0, Nat.two_pow_pos L⟩ =
      ((countPow2 L (fun u => !f u) : Nat) : Int) - ((countPow2 L f : Nat) : Int)
  | 0, f => by dsimp only [walshCoeff, countPow2, pm1]; simp; by_cases h : f 0 = true <;> simp [h]
  | L + 1, f => by
    have hpre0 : prependBit false (⟨0, Nat.two_pow_pos L⟩ : Fin (2 ^ L)) = ⟨0, Nat.two_pow_pos (L + 1)⟩ := Fin.ext rfl
    rw [← hpre0]; dsimp only [walshCoeff, countPow2]
    rw [headBit_prepend, edgeDst_prepend]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [walsh_zero_eq_bias L (fun u => f (prependBit false u)), walsh_zero_eq_bias L (fun u => f (prependBit true u))]
    omega

private theorem flipCoord_zero_prepend {L : Nat} (b : Bool) (u : Fin (2 ^ L)) :
    flipCoord ⟨0, Nat.succ_pos L⟩ (prependBit b u) = prependBit (!b) u := by
  dsimp only [flipCoord]; rw [headBit_prepend, edgeDst_prepend]

private theorem flipCoord_succ_prepend {L : Nat} (k : Nat) (hk : k + 1 < L + 1) (b : Bool) (u : Fin (2 ^ L)) :
    flipCoord ⟨k + 1, hk⟩ (prependBit b u) = prependBit b (flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ u) := by
  dsimp only [flipCoord]; rw [headBit_prepend, edgeDst_prepend]

private theorem single_coord_fourier_inf : forall (L : Nat) (f : Fin (2 ^ L) -> Bool) (j : Fin L),
    sumPow2 L (fun w => if wordBitFin w j then walshCoeff L f w * walshCoeff L f w else 0) =
      ((2 ^ L : Nat) : Int) * ((coordInfluence L f j : Nat) : Int)
  | 0, _, j => nomatch j
  | L + 1, f, ⟨0, _⟩ => by
    let f0 : Fin (2 ^ L) -> Bool := fun u => f (prependBit false u)
    let f1 : Fin (2 ^ L) -> Bool := fun u => f (prependBit true u)
    dsimp only [sumPow2]
    have hw0 : (fun w : Fin (2 ^ L) => if wordBitFin (prependBit false w) ⟨0, Nat.succ_pos L⟩ then walshCoeff (L + 1) f (prependBit false w) * walshCoeff (L + 1) f (prependBit false w) else 0) = (fun _ => 0) := by
      funext w; have hb : wordBitFin (prependBit false w) ⟨0, Nat.succ_pos L⟩ = false := headBit_prepend false w; rw [hb]; rfl
    have hw1 : (fun w : Fin (2 ^ L) => if wordBitFin (prependBit true w) ⟨0, Nat.succ_pos L⟩ then walshCoeff (L + 1) f (prependBit true w) * walshCoeff (L + 1) f (prependBit true w) else 0) =
        (fun w => (walshCoeff L f0 w - walshCoeff L f1 w) * (walshCoeff L f0 w - walshCoeff L f1 w)) := by
      funext w; have hb : wordBitFin (prependBit true w) ⟨0, Nat.succ_pos L⟩ = true := headBit_prepend true w
      rw [hb]; dsimp only [↓reduceIte, walshCoeff]; rw [headBit_prepend, edgeDst_prepend]; rfl
    rw [hw0, hw1, sumPow2_const L 0, Int.mul_zero, Int.zero_add]
    have hexp : (fun w => (walshCoeff L f0 w - walshCoeff L f1 w) * (walshCoeff L f0 w - walshCoeff L f1 w)) =
        (fun w => (walshCoeff L f0 w * walshCoeff L f0 w + walshCoeff L f1 w * walshCoeff L f1 w) - 2 * (walshCoeff L f0 w * walshCoeff L f1 w)) := by
      funext w; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (walshCoeff L f1 w) (walshCoeff L f0 w)]; omega
    rw [hexp, sumPow2_sub, sumPow2_add, parseval_walsh L f0, parseval_walsh L f1, sumPow2_const_mul, plancherel_walsh L f0 f1]
    have hpm1_cnt : forall (M : Nat) (g0 g1 : Fin (2 ^ M) -> Bool),
        sumPow2 M (fun u => pm1 (g0 u) * pm1 (g1 u)) = ((2 ^ M : Nat) : Int) - 2 * ((countPow2 M (fun u => decide (g0 u ≠ g1 u)) : Nat) : Int) := by
      intro M; induction M with
      | zero => intro g0 g1; dsimp only [sumPow2, countPow2, pm1]; simp; by_cases h0 : g0 0 = true <;> by_cases h1 : g1 0 = true <;> simp [h0, h1]
      | succ k ih =>
        intro g0 g1; dsimp only [sumPow2, countPow2]
        rw [ih (fun u => g0 (prependBit false u)) (fun u => g1 (prependBit false u)), ih (fun u => g0 (prependBit true u)) (fun u => g1 (prependBit true u)), Nat.pow_succ]; omega
    rw [hpm1_cnt L f0 f1]
    have hc_eq : coordInfluence (L + 1) f ⟨0, Nat.succ_pos L⟩ = 2 * countPow2 L (fun u => decide (f0 u ≠ f1 u)) := by
      dsimp only [coordInfluence, countPow2]
      have hl : (fun u => decide (f (flipCoord ⟨0, Nat.succ_pos L⟩ (prependBit false u)) ≠ f (prependBit false u))) = (fun u => decide (f1 u ≠ f0 u)) := by
        funext u; rw [flipCoord_zero_prepend]; rfl
      have hr : (fun u => decide (f (flipCoord ⟨0, Nat.succ_pos L⟩ (prependBit true u)) ≠ f (prependBit true u))) = (fun u => decide (f0 u ≠ f1 u)) := by
        funext u; rw [flipCoord_zero_prepend]; rfl
      have hsym : (fun u => decide (f1 u ≠ f0 u)) = (fun u => decide (f0 u ≠ f1 u)) := by
        funext u; cases f0 u <;> cases f1 u <;> rfl
      rw [hl, hr, hsym]; omega
    rw [hc_eq, Nat.pow_succ]
    let P : Int := ((2 ^ L : Nat) : Int)
    let C : Int := ((countPow2 L (fun u => decide (f0 u ≠ f1 u)) : Nat) : Int)
    have hcast4 : ((4 ^ L : Nat) : Int) = P * P := by dsimp only [P]; rw [four_pow_eq_mul_self L, int_ofNat_mul]
    have hcast2 : (((2 ^ L * 2 : Nat) : Int)) = 2 * P := by dsimp only [P]; omega
    have hcastC : (((2 * countPow2 L (fun u => decide (f0 u ≠ f1 u)) : Nat) : Int)) = 2 * C := by dsimp only [C]; omega
    rw [hcast4, hcast2, hcastC]
    have hmul2 : (2 * P) * (2 * C) = 4 * (P * C) := by
      calc (2 * P) * (2 * C) = (2 * 2) * (P * C) := by rw [← Int.mul_assoc, Int.mul_right_comm 2 P 2, Int.mul_assoc]
      _ = 4 * (P * C) := rfl
    have hmul1 : 2 * (P * (P - 2 * C)) = 2 * (P * P) - 4 * (P * C) := by
      rw [Int.mul_sub, Int.mul_sub]; congr 1
      rw [← Int.mul_assoc, hmul2]
    rw [hmul1, hmul2]; omega
  | L + 1, f, ⟨k + 1, hk⟩ => by
    let f0 : Fin (2 ^ L) -> Bool := fun u => f (prependBit false u)
    let f1 : Fin (2 ^ L) -> Bool := fun u => f (prependBit true u)
    let jk : Fin L := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    dsimp only [sumPow2]
    have hw0 : (fun w : Fin (2 ^ L) => if wordBitFin (prependBit false w) ⟨k + 1, hk⟩ then walshCoeff (L + 1) f (prependBit false w) * walshCoeff (L + 1) f (prependBit false w) else 0) =
        (fun w => if wordBitFin w jk then (walshCoeff L f0 w + walshCoeff L f1 w) * (walshCoeff L f0 w + walshCoeff L f1 w) else 0) := by
      funext w; have hb : wordBitFin (prependBit false w) ⟨k + 1, hk⟩ = wordBitFin w jk := by dsimp only [wordBitFin]; rw [edgeDst_prepend]
      rw [hb]; dsimp only [walshCoeff]; rw [headBit_prepend, edgeDst_prepend]; rfl
    have hw1 : (fun w : Fin (2 ^ L) => if wordBitFin (prependBit true w) ⟨k + 1, hk⟩ then walshCoeff (L + 1) f (prependBit true w) * walshCoeff (L + 1) f (prependBit true w) else 0) =
        (fun w => if wordBitFin w jk then (walshCoeff L f0 w - walshCoeff L f1 w) * (walshCoeff L f0 w - walshCoeff L f1 w) else 0) := by
      funext w; have hb : wordBitFin (prependBit true w) ⟨k + 1, hk⟩ = wordBitFin w jk := by dsimp only [wordBitFin]; rw [edgeDst_prepend]
      rw [hb]; dsimp only [walshCoeff]; rw [headBit_prepend, edgeDst_prepend]; rfl
    rw [hw0, hw1, ← sumPow2_add]
    have hpar : (fun w => (if wordBitFin w jk then (walshCoeff L f0 w + walshCoeff L f1 w) * (walshCoeff L f0 w + walshCoeff L f1 w) else 0) +
          (if wordBitFin w jk then (walshCoeff L f0 w - walshCoeff L f1 w) * (walshCoeff L f0 w - walshCoeff L f1 w) else 0)) =
        (fun w => 2 * ((if wordBitFin w jk then walshCoeff L f0 w * walshCoeff L f0 w else 0) + (if wordBitFin w jk then walshCoeff L f1 w * walshCoeff L f1 w else 0))) := by
      funext w; cases wordBitFin w jk
      · simp
      · simp only [↓reduceIte]; rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    rw [hpar, sumPow2_const_mul, sumPow2_add, single_coord_fourier_inf L f0 jk, single_coord_fourier_inf L f1 jk]
    have hc_sum : coordInfluence (L + 1) f ⟨k + 1, hk⟩ = coordInfluence L f0 jk + coordInfluence L f1 jk := by
      dsimp only [coordInfluence, countPow2]
      have hl : (fun u => decide (f (flipCoord ⟨k + 1, hk⟩ (prependBit false u)) ≠ f (prependBit false u))) = (fun u => decide (f0 (flipCoord jk u) ≠ f0 u)) := by
        funext u; rw [flipCoord_succ_prepend]
      have hr : (fun u => decide (f (flipCoord ⟨k + 1, hk⟩ (prependBit true u)) ≠ f (prependBit true u))) = (fun u => decide (f1 (flipCoord jk u) ≠ f1 u)) := by
        funext u; rw [flipCoord_succ_prepend]
      rw [hl, hr]
    rw [hc_sum, Nat.pow_succ, ← Int.mul_add, ← Int.mul_assoc]
    congr 1; omega

private theorem sumCoords_wordBit_mul : forall (L : Nat) (w : Fin (2 ^ L)) (c : Int),
    sumCoords L (fun j => if wordBitFin w j then c else 0) = ((hammingWeight L w : Nat) : Int) * c
  | 0, _, _ => by dsimp only [sumCoords, hammingWeight]; simp
  | m + 1, w, c => by
    dsimp only [sumCoords, hammingWeight]
    have h0 : wordBitFin w ⟨0, Nat.succ_pos m⟩ = headBit w := rfl
    have htail : (fun j : Fin m => if wordBitFin w ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ then c else 0) =
        (fun j : Fin m => if wordBitFin (edgeDst w) j then c else 0) := rfl
    rw [h0, htail, sumCoords_wordBit_mul m (edgeDst w) c]
    cases headBit w <;> simp [Int.add_mul]

private theorem sumCoords_nat_cast : forall (L : Nat) (g : Fin L -> Nat),
    sumCoords L (fun j => ((g j : Nat) : Int)) = ((sumCoordsNat L g : Nat) : Int)
  | 0, _ => rfl
  | m + 1, g => by dsimp only [sumCoords, sumCoordsNat]; rw [sumCoords_nat_cast m]; omega

private theorem hammingWeight_zero : forall L : Nat, hammingWeight L ⟨0, Nat.two_pow_pos L⟩ = 0
  | 0 => rfl
  | L + 1 => by
    have hpre0 : (⟨0, Nat.two_pow_pos (L + 1)⟩ : Fin (2 ^ (L + 1))) = prependBit false ⟨0, Nat.two_pow_pos L⟩ := Fin.ext rfl
    rw [hpre0]; dsimp only [hammingWeight]; rw [headBit_prepend, edgeDst_prepend, hammingWeight_zero L]; rfl

private theorem hammingWeight_eq_zero_iff : forall (L : Nat) (w : Fin (2 ^ L)),
    hammingWeight L w = 0 ↔ w = ⟨0, Nat.two_pow_pos L⟩
  | 0, w => ⟨fun _ => Fin.ext (by have := w.isLt; omega), fun _ => rfl⟩
  | L + 1, w => by
    refine ⟨?_, fun hw => by rw [hw]; exact hammingWeight_zero (L + 1)⟩
    dsimp only [hammingWeight]; intro hz; rw [← prepend_head_edgeDst w]
    cases hhb : headBit w
    · rw [hhb] at hz; simp at hz; rw [(hammingWeight_eq_zero_iff L (edgeDst w)).mp hz]; exact Fin.ext rfl
    · rw [hhb] at hz; simp at hz

/-- Multi-coordinate Fourier-Influence identity and discrete hypercube Poincare inequality:
`sum_w |w| * W_f(w)^2 = 2^L * totalInfluence L f`, and `4 * W_0(f) * W_1(f) <= 2^L * totalInfluence L f`
with equality iff `walshCoeff L f w = 0` for every `w` of Hamming weight `>= 2`. -/
theorem fourier_total_influence_and_hypercube_poincare (L : Nat) (f : Fin (2 ^ L) -> Bool) :
    sumPow2 L (fun w => ((hammingWeight L w : Nat) : Int) * (walshCoeff L f w * walshCoeff L f w)) =
      ((2 ^ L : Nat) : Int) * ((totalInfluence L f : Nat) : Int) ∧
    4 * ((countPow2 L (fun u => !f u) : Nat) : Int) * ((countPow2 L f : Nat) : Int) ≤
      ((2 ^ L : Nat) : Int) * ((totalInfluence L f : Nat) : Int) ∧
    (4 * ((countPow2 L (fun u => !f u) : Nat) : Int) * ((countPow2 L f : Nat) : Int) =
      ((2 ^ L : Nat) : Int) * ((totalInfluence L f : Nat) : Int) ↔
      forall w : Fin (2 ^ L), 2 ≤ hammingWeight L w -> walshCoeff L f w = 0) := by
  have hfi : sumPow2 L (fun w => ((hammingWeight L w : Nat) : Int) * (walshCoeff L f w * walshCoeff L f w)) =
      ((2 ^ L : Nat) : Int) * ((totalInfluence L f : Nat) : Int) := by
    have h1 : sumCoords L (fun j => sumPow2 L (fun w => if wordBitFin w j then walshCoeff L f w * walshCoeff L f w else 0)) =
        ((2 ^ L : Nat) : Int) * ((totalInfluence L f : Nat) : Int) := by
      have h_each : (fun j : Fin L => sumPow2 L (fun w => if wordBitFin w j then walshCoeff L f w * walshCoeff L f w else 0)) =
          (fun j => ((2 ^ L : Nat) : Int) * ((coordInfluence L f j : Nat) : Int)) := funext (single_coord_fourier_inf L f)
      rw [h_each]
      have hpull : forall (K : Nat) (c : Int) (g : Fin K -> Int), sumCoords K (fun j => c * g j) = c * sumCoords K g := by
        intro K; induction K with | zero => intros; dsimp only [sumCoords]; omega | succ m ih => intro c g; dsimp only [sumCoords]; rw [ih, Int.mul_add]
      rw [hpull, sumCoords_nat_cast]; rfl
    rw [sumPow2_comm_coords] at h1
    have hinner : (fun w : Fin (2 ^ L) => sumCoords L (fun j => if wordBitFin w j then walshCoeff L f w * walshCoeff L f w else 0)) =
        (fun w => ((hammingWeight L w : Nat) : Int) * (walshCoeff L f w * walshCoeff L f w)) := by
      funext w; exact sumCoords_wordBit_mul L w _
    rwa [hinner] at h1
  let w0_idx : Fin (2 ^ L) := ⟨0, Nat.two_pow_pos L⟩
  have hvar : 4 * ((countPow2 L (fun u => !f u) : Nat) : Int) * ((countPow2 L f : Nat) : Int) =
      sumPow2 L (fun w => if w = w0_idx then 0 else walshCoeff L f w * walshCoeff L f w) := by
    have hsplit0 : forall (M : Nat) (g : Fin (2 ^ M) -> Int),
        sumPow2 M g = g ⟨0, Nat.two_pow_pos M⟩ + sumPow2 M (fun w => if w = ⟨0, Nat.two_pow_pos M⟩ then 0 else g w) := by
      intro M; induction M with
      | zero => intro g; dsimp only [sumPow2]; simp
      | succ k ih =>
        intro g; dsimp only [sumPow2]
        rw [ih (fun u => g (prependBit false u))]
        have hp0 : prependBit false (⟨0, Nat.two_pow_pos k⟩ : Fin (2 ^ k)) = ⟨0, Nat.two_pow_pos (k + 1)⟩ := Fin.ext rfl
        have hl : (fun u : Fin (2 ^ k) => if prependBit false u = ⟨0, Nat.two_pow_pos (k + 1)⟩ then 0 else g (prependBit false u)) =
            (fun u => if u = ⟨0, Nat.two_pow_pos k⟩ then 0 else g (prependBit false u)) := by
          funext u; by_cases hu : u = ⟨0, Nat.two_pow_pos k⟩
          · subst hu; rw [hp0, ite_eq_left rfl, ite_eq_left rfl]
          · have hne : prependBit false u ≠ ⟨0, Nat.two_pow_pos (k + 1)⟩ := fun he => hu (by rw [← hp0] at he; have := congrArg edgeDst he; rwa [edgeDst_prepend, edgeDst_prepend] at this)
            rw [ite_eq_right hne, ite_eq_right hu]
        have hr : (fun u : Fin (2 ^ k) => if prependBit true u = ⟨0, Nat.two_pow_pos (k + 1)⟩ then 0 else g (prependBit true u)) =
            (fun u => g (prependBit true u)) := by
          funext u; have hne : prependBit true u ≠ ⟨0, Nat.two_pow_pos (k + 1)⟩ := fun he => by
            have hh := congrArg headBit he; rw [headBit_prepend, ← hp0, headBit_prepend] at hh; nomatch hh
          rw [ite_eq_right hne]
        rw [hp0, hl, hr, Int.add_assoc]
    have hp := parseval_walsh L f
    rw [hsplit0 L] at hp
    have hwz := walsh_zero_eq_bias L f
    have htot := countPow2_compl L f
    let A : Int := ((countPow2 L (fun u => !f u) : Nat) : Int)
    let B : Int := ((countPow2 L f : Nat) : Int)
    have hAB_pow : ((4 ^ L : Nat) : Int) = (A + B) * (A + B) := by
      rw [four_pow_eq_mul_self L, show 2 ^ L = countPow2 L f + countPow2 L (fun u => !f u) from htot.symm, int_ofNat_mul]
      dsimp only [A, B]; congr 1 <;> omega
    have hdiff_sq : (A + B) * (A + B) - (A - B) * (A - B) = 4 * A * B := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm B A, Int.mul_assoc 4 A B]
      omega
    have hw0_sq : walshCoeff L f ⟨0, Nat.two_pow_pos L⟩ * walshCoeff L f ⟨0, Nat.two_pow_pos L⟩ = (A - B) * (A - B) := by
      rw [hwz]
    dsimp only [w0_idx]; rw [hw0_sq, hAB_pow] at hp
    dsimp only [A, B] at hp hdiff_sq; omega
  let gapTerm : Fin (2 ^ L) -> Int := fun w =>
    (((hammingWeight L w : Nat) : Int) - (if w = w0_idx then 0 else 1)) * (walshCoeff L f w * walshCoeff L f w)
  have hgap_nn : forall w : Fin (2 ^ L), 0 ≤ gapTerm w := fun w => by
    dsimp only [gapTerm]
    by_cases hw0 : w = w0_idx
    · rw [ite_eq_left hw0]; exact Int.mul_nonneg (by omega) (sq_nonneg _)
    · rw [ite_eq_right hw0]
      have hpos : 1 ≤ hammingWeight L w := by
        have hnz : hammingWeight L w ≠ 0 := fun hz => hw0 ((hammingWeight_eq_zero_iff L w).mp hz)
        omega
      exact Int.mul_nonneg (by omega) (sq_nonneg _)
  have hgap_sum : sumPow2 L gapTerm = ((2 ^ L : Nat) : Int) * ((totalInfluence L f : Nat) : Int) -
      4 * ((countPow2 L (fun u => !f u) : Nat) : Int) * ((countPow2 L f : Nat) : Int) := by
    have hsub_fn : gapTerm = (fun w => ((hammingWeight L w : Nat) : Int) * (walshCoeff L f w * walshCoeff L f w) -
        (if w = w0_idx then 0 else walshCoeff L f w * walshCoeff L f w)) := by
      funext w; dsimp only [gapTerm]; by_cases hw0 : w = w0_idx <;> simp [hw0, Int.sub_mul]
    rw [hsub_fn, sumPow2_sub, hfi, hvar]
  have hsum_nn : 0 ≤ sumPow2 L gapTerm := by
    rw [← show sumPow2 L (fun _ => (0 : Int)) = 0 by rw [sumPow2_const, Int.mul_zero]]
    exact sumPow2_le L hgap_nn
  refine ⟨hfi, by omega, ⟨fun heq w hw2 => ?_, fun hhigh => ?_⟩⟩
  · have hz_sum : sumPow2 L gapTerm = 0 := by omega
    have hgw := (sumPow2_eq_zero_iff_nonneg L hgap_nn).mp hz_sum w
    dsimp only [gapTerm] at hgw
    have hw_ne0 : w ≠ w0_idx := fun he => by
      have h0 := (hammingWeight_eq_zero_iff L w).mpr he; omega
    rw [ite_eq_right hw_ne0] at hgw
    rcases Int.mul_eq_zero.mp hgw with h1 | h2
    · omega
    · rcases Int.mul_eq_zero.mp h2 with hw | hw <;> exact hw
  · have hzero : sumPow2 L gapTerm = 0 := (sumPow2_eq_zero_iff_nonneg L hgap_nn).mpr (fun w => by
      dsimp only [gapTerm]
      by_cases hw0 : w = w0_idx
      · subst hw0; rw [ite_eq_left rfl, (hammingWeight_eq_zero_iff L w0_idx).mpr rfl]; simp
      · rw [ite_eq_right hw0]
        by_cases hw2 : 2 ≤ hammingWeight L w
        · rw [hhigh w hw2]; simp
        · have hw1 : hammingWeight L w = 1 := by
            have hnz : hammingWeight L w ≠ 0 := fun hz => hw0 ((hammingWeight_eq_zero_iff L w).mp hz)
            omega
          rw [hw1]; simp)
    omega

/-! ### 2. Bonami-Beckner-O'Donnell Integer Noise-Stability Theorem -/

def xorWords : {L : Nat} -> Fin (2 ^ L) -> Fin (2 ^ L) -> Fin (2 ^ L)
  | 0, _, _ => ⟨0, by decide⟩
  | _ + 1, u, v => prependBit (headBit u ^^ headBit v) (xorWords (edgeDst u) (edgeDst v))

def powInt (x : Int) : Nat -> Int
  | 0 => 1
  | k + 1 => x * powInt x k

def noiseCorrSum (L : Nat) (a b : Int) (f : Fin (2 ^ L) -> Bool) : Int :=
  sumPow2 L (fun v => powInt a (L - hammingWeight L v) * powInt b (hammingWeight L v) *
    sumPow2 L (fun u => pm1 (f u) * pm1 (f (xorWords u v))))

def spectralNoisePoly (L : Nat) (a b : Int) (f : Fin (2 ^ L) -> Bool) : Int :=
  sumPow2 L (fun w => powInt (a - b) (hammingWeight L w) * powInt (a + b) (L - hammingWeight L w) *
    (walshCoeff L f w * walshCoeff L f w))

private theorem hammingWeight_le : forall (L : Nat) (w : Fin (2 ^ L)), hammingWeight L w ≤ L
  | 0, _ => Nat.le_refl 0
  | L + 1, w => by dsimp only [hammingWeight]; have := hammingWeight_le L (edgeDst w); cases headBit w <;> simp <;> omega

private theorem powInt_nonneg {x : Int} (hx : 0 ≤ x) : forall k : Nat, 0 ≤ powInt x k
  | 0 => by dsimp only [powInt]; omega
  | k + 1 => Int.mul_nonneg hx (powInt_nonneg hx k)

private theorem powInt_trade_le {p q : Int} (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    forall (d r : Nat), powInt p (d + 1) * powInt q r ≤ powInt p 1 * powInt q (d + r)
  | 0, r => by simp
  | d + 1, r => by
    have ih := powInt_trade_le hp0 hpq d (r + 1)
    have hstep : powInt p (d + 1 + 1) * powInt q r ≤ powInt p (d + 1) * powInt q (r + 1) := by
      change (p * powInt p (d + 1)) * powInt q r ≤ powInt p (d + 1) * (q * powInt q r)
      have hcomm : powInt p (d + 1) * (q * powInt q r) = q * (powInt p (d + 1) * powInt q r) := by
        rw [← Int.mul_assoc, Int.mul_comm (powInt p (d + 1)) q, Int.mul_assoc]
      rw [Int.mul_assoc, hcomm]
      exact Int.mul_le_mul hpq (Int.le_refl _) (Int.mul_nonneg (powInt_nonneg hp0 _) (powInt_nonneg (by omega) _)) (by omega)
    have hr_add : d + 1 + r = d + (r + 1) := by omega
    rw [hr_add]; exact Int.le_trans hstep ih

/-- O'Donnell's exact integer Fourier noise-stability identity `(2^L : Int) * noiseCorrSum L a b f = spectralNoisePoly L a b f`
for all `L`, all integer weights `a, b`, and all Boolean functions `f`, together with the
balanced noise-decay bound for `0 <= b <= a`. -/
theorem bonami_beckner_odonnell_noise_stability :
    (forall (L : Nat) (a b : Int) (f : Fin (2 ^ L) -> Bool),
      ((2 ^ L : Nat) : Int) * noiseCorrSum L a b f = spectralNoisePoly L a b f) ∧
    (forall (L : Nat) (a b : Int) (f : Fin (2 ^ (L + 1)) -> Bool),
      0 ≤ b -> b ≤ a -> walshCoeff (L + 1) f ⟨0, Nat.two_pow_pos (L + 1)⟩ = 0 ->
      noiseCorrSum (L + 1) a b f ≤ (a - b) * powInt (a + b) L * ((2 ^ (L + 1) : Nat) : Int)) := by
  have hmain : forall (L : Nat) (a b : Int) (f : Fin (2 ^ L) -> Bool),
      ((2 ^ L : Nat) : Int) * noiseCorrSum L a b f = spectralNoisePoly L a b f := by
    have hbi : forall (L : Nat) (a b : Int) (f g : Fin (2 ^ L) -> Bool),
        ((2 ^ L : Nat) : Int) * sumPow2 L (fun v => powInt a (L - hammingWeight L v) * powInt b (hammingWeight L v) *
          sumPow2 L (fun u => pm1 (f u) * pm1 (g (xorWords u v)))) =
        sumPow2 L (fun w => powInt (a - b) (hammingWeight L w) * powInt (a + b) (L - hammingWeight L w) *
          (walshCoeff L f w * walshCoeff L g w)) := by
      intro L; induction L with
      | zero =>
        intro a b f g; dsimp only [sumPow2, hammingWeight, walshCoeff, xorWords]; simp [powInt]
      | succ k ih =>
        intro a b f g
        let f0 : Fin (2 ^ k) -> Bool := fun u => f (prependBit false u)
        let f1 : Fin (2 ^ k) -> Bool := fun u => f (prependBit true u)
        let g0 : Fin (2 ^ k) -> Bool := fun u => g (prependBit false u)
        let g1 : Fin (2 ^ k) -> Bool := fun u => g (prependBit true u)
        dsimp only [sumPow2]
        have hv0 : (fun v : Fin (2 ^ k) => powInt a (k + 1 - hammingWeight (k + 1) (prependBit false v)) * powInt b (hammingWeight (k + 1) (prependBit false v)) *
            (sumPow2 k (fun u => pm1 (f (prependBit false u)) * pm1 (g (xorWords (prependBit false u) (prependBit false v)))) +
             sumPow2 k (fun u => pm1 (f (prependBit true u)) * pm1 (g (xorWords (prependBit true u) (prependBit false v)))))) =
            (fun v => a * (powInt a (k - hammingWeight k v) * powInt b (hammingWeight k v) *
              (sumPow2 k (fun u => pm1 (f0 u) * pm1 (g0 (xorWords u v))) + sumPow2 k (fun u => pm1 (f1 u) * pm1 (g1 (xorWords u v)))))) := by
          funext v; dsimp only [hammingWeight, xorWords]
          simp only [headBit_prepend, edgeDst_prepend, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.xor_false]
          have hsub : k + 1 - hammingWeight k v = (k - hammingWeight k v) + 1 := by have := hammingWeight_le k v; omega
          rw [hsub]; dsimp only [powInt]; rw [Int.mul_assoc a (powInt a _) (powInt b _), Int.mul_assoc a _ _]
        have hv1 : (fun v : Fin (2 ^ k) => powInt a (k + 1 - hammingWeight (k + 1) (prependBit true v)) * powInt b (hammingWeight (k + 1) (prependBit true v)) *
            (sumPow2 k (fun u => pm1 (f (prependBit false u)) * pm1 (g (xorWords (prependBit false u) (prependBit true v)))) +
             sumPow2 k (fun u => pm1 (f (prependBit true u)) * pm1 (g (xorWords (prependBit true u) (prependBit true v)))))) =
            (fun v => b * (powInt a (k - hammingWeight k v) * powInt b (hammingWeight k v) *
              (sumPow2 k (fun u => pm1 (f0 u) * pm1 (g1 (xorWords u v))) + sumPow2 k (fun u => pm1 (f1 u) * pm1 (g0 (xorWords u v)))))) := by
          funext v; dsimp only [hammingWeight, xorWords]
          simp only [headBit_prepend, edgeDst_prepend, ↓reduceIte]
          have hsub : k + 1 - (1 + hammingWeight k v) = k - hammingWeight k v := by omega
          have hadd1 : 1 + hammingWeight k v = hammingWeight k v + 1 := by omega
          rw [hsub, hadd1]; dsimp only [powInt]
          rw [← Int.mul_assoc (powInt a _) b (powInt b _), Int.mul_comm (powInt a _) b, Int.mul_assoc b (powInt a _) (powInt b _), Int.mul_assoc b _ _]
          rfl
        rw [hv0, hv1, sumPow2_const_mul, sumPow2_const_mul]
        have hdist0 : (fun v => powInt a (k - hammingWeight k v) * powInt b (hammingWeight k v) * (sumPow2 k (fun u => pm1 (f0 u) * pm1 (g0 (xorWords u v))) + sumPow2 k (fun u => pm1 (f1 u) * pm1 (g1 (xorWords u v))))) =
            (fun v => powInt a (k - hammingWeight k v) * powInt b (hammingWeight k v) * sumPow2 k (fun u => pm1 (f0 u) * pm1 (g0 (xorWords u v))) +
              powInt a (k - hammingWeight k v) * powInt b (hammingWeight k v) * sumPow2 k (fun u => pm1 (f1 u) * pm1 (g1 (xorWords u v)))) := by
          funext v; rw [Int.mul_add]
        have hdist1 : (fun v => powInt a (k - hammingWeight k v) * powInt b (hammingWeight k v) * (sumPow2 k (fun u => pm1 (f0 u) * pm1 (g1 (xorWords u v))) + sumPow2 k (fun u => pm1 (f1 u) * pm1 (g0 (xorWords u v))))) =
            (fun v => powInt a (k - hammingWeight k v) * powInt b (hammingWeight k v) * sumPow2 k (fun u => pm1 (f0 u) * pm1 (g1 (xorWords u v))) +
              powInt a (k - hammingWeight k v) * powInt b (hammingWeight k v) * sumPow2 k (fun u => pm1 (f1 u) * pm1 (g0 (xorWords u v)))) := by
          funext v; rw [Int.mul_add]
        rw [hdist0, hdist1, sumPow2_add, sumPow2_add]
        have h2pow : (((2 ^ (k + 1) : Nat) : Int)) = 2 * ((2 ^ k : Nat) : Int) := by rw [Nat.pow_succ]; omega
        rw [h2pow, Int.mul_assoc, Int.mul_add, Int.mul_left_comm ((2 ^ k : Nat) : Int) a _, Int.mul_left_comm ((2 ^ k : Nat) : Int) b _]
        rw [Int.mul_add ((2 ^ k : Nat) : Int), Int.mul_add ((2 ^ k : Nat) : Int)]
        rw [ih a b f0 g0, ih a b f1 g1, ih a b f0 g1, ih a b f1 g0]
        have hw0 : (fun w : Fin (2 ^ k) => powInt (a - b) (hammingWeight (k + 1) (prependBit false w)) * powInt (a + b) (k + 1 - hammingWeight (k + 1) (prependBit false w)) *
            (walshCoeff (k + 1) f (prependBit false w) * walshCoeff (k + 1) g (prependBit false w))) =
            (fun w => powInt (a - b) (hammingWeight k w) * powInt (a + b) (k - hammingWeight k w) *
              ((a + b) * ((walshCoeff k f0 w + walshCoeff k f1 w) * (walshCoeff k g0 w + walshCoeff k g1 w)))) := by
          funext w; dsimp only [hammingWeight, walshCoeff]
          simp only [headBit_prepend, edgeDst_prepend, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have hsub : k + 1 - hammingWeight k w = (k - hammingWeight k w) + 1 := by have := hammingWeight_le k w; omega
          rw [hsub]; dsimp only [powInt]
          rw [← Int.mul_assoc (powInt (a - b) _) (a + b) (powInt (a + b) _), Int.mul_right_comm (powInt (a - b) _) (a + b) (powInt (a + b) _), Int.mul_assoc]
        have hw1 : (fun w : Fin (2 ^ k) => powInt (a - b) (hammingWeight (k + 1) (prependBit true w)) * powInt (a + b) (k + 1 - hammingWeight (k + 1) (prependBit true w)) *
            (walshCoeff (k + 1) f (prependBit true w) * walshCoeff (k + 1) g (prependBit true w))) =
            (fun w => powInt (a - b) (hammingWeight k w) * powInt (a + b) (k - hammingWeight k w) *
              ((a - b) * ((walshCoeff k f0 w - walshCoeff k f1 w) * (walshCoeff k g0 w - walshCoeff k g1 w)))) := by
          funext w; dsimp only [hammingWeight, walshCoeff]
          simp only [headBit_prepend, edgeDst_prepend, ↓reduceIte]
          have hsub : k + 1 - (1 + hammingWeight k w) = k - hammingWeight k w := by omega
          have hadd1 : 1 + hammingWeight k w = hammingWeight k w + 1 := by omega
          rw [hsub, hadd1]; dsimp only [powInt]
          change ((a - b) * powInt (a - b) (hammingWeight k w)) * powInt (a + b) (k - hammingWeight k w) * ((walshCoeff k f0 w - walshCoeff k f1 w) * (walshCoeff k g0 w - walshCoeff k g1 w)) = _
          rw [Int.mul_comm (a - b) (powInt (a - b) _), Int.mul_assoc (powInt (a - b) _) (a - b) _, Int.mul_comm (a - b) (powInt (a + b) _), ← Int.mul_assoc (powInt (a - b) _) (powInt (a + b) _) (a - b), Int.mul_assoc _ (a - b) _]
        conv => rhs; rw [hw0, hw1, ← sumPow2_add]
        rw [Int.mul_add 2, ← Int.mul_assoc 2 a, ← Int.mul_assoc 2 b]
        rw [Int.mul_add (2 * a), Int.mul_add (2 * b)]
        rw [← sumPow2_const_mul, ← sumPow2_const_mul, ← sumPow2_const_mul, ← sumPow2_const_mul, ← sumPow2_add, ← sumPow2_add, ← sumPow2_add]
        refine congrArg (sumPow2 k) (funext fun w => ?_)

        let wt := powInt (a - b) (hammingWeight k w) * powInt (a + b) (k - hammingWeight k w)
        let X0 := walshCoeff k f0 w; let X1 := walshCoeff k f1 w
        let Y0 := walshCoeff k g0 w; let Y1 := walshCoeff k g1 w
        change ((2 * a) * (wt * (X0 * Y0)) + (2 * a) * (wt * (X1 * Y1))) + ((2 * b) * (wt * (X0 * Y1)) + (2 * b) * (wt * (X1 * Y0))) =
          wt * ((a + b) * ((X0 + X1) * (Y0 + Y1))) + wt * ((a - b) * ((X0 - X1) * (Y0 - Y1)))
        have hbutt : (a + b) * ((X0 + X1) * (Y0 + Y1)) + (a - b) * ((X0 - X1) * (Y0 - Y1)) =
            (2 * a) * (X0 * Y0) + (2 * a) * (X1 * Y1) + ((2 * b) * (X0 * Y1) + (2 * b) * (X1 * Y0)) := by
          have e1 : (X0 + X1) * (Y0 + Y1) = (X0 * Y0 + X1 * Y1) + (X0 * Y1 + X1 * Y0) := by rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
          have e2 : (X0 - X1) * (Y0 - Y1) = (X0 * Y0 + X1 * Y1) - (X0 * Y1 + X1 * Y0) := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
          rw [e1, e2, Int.mul_add (a + b), Int.mul_sub (a - b), Int.add_mul a b, Int.add_mul a b, Int.sub_mul a b, Int.sub_mul a b]
          have ha2 : a * (X0 * Y0 + X1 * Y1) + a * (X0 * Y0 + X1 * Y1) = (2 * a) * (X0 * Y0) + (2 * a) * (X1 * Y1) := by
            rw [← Int.add_mul a a, show a + a = 2 * a by omega, Int.mul_add]
          have hb2 : b * (X0 * Y1 + X1 * Y0) + b * (X0 * Y1 + X1 * Y0) = (2 * b) * (X0 * Y1) + (2 * b) * (X1 * Y0) := by
            rw [← Int.add_mul b b, show b + b = 2 * b by omega, Int.mul_add]
          omega
        rw [← Int.mul_add wt, hbutt, Int.mul_add wt, Int.mul_add wt, Int.mul_add wt]
        have hc1 : forall c z : Int, c * (wt * z) = wt * (c * z) := fun c z => by rw [← Int.mul_assoc, Int.mul_comm c wt, Int.mul_assoc]
        rw [hc1, hc1, hc1, hc1]
    intro L a b f; exact hbi L a b f f
  refine ⟨hmain, fun L a b f hb0 hba hbal => ?_⟩
  have hpoly_le : spectralNoisePoly (L + 1) a b f ≤
      ((a - b) * powInt (a + b) L) * sumPow2 (L + 1) (fun w => walshCoeff (L + 1) f w * walshCoeff (L + 1) f w) := by
    rw [← sumPow2_const_mul]; dsimp only [spectralNoisePoly]
    refine sumPow2_le (L + 1) (fun w => ?_)
    rcases hhw : hammingWeight (L + 1) w with _ | d
    · have hw0 : w = ⟨0, Nat.two_pow_pos (L + 1)⟩ := (hammingWeight_eq_zero_iff (L + 1) w).mp hhw
      rw [hw0, hbal]; simp
    · have hd_le : d ≤ L := by have := hammingWeight_le (L + 1) w; omega
      have hsub_eq : L + 1 - (d + 1) = L - d := by omega
      rw [hsub_eq]
      have htr := powInt_trade_le (p := a - b) (q := a + b) (by omega) (by omega) d (L - d)
      rw [show d + (L - d) = L by omega] at htr
      have hp1 : powInt (a - b) 1 = a - b := Int.mul_one (a - b)
      rw [hp1] at htr
      exact Int.mul_le_mul htr (Int.le_refl _) (sq_nonneg _) (Int.mul_nonneg (by omega) (powInt_nonneg (by omega) L))
  rw [parseval_walsh (L + 1) f, ← hmain (L + 1) a b f, four_pow_eq_mul_self (L + 1), int_ofNat_mul] at hpoly_le
  let P : Int := ((2 ^ (L + 1) : Nat) : Int)
  let C : Int := (a - b) * powInt (a + b) L
  have hP_pos : 0 < P := by dsimp only [P]; exact Int.ofNat_lt.mpr (Nat.two_pow_pos (L + 1))
  have hmul_comm_rhs : C * (P * P) = P * (C * P) := by
    rw [← Int.mul_assoc C P P, Int.mul_comm (C * P) P]
  dsimp only [P, C] at hmul_comm_rhs hP_pos
  rw [hmul_comm_rhs] at hpoly_le
  refine Classical.byContradiction fun hgt => ?_
  have hlt : ((2 ^ (L + 1) : Nat) : Int) * ((a - b) * powInt (a + b) L * ((2 ^ (L + 1) : Nat) : Int)) <
      ((2 ^ (L + 1) : Nat) : Int) * noiseCorrSum (L + 1) a b f :=
    Int.mul_lt_mul_of_pos_left (by omega) hP_pos
  omega

/-! ### 3. Eastern OR-Collapse Law & Exact `2 ^ (t + 1)` Penultimate/Eastern Influences -/

def spatialStepWord : (k : Nat) -> Fin (2 ^ (k + 2)) -> Fin (2 ^ k)
  | 0, _ => ⟨0, by decide⟩
  | k + 1, u =>
    let u1 := edgeDst u
    let u2 := edgeDst u1
    prependBit (rule (headBit u) (headBit u1) (headBit u2)) (spatialStepWord k u1)

def coneApex : (t : Nat) -> Fin (2 ^ (2 * t + 1)) -> Bool
  | 0, u => headBit u
  | t + 1, u => coneApex t (spatialStepWord (2 * t + 1) u)

def westStripLift : (L : Nat) -> Fin (2 ^ L) -> Fin (2 ^ 2) -> Fin (2 ^ (L + 2))
  | 0, _, s => s
  | L + 1, z, s =>
    let u_tail := westStripLift L (edgeDst z) s
    let b_prev := headBit z ^^ (headBit u_tail || headBit (edgeDst u_tail))
    prependBit b_prev u_tail

def eastTwoBits : (L : Nat) -> Fin (2 ^ (L + 2)) -> Fin (2 ^ 2)
  | 0, u => u
  | L + 1, u => eastTwoBits L (edgeDst u)

private theorem spatialStepWord_westStripLift : forall (L : Nat) (z : Fin (2 ^ L)) (s : Fin (2 ^ 2)),
    spatialStepWord L (westStripLift L z s) = z
  | 0, z, _ => Fin.ext (by have := z.isLt; omega)
  | L + 1, z, s => by
    dsimp only [westStripLift, spatialStepWord]
    rw [headBit_prepend, edgeDst_prepend, spatialStepWord_westStripLift L (edgeDst z) s]
    have hrule_inv : forall hz a b : Bool, rule (hz ^^ (a || b)) a b = hz := by
      intro hz a b; dsimp only [rule]; cases hz <;> cases (a || b) <;> rfl
    rw [hrule_inv, prepend_head_edgeDst]

private theorem westStripLift_eastTwoBits : forall (L : Nat) {u : Fin (2 ^ (L + 2))} {z : Fin (2 ^ L)},
    spatialStepWord L u = z -> westStripLift L z (eastTwoBits L u) = u
  | 0, _, _, _ => rfl
  | L + 1, u, z, h => by
    subst h; dsimp only [spatialStepWord, westStripLift, eastTwoBits]
    rw [headBit_prepend, edgeDst_prepend, westStripLift_eastTwoBits L (u := edgeDst u) rfl]
    have hxor_inv : forall a b c : Bool, (rule a b c ^^ (b || c)) = a := by
      intro a b c; dsimp only [rule]; cases a <;> cases (b || c) <;> rfl
    rw [hxor_inv, prepend_head_edgeDst]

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

private theorem spatialStepWord_append1 : forall (k : Nat) (p : Fin (2 ^ (k + 2))) (c : Bool),
    spatialStepWord (k + 1) (appendBit p c) =
      appendBit (spatialStepWord k p) (rule (lastBit (edgeSrc p)) (lastBit p) c)
  | 0, p, c => by
    have hchk : forall q : Fin (2 ^ 2), spatialStepWord 1 (appendBit q c) = appendBit (spatialStepWord 0 q) (rule (lastBit (edgeSrc q)) (lastBit q) c) := by
      cases c <;> decide
    exact hchk p
  | k + 1, p, c => by
    have hp_eq : p = prependBit (headBit p) (edgeDst p) := (prepend_head_edgeDst p).symm
    conv => lhs; rw [hp_eq]
    rw [← prepend_append_comm]
    change prependBit (rule (headBit (prependBit (headBit p) (appendBit (edgeDst p) c))) (headBit (edgeDst (prependBit (headBit p) (appendBit (edgeDst p) c)))) (headBit (edgeDst (edgeDst (prependBit (headBit p) (appendBit (edgeDst p) c))))))
        (spatialStepWord (k + 1) (edgeDst (prependBit (headBit p) (appendBit (edgeDst p) c)))) =
      appendBit (prependBit (rule (headBit p) (headBit (edgeDst p)) (headBit (edgeDst (edgeDst p)))) (spatialStepWord k (edgeDst p))) (rule (lastBit (edgeSrc p)) (lastBit p) c)
    rw [headBit_prepend, edgeDst_prepend, headBit_append, spatialStepWord_append1 k (edgeDst p) c]
    have he2 : edgeDst (appendBit (edgeDst p) c) = appendBit (edgeDst (edgeDst p)) c := by
      have hd_eq : edgeDst p = prependBit (headBit (edgeDst p)) (edgeDst (edgeDst p)) := (prepend_head_edgeDst (edgeDst p)).symm
      conv => lhs; rw [hd_eq]
      rw [← prepend_append_comm, edgeDst_prepend]
    rw [he2, headBit_append, prepend_append_comm]
    congr 1
    have hl1 : lastBit p = lastBit (edgeDst p) := by
      conv => lhs; rw [hp_eq]
      have hd2 : edgeDst p = appendBit (edgeSrc (edgeDst p)) (lastBit (edgeDst p)) := (append_src_last _).symm
      rw [hd2, prepend_append_comm, lastBit_append, lastBit_append]
    have hl2 : lastBit (edgeSrc p) = lastBit (edgeSrc (edgeDst p)) := by
      have hp2 : p = appendBit (prependBit (headBit p) (edgeSrc (edgeDst p))) (lastBit (edgeDst p)) := by
        rw [← prepend_append_comm, append_src_last, prepend_head_edgeDst]
      have he_src : edgeSrc p = prependBit (headBit p) (edgeSrc (edgeDst p)) := by
        conv => lhs; rw [hp2]
        exact edgeSrc_append _ _
      rw [he_src]
      have hs2 : edgeSrc (edgeDst p) = appendBit (edgeSrc (edgeSrc (edgeDst p))) (lastBit (edgeSrc (edgeDst p))) := (append_src_last _).symm
      rw [hs2, prepend_append_comm, lastBit_append, lastBit_append]
    rw [hl1, hl2]

theorem coneApex_east_or : forall (m : Nat) (w : Fin (2 ^ (2 * m + 1))) (x y : Bool),
    coneApex (m + 1) (appendBit (appendBit w x) y) =
      coneApex (m + 1) (appendBit (appendBit w false) (x || y))
  | 0, w, x, y => by
    have h0 : forall (p : Fin (2 ^ 1)) (a b : Bool), coneApex 1 (appendBit (appendBit p a) b) = coneApex 1 (appendBit (appendBit p false) (a || b)) := by decide
    exact h0 w x y
  | m + 1, w, x, y => by
    let w' := edgeSrc w
    let z := lastBit w
    have hw_eq : w = appendBit w' z := (append_src_last w).symm
    rw [hw_eq]
    change coneApex (m + 1) (spatialStepWord ((2 * m + 2) + 1) (appendBit (appendBit (appendBit w' z) x) y)) =
      coneApex (m + 1) (spatialStepWord ((2 * m + 2) + 1) (appendBit (appendBit (appendBit w' z) false) (x || y)))
    rw [spatialStepWord_append1 (2 * m + 2) (appendBit (appendBit w' z) x) y]
    rw [spatialStepWord_append1 (2 * m + 2) (appendBit (appendBit w' z) false) (x || y)]
    rw [edgeSrc_append, lastBit_append, lastBit_append, edgeSrc_append, lastBit_append, lastBit_append]
    rw [spatialStepWord_append1 (2 * m + 1) (appendBit w' z) x]
    rw [spatialStepWord_append1 (2 * m + 1) (appendBit w' z) false]
    rw [edgeSrc_append, lastBit_append]
    let base := spatialStepWord (2 * m + 1) (appendBit w' z)
    have hr_last : rule z false (x || y) = rule z x y := by dsimp only [rule]; simp
    rw [hr_last]
    cases x
    · simp
    · cases z
      · have hr2 : rule false true y = true := by dsimp only [rule]; simp
        rw [hr2, coneApex_east_or m _ (rule (lastBit w') false true) true, coneApex_east_or m _ (rule (lastBit w') false false) true]
        simp
      · have hr1 : rule (lastBit w') true true = rule (lastBit w') true false := by dsimp only [rule]; simp
        rw [hr1]

private theorem flipCoord_last : forall (L : Nat) (w : Fin (2 ^ L)) (b : Bool),
    flipCoord ⟨L, Nat.lt_succ_self L⟩ (appendBit w b) = appendBit w (!b)
  | 0, w, b => by have hw0 : w = ⟨0, by decide⟩ := Fin.ext (by have := w.isLt; omega); rw [hw0]; cases b <;> decide
  | L + 1, w, b => by
    have hw : w = prependBit (headBit w) (edgeDst w) := (prepend_head_edgeDst w).symm
    conv => lhs; rw [hw]
    rw [← prepend_append_comm]; dsimp only [flipCoord]
    rw [headBit_prepend, edgeDst_prepend, flipCoord_last L (edgeDst w) b, prepend_append_comm, ← hw]

private theorem flipCoord_penult : forall (L : Nat) (w : Fin (2 ^ L)) (a b : Bool),
    flipCoord ⟨L, by omega⟩ (appendBit (appendBit w a) b) = appendBit (appendBit w (!a)) b
  | 0, w, a, b => by have hw0 : w = ⟨0, by decide⟩ := Fin.ext (by have := w.isLt; omega); rw [hw0]; cases a <;> cases b <;> decide
  | L + 1, w, a, b => by
    have hw : w = prependBit (headBit w) (edgeDst w) := (prepend_head_edgeDst w).symm
    conv => lhs; rw [hw]
    rw [← prepend_append_comm, ← prepend_append_comm]; dsimp only [flipCoord]
    rw [headBit_prepend, edgeDst_prepend, flipCoord_penult L (edgeDst w) a b, prepend_append_comm, prepend_append_comm, ← hw]

private def NoDup {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

private def allPow2 : (k : Nat) -> List (Fin (2 ^ k))
  | 0 => [⟨0, by decide⟩]
  | k + 1 => (allPow2 k).map (prependBit false) ++ (allPow2 k).map (prependBit true)

private theorem countPow2_eq_filter : forall (k : Nat) (r : Fin (2 ^ k) -> Bool),
    countPow2 k r = ((allPow2 k).filter r).length
  | 0, r => by dsimp only [countPow2, allPow2, List.filter]; cases r ⟨0, by decide⟩ <;> rfl
  | k + 1, r => by
    dsimp only [countPow2, allPow2]
    rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
    rw [countPow2_eq_filter k, countPow2_eq_filter k]; rfl

private theorem mem_allPow2 : forall (k : Nat) (x : Fin (2 ^ k)), x ∈ allPow2 k
  | 0, x => by have hx : x = ⟨0, by decide⟩ := Fin.ext (by have := x.isLt; omega); rw [hx]; exact List.mem_cons_self
  | k + 1, x => by
    rw [← prepend_head_edgeDst x]; dsimp only [allPow2]
    cases headBit x
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨edgeDst x, mem_allPow2 k _, rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨edgeDst x, mem_allPow2 k _, rfl⟩))

private theorem noDup_map_inj {α β : Type} {f : α -> β} (hinj : forall a b, f a = f b -> a = b) :
    forall {xs : List α}, NoDup xs -> NoDup (xs.map f)
  | [], _ => trivial
  | x :: xs, ⟨hnx, hnd⟩ => ⟨fun hm => by rcases List.mem_map.mp hm with ⟨y, hy, heq⟩; exact hnx (hinj y x heq ▸ hy), noDup_map_inj hinj hnd⟩

private theorem noDup_append {α : Type} : forall {xs ys : List α}, NoDup xs -> NoDup ys -> (forall x, x ∈ xs -> x ∉ ys) -> NoDup (xs ++ ys)
  | [], _, _, hndy, _ => hndy
  | x :: xs, ys, ⟨hnx, hndx⟩, hndy, hdisj => by
    refine ⟨?_, noDup_append hndx hndy (fun z hz => hdisj z (List.mem_cons_of_mem x hz))⟩
    intro hm; rcases List.mem_append.mp hm with h1 | h2
    · exact hnx h1
    · exact hdisj x List.mem_cons_self h2

private theorem noDup_allPow2 : forall k : Nat, NoDup (allPow2 k)
  | 0 => ⟨(fun h => by nomatch h), trivial⟩
  | k + 1 => by
    dsimp only [allPow2]
    refine noDup_append (noDup_map_inj (fun a b h => by have := congrArg edgeDst h; rwa [edgeDst_prepend, edgeDst_prepend] at this) (noDup_allPow2 k))
      (noDup_map_inj (fun a b h => by have := congrArg edgeDst h; rwa [edgeDst_prepend, edgeDst_prepend] at this) (noDup_allPow2 k)) (fun x hx hy => ?_)
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨b, _, heq⟩
    have hh := congrArg headBit heq; rw [headBit_prepend, headBit_prepend] at hh; nomatch hh

private theorem noDup_filter {α : Type} (p : α -> Bool) : forall {xs : List α}, NoDup xs -> NoDup (xs.filter p)
  | [], _ => trivial
  | x :: xs, ⟨hnx, hnd⟩ => by
    dsimp only [List.filter]; cases p x
    · exact noDup_filter p hnd
    · exact ⟨fun hm => hnx (List.mem_filter.mp hm).1, noDup_filter p hnd⟩

private theorem filter_neq_len_lt {α : Type} [DecidableEq α] :
    forall {ys : List α} {x : α}, x ∈ ys -> (ys.filter (fun z => !decide (z = x))).length < ys.length
  | [], _, h => nomatch h
  | y :: ys, x, hmem => by
    by_cases hyx : y = x
    · subst hyx; simp only [List.filter, decide_true, Bool.not_true, List.length]
      have hle : forall ws : List α, (ws.filter (fun z => !decide (z = y))).length ≤ ws.length := by
        intro ws; induction ws with | nil => simp | cons w _ ih => dsimp only [List.filter]; cases !decide (w = y) <;> dsimp only [List.length] <;> omega
      have := hle ys; omega
    · rcases List.mem_cons.mp hmem with rfl | hm
      · exact absurd rfl hyx
      · simp only [List.filter, decide_eq_false hyx, Bool.not_false, List.length]; have := filter_neq_len_lt hm; omega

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

private theorem countPow2_bij {k : Nat} (p q : Fin (2 ^ k) -> Bool)
    (fwd inv : Fin (2 ^ k) -> Fin (2 ^ k))
    (hleft : forall x, inv (fwd x) = x) (hright : forall y, fwd (inv y) = y)
    (hpq : forall x, p x = q (fwd x)) : countPow2 k p = countPow2 k q := by
  rw [countPow2_eq_filter k p, countPow2_eq_filter k q]
  let lp := (allPow2 k).filter p
  let lq := (allPow2 k).filter q
  have h1 : (lp.map fwd).length ≤ lq.length :=
    noDup_subset_len_le _ _ (noDup_map_inj (fun a b h => by rw [← hleft a, ← hleft b, h]) (noDup_filter p (noDup_allPow2 k))) (fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact List.mem_filter.mpr ⟨mem_allPow2 k _, by rw [← hpq x]; exact (List.mem_filter.mp hx).2⟩)
  have h2 : (lq.map inv).length ≤ lp.length :=
    noDup_subset_len_le _ _ (noDup_map_inj (fun a b h => by rw [← hright a, ← hright b, h]) (noDup_filter q (noDup_allPow2 k))) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact List.mem_filter.mpr ⟨mem_allPow2 k _, by rw [hpq (inv y), hright y]; exact (List.mem_filter.mp hy).2⟩)
  rw [List.length_map] at h1 h2; dsimp only [lp, lq] at h1 h2; omega

private theorem rule_not_left (a b c : Bool) : rule (!a) b c = !(rule a b c) := by
  dsimp only [rule]; cases a <;> cases (b || c) <;> rfl

private theorem coneApex_flipWest : forall (t : Nat) (u : Fin (2 ^ (2 * t + 1))),
    coneApex t (flipCoord ⟨0, by omega⟩ u) = !(coneApex t u)
  | 0, u => by dsimp only [coneApex, flipCoord]; rw [headBit_prepend]
  | t + 1, u => by
    have hstep : forall (m : Nat) (v : Fin (2 ^ (m + 3))),
        spatialStepWord (m + 1) (flipCoord ⟨0, by omega⟩ v) = flipCoord ⟨0, by omega⟩ (spatialStepWord (m + 1) v) := by
      intro m v; dsimp only [spatialStepWord, flipCoord]
      rw [headBit_prepend, edgeDst_prepend, headBit_prepend, edgeDst_prepend, rule_not_left]
    dsimp only [coneApex]; rw [hstep (2 * t) u, coneApex_flipWest t]

/-- Eastern OR-collapse (`coneApex (m + 1) (w, x, y) = coneApex (m + 1) (w, false, x || y)`),
exact two-coordinate eastern symmetry, exact penultimate and easternmost influence formulas
`I_{2m + 1} = I_{2m + 2} = 2 ^ (m + 2)`, and sharp total influence `>= 2 ^ (2m + 3) + 2 ^ (m + 3)`
(tight with equality `16 = 16` at `m = 0`). -/
theorem eastern_or_collapse_and_penultimate_influence_law (m : Nat) :
    (forall (w : Fin (2 ^ (2 * m + 1))) (x y : Bool),
      coneApex (m + 1) (appendBit (appendBit w x) y) = coneApex (m + 1) (appendBit (appendBit w false) (x || y)) ∧
      coneApex (m + 1) (appendBit (appendBit w x) y) = coneApex (m + 1) (appendBit (appendBit w y) x)) ∧
    coordInfluence (2 * m + 3) (coneApex (m + 1)) ⟨2 * m + 2, by omega⟩ = 2 ^ (m + 2) ∧
    coordInfluence (2 * m + 3) (coneApex (m + 1)) ⟨2 * m + 1, by omega⟩ = 2 ^ (m + 2) ∧
    2 ^ (2 * m + 3) + 2 ^ (m + 3) ≤ totalInfluence (2 * m + 3) (coneApex (m + 1)) ∧
    totalInfluence 3 (coneApex 1) = 16 := by
  have hsym : forall (w : Fin (2 ^ (2 * m + 1))) (x y : Bool),
      coneApex (m + 1) (appendBit (appendBit w x) y) = coneApex (m + 1) (appendBit (appendBit w y) x) :=
    fun w x y => by rw [coneApex_east_or m w x y, coneApex_east_or m w y x, Bool.or_comm]
  -- Prove easternmost influence E(k) = 2 ^ (k + 2) for all k : Nat by induction on k:
  have heast_all : forall k : Nat, coordInfluence (2 * k + 3) (coneApex (k + 1)) ⟨2 * k + 2, by omega⟩ = 2 ^ (k + 2) := by
    intro k; induction k with
    | zero => decide
    | succ v ih =>
      change countPow2 ((2 * v + 4) + 1) (fun u => decide (coneApex (v + 2) (flipCoord ⟨2 * v + 4, by omega⟩ u) ≠ coneApex (v + 2) u)) = 2 ^ (v + 1 + 2)
      rw [countPow2_append (2 * v + 4), countPow2_append (2 * v + 3), countPow2_append (2 * v + 3)]
      have hx_true_0 : countPow2 (2 * v + 3) (fun w => decide (coneApex (v + 2) (flipCoord ⟨2 * v + 4, by omega⟩ (appendBit (appendBit w true) false)) ≠ coneApex (v + 2) (appendBit (appendBit w true) false))) = 0 := by
        have hfn : (fun w : Fin (2 ^ (2 * v + 3)) => decide (coneApex (v + 2) (flipCoord ⟨2 * v + 4, by omega⟩ (appendBit (appendBit w true) false)) ≠ coneApex (v + 2) (appendBit (appendBit w true) false))) = (fun _ => false) := by
          funext w; rw [flipCoord_last (2 * v + 4) (appendBit w true) false, Bool.not_false]
          rw [coneApex_east_or (v + 1) w true true, coneApex_east_or (v + 1) w true false]; simp
        rw [hfn]; clear hfn; generalize 2 * v + 3 = K; induction K with | zero => rfl | succ d ihd => dsimp only [countPow2]; omega
      have hx_true_1 : countPow2 (2 * v + 3) (fun w => decide (coneApex (v + 2) (flipCoord ⟨2 * v + 4, by omega⟩ (appendBit (appendBit w true) true)) ≠ coneApex (v + 2) (appendBit (appendBit w true) true))) = 0 := by
        have hfn : (fun w : Fin (2 ^ (2 * v + 3)) => decide (coneApex (v + 2) (flipCoord ⟨2 * v + 4, by omega⟩ (appendBit (appendBit w true) true)) ≠ coneApex (v + 2) (appendBit (appendBit w true) true))) = (fun _ => false) := by
          funext w; rw [flipCoord_last (2 * v + 4) (appendBit w true) true, Bool.not_true]
          rw [coneApex_east_or (v + 1) w true false, coneApex_east_or (v + 1) w true true]; simp
        rw [hfn]; clear hfn; generalize 2 * v + 3 = K; induction K with | zero => rfl | succ d ihd => dsimp only [countPow2]; omega
      rw [hx_true_0, hx_true_1]
      let predW : Fin (2 ^ (2 * v + 3)) -> Bool := fun w =>
        decide (coneApex (v + 2) (appendBit (appendBit w false) true) ≠ coneApex (v + 2) (appendBit (appendBit w false) false))
      have hf00 : (fun w : Fin (2 ^ (2 * v + 3)) => decide (coneApex (v + 2) (flipCoord ⟨2 * v + 4, by omega⟩ (appendBit (appendBit w false) false)) ≠ coneApex (v + 2) (appendBit (appendBit w false) false))) = predW := by
        funext w; rw [flipCoord_last (2 * v + 4) (appendBit w false) false]; rfl
      have hf01 : (fun w : Fin (2 ^ (2 * v + 3)) => decide (coneApex (v + 2) (flipCoord ⟨2 * v + 4, by omega⟩ (appendBit (appendBit w false) true)) ≠ coneApex (v + 2) (appendBit (appendBit w false) true))) = predW := by
        funext w; rw [flipCoord_last (2 * v + 4) (appendBit w false) true, Bool.not_true]; dsimp only [predW]
        cases coneApex (v + 2) (appendBit (appendBit w false) false) <;> cases coneApex (v + 2) (appendBit (appendBit w false) true) <;> rfl
      rw [hf00, hf01]
      dsimp only [predW]; rw [countPow2_append (2 * v + 2)]
      let predPrev : Fin (2 ^ (2 * v + 2)) -> Bool := fun vp =>
        decide (coneApex (v + 1) (appendBit vp true) ≠ coneApex (v + 1) (appendBit vp false))
      have hih_split : coordInfluence (2 * v + 3) (coneApex (v + 1)) ⟨2 * v + 2, by omega⟩ = 2 * countPow2 (2 * v + 2) predPrev := by
        dsimp only [coordInfluence]; rw [countPow2_append (2 * v + 2)]
        have hp0 : (fun vp : Fin (2 ^ (2 * v + 2)) => decide (coneApex (v + 1) (flipCoord ⟨2 * v + 2, by omega⟩ (appendBit vp false)) ≠ coneApex (v + 1) (appendBit vp false))) = predPrev := by
          funext vp; rw [flipCoord_last (2 * v + 2) vp false]; rfl
        have hp1 : (fun vp : Fin (2 ^ (2 * v + 2)) => decide (coneApex (v + 1) (flipCoord ⟨2 * v + 2, by omega⟩ (appendBit vp true)) ≠ coneApex (v + 1) (appendBit vp true))) = predPrev := by
          funext vp; rw [flipCoord_last (2 * v + 2) vp true, Bool.not_true]; dsimp only [predPrev]
          cases coneApex (v + 1) (appendBit vp false) <;> cases coneApex (v + 1) (appendBit vp true) <;> rfl
        rw [hp0, hp1]; omega
      have hz_bij : forall z : Bool,
          countPow2 (2 * v + 2) (fun w' => decide (coneApex (v + 2) (appendBit (appendBit (appendBit w' z) false) true) ≠ coneApex (v + 2) (appendBit (appendBit (appendBit w' z) false) false))) =
            countPow2 (2 * v + 2) predPrev := fun z => by
        let s_z : Fin (2 ^ 2) := prependBit z (prependBit false (⟨0, by decide⟩ : Fin (2 ^ 0)))
        let fwd_z : Fin (2 ^ (2 * v + 2)) -> Fin (2 ^ (2 * v + 2)) := fun w' =>
          spatialStepWord (2 * v + 2) (appendBit (appendBit w' z) false)
        let inv_z : Fin (2 ^ (2 * v + 2)) -> Fin (2 ^ (2 * v + 2)) := fun vp =>
          edgeSrc (edgeSrc (westStripLift (2 * v + 2) vp s_z))
        refine countPow2_bij _ predPrev fwd_z inv_z (fun w' => ?_) (fun vp => ?_) (fun w' => ?_)
        · dsimp only [inv_z, fwd_z]
          have he : eastTwoBits (2 * v + 2) (appendBit (appendBit w' z) false) = s_z := eastTwoBits_append2 (2 * v + 2) w' z false
          rw [← he, westStripLift_eastTwoBits (2 * v + 2) rfl, edgeSrc_append, edgeSrc_append]
        · dsimp only [fwd_z, inv_z]
          let u := westStripLift (2 * v + 2) vp s_z
          have he_u : eastTwoBits (2 * v + 2) u = s_z := by
            have hrec : forall (L : Nat) (x : Fin (2 ^ L)) (s : Fin (2 ^ 2)), eastTwoBits L (westStripLift L x s) = s := by
              intro L; induction L with | zero => intros; rfl | succ d ihd => intro x s; dsimp only [westStripLift, eastTwoBits]; rw [edgeDst_prepend, ihd]
            exact hrec (2 * v + 2) vp s_z
          have hu_exp : u = appendBit (appendBit (edgeSrc (edgeSrc u)) (lastBit (edgeSrc u))) (lastBit u) := by
            rw [append_src_last (edgeSrc u), append_src_last u]
          rw [hu_exp, eastTwoBits_append2] at he_u
          have hz1 : lastBit (edgeSrc u) = z := by have h := congrArg headBit he_u; rwa [headBit_prepend, headBit_prepend] at h
          have hz0 : lastBit u = false := by have h := congrArg (fun q => headBit (edgeDst q)) he_u; rwa [edgeDst_prepend, headBit_prepend, edgeDst_prepend, headBit_prepend] at h
          have hu_eq : appendBit (appendBit (edgeSrc (edgeSrc u)) z) false = u := by rw [← hz1, ← hz0, ← hu_exp]
          dsimp only [u] at hu_eq ⊢; rw [hu_eq, spatialStepWord_westStripLift]
        · change decide (coneApex (v + 1) (spatialStepWord ((2 * v + 2) + 1) (appendBit (appendBit (appendBit w' z) false) true)) ≠
              coneApex (v + 1) (spatialStepWord ((2 * v + 2) + 1) (appendBit (appendBit (appendBit w' z) false) false))) = predPrev (fwd_z w')
          dsimp only [predPrev, fwd_z]
          rw [spatialStepWord_append1 (2 * v + 2) (appendBit (appendBit w' z) false) true]
          rw [spatialStepWord_append1 (2 * v + 2) (appendBit (appendBit w' z) false) false]
          rw [edgeSrc_append, lastBit_append, lastBit_append]
          cases z
          · have r1 : rule false false true = true := rfl; have r0 : rule false false false = false := rfl
            rw [r1, r0]
          · have r1 : rule true false true = false := rfl; have r0 : rule true false false = true := rfl
            rw [r1, r0]
            cases coneApex (v + 1) (appendBit (spatialStepWord (2 * v + 2) (appendBit (appendBit w' true) false)) false) <;>
              cases coneApex (v + 1) (appendBit (spatialStepWord (2 * v + 2) (appendBit (appendBit w' true) false)) true) <;> rfl
      rw [hz_bij false, hz_bij true]; rw [hih_split] at ih
      rw [show 2 ^ (v + 1 + 2) = 2 * 2 ^ (v + 2) by rw [Nat.pow_succ]; omega]; omega
  have hpenult : coordInfluence (2 * m + 3) (coneApex (m + 1)) ⟨2 * m + 1, by omega⟩ = 2 ^ (m + 2) := by
    rw [← heast_all m]; dsimp only [coordInfluence]
    let swap2 : Fin (2 ^ (2 * m + 3)) -> Fin (2 ^ (2 * m + 3)) := fun u =>
      appendBit (appendBit (edgeSrc (edgeSrc u)) (lastBit u)) (lastBit (edgeSrc u))
    have hswap_inv : forall u : Fin (2 ^ (2 * m + 3)), swap2 (swap2 u) = u := fun u => by
      dsimp only [swap2]; rw [edgeSrc_append, edgeSrc_append, lastBit_append, lastBit_append, append_src_last, append_src_last]
    refine countPow2_bij _ _ swap2 swap2 hswap_inv hswap_inv (fun u => ?_)
    let w := edgeSrc (edgeSrc u); let x := lastBit (edgeSrc u); let y := lastBit u
    have hu : u = appendBit (appendBit w x) y := by dsimp only [w, x, y]; rw [append_src_last, append_src_last]
    have hsu : swap2 u = appendBit (appendBit w y) x := rfl
    rw [hsu, hu, flipCoord_penult (2 * m + 1) w x y, flipCoord_last (2 * m + 2) (appendBit w y) x]
    rw [hsym w (!x) y, hsym w x y]
  have hwest : coordInfluence (2 * m + 3) (coneApex (m + 1)) ⟨0, by omega⟩ = 2 ^ (2 * m + 3) := by
    dsimp only [coordInfluence]
    have hall1 : (fun u : Fin (2 ^ (2 * m + 3)) => decide (coneApex (m + 1) (flipCoord ⟨0, by omega⟩ u) ≠ coneApex (m + 1) u)) = (fun _ => true) := by
      funext u; rw [coneApex_flipWest (m + 1) u]; cases coneApex (m + 1) u <;> rfl
    have hc := countPow2_compl (2 * m + 3) (fun _ => true)
    have hc0 : countPow2 (2 * m + 3) (fun _ => !true) = 0 := by
      generalize 2 * m + 3 = K; induction K with | zero => rfl | succ d ih => dsimp only [countPow2]; omega
    rw [hall1]; omega
  have htot_ge : 2 ^ (2 * m + 3) + 2 ^ (m + 3) ≤ totalInfluence (2 * m + 3) (coneApex (m + 1)) := by
    have hpeel : forall (K : Nat) (g : Fin (K + 1) -> Nat),
        sumCoordsNat (K + 1) g = sumCoordsNat K (fun j => g ⟨j.val, by omega⟩) + g ⟨K, by omega⟩ := by
      intro K; induction K with
      | zero => intro g; dsimp only [sumCoordsNat]; omega
      | succ u ihp =>
        intro g
        change g ⟨0, Nat.succ_pos (u + 1)⟩ + sumCoordsNat (u + 1) (fun j : Fin (u + 1) => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
          (g ⟨0, Nat.succ_pos (u + 1)⟩ + sumCoordsNat u (fun j : Fin u => g ⟨j.val + 1, by omega⟩)) + g ⟨u + 1, by omega⟩
        have hs : sumCoordsNat (u + 1) (fun j : Fin (u + 1) => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) =
            sumCoordsNat u (fun j : Fin u => g ⟨j.val + 1, by omega⟩) + g ⟨u + 1, by omega⟩ :=
          ihp (fun j : Fin (u + 1) => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        rw [hs]; omega
    dsimp only [totalInfluence]
    let g := coordInfluence (2 * m + 3) (coneApex (m + 1))
    have hsum3 : g ⟨0, by omega⟩ + g ⟨2 * m + 1, by omega⟩ + g ⟨2 * m + 2, by omega⟩ ≤ sumCoordsNat (2 * m + 3) g := by
      rw [hpeel (2 * m + 2) g, hpeel (2 * m + 1) (fun j : Fin (2 * m + 2) => g ⟨j.val, by omega⟩)]
      dsimp only [sumCoordsNat]; omega
    dsimp only [g] at hsum3
    rw [hwest, hpenult, heast_all m] at hsum3
    have h2pow : 2 ^ (m + 3) = 2 ^ (m + 2) + 2 ^ (m + 2) := by rw [Nat.pow_succ]; omega
    omega
  exact ⟨fun w x y => ⟨coneApex_east_or m w x y, hsym w x y⟩, heast_all m, hpenult, htot_ge, by decide⟩

/-! ### 4. Exponential High-Degree Walsh Weight & Strict Sub-Dictator Noise Decay -/

def highDegreeEnergy (L : Nat) (f : Fin (2 ^ L) -> Bool) : Int :=
  sumPow2 L (fun w => if 2 ≤ hammingWeight L w then walshCoeff L f w * walshCoeff L f w else 0)

private theorem coneApex_walsh_zero (t : Nat) :
    walshCoeff (2 * t + 1) (coneApex t) ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ = 0 := by
  have hpre0 : prependBit false (⟨0, Nat.two_pow_pos (2 * t)⟩ : Fin (2 ^ (2 * t))) = ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ := Fin.ext rfl
  rw [← hpre0]; dsimp only [walshCoeff]; rw [headBit_prepend, edgeDst_prepend]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hanti : forall (k : Nat) (g : Fin (2 ^ k) -> Bool) (w : Fin (2 ^ k)),
      walshCoeff k (fun u => !(g u)) w = -(walshCoeff k g w) := by
    intro k; induction k with
    | zero => intro g _; dsimp only [walshCoeff, pm1]; simp; by_cases h : g 0 = true <;> simp [h]
    | succ d ih =>
      intro g w; dsimp only [walshCoeff]
      rw [ih (fun u => g (prependBit false u)), ih (fun u => g (prependBit true u))]
      cases headBit w <;> simp <;> omega
  have hf1_eq : (fun u : Fin (2 ^ (2 * t)) => coneApex t (prependBit true u)) = (fun u => !(coneApex t (prependBit false u))) := by
    funext u
    have hfw := coneApex_flipWest t (prependBit false u)
    dsimp only [flipCoord] at hfw; rw [headBit_prepend, edgeDst_prepend] at hfw; exact hfw
  rw [hf1_eq, hanti]; omega

/-- Exponential high-degree (`|w| >= 2`) Walsh spectral weight of `coneApex (m + 1)`
`(2 * (m + 1)) * highDegreeEnergy >= 2 ^ (3 * m + 6)` and strict sub-dictator noise decay
at every positive noise weight `0 < b <= a`. -/
theorem high_degree_spectral_weight_and_strict_noise_decay (m : Nat) :
    ((2 ^ (3 * m + 6) : Nat) : Int) ≤
      ((2 * (m + 1) : Nat) : Int) * highDegreeEnergy (2 * m + 3) (coneApex (m + 1)) ∧
    (forall a b : Int, 0 ≤ b -> b ≤ a ->
      ((2 ^ (2 * m + 3) : Nat) : Int) * noiseCorrSum (2 * m + 3) a b (coneApex (m + 1)) ≤
        (a - b) * powInt (a + b) (2 * m + 2) * ((4 ^ (2 * m + 3) : Nat) : Int) -
        2 * b * (a - b) * powInt (a + b) (2 * m + 1) * highDegreeEnergy (2 * m + 3) (coneApex (m + 1))) := by
  let L := 2 * m + 3
  let f : Fin (2 ^ L) -> Bool := coneApex (m + 1)
  have hbal0 : walshCoeff L f ⟨0, Nat.two_pow_pos L⟩ = 0 := coneApex_walsh_zero (m + 1)
  have hfi := (fourier_total_influence_and_hypercube_poincare L f).1
  have hp := parseval_walsh L f
  have htot_ge : 2 ^ L + 2 ^ (m + 3) ≤ totalInfluence L f := (eastern_or_collapse_and_penultimate_influence_law m).2.2.2.1
  have hpt1 : sumPow2 L (fun w => (((hammingWeight L w : Nat) : Int) - 1) * (walshCoeff L f w * walshCoeff L f w)) ≤
      ((2 * (m + 1) : Nat) : Int) * highDegreeEnergy L f := by
    dsimp only [highDegreeEnergy]; rw [← sumPow2_const_mul]
    refine sumPow2_le L (fun w => ?_)
    rcases hhw : hammingWeight L w with _ | _ | d
    · have hw0 := (hammingWeight_eq_zero_iff L w).mp hhw; rw [hw0, hbal0]; simp
    · simp
    · have hd_le : d + 2 ≤ L := by rw [← hhw]; exact hammingWeight_le L w
      have hcoef : ((d + 2 : Nat) : Int) - 1 ≤ ((2 * (m + 1) : Nat) : Int) := by dsimp only [L] at hd_le; omega
      simp only [show 2 ≤ d + 2 by omega, ↓reduceIte]
      exact Int.mul_le_mul hcoef (Int.le_refl _) (sq_nonneg _) (by omega)
  have hexpand1 : sumPow2 L (fun w => (((hammingWeight L w : Nat) : Int) - 1) * (walshCoeff L f w * walshCoeff L f w)) =
      ((2 ^ L : Nat) : Int) * ((totalInfluence L f : Nat) : Int) - ((4 ^ L : Nat) : Int) := by
    have hfn : (fun w => (((hammingWeight L w : Nat) : Int) - 1) * (walshCoeff L f w * walshCoeff L f w)) =
        (fun w => ((hammingWeight L w : Nat) : Int) * (walshCoeff L f w * walshCoeff L f w) - walshCoeff L f w * walshCoeff L f w) := by
      funext w; rw [Int.sub_mul, Int.one_mul]
    rw [hfn, sumPow2_sub, hfi, hp]
  have hlower_nat : 2 ^ (3 * m + 6) + 4 ^ L ≤ 2 ^ L * totalInfluence L f := by
    have hmul := Nat.mul_le_mul_left (2 ^ L) htot_ge
    have h4L : 2 ^ L * 2 ^ L = 4 ^ L := (four_pow_eq_mul_self L).symm
    have h3m6 : 2 ^ L * 2 ^ (m + 3) = 2 ^ (3 * m + 6) := by dsimp only [L]; rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.mul_add, h4L, h3m6] at hmul; omega
  have hlower_int : ((2 ^ (3 * m + 6) : Nat) : Int) ≤ ((2 ^ L : Nat) : Int) * ((totalInfluence L f : Nat) : Int) - ((4 ^ L : Nat) : Int) := by
    have hcast : ((2 ^ (3 * m + 6) : Nat) : Int) + ((4 ^ L : Nat) : Int) ≤ ((2 ^ L : Nat) : Int) * ((totalInfluence L f : Nat) : Int) := by
      rw [← int_ofNat_mul]; exact Int.ofNat_le.mpr (by omega)
    omega
  have h_part1 : ((2 ^ (3 * m + 6) : Nat) : Int) ≤ ((2 * (m + 1) : Nat) : Int) * highDegreeEnergy L f := by omega
  refine ⟨h_part1, fun a b hb0 hba => ?_⟩
  rw [(bonami_beckner_odonnell_noise_stability.1 L a b f)]
  have h_rhs_eq : (a - b) * powInt (a + b) (2 * m + 2) * ((4 ^ L : Nat) : Int) -
      2 * b * (a - b) * powInt (a + b) (2 * m + 1) * highDegreeEnergy L f =
      sumPow2 L (fun w => ((a - b) * powInt (a + b) (2 * m + 2) * (walshCoeff L f w * walshCoeff L f w)) -
        (2 * b * (a - b) * powInt (a + b) (2 * m + 1) * (if 2 ≤ hammingWeight L w then walshCoeff L f w * walshCoeff L f w else 0))) := by
    rw [sumPow2_sub, sumPow2_const_mul, sumPow2_const_mul, hp]; rfl
  dsimp only [L, f] at h_rhs_eq ⊢; rw [h_rhs_eq]; dsimp only [spectralNoisePoly]
  refine sumPow2_le (2 * m + 3) (fun w => ?_)
  rcases hhw : hammingWeight (2 * m + 3) w with _ | _ | d
  · have hw0 := (hammingWeight_eq_zero_iff (2 * m + 3) w).mp hhw; rw [hw0, hbal0]; simp
  · simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte, Int.mul_zero, Int.sub_zero, show 2 * m + 3 - 1 = 2 * m + 2 by omega]
    have hp1 : powInt (a - b) 1 = a - b := Int.mul_one (a - b); rw [hp1]; exact Int.le_refl _
  · simp only [show 2 ≤ d + 2 by omega, ↓reduceIte]
    have hd_le : d + 2 ≤ 2 * m + 3 := by rw [← hhw]; exact hammingWeight_le (2 * m + 3) w
    have htr := powInt_trade_le (p := a - b) (q := a + b) (by omega) (by omega) d (2 * m + 3 - (d + 2))
    have htr2 : powInt (a - b) (d + 2) * powInt (a + b) (2 * m + 3 - (d + 2)) ≤
        ((a - b) * (a - b)) * powInt (a + b) (2 * m + 1) := by
      have h1 : powInt (a - b) (d + 2) * powInt (a + b) (2 * m + 3 - (d + 2)) = (a - b) * (powInt (a - b) (d + 1) * powInt (a + b) (2 * m + 3 - (d + 2))) := by
        change ((a - b) * powInt (a - b) (d + 1)) * _ = _; rw [Int.mul_assoc]
      have h2 := Int.mul_le_mul (Int.le_refl (a - b)) htr (Int.mul_nonneg (powInt_nonneg (by omega) _) (powInt_nonneg (by omega) _)) (by omega)
      have hp1 : powInt (a - b) 1 = a - b := Int.mul_one (a - b)
      rw [show d + (2 * m + 3 - (d + 2)) = 2 * m + 1 by omega, hp1] at h2
      rw [h1, Int.mul_assoc (a - b) (a - b)]; exact h2
    have halg_coef : ((a - b) * (a - b)) * powInt (a + b) (2 * m + 1) =
        (a - b) * powInt (a + b) (2 * m + 2) - 2 * b * (a - b) * powInt (a + b) (2 * m + 1) := by
      have hp_step : powInt (a + b) (2 * m + 2) = (a + b) * powInt (a + b) (2 * m + 1) := rfl
      rw [hp_step, ← Int.mul_assoc (a - b) (a + b) (powInt (a + b) (2 * m + 1)), ← Int.sub_mul]
      congr 1
      have hd1 : (a - b) * (a - b) = (a - b) * a - (a - b) * b := Int.mul_sub (a - b) a b
      have hd2 : (a - b) * (a + b) = (a - b) * a + (a - b) * b := Int.mul_add (a - b) a b
      have hd3 : 2 * b * (a - b) = (a - b) * b + (a - b) * b := by
        rw [Int.mul_assoc 2 b (a - b), Int.mul_comm b (a - b)]; omega
      rw [hd1, hd2, hd3]; omega
    rw [halg_coef] at htr2
    rw [← Int.sub_mul]
    exact Int.mul_le_mul htr2 (Int.le_refl _) (sq_nonneg _) (by rw [← halg_coef]; exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (powInt_nonneg (by omega) _))

/-! ### 5. Pointwise Sensitivity Conservation & Rule 30 Lightcone Sensitivity Bounds -/

def pointSensitivity (L : Nat) (f : Fin (2 ^ L) -> Bool) (u : Fin (2 ^ L)) : Nat :=
  sumCoordsNat L (fun j => if decide (f (flipCoord j u) ≠ f u) then 1 else 0)

def sumPow2Nat : (L : Nat) -> (Fin (2 ^ L) -> Nat) -> Nat
  | 0, g => g ⟨0, by decide⟩
  | L + 1, g => sumPow2Nat L (fun u => g (prependBit false u)) + sumPow2Nat L (fun u => g (prependBit true u))

private theorem sumPow2Nat_zero : forall L : Nat, sumPow2Nat L (fun _ => 0) = 0
  | 0 => rfl
  | L + 1 => by dsimp only [sumPow2Nat]; rw [sumPow2Nat_zero L]

private theorem sumPow2Nat_add : forall (L : Nat) (f g : Fin (2 ^ L) -> Nat),
    sumPow2Nat L (fun u => f u + g u) = sumPow2Nat L f + sumPow2Nat L g
  | 0, _, _ => rfl
  | L + 1, f, g => by dsimp only [sumPow2Nat]; rw [sumPow2Nat_add L, sumPow2Nat_add L]; omega

private theorem sumPow2Nat_comm : forall (K L : Nat) (F : Fin K -> Fin (2 ^ L) -> Nat),
    sumCoordsNat K (fun j => sumPow2Nat L (fun u => F j u)) = sumPow2Nat L (fun u => sumCoordsNat K (fun j => F j u))
  | 0, L, _ => by dsimp only [sumCoordsNat]; exact (sumPow2Nat_zero L).symm
  | m + 1, L, F => by dsimp only [sumCoordsNat]; rw [sumPow2Nat_comm m L, ← sumPow2Nat_add]

/-- Pointwise sensitivity double-counting `sum_u pointSensitivity L f u = totalInfluence L f`,
universal minimum sensitivity `>= 1` at every vertex of `coneApex t`, existence of a vertex
with sensitivity `>= 2` for every `t = m + 1 >= 1`, and exact full sensitivity `3` at `0` for `t = 1`. -/
theorem pointwise_sensitivity_conservation_and_cone_bounds :
    (forall (L : Nat) (f : Fin (2 ^ L) -> Bool),
      sumPow2Nat L (pointSensitivity L f) = totalInfluence L f) ∧
    (forall (t : Nat) (u : Fin (2 ^ (2 * t + 1))),
      1 ≤ pointSensitivity (2 * t + 1) (coneApex t) u) ∧
    (forall m : Nat, exists u : Fin (2 ^ (2 * m + 3)),
      2 ≤ pointSensitivity (2 * m + 3) (coneApex (m + 1)) u) ∧
    pointSensitivity 3 (coneApex 1) ⟨0, by decide⟩ = 3 := by
  have hcons : forall (L : Nat) (f : Fin (2 ^ L) -> Bool), sumPow2Nat L (pointSensitivity L f) = totalInfluence L f := by
    intro L f
    change sumPow2Nat L (fun u => sumCoordsNat L (fun j => if decide (f (flipCoord j u) ≠ f u) then 1 else 0)) = sumCoordsNat L (coordInfluence L f)
    rw [← sumPow2Nat_comm L L]
    have h_ind : forall (M : Nat) (q : Fin (2 ^ M) -> Bool),
        sumPow2Nat M (fun u => if q u then 1 else 0) = countPow2 M q := by
      intro M; induction M with
      | zero => intro _; rfl
      | succ d ih => intro q; dsimp only [sumPow2Nat, countPow2]; rw [ih, ih]
    have heq_fn : (fun j : Fin L => sumPow2Nat L (fun u => if decide (f (flipCoord j u) ≠ f u) then 1 else 0)) =
        coordInfluence L f := funext (fun j => h_ind L (fun u => decide (f (flipCoord j u) ≠ f u)))
    rw [heq_fn]
  refine ⟨hcons, fun t u => ?_, fun m => ?_, by decide⟩
  · dsimp only [pointSensitivity, sumCoordsNat]
    have hfw := coneApex_flipWest t u
    have hne : decide (coneApex t (flipCoord ⟨0, Nat.succ_pos (2 * t)⟩ u) ≠ coneApex t u) = true := by
      rw [hfw]; cases coneApex t u <;> decide
    rw [hne]; simp only [↓reduceIte]; omega
  · refine Classical.byContradiction fun hnone => ?_
    have hall1 : forall u : Fin (2 ^ (2 * m + 3)), pointSensitivity (2 * m + 3) (coneApex (m + 1)) u ≤ 1 := fun u =>
      Classical.byContradiction fun hgt => hnone ⟨u, by omega⟩
    have hsum_le : forall (M : Nat) (g : Fin (2 ^ M) -> Nat), (forall u, g u ≤ 1) -> sumPow2Nat M g ≤ 2 ^ M := by
      intro M; induction M with
      | zero => intro g hg; exact hg ⟨0, by decide⟩
      | succ d ih =>
        intro g hg; dsimp only [sumPow2Nat]
        have h0 := ih (fun u => g (prependBit false u)) (fun u => hg (prependBit false u))
        have h1 := ih (fun u => g (prependBit true u)) (fun u => hg (prependBit true u))
        rw [Nat.pow_succ]; omega
    have hle := hsum_le (2 * m + 3) _ hall1
    rw [hcons] at hle
    have hge := (eastern_or_collapse_and_penultimate_influence_law m).2.2.2.1
    have hp_pos := Nat.two_pow_pos (m + 3)
    omega

end Ruliology.CellularAutomata.Rule30ConeNoiseStability
