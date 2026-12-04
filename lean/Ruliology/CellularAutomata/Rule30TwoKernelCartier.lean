module

public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# Cobham `2`-kernel equivalence, Cartier-Frobenius reciprocity, and odd-period automaticity

This module formalizes Cartier operators, `2`-kernel slices, and formal power series
Cauchy multiplication over `F_2[[X]]`, proving Frobenius squaring and Cartier-Frobenius
reciprocity; proves Cobham's two-way `2`-kernel equivalence (`IsLSBAutomatic <-> HasFiniteCartierClosure`);
proves Boolean gate closure and `(T0 + P)^2` monoid automaticity for every `EventuallyPeriodic`
sequence; compiles `LSBAutomaton` to a `bitLen n + 1` Turing machine; and proves
`Problem3Robust -> ¬ HasFiniteCartierClosure center -> Problem1`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30TwoKernelCartier
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
/-! ### 0. Finite Encoding Helpers (`allFin`, `pairFin`, `unpairFin`, & Dyadic Digits) -/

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

theorem pairFin_lt {A B : Nat} (a : Fin A) (b : Fin B) : a.val * B + b.val < A * B := by
  have ha : a.val + 1 ≤ A := a.isLt
  have hb : b.val < B := b.isLt
  have hm := Nat.mul_le_mul_right B ha
  rw [Nat.add_mul, Nat.one_mul] at hm; omega

def pairFin {A B : Nat} (a : Fin A) (b : Fin B) : Fin (A * B) :=
  ⟨a.val * B + b.val, pairFin_lt a b⟩

theorem unpairFst_lt {A B : Nat} (_hB : 0 < B) (p : Fin (A * B)) : p.val / B < A := by
  have hp := p.isLt
  refine Classical.byContradiction fun hge => ?_
  have hm := Nat.mul_le_mul_right B (show A ≤ p.val / B by omega)
  have hmd := Nat.mod_add_div p.val B
  rw [Nat.mul_comm B (p.val / B)] at hmd; omega

def unpairFst {A B : Nat} (hB : 0 < B) (p : Fin (A * B)) : Fin A :=
  ⟨p.val / B, unpairFst_lt hB p⟩

def unpairSnd {A B : Nat} (hB : 0 < B) (p : Fin (A * B)) : Fin B :=
  ⟨p.val % B, Nat.mod_lt _ hB⟩

private theorem unpair_pair {A B : Nat} (hB : 0 < B) (a : Fin A) (b : Fin B) :
    unpairFst hB (pairFin a b) = a ∧ unpairSnd hB (pairFin a b) = b := by
  have u := div_mod_unique (n := a.val * B + b.val) (d := B) (q := a.val) (r := b.val) b.isLt (by rw [Nat.mul_comm]; omega)
  exact ⟨Fin.ext u.2, Fin.ext u.1⟩

private theorem pair_unpair {A B : Nat} (hB : 0 < B) (p : Fin (A * B)) :
    pairFin (unpairFst hB p) (unpairSnd hB p) = p := by
  apply Fin.ext; dsimp only [pairFin, unpairFst, unpairSnd]
  have hm := Nat.mod_add_div p.val B
  rw [Nat.mul_comm B (p.val / B)] at hm; omega

theorem appendBit_lt {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : 2 * w.val + (if b then 1 else 0) < 2 ^ (k + 1) := by
  have hw := w.isLt; rw [Nat.pow_succ]; cases b <;> simp <;> omega

def appendBit {k : Nat} (w : Fin (2 ^ k)) (b : Bool) : Fin (2 ^ (k + 1)) :=
  ⟨2 * w.val + (if b then 1 else 0), appendBit_lt w b⟩

theorem edgeSrc_lt {k : Nat} (v : Nat) (hv : v < 2 ^ (k + 1)) : v / 2 < 2 ^ k := by
  rw [Nat.pow_succ] at hv; omega

def edgeSrc {k : Nat} (e : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨e.val / 2, edgeSrc_lt e.val e.isLt⟩

def lastBit {k : Nat} (e : Fin (2 ^ (k + 1))) : Bool := decide (e.val % 2 = 1)

private theorem append_src_last_nat (v : Nat) :
    2 * (v / 2) + (if decide (v % 2 = 1) = true then 1 else 0) = v := by
  by_cases h : v % 2 = 1 <;> simp [h] <;> omega

private theorem append_src_last {k : Nat} (u : Fin (2 ^ (k + 1))) : appendBit (edgeSrc u) (lastBit u) = u := by
  apply Fin.ext; dsimp only [appendBit, edgeSrc, lastBit]; exact append_src_last_nat u.val

/-! ### 1. Cartier Operators, `2`-Kernel Slices, & Christol's `F_2[[X]]` Frobenius Reciprocity -/

def cartier0 (f : Nat -> Bool) (n : Nat) : Bool := f (2 * n)

def cartier1 (f : Nat -> Bool) (n : Nat) : Bool := f (2 * n + 1)

def cartierBit (b : Bool) (f : Nat -> Bool) : Nat -> Bool :=
  if b then cartier1 f else cartier0 f

def twoKernelSlice : (f : Nat -> Bool) -> (k : Nat) -> Fin (2 ^ k) -> (Nat -> Bool)
  | f, 0, _, n => f n
  | f, k + 1, r, n => twoKernelSlice (cartierBit (lastBit r) f) k (edgeSrc r) n

private theorem cartierBit_eval (b : Bool) (f : Nat -> Bool) (x : Nat) :
    cartierBit b f x = f (2 * x + (if b then 1 else 0)) := by
  cases b <;> rfl

theorem twoKernelSlice_eq : forall (k : Nat) (f : Nat -> Bool) (r : Fin (2 ^ k)) (n : Nat),
    twoKernelSlice f k r n = f (2 ^ k * n + r.val)
  | 0, f, r, n => by
    have hr0 : r.val = 0 := by have := r.isLt; omega
    dsimp only [twoKernelSlice]; rw [hr0, show 2 ^ 0 * n + 0 = n by omega]
  | k + 1, f, r, n => by
    dsimp only [twoKernelSlice]
    rw [twoKernelSlice_eq k (cartierBit (lastBit r) f) (edgeSrc r) n, cartierBit_eval]
    let rv := r.val
    have hr_val : 2 * (edgeSrc r).val + (if lastBit r then 1 else 0) = rv := append_src_last_nat r.val
    have hp : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have harith : 2 * (2 ^ k * n + (edgeSrc r).val) + (if lastBit r then 1 else 0) = 2 ^ (k + 1) * n + rv := by
      rw [Nat.mul_add, hp]; omega
    dsimp only [rv] at harith; rw [harith]

def fpsAdd (f g : Nat -> Bool) (n : Nat) : Bool := f n ^^ g n

def fpsShiftX (f : Nat -> Bool) : Nat -> Bool
  | 0 => false
  | n + 1 => f n

def fpsScaleSq (g : Nat -> Bool) (n : Nat) : Bool :=
  if n % 2 = 0 then g (n / 2) else false

def xorSumBool : Nat -> (Nat -> Bool) -> Bool
  | 0, _ => false
  | m + 1, h => xorSumBool m h ^^ h m

def fpsMul (f g : Nat -> Bool) (n : Nat) : Bool :=
  xorSumBool (n + 1) (fun j => f j && g (n - j))

private theorem xorSumBool_congr : forall (len : Nat) {h1 h2 : Nat -> Bool},
    (forall j : Nat, j < len -> h1 j = h2 j) -> xorSumBool len h1 = xorSumBool len h2
  | 0, _, _, _ => rfl
  | m + 1, _, _, h => by
    dsimp only [xorSumBool]
    rw [xorSumBool_congr m (fun j hj => h j (by omega)), h m (by omega)]

private theorem xorSumBool_peel_both : forall (k : Nat) (S : Nat -> Bool),
    xorSumBool (k + 2) S = ((S 0 ^^ S (k + 1)) ^^ xorSumBool k (fun j => S (j + 1)))
  | 0, S => by
    dsimp only [xorSumBool]; cases S 0 <;> cases S 1 <;> rfl
  | u + 1, S => by
    change (xorSumBool (u + 2) S ^^ S (u + 2)) = ((S 0 ^^ S (u + 2)) ^^ (xorSumBool u (fun j => S (j + 1)) ^^ S (u + 1)))
    rw [xorSumBool_peel_both u S]
    cases S 0 <;> cases S (u + 1) <;> cases S (u + 2) <;> cases xorSumBool u (fun j => S (j + 1)) <;> rfl

private theorem xorSumBool_sym_even : forall (m : Nat) (S : Nat -> Bool),
    (forall j : Nat, j ≤ 2 * m -> S (2 * m - j) = S j) -> xorSumBool (2 * m + 1) S = S m
  | 0, S, _ => by dsimp only [xorSumBool]; cases S 0 <;> rfl
  | u + 1, S, hsym => by
    have hlen : 2 * (u + 1) + 1 = (2 * u + 1) + 2 := by omega
    rw [hlen, xorSumBool_peel_both (2 * u + 1) S]
    have h0 : S (2 * u + 2) = S 0 := by
      have h := hsym 0 (by omega); rwa [show 2 * (u + 1) - 0 = 2 * u + 2 by omega] at h
    have hmid := xorSumBool_sym_even u (fun j => S (j + 1)) (fun j hj => by
      have h := hsym (j + 1) (by omega)
      rwa [show 2 * (u + 1) - (j + 1) = (2 * u - j) + 1 by omega] at h)
    rw [h0, Bool.xor_self, Bool.false_xor, hmid]

private theorem xorSumBool_sym_odd : forall (m : Nat) (S : Nat -> Bool),
    (forall j : Nat, j ≤ 2 * m + 1 -> S (2 * m + 1 - j) = S j) -> xorSumBool (2 * m + 2) S = false
  | 0, S, hsym => by
    dsimp only [xorSumBool]; have h0 := hsym 0 (by omega); simp at h0; rw [← h0]; cases S 1 <;> rfl
  | u + 1, S, hsym => by
    have hlen : 2 * (u + 1) + 2 = (2 * u + 2) + 2 := by omega
    rw [hlen, xorSumBool_peel_both (2 * u + 2) S]
    have h0 : S (2 * u + 3) = S 0 := by
      have h := hsym 0 (by omega); rwa [show 2 * (u + 1) + 1 - 0 = 2 * u + 3 by omega] at h
    have hmid := xorSumBool_sym_odd u (fun j => S (j + 1)) (fun j hj => by
      have h := hsym (j + 1) (by omega)
      rwa [show 2 * (u + 1) + 1 - (j + 1) = (2 * u + 1 - j) + 1 by omega] at h)
    rw [h0, Bool.xor_self, Bool.false_xor, hmid]

private theorem fpsMul_self_eq_scaleSq (g : Nat -> Bool) (n : Nat) :
    fpsMul g g n = fpsScaleSq g n := by
  dsimp only [fpsMul, fpsScaleSq]
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn]
    let m := n / 2
    have hn_eq : n = 2 * m := by dsimp only [m]; omega
    have hm_div : (2 * m) / 2 = m := by omega
    rw [hn_eq, hm_div]
    have hev := xorSumBool_sym_even m (fun j => g j && g (2 * m - j)) (fun j hj => by
      rw [show 2 * m - (2 * m - j) = j by omega, Bool.and_comm])
    rw [hev, show 2 * m - m = m by omega, Bool.and_self]
  · rw [ite_eq_right hn]
    let m := n / 2
    have hn_eq : n = 2 * m + 1 := by dsimp only [m]; omega
    rw [hn_eq]
    refine xorSumBool_sym_odd m (fun j => g j && g (2 * m + 1 - j)) (fun j hj => ?_)
    rw [show 2 * m + 1 - (2 * m + 1 - j) = j by omega, Bool.and_comm]

private theorem xorSumBool_even_only : forall (m : Nat) (A : Nat -> Bool),
    xorSumBool (2 * m + 1) (fun j => if j % 2 = 0 then A (j / 2) else false) = xorSumBool (m + 1) A
  | 0, A => by dsimp only [xorSumBool]; simp
  | u + 1, A => by
    change ((xorSumBool (2 * u + 1) (fun j => if j % 2 = 0 then A (j / 2) else false) ^^
        (if (2 * u + 1) % 2 = 0 then A ((2 * u + 1) / 2) else false)) ^^
      (if (2 * u + 2) % 2 = 0 then A ((2 * u + 2) / 2) else false)) =
      (xorSumBool (u + 1) A ^^ A (u + 1))
    have hodd : ¬ ((2 * u + 1) % 2 = 0) := by omega
    have hev : (2 * u + 2) % 2 = 0 := by omega
    have hdiv : (2 * u + 2) / 2 = u + 1 := by omega
    rw [ite_eq_right hodd, Bool.xor_false, ite_eq_left hev, hdiv, xorSumBool_even_only u A]

/-- Cartier-Frobenius formal power series algebra over `F_2[[X]]`: iterated `2`-kernel slices
`twoKernelSlice f k r n = f (2 ^ k * n + r.val)`, Frobenius squaring `fpsMul g g = fpsScaleSq g`,
unique decomposition `f = (cartier0 f)^2 + X * (cartier1 f)^2`, and Cartier-Frobenius
reciprocity `cartierBit b (fpsMul (fpsMul g g) h) = fpsMul g (cartierBit b h)`. -/
theorem cartier_frobenius_power_series_algebra :
    (forall (k : Nat) (f : Nat -> Bool) (r : Fin (2 ^ k)) (n : Nat),
      twoKernelSlice f k r n = f (2 ^ k * n + r.val)) ∧
    (forall (g : Nat -> Bool) (n : Nat), fpsMul g g n = fpsScaleSq g n) ∧
    (forall (f : Nat -> Bool) (n : Nat),
      fpsAdd (fpsMul (cartier0 f) (cartier0 f)) (fpsShiftX (fpsMul (cartier1 f) (cartier1 f))) n = f n) ∧
    (forall (b : Bool) (g h : Nat -> Bool) (m : Nat),
      cartierBit b (fpsMul (fpsMul g g) h) m = fpsMul g (cartierBit b h) m) := by
  refine ⟨twoKernelSlice_eq, fpsMul_self_eq_scaleSq, fun f n => ?_, fun b g h m => ?_⟩
  · dsimp only [fpsAdd]
    cases n with
    | zero =>
      rw [fpsMul_self_eq_scaleSq]; dsimp only [fpsShiftX, fpsScaleSq, cartier0]; simp
    | succ u =>
      dsimp only [fpsShiftX]; rw [fpsMul_self_eq_scaleSq, fpsMul_self_eq_scaleSq]; dsimp only [fpsScaleSq, cartier0, cartier1]
      by_cases hev : (u + 1) % 2 = 0
      · have hodd : ¬ (u % 2 = 0) := by omega
        rw [ite_eq_left hev, ite_eq_right hodd, Bool.xor_false]; congr 1; omega
      · have hev_u : u % 2 = 0 := by omega
        rw [ite_eq_right hev, ite_eq_left hev_u, Bool.false_xor]; congr 1; omega
  · have hfg_eq : forall N : Nat, fpsMul (fpsMul g g) h N =
        xorSumBool (N + 1) (fun j => if j % 2 = 0 then (g (j / 2) && h (N - j)) else false) := by
      intro N; change xorSumBool (N + 1) (fun j => fpsMul g g j && h (N - j)) = _
      refine xorSumBool_congr (N + 1) (fun j _ => ?_)
      rw [fpsMul_self_eq_scaleSq]; dsimp only [fpsScaleSq]
      by_cases hj : j % 2 = 0
      · rw [ite_eq_left hj, ite_eq_left hj]
      · rw [ite_eq_right hj, ite_eq_right hj, Bool.false_and]
    cases b
    · change fpsMul (fpsMul g g) h (2 * m) = fpsMul g (cartier0 h) m
      rw [hfg_eq (2 * m)]
      have h1 := xorSumBool_even_only m (fun u => g u && h (2 * m - 2 * u))
      have h2 : xorSumBool (2 * m + 1) (fun j => if j % 2 = 0 then (g (j / 2) && h (2 * m - j)) else false) =
          xorSumBool (2 * m + 1) (fun j => if j % 2 = 0 then (g (j / 2) && h (2 * m - 2 * (j / 2))) else false) := by
        refine xorSumBool_congr (2 * m + 1) (fun j _ => ?_)
        by_cases hj : j % 2 = 0
        · rw [ite_eq_left hj, ite_eq_left hj]
          have hj2 : 2 * (j / 2) = j := by omega
          rw [hj2]
        · rw [ite_eq_right hj, ite_eq_right hj]
      rw [h2, h1]; dsimp only [fpsMul, cartier0]
      refine xorSumBool_congr (m + 1) (fun u _ => ?_)
      rw [show 2 * m - 2 * u = 2 * (m - u) by omega]
    · change fpsMul (fpsMul g g) h (2 * m + 1) = fpsMul g (cartier1 h) m
      rw [hfg_eq (2 * m + 1)]
      change (xorSumBool (2 * m + 1) (fun j => if j % 2 = 0 then (g (j / 2) && h (2 * m + 1 - j)) else false) ^^
          (if (2 * m + 1) % 2 = 0 then (g ((2 * m + 1) / 2) && h (2 * m + 1 - (2 * m + 1))) else false)) =
        fpsMul g (cartier1 h) m
      have hlast : ¬ ((2 * m + 1) % 2 = 0) := by omega
      rw [ite_eq_right hlast, Bool.xor_false]
      have h1 := xorSumBool_even_only m (fun u => g u && h (2 * m + 1 - 2 * u))
      have h2 : xorSumBool (2 * m + 1) (fun j => if j % 2 = 0 then (g (j / 2) && h (2 * m + 1 - j)) else false) =
          xorSumBool (2 * m + 1) (fun j => if j % 2 = 0 then (g (j / 2) && h (2 * m + 1 - 2 * (j / 2))) else false) := by
        refine xorSumBool_congr (2 * m + 1) (fun j _ => ?_)
        by_cases hj : j % 2 = 0
        · rw [ite_eq_left hj, ite_eq_left hj]
          have hj2 : 2 * (j / 2) = j := by omega
          rw [hj2]
        · rw [ite_eq_right hj, ite_eq_right hj]
      rw [h2, h1]; dsimp only [fpsMul, cartier1]
      refine xorSumBool_congr (m + 1) (fun u _ => ?_)
      rw [show 2 * m + 1 - 2 * u = 2 * (m - u) + 1 by omega]

/-! ### 2. Cobham's Two-Way `2`-Kernel Equivalence (`IsLSBAutomatic <-> HasFiniteCartierClosure`) -/

structure LSBAutomaton where
  q : Nat
  init : Fin (q + 1)
  step : Fin (q + 1) -> Bool -> Fin (q + 1)
  out : Fin (q + 1) -> Bool
  trail_zero : forall s : Fin (q + 1), out (step s false) = out s

def LSBAutomaton.evalFrom (A : LSBAutomaton) : Fin (A.q + 1) -> Nat -> Bool
  | s, 0 => A.out s
  | s, n + 1 => A.evalFrom (A.step s (decide ((n + 1) % 2 = 1))) ((n + 1) / 2)
termination_by _ n => n
decreasing_by omega

def LSBAutomaton.eval (A : LSBAutomaton) (n : Nat) : Bool := A.evalFrom A.init n

def IsLSBAutomatic (f : Nat -> Bool) : Prop := exists A : LSBAutomaton, forall n : Nat, A.eval n = f n

def HasFiniteCartierClosure (f : Nat -> Bool) : Prop :=
  exists (q : Nat) (init : Fin (q + 1)) (G : Fin (q + 1) -> (Nat -> Bool))
    (tr : Fin (q + 1) -> Bool -> Fin (q + 1)),
    (forall n : Nat, G init n = f n) ∧
    (forall (s : Fin (q + 1)) (b : Bool) (n : Nat), cartierBit b (G s) n = G (tr s b) n)

private theorem evalFrom_double_bit (A : LSBAutomaton) (s : Fin (A.q + 1)) (b : Bool) (n : Nat) :
    A.evalFrom s (2 * n + (if b then 1 else 0)) = A.evalFrom (A.step s b) n := by
  by_cases hn0 : n = 0 ∧ b = false
  · rcases hn0 with ⟨rfl, rfl⟩; simp [LSBAutomaton.evalFrom, A.trail_zero]
  · have hpos : 1 ≤ 2 * n + (if b then 1 else 0) := by cases b <;> simp at hn0 ⊢ <;> omega
    let m := 2 * n + (if b then 1 else 0) - 1
    have hm : 2 * n + (if b then 1 else 0) = m + 1 := by omega
    rw [hm, LSBAutomaton.evalFrom]
    have hdiv : (m + 1) / 2 = n := by rw [← hm]; cases b <;> simp <;> omega
    have hmod : decide ((m + 1) % 2 = 1) = b := by rw [← hm]; cases b <;> simp <;> omega
    rw [hdiv, hmod]

/-- Cobham's two-way `2`-kernel equivalence: `IsLSBAutomatic f <-> HasFiniteCartierClosure f`,
and every sequence with finite Cartier closure of index `q + 1` realizes its entire infinite
`2`-kernel `{twoKernelSlice f k r}` inside a finite list of length `q + 1`. -/
theorem cobham_lsb_automatic_iff_finite_two_kernel (f : Nat -> Bool) :
    (IsLSBAutomatic f ↔ HasFiniteCartierClosure f) ∧
    (HasFiniteCartierClosure f -> exists S : List (Nat -> Bool),
      forall (k : Nat) (r : Fin (2 ^ k)), exists g : Nat -> Bool, g ∈ S ∧ forall n : Nat, twoKernelSlice f k r n = g n) := by
  have hiff : IsLSBAutomatic f ↔ HasFiniteCartierClosure f := by
    constructor
    · rintro ⟨A, hA⟩
      refine ⟨A.q, A.init, A.evalFrom, A.step, hA, fun s b n => ?_⟩
      rw [cartierBit_eval, evalFrom_double_bit]
    · rintro ⟨q, init, G, tr, hinit, hcl⟩
      let A : LSBAutomaton := ⟨q, init, tr, fun s => G s 0, fun s => (hcl s false 0).symm⟩
      refine ⟨A, fun n => ?_⟩
      have hind : forall (m : Nat) (s : Fin (q + 1)), A.evalFrom s m = G s m := by
        intro m; induction m using Nat.strongRecOn with
        | ind m ihm =>
          cases m with
          | zero => intro s; rw [LSBAutomaton.evalFrom]
          | succ u =>
            intro s; rw [LSBAutomaton.evalFrom]
            let b := decide ((u + 1) % 2 = 1)
            rw [ihm ((u + 1) / 2) (by omega) (tr s b), ← hcl s b ((u + 1) / 2), cartierBit_eval, append_src_last_nat (u + 1)]
      dsimp only [LSBAutomaton.eval]; rw [hind n init, hinit n]
  refine ⟨hiff, fun ⟨q, init, G, tr, hinit, hcl⟩ => ?_⟩
  refine ⟨(allFin (q + 1)).map G, fun k r => ?_⟩
  have hreach : forall (m : Nat) (s : Fin (q + 1)) (u : Fin (2 ^ m)),
      exists s' : Fin (q + 1), forall n : Nat, twoKernelSlice (G s) m u n = G s' n := by
    intro m; induction m with
    | zero => intro s _; exact ⟨s, fun _ => rfl⟩
    | succ v ih =>
      intro s u; dsimp only [twoKernelSlice]
      obtain ⟨s', hs'⟩ := ih (tr s (lastBit u)) (edgeSrc u)
      refine ⟨s', fun n => ?_⟩
      have hfn : cartierBit (lastBit u) (G s) = G (tr s (lastBit u)) := funext (hcl s (lastBit u))
      rw [hfn, hs' n]
  obtain ⟨s_end, hs_end⟩ := hreach k init r
  refine ⟨G s_end, List.mem_map.mpr ⟨s_end, mem_allFin _ s_end, rfl⟩, fun n => ?_⟩
  have hfG : f = G init := funext (fun x => (hinit x).symm)
  rw [hfG, hs_end n]

/-! ### 3. Pointwise Gate Closure & `(T0 + P)^2` Monoid Automaton for All `EventuallyPeriodic` -/

def wrapTail (T0 P x : Nat) : Nat :=
  if x < T0 then x else T0 + (x - T0) % P

theorem wrapTail_lt {T0 P : Nat} (hP : 0 < P) (x : Nat) : wrapTail T0 P x < T0 + P := by
  dsimp only [wrapTail]
  by_cases hx : x < T0
  · rw [ite_eq_left hx]; omega
  · rw [ite_eq_right hx]; have := Nat.mod_lt (x - T0) hP; omega

private theorem f_wrapTail_eq {f : Nat -> Bool} {T0 P : Nat} (hper : forall n : Nat, T0 ≤ n -> f (n + P) = f n) (x : Nat) :
    f (wrapTail T0 P x) = f x := by
  dsimp only [wrapTail]
  by_cases hx : x < T0
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx]
    have hper_mul : forall (q u : Nat), T0 ≤ u -> f (u + q * P) = f u := by
      intro q; induction q with
      | zero => intro u _; simp
      | succ v ih => intro u hu; rw [show u + (v + 1) * P = (u + v * P) + P by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc], hper (u + v * P) (by omega), ih u hu]
    let r := (x - T0) % P
    let q := (x - T0) / P
    have hx_eq : x = (T0 + r) + q * P := by
      have hm := Nat.mod_add_div (x - T0) P; dsimp only [r, q]; rw [Nat.mul_comm] at hm; omega
    conv => rhs; rw [hx_eq]
    exact (hper_mul q (T0 + r) (by omega)).symm

private theorem wrapTail_add_left (T0 P x y : Nat) :
    wrapTail T0 P (wrapTail T0 P x + y) = wrapTail T0 P (x + y) := by
  by_cases hP0 : P = 0
  · subst hP0; dsimp only [wrapTail]
    by_cases hx : x < T0
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte, Nat.mod_zero]
      have h1 : ¬ (T0 + (x - T0) + y < T0) := by omega
      have h2 : ¬ (x + y < T0) := by omega
      rw [ite_eq_right h1, ite_eq_right h2]; omega
  · have hP : 0 < P := by omega
    dsimp only [wrapTail]
    by_cases hx : x < T0
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      have hge1 : ¬ (T0 + (x - T0) % P + y < T0) := by omega
      have hge2 : ¬ (x + y < T0) := by omega
      rw [ite_eq_right hge1, ite_eq_right hge2]
      congr 1
      let r := (x - T0) % P
      let q := (x - T0) / P
      have hm := Nat.mod_add_div (x - T0) P
      have h1 : T0 + r + y - T0 = r + y := by omega
      have h2 : x + y - T0 = (r + y) + P * q := by dsimp only [r, q] at hm ⊢; omega
      rw [h1, h2]
      have hmod_mul : forall (c a : Nat), (a + P * c) % P = a % P := by
        intro c; induction c with
        | zero => intro a; simp
        | succ u ih =>
          intro a; rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
          have haddP : (a + P * u + P) % P = (a + P * u) % P := Nat.add_mod_right (a + P * u) P
          rw [haddP, ih a]
      exact (hmod_mul q (r + y)).symm

private theorem wrapTail_add_right (T0 P x y : Nat) :
    wrapTail T0 P (x + wrapTail T0 P y) = wrapTail T0 P (x + y) := by
  rw [Nat.add_comm x (wrapTail T0 P y), wrapTail_add_left, Nat.add_comm y x]

/-- Pointwise Boolean gate closure of `IsLSBAutomatic` (including Rule 30 `rule`) and explicit
`(T0 + P)^2`-state monoid automaton proving `EventuallyPeriodic f -> IsLSBAutomatic f` for
every period `P >= 1` (odd or even). -/
theorem gate_closure_and_arbitrary_period_automaticity :
    (forall (op : Bool -> Bool -> Bool) {f g : Nat -> Bool},
      IsLSBAutomatic f -> IsLSBAutomatic g -> IsLSBAutomatic (fun n => op (f n) (g n))) ∧
    (forall {f g h : Nat -> Bool},
      IsLSBAutomatic f -> IsLSBAutomatic g -> IsLSBAutomatic h ->
      IsLSBAutomatic (fun n => rule (f n) (g n) (h n))) ∧
    (forall {f : Nat -> Bool}, EventuallyPeriodic f -> IsLSBAutomatic f) := by
  have hgate : forall (op : Bool -> Bool -> Bool) {f g : Nat -> Bool},
      IsLSBAutomatic f -> IsLSBAutomatic g -> IsLSBAutomatic (fun n => op (f n) (g n)) := by
    intro op f g hf hg
    obtain ⟨q1, i1, G1, tr1, hi1, hcl1⟩ := (cobham_lsb_automatic_iff_finite_two_kernel f).1.mp hf
    obtain ⟨q2, i2, G2, tr2, hi2, hcl2⟩ := (cobham_lsb_automatic_iff_finite_two_kernel g).1.mp hg
    refine (cobham_lsb_automatic_iff_finite_two_kernel _).1.mpr ?_
    let N1 := q1 + 1
    let N2 := q2 + 1
    have hN2 : 0 < N2 := by dsimp only [N2]; omega
    have hprod_pos : 0 < N1 * N2 := Nat.mul_pos (by dsimp only [N1]; omega) hN2
    let Q := N1 * N2 - 1
    have hQ : Q + 1 = N1 * N2 := by dsimp only [Q]; omega
    let toPair : Fin (Q + 1) -> Fin N1 × Fin N2 := fun s =>
      let sp : Fin (N1 * N2) := ⟨s.val, by rw [← hQ]; exact s.isLt⟩
      (unpairFst hN2 sp, unpairSnd hN2 sp)
    let fromPair : Fin N1 -> Fin N2 -> Fin (Q + 1) := fun s1 s2 =>
      ⟨(pairFin s1 s2).val, by rw [hQ]; exact (pairFin s1 s2).isLt⟩
    have hto_from : forall (s1 : Fin N1) (s2 : Fin N2), toPair (fromPair s1 s2) = (s1, s2) := by
      intro s1 s2; dsimp only [toPair, fromPair]
      have u := unpair_pair hN2 s1 s2
      exact Prod.ext u.1 u.2
    let Gp : Fin (Q + 1) -> (Nat -> Bool) := fun s n => op (G1 (toPair s).1 n) (G2 (toPair s).2 n)
    let trp : Fin (Q + 1) -> Bool -> Fin (Q + 1) := fun s b => fromPair (tr1 (toPair s).1 b) (tr2 (toPair s).2 b)
    refine ⟨Q, fromPair i1 i2, Gp, trp, fun n => ?_, fun s b n => ?_⟩
    · dsimp only [Gp]; rw [hto_from, hi1 n, hi2 n]
    · cases b
      · change op (G1 (toPair s).1 (2 * n)) (G2 (toPair s).2 (2 * n)) = op (G1 (toPair (trp s false)).1 n) (G2 (toPair (trp s false)).2 n)
        dsimp only [trp]; rw [hto_from, ← hcl1 (toPair s).1 false n, ← hcl2 (toPair s).2 false n]; rfl
      · change op (G1 (toPair s).1 (2 * n + 1)) (G2 (toPair s).2 (2 * n + 1)) = op (G1 (toPair (trp s true)).1 n) (G2 (toPair (trp s true)).2 n)
        dsimp only [trp]; rw [hto_from, ← hcl1 (toPair s).1 true n, ← hcl2 (toPair s).2 true n]; rfl
  have hrule : forall {f g h : Nat -> Bool},
      IsLSBAutomatic f -> IsLSBAutomatic g -> IsLSBAutomatic h ->
      IsLSBAutomatic (fun n => rule (f n) (g n) (h n)) := by
    intro f g h hf hg hh
    exact hgate xor hf (hgate or hg hh)
  refine ⟨hgate, hrule, fun {f} ⟨T0, P, hP, hper⟩ => ?_⟩
  refine (cobham_lsb_automatic_iff_finite_two_kernel f).1.mpr ?_
  let M := T0 + P
  have hM : 0 < M := by dsimp only [M]; omega
  have hMM : 0 < M * M := Nat.mul_pos hM hM
  let Q := M * M - 1
  have hQ : Q + 1 = M * M := by dsimp only [Q]; omega
  let toAS : Fin (Q + 1) -> Fin M × Fin M := fun st =>
    let sp : Fin (M * M) := ⟨st.val, by rw [← hQ]; exact st.isLt⟩
    (unpairFst hM sp, unpairSnd hM sp)
  let fromAS : Fin M -> Fin M -> Fin (Q + 1) := fun a s =>
    ⟨(pairFin a s).val, by rw [hQ]; exact (pairFin a s).isLt⟩
  have hto_from : forall (a s : Fin M), toAS (fromAS a s) = (a, s) := by
    intro a s; dsimp only [toAS, fromAS]; have u := unpair_pair hM a s; exact Prod.ext u.1 u.2
  let wFin : Nat -> Fin M := fun x => ⟨wrapTail T0 P x, wrapTail_lt hP x⟩
  let Gev : Fin (Q + 1) -> (Nat -> Bool) := fun st n =>
    f (wrapTail T0 P ((toAS st).2.val * n + (toAS st).1.val))
  let trev : Fin (Q + 1) -> Bool -> Fin (Q + 1) := fun st b =>
    let a := (toAS st).1.val
    let s := (toAS st).2.val
    if b then fromAS (wFin (a + s)) (wFin (s + s)) else fromAS (wFin a) (wFin (s + s))
  refine ⟨Q, fromAS (wFin 0) (wFin 1), Gev, trev, fun n => ?_, fun st b n => ?_⟩
  · dsimp only [Gev]; rw [hto_from]; dsimp only [wFin]
    have hw0 : wrapTail T0 P 0 = 0 := by dsimp only [wrapTail]; by_cases h0 : 0 < T0 <;> simp [h0] <;> omega
    rw [hw0, Nat.add_zero]
    have hmul_w : forall m : Nat, wrapTail T0 P (wrapTail T0 P 1 * m) = wrapTail T0 P m := by
      intro m; induction m with
      | zero => simp
      | succ u ih =>
        rw [Nat.mul_add, Nat.mul_one, wrapTail_add_right, ← wrapTail_add_left, ih, wrapTail_add_left]
    rw [hmul_w n, f_wrapTail_eq hper n]
  · have hmul_ss : forall (s m : Nat), wrapTail T0 P (wrapTail T0 P (s + s) * m) = wrapTail T0 P (s * (2 * m)) := by
      intro s m; induction m with
      | zero => simp
      | succ u ih =>
        rw [Nat.mul_add, Nat.mul_one, wrapTail_add_right, ← wrapTail_add_left, ih, wrapTail_add_left]
        congr 1; rw [show 2 * (u + 1) = 2 * u + 2 by omega, Nat.mul_add]; omega
    cases b
    · change f (wrapTail T0 P ((toAS st).2.val * (2 * n) + (toAS st).1.val)) =
        f (wrapTail T0 P ((toAS (fromAS (wFin (toAS st).1.val) (wFin ((toAS st).2.val + (toAS st).2.val)))).2.val * n +
          (toAS (fromAS (wFin (toAS st).1.val) (wFin ((toAS st).2.val + (toAS st).2.val)))).1.val))
      rw [hto_from]; dsimp only [wFin]
      conv => rhs; rw [wrapTail_add_right, ← wrapTail_add_left, hmul_ss, wrapTail_add_left]
    · change f (wrapTail T0 P ((toAS st).2.val * (2 * n + 1) + (toAS st).1.val)) =
        f (wrapTail T0 P ((toAS (fromAS (wFin ((toAS st).1.val + (toAS st).2.val)) (wFin ((toAS st).2.val + (toAS st).2.val)))).2.val * n +
          (toAS (fromAS (wFin ((toAS st).1.val + (toAS st).2.val)) (wFin ((toAS st).2.val + (toAS st).2.val)))).1.val))
      rw [hto_from]; dsimp only [wFin]
      conv => rhs; rw [wrapTail_add_right, ← wrapTail_add_left, hmul_ss, wrapTail_add_left]
      congr 2; rw [Nat.mul_add, Nat.mul_one]; omega

/-! ### 4. Direct `bitLen n + 1` Turing Machine Compiler & Strict `EventuallyPeriodic` Separation -/

def bitLen : Nat -> Nat
  | 0 => 0
  | n + 1 => bitLen ((n + 1) / 2) + 1
termination_by n => n
decreasing_by omega

private theorem lt_two_pow_bitLen : forall n : Nat, n < 2 ^ bitLen n
  | 0 => by simp [bitLen]
  | n + 1 => by rw [bitLen, Nat.pow_succ]; have := lt_two_pow_bitLen ((n + 1) / 2); omega
termination_by n => n
decreasing_by omega

private theorem two_pow_le_of_lt_bitLen : forall {n j : Nat}, j < bitLen n -> 2 ^ j ≤ n
  | 0, _, hj => by simp [bitLen] at hj
  | _ + 1, 0, _ => by simp
  | n + 1, j + 1, hj => by
    rw [bitLen] at hj
    have ih := two_pow_le_of_lt_bitLen (n := (n + 1) / 2) (j := j) (by omega)
    rw [Nat.pow_succ]; omega
termination_by n _ => n
decreasing_by omega

private theorem two_pow_pred_bitLen_le : forall n : Nat, 1 ≤ n -> 2 ^ (bitLen n - 1) ≤ n
  | 0, h => by omega
  | n + 1, _ => two_pow_le_of_lt_bitLen (by rw [bitLen]; omega)

def swapZero {M : Nat} (i0 s : Fin (M + 1)) : Fin (M + 1) :=
  if s.val = 0 then i0 else if s.val = i0.val then ⟨0, Nat.succ_pos M⟩ else s

private theorem swapZero_invol {M : Nat} (i0 s : Fin (M + 1)) : swapZero i0 (swapZero i0 s) = s := by
  dsimp only [swapZero]
  by_cases hs0 : s.val = 0
  · rw [ite_eq_left hs0]; by_cases hi0 : i0.val = 0
    · rw [ite_eq_left hi0]; exact Fin.ext (by omega)
    · rw [ite_eq_right hi0, ite_eq_left rfl]; exact Fin.ext hs0.symm
  · rw [ite_eq_right hs0]; by_cases hsi : s.val = i0.val
    · rw [ite_eq_left hsi]; dsimp only; rw [ite_eq_left rfl]; exact Fin.ext hsi.symm
    · rw [ite_eq_right hsi, ite_eq_right hs0, ite_eq_right hsi]

def lsbAutoMachine (A : LSBAutomaton) : Machine where
  q := A.q
  s := 0
  δ := fun st sym =>
    let aState := swapZero A.init st
    if sym.val == 0 then .inl (A.out aState)
    else .inr (swapZero A.init (A.step aState (sym.val == 2)), sym, .right)

private theorem lsbAutoMachine_delta_digit (A : LSBAutomaton) (st : Fin ((lsbAutoMachine A).q + 1)) (b : Bool) :
    (lsbAutoMachine A).δ st (if b then ⟨2, by omega⟩ else ⟨1, by omega⟩) =
      .inr (swapZero A.init (A.step (swapZero A.init st) b), (if b then ⟨2, by omega⟩ else ⟨1, by omega⟩), .right) := by
  cases b <;> rfl

private theorem lsbAutoMachine_delta_blank (A : LSBAutomaton) (st : Fin ((lsbAutoMachine A).q + 1)) :
    (lsbAutoMachine A).δ st ⟨0, by omega⟩ = .inl (A.out (swapZero A.init st)) := rfl

private theorem lsbAutoMachine_run_prefix (A : LSBAutomaton) (n : Nat) :
    forall t : Nat, t ≤ bitLen n ->
      exists (c : Cfg (lsbAutoMachine A)) (stA : Fin (A.q + 1)),
        (lsbAutoMachine A).run n t = .inr c ∧
        c.head = (t : Int) ∧
        swapZero A.init c.state = stA ∧
        A.evalFrom stA (n / 2 ^ t) = A.eval n ∧
        (forall i : Int, (t : Int) ≤ i -> c.tape i = ((lsbAutoMachine A).init n).tape i)
  | 0, _ => by
    refine ⟨(lsbAutoMachine A).init n, A.init, rfl, rfl, ?_, by simp [LSBAutomaton.eval], fun _ _ => rfl⟩
    dsimp only [Machine.init, swapZero]; rfl
  | t + 1, ht1 => by
    obtain ⟨c, stA, hrun, hhd, hst, hev, htp⟩ := lsbAutoMachine_run_prefix A n t (by omega)
    have ht_lt : t < bitLen n := by omega
    have hpow_le : 2 ^ t ≤ n := two_pow_le_of_lt_bitLen ht_lt
    have htb_div : forall (u x : Nat), x.testBit u = decide ((x / 2 ^ u) % 2 = 1) := by
      intro u; induction u with
      | zero => intro x; rw [Nat.pow_zero, Nat.div_one, Nat.testBit_zero]
      | succ v ih => intro x; rw [Nat.testBit_succ, ih (x / 2), Nat.pow_succ, Nat.mul_comm (2 ^ v) 2, ← Nat.div_div_eq_div_mul]
    have hdiv_step : n / 2 ^ t = 2 * (n / 2 ^ (t + 1)) + (if n.testBit t then 1 else 0) := by
      let m := n / 2 ^ t
      have h1 : n / 2 ^ (t + 1) = m / 2 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      rw [h1, htb_div t n]; exact (append_src_last_nat m).symm
    rw [hdiv_step, evalFrom_double_bit] at hev
    have hsym_init : ((lsbAutoMachine A).init n).tape (t : Int) =
        if n.testBit t then ⟨2, by omega⟩ else ⟨1, by omega⟩ := by
      dsimp only [Machine.init]
      have hc : (0 : Int) ≤ (t : Int) ∧ 2 ^ (t : Int).toNat ≤ n := ⟨by omega, by simpa using hpow_le⟩
      rw [ite_eq_left hc]; simp
    have hcell : c.tape c.head = if n.testBit t then ⟨2, by omega⟩ else ⟨1, by omega⟩ := by
      rw [hhd, htp (t : Int) (Int.le_refl _), hsym_init]
    dsimp only [Machine.run]; rw [hrun]; dsimp only [Cfg.step]
    rw [hcell, lsbAutoMachine_delta_digit A c.state (n.testBit t), hst]
    refine ⟨_, A.step stA (n.testBit t), rfl, by dsimp only [Move.apply]; rw [hhd]; omega, swapZero_invol A.init _, hev, fun i hi => ?_⟩
    dsimp only; rw [ite_eq_right (by rw [hhd]; omega)]; exact htp i (by omega)

def paritySeq : Nat -> Bool
  | 0 => false
  | n + 1 => decide ((n + 1) % 2 = 1) ^^ paritySeq ((n + 1) / 2)
termination_by n => n
decreasing_by omega

private theorem paritySeq_double_bit (x : Nat) (b : Bool) :
    paritySeq (2 * x + (if b then 1 else 0)) = (b ^^ paritySeq x) := by
  by_cases hx0 : x = 0 ∧ b = false
  · rcases hx0 with ⟨rfl, rfl⟩; simp [paritySeq]
  · have hpos : 1 ≤ 2 * x + (if b then 1 else 0) := by cases b <;> simp at hx0 ⊢ <;> omega
    let m := 2 * x + (if b then 1 else 0) - 1
    have hm : 2 * x + (if b then 1 else 0) = m + 1 := by omega
    rw [hm, paritySeq]
    have hdiv : (m + 1) / 2 = x := by rw [← hm]; cases b <;> simp <;> omega
    have hmod : decide ((m + 1) % 2 = 1) = b := by rw [← hm]; cases b <;> simp <;> omega
    rw [hdiv, hmod]

private theorem paritySeq_not_evPer : ¬ EventuallyPeriodic paritySeq := by
  rintro ⟨T0_init, P_init, hP_init, hper_init⟩
  have hno_per : forall P : Nat, 1 ≤ P -> ¬ exists T0 : Nat, forall n : Nat, T0 ≤ n -> paritySeq (n + P) = paritySeq n := by
    intro P; induction P using Nat.strongRecOn with
    | ind P ih =>
      intro hP1 ⟨T0, hper⟩
      by_cases hP_eq1 : P = 1
      · subst hP_eq1
        have he0 : paritySeq (2 * T0) = paritySeq T0 := by simpa using paritySeq_double_bit T0 false
        have he1 : paritySeq (2 * T0 + 1) = !(paritySeq T0) := by simpa using paritySeq_double_bit T0 true
        have hp := hper (2 * T0) (by omega)
        rw [he0, he1] at hp
        cases hps : paritySeq T0 <;> rw [hps] at hp <;> nomatch hp
      · by_cases hev : P % 2 = 0
        · let Q := P / 2
          have hQ1 : 1 ≤ Q := by dsimp only [Q]; omega
          have hQLt : Q < P := by dsimp only [Q]; omega
          refine ih Q hQLt hQ1 ⟨T0, fun x hx => ?_⟩
          have h1 : paritySeq (2 * (x + Q)) = paritySeq (x + Q) := by simpa using paritySeq_double_bit (x + Q) false
          have h2 : paritySeq (2 * x) = paritySeq x := by simpa using paritySeq_double_bit x false
          have hp := hper (2 * x) (by omega)
          rw [show 2 * x + P = 2 * (x + Q) by dsimp only [Q]; omega] at hp
          rw [← h1, hp, h2]
        · let m := P / 2
          have hm1 : 1 ≤ m := by dsimp only [m]; omega
          have h2m_lt : 2 * m < P := by dsimp only [m]; omega
          have hflip : forall x : Nat, T0 ≤ x -> paritySeq (x + m) = !(paritySeq x) := by
            intro x hx
            have h0 : paritySeq (2 * x) = paritySeq x := by simpa using paritySeq_double_bit x false
            have h1 : paritySeq (2 * (x + m) + 1) = !(paritySeq (x + m)) := by simpa using paritySeq_double_bit (x + m) true
            have hp := hper (2 * x) (by omega)
            rw [show 2 * x + P = 2 * (x + m) + 1 by dsimp only [m]; omega, h1, h0] at hp
            cases hb1 : paritySeq (x + m) <;> cases hb2 : paritySeq x <;> rw [hb1, hb2] at hp <;> simp at hp ⊢
          refine ih (2 * m) h2m_lt (by omega) ⟨T0, fun x hx => ?_⟩
          rw [show x + 2 * m = (x + m) + m by omega, hflip (x + m) (by omega), hflip x hx, Bool.not_not]
  exact hno_per P_init hP_init ⟨T0_init, hper_init⟩

/-- Direct `bitLen n + 1` Turing machine compiler (`lsbAutoMachine A`) for every `LSBAutomaton`
and strict separation `EventuallyPeriodic f -> IsLSBAutomatic f` witnessed by `paritySeq`. -/
theorem lsb_automaton_turing_compiler_and_strict_separation :
    (forall A : LSBAutomaton, Computes (lsbAutoMachine A) A.eval (fun n => bitLen n + 1)) ∧
    (IsLSBAutomatic paritySeq ∧ ¬ EventuallyPeriodic paritySeq) := by
  refine ⟨fun A n => ?_, ⟨?_, paritySeq_not_evPer⟩⟩
  · obtain ⟨c, stA, hrun, hhd, hst, hev, htp⟩ := lsbAutoMachine_run_prefix A n (bitLen n) (Nat.le_refl _)
    have hblank : ((lsbAutoMachine A).init n).tape (bitLen n : Int) = ⟨0, by omega⟩ := by
      dsimp only [Machine.init]
      have hlt := lt_two_pow_bitLen n
      have hnc : ¬ ((0 : Int) ≤ (bitLen n : Int) ∧ 2 ^ (bitLen n : Int).toNat ≤ n) := by
        rintro ⟨_, hle⟩; simp at hle; omega
      rw [ite_eq_right hnc]
    have hcell : c.tape c.head = ⟨0, by omega⟩ := by rw [hhd, htp _ (Int.le_refl _), hblank]
    dsimp only [Machine.run]; rw [hrun]; dsimp only [Cfg.step]
    rw [hcell, lsbAutoMachine_delta_blank A c.state, hst]
    have hdiv0 : n / 2 ^ bitLen n = 0 := Nat.div_eq_of_lt (lt_two_pow_bitLen n)
    rw [hdiv0, LSBAutomaton.evalFrom] at hev
    exact congrArg Sum.inl hev

  · refine (cobham_lsb_automatic_iff_finite_two_kernel paritySeq).1.mpr ?_
    let G : Fin 2 -> (Nat -> Bool) := fun s n => if s.val = 1 then !(paritySeq n) else paritySeq n
    let tr : Fin 2 -> Bool -> Fin 2 := fun s b => if b then ⟨1 - s.val, by omega⟩ else s
    refine ⟨1, ⟨0, by decide⟩, G, tr, fun _ => rfl, fun s b n => ?_⟩
    rcases s with ⟨sv, hsv⟩
    rcases sv with _ | _ | d
    · cases b
      · change paritySeq (2 * n) = paritySeq n; simpa using paritySeq_double_bit n false
      · change paritySeq (2 * n + 1) = !(paritySeq n); simpa using paritySeq_double_bit n true
    · cases b
      · change (!(paritySeq (2 * n))) = (!(paritySeq n)); congr 1; simpa using paritySeq_double_bit n false
      · change (!(paritySeq (2 * n + 1))) = paritySeq n
        have h1 : paritySeq (2 * n + 1) = !(paritySeq n) := by simpa using paritySeq_double_bit n true
        rw [h1, Bool.not_not]
    · omega

/-! ### 5. `Problem3Robust -> ¬ HasFiniteCartierClosure center -> Problem1` & Infinite `2`-Kernel -/

private theorem pow_four_eq_two : forall k : Nat, 4 ^ k = 2 ^ (2 * k)
  | 0 => rfl
  | k + 1 => by rw [Nat.pow_succ, pow_four_eq_two k, show 2 * (k + 1) = (2 * k) + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ]; omega

private theorem mul_pow_eq (a b : Nat) : forall k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow_eq a b k]
    rw [Nat.mul_assoc, Nat.mul_assoc]; congr 1
    rw [← Nat.mul_assoc, Nat.mul_comm (b ^ k) a, Nat.mul_assoc]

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

private theorem bitLen_succ_pow_eventually_le (k : Nat) :
    exists N : Nat, forall n : Nat, N ≤ n -> (bitLen n + 1) ^ k ≤ n := by
  obtain ⟨Mk, hMk⟩ := poly_le_two_pow k
  let m_min := Mk + 1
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
  have hbase : bitLen n + 1 ≤ 2 * m + 2 := by dsimp only [m, m_min] at hm_ge ⊢; omega
  have hp1 : (bitLen n + 1) ^ k ≤ (2 * m + 2) ^ k := Nat.pow_le_pow_left hbase k
  have hp2 : (2 * m + 2) ^ k ≤ 2 ^ m := hMk m (by dsimp only [m_min] at hm_ge; omega)
  have hp3 : 2 ^ m ≤ n := two_pow_pred_bitLen_le n hn_pos
  omega

/-- Complete Cobham-Cartier bridge between `Problem3Robust` and `Problem1`: `¬ HasFiniteCartierClosure center`
strictly implies `Problem1`, while `Problem3Robust` (and hence `Problem3`) implies
`¬ HasFiniteCartierClosure center`, `¬ IsLSBAutomatic center`, and that no finite list `S`
of sequences can contain every `2`-kernel slice `twoKernelSlice center k r`. -/
theorem problem3_hierarchy_forces_infinite_two_kernel_and_problem1 :
    (¬ HasFiniteCartierClosure center -> Problem1) ∧
    (Problem3Robust -> ¬ IsLSBAutomatic center ∧ ¬ HasFiniteCartierClosure center) ∧
    (Problem3Robust -> forall S : List (Nat -> Bool),
      exists (k : Nat) (r : Fin (2 ^ k)), forall g : Nat -> Bool, g ∈ S -> exists n : Nat, twoKernelSlice center k r n ≠ g n) ∧
    (Problem3 -> ¬ HasFiniteCartierClosure center ∧ Problem1) := by
  have hker_to_p1 : ¬ HasFiniteCartierClosure center -> Problem1 := by
    intro hnker hep
    have hauto := gate_closure_and_arbitrary_period_automaticity.2.2 hep
    exact hnker ((cobham_lsb_automatic_iff_finite_two_kernel center).1.mp hauto)
  have hp3r_not_auto : Problem3Robust -> ¬ IsLSBAutomatic center := by
    rintro hp3r ⟨A, hA⟩
    have hcompA := lsb_automaton_turing_compiler_and_strict_separation.1 A
    have hcomp_c : Computes (lsbAutoMachine A) center (fun n => bitLen n + 1) := fun n => by
      rw [← hA n]; exact hcompA n
    exact hp3r ⟨lsbAutoMachine A, fun n => bitLen n + 1, hcomp_c, bitLen_succ_pow_eventually_le⟩
  have hp3r_both : Problem3Robust -> ¬ IsLSBAutomatic center ∧ ¬ HasFiniteCartierClosure center := fun hp3r => by
    have hna := hp3r_not_auto hp3r
    exact ⟨hna, fun hker => hna ((cobham_lsb_automatic_iff_finite_two_kernel center).1.mpr hker)⟩
  refine ⟨hker_to_p1, hp3r_both, fun hp3r S => ?_, fun hp3 => ?_⟩
  · -- If a finite list S covered all 2-kernel slices (up to pointwise equality), S ++ [center] is Cartier-closed!
    refine Classical.byContradiction fun hcov_neg => ?_
    have hcov : forall (k : Nat) (r : Fin (2 ^ k)), exists g : Nat -> Bool, g ∈ S ∧ forall n : Nat, twoKernelSlice center k r n = g n := by
      intro k r; refine Classical.byContradiction fun hno => hcov_neg ⟨k, r, fun g hg => ?_⟩
      refine Classical.byContradiction fun hall => hno ⟨g, hg, fun n => Classical.byContradiction fun hne => hall ⟨n, hne⟩⟩
    -- Wait: to build HasFiniteCartierClosure from S, restrict to the sublist of S that actually equals some twoKernelSlice center k r!
    have hex_exact_S : exists U : List (Nat -> Bool),
        (forall g, g ∈ U -> exists (k : Nat) (r : Fin (2 ^ k)), forall n, g n = twoKernelSlice center k r n) ∧
        (forall (k : Nat) (r : Fin (2 ^ k)), exists g, g ∈ U ∧ forall n, twoKernelSlice center k r n = g n) := by
      have hfilt : forall xs : List (Nat -> Bool), exists ys : List (Nat -> Bool),
          forall g, g ∈ ys ↔ (g ∈ xs ∧ exists (k : Nat) (r : Fin (2 ^ k)), forall n, g n = twoKernelSlice center k r n) := by
        intro xs; induction xs with
        | nil => exact ⟨[], fun g => ⟨(fun h => by nomatch h), (fun ⟨h, _⟩ => by nomatch h)⟩⟩
        | cons x rest ih =>
          obtain ⟨ys, hys⟩ := ih
          by_cases hx : exists (k : Nat) (r : Fin (2 ^ k)), forall n, x n = twoKernelSlice center k r n
          · refine ⟨x :: ys, fun g => ⟨?_, ?_⟩⟩
            · intro hg; rcases List.mem_cons.mp hg with rfl | hr
              · exact ⟨List.mem_cons_self, hx⟩
              · exact ⟨List.mem_cons_of_mem x ((hys g).mp hr).1, ((hys g).mp hr).2⟩
            · rintro ⟨hgin, hg_ex⟩; rcases List.mem_cons.mp hgin with rfl | hr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem x ((hys g).mpr ⟨hr, hg_ex⟩)
          · refine ⟨ys, fun g => ⟨fun hg => ⟨List.mem_cons_of_mem x ((hys g).mp hg).1, ((hys g).mp hg).2⟩, ?_⟩⟩
            rintro ⟨hgin, hg_ex⟩; rcases List.mem_cons.mp hgin with rfl | hr
            · exact absurd hg_ex hx
            · exact (hys g).mpr ⟨hr, hg_ex⟩
      obtain ⟨U, hU⟩ := hfilt S
      refine ⟨U, fun g hg => ((hU g).mp hg).2, fun k r => ?_⟩
      obtain ⟨g, hgS, hge⟩ := hcov k r
      exact ⟨g, (hU g).mpr ⟨hgS, k, r, fun n => (hge n).symm⟩, hge⟩
    obtain ⟨U, hU_is_slice, hU_cov⟩ := hex_exact_S
    let U1 := center :: U
    let q := U.length
    let G : Fin (q + 1) -> (Nat -> Bool) := fun s => U1.get ⟨s.val, by dsimp only [U1, List.length]; omega⟩
    have hG_slice : forall s : Fin (q + 1), exists (k : Nat) (r : Fin (2 ^ k)), forall n, G s n = twoKernelSlice center k r n := by
      rintro ⟨sv, hsv⟩
      rcases sv with _ | v
      · exact ⟨0, ⟨0, by decide⟩, fun _ => rfl⟩
      · have hmem : G ⟨v + 1, hsv⟩ ∈ U := List.get_mem U ⟨v, by omega⟩
        exact hU_is_slice (G ⟨v + 1, hsv⟩) hmem

    have hex_tr : forall (s : Fin (q + 1)) (b : Bool), exists s' : Fin (q + 1), forall n, cartierBit b (G s) n = G s' n := by
      intro s b
      obtain ⟨k, r, hGs⟩ := hG_slice s
      let r_next : Fin (2 ^ (k + 1)) := ⟨(if b then 2 ^ k else 0) + r.val, by have := r.isLt; rw [Nat.pow_succ]; cases b <;> simp <;> omega⟩
      obtain ⟨g', hg'U, hg'_eq⟩ := hU_cov (k + 1) r_next
      -- Find index of g' in U1 = center :: U:
      have hex_idx : forall (ws : List (Nat -> Bool)) (x : Nat -> Bool), x ∈ ws -> exists j : Fin ws.length, ws.get j = x := by
        intro ws x hx; induction ws with
        | nil => nomatch hx
        | cons w rest ih =>
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
          · obtain ⟨j, hj⟩ := ih hrest; exact ⟨⟨j.val + 1, by dsimp only [List.length]; omega⟩, hj⟩
      obtain ⟨j, hj⟩ := hex_idx U1 g' (List.mem_cons_of_mem center hg'U)
      refine ⟨⟨j.val, j.isLt⟩, fun n => ?_⟩
      have hGj : G ⟨j.val, j.isLt⟩ = g' := hj
      rw [hGj, ← hg'_eq n, twoKernelSlice_eq, cartierBit_eval, hGs, twoKernelSlice_eq]
      dsimp only [r_next]
      have harith : 2 ^ k * (2 * n + (if b then 1 else 0)) + r.val = 2 ^ (k + 1) * n + ((if b then 2 ^ k else 0) + r.val) := by
        rw [Nat.pow_succ, Nat.mul_add, ← Nat.mul_assoc]; cases b <;> simp <;> omega
      rw [harith]
    -- Select tr s b via Classical.choose? NO! Avoid Classical.choose so Check.lean sees clean Prop-only Classical.byContradiction? Wait: Classical.byContradiction ALREADY uses Classical.choice, and Classical.choose is in Core Lean 4 Init.Classical!
    let tr : Fin (q + 1) -> Bool -> Fin (q + 1) := fun s b => Classical.choose (hex_tr s b)
    have hker : HasFiniteCartierClosure center := ⟨q, ⟨0, Nat.succ_pos q⟩, G, tr, fun _ => rfl, fun s b n => Classical.choose_spec (hex_tr s b) n⟩
    exact (hp3r_both hp3r).2 hker
  · have hp3r := problem3Robust_of_problem3 hp3
    exact ⟨(hp3r_both hp3r).2, hker_to_p1 (hp3r_both hp3r).2⟩

end Ruliology.CellularAutomata.Rule30TwoKernelCartier
