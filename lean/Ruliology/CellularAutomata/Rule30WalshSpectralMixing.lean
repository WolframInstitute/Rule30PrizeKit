module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LinearComplexity
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift

/-!
# Exact finite-window Walsh min-shift, orbit orthogonality, and all-order mixing for bi-infinite Rule 30

This module proves three exact integer finite-window Walsh-character identities for the bi-infinite
Rule 30 spacetime maps `spacetimeMap m j x = shiftCfg j (evol x m)` (`Rule30Realization.evol`
composed with spatial translation `Rule30CurtisHedlundShift.shiftCfg`).

For a strictly increasing finite list of integer sites `S` (`IsSortedStrict S`), `walshChar S x`
is the `{-1, 1}` spin product of `x` over `S`, and `sumBoolWin base lo len f` sums `f` over all
`2 ^ len` Boolean assignments to sites `[lo, lo + len)` while holding all exterior sites equal to
`base` (`Rule30LinearComplexity.setCell`). Because Rule 30 is left-permutive, flipping site
`a + (j - m)` negates `walshChar (a :: rest) (spacetimeMap m j x)` while flipping any site strictly
left of `a + (j - m)` leaves it unchanged. Pairing configurations via `Rule30CurtisHedlundShift.flipSite`
yields three exact cancellation laws, each valid for every exterior configuration `base`:

- `koopman_walsh_min_shift`: if `sumBoolWin base lo len (fun x => walshChar (a :: rest) (spacetimeMap m j x) * walshChar W x) ≠ 0`
  for strictly increasing `a :: rest` and `W` with `a + (j - m)` and every site of `W` in
  `[lo, lo + len)`, then `W` is nonempty and its minimum site equals `a + (j - m)`.
- `koopman_walsh_orbit_orthonormal`: whenever `j ≠ m`, for every nonempty strictly increasing
  `a :: rest`, all iterate counts `n, n'`, and every window `[lo, lo + len)` containing both
  `a + n * (j - m)` and `a + n' * (j - m)`, the summed product of
  `walshChar (a :: rest) (iterSpacetimeMap m j n x)` and
  `walshChar (a :: rest) (iterSpacetimeMap m j n' x)` equals `2 ^ len` if `n = n'` and `0`
  otherwise.
- `all_order_walsh_correlation_vanishes`: for every `r`, nonempty strictly increasing site lists
  `a s :: rest s` (`s : Fin r`), iterate counts `t s`, and unique minimizer `sStar : Fin r` of
  `a s + t s * (j - m)`, the finite-window sum of the `r`-fold product
  `prodFinInt r (fun s => walshChar (a s :: rest s) (iterSpacetimeMap m j (t s) x))` vanishes
  identically whenever `a sStar + t sStar * (j - m)` lies in `[lo, lo + len)`.

Prior work and scope. Finite-window Walsh-Hadamard transforms of the single-cone apex appear in
`Rule30WalshFourier` and `Rule30FixedWalsh`; left-permutive preimage structure is used in
`Rule30EntropicBorders`, `Rule30Emulation`, and `Rule30AllOrderMarkovUniqueness`. The identities
proved here hold for uniform finite-window averages over bi-infinite configurations and do not
settle Rule 30 Prize Problem 2 for the single-seed center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WalshSpectralMixing
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LinearComplexity (setCell)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (shiftCfg flipSite)

/-- Bi-infinite Rule 30 spacetime map `Phi_{m,j} = sigma^j o F^m`: apply `m` steps of
`Rule30Realization.evol` followed by spatial translation `shiftCfg j`. -/
def spacetimeMap (m : Nat) (j : Int) (x : Int → Bool) : Int → Bool :=
  shiftCfg j (evol x m)

/-- `n`-fold iterate of `spacetimeMap m j`. -/
def iterSpacetimeMap (m : Nat) (j : Int) : Nat → (Int → Bool) → (Int → Bool)
  | 0, x => x
  | n + 1, x => spacetimeMap m j (iterSpacetimeMap m j n x)

/-- Strictly increasing finite list of integer coordinates. -/
def IsSortedStrict : List Int → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ IsSortedStrict (b :: rest)

/-- Boolean parity of configuration `x` across the integer sites in `S`. -/
def walshParity : List Int → (Int → Bool) → Bool
  | [], _ => false
  | i :: rest, x => xor (x i) (walshParity rest x)

/-- Integer Walsh character `chi_S(x) = (-1)^(walshParity S x)` in `{-1, 1}`. -/
def walshChar (S : List Int) (x : Int → Bool) : Int :=
  if walshParity S x then -1 else 1

/-- Exact sum of `f` over all `2 ^ len` Boolean assignments to `[lo, lo + len)`, with every
site outside `[lo, lo + len)` held equal to `base`. -/
def sumBoolWin (base : Int → Bool) (lo : Int) : Nat → ((Int → Bool) → Int) → Int
  | 0, f => f base
  | n + 1, f =>
    sumBoolWin base lo n (fun x => f (setCell x (lo + (n : Int)) false)) +
    sumBoolWin base lo n (fun x => f (setCell x (lo + (n : Int)) true))

/-- Finite integer product over `Fin r`. -/
def prodFinInt : (r : Nat) → (Fin r → Int) → Int
  | 0, _ => 1
  | r + 1, f => f ⟨r, Nat.lt_succ_self r⟩ * prodFinInt r (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem iterSpacetimeMap_eq_spacetimeMap (m : Nat) (j : Int) (n : Nat) (x : Int → Bool) :
    iterSpacetimeMap m j n x = spacetimeMap (n * m) ((n : Int) * j) x := by
  have hevol_shift : ∀ (k : Nat) (d : Int) (y : Int → Bool),
      evol (shiftCfg d y) k = shiftCfg d (evol y k) := by
    intro k d y
    induction k with
    | zero => rfl
    | succ k ih =>
      funext i
      show rule (evol (shiftCfg d y) k (i - 1)) (evol (shiftCfg d y) k i) (evol (shiftCfg d y) k (i + 1)) =
        rule (evol y k (i + d - 1)) (evol y k (i + d)) (evol y k (i + d + 1))
      rw [ih]
      dsimp only [shiftCfg]
      rw [show i - 1 + d = i + d - 1 by omega, show i + 1 + d = i + d + 1 by omega]
  have hevol_add : ∀ (a b : Nat) (y : Int → Bool),
      evol y (a + b) = evol (evol y b) a := by
    intro a b y
    induction a with
    | zero => simp [evol]
    | succ a ih =>
      funext i
      rw [Nat.succ_add]
      show rule (evol y (a + b) (i - 1)) (evol y (a + b) i) (evol y (a + b) (i + 1)) =
        rule (evol (evol y b) a (i - 1)) (evol (evol y b) a i) (evol (evol y b) a (i + 1))
      rw [ih]
  have hshift_add : ∀ (d1 d2 : Int) (y : Int → Bool),
      shiftCfg d1 (shiftCfg d2 y) = shiftCfg (d1 + d2) y := by
    intro d1 d2 y
    funext i
    dsimp only [shiftCfg]
    congr 1
    omega
  induction n with
  | zero =>
    unfold iterSpacetimeMap spacetimeMap shiftCfg evol
    funext i
    simp
  | succ n ih =>
    simp only [iterSpacetimeMap, ih, spacetimeMap]
    rw [hevol_shift, hshift_add, ← hevol_add]
    have hm : m + n * m = (n + 1) * m := by rw [Nat.succ_mul, Nat.add_comm]
    have hj : j + (n : Int) * j = ((n + 1 : Nat) : Int) * j := by
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul, Int.add_comm]
    rw [hm, hj]

private theorem evol_flip_left_cone (m : Nat) :
    (∀ x i p, p < i - (m : Int) → evol (flipSite p x) m i = evol x m i) ∧
    (∀ x i, evol (flipSite (i - (m : Int)) x) m i = !(evol x m i)) := by
  induction m with
  | zero =>
    refine ⟨fun x i p hp => ?_, fun x i => ?_⟩
    · simp [evol, flipSite, show i ≠ p by omega]
    · simp [evol, flipSite]
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · intro x i p hp
      simp only [evol]
      rw [ih.1 x (i - 1) p (by omega), ih.1 x i p (by omega), ih.1 x (i + 1) p (by omega)]
    · intro x i
      simp only [evol, rule]
      have h1 : i - ((m + 1 : Nat) : Int) = (i - 1) - (m : Int) := by omega
      rw [h1, ih.2 x (i - 1), ih.1 x i ((i - 1) - (m : Int)) (by omega),
          ih.1 x (i + 1) ((i - 1) - (m : Int)) (by omega)]
      cases evol x m (i - 1) <;> cases (evol x m i || evol x m (i + 1)) <;> rfl

private theorem sortedStrict_head_lt {a : Int} {rest : List Int}
    (hs : IsSortedStrict (a :: rest)) : ∀ b ∈ rest, a < b := by
  induction rest generalizing a with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro b hb
    cases hb with
    | head => exact hs.1
    | tail _ hmem => exact Int.lt_trans hs.1 (ih hs.2 b hmem)

private theorem walshChar_flip_left_cone (m : Nat) (j : Int) {a : Int} {rest : List Int}
    (hs : IsSortedStrict (a :: rest)) (x : Int → Bool) :
    (∀ p, p < a + (j - (m : Int)) →
      walshChar (a :: rest) (spacetimeMap m j (flipSite p x)) =
        walshChar (a :: rest) (spacetimeMap m j x)) ∧
    walshChar (a :: rest) (spacetimeMap m j (flipSite (a + (j - (m : Int))) x)) =
      -walshChar (a :: rest) (spacetimeMap m j x) := by
  have hrest_unchanged : ∀ p, p ≤ a + (j - (m : Int)) →
      walshParity rest (spacetimeMap m j (flipSite p x)) =
        walshParity rest (spacetimeMap m j x) := by
    intro p hp
    have hmem : ∀ l : List Int, (∀ b ∈ l, a < b) →
        walshParity l (spacetimeMap m j (flipSite p x)) =
          walshParity l (spacetimeMap m j x) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons b bs ihb =>
        simp only [walshParity, ihb (fun c hc => hl c (List.Mem.tail _ hc))]
        have hb : a < b := hl b (List.Mem.head _)
        dsimp only [spacetimeMap, shiftCfg]
        rw [(evol_flip_left_cone m).1 x (b + j) p (by omega)]
    exact hmem rest (sortedStrict_head_lt hs)
  refine ⟨fun p hp => ?_, ?_⟩
  · unfold walshChar walshParity
    rw [hrest_unchanged p (by omega)]
    unfold spacetimeMap shiftCfg
    rw [(evol_flip_left_cone m).1 x (a + j) p (by omega)]
  · unfold walshChar walshParity
    rw [hrest_unchanged (a + (j - (m : Int))) (by omega)]
    unfold spacetimeMap shiftCfg
    have hidx : a + (j - (m : Int)) = (a + j) - (m : Int) := by omega
    rw [hidx, (evol_flip_left_cone m).2 x (a + j)]
    cases evol x m (a + j) <;> cases walshParity rest (fun i => evol x m (i + j)) <;> rfl

private theorem sumBoolWin_const (base : Int → Bool) (lo : Int) (len : Nat) (c : Int) :
    sumBoolWin base lo len (fun _ => c) = (2 : Int) ^ len * c := by
  induction len with
  | zero => simp [sumBoolWin]
  | succ n ih =>
    simp only [sumBoolWin, ih, Int.pow_succ]
    rw [Int.mul_comm ((2 : Int) ^ n) 2, Int.mul_assoc]
    omega

private theorem sumBoolWin_neg (base : Int → Bool) (lo : Int) (len : Nat) (f : (Int → Bool) → Int) :
    sumBoolWin base lo len (fun x => -f x) = -sumBoolWin base lo len f := by
  induction len generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [sumBoolWin, ih]
    omega

private theorem sumBoolWin_flip (base : Int → Bool) (lo : Int) (len : Nat) (p : Int)
    (hlo : lo ≤ p) (hhi : p < lo + (len : Int)) (f : (Int → Bool) → Int) :
    sumBoolWin base lo len (fun x => f (flipSite p x)) = sumBoolWin base lo len f := by
  induction len generalizing f with
  | zero => omega
  | succ n ih =>
    simp only [sumBoolWin]
    by_cases hp : p = lo + (n : Int)
    · subst hp
      have h0 : ∀ x, flipSite (lo + (n : Int)) (setCell x (lo + (n : Int)) false) =
          setCell x (lo + (n : Int)) true := fun x => by
        funext i
        dsimp only [flipSite, setCell]
        split <;> simp [*]
      have h1 : ∀ x, flipSite (lo + (n : Int)) (setCell x (lo + (n : Int)) true) =
          setCell x (lo + (n : Int)) false := fun x => by
        funext i
        dsimp only [flipSite, setCell]
        split <;> simp [*]
      simp only [h0, h1]
      omega
    · have hlt : p < lo + (n : Int) := by omega
      have hc : ∀ b x, flipSite p (setCell x (lo + (n : Int)) b) =
          setCell (flipSite p x) (lo + (n : Int)) b := fun b x => by
        funext i
        dsimp only [flipSite, setCell]
        by_cases hip : i = p
        · subst hip; simp [hp]
        · by_cases hin : i = lo + (n : Int)
          · subst hin; simp [hip]
          · simp [hip, hin]
      simp only [hc]
      rw [ih hlt (fun x => f (setCell x (lo + (n : Int)) false)),
          ih hlt (fun x => f (setCell x (lo + (n : Int)) true))]

/-- Exact finite-window Walsh min-shift for `spacetimeMap m j`: for any `m : Nat`, `j : Int`,
nonempty strictly increasing `a :: rest`, strictly increasing `W`, exterior `base`, and window
`[lo, lo + len)` containing `a + (j - m)` and every element of `W`, a nonzero summed inner product
`sumBoolWin base lo len (fun x => walshChar (a :: rest) (spacetimeMap m j x) * walshChar W x) ≠ 0`
forces `W` to be nonempty with head equal to `a + (j - m)`. -/
theorem koopman_walsh_min_shift (m : Nat) (j : Int)
    (a : Int) (rest : List Int) (hS : IsSortedStrict (a :: rest))
    (W : List Int) (hW : IsSortedStrict W)
    (base : Int → Bool) (lo : Int) (len : Nat)
    (ha_lo : lo ≤ a + (j - (m : Int))) (ha_hi : a + (j - (m : Int)) < lo + (len : Int))
    (hW_win : ∀ w ∈ W, lo ≤ w ∧ w < lo + (len : Int)) :
    sumBoolWin base lo len (fun x => walshChar (a :: rest) (spacetimeMap m j x) * walshChar W x) ≠ 0 →
    ∃ b restW, W = b :: restW ∧ b = a + (j - (m : Int)) := by
  intro hne
  match W with
  | [] =>
    exfalso
    apply hne
    let p := a + (j - (m : Int))
    have hflip := sumBoolWin_flip base lo len p ha_lo ha_hi
      (fun x => walshChar (a :: rest) (spacetimeMap m j x) * walshChar [] x)
    have hneg : (fun x => walshChar (a :: rest) (spacetimeMap m j (flipSite p x)) *
          walshChar [] (flipSite p x)) =
        fun x => -(walshChar (a :: rest) (spacetimeMap m j x) * walshChar [] x) := by
      funext x
      rw [(walshChar_flip_left_cone m j hS x).2]
      simp [walshChar, walshParity]
    rw [hneg, sumBoolWin_neg] at hflip
    omega
  | b :: restW =>
    refine ⟨b, restW, rfl, ?_⟩
    by_cases hbeq : b = a + (j - (m : Int))
    · exact hbeq
    · exfalso
      apply hne
      rcases Int.lt_or_gt_of_ne hbeq with hlt | hgt
      · have hb_win := hW_win b (List.Mem.head _)
        have hflip := sumBoolWin_flip base lo len b hb_win.1 hb_win.2
          (fun x => walshChar (a :: rest) (spacetimeMap m j x) * walshChar (b :: restW) x)
        have hneg : (fun x => walshChar (a :: rest) (spacetimeMap m j (flipSite b x)) *
              walshChar (b :: restW) (flipSite b x)) =
            fun x => -(walshChar (a :: rest) (spacetimeMap m j x) * walshChar (b :: restW) x) := by
          funext x
          rw [(walshChar_flip_left_cone m j hS x).1 b hlt]
          have hw := (walshChar_flip_left_cone 0 0 hW x).2
          have hs0 : ∀ y, spacetimeMap 0 0 y = y := fun y =>
            funext (fun i => by dsimp only [spacetimeMap, shiftCfg, evol]; simp)
          rw [hs0, hs0, show b + (0 - ((0 : Nat) : Int)) = b by omega] at hw
          rw [hw, Int.mul_neg]
        rw [hneg, sumBoolWin_neg] at hflip
        omega
      · let p := a + (j - (m : Int))
        have hflip := sumBoolWin_flip base lo len p ha_lo ha_hi
          (fun x => walshChar (a :: rest) (spacetimeMap m j x) * walshChar (b :: restW) x)
        have hneg : (fun x => walshChar (a :: rest) (spacetimeMap m j (flipSite p x)) *
              walshChar (b :: restW) (flipSite p x)) =
            fun x => -(walshChar (a :: rest) (spacetimeMap m j x) * walshChar (b :: restW) x) := by
          funext x
          rw [(walshChar_flip_left_cone m j hS x).2]
          have hw := (walshChar_flip_left_cone 0 0 hW x).1 p (by omega)
          have hs0 : ∀ y, spacetimeMap 0 0 y = y := fun y =>
            funext (fun i => by dsimp only [spacetimeMap, shiftCfg, evol]; simp)
          rw [hs0, hs0] at hw
          rw [hw, Int.neg_mul]
        rw [hneg, sumBoolWin_neg] at hflip
        omega

/-- Exact finite-window orbit orthogonality for off-lightcone spacetime maps (`j ≠ m`): for every
nonempty strictly increasing `a :: rest`, all iterate counts `n, n'`, exterior `base`, and window
`[lo, lo + len)` containing both `a + n * (j - m)` and `a + n' * (j - m)`, the summed product of
`walshChar (a :: rest) (iterSpacetimeMap m j n x)` and
`walshChar (a :: rest) (iterSpacetimeMap m j n' x)` equals `2 ^ len` when `n = n'` and `0`
otherwise. -/
theorem koopman_walsh_orbit_orthonormal (m : Nat) (j : Int) (hjm : j ≠ (m : Int))
    (a : Int) (rest : List Int) (hS : IsSortedStrict (a :: rest))
    (n n' : Nat) (base : Int → Bool) (lo : Int) (len : Nat)
    (hn_lo : lo ≤ a + (n : Int) * (j - (m : Int)))
    (hn_hi : a + (n : Int) * (j - (m : Int)) < lo + (len : Int))
    (hn'_lo : lo ≤ a + (n' : Int) * (j - (m : Int)))
    (hn'_hi : a + (n' : Int) * (j - (m : Int)) < lo + (len : Int)) :
    sumBoolWin base lo len
      (fun x => walshChar (a :: rest) (iterSpacetimeMap m j n x) *
                walshChar (a :: rest) (iterSpacetimeMap m j n' x)) =
    if n = n' then (2 : Int) ^ len else 0 := by
  by_cases heq : n = n'
  · subst heq
    simp only [↓reduceIte]
    have h1 : (fun x => walshChar (a :: rest) (iterSpacetimeMap m j n x) *
        walshChar (a :: rest) (iterSpacetimeMap m j n x)) = fun _ => 1 := by
      funext x
      unfold walshChar
      cases walshParity (a :: rest) (iterSpacetimeMap m j n x) <;> rfl
    rw [h1, sumBoolWin_const, Int.mul_one]
  · simp only [heq, ↓reduceIte]
    let p1 := a + (n : Int) * (j - (m : Int))
    let p2 := a + (n' : Int) * (j - (m : Int))
    have hp_ne : p1 ≠ p2 := by
      intro h
      have hdiff : ((n : Int) - (n' : Int)) * (j - (m : Int)) = 0 := by
        have h1 : (n : Int) * (j - (m : Int)) = (n' : Int) * (j - (m : Int)) := by omega
        rw [Int.sub_mul, h1, Int.sub_self]
      rcases Int.mul_eq_zero.mp hdiff with h1 | h2
      · exact heq (by omega)
      · exact hjm (by omega)
    have hiter_eq1 : ∀ x, iterSpacetimeMap m j n x = spacetimeMap (n * m) ((n : Int) * j) x :=
      iterSpacetimeMap_eq_spacetimeMap m j n
    have hiter_eq2 : ∀ x, iterSpacetimeMap m j n' x = spacetimeMap (n' * m) ((n' : Int) * j) x :=
      iterSpacetimeMap_eq_spacetimeMap m j n'
    have hp1_eq : a + ((n : Int) * j - ((n * m : Nat) : Int)) = p1 := by
      dsimp only [p1]; rw [Int.natCast_mul, Int.mul_sub]
    have hp2_eq : a + ((n' : Int) * j - ((n' * m : Nat) : Int)) = p2 := by
      dsimp only [p2]; rw [Int.natCast_mul, Int.mul_sub]
    rcases Int.lt_or_gt_of_ne hp_ne with hlt | hgt
    · have hflip := sumBoolWin_flip base lo len p1 hn_lo hn_hi
        (fun x => walshChar (a :: rest) (iterSpacetimeMap m j n x) *
                  walshChar (a :: rest) (iterSpacetimeMap m j n' x))
      have hneg : (fun x => walshChar (a :: rest) (iterSpacetimeMap m j n (flipSite p1 x)) *
            walshChar (a :: rest) (iterSpacetimeMap m j n' (flipSite p1 x))) =
          fun x => -(walshChar (a :: rest) (iterSpacetimeMap m j n x) *
                     walshChar (a :: rest) (iterSpacetimeMap m j n' x)) := by
        funext x
        rw [hiter_eq1, hiter_eq2, hiter_eq1, hiter_eq2]
        have hf1 := (walshChar_flip_left_cone (n * m) ((n : Int) * j) hS x).2
        have hf2 := (walshChar_flip_left_cone (n' * m) ((n' : Int) * j) hS x).1 p1 (by rw [hp2_eq]; exact hlt)
        rw [hp1_eq] at hf1
        rw [hf1, hf2, Int.neg_mul]
      rw [hneg, sumBoolWin_neg] at hflip
      omega
    · have hflip := sumBoolWin_flip base lo len p2 hn'_lo hn'_hi
        (fun x => walshChar (a :: rest) (iterSpacetimeMap m j n x) *
                  walshChar (a :: rest) (iterSpacetimeMap m j n' x))
      have hneg : (fun x => walshChar (a :: rest) (iterSpacetimeMap m j n (flipSite p2 x)) *
            walshChar (a :: rest) (iterSpacetimeMap m j n' (flipSite p2 x))) =
          fun x => -(walshChar (a :: rest) (iterSpacetimeMap m j n x) *
                     walshChar (a :: rest) (iterSpacetimeMap m j n' x)) := by
        funext x
        rw [hiter_eq1, hiter_eq2, hiter_eq1, hiter_eq2]
        have hf1 := (walshChar_flip_left_cone (n * m) ((n : Int) * j) hS x).1 p2 (by rw [hp1_eq]; exact hgt)
        have hf2 := (walshChar_flip_left_cone (n' * m) ((n' : Int) * j) hS x).2
        rw [hp2_eq] at hf2
        rw [hf1, hf2, Int.mul_neg]
      rw [hneg, sumBoolWin_neg] at hflip
      omega

private theorem prodFinInt_flip_unique (r : Nat) (sStar : Fin r) (f g : Fin r → Int)
    (hstar : f sStar = -g sStar) (hother : ∀ s : Fin r, s ≠ sStar → f s = g s) :
    prodFinInt r f = -prodFinInt r g := by
  induction r with
  | zero => exact Fin.elim0 sStar
  | succ r ih =>
    simp only [prodFinInt]
    by_cases hlast : sStar.val = r
    · have hsEq : sStar = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hlast
      have hrest : (fun i : Fin r => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
          fun i : Fin r => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
        funext i
        exact hother ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega)
      rw [← hsEq, hstar, hrest, Int.neg_mul]
    · have hlt : sStar.val < r := by omega
      have hlast_ne : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) ≠ sStar := fun h =>
        hlast (congrArg Fin.val h).symm
      rw [hother ⟨r, Nat.lt_succ_self r⟩ hlast_ne]
      have ih' := ih ⟨sStar.val, hlt⟩
        (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (by simpa using hstar)
        (fun i hi => hother ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (fun h =>
          hi (Fin.ext (show i.val = sStar.val from congrArg Fin.val h))))
      rw [ih', Int.mul_neg]

/-- Exact finite-window `r`-fold Walsh correlation vanishing: for any `m : Nat`, `j : Int`,
`r` nonempty strictly increasing site lists `a s :: rest s`, iterate counts `t s`, and a unique
minimizer `sStar : Fin r` of `a s + t s * (j - m)`, for every exterior `base` and window
`[lo, lo + len)` containing `a sStar + t sStar * (j - m)`, the summed `r`-fold product
`sumBoolWin base lo len (fun x => prodFinInt r (fun s => walshChar (a s :: rest s) (iterSpacetimeMap m j (t s) x)))`
equals `0`. -/
theorem all_order_walsh_correlation_vanishes (m : Nat) (j : Int)
    (r : Nat) (a : Fin r → Int) (rest : Fin r → List Int)
    (hS : ∀ s : Fin r, IsSortedStrict (a s :: rest s))
    (t : Fin r → Nat) (sStar : Fin r)
    (huniq : ∀ s : Fin r, s ≠ sStar →
      a sStar + (t sStar : Int) * (j - (m : Int)) < a s + (t s : Int) * (j - (m : Int)))
    (base : Int → Bool) (lo : Int) (len : Nat)
    (hlo : lo ≤ a sStar + (t sStar : Int) * (j - (m : Int)))
    (hhi : a sStar + (t sStar : Int) * (j - (m : Int)) < lo + (len : Int)) :
    sumBoolWin base lo len (fun x =>
      prodFinInt r (fun s => walshChar (a s :: rest s) (iterSpacetimeMap m j (t s) x))) = 0 := by
  let pStar := a sStar + (t sStar : Int) * (j - (m : Int))
  have hflip := sumBoolWin_flip base lo len pStar hlo hhi
    (fun x => prodFinInt r (fun s => walshChar (a s :: rest s) (iterSpacetimeMap m j (t s) x)))
  have hneg : (fun x => prodFinInt r (fun s => walshChar (a s :: rest s) (iterSpacetimeMap m j (t s) (flipSite pStar x)))) =
      fun x => -prodFinInt r (fun s => walshChar (a s :: rest s) (iterSpacetimeMap m j (t s) x)) := by
    funext x
    apply prodFinInt_flip_unique r sStar
    · rw [iterSpacetimeMap_eq_spacetimeMap, iterSpacetimeMap_eq_spacetimeMap]
      have hp : a sStar + ((t sStar : Int) * j - ((t sStar * m : Nat) : Int)) = pStar := by
        dsimp only [pStar]; rw [Int.natCast_mul, Int.mul_sub]
      have hf := (walshChar_flip_left_cone (t sStar * m) ((t sStar : Int) * j) (hS sStar) x).2
      rwa [hp] at hf
    · intro s hs
      rw [iterSpacetimeMap_eq_spacetimeMap, iterSpacetimeMap_eq_spacetimeMap]
      have hp : a s + ((t s : Int) * j - ((t s * m : Nat) : Int)) = a s + (t s : Int) * (j - (m : Int)) := by
        rw [Int.natCast_mul, Int.mul_sub]
      exact (walshChar_flip_left_cone (t s * m) ((t s : Int) * j) (hS s) x).1 pStar (by rw [hp]; exact huniq s hs)
  rw [hneg, sumBoolWin_neg] at hflip
  omega

-- Calibration check: explicit nonzero Walsh coefficients and orthogonality at m = 1, j = 0, S = [0].
private example :
    sumBoolWin (fun _ => false) (-1) 3 (fun x => walshChar [0] (spacetimeMap 1 0 x) * walshChar [-1] x) = -4 ∧
    sumBoolWin (fun _ => false) (-1) 3 (fun x => walshChar [0] (spacetimeMap 1 0 x) * walshChar [-1, 0, 1] x) = 4 ∧
    sumBoolWin (fun _ => false) (-1) 3 (fun x => walshChar [0] (spacetimeMap 1 0 x) * walshChar [0] x) = 0 ∧
    sumBoolWin (fun _ => false) (-1) 3
      (fun x => walshChar [0] (iterSpacetimeMap 1 0 0 x) * walshChar [0] (iterSpacetimeMap 1 0 1 x)) = 0 ∧
    sumBoolWin (fun _ => false) (-1) 3
      (fun x => walshChar [0] (iterSpacetimeMap 1 0 1 x) * walshChar [0] (iterSpacetimeMap 1 0 1 x)) = 8 := by
  decide

end Ruliology.CellularAutomata.Rule30WalshSpectralMixing
