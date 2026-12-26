module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30LinearComplexity
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift

/-!
# Exact finite-window Walsh correlations for bi-infinite Rule 30

This module proves three exact integer finite-window Walsh-character cancellation laws for the
bi-infinite Rule 30 spacetime maps `spacetimeMap m j x = shiftCfg j (evol x m)`
(`Rule30Realization.evol` composed with `Rule30CurtisHedlundShift.shiftCfg`), conditional on an
arbitrary fixed exterior configuration `base : Int → Bool`.

For a strictly increasing finite list of integer sites `S` (`IsSortedStrict S`), `walshChar S x`
is the `{-1, 1}` spin product of `x` over `S`, and `sumBoolWin base lo len f` sums `f` over all
`2 ^ len` Boolean assignments to sites `[lo, lo + len)` while holding all exterior sites equal to
`base` (`Rule30LinearComplexity.setCell`). By `Rule30LightCone.evol_window` and
`Rule30LightCone.evol_flip_leftmost`, flipping site `a + (j - m)` via
`Rule30CurtisHedlundShift.flipSite` negates `walshChar (a :: rest) (spacetimeMap m j x)` while
flipping any site strictly left of `a + (j - m)` leaves it unchanged. One shared sign-cancellation
lemma yields all three results for every exterior configuration `base`:

- `all_order_walsh_correlation_vanishes`: for `r` factors (with `r` positive via `sStar : Fin r`),
  nonempty strictly increasing site lists `a s :: rest s`, arbitrary iterate counts `t s`, and a
  unique global minimizer `sStar : Fin r` whose shifted first site `a sStar + t sStar * (j - m)`
  is strictly less than `a s + t s * (j - m)` for every `s ≠ sStar` (ties among larger shifted
  first sites are permitted, and neither `j ≠ m` nor distinct times are required), the finite-window
  sum of `prodFinInt r (fun s => walshChar (a s :: rest s) (iterSpacetimeMap m j (t s) x))` vanishes
  identically whenever `a sStar + t sStar * (j - m)` lies in `[lo, lo + len)`.
- `koopman_walsh_orbit_orthonormal`: derived from the two-factor cancellation off the diagonal and
  unit squares on the diagonal; whenever `j ≠ m`, for every nonempty strictly increasing
  `a :: rest`, all iterate counts `n, n'`, and every window `[lo, lo + len)` containing both
  `a + n * (j - m)` and `a + n' * (j - m)`, the summed product of
  `walshChar (a :: rest) (iterSpacetimeMap m j n x)` and
  `walshChar (a :: rest) (iterSpacetimeMap m j n' x)` equals `2 ^ len` if `n = n'` and `0`
  otherwise.
- `koopman_walsh_min_shift`: derived from the one-factor (empty `W`) and two-factor (nonempty `W`)
  cancellations; for strictly increasing `a :: rest` and strictly increasing `W` with `a + (j - m)`
  and every site of `W` in `[lo, lo + len)`, a nonzero summed inner product
  `sumBoolWin base lo len (fun x => walshChar (a :: rest) (spacetimeMap m j x) * walshChar W x) ≠ 0`
  forces `W` to be nonempty with head `a + (j - m)`.

Prior work and scope. Under the fair-coin measure on `{0,1}^Z`, `Rule30Equivalents.Mixing`
proves independence of cells with distinct feet (`measure_inter_cells`), window independence
(`measure_window_inter_window`), and mixing of all orders (`mixing_all_orders`, using Mathlib);
here the cancellation is an exact integer finite-window sum conditional on any fixed exterior
`base` and permits ties above the unique minimum, even on a one-site window. Western Walsh
cancellation for a single cone apex appears in `Rule30WalshFourier`
(`chiral_western_spectrum_annihilation_and_balance`) and `Rule30Equivalents.AlgebraicDegree`
(`walsh_center_eq_zero`), `Rule30FixedWalsh` constructs a fixed twelve-site spatial score whose
Walsh coefficients of order below four vanish, and `Rule30AllOrderMarkovUniqueness` treats
pushforwards of Markov measures. Left-permutive evolution laws are reused from `Rule30LightCone`
and `Rule30ZeroBoundaryBarriers` (compare `Rule30EntropicBorders` and `Rule30Emulation`). These
identities hold for finite-window averages over bi-infinite configurations and do not settle
Rule 30 Prize Problem 2 for the single-seed center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WalshSpectralMixing
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers (evol_restart evol_shift_all)
open Ruliology.CellularAutomata.Rule30LightCone (evol_window evol_flip_leftmost)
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
  induction n with
  | zero =>
    unfold iterSpacetimeMap spacetimeMap shiftCfg evol
    funext i
    simp
  | succ n ih =>
    funext i
    simp only [iterSpacetimeMap, ih, spacetimeMap, shiftCfg]
    have hsh := (evol_shift_all (x := shiftCfg ((n : Int) * j) (evol x (n * m)))
      (x' := evol x (n * m)) (d := (n : Int) * j) (fun _ => rfl) m (i + j)).symm
    have hre := evol_restart x (n * m) m (i + j + (n : Int) * j)
    rw [hsh, hre]
    have hm : n * m + m = (n + 1) * m := by rw [Nat.succ_mul]
    have hj : i + j + (n : Int) * j = i + ((n + 1 : Nat) : Int) * j := by
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hcast, Int.add_mul, Int.one_mul]
      omega
    rw [hm, hj]

private theorem evol_flip_left_cone (m : Nat) :
    (∀ x i p, p < i - (m : Int) → evol (flipSite p x) m i = evol x m i) ∧
    (∀ x i, evol (flipSite (i - (m : Int)) x) m i = !(evol x m i)) :=
  ⟨fun x i p hp => evol_window (fun q h1 _ => by dsimp only [flipSite]; rw [ite_eq_right (by omega)]),
   fun x i => evol_flip_leftmost m i
     (fun q h1 _ => by dsimp only [flipSite]; rw [ite_eq_right (by omega)])
     (by dsimp only [flipSite]; rw [ite_eq_left rfl])⟩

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

private theorem sumBoolWin_eq_zero_of_flip_neg (base : Int → Bool) (lo : Int) (len : Nat)
    (p : Int) (hlo : lo ≤ p) (hhi : p < lo + (len : Int))
    (f : (Int → Bool) → Int) (hneg : ∀ x, f (flipSite p x) = -f x) :
    sumBoolWin base lo len f = 0 := by
  have hflip := sumBoolWin_flip base lo len p hlo hhi f
  have hfn : (fun x => f (flipSite p x)) = fun x => -f x := funext hneg
  rw [hfn, sumBoolWin_neg] at hflip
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

private theorem walsh_prod_sum_zero (m : Nat) (j : Int)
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
  refine sumBoolWin_eq_zero_of_flip_neg base lo len pStar hlo hhi _ (fun x => ?_)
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

/-- Exact finite-window `r`-fold Walsh correlation vanishing: for any `m : Nat`, `j : Int`,
`r` nonempty strictly increasing site lists `a s :: rest s` (`r` positive via `sStar : Fin r`),
arbitrary iterate counts `t s`, and a unique global minimizer `sStar : Fin r` whose shifted first
site `a sStar + t sStar * (j - m)` is strictly less than `a s + t s * (j - m)` for every
`s ≠ sStar` (ties among larger shifted first sites allowed), for every fixed exterior `base` and
window `[lo, lo + len)` containing `a sStar + t sStar * (j - m)`, the summed `r`-fold product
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
      prodFinInt r (fun s => walshChar (a s :: rest s) (iterSpacetimeMap m j (t s) x))) = 0 :=
  walsh_prod_sum_zero m j r a rest hS t sStar huniq base lo len hlo hhi

/-- Exact finite-window Walsh min-shift for `spacetimeMap m j`: for any `m : Nat`, `j : Int`,
nonempty strictly increasing `a :: rest`, strictly increasing `W`, fixed exterior `base`, and
window `[lo, lo + len)` containing `a + (j - m)` and every site of `W`, a nonzero summed inner
product `sumBoolWin base lo len (fun x => walshChar (a :: rest) (spacetimeMap m j x) * walshChar W x) ≠ 0`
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
    have hz := walsh_prod_sum_zero m j 1 (fun _ => a) (fun _ => rest) (fun _ => hS)
      (fun _ => 1) ⟨0, by decide⟩
      (fun s hs => absurd (Fin.ext (by omega)) hs)
      base lo len (by simpa using ha_lo) (by simpa using ha_hi)
    have hfun : (fun x => walshChar (a :: rest) (spacetimeMap m j x) * walshChar [] x) =
        (fun x => prodFinInt 1 (fun _ => walshChar (a :: rest) (iterSpacetimeMap m j 1 x))) := by
      funext x
      simp [prodFinInt, iterSpacetimeMap, walshChar, walshParity]
    rw [hfun]
    exact hz
  | b :: restW =>
    refine ⟨b, restW, rfl, ?_⟩
    by_cases hbeq : b = a + (j - (m : Int))
    · exact hbeq
    · exfalso
      apply hne
      let a2 : Fin 2 → Int := fun s => if s.val = 0 then a else b
      let rest2 : Fin 2 → List Int := fun s => if s.val = 0 then rest else restW
      let t2 : Fin 2 → Nat := fun s => if s.val = 0 then 1 else 0
      have hS2 : ∀ s : Fin 2, IsSortedStrict (a2 s :: rest2 s) := by
        intro s
        rcases s with ⟨v, hv⟩
        match v with
        | 0 => exact hS
        | 1 => exact hW
      have hfun : (fun x => walshChar (a :: rest) (spacetimeMap m j x) * walshChar (b :: restW) x) =
          (fun x => prodFinInt 2 (fun s => walshChar (a2 s :: rest2 s) (iterSpacetimeMap m j (t2 s) x))) := by
        funext x
        simp only [prodFinInt, a2, rest2, t2, Int.mul_one]
        exact Int.mul_comm _ _
      rw [hfun]
      rcases Int.lt_or_gt_of_ne hbeq with hlt | hgt
      · have hb_win := hW_win b (List.Mem.head _)
        refine walsh_prod_sum_zero m j 2 a2 rest2 hS2 t2 ⟨1, by decide⟩ ?_ base lo len
          (by simpa [a2, t2] using hb_win.1) (by simpa [a2, t2] using hb_win.2)
        intro s hs
        rcases s with ⟨v, hv⟩
        match v with
        | 0 => simpa [a2, t2] using hlt
        | 1 => exact absurd rfl hs
      · refine walsh_prod_sum_zero m j 2 a2 rest2 hS2 t2 ⟨0, by decide⟩ ?_ base lo len
          (by simpa [a2, t2] using ha_lo) (by simpa [a2, t2] using ha_hi)
        intro s hs
        rcases s with ⟨v, hv⟩
        match v with
        | 0 => exact absurd rfl hs
        | 1 => simpa [a2, t2] using hgt

/-- Exact finite-window orbit orthogonality for off-lightcone spacetime maps (`j ≠ m`): for every
nonempty strictly increasing `a :: rest`, all iterate counts `n, n'`, fixed exterior `base`, and
window `[lo, lo + len)` containing both `a + n * (j - m)` and `a + n' * (j - m)`, the summed
product of `walshChar (a :: rest) (iterSpacetimeMap m j n x)` and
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
    let t2 : Fin 2 → Nat := fun s => if s.val = 0 then n else n'
    have hfun : (fun x => walshChar (a :: rest) (iterSpacetimeMap m j n x) *
          walshChar (a :: rest) (iterSpacetimeMap m j n' x)) =
        (fun x => prodFinInt 2 (fun s => walshChar (a :: rest) (iterSpacetimeMap m j (t2 s) x))) := by
      funext x
      simp only [prodFinInt, t2, Int.mul_one]
      exact Int.mul_comm _ _
    rw [hfun]
    rcases Int.lt_or_gt_of_ne hp_ne with hlt | hgt
    · refine walsh_prod_sum_zero m j 2 (fun _ => a) (fun _ => rest) (fun _ => hS) t2 ⟨0, by decide⟩
        ?_ base lo len (by simpa [t2] using hn_lo) (by simpa [t2] using hn_hi)
      intro s hs
      rcases s with ⟨v, hv⟩
      match v with
      | 0 => exact absurd rfl hs
      | 1 => dsimp only [t2]; exact hlt
    · refine walsh_prod_sum_zero m j 2 (fun _ => a) (fun _ => rest) (fun _ => hS) t2 ⟨1, by decide⟩
        ?_ base lo len (by simpa [t2] using hn'_lo) (by simpa [t2] using hn'_hi)
      intro s hs
      rcases s with ⟨v, hv⟩
      match v with
      | 0 => dsimp only [t2]; exact hgt
      | 1 => exact absurd rfl hs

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
