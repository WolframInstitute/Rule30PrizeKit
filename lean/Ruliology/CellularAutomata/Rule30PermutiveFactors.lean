module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30AffineFactors
public import Ruliology.CellularAutomata.Rule30RightPermutiveFactors
public import Ruliology.CellularAutomata.Rule30LeftPermutiveFactors

/-!
# All-width, all-lag permutive Boolean factors of Rule 30

Classification of minimal-span permutive (left-, right-, or bi-permutive) Boolean sliding-block
local factors of every positive iterate `Rule30Realization.evol · k` (`k ≥ 1`) under
arbitrary-radius local updates `G` (`Rule30CurtisHedlundShift.OriginLocal r G`), building directly
on `Rule30LeftPermutiveFactors`, `Rule30RightPermutiveFactors`, and `Rule30AffineFactors`
(`PiB`, `MinimalSpan`):

1. `leftPermutive_all_lag_classification`: for every width `w ≥ 2` and lag `k ≥ 1`, every
   minimal-span left-permutive Boolean local factor `piLP w Q` of `evol · k` under `OriginLocal r G`
   has odd width `w = 2 * t + 1` (`t ≥ 1`) and equals `fun x i => xor (evol x t (i + t)) q0` for
   some `q0 : Bool` (in particular, no even-width factor exists). The proof eliminates the
   `Q 0^{w - 1} = Q 1^{w - 1} = false` branch for all `w ≥ 4, k ≥ 1` by iterating the localized
   normal form to a multiple lag `K = n * k` and constructing boundary-solved inputs whose
   right-end flip sensitivity contradicts direct Rule 30 evolution, then combines with
   `Rule30LeftPermutiveFactors` (`leftPermutive_delta_zero_forces_f1_factor`,
   `leftPermutive_f1_descent_step`, `leftPermutive_width3_classification`) and the width-2
   bipermutive case via `Rule30RightPermutiveFactors.rightPermutive_not_local_factor`.
2. `permutive_all_lag_classification`: unifying `leftPermutive_all_lag_classification` and
   `Rule30RightPermutiveFactors.rightPermutive_not_local_factor` on `Rule30AffineFactors.PiB 1 Phi`
   with `Rule30AffineFactors.MinimalSpan`, no right-permutive (hence no bipermutive) local factor
   exists, and every minimal-span left-permutive local factor of `evol · k` (`w ≥ 2`, `k ≥ 1`) has
   odd width `w = 2 * t + 1` (`t ≥ 1`) and equals `fun x i => xor (evol x t (i + t)) q0`.
3. `shifted_iterate_is_local_factor`: conversely, for every `t`, `k`, and `q0 : Bool`, the shifted
   iterate `fun x i => xor (evol x t (i + t)) q0` admits a local update `G` of radius `k`
   (`OriginLocal k G`) commuting with `evol · k`.

This covers `w ≥ 4, k ≥ 2`, which `Rule30LeftPermutiveFactors` does not, and complements
`Rule30ElementaryFactors`, `Rule30OverlappingFactors`, `Rule30AffineFactors`,
`Rule30RightPermutiveFactors`, and `Rule30Emulation.rule_leftPermutive` for arbitrary bi-infinite
configurations. It makes no claim about Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PermutiveFactors
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (OriginLocal)
open Ruliology.CellularAutomata.Rule30AffineFactors (PiB MinimalSpan iterFn)
open Ruliology.CellularAutomata.Rule30RightPermutiveFactors
  (piRP MinimalSpanRP rightPermutive_not_local_factor)
open Ruliology.CellularAutomata.Rule30LeftPermutiveFactors
  (piLP MinimalSpanLP wordStep DeltaZero LocalizedNormalForm
   leftPermutive_window_localization leftPermutive_kernel_invariance
   leftPermutive_delta_zero_forces_f1_factor leftPermutive_width3_classification
   leftPermutive_f1_descent_step)

/-! ## Section 0: Shifted one-sided Rule 30 frame on `Nat → Bool` -/

private def phi (y : Nat → Bool) (i : Nat) : Bool :=
  rule (y i) (y (i + 1)) (y (i + 2))

private def phiN : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, y => y
  | t + 1, y => phi (phiN t y)

private def shN (j : Nat) (y : Nat → Bool) (i : Nat) : Bool := y (i + j)

private def flipAt (p : Nat) (y : Nat → Bool) (i : Nat) : Bool :=
  if i = p then !(y p) else y i

private def ramp (L : Nat) (i : Nat) : Bool := decide (i < L)

private def gNat (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (y : Nat → Bool) : Bool :=
  xor (y 0) (Q (fun j => y (j.1 + 1)))

private def rhoNat (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (y : Nat → Bool) : Bool :=
  xor (gNat w Q y) (gNat w Q (flipAt (w - 1) y))

private def extNat (y : Nat → Bool) (p : Int) : Bool :=
  if 0 ≤ p then y p.toNat else false

private theorem extNat_nat (y : Nat → Bool) (i : Nat) : extNat y (i : Int) = y i := by
  unfold extNat
  simp

private theorem evol_shift_eq (t : Nat) (s : Int) (x : Int → Bool) :
    evol (fun j => x (j + s)) t = fun i => evol x t (i + s) := by
  have h := Rule30FiniteRoots.evol_translate (-s) x t
  have heq : ∀ y : Int → Bool, Rule30FiniteRoots.translate (-s) y = fun i => y (i + s) := by
    intro y; funext i; change y (i - (-s)) = _; congr 1; omega
  rw [heq, heq] at h
  exact h

private theorem evol_add_eq (a b : Nat) (x : Int → Bool) :
    evol x (a + b) = evol (evol x b) a := by
  rw [Rule30FiniteRoots.evol_add, Nat.add_comm]

private theorem piLP_shift_eq (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (s : Int) (x : Int → Bool) :
    piLP w Q (fun j => x (j + s)) = fun i => piLP w Q x (i + s) := by
  funext i; unfold piLP; dsimp only
  congr 1; congr 1; funext j; congr 1; omega

private theorem evol_add_eq_phiN (t : Nat) (y : Nat → Bool) :
    ∀ i : Nat, evol (extNat y) t ((i : Int) + (t : Int)) = phiN t y i := by
  induction t with
  | zero =>
    intro i; simp only [evol, phiN, Int.ofNat_zero, Int.add_zero]; exact extNat_nat y i
  | succ t ih =>
    intro i
    change rule (evol (extNat y) t ((i : Int) + ((t + 1 : Nat) : Int) - 1))
                (evol (extNat y) t ((i : Int) + ((t + 1 : Nat) : Int)))
                (evol (extNat y) t ((i : Int) + ((t + 1 : Nat) : Int) + 1)) =
           rule (phiN t y i) (phiN t y (i + 1)) (phiN t y (i + 2))
    rw [show (i : Int) + ((t + 1 : Nat) : Int) - 1 = (i : Int) + (t : Int) by omega,
        show (i : Int) + ((t + 1 : Nat) : Int) = ((i + 1 : Nat) : Int) + (t : Int) by omega,
        show ((i + 1 : Nat) : Int) + (t : Int) + 1 = ((i + 2 : Nat) : Int) + (t : Int) by omega,
        ih i, ih (i + 1), ih (i + 2)]

private theorem piLP_extNat_eq (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (y : Nat → Bool) (i : Nat) :
    piLP w Q (extNat y) (i : Int) = gNat w Q (shN i y) := by
  unfold piLP gNat shN
  rw [extNat_nat, Nat.zero_add]
  congr 1; congr 1; funext ⟨j, hj⟩
  rw [show (i : Int) + 1 + (j : Int) = ((j + 1 + i : Nat) : Int) by omega, extNat_nat]

private theorem piLP_evol_extNat_eq (w t : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (y : Nat → Bool) :
    piLP w Q (evol (extNat y) t) (t : Int) = gNat w Q (phiN t y) := by
  unfold piLP gNat
  have h0 := evol_add_eq_phiN t y 0
  rw [Int.ofNat_zero, Int.zero_add] at h0
  rw [h0]
  congr 1; congr 1; funext ⟨j, hj⟩
  rw [show (t : Int) + 1 + (j : Int) = ((j + 1 : Nat) : Int) + (t : Int) by omega,
      evol_add_eq_phiN t y (j + 1)]

private theorem gNat_local (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (y1 y2 : Nat → Bool)
    (h : ∀ i : Nat, i ≤ w - 1 → y1 i = y2 i) :
    gNat w Q y1 = gNat w Q y2 := by
  unfold gNat
  rw [h 0 (Nat.zero_le _)]
  congr 1; congr 1; funext ⟨j, hj⟩
  exact h (j + 1) (by omega)

private theorem rhoNat_local (w : Nat) (hw : 2 ≤ w) (Q : (Fin (w - 1) → Bool) → Bool) (y1 y2 : Nat → Bool)
    (h : ∀ i : Nat, 1 ≤ i → i ≤ w - 2 → y1 i = y2 i) :
    rhoNat w Q y1 = rhoNat w Q y2 := by
  unfold rhoNat gNat
  have hfl0 : flipAt (w - 1) y1 0 = y1 0 := by unfold flipAt; simp [show ¬ (0 = w - 1) by omega]
  have hfl0' : flipAt (w - 1) y2 0 = y2 0 := by unfold flipAt; simp [show ¬ (0 = w - 1) by omega]
  rw [hfl0, hfl0']
  have h1 : ∀ c : Bool,
      Q (fun j : Fin (w - 1) => if j.1 + 1 = w - 1 then c else y1 (j.1 + 1)) =
      Q (fun j : Fin (w - 1) => if j.1 + 1 = w - 1 then c else y2 (j.1 + 1)) := by
    intro c; congr 1; funext ⟨j, hj⟩
    by_cases hlast : j + 1 = w - 1
    · simp only [hlast, ↓reduceIte]
    · simp only [hlast, ↓reduceIte]; exact h (j + 1) (by omega) (by omega)
  have heq1 : (fun j : Fin (w - 1) => y1 (j.1 + 1)) =
      fun j : Fin (w - 1) => if j.1 + 1 = w - 1 then y1 (w - 1) else y1 (j.1 + 1) := by
    funext ⟨j, hj⟩; by_cases hlast : j + 1 = w - 1 <;> simp [hlast]
  have heq1f : (fun j : Fin (w - 1) => flipAt (w - 1) y1 (j.1 + 1)) =
      fun j : Fin (w - 1) => if j.1 + 1 = w - 1 then !(y1 (w - 1)) else y1 (j.1 + 1) := by
    funext ⟨j, hj⟩; unfold flipAt; by_cases hlast : j + 1 = w - 1 <;> simp [hlast]
  have heq2 : (fun j : Fin (w - 1) => y2 (j.1 + 1)) =
      fun j : Fin (w - 1) => if j.1 + 1 = w - 1 then y2 (w - 1) else y2 (j.1 + 1) := by
    funext ⟨j, hj⟩; by_cases hlast : j + 1 = w - 1 <;> simp [hlast]
  have heq2f : (fun j : Fin (w - 1) => flipAt (w - 1) y2 (j.1 + 1)) =
      fun j : Fin (w - 1) => if j.1 + 1 = w - 1 then !(y2 (w - 1)) else y2 (j.1 + 1) := by
    funext ⟨j, hj⟩; unfold flipAt; by_cases hlast : j + 1 = w - 1 <;> simp [hlast]
  rw [heq1, heq1f, heq2, heq2f, h1 (y1 (w - 1)), h1 (!(y1 (w - 1)))]
  cases y1 0 <;> cases y2 0 <;> cases y1 (w - 1) <;> cases y2 (w - 1) <;>
  simp only [Bool.not_false, Bool.not_true] <;>
  cases Q (fun j : Fin (w - 1) => if j.1 + 1 = w - 1 then false else y2 (j.1 + 1)) <;>
  cases Q (fun j : Fin (w - 1) => if j.1 + 1 = w - 1 then true else y2 (j.1 + 1)) <;> rfl

/-! ## Section 1: Multiple-lag normal form and right-end flip sensitivity -/

/-- Iterating the localized normal form `n ≥ 1` times yields a left-permutive normal form `GammaK`
at lag `K = n * k` on the shifted one-sided frame `Nat → Bool`. -/
private theorem multiple_lag_normal_form
    (w k n : Nat) (hn : 1 ≤ n)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (Gamma0 : (Fin (2 * k) → Bool) → Bool)
    (hLP2 : LocalizedNormalForm w k Q Gamma0) :
    ∃ GammaK : (Fin (2 * (n * k)) → Bool) → Bool,
      ∀ y : Nat → Bool,
        gNat w Q (phiN (n * k) y) =
          xor (gNat w Q y) (GammaK (fun j => gNat w Q (shN (j.1 + 1) y))) := by
  let GNF : (Int → Bool) → (Int → Bool) := fun z i =>
    xor (z (i - (k : Int))) (Gamma0 (fun j => z (i - (k : Int) + 1 + (j.1 : Int))))
  have hGNF_fac : ∀ x : Int → Bool, piLP w Q (evol x k) = GNF (piLP w Q x) := by
    intro x; funext i
    have h := hLP2.1 (fun j => x (j + i))
    rw [evol_shift_eq] at h
    simp only [piLP_shift_eq] at h
    rw [Int.zero_add] at h
    rw [h]; dsimp only [GNF]
    rw [show -(k : Int) + i = i - (k : Int) by omega]
    congr 1; congr 1; funext ⟨j, hj⟩; congr 1; omega
  have hiter_fac : ∀ m : Nat, ∀ x : Int → Bool,
      piLP w Q (evol x (m * k)) = iterFn m GNF (piLP w Q x) := by
    intro m
    induction m with
    | zero => intro x; simp [iterFn, evol]
    | succ m ih =>
      intro x
      rw [Nat.succ_mul, Nat.add_comm, evol_add_eq, hGNF_fac, ih]
      rfl
  have hiter_nf : ∀ m : Nat, 1 ≤ m →
      ∃ GammaM : (Fin (2 * (m * k)) → Bool) → Bool,
        ∀ (z : Int → Bool) (i : Int),
          iterFn m GNF z i =
            xor (z (i - ((m * k : Nat) : Int)))
                (GammaM (fun j => z (i - ((m * k : Nat) : Int) + 1 + (j.1 : Int)))) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        refine ⟨fun u => Gamma0 (fun j => u ⟨j.1, by omega⟩), fun z i => ?_⟩
        simp only [Nat.zero_add, Nat.one_mul, iterFn, GNF]
      | succ m' =>
        obtain ⟨GammaM, hGM⟩ := ih (by omega)
        let K := (m' + 1) * k
        let K' := (m' + 2) * k
        have hK' : K' = K + k := by dsimp only [K, K']; rw [Nat.succ_mul]
        let extU (u : Fin (2 * K') → Bool) (p : Int) : Bool :=
          if h : 1 ≤ p ∧ p ≤ (2 * K' : Int) then u ⟨(p - 1).toNat, by omega⟩ else false
        let GammaNext : (Fin (2 * K') → Bool) → Bool := fun u =>
          xor (GammaM (fun j => extU u (1 + (j.1 : Int))))
              (Gamma0 (fun j => iterFn (m' + 1) GNF (extU u) ((K : Int) + 1 + (j.1 : Int))))
        refine ⟨GammaNext, fun z i => ?_⟩
        change xor (iterFn (m' + 1) GNF z (i - (k : Int)))
                   (Gamma0 (fun j => iterFn (m' + 1) GNF z (i - (k : Int) + 1 + (j.1 : Int)))) =
               xor (z (i - (K' : Int)))
                   (GammaNext (fun j => z (i - (K' : Int) + 1 + (j.1 : Int))))
        let u : Fin (2 * K') → Bool := fun j => z (i - (K' : Int) + 1 + (j.1 : Int))
        have hext_eq : ∀ p : Int, 1 ≤ p → p ≤ (2 * K' : Int) → extU u p = z (i - (K' : Int) + p) := by
          intro p hp1 hp2
          dsimp only [extU, u]
          simp only [hp1, hp2, and_self, dite_true]
          congr 1; omega
        have hleft := hGM z (i - (k : Int))
        have hleft_idx : i - (k : Int) - (K : Int) = i - (K' : Int) := by omega
        rw [hleft_idx] at hleft
        have hGM_arg : (fun j : Fin (2 * K) => z (i - (K' : Int) + 1 + (j.1 : Int))) =
            (fun j : Fin (2 * K) => extU u (1 + (j.1 : Int))) := by
          funext ⟨j, hj⟩
          rw [hext_eq (1 + (j : Int)) (by omega) (by omega)]
          congr 1; dsimp only; omega
        rw [hGM_arg] at hleft
        have hright_arg :
            (fun j : Fin (2 * k) => iterFn (m' + 1) GNF z (i - (k : Int) + 1 + (j.1 : Int))) =
            (fun j : Fin (2 * k) => iterFn (m' + 1) GNF (extU u) ((K : Int) + 1 + (j.1 : Int))) := by
          funext ⟨j, hj⟩
          rw [hGM z, hGM (extU u)]
          have ha : i - (k : Int) + 1 + (j : Int) - (K : Int) = i - (K' : Int) + (1 + (j : Int)) := by omega
          have hb : (K : Int) + 1 + (j : Int) - (K : Int) = 1 + (j : Int) := by omega
          rw [ha, hb, hext_eq (1 + (j : Int)) (by omega) (by omega)]
          congr 1; congr 1; funext ⟨t, ht⟩
          rw [hext_eq (1 + (j : Int) + 1 + (t : Int)) (by omega) (by omega)]
          congr 1; dsimp only; omega
        rw [hleft, hright_arg]
        dsimp only [GammaNext]
        cases z (i - (K' : Int)) <;>
        cases GammaM (fun j => extU u (1 + (j.1 : Int))) <;>
        cases Gamma0 (fun j => iterFn (m' + 1) GNF (extU u) ((K : Int) + 1 + (j.1 : Int))) <;> rfl
  obtain ⟨GammaK, hGK⟩ := hiter_nf n hn
  refine ⟨GammaK, fun y => ?_⟩
  have h1 := congrFun (hiter_fac n (extNat y)) ((n * k : Nat) : Int)
  rw [hGK (piLP w Q (extNat y)) ((n * k : Nat) : Int)] at h1
  rw [piLP_evol_extNat_eq] at h1
  rw [show ((n * k : Nat) : Int) - ((n * k : Nat) : Int) = ((0 : Nat) : Int) by omega,
      piLP_extNat_eq] at h1
  have hsh0 : shN 0 y = y := by funext i; unfold shN; simp
  rw [hsh0] at h1
  have harg : (fun j : Fin (2 * (n * k)) => piLP w Q (extNat y) (((0 : Nat) : Int) + 1 + (j.1 : Int))) =
      (fun j : Fin (2 * (n * k)) => gNat w Q (shN (j.1 + 1) y)) := by
    funext ⟨j, hj⟩
    rw [show ((0 : Nat) : Int) + 1 + (j : Int) = ((j + 1 : Nat) : Int) by omega, piLP_extNat_eq]
  rw [harg] at h1
  exact h1

private def DeltaGamma (K : Nat) (GammaK : (Fin (2 * K) → Bool) → Bool)
    (u : Fin (2 * K - 1) → Bool) : Bool :=
  xor (GammaK (fun j => if h : j.1 < 2 * K - 1 then u ⟨j.1, h⟩ else false))
      (GammaK (fun j => if h : j.1 < 2 * K - 1 then u ⟨j.1, h⟩ else true))

private theorem u1_rhs
    (w K : Nat) (hK : 1 ≤ K)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (GammaK : (Fin (2 * K) → Bool) → Bool)
    (hNF : ∀ y : Nat → Bool,
      gNat w Q (phiN K y) = xor (gNat w Q y) (GammaK (fun j => gNat w Q (shN (j.1 + 1) y))))
    (y : Nat → Bool) :
    xor (gNat w Q (phiN K y)) (gNat w Q (phiN K (flipAt (w - 1 + 2 * K) y))) =
      (DeltaGamma K GammaK (fun j => gNat w Q (shN (j.1 + 1) y)) &&
       rhoNat w Q (shN (2 * K) y)) := by
  let p := w - 1 + 2 * K
  let y' := flipAt p y
  have hgy : gNat w Q y' = gNat w Q y := by
    apply gNat_local; intro i hi; dsimp only [y']; unfold flipAt
    simp [show ¬ (i = p) by omega]
  have hsh_lt : ∀ j : Nat, j < 2 * K - 1 → gNat w Q (shN (j + 1) y') = gNat w Q (shN (j + 1) y) := by
    intro j hj; apply gNat_local; intro i hi
    dsimp only [y', shN]; unfold flipAt
    simp [show ¬ (i + (j + 1) = p) by omega]
  have hsh_last : shN (2 * K) y' = flipAt (w - 1) (shN (2 * K) y) := by
    funext i; unfold shN flipAt; dsimp only [y']; unfold flipAt
    by_cases h : i = w - 1
    · subst h; simp only [↓reduceIte, show w - 1 + 2 * K = p by omega]
    · simp only [h, ↓reduceIte, show ¬ (i + 2 * K = p) by omega]
  let u : Fin (2 * K - 1) → Bool := fun j => gNat w Q (shN (j.1 + 1) y)
  let b := gNat w Q (shN (2 * K) y)
  let b' := gNat w Q (flipAt (w - 1) (shN (2 * K) y))
  have harg : (fun j : Fin (2 * K) => gNat w Q (shN (j.1 + 1) y)) =
      (fun j : Fin (2 * K) => if h : j.1 < 2 * K - 1 then u ⟨j.1, h⟩ else b) := by
    funext ⟨j, hj⟩
    by_cases hlt : j < 2 * K - 1
    · simp only [hlt, dite_true, u]
    · simp only [hlt, dite_false, b]; rw [show j + 1 = 2 * K by omega]
  have harg' : (fun j : Fin (2 * K) => gNat w Q (shN (j.1 + 1) y')) =
      (fun j : Fin (2 * K) => if h : j.1 < 2 * K - 1 then u ⟨j.1, h⟩ else b') := by
    funext ⟨j, hj⟩
    by_cases hlt : j < 2 * K - 1
    · simp only [hlt, dite_true, u]; exact hsh_lt j hlt
    · simp only [hlt, dite_false, b']; rw [show j + 1 = 2 * K by omega, hsh_last]
  rw [hNF y, hNF y', hgy, harg, harg']
  unfold DeltaGamma rhoNat
  change xor (xor (gNat w Q y) (GammaK (fun j => if h : j.1 < 2 * K - 1 then u ⟨j.1, h⟩ else b)))
             (xor (gNat w Q y) (GammaK (fun j => if h : j.1 < 2 * K - 1 then u ⟨j.1, h⟩ else b'))) =
         (xor (GammaK (fun j => if h : j.1 < 2 * K - 1 then u ⟨j.1, h⟩ else false))
              (GammaK (fun j => if h : j.1 < 2 * K - 1 then u ⟨j.1, h⟩ else true)) &&
          xor b b')
  cases gNat w Q y <;> cases b <;> cases b' <;>
  cases GammaK (fun j => if h : j.1 < 2 * K - 1 then u ⟨j.1, h⟩ else false) <;>
  cases GammaK (fun j => if h : j.1 < 2 * K - 1 then u ⟨j.1, h⟩ else true) <;> rfl

private theorem phiN_flip_propagate (w K : Nat) (y : Nat → Bool) :
    ∀ r : Nat, r ≤ K →
      ((∀ t : Nat, t < r → phiN t y (w - 1 + 2 * (K - t) - 1) = false) →
        (∀ i : Nat, i < w - 1 + 2 * (K - r) → phiN r (flipAt (w - 1 + 2 * K) y) i = phiN r y i) ∧
        phiN r (flipAt (w - 1 + 2 * K) y) (w - 1 + 2 * (K - r)) = !(phiN r y (w - 1 + 2 * (K - r)))) ∧
      ((∃ t : Nat, t < r ∧ phiN t y (w - 1 + 2 * (K - t) - 1) = true) →
        ∀ i : Nat, i ≤ w - 1 + 2 * (K - r) → phiN r (flipAt (w - 1 + 2 * K) y) i = phiN r y i) := by
  intro r hr
  induction r with
  | zero =>
    constructor
    · intro _
      constructor
      · intro i hi; unfold phiN flipAt; simp [show ¬ (i = w - 1 + 2 * K) by omega]
      · unfold phiN flipAt; simp
    · rintro ⟨t, ht, _⟩; omega
  | succ r ih =>
    obtain ⟨ihP, ihK⟩ := ih (by omega)
    constructor
    · intro hall
      obtain ⟨hag, hfl⟩ := ihP (fun t ht => hall t (by omega))
      have hdiag := hall r (by omega)
      have hq_eq : w - 1 + 2 * (K - (r + 1)) + 2 = w - 1 + 2 * (K - r) := by omega
      have hq1_eq : w - 1 + 2 * (K - (r + 1)) + 1 = w - 1 + 2 * (K - r) - 1 := by omega
      constructor
      · intro i hi
        unfold phiN phi
        rw [hag i (by omega), hag (i + 1) (by omega), hag (i + 2) (by omega)]
      · unfold phiN phi rule
        rw [hag (w - 1 + 2 * (K - (r + 1))) (by omega),
            hag (w - 1 + 2 * (K - (r + 1)) + 1) (by omega),
            hq1_eq, hdiag, hq_eq, hfl]
        cases phiN r y (w - 1 + 2 * (K - (r + 1))) <;> cases phiN r y (w - 1 + 2 * (K - r)) <;> rfl
    · rintro ⟨t, ht, htrue⟩
      intro i hi
      by_cases htr : t < r
      · have hprev := ihK ⟨t, htr, htrue⟩
        unfold phiN phi
        rw [hprev i (by omega), hprev (i + 1) (by omega), hprev (i + 2) (by omega)]
      · have hteq : t = r := by omega
        subst hteq
        by_cases hallprev : ∀ s : Nat, s < t → phiN s y (w - 1 + 2 * (K - s) - 1) = false
        · obtain ⟨hag, _⟩ := ihP hallprev
          unfold phiN phi rule
          by_cases hilast : i < w - 1 + 2 * (K - (t + 1))
          · rw [hag i (by omega), hag (i + 1) (by omega), hag (i + 2) (by omega)]
          · have hieq : i = w - 1 + 2 * (K - (t + 1)) := by omega
            subst hieq
            have hq1_eq : w - 1 + 2 * (K - (t + 1)) + 1 = w - 1 + 2 * (K - t) - 1 := by omega
            rw [hag (w - 1 + 2 * (K - (t + 1))) (by omega),
                hag (w - 1 + 2 * (K - (t + 1)) + 1) (by omega),
                hq1_eq, htrue]
            simp
        · have hex : ∃ s : Nat, s < t ∧ phiN s y (w - 1 + 2 * (K - s) - 1) = true :=
            Classical.byContradiction fun hnone => by
              apply hallprev; intro s hs
              cases h : phiN s y (w - 1 + 2 * (K - s) - 1)
              · rfl
              · exact absurd ⟨s, hs, h⟩ hnone
          have hprev := ihK hex
          unfold phiN phi
          rw [hprev i (by omega), hprev (i + 1) (by omega), hprev (i + 2) (by omega)]

private theorem u1_prop
    (w K : Nat) (hK : 1 ≤ K)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (GammaK : (Fin (2 * K) → Bool) → Bool)
    (hNF : ∀ y : Nat → Bool,
      gNat w Q (phiN K y) = xor (gNat w Q y) (GammaK (fun j => gNat w Q (shN (j.1 + 1) y))))
    (y : Nat → Bool)
    (hdiag : ∀ t : Nat, t < K → phiN t y (w - 1 + 2 * (K - t) - 1) = false) :
    rhoNat w Q (phiN K y) =
      (DeltaGamma K GammaK (fun j => gNat w Q (shN (j.1 + 1) y)) &&
       rhoNat w Q (shN (2 * K) y)) := by
  have hrhs := u1_rhs w K hK Q GammaK hNF y
  obtain ⟨hag, hfl⟩ := (phiN_flip_propagate w K y K (Nat.le_refl K)).1 hdiag
  have hg_eq : gNat w Q (phiN K (flipAt (w - 1 + 2 * K) y)) = gNat w Q (flipAt (w - 1) (phiN K y)) := by
    apply gNat_local; intro i hi
    by_cases heq : i = w - 1
    · subst heq
      conv => rhs; unfold flipAt
      simp only [↓reduceIte]
      have hidx : w - 1 + 2 * (K - K) = w - 1 := by omega
      rw [hidx] at hfl; exact hfl
    · change phiN K (flipAt (w - 1 + 2 * K) y) i = if i = w - 1 then !(phiN K y (w - 1)) else phiN K y i
      simp only [heq, ↓reduceIte]
      exact hag i (by omega)
  rw [hg_eq] at hrhs
  exact hrhs

private theorem u1_kill
    (w K : Nat) (hK : 1 ≤ K)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (GammaK : (Fin (2 * K) → Bool) → Bool)
    (hNF : ∀ y : Nat → Bool,
      gNat w Q (phiN K y) = xor (gNat w Q y) (GammaK (fun j => gNat w Q (shN (j.1 + 1) y))))
    (y : Nat → Bool)
    (hdiag : ∃ t : Nat, t < K ∧ phiN t y (w - 1 + 2 * (K - t) - 1) = true) :
    (DeltaGamma K GammaK (fun j => gNat w Q (shN (j.1 + 1) y)) &&
     rhoNat w Q (shN (2 * K) y)) = false := by
  have hrhs := u1_rhs w K hK Q GammaK hNF y
  have hag := (phiN_flip_propagate w K y K (Nat.le_refl K)).2 hdiag
  have hg_eq : gNat w Q (phiN K (flipAt (w - 1 + 2 * K) y)) = gNat w Q (phiN K y) := by
    apply gNat_local; intro i hi; exact hag i (by omega)
  rw [hg_eq] at hrhs
  rw [← hrhs]; cases gNat w Q (phiN K y) <;> rfl

private def canonAux (s : Nat) (v : Nat → Bool) : Nat → Bool
  | 0 => false
  | d + 1 => xor (v (s - (d + 1))) (canonAux s v d || canonAux s v (d - 1))

/-- Downward canonical preimage `canon s v`: vanishes on `[s, ∞)` and satisfies `phi (canon s v) = v`
whenever `v` vanishes on `[s, ∞)`. -/
private def canon (s : Nat) (v : Nat → Bool) (i : Nat) : Bool :=
  if i < s then canonAux s v (s - i) else false

private theorem canon_zero_ge (s : Nat) (v : Nat → Bool) (i : Nat) (hi : s ≤ i) :
    canon s v i = false := by
  unfold canon; simp [show ¬ (i < s) by omega]

private theorem canon_step (s : Nat) (v : Nat → Bool) (hv : ∀ i : Nat, s ≤ i → v i = false) :
    phi (canon s v) = v := by
  funext i
  by_cases hi : i < s
  · unfold phi rule canon
    have hlt1 : i < s := hi
    have hd : s - i = (s - i - 1) + 1 := by omega
    simp only [hlt1, ↓reduceIte]
    have h1 : (if i + 1 < s then canonAux s v (s - (i + 1)) else false) = canonAux s v (s - i - 1) := by
      by_cases h : i + 1 < s
      · simp only [h, ↓reduceIte]; rfl
      · simp only [h, ↓reduceIte]; rw [show s - i - 1 = 0 by omega]; unfold canonAux; rfl
    have h2 : (if i + 2 < s then canonAux s v (s - (i + 2)) else false) = canonAux s v (s - i - 1 - 1) := by
      by_cases h : i + 2 < s
      · simp only [h, ↓reduceIte]; rfl
      · simp only [h, ↓reduceIte]; rw [show s - i - 1 - 1 = 0 by omega]; unfold canonAux; rfl
    have hstep : canonAux s v (s - i) =
        xor (v i) (canonAux s v (s - i - 1) || canonAux s v (s - i - 1 - 1)) := by
      have hidx : s - (s - i - 1 + 1) = i := by omega
      conv => lhs; rw [hd]; unfold canonAux
      rw [hidx]
    rw [h1, h2, hstep]
    cases v i <;> cases (canonAux s v (s - i - 1) || canonAux s v (s - i - 1 - 1)) <;> rfl
  · unfold phi rule
    rw [canon_zero_ge s v i (by omega), canon_zero_ge s v (i + 1) (by omega),
        canon_zero_ge s v (i + 2) (by omega), hv i (by omega)]
    rfl

private def canonN (K s : Nat) (v : Nat → Bool) : Nat → Bool :=
  iterFn K (canon s) v

private theorem iterFn_succ_comm {α : Type} (n : Nat) (f : α → α) (x : α) :
    iterFn (n + 1) f x = iterFn n f (f x) := by
  induction n with
  | zero => rfl
  | succ n ih => unfold iterFn; rw [ih]

private theorem canonN_spec (K s : Nat) (v : Nat → Bool) (hv : ∀ i : Nat, s ≤ i → v i = false) :
    phiN K (canonN K s v) = v ∧ ∀ t : Nat, t ≤ K → ∀ i : Nat, s ≤ i → phiN t (canonN K s v) i = false := by
  induction K generalizing v with
  | zero =>
    refine ⟨rfl, fun t ht i hi => ?_⟩
    have ht0 : t = 0 := by omega
    subst ht0; exact hv i hi
  | succ K ih =>
    have hcn : canonN (K + 1) s v = canonN K s (canon s v) := iterFn_succ_comm K (canon s) v
    rw [hcn]
    obtain ⟨hphi, hzero⟩ := ih (canon s v) (canon_zero_ge s v)
    refine ⟨by unfold phiN; rw [hphi, canon_step s v hv], fun t ht i hi => ?_⟩
    by_cases hle : t ≤ K
    · exact hzero t hle i hi
    · have hteq : t = K + 1 := by omega
      subst hteq; unfold phiN; rw [hphi, canon_step s v hv]; exact hv i hi

private theorem u2_rho_zero
    (w K : Nat) (hw : 4 ≤ w) (hK : 1 ≤ K)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP w Q)
    (GammaK : (Fin (2 * K) → Bool) → Bool)
    (hNF : ∀ y : Nat → Bool,
      gNat w Q (phiN K y) = xor (gNat w Q y) (GammaK (fun j => gNat w Q (shN (j.1 + 1) y)))) :
    rhoNat w Q (fun _ => false) = true := by
  exact Classical.byContradiction fun hF => by
    have hrho0 : rhoNat w Q (fun _ => false) = false := by
      cases h : rhoNat w Q (fun _ => false) <;> simp_all
    have hind : ∀ s : Nat, s ≤ w - 1 →
        ∀ u : Nat → Bool, (∀ i : Nat, s ≤ i → i ≤ w - 2 → u i = false) → rhoNat w Q u = false := by
      intro s
      induction s using Nat.strongRecOn with
      | ind s ih =>
        intro hs u hu
        by_cases hs0 : s = 0
        · subst hs0
          rw [rhoNat_local w (by omega) Q u (fun _ => false) (fun i hi1 hi2 => hu i (by omega) hi2)]
          exact hrho0
        · let u' : Nat → Bool := fun i => if i < s then u i else false
          have hu'_z : ∀ i : Nat, s ≤ i → u' i = false := by
            intro i hi; dsimp only [u']; simp [show ¬ (i < s) by omega]
          have hrho_u : rhoNat w Q u = rhoNat w Q u' := by
            apply rhoNat_local w (by omega); intro i hi1 hi2
            dsimp only [u']
            by_cases hilt : i < s
            · simp [hilt]
            · simp [hilt]; exact hu i (by omega) hi2
          let y := canonN K s u'
          obtain ⟨hy_phi, hy_z⟩ := canonN_spec K s u' hu'_z
          have hdiag : ∀ t : Nat, t < K → phiN t y (w - 1 + 2 * (K - t) - 1) = false := by
            intro t ht; exact hy_z t (by omega) _ (by omega)
          have hu1 := u1_prop w K hK Q GammaK hNF y hdiag
          rw [hy_phi] at hu1
          have hsh_rho : rhoNat w Q (shN (2 * K) y) = false := by
            apply ih (s - 2 * K) (by omega) (by omega) (shN (2 * K) y)
            intro i hi1 _
            dsimp only [shN]
            exact hy_z 0 (Nat.zero_le K) (i + 2 * K) (by omega)
          rw [hsh_rho, Bool.and_false] at hu1
          rw [hrho_u, hu1]
    obtain ⟨_, b, hb⟩ := hMS
    let u : Nat → Bool := fun i =>
      if h1 : 1 ≤ i ∧ i ≤ w - 2 then b ⟨i - 1, by omega⟩ else false
    have hrho_f : rhoNat w Q u = false := hind (w - 1) (Nat.le_refl _) u (fun i hi1 hi2 => by omega)
    unfold rhoNat gNat at hrho_f
    have hfl0 : flipAt (w - 1) u 0 = false := by unfold flipAt; dsimp only [u]; simp [show ¬ (0 = w - 1) by omega]
    have hu0 : u 0 = false := by dsimp only [u]; simp
    have hu_arg1 : (fun j : Fin (w - 1) => u (j.1 + 1)) =
        (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else false) := by
      funext ⟨j, hj⟩; dsimp only [u]
      by_cases hlt : j < w - 2
      · simp only [hlt, show 1 ≤ j + 1 ∧ j + 1 ≤ w - 2 by omega, and_self, dite_true]
        rfl
      · simp only [hlt, show ¬ (1 ≤ j + 1 ∧ j + 1 ≤ w - 2) by omega, dite_false]
    have hu_arg2 : (fun j : Fin (w - 1) => flipAt (w - 1) u (j.1 + 1)) =
        (fun j : Fin (w - 1) => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else true) := by
      funext ⟨j, hj⟩; unfold flipAt; dsimp only [u]
      by_cases hlt : j < w - 2
      · simp only [hlt, show ¬ (j + 1 = w - 1) by omega, show 1 ≤ j + 1 ∧ j + 1 ≤ w - 2 by omega,
          and_self, dite_true, ↓reduceIte]
        rfl
      · have heq : j + 1 = w - 1 := by omega
        simp only [hlt, heq, ↓reduceIte, show ¬ (1 ≤ w - 1 ∧ w - 1 ≤ w - 2) by omega, dite_false]
        rfl
    rw [hu0, hfl0, hu_arg1, hu_arg2, Bool.false_xor, Bool.false_xor] at hrho_f
    apply hb
    cases h1 : Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else false) <;>
    cases h2 : Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else true)
    · rfl
    · rw [h1, h2] at hrho_f; cases hrho_f
    · rw [h1, h2] at hrho_f; cases hrho_f
    · rfl

private theorem u3_delta_zero
    (w K : Nat) (hw : 4 ≤ w) (hK : 1 ≤ K)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP w Q)
    (hQ0 : Q (fun _ => false) = false)
    (GammaK : (Fin (2 * K) → Bool) → Bool)
    (hNF : ∀ y : Nat → Bool,
      gNat w Q (phiN K y) = xor (gNat w Q y) (GammaK (fun j => gNat w Q (shN (j.1 + 1) y)))) :
    DeltaGamma K GammaK (fun _ => false) = true := by
  have hphi0 : ∀ t : Nat, phiN t (fun _ => false) = fun _ => false := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => funext i; unfold phiN phi; rw [ih]; rfl
  have hg0 : gNat w Q (fun _ => false) = false := by unfold gNat; rw [hQ0]; rfl
  have hu1 := u1_prop w K hK Q GammaK hNF (fun _ => false) (fun t _ => by rw [hphi0])
  rw [hphi0 K] at hu1
  have hsh0 : ∀ j : Nat, shN j (fun _ => false) = fun _ => false := fun _ => rfl
  simp only [hsh0, hg0] at hu1
  have hrho := u2_rho_zero w K hw hK Q hMS GammaK hNF
  rw [hrho, Bool.and_true] at hu1
  exact hu1.symm

private theorem u4_ramp_rho
    (w K : Nat) (hw : 4 ≤ w) (hK : 1 ≤ K)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP w Q)
    (hLP3 : ∀ v1 v2 : Fin (w - 1) → Bool,
      wordStep (w - 1) v1 = wordStep (w - 1) v2 →
      (v1 ⟨0, by omega⟩ || v1 ⟨1, by omega⟩) = (v2 ⟨0, by omega⟩ || v2 ⟨1, by omega⟩) →
      Q v1 = Q v2)
    (hQ1 : Q (fun _ => true) = false)
    (GammaK : (Fin (2 * K) → Bool) → Bool)
    (hNF : ∀ y : Nat → Bool,
      gNat w Q (phiN K y) = xor (gNat w Q y) (GammaK (fun j => gNat w Q (shN (j.1 + 1) y)))) :
    Q (fun j : Fin (w - 1) => decide (j.1 < w - 2)) = false ∧
    rhoNat w Q (ramp (w - 2)) = true := by
  have hQ10 : Q (fun j : Fin (w - 1) => decide (j.1 < w - 2)) = false := by
    rw [← hQ1]
    apply hLP3
    · funext ⟨j, hj⟩; unfold wordStep rule
      simp only [show j < w - 2 by omega, show j + 1 < w - 2 by omega, decide_true]
      cases decide (j + 2 < w - 2) <;> rfl
    · simp only [show (0 : Nat) < w - 2 by omega, show (1 : Nat) < w - 2 by omega, decide_true]
  refine ⟨hQ10, ?_⟩
  let N := w - 2 + 2 * K
  let y := ramp N
  have hramp_zero : ∀ t : Nat, 1 ≤ t → t ≤ K → ∀ i : Nat, i ≤ N - 2 * t → phiN t y i = false := by
    intro t ht1
    induction t with
    | zero => omega
    | succ t ih =>
      intro htK i hi
      cases t with
      | zero =>
        unfold phiN phiN phi rule; dsimp only [y, ramp]
        simp only [show i < N by omega, show i + 1 < N by omega, decide_true]
        cases decide (i + 2 < N) <;> rfl
      | succ t' =>
        have hprev := ih (by omega) (by omega)
        unfold phiN phi rule
        rw [hprev i (by omega), hprev (i + 1) (by omega), hprev (i + 2) (by omega)]
        rfl
  have hdiag : ∀ t : Nat, t < K → phiN t y (w - 1 + 2 * (K - t) - 1) = false := by
    intro t ht
    cases t with
    | zero =>
      unfold phiN; dsimp only [y, ramp]
      simp only [show ¬ (w - 1 + 2 * (K - 0) - 1 < N) by omega, decide_false]
    | succ t' =>
      exact hramp_zero (t' + 1) (by omega) (by omega) _ (by omega)
  have hu1 := u1_prop w K hK Q GammaK hNF y hdiag
  have hphiK_rho : rhoNat w Q (phiN K y) = true := by
    rw [rhoNat_local w (by omega) Q (phiN K y) (fun _ => false)
        (fun i hi1 hi2 => hramp_zero K hK (Nat.le_refl K) i (by omega))]
    exact u2_rho_zero w K hw hK Q hMS GammaK hNF
  have hsh_ramp : shN (2 * K) y = ramp (w - 2) := by
    funext i; dsimp only [shN, y, ramp]
    by_cases h : i < w - 2
    · simp only [h, show i + 2 * K < N by omega, decide_true]
    · simp only [h, show ¬ (i + 2 * K < N) by omega, decide_false]
  rw [hphiK_rho, hsh_ramp] at hu1
  cases hrho : rhoNat w Q (ramp (w - 2))
  · rw [hrho, Bool.and_false] at hu1; cases hu1
  · rfl

private theorem fatal_right_edge_vanishing
    (w K : Nat) (hw : 4 ≤ w) (hK : 1 ≤ K)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP w Q)
    (hQ0 : Q (fun _ => false) = false)
    (GammaK : (Fin (2 * K) → Bool) → Bool)
    (hNF : ∀ y : Nat → Bool,
      gNat w Q (phiN K y) = xor (gNat w Q y) (GammaK (fun j => gNat w Q (shN (j.1 + 1) y))))
    (y : Nat → Bool)
    (hg_zero : ∀ j : Nat, 1 ≤ j → j ≤ 2 * K - 1 → gNat w Q (shN j y) = false)
    (hrho_end : rhoNat w Q (shN (2 * K) y) = true) :
    ∀ t : Nat, t < K → phiN t y (w - 1 + 2 * (K - t) - 1) = false := by
  intro t ht
  exact Classical.byContradiction fun hne => by
    have htrue : phiN t y (w - 1 + 2 * (K - t) - 1) = true := by
      cases h : phiN t y (w - 1 + 2 * (K - t) - 1) <;> simp_all
    have hkill := u1_kill w K hK Q GammaK hNF y ⟨t, ht, htrue⟩
    have harg : (fun j : Fin (2 * K - 1) => gNat w Q (shN (j.1 + 1) y)) = fun _ => false := by
      funext ⟨j, hj⟩; exact hg_zero (j + 1) (by omega) (by omega)
    rw [harg, u3_delta_zero w K hw hK Q hMS hQ0 GammaK hNF, hrho_end] at hkill
    cases hkill

/-- Downward `g = 0` solver from `M - 1` down to `0`, preserving `base` on `[M, ∞)`. -/
private def solveDownNat (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (M : Nat) (base : Nat → Bool) :
    Nat → Nat → Bool
  | 0 => base
  | step + 1 =>
    let prev := solveDownNat w Q M base step
    let pos := M - 1 - step
    fun i => if i = pos then Q (fun j => prev (pos + 1 + j.1)) else prev i

private theorem solveDownNat_ge (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (M : Nat) (base : Nat → Bool)
    (step : Nat) (hstep : step ≤ M) :
    ∀ i : Nat, M - step ≤ i → step = 0 ∨ i ≥ M → solveDownNat w Q M base step i = base i := by
  induction step with
  | zero => intro i _ _; rfl
  | succ step ih =>
    intro i hi hcond
    unfold solveDownNat; dsimp only
    have hge : M ≤ i := by
      rcases hcond with h | h
      · omega
      · exact h
    simp only [show ¬ (i = M - 1 - step) by omega, ↓reduceIte]
    exact ih (by omega) i (by omega) (Or.inr hge)

private theorem solveDownNat_gt (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (M : Nat) (base : Nat → Bool)
    (step : Nat) : ∀ i : Nat, M - step ≤ i → ∀ s' : Nat, step ≤ s' → s' ≤ M →
      solveDownNat w Q M base s' i = solveDownNat w Q M base step i := by
  intro i hi s'
  induction s' with
  | zero =>
    intro hs' _
    have : step = 0 := by omega
    subst this; rfl
  | succ s' ih =>
    intro hs' hs'M
    by_cases heq : step = s' + 1
    · subst heq; rfl
    · conv => lhs; unfold solveDownNat
      dsimp only
      have hne : i ≠ M - 1 - s' := by omega
      simp only [hne, ↓reduceIte]
      exact ih (by omega) (by omega)

private theorem solveDownNat_g_zero (w : Nat) (Q : (Fin (w - 1) → Bool) → Bool) (M : Nat) (base : Nat → Bool)
    (i : Nat) (hi : i < M) :
    gNat w Q (shN i (solveDownNat w Q M base M)) = false := by
  let step := M - 1 - i
  have hpos : M - 1 - step = i := by omega
  have h1 := solveDownNat_gt w Q M base (step + 1) i (by omega) M (by omega) (Nat.le_refl M)
  have h2 : ∀ j : Fin (w - 1),
      solveDownNat w Q M base M (i + 1 + j.1) = solveDownNat w Q M base step (i + 1 + j.1) := by
    intro ⟨j, hj⟩
    exact solveDownNat_gt w Q M base step (i + 1 + j) (by omega) M (by omega) (Nat.le_refl M)
  unfold gNat shN
  rw [Nat.zero_add, h1]
  have hval : solveDownNat w Q M base (step + 1) i =
      Q (fun j => solveDownNat w Q M base step (i + 1 + j.1)) := by
    conv => lhs; unfold solveDownNat
    dsimp only; rw [hpos]; simp only [↓reduceIte]
  rw [hval]
  have harg : (fun j : Fin (w - 1) => solveDownNat w Q M base M (j.1 + 1 + i)) =
      (fun j : Fin (w - 1) => solveDownNat w Q M base step (i + 1 + j.1)) := by
    funext ⟨j, hj⟩; rw [show j + 1 + i = i + 1 + j by omega]; exact h2 ⟨j, hj⟩
  rw [harg]
  cases Q (fun j => solveDownNat w Q M base step (i + 1 + j.1)) <;> rfl

/-! ## Section 2: All-width, all-lag Case B elimination and left-permutive classification -/

/-- For every width `w ≥ 4`, every lag `k ≥ 1`, every minimal-span left-permutive observation
`piLP w Q` with `Q (fun _ => false) = false` and `Q (fun _ => true) = false`, and every local
update `G` (`OriginLocal r G`), `piLP w Q (evol x k) = G (piLP w Q x)` cannot hold for all `x`. -/
private theorem leftPermutive_caseB_impossible
    (w k : Nat) (hw : 4 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP w Q)
    (hQ0 : Q (fun _ => false) = false)
    (hQ1 : Q (fun _ => true) = false)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evol x k) = G (piLP w Q x)) :
    False := by
  obtain ⟨Gamma0, hLP2⟩ := leftPermutive_window_localization w k hk Q hMS r G hLoc hFac
  by_cases heven : (w - 2) % 2 = 0
  · let s := (w - 2) / 2
    let n := s + 1
    let K := n * k
    have hK_ge : s + 1 ≤ K := by
      have := Nat.mul_le_mul_left n hk; dsimp only [K, n] at this ⊢; omega
    obtain ⟨GammaK, hNF⟩ := multiple_lag_normal_form w k n (by omega) Q Gamma0 hLP2
    let base : Nat → Bool := fun i => decide (i = 2 * K)
    let y := solveDownNat w Q (2 * K) base (2 * K)
    have hy_ge : ∀ i : Nat, 2 * K ≤ i → y i = base i := fun i hi =>
      solveDownNat_ge w Q (2 * K) base (2 * K) (Nat.le_refl _) i (by omega) (Or.inr hi)
    have hrho_end : rhoNat w Q (shN (2 * K) y) = true := by
      rw [rhoNat_local w (by omega) Q (shN (2 * K) y) (fun _ => false) (fun i hi1 _ => by
        dsimp only [shN]; rw [hy_ge (i + 2 * K) (by omega)]; dsimp only [base]
        simp only [show ¬ (i + 2 * K = 2 * K) by omega, decide_false])]
      exact u2_rho_zero w K hw (by omega) Q hMS GammaK hNF
    have hvan := fatal_right_edge_vanishing w K hw (by omega) Q hMS hQ0 GammaK hNF y
      (fun j hj1 hj2 => solveDownNat_g_zero w Q (2 * K) base j (by omega)) hrho_end s (by omega)
    have hidx : w - 1 + 2 * (K - s) - 1 = 2 * K := by omega
    rw [hidx] at hvan
    have hinv : ∀ t : Nat, phiN t y (2 * K) = true ∧ ∀ j : Nat, 2 * K < j → phiN t y j = false := by
      intro t; induction t with
      | zero =>
        refine ⟨by unfold phiN; rw [hy_ge (2 * K) (Nat.le_refl _)]; dsimp only [base]; simp,
                fun j hj => by unfold phiN; rw [hy_ge j (by omega)]; dsimp only [base]; simp only [show ¬ (j = 2 * K) by omega, decide_false]⟩
      | succ t ih =>
        obtain ⟨ht1, ht2⟩ := ih
        refine ⟨by unfold phiN phi rule; rw [ht1, ht2 (2 * K + 1) (by omega), ht2 (2 * K + 2) (by omega)]; rfl,
                fun j hj => by unfold phiN phi rule; rw [ht2 j hj, ht2 (j + 1) (by omega), ht2 (j + 2) (by omega)]; rfl⟩
    rw [(hinv s).1] at hvan
    cases hvan
  · let m := w - 2
    let s := m / 2
    let n := s + 2
    let K := n * k
    have hK_ge : s + 2 ≤ K := by
      have := Nat.mul_le_mul_left n hk; dsimp only [K, n] at this ⊢; omega
    obtain ⟨GammaK, hNF⟩ := multiple_lag_normal_form w k n (by omega) Q Gamma0 hLP2
    have hLP3 := leftPermutive_kernel_invariance w k (by omega) hk Q hMS r G hLoc hFac
    obtain ⟨hQ10, hrho_ramp⟩ := u4_ramp_rho w K hw (by omega) Q hMS hLP3 hQ1 GammaK hNF
    let base : Nat → Bool := fun i => decide (i < 2 * K + m)
    let y := solveDownNat w Q (2 * K) base (2 * K)
    have hy_ge : ∀ i : Nat, 2 * K ≤ i → y i = base i := fun i hi =>
      solveDownNat_ge w Q (2 * K) base (2 * K) (Nat.le_refl _) i (by omega) (Or.inr hi)
    have hrho_end : rhoNat w Q (shN (2 * K) y) = true := by
      rw [rhoNat_local w (by omega) Q (shN (2 * K) y) (ramp m) (fun i hi1 hi2 => by
        dsimp only [shN, ramp]; rw [hy_ge (i + 2 * K) (by omega)]; dsimp only [base]
        by_cases hlt : i < m
        · simp only [hlt, show i + 2 * K < 2 * K + m by omega, decide_true]
        · simp only [hlt, show ¬ (i + 2 * K < 2 * K + m) by omega, decide_false])]
      exact hrho_ramp
    have hvan := fatal_right_edge_vanishing w K hw (by omega) Q hMS hQ0 GammaK hNF y
      (fun j hj1 hj2 => solveDownNat_g_zero w Q (2 * K) base j (by omega)) hrho_end (s + 1) (by omega)
    let p := 2 * K - 1
    have hidx : w - 1 + 2 * (K - (s + 1)) - 1 = p := by omega
    rw [hidx] at hvan
    have hyp : y p = false := by
      have hgp := solveDownNat_g_zero w Q (2 * K) base p (by omega)
      unfold gNat shN at hgp
      rw [Nat.zero_add] at hgp
      have harg : (fun j : Fin (w - 1) => y (j.1 + 1 + p)) = fun j : Fin (w - 1) => decide (j.1 < w - 2) := by
        funext ⟨j, hj⟩
        rw [hy_ge (j + 1 + p) (by omega)]; dsimp only [base]
        by_cases hlt : j < w - 2
        · simp only [hlt, show j + 1 + p < 2 * K + m by omega, decide_true]
        · simp only [hlt, show ¬ (j + 1 + p < 2 * K + m) by omega, decide_false]
      rw [harg, hQ10, Bool.xor_false] at hgp
      exact hgp
    have hinv : ∀ d : Nat, d < s →
        phiN (1 + d) y p = true ∧
        (∀ j : Nat, p + 1 ≤ j → j < p + m - 2 * d → phiN (1 + d) y j = false) ∧
        phiN (1 + d) y (p + m - 2 * d) = true := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨?_, ?_, ?_⟩
        · unfold phiN phiN phi rule
          rw [hyp, hy_ge (p + 1) (by omega), hy_ge (p + 2) (by omega)]
          dsimp only [base]
          simp only [show p + 1 < 2 * K + m by omega, show p + 2 < 2 * K + m by omega, decide_true]; rfl
        · intro j hj1 hj2
          unfold phiN phiN phi rule
          rw [hy_ge j (by omega), hy_ge (j + 1) (by omega)]
          dsimp only [base]
          simp only [show j < 2 * K + m by omega, show j + 1 < 2 * K + m by omega, decide_true]
          cases y (j + 2) <;> rfl
        · unfold phiN phiN phi rule
          rw [hy_ge (p + m - 2 * 0) (by omega), hy_ge (p + m - 2 * 0 + 1) (by omega),
              hy_ge (p + m - 2 * 0 + 2) (by omega)]
          dsimp only [base]
          simp only [show p + m - 2 * 0 < 2 * K + m by omega,
            show ¬ (p + m - 2 * 0 + 1 < 2 * K + m) by omega,
            show ¬ (p + m - 2 * 0 + 2 < 2 * K + m) by omega, decide_true, decide_false]; rfl
      | succ d ih =>
        intro hds
        obtain ⟨hpT, hmidF, hendT⟩ := ih (by omega)
        have hstep_eq : 1 + (d + 1) = (1 + d) + 1 := by omega
        rw [hstep_eq]
        refine ⟨?_, ?_, ?_⟩
        · unfold phiN phi rule
          rw [hpT, hmidF (p + 1) (by omega) (by omega), hmidF (p + 2) (by omega) (by omega)]; rfl
        · intro j hj1 hj2
          unfold phiN phi rule
          rw [hmidF j hj1 (by omega), hmidF (j + 1) (by omega) (by omega), hmidF (j + 2) (by omega) (by omega)]; rfl
        · unfold phiN phi rule
          have ha2 : p + m - 2 * (d + 1) + 2 = p + m - 2 * d := by omega
          rw [hmidF (p + m - 2 * (d + 1)) (by omega) (by omega),
              hmidF (p + m - 2 * (d + 1) + 1) (by omega) (by omega),
              ha2, hendT]; rfl
    obtain ⟨hpT, hmidF, _⟩ := hinv (s - 1) (by omega)
    have hsp1 : s + 1 = (1 + (s - 1)) + 1 := by omega
    rw [hsp1] at hvan
    unfold phiN phi rule at hvan
    rw [hpT, hmidF (p + 1) (by omega) (by omega), hmidF (p + 2) (by omega) (by omega)] at hvan
    cases hvan

private theorem leftPermutive_width2_not_local_factor
    (Q : (Fin 1 → Bool) → Bool) (hMS : MinimalSpanLP 2 Q)
    (k : Nat) (hk : 1 ≤ k) (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piLP 2 Q (evol x k) = G (piLP 2 Q x)) :
    False := by
  obtain ⟨_, b, hb⟩ := hMS
  have hne : Q (fun _ => false) ≠ Q (fun _ => true) := by
    intro heq; apply hb
    have h1 : (fun j : Fin 1 => if h : j.1 < 2 - 2 then b ⟨j.1, h⟩ else false) = fun _ => false := by
      funext ⟨j, hj⟩; simp [show ¬ (j < 2 - 2) by omega]
    have h2 : (fun j : Fin 1 => if h : j.1 < 2 - 2 then b ⟨j.1, h⟩ else true) = fun _ => true := by
      funext ⟨j, hj⟩; simp [show ¬ (j < 2 - 2) by omega]
    rw [h1, h2]; exact heq
  let c0 := Q (fun _ => false)
  let g : (Fin 1 → Bool) → Bool := fun u => xor (u ⟨0, by omega⟩) c0
  have hQ_eq : ∀ u : Fin 1 → Bool, Q u = xor (u ⟨0, by omega⟩) c0 := by
    intro u
    cases hu : u ⟨0, by omega⟩
    · have huf : u = fun _ => false := by
        funext ⟨j, hj⟩; cases j with | zero => exact hu | succ _ => omega
      rw [huf, Bool.false_xor]
    · have hut : u = fun _ => true := by
        funext ⟨j, hj⟩; cases j with | zero => exact hu | succ _ => omega
      rw [hut, Bool.true_xor]
      cases h0 : Q (fun _ => false) <;> cases h1 : Q (fun _ => true)
      · exact absurd (by rw [h0, h1]) hne
      · simp [c0, h0]
      · simp [c0, h0]
      · exact absurd (by rw [h0, h1]) hne
  have hpi_eq : ∀ x, piLP 2 Q x = piRP 2 g x := by
    intro x; funext i; unfold piLP piRP; dsimp only [g]
    rw [hQ_eq, show i + ((0 : Nat) : Int) = i by omega,
        show i + 1 + ((0 : Nat) : Int) = i + 1 by omega,
        show i + ((2 - 1 : Nat) : Int) = i + 1 by omega]
    cases x i <;> cases x (i + 1) <;> cases c0 <;> rfl
  have hMS_RP : MinimalSpanRP 2 g := by
    refine ⟨Nat.le_refl 2, fun _ => false, ?_⟩
    dsimp only [g]; simp only [dite_true]; cases c0 <;> decide
  have hFac_RP : ∀ x, piRP 2 g (evol x k) = G (piRP 2 g x) := by
    intro x; rw [← hpi_eq, ← hpi_eq]; exact hFac x
  exact rightPermutive_not_local_factor 2 k hk g hMS_RP r G hLoc hFac_RP

/-- All-width (`w ≥ 2`), all-lag (`k ≥ 1`) classification of minimal-span left-permutive
Boolean local factors of `evol · k`: every such factor has odd width `w = 2 * t + 1` (`t ≥ 1`)
and equals `fun x i => xor (evol x t (i + t)) q0` for some `q0 : Bool` (in particular, no
even-width factor exists). -/
theorem leftPermutive_all_lag_classification
    (w k : Nat) (hw : 2 ≤ w) (hk : 1 ≤ k)
    (Q : (Fin (w - 1) → Bool) → Bool)
    (hMS : MinimalSpanLP w Q)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, piLP w Q (evol x k) = G (piLP w Q x)) :
    ∃ (t : Nat) (q0 : Bool), 1 ≤ t ∧ w = 2 * t + 1 ∧
      ∀ (x : Int → Bool) (i : Int), piLP w Q x i = xor (evol x t (i + (t : Int))) q0 := by
  induction w using Nat.strongRecOn generalizing G with
  | ind w ih =>
    by_cases hw2 : w = 2
    · subst hw2
      exact False.elim (leftPermutive_width2_not_local_factor Q hMS k hk r G hLoc hFac)
    · by_cases hw3 : w = 3
      · subst hw3
        obtain ⟨q0, hq0⟩ := leftPermutive_width3_classification Q hMS k hk r G hLoc hFac
        exact ⟨1, q0, Nat.le_refl 1, rfl, hq0⟩
      · have hw4 : 4 ≤ w := by omega
        let c0 := Q (fun _ => false)
        let Q' : (Fin (w - 1) → Bool) → Bool := fun v => xor (Q v) c0
        let G' : (Int → Bool) → (Int → Bool) := fun z i => xor (G (fun j => xor (z j) c0) i) c0
        have hpi'_eq : ∀ x i, piLP w Q' x i = xor (piLP w Q x i) c0 := by
          intro x i; unfold piLP; dsimp only [Q']
          cases x i <;> cases Q (fun j => x (i + 1 + (j.1 : Int))) <;> cases c0 <;> rfl
        have hMS' : MinimalSpanLP w Q' := by
          obtain ⟨h2, b, hb⟩ := hMS
          refine ⟨h2, b, ?_⟩
          dsimp only [Q']; intro heq; apply hb
          cases h1 : Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else false) <;>
          cases h2 : Q (fun j => if h : j.1 < w - 2 then b ⟨j.1, h⟩ else true) <;>
          cases c0 <;> simp_all
        have hLoc' : OriginLocal r G' := by
          intro z1 z2 hag; dsimp only [G']
          congr 1; apply hLoc; intro i hi1 hi2; rw [hag i hi1 hi2]
        have hFac' : ∀ x : Int → Bool, piLP w Q' (evol x k) = G' (piLP w Q' x) := by
          intro x; funext i; rw [hpi'_eq]; dsimp only [G']
          have hinv : (fun j => xor (piLP w Q' x j) c0) = piLP w Q x := by
            funext j; rw [hpi'_eq]; cases piLP w Q x j <;> cases c0 <;> rfl
          rw [hinv, ← congrFun (hFac x) i]
        have hQ'0 : Q' (fun _ => false) = false := by dsimp only [Q', c0]; cases Q (fun _ => false) <;> rfl
        cases hQ'1 : Q' (fun _ => true)
        · exact False.elim (leftPermutive_caseB_impossible w k hw4 hk Q' hMS' hQ'0 hQ'1 r G' hLoc' hFac')
        · have hLP3 := leftPermutive_kernel_invariance w k (by omega) hk Q' hMS' r G' hLoc' hFac'
          have hdz0 : DeltaZero w hw4 Q' (fun _ => false) := by
            intro v0 v1 hv00 hv01 hv1or hs0 hs1
            have hws0 : wordStep (w - 1) v0 = wordStep (w - 1) (fun _ => false) := by
              funext ⟨j, hj⟩; rw [hs0 ⟨j, hj⟩]; rfl
            have hws1 : wordStep (w - 1) v1 = wordStep (w - 1) (fun _ => true) := by
              funext ⟨j, hj⟩; rw [hs1 ⟨j, hj⟩]; rfl
            have hq0 : Q' v0 = false := by
              rw [← hQ'0]; apply hLP3 v0 (fun _ => false) hws0
              rw [hv00, hv01]
            have hq1 : Q' v1 = true := by
              rw [← hQ'1]; apply hLP3 v1 (fun _ => true) hws1
              rw [hv1or]; rfl
            rw [hq0, hq1]; decide
          have hF1 := (leftPermutive_delta_zero_forces_f1_factor w k hw4 hk Q' hMS' r G' hLoc' hFac' hdz0).2
          obtain ⟨Q1, hDesc, hLoc1, _, hFac1, hMS1⟩ :=
            leftPermutive_f1_descent_step w hw4 k hk Q' hMS' r G' hLoc' hFac' hF1
          obtain ⟨t', q0', ht'1, hw2_eq, hIH⟩ :=
            ih (w - 2) (by omega) (by omega) Q1 hMS1 (fun z i => G' (fun j => z (j + i)) 0) hLoc1 hFac1
          refine ⟨t' + 1, xor q0' c0, by omega, by omega, fun x i => ?_⟩
          have hx' := hDesc x i
          rw [hIH (evol x 1) (i + 1), ← evol_add_eq t' 1 x,
              show i + 1 + (t' : Int) = i + ((t' + 1 : Nat) : Int) by omega] at hx'
          rw [hpi'_eq] at hx'
          cases h1 : piLP w Q x i <;> cases h2 : evol x (t' + 1) (i + ((t' + 1 : Nat) : Int)) <;>
          cases q0' <;> cases hc0 : c0 <;> rw [h1, h2, hc0] at hx' <;> first | rfl | cases hx'

/-! ## Section 3: Master all-width, all-lag permutive classification and converse -/

/-- Left-permutivity of a width-`w` local Boolean rule `Phi`: flipping coordinate `0` always flips
the output. -/
def IsLeftPermutive (w : Nat) (Phi : (Fin w → Bool) → Bool) : Prop :=
  ∃ (hw : 1 ≤ w),
  ∀ v1 v2 : Fin w → Bool,
    (∀ j : Fin w, j.1 ≠ 0 → v1 j = v2 j) →
    v1 ⟨0, by omega⟩ ≠ v2 ⟨0, by omega⟩ →
    Phi v1 ≠ Phi v2

/-- Right-permutivity of a width-`w` local Boolean rule `Phi`: flipping coordinate `w - 1` always
flips the output. -/
def IsRightPermutive (w : Nat) (Phi : (Fin w → Bool) → Bool) : Prop :=
  ∃ (hw : 1 ≤ w),
  ∀ v1 v2 : Fin w → Bool,
    (∀ j : Fin w, j.1 ≠ w - 1 → v1 j = v2 j) →
    v1 ⟨w - 1, by omega⟩ ≠ v2 ⟨w - 1, by omega⟩ →
    Phi v1 ≠ Phi v2

/-- For every width `w ≥ 2`, every lag `k ≥ 1`, every minimal-span permutive (left-, right-, or
bi-permutive) Boolean sliding-block observation `PiB 1 Phi`, and every local update `G`
(`OriginLocal r G`): the right-permutive (hence bipermutive) case is empty by
`Rule30RightPermutiveFactors.rightPermutive_not_local_factor`, and every remaining (left-permutive)
local factor of `evol · k` has odd width `w = 2 * t + 1` (`t ≥ 1`) and equals
`fun x i => xor (evol x t (i + t)) q0` for some `q0 : Bool`. -/
theorem permutive_all_lag_classification
    (w k : Nat) (hw : 2 ≤ w) (hk : 1 ≤ k)
    (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan (by omega : 1 ≤ w) Phi)
    (hPerm : IsLeftPermutive w Phi ∨ IsRightPermutive w Phi)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    ∃ (t : Nat) (q0 : Bool), 1 ≤ t ∧ w = 2 * t + 1 ∧
      ∀ (x : Int → Bool) (i : Int), PiB 1 Phi x i = xor (evol x t (i + (t : Int))) q0 := by
  rcases hPerm with hLP | hRP
  · let Q : (Fin (w - 1) → Bool) → Bool := fun u =>
      Phi (fun j => if h : j.1 = 0 then false else u ⟨j.1 - 1, by omega⟩)
    have hPhi_eq : ∀ v : Fin w → Bool,
        Phi v = xor (v ⟨0, by omega⟩) (Q (fun j => v ⟨j.1 + 1, by omega⟩)) := by
      intro v
      let v0 : Fin w → Bool := fun j => if h : j.1 = 0 then false else v ⟨j.1, j.2⟩
      have htail : ∀ j : Fin w, j.1 ≠ 0 → v j = v0 j := by
        intro ⟨j, hj⟩ hjne; dsimp only [v0]; simp [hjne]
      have hQ_eq : Q (fun j => v ⟨j.1 + 1, by omega⟩) = Phi v0 := by
        dsimp only [Q]; congr 1; funext ⟨j, hj⟩
        dsimp only [v0]
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp only [hj0, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
      rw [hQ_eq]
      cases hv0 : v ⟨0, by omega⟩
      · have heq : v = v0 := by
          funext ⟨j, hj⟩; by_cases hj0 : j = 0
          · subst hj0; dsimp only [v0]; simp [hv0]
          · exact htail ⟨j, hj⟩ hj0
        rw [heq, Bool.false_xor]
      · have hne0 : v ⟨0, by omega⟩ ≠ v0 ⟨0, by omega⟩ := by dsimp only [v0]; simp [hv0]
        have hne := hLP.2 v v0 htail hne0
        cases h1 : Phi v <;> cases h2 : Phi v0 <;> simp_all
    have hpi_eq : ∀ x, PiB 1 Phi x = piLP w Q x := by
      intro x; funext i; unfold PiB piLP
      rw [hPhi_eq]
      have h0 : ((1 : Nat) : Int) * i + ((0 : Nat) : Int) = i := by omega
      rw [h0]
      have harg : (fun j : Fin (w - 1) => x (((1 : Nat) : Int) * i + ((j.1 + 1 : Nat) : Int))) =
          (fun j : Fin (w - 1) => x (i + 1 + (j.1 : Int))) := by
        funext ⟨j, hj⟩; congr 1; omega
      rw [harg]
    have hMS_LP : MinimalSpanLP w Q := by
      obtain ⟨_, u1, u2, hu_ag, hu_ne⟩ := hMS
      refine ⟨hw, fun j => u1 ⟨j.1 + 1, by omega⟩, ?_⟩
      have hu0 : u1 ⟨0, by omega⟩ = u2 ⟨0, by omega⟩ := hu_ag ⟨0, by omega⟩ (by dsimp only; omega)
      rw [hPhi_eq u1, hPhi_eq u2, hu0] at hu_ne
      have hQ_ne : Q (fun j => u1 ⟨j.1 + 1, by omega⟩) ≠ Q (fun j => u2 ⟨j.1 + 1, by omega⟩) := by
        intro heq; apply hu_ne; rw [heq]
      have htail_ag : ∀ j : Fin (w - 1), j.1 < w - 2 → u1 ⟨j.1 + 1, by omega⟩ = u2 ⟨j.1 + 1, by omega⟩ := by
        intro ⟨j, hj⟩ hlt; dsimp only at hlt; exact hu_ag ⟨j + 1, by omega⟩ (by dsimp only; omega)
      have hlast_ne : u1 ⟨w - 1, by omega⟩ ≠ u2 ⟨w - 1, by omega⟩ := by
        intro heq
        have hfun : (fun j : Fin (w - 1) => u1 ⟨j.1 + 1, by omega⟩) =
            (fun j : Fin (w - 1) => u2 ⟨j.1 + 1, by omega⟩) := by
          funext ⟨j, hj⟩
          by_cases hlt : j < w - 2
          · exact htail_ag ⟨j, hj⟩ hlt
          · have hidx : (⟨j + 1, by omega⟩ : Fin w) = ⟨w - 1, by omega⟩ := by apply Fin.ext; dsimp only; omega
            rw [hidx]; exact heq
        rw [hfun] at hQ_ne; exact hQ_ne rfl
      have hmatch : ∀ (u : Fin w → Bool),
          (∀ j : Fin (w - 1), j.1 < w - 2 → u ⟨j.1 + 1, by omega⟩ = u1 ⟨j.1 + 1, by omega⟩) →
          (fun j : Fin (w - 1) => u ⟨j.1 + 1, by omega⟩) =
          (fun j : Fin (w - 1) => if h : j.1 < w - 2 then u1 ⟨j.1 + 1, by omega⟩ else u ⟨w - 1, by omega⟩) := by
        intro u hag; funext ⟨j, hj⟩
        by_cases hlt : j < w - 2
        · simp only [hlt, dite_true]; exact hag ⟨j, hj⟩ hlt
        · simp only [hlt, dite_false]; congr 1; apply Fin.ext; dsimp only; omega
      rw [hmatch u1 (fun _ _ => rfl), hmatch u2 (fun j hlt => (htail_ag j hlt).symm)] at hQ_ne
      cases h1 : u1 ⟨w - 1, by omega⟩ <;> cases h2 : u2 ⟨w - 1, by omega⟩
      · exact absurd (by rw [h1, h2]) hlast_ne
      · simp only [h1, h2] at hQ_ne; exact hQ_ne
      · simp only [h1, h2] at hQ_ne; exact Ne.symm hQ_ne
      · exact absurd (by rw [h1, h2]) hlast_ne
    have hFac_LP : ∀ x, piLP w Q (evol x k) = G (piLP w Q x) := by
      intro x; rw [← hpi_eq, ← hpi_eq]; exact hFac x
    obtain ⟨t, q0, ht1, hw_eq, hcl⟩ :=
      leftPermutive_all_lag_classification w k hw hk Q hMS_LP r G hLoc hFac_LP
    exact ⟨t, q0, ht1, hw_eq, fun x i => by rw [hpi_eq]; exact hcl x i⟩
  · let g : (Fin (w - 1) → Bool) → Bool := fun u =>
      Phi (fun j => if h : j.1 < w - 1 then u ⟨j.1, h⟩ else false)
    have hPhi_eq : ∀ v : Fin w → Bool,
        Phi v = xor (g (fun j => v ⟨j.1, by omega⟩)) (v ⟨w - 1, by omega⟩) := by
      intro v
      let v0 : Fin w → Bool := fun j => if h : j.1 < w - 1 then v ⟨j.1, j.2⟩ else false
      have hhead : ∀ j : Fin w, j.1 ≠ w - 1 → v j = v0 j := by
        intro ⟨j, hj⟩ hjne; dsimp only at hjne; dsimp only [v0]; simp only [show j < w - 1 by omega, dite_true]
      have hg_eq : g (fun j => v ⟨j.1, by omega⟩) = Phi v0 := rfl
      rw [hg_eq]
      cases hvL : v ⟨w - 1, by omega⟩
      · have heq : v = v0 := by
          funext ⟨j, hj⟩; by_cases hlt : j < w - 1
          · exact hhead ⟨j, hj⟩ (by dsimp only; omega)
          · have hjeq : j = w - 1 := by omega
            subst hjeq; dsimp only [v0]; simp [hvL]
        rw [heq, Bool.xor_false]
      · have hneL : v ⟨w - 1, by omega⟩ ≠ v0 ⟨w - 1, by omega⟩ := by dsimp only [v0]; simp [hvL]
        have hne := hRP.2 v v0 hhead hneL
        cases h1 : Phi v <;> cases h2 : Phi v0 <;> simp_all
    have hpi_eq : ∀ x, PiB 1 Phi x = piRP w g x := by
      intro x; funext i; unfold PiB piRP
      rw [hPhi_eq]
      have harg : (fun j : Fin (w - 1) => x (((1 : Nat) : Int) * i + (j.1 : Int))) =
          (fun j : Fin (w - 1) => x (i + (j.1 : Int))) := by
        funext ⟨j, hj⟩; congr 1; omega
      have hlast : ((1 : Nat) : Int) * i + ((w - 1 : Nat) : Int) = i + ((w - 1 : Nat) : Int) := by omega
      rw [harg, hlast]
    have hMS_RP : MinimalSpanRP w g := by
      obtain ⟨⟨u1, u2, hu_ag, hu_ne⟩, _⟩ := hMS
      refine ⟨hw, fun j => u1 ⟨j.1 + 1, by omega⟩, ?_⟩
      have huL : u1 ⟨w - 1, by omega⟩ = u2 ⟨w - 1, by omega⟩ := hu_ag ⟨w - 1, by omega⟩ (by dsimp only; omega)
      rw [hPhi_eq u1, hPhi_eq u2, huL] at hu_ne
      have hg_ne : g (fun j => u1 ⟨j.1, by omega⟩) ≠ g (fun j => u2 ⟨j.1, by omega⟩) := by
        intro heq; apply hu_ne; rw [heq]
      have htail_ag : ∀ j : Fin (w - 1), j.1 ≠ 0 → u1 ⟨j.1, by omega⟩ = u2 ⟨j.1, by omega⟩ := by
        intro ⟨j, hj⟩ hjne; exact hu_ag ⟨j, by omega⟩ (by dsimp only; omega)
      have hfirst_ne : u1 ⟨0, by omega⟩ ≠ u2 ⟨0, by omega⟩ := by
        intro heq
        have hfun : (fun j : Fin (w - 1) => u1 ⟨j.1, by omega⟩) =
            (fun j : Fin (w - 1) => u2 ⟨j.1, by omega⟩) := by
          funext ⟨j, hj⟩
          by_cases hj0 : j = 0
          · subst hj0; exact heq
          · exact htail_ag ⟨j, hj⟩ hj0
        rw [hfun] at hg_ne; exact hg_ne rfl
      have hmatch : ∀ (u : Fin w → Bool),
          (∀ j : Fin (w - 1), j.1 ≠ 0 → u ⟨j.1, by omega⟩ = u1 ⟨j.1, by omega⟩) →
          (fun j : Fin (w - 1) => u ⟨j.1, by omega⟩) =
          (fun j : Fin (w - 1) => if h : j.1 = 0 then u ⟨0, by omega⟩ else u1 ⟨j.1 - 1 + 1, by omega⟩) := by
        intro u hag; funext ⟨j, hj⟩
        by_cases hj0 : j = 0
        · subst hj0; simp
        · simp only [hj0, dite_false]
          rw [hag ⟨j, hj⟩ hj0]; congr 1; apply Fin.ext; dsimp only; omega
      rw [hmatch u1 (fun _ _ => rfl), hmatch u2 (fun j hj0 => (htail_ag j hj0).symm)] at hg_ne
      cases h1 : u1 ⟨0, by omega⟩ <;> cases h2 : u2 ⟨0, by omega⟩
      · exact absurd (by rw [h1, h2]) hfirst_ne
      · simp only [h1, h2] at hg_ne; exact hg_ne
      · simp only [h1, h2] at hg_ne; exact Ne.symm hg_ne
      · exact absurd (by rw [h1, h2]) hfirst_ne
    have hFac_RP : ∀ x, piRP w g (evol x k) = G (piRP w g x) := by
      intro x; rw [← hpi_eq, ← hpi_eq]; exact hFac x
    exact False.elim (rightPermutive_not_local_factor w k hk g hMS_RP r G hLoc hFac_RP)

/-- Converse: for every iterate `t`, lag `k`, and Boolean offset `q0`, the shifted Rule 30 iterate
`fun x i => xor (evol x t (i + t)) q0` admits a local update `G` of radius `k`
(`OriginLocal k G`) commuting with `evol · k`. -/
theorem shifted_iterate_is_local_factor (t k : Nat) (q0 : Bool) :
    ∃ G : (Int → Bool) → (Int → Bool), OriginLocal k G ∧
      ∀ x : Int → Bool,
        (fun i : Int => xor (evol (evol x k) t (i + (t : Int))) q0) =
          G (fun i : Int => xor (evol x t (i + (t : Int))) q0) := by
  refine ⟨fun z i => xor (evol (fun j => xor (z j) q0) k i) q0, ?_, ?_⟩
  · intro z1 z2 hag
    dsimp only
    congr 1
    exact Rule30LightCone.evol_window (fun q h1 h2 => by rw [hag q (by omega) (by omega)])
  · intro x
    funext i
    dsimp only
    congr 1
    have hcancel : (fun j : Int => xor (xor (evol x t (j + (t : Int))) q0) q0) =
        fun j => evol x t (j + (t : Int)) := by
      funext j
      cases evol x t (j + (t : Int)) <;> cases q0 <;> rfl
    rw [hcancel, evol_shift_eq, ← evol_add_eq, ← evol_add_eq, Nat.add_comm]

end Ruliology.CellularAutomata.Rule30PermutiveFactors
