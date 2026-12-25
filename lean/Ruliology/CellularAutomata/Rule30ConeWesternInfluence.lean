module

public import Ruliology.CellularAutomata.Rule30ConeNoiseStability
public import Ruliology.CellularAutomata.Rule30ConeCertificates
public import Ruliology.CellularAutomata.Rule30ConePacking
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30TwoColumnEntropy
public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra
public import Ruliology.CellularAutomata.Rule30BiasContraction
public import Ruliology.CellularAutomata.Rule30ApexTransducer

/-!
# Western mixed derivatives, constant-fraction Walsh energy, and zero-input sensitivity for Rule 30 cones

Establishes universal structural theorems for the finite Rule 30 light-cone apex
`coneApex t : Fin (2 ^ (2 * t + 1)) -> Bool` in core Lean:

1. Exact binomial mixed-derivative law (`western_mixed_derivative_binom`):
   For every `t : Nat` and `1 <= k <= t`, differentiating `coneApex t` along the `(k + 1)`-element
   western stencil `S_k = [2k, 2k - 1, 2k - 3, ..., 3, 1]` yields the constant `binom2 t k`
   (`Rule30MahlerLucasEastAlgebra.binom2`, i.e. `C(t, k) mod 2`). The proof reads off the
   `colParityKd` / `hockey_stick_rev` binomial chain of `Rule30BiasContraction` (identifying the
   iterated odd-coordinate derivative of `evol` with `colParityKd`).

2. Western influences, constant-fraction high-degree Walsh energy, and all-`k` noise decay
   (`odd_binomial_influence_and_spectral_bounds`, `odd_time_exact_western_influences`,
   `uniform_sub_dictator_noise_decay`, `two_step_western_influence_bound`):
   - Whenever `binom2 t k = true`, every `j ∈ S_k` satisfies `Inf_j(coneApex t) >= 2 ^ (-k)`,
     `|walshCoeff (2t + 1) (coneApex t) e_0| <= 2 ^ (2t + 1) - 2 ^ (2t + 1 - k)`, and
     `highDegreeEnergy (2t + 1) (coneApex t) >= (2 ^ (k + 1) - 1) * 4 ^ (2t + 1 - k)`.
   - For every `1 <= k <= t` with `binom2 t k = true` and `0 <= b <= a`, `noiseCorrSum` obeys
     the all-`k` sub-dictator bound `uniform_sub_dictator_noise_decay` (covering every `t >= 1`
     at `k = t`, and giving `t`-independent factors at `k = 1, 2, ...`).
   - For every odd `t >= 1`, `Inf_1 = Inf_2 = 1/2` exact, `W^(>= 2) >= 3/4`, and
     `totalInfluence >= 2 * 2 ^ (2t + 1)`.
   - Across every two-step pair `(t, t + 2)` (`t >= 1`), `Inf_1(F_{t+2}) + Inf_1(F_t) >= 3/4`
     and `W^(>= 2)(F_{t+2}) + W^(>= 2)(F_t) >= 3/4` (`two_step_western_influence_bound`).

3. Zero-input (`u = 0`) sensitivity and certificate bounds via single-seed row popcount
   (`zero_seed_sensitivity_eq_row_popcount`, `zero_seed_sensitivity_and_certificate_bounds`):
   `pointSensitivity (2 * t + 1) (coneApex t) 0` equals the number of black cells in row `t` of
   the single-seed Rule 30 evolution `cell`. Combined with `Rule30ConePacking` and
   `Rule30ConeCertificates`, every dyadic window `[s, s + 2 ^ k)` contains some time `t` whose
   zero-input sensitivity and every certificate codimension at `0` are at least
   `(5 / 189) * (3 / 2) ^ k`.

4. Distance from functions annihilated by `westernStencil` and affine nonlinearity
   (`coneApex_distance_of_iterDeriv_eq_false`, `affine_mixed_derivative_zero`,
   `coneApex_affine_nonlinearity`):
   Whenever `1 <= k <= t` and `binom2 t k = true`, `coneApex t` disagrees on at least `2 ^ (2t - k)`
   inputs with every Boolean function `f` whose derivative along `westernStencil t k` vanishes
   identically (covering all degree-`<= k` polynomials over `F_2`, and in particular all affine
   functions via `affine_mixed_derivative_zero`).

These results concern the `(2t + 1)`-variable Boolean map `coneApex t` on arbitrary initial rows
(and single-bit perturbations of the all-white input `0`); they do not directly decide Prize
Problems 1–3 for the single-seed center column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ConeWesternInfluence

set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30LightCone
open Ruliology.CellularAutomata.Rule30TwoColumnEntropy
open Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra
open Ruliology.CellularAutomata.Rule30BiasContraction
open Ruliology.CellularAutomata.Rule30ApexTransducer
open Ruliology.CellularAutomata.Rule30ConeNoiseStability
open Ruliology.CellularAutomata.Rule30ConeCertificates
open Ruliology.CellularAutomata.Rule30ConePacking

/-! ### 0. Public Definitions -/

/-- First-order discrete Boolean derivative of `f` along coordinate `j`. -/
def derivAt {L : Nat} (j : Fin L) (f : Fin (2 ^ L) → Bool) (u : Fin (2 ^ L)) : Bool :=
  xor (f (flipCoord j u)) (f u)

/-- Iterated discrete Boolean derivative along a list of coordinates. -/
def iterDeriv {L : Nat} : List (Fin L) → (Fin (2 ^ L) → Bool) → Fin (2 ^ L) → Bool
  | [], f, u => f u
  | j :: js, f, u => derivAt j (iterDeriv js f) u

/-- The odd-index ladder `[2*m + 1, 2*m - 1, ..., 3, 1]` inside `Fin (2 * t + 1)`. -/
def westernOddCoords (t : Nat) : (m : Nat) → m < t → List (Fin (2 * t + 1))
  | 0, ht => [⟨1, by omega⟩]
  | m + 1, hm => ⟨2 * (m + 1) + 1, by omega⟩ :: westernOddCoords t m (by omega)

/-- The `(k + 1)`-coordinate western derivative stencil `[2*k, 2*k - 1, 2*k - 3, ..., 3, 1]`
inside `Fin (2 * t + 1)` for `1 ≤ k ≤ t`. -/
def westernStencil (t k : Nat) (hk : 1 ≤ k) (hkt : k ≤ t) : List (Fin (2 * t + 1)) :=
  ⟨2 * k, by omega⟩ :: westernOddCoords t (k - 1) (by omega)

/-- The unique weight-1 Walsh frequency involving coordinate `0` (`e_0 = 2 ^ L`). -/
def westBasisWord (L : Nat) : Fin (2 ^ (L + 1)) :=
  prependBit true ⟨0, Nat.two_pow_pos L⟩

/-- XOR over all coordinates `0 .. L - 1` of a Boolean vector. -/
def xorCoords : (L : Nat) → (Fin L → Bool) → Bool
  | 0, _ => false
  | m + 1, g => xor (g ⟨0, Nat.succ_pos m⟩) (xorCoords m (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))

/-- A Boolean function on `Fin (2 ^ L)` is affine if it is an XOR of a constant and a subset of input bits. -/
def IsAffine (L : Nat) (f : Fin (2 ^ L) → Bool) : Prop :=
  ∃ (c : Bool) (m : Fin L → Bool), ∀ u : Fin (2 ^ L),
    f u = xor c (xorCoords L (fun j => m j && wordBitFin u j))

/-! ### 1. Private Derivative and Counting Helpers -/

private theorem flipCoord_comm {L : Nat} (a b : Fin L) (u : Fin (2 ^ L)) :
    flipCoord a (flipCoord b u) = flipCoord b (flipCoord a u) := by
  apply ext_wordBitFin; intro i
  rw [wordBitFin_flipCoord, wordBitFin_flipCoord, wordBitFin_flipCoord, wordBitFin_flipCoord]
  by_cases ha : i = a <;> by_cases hb : i = b
  · subst ha; subst hb; simp
  · subst ha; simp [hb]
  · subst hb; simp [ha]
  · simp [ha, hb]

private theorem countPow2_true : ∀ L : Nat, countPow2 L (fun _ => true) = 2 ^ L
  | 0 => rfl
  | L + 1 => by dsimp only [countPow2]; rw [countPow2_true L, Nat.pow_succ]; omega

private theorem countPow2_xor_le : ∀ (L : Nat) (p q : Fin (2 ^ L) → Bool),
    countPow2 L (fun u => xor (p u) (q u)) ≤ countPow2 L p + countPow2 L q
  | 0, p, q => by
    dsimp only [countPow2]
    have hbool : ∀ a b : Bool, (if xor a b then 1 else 0) ≤ (if a then 1 else 0) + (if b then 1 else 0) := by decide
    exact hbool _ _
  | L + 1, p, q => by
    dsimp only [countPow2]
    have h0 := countPow2_xor_le L (fun u => p (prependBit false u)) (fun u => q (prependBit false u))
    have h1 := countPow2_xor_le L (fun u => p (prependBit true u)) (fun u => q (prependBit true u))
    omega

private theorem countPow2_flipCoord : ∀ {L : Nat} (j : Fin L) (p : Fin (2 ^ L) → Bool),
    countPow2 L (fun u => p (flipCoord j u)) = countPow2 L p
  | 0, j, _ => nomatch j
  | L + 1, ⟨0, _⟩, p => by
    dsimp only [countPow2]
    have h0 : (fun u : Fin (2 ^ L) => p (flipCoord ⟨0, Nat.succ_pos L⟩ (prependBit false u))) =
        fun u => p (prependBit true u) := funext fun u => by rw [flipCoord_zero_prepend]; rfl
    have h1 : (fun u : Fin (2 ^ L) => p (flipCoord ⟨0, Nat.succ_pos L⟩ (prependBit true u))) =
        fun u => p (prependBit false u) := funext fun u => by rw [flipCoord_zero_prepend]; rfl
    rw [h0, h1, Nat.add_comm]
  | L + 1, ⟨k + 1, hk⟩, p => by
    dsimp only [countPow2]
    have h0 : (fun u : Fin (2 ^ L) => p (flipCoord ⟨k + 1, hk⟩ (prependBit false u))) =
        fun u => p (prependBit false (flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ u)) :=
      funext fun u => by rw [flipCoord_succ_prepend]
    have h1 : (fun u : Fin (2 ^ L) => p (flipCoord ⟨k + 1, hk⟩ (prependBit true u))) =
        fun u => p (prependBit true (flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ u)) :=
      funext fun u => by rw [flipCoord_succ_prepend]
    rw [h0, h1, countPow2_flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun u => p (prependBit false u)),
        countPow2_flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun u => p (prependBit true u))]

private theorem countPow2_derivAt_le {L : Nat} (j : Fin L) (g : Fin (2 ^ L) → Bool) :
    countPow2 L (derivAt j g) ≤ 2 * countPow2 L g := by
  have h1 := countPow2_xor_le L (fun u => g (flipCoord j u)) g
  rw [countPow2_flipCoord j g] at h1
  exact Nat.le_trans h1 (by omega)

private theorem countPow2_iterDeriv_le {L : Nat} : ∀ (js : List (Fin L)) (g : Fin (2 ^ L) → Bool),
    countPow2 L (iterDeriv js g) ≤ 2 ^ js.length * countPow2 L g
  | [], g => by simp [iterDeriv]
  | j :: js, g => by
    dsimp only [iterDeriv, List.length]
    have h1 := countPow2_derivAt_le j (iterDeriv js g)
    have h2 := countPow2_iterDeriv_le js g
    have h3 : 2 * countPow2 L (iterDeriv js g) ≤ 2 * (2 ^ js.length * countPow2 L g) :=
      Nat.mul_le_mul_left 2 h2
    have h4 : 2 * (2 ^ js.length * countPow2 L g) = 2 ^ (js.length + 1) * countPow2 L g := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ js.length)]
    exact Nat.le_trans h1 (h4 ▸ h3)

private theorem derivAt_comm {L : Nat} (a b : Fin L) (g : Fin (2 ^ L) → Bool) (u : Fin (2 ^ L)) :
    derivAt a (derivAt b g) u = derivAt b (derivAt a g) u := by
  dsimp only [derivAt]
  rw [flipCoord_comm a b u]
  cases g (flipCoord b (flipCoord a u)) <;> cases g (flipCoord a u) <;>
    cases g (flipCoord b u) <;> cases g u <;> rfl

private theorem iterDeriv_derivAt_comm {L : Nat} : ∀ (js : List (Fin L)) (j : Fin L)
    (g : Fin (2 ^ L) → Bool) (u : Fin (2 ^ L)),
    iterDeriv js (derivAt j g) u = derivAt j (iterDeriv js g) u
  | [], _, _, _ => rfl
  | a :: js, j, g, u => by
    dsimp only [iterDeriv]
    have hfun : iterDeriv js (derivAt j g) = derivAt j (iterDeriv js g) :=
      funext (iterDeriv_derivAt_comm js j g)
    rw [hfun, derivAt_comm]

private theorem derivAt_not {L : Nat} (j : Fin L) (g : Fin (2 ^ L) → Bool) (u : Fin (2 ^ L)) :
    derivAt j (fun v => !(g v)) u = derivAt j g u := by
  dsimp only [derivAt]; cases g (flipCoord j u) <;> cases g u <;> rfl

private theorem coordInfluence_eq_countPow2_derivAt (L : Nat) (f : Fin (2 ^ L) → Bool) (j : Fin L) :
    coordInfluence L f j = countPow2 L (derivAt j f) := by
  dsimp only [coordInfluence]
  refine countPow2_congr (fun u => ?_)
  dsimp only [derivAt]
  cases f (flipCoord j u) <;> cases f u <;> decide

private theorem mem_erase_deriv {L : Nat} : ∀ (S : List (Fin L)) (j : Fin L) (_hj : j ∈ S),
    ∃ rest : List (Fin L), rest.length + 1 = S.length ∧
      ∀ (f : Fin (2 ^ L) → Bool) (u : Fin (2 ^ L)), iterDeriv S f u = iterDeriv rest (derivAt j f) u
  | [], _, hj => nomatch hj
  | a :: as, j, hj => by
    rcases List.mem_cons.mp hj with rfl | hmem
    · refine ⟨as, by simp, fun f u => ?_⟩
      exact (iterDeriv_derivAt_comm as j f u).symm
    · obtain ⟨rest, hlen, heq⟩ := mem_erase_deriv as j hmem
      refine ⟨a :: rest, by simp [hlen], fun f u => ?_⟩
      dsimp only [iterDeriv, derivAt]
      rw [heq f (flipCoord a u), heq f u]

/-! ### 2. Exact Binomial Mixed-Derivative Theorem via `Rule30BiasContraction.colParityKd` -/

private def flipAt (x : Int → Bool) (i : Int) (p : Int) : Bool :=
  if p = i then !(x p) else x p

private def derivInt (i : Int) (F : (Int → Bool) → Bool) (x : Int → Bool) : Bool :=
  xor (F (flipAt x i)) (F x)

private theorem derivInt_xor (i : Int) (F G : (Int → Bool) → Bool) (x : Int → Bool) :
    derivInt i (fun y => xor (F y) (G y)) x = xor (derivInt i F x) (derivInt i G x) := by
  dsimp only [derivInt]
  cases F (flipAt x i) <;> cases G (flipAt x i) <;> cases F x <;> cases G x <;> rfl

private theorem derivInt_not (i : Int) (F : (Int → Bool) → Bool) (x : Int → Bool) :
    derivInt i (fun y => !(F y)) x = derivInt i F x := by
  dsimp only [derivInt]; cases F (flipAt x i) <;> cases F x <;> rfl

private theorem derivInt_and_const (i : Int) (b : Bool) (F : (Int → Bool) → Bool) (x : Int → Bool) :
    derivInt i (fun y => b && F y) x = (b && derivInt i F x) := by
  dsimp only [derivInt]; cases b <;> cases F (flipAt x i) <;> cases F x <;> rfl

private theorem derivInt_xorSum (i : Int) : ∀ (n : Nat) (G : Nat → (Int → Bool) → Bool) (x : Int → Bool),
    derivInt i (fun y => xorSum (fun u => G u y) n) x = xorSum (fun u => derivInt i (G u) x) n
  | 0, _, _ => rfl
  | n + 1, G, x => by
    dsimp only [xorSum]
    rw [derivInt_xor, derivInt_xorSum i n G x]

private theorem xorSum_append (a : Nat) : ∀ (b : Nat) (g : Nat → Bool),
    xorSum g (a + b) = xor (xorSum g a) (xorSum (fun j => g (a + j)) b)
  | 0, g => by simp [xorSum]
  | b + 1, g => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    dsimp only [xorSum]
    rw [xorSum_append a b g]
    cases xorSum g a <;> cases xorSum (fun j => g (a + j)) b <;> cases g (a + b) <;> rfl

private theorem evol_flipAt_far {s : Nat} {q i : Int} (hi : i < q - s ∨ q + s < i) (x : Int → Bool) :
    evol (flipAt x i) s q = evol x s q :=
  evol_window (fun p h1 h2 => by dsimp only [flipAt]; rw [ite_eq_right (by omega)])

private theorem evol_flipAt_left (s : Nat) (q : Int) (x : Int → Bool) :
    evol (flipAt x (q - s)) s q = !(evol x s q) :=
  evol_flip_leftmost s q
    (fun p h1 _ => by dsimp only [flipAt]; rw [ite_eq_right (by omega)])
    (by dsimp only [flipAt]; rw [ite_eq_left rfl])

private theorem derivInt_evol_second_left (q : Int) (t : Nat) (x : Int → Bool) :
    derivInt (q - t + 1) (fun y => evol y t q) x =
      xorSum (fun u => !(evol x u (q - t + u + 2))) t := by
  have hdiag : ∀ s : Nat, s ≤ t →
      derivInt (q - t + 1) (fun y => evol y s (q - t + s)) x =
        xorSum (fun u => !(evol x u (q - t + u + 2))) s := by
    intro s; induction s with
    | zero =>
      intro _; dsimp only [derivInt, xorSum, evol, flipAt]
      rw [ite_eq_right (by omega)]; exact Bool.xor_self _
    | succ s ih =>
      intro hs
      dsimp only [xorSum]
      rw [← ih (by omega)]
      dsimp only [derivInt]
      have e1 : q - t + ((s + 1 : Nat) : Int) - 1 = q - t + s := by omega
      have e2 : q - t + ((s + 1 : Nat) : Int) = q - t + s + 1 := by omega
      have e3 : q - t + ((s + 1 : Nat) : Int) + 1 = q - t + s + 2 := by omega
      show xor (rule (evol (flipAt x (q - t + 1)) s (q - t + ((s + 1 : Nat) : Int) - 1))
                     (evol (flipAt x (q - t + 1)) s (q - t + ((s + 1 : Nat) : Int)))
                     (evol (flipAt x (q - t + 1)) s (q - t + ((s + 1 : Nat) : Int) + 1)))
               (rule (evol x s (q - t + ((s + 1 : Nat) : Int) - 1))
                     (evol x s (q - t + ((s + 1 : Nat) : Int)))
                     (evol x s (q - t + ((s + 1 : Nat) : Int) + 1))) = _
      rw [e1, e3, e2]
      have hB : evol (flipAt x (q - t + 1)) s (q - t + s + 1) = !(evol x s (q - t + s + 1)) := by
        have := evol_flipAt_left s (q - t + s + 1) x
        rwa [show q - t + s + 1 - s = q - t + 1 by omega] at this
      have hC : evol (flipAt x (q - t + 1)) s (q - t + s + 2) = evol x s (q - t + s + 2) :=
        evol_flipAt_far (s := s) (q := q - t + s + 2) (i := q - t + 1) (Or.inl (by omega)) x
      rw [hB, hC]
      dsimp only [rule]
      cases evol (flipAt x (q - t + 1)) s (q - t + s) <;>
        cases evol x s (q - t + s) <;>
        cases evol x s (q - t + s + 1) <;>
        cases evol x s (q - t + s + 2) <;> rfl
  have h := hdiag t (Nat.le_refl t)
  rwa [show q - t + t = q by omega] at h

private def oddDerivInt (q : Int) (t : Nat) : Nat → ((Int → Bool) → Bool) → (Int → Bool) → Bool
  | 0, F => derivInt (q - t + 1) F
  | m + 1, F => derivInt (q - t + 2 * ((m + 1 : Nat) : Int) + 1) (oddDerivInt q t m F)

private theorem shiftedCone_at_shift (x : Int → Bool) (q : Int) (t s j : Nat) :
    shiftedCone (fun k => x (q - (t : Int) + (k : Int))) s j =
      evol x s (q - (t : Int) + (s : Int) + (j : Int)) := by
  have hfn : (fun k : Nat => x (q - (t : Int) + (k : Int))) =
      fun k : Nat => (fun p => x (p + q)) ((k : Int) - (t : Int)) := by
    funext k; congr 1; omega
  rw [hfn, shiftedCone_eq_evol (fun p => x (p + q)) t s j, evol_shift]
  congr 1; omega

private theorem oddDerivInt_evol_eq_colParityKd (q : Int) (t : Nat) : ∀ (m : Nat) (x : Int → Bool),
    oddDerivInt q t m (fun y => evol y t q) x =
      colParityKd (fun k => x (q - (t : Int) + (k : Int))) t m
  | 0, x => by
    dsimp only [oddDerivInt, colParityKd]
    rw [Nat.sub_zero, derivInt_evol_second_left]
    refine xorSum_congr (fun u _ => ?_)
    rw [shiftedCone_at_shift]
    have h0 : binom2 (t - 1 - u) 0 = true := by unfold binom2; simp
    rw [h0, Bool.true_and]
    congr 2
  | m + 1, x => by
    dsimp only [oddDerivInt]
    have hfun : oddDerivInt q t m (fun y => evol y t q) =
        fun y => colParityKd (fun k => y (q - (t : Int) + (k : Int))) t m :=
      funext (oddDerivInt_evol_eq_colParityKd q t m)
    rw [hfun]
    dsimp only [colParityKd]
    rw [derivInt_xorSum]
    have hterm : ∀ u, u < t - m →
        derivInt (q - t + 2 * ((m + 1 : Nat) : Int) + 1)
          (fun y => binom2 (t - 1 - u) m && !(shiftedCone (fun k => y (q - (t : Int) + (k : Int))) u (2 * m + 2))) x =
        (binom2 (t - 1 - u) m && xorSum (fun r => !(shiftedCone (fun k => x (q - (t : Int) + (k : Int))) r (2 * (m + 1) + 2))) u) := by
      intro u _
      have heq_f : (fun y => binom2 (t - 1 - u) m && !(shiftedCone (fun k => y (q - (t : Int) + (k : Int))) u (2 * m + 2))) =
          fun y => binom2 (t - 1 - u) m && !(evol y u (q - t + u + 2 * ((m + 1 : Nat) : Int))) := by
        funext y; rw [shiftedCone_at_shift]; congr 3
      rw [heq_f, derivInt_and_const, derivInt_not]
      have hsec := derivInt_evol_second_left (q - t + u + 2 * ((m + 1 : Nat) : Int)) u x
      have hi : q - t + u + 2 * ((m + 1 : Nat) : Int) - u + 1 = q - t + 2 * ((m + 1 : Nat) : Int) + 1 := by omega
      rw [hi] at hsec; rw [hsec]
      congr 1
      refine xorSum_congr (fun r _ => ?_)
      rw [shiftedCone_at_shift]; congr 2; omega
    rw [xorSum_congr hterm, xorSum_swap]
    by_cases htm : t - m = 0
    · rw [htm, show t - (m + 1) = 0 by omega]; rfl
    · have hsucc : t - m = (t - (m + 1)) + 1 := by omega
      rw [hsucc]
      dsimp only [xorSum]
      have hlast : (t - (m + 1)) + 1 - 1 - (t - (m + 1)) = 0 := by omega
      rw [hlast]
      simp only [xorSum, Bool.false_and, Bool.xor_false]
      refine xorSum_congr (fun r hr => ?_)
      congr 1
      have hhs := hockey_stick_rev (t - (m + 1) - r) m
      have heq1 : t - (m + 1) - r + m = t - 1 - r := by omega
      rw [heq1] at hhs
      rw [← hhs]
      have hlen : (t - (m + 1)) + 1 - 1 - r = t - (m + 1) - r := by omega
      rw [hlen]
      refine xorSum_congr (fun j _ => ?_)
      congr 1; omega

private theorem fullDerivInt_evol (q : Int) (t m : Nat) (x : Int → Bool) :
    derivInt (q - t + 2 * ((m + 1 : Nat) : Int)) (oddDerivInt q t m (fun y => evol y t q)) x =
      binom2 t (m + 1) := by
  have hfun : oddDerivInt q t m (fun y => evol y t q) =
      fun y => colParityKd (fun k => y (q - (t : Int) + (k : Int))) t m :=
    funext (oddDerivInt_evol_eq_colParityKd q t m)
  rw [hfun]
  dsimp only [colParityKd]
  rw [derivInt_xorSum]
  have hterm : ∀ u, u < t - m →
      derivInt (q - t + 2 * ((m + 1 : Nat) : Int))
        (fun y => binom2 (t - 1 - u) m && !(shiftedCone (fun k => y (q - (t : Int) + (k : Int))) u (2 * m + 2))) x =
      binom2 (t - 1 - u) m := by
    intro u _
    have heq_f : (fun y => binom2 (t - 1 - u) m && !(shiftedCone (fun k => y (q - (t : Int) + (k : Int))) u (2 * m + 2))) =
        fun y => binom2 (t - 1 - u) m && !(evol y u (q - t + u + 2 * ((m + 1 : Nat) : Int))) := by
      funext y; rw [shiftedCone_at_shift]; congr 3
    rw [heq_f, derivInt_and_const, derivInt_not]
    have hfl := evol_flipAt_left u (q - t + u + 2 * ((m + 1 : Nat) : Int)) x
    rw [show q - t + u + 2 * ((m + 1 : Nat) : Int) - u = q - t + 2 * ((m + 1 : Nat) : Int) by omega] at hfl
    have h1 : derivInt (q - t + 2 * ((m + 1 : Nat) : Int))
        (fun y => evol y u (q - t + u + 2 * ((m + 1 : Nat) : Int))) x = true := by
      dsimp only [derivInt]; rw [hfl]; cases evol x u (q - t + u + 2 * ((m + 1 : Nat) : Int)) <;> rfl
    rw [h1, Bool.and_true]
  rw [xorSum_congr hterm]
  by_cases htm : m < t
  · have hhs := hockey_stick_rev (t - m) m
    have heq : t - m + m = t := by omega
    rw [heq] at hhs
    exact hhs
  · rw [show t - m = 0 by omega, degree_outside (by omega)]; rfl

private def toConf {t : Nat} (u : Fin (2 ^ (2 * t + 1))) (p : Int) : Bool :=
  if h : -(t : Int) ≤ p ∧ p ≤ (t : Int) then
    wordBitFin u ⟨(p + t).toNat, by omega⟩
  else
    false

private theorem coneApex_eq_evol_toConf (t : Nat) (u : Fin (2 ^ (2 * t + 1))) :
    coneApex t u = evol (toConf u) t 0 := by
  exact coneApex_eq_evol t u (toConf u) 0 (fun j => by
    dsimp only [toConf]
    have hb : -(t : Int) ≤ 0 - (t : Int) + (j.val : Int) ∧ 0 - (t : Int) + (j.val : Int) ≤ (t : Int) := by omega
    rw [dite_eq_left hb]
    congr 1; apply Fin.ext; dsimp only; omega)

private theorem toConf_flipCoord {t : Nat} (j : Fin (2 * t + 1)) (u : Fin (2 ^ (2 * t + 1))) :
    toConf (flipCoord j u) = flipAt (toConf u) ((j.val : Int) - t) := by
  funext p
  dsimp only [toConf, flipAt]
  by_cases hbound : -(t : Int) ≤ p ∧ p ≤ (t : Int)
  · rw [dite_eq_left hbound, dite_eq_left hbound, wordBitFin_flipCoord]
    by_cases hp : p = (j.val : Int) - t
    · have hfin : (⟨(p + t).toNat, by omega⟩ : Fin (2 * t + 1)) = j := Fin.ext (by dsimp only; omega)
      rw [ite_eq_left hfin, ite_eq_left hp]
    · have hfin : (⟨(p + t).toNat, by omega⟩ : Fin (2 * t + 1)) ≠ j := by
        intro heq; apply hp; have := congrArg Fin.val heq; dsimp only at this; omega
      rw [ite_eq_right hfin, ite_eq_right hp]
  · rw [dite_eq_right hbound, dite_eq_right hbound, ite_eq_right (by omega)]

private theorem iterDeriv_oddCoords (t : Nat) : ∀ (m : Nat) (hm : m < t) (u : Fin (2 ^ (2 * t + 1))),
    iterDeriv (westernOddCoords t m hm) (coneApex t) u =
      oddDerivInt 0 t m (fun y => evol y t 0) (toConf u)
  | 0, hm, u => by
    dsimp only [westernOddCoords, iterDeriv, derivAt, oddDerivInt, derivInt]
    rw [coneApex_eq_evol_toConf, coneApex_eq_evol_toConf, toConf_flipCoord]
    have hi : ((1 : Nat) : Int) - t = 0 - (t : Int) + 1 := by omega
    rw [hi]
  | m + 1, hm, u => by
    dsimp only [westernOddCoords, iterDeriv, derivAt, oddDerivInt, derivInt]
    rw [iterDeriv_oddCoords t m (by omega), iterDeriv_oddCoords t m (by omega), toConf_flipCoord]
    have hi : ((2 * (m + 1) + 1 : Nat) : Int) - t = 0 - (t : Int) + 2 * ((m + 1 : Nat) : Int) + 1 := by omega
    rw [hi]

/-- Exact binomial mixed-derivative theorem: for every `t : Nat`, `1 ≤ k ≤ t`, and every input
`u : Fin (2 ^ (2 * t + 1))`, the `(k + 1)`-st mixed derivative of `coneApex t` along
`westernStencil t k` is identically equal to `binom2 t k` (`C(t, k) mod 2`). -/
theorem western_mixed_derivative_binom (t k : Nat) (hk : 1 ≤ k) (hkt : k ≤ t)
    (u : Fin (2 ^ (2 * t + 1))) :
    iterDeriv (westernStencil t k hk hkt) (coneApex t) u = binom2 t k := by
  dsimp only [westernStencil, iterDeriv, derivAt]
  rw [iterDeriv_oddCoords t (k - 1) (by omega), iterDeriv_oddCoords t (k - 1) (by omega), toConf_flipCoord]
  have h := fullDerivInt_evol 0 t (k - 1) (toConf u)
  rw [show k - 1 + 1 = k by omega] at h
  dsimp only [derivInt] at h
  have hi : ((2 * k : Nat) : Int) - t = 0 - (t : Int) + 2 * ((k : Nat) : Int) := by omega
  rw [hi]
  exact h

/-! ### 3. Walsh Energy, Exact Odd-Time Influences, and All-`k` Sub-Dictator Noise Decay -/

private theorem int_ofNat_mul (a b : Nat) : ((a * b : Nat) : Int) = ((a : Nat) : Int) * ((b : Nat) : Int) :=
  Int.natCast_mul a b

private theorem walshCoeff_not : ∀ (k : Nat) (g : Fin (2 ^ k) → Bool) (w : Fin (2 ^ k)),
    walshCoeff k (fun u => !(g u)) w = -(walshCoeff k g w)
  | 0, g, _ => by
    dsimp only [walshCoeff]
    have hbool : ∀ a : Bool, pm1 (!a) = -(pm1 a) := by decide
    exact hbool _
  | k + 1, g, w => by
    dsimp only [walshCoeff]
    rw [walshCoeff_not k (fun u => g (prependBit false u)) (edgeDst w),
        walshCoeff_not k (fun u => g (prependBit true u)) (edgeDst w)]
    cases headBit w <;> simp <;> omega

private theorem coneApex_walsh_head_false (t : Nat) (w : Fin (2 ^ (2 * t + 1)))
    (hw : headBit w = false) : walshCoeff (2 * t + 1) (coneApex t) w = 0 := by
  dsimp only [walshCoeff]
  rw [hw]
  have hflip : (fun u : Fin (2 ^ (2 * t)) => coneApex t (prependBit true u)) =
      fun u => !(coneApex t (prependBit false u)) := by
    funext u
    have h := coneApex_flipWest t (prependBit false u)
    rw [flipCoord_zero_prepend false u] at h; exact h
  rw [hflip, walshCoeff_not]; simp; omega

private theorem coneApex_walsh_westBasis (t : Nat) :
    walshCoeff (2 * t + 1) (coneApex t) (westBasisWord (2 * t)) =
      2 * (((countPow2 (2 * t) (fun u => !(coneApex t (prependBit false u))) : Nat) : Int) -
           ((countPow2 (2 * t) (fun u => coneApex t (prependBit false u)) : Nat) : Int)) := by
  dsimp only [westBasisWord, walshCoeff]
  rw [headBit_prepend, edgeDst_prepend]
  have hflip : (fun u : Fin (2 ^ (2 * t)) => coneApex t (prependBit true u)) =
      fun u => !(coneApex t (prependBit false u)) := by
    funext u
    have h := coneApex_flipWest t (prependBit false u)
    rw [flipCoord_zero_prepend false u] at h; exact h
  rw [hflip, walshCoeff_not, walsh_zero_eq_bias]; simp; omega

private theorem sumPow2_singleton_zero : ∀ (L : Nat) (g : Fin (2 ^ L) → Int),
    (∀ u : Fin (2 ^ L), u ≠ ⟨0, Nat.two_pow_pos L⟩ → g u = 0) →
    sumPow2 L g = g ⟨0, Nat.two_pow_pos L⟩
  | 0, g, _ => rfl
  | L + 1, g, hz => by
    dsimp only [sumPow2]
    have hzero : prependBit false (⟨0, Nat.two_pow_pos L⟩ : Fin (2 ^ L)) = ⟨0, Nat.two_pow_pos (L + 1)⟩ :=
      Fin.ext (by simp [prependBit])
    have hleft := sumPow2_singleton_zero L (fun u => g (prependBit false u)) (fun u hu => by
      apply hz (prependBit false u)
      intro heq; apply hu; rw [← hzero] at heq
      have := congrArg edgeDst heq; rwa [edgeDst_prepend, edgeDst_prepend] at this)
    have hright : sumPow2 L (fun u => g (prependBit true u)) = 0 := by
      have hfn : (fun u : Fin (2 ^ L) => g (prependBit true u)) = fun _ => 0 := by
        funext u; apply hz (prependBit true u)
        intro heq; have := congrArg headBit heq
        rw [headBit_prepend] at this
        have h0 : headBit (⟨0, Nat.two_pow_pos (L + 1)⟩ : Fin (2 ^ (L + 1))) = false := by
          dsimp only [headBit]; exact decide_eq_false (by have := Nat.two_pow_pos L; omega)
        rw [h0] at this; nomatch this
      rw [hfn, sumPow2_const, Int.mul_zero]
    rw [hleft, hright, Int.add_zero, hzero]

/-- Exact Parseval identity for `coneApex t`: all low-degree (`|w| ≤ 1`) Walsh energy is concentrated
in the single leftmost-bit frequency `westBasisWord (2 * t)`. -/
theorem highDegreeEnergy_add_westBasis_sq (t : Nat) :
    highDegreeEnergy (2 * t + 1) (coneApex t) +
      walshCoeff (2 * t + 1) (coneApex t) (westBasisWord (2 * t)) *
      walshCoeff (2 * t + 1) (coneApex t) (westBasisWord (2 * t)) =
    ((4 ^ (2 * t + 1) : Nat) : Int) := by
  let L := 2 * t + 1
  let f := coneApex t
  have hsplit : ((4 ^ L : Nat) : Int) = highDegreeEnergy L f +
      sumPow2 L (fun w => if 2 ≤ hammingWeight L w then 0 else walshCoeff L f w * walshCoeff L f w) := by
    rw [← parseval_walsh L f]
    dsimp only [highDegreeEnergy]
    rw [← sumPow2_add]
    congr 1; funext w
    by_cases h : 2 ≤ hammingWeight L w
    · rw [ite_eq_left h, ite_eq_left h, Int.add_zero]
    · rw [ite_eq_right h, ite_eq_right h, Int.zero_add]
  have hlow : sumPow2 L (fun w => if 2 ≤ hammingWeight L w then 0 else walshCoeff L f w * walshCoeff L f w) =
      walshCoeff L f (westBasisWord (2 * t)) * walshCoeff L f (westBasisWord (2 * t)) := by
    dsimp only [L, sumPow2]
    have hleft : sumPow2 (2 * t) (fun u =>
        if 2 ≤ hammingWeight (2 * t + 1) (prependBit false u) then 0
        else walshCoeff (2 * t + 1) f (prependBit false u) * walshCoeff (2 * t + 1) f (prependBit false u)) = 0 := by
      have heq : (fun u : Fin (2 ^ (2 * t)) =>
          if 2 ≤ hammingWeight (2 * t + 1) (prependBit false u) then 0
          else walshCoeff (2 * t + 1) f (prependBit false u) * walshCoeff (2 * t + 1) f (prependBit false u)) = fun _ => 0 := by
        funext u; rw [coneApex_walsh_head_false t _ (headBit_prepend false u)]; simp
      rw [heq, sumPow2_const, Int.mul_zero]
    rw [hleft, Int.zero_add]
    have hright := sumPow2_singleton_zero (2 * t)
      (fun u => if 2 ≤ hammingWeight (2 * t + 1) (prependBit true u) then 0
        else walshCoeff (2 * t + 1) f (prependBit true u) * walshCoeff (2 * t + 1) f (prependBit true u))
      (fun u hu => by
        have hnz : hammingWeight (2 * t) u ≠ 0 := fun hz => hu ((hammingWeight_eq_zero_iff (2 * t) u).mp hz)
        have hge2 : 2 ≤ hammingWeight (2 * t + 1) (prependBit true u) := by
          dsimp only [hammingWeight]; rw [headBit_prepend, edgeDst_prepend]; simp; omega
        rw [ite_eq_left hge2])
    rw [hright]
    have hhw1 : hammingWeight (2 * t + 1) (westBasisWord (2 * t)) = 1 := by
      dsimp only [westBasisWord, hammingWeight]; rw [headBit_prepend, edgeDst_prepend]
      simp [(hammingWeight_eq_zero_iff (2 * t) _).mpr rfl]
    change (if 2 ≤ hammingWeight (2 * t + 1) (westBasisWord (2 * t)) then 0
      else walshCoeff (2 * t + 1) f (westBasisWord (2 * t)) * walshCoeff (2 * t + 1) f (westBasisWord (2 * t))) = _
    rw [hhw1]; simp
  rw [hlow] at hsplit
  dsimp only [L, f] at hsplit
  omega

private theorem hammingWeight_pos_of_wordBitFin : ∀ {L : Nat} (w : Fin (2 ^ L)) (j : Fin L),
    wordBitFin w j = true → 1 ≤ hammingWeight L w
  | 0, _, j, _ => nomatch j
  | L + 1, w, ⟨0, _⟩, h => by
    dsimp only [wordBitFin] at h; dsimp only [hammingWeight]; rw [h]; simp
  | L + 1, w, ⟨j + 1, hj⟩, h => by
    dsimp only [wordBitFin] at h; dsimp only [hammingWeight]
    have ih := hammingWeight_pos_of_wordBitFin (edgeDst w) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ h
    cases headBit w <;> simp <;> omega

/-- Every non-leftmost coordinate influence `j ≥ 1` of `coneApex t` is directly bounded above by
its high-degree (`|w| ≥ 2`) Walsh energy (since `walshCoeff = 0` whenever bit `0` is `0`). -/
theorem highDegreeEnergy_ge_coordInfluence (t : Nat) (j : Fin (2 * t + 1)) (hj : 1 ≤ j.val) :
    ((2 ^ (2 * t + 1) : Nat) : Int) * ((coordInfluence (2 * t + 1) (coneApex t) j : Nat) : Int) ≤
      highDegreeEnergy (2 * t + 1) (coneApex t) := by
  rw [← single_coord_fourier_inf (2 * t + 1) (coneApex t) j]
  dsimp only [highDegreeEnergy]
  refine sumPow2_le (2 * t + 1) (fun w => ?_)
  by_cases hbit : wordBitFin w j = true
  · rw [ite_eq_left hbit]
    cases h0 : headBit w
    · rw [coneApex_walsh_head_false t w h0]; simp
    · have hjlt := j.isLt
      let k := j.val - 1
      have hklt : k < 2 * t := by dsimp only [k]; omega
      have hjeq : j = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp only [k]; omega)
      rw [hjeq] at hbit
      dsimp only [wordBitFin] at hbit
      have hpos := hammingWeight_pos_of_wordBitFin (edgeDst w) ⟨k, hklt⟩ hbit
      have hge2 : 2 ≤ hammingWeight (2 * t + 1) w := by
        dsimp only [hammingWeight]; rw [h0]; simp; omega
      rw [ite_eq_left hge2]; exact Int.le_refl _
  · rw [ite_eq_right hbit]
    by_cases h2 : 2 ≤ hammingWeight (2 * t + 1) w
    · rw [ite_eq_left h2]; exact sq_nonneg _
    · rw [ite_eq_right h2]; exact Int.le_refl 0

private def shiftDownStencil (L : Nat) : (S : List (Fin (L + 1))) → (∀ j ∈ S, 1 ≤ j.val) → List (Fin L)
  | [], _ => []
  | j :: js, h =>
    ⟨j.val - 1, by have := h j List.mem_cons_self; have := j.isLt; omega⟩ ::
      shiftDownStencil L js (fun i hi => h i (List.mem_cons_of_mem j hi))

private theorem shiftDownStencil_length (L : Nat) : ∀ (S : List (Fin (L + 1))) (h : ∀ j ∈ S, 1 ≤ j.val),
    (shiftDownStencil L S h).length = S.length
  | [], _ => rfl
  | _ :: js, h => by dsimp only [shiftDownStencil, List.length]; rw [shiftDownStencil_length]

private theorem iterDeriv_prepend_false (L : Nat) (f : Fin (2 ^ (L + 1)) → Bool) :
    ∀ (S : List (Fin (L + 1))) (h : ∀ j ∈ S, 1 ≤ j.val) (u : Fin (2 ^ L)),
    iterDeriv (shiftDownStencil L S h) (fun v => f (prependBit false v)) u =
      iterDeriv S f (prependBit false u)
  | [], _, _ => rfl
  | j :: js, h, u => by
    dsimp only [shiftDownStencil, iterDeriv, derivAt]
    have hge := h j List.mem_cons_self
    have hjlt := j.isLt
    have hj_eq : j = ⟨(j.val - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hfl : flipCoord j (prependBit false u) =
        prependBit false (flipCoord ⟨j.val - 1, by omega⟩ u) := by
      conv => lhs; rw [hj_eq]
      exact flipCoord_succ_prepend (j.val - 1) (by omega) false u
    rw [iterDeriv_prepend_false L f js _ _, iterDeriv_prepend_false L f js _ _, hfl]

private theorem westernOddCoords_spec (t : Nat) : ∀ (m : Nat) (hm : m < t),
    (westernOddCoords t m hm).length = m + 1 ∧
    (∀ j ∈ westernOddCoords t m hm, 1 ≤ j.val) ∧
    (∀ (r : Nat) (hr : r ≤ m), (⟨2 * r + 1, by omega⟩ : Fin (2 * t + 1)) ∈ westernOddCoords t m hm)
  | 0, hm => by
    refine ⟨rfl, fun j hj => ?_, fun r hr => ?_⟩
    · rcases List.mem_singleton.mp hj with rfl; dsimp only; omega
    · have : r = 0 := by omega
      subst this; exact List.mem_cons_self
  | m + 1, hm => by
    obtain ⟨hlen, hge, hmem⟩ := westernOddCoords_spec t m (by omega)
    refine ⟨by simp [westernOddCoords, hlen], fun j hj => ?_, fun r hr => ?_⟩
    · rcases List.mem_cons.mp hj with rfl | h'
      · dsimp only; omega
      · exact hge j h'
    · by_cases heq : r = m + 1
      · subst heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hmem r (by omega))

private theorem westernStencil_spec (t k : Nat) (hk : 1 ≤ k) (hkt : k ≤ t) :
    (westernStencil t k hk hkt).length = k + 1 ∧
    (∀ j ∈ westernStencil t k hk hkt, 1 ≤ j.val) ∧
    (⟨2 * k, by omega⟩ : Fin (2 * t + 1)) ∈ westernStencil t k hk hkt ∧
    (∀ (r : Nat) (hr : r < k), (⟨2 * r + 1, by omega⟩ : Fin (2 * t + 1)) ∈ westernStencil t k hk hkt) := by
  obtain ⟨hlen, hge, hmem⟩ := westernOddCoords_spec t (k - 1) (by omega)
  refine ⟨by simp [westernStencil, hlen]; omega, fun j hj => ?_, List.mem_cons_self, fun r hr => ?_⟩
  · rcases List.mem_cons.mp hj with rfl | h'
    · dsimp only; omega
    · exact hge j h'
  · exact List.mem_cons_of_mem _ (hmem r (by omega))

private theorem abs_sub_sq_le (A B D : Int) (hA : D ≤ A) (hB : D ≤ B) :
    (A - B) * (A - B) ≤ (A + B - 2 * D) * (A + B - 2 * D) := by
  have h1 : 0 ≤ (A + B - 2 * D) - (A - B) := by omega
  have h2 : 0 ≤ (A + B - 2 * D) + (A - B) := by omega
  have hprod := Int.mul_nonneg h1 h2
  have hexp : ((A + B - 2 * D) - (A - B)) * ((A + B - 2 * D) + (A - B)) =
      (A + B - 2 * D) * (A + B - 2 * D) - (A - B) * (A - B) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (A - B) (A + B - 2 * D)]; omega
  omega

/-- Universal odd-binomial western influence and constant-fraction Walsh energy theorem:
whenever `1 ≤ k ≤ t` and `binom2 t k = true`:
1. Every coordinate `j ∈ westernStencil t k` has influence `≥ 2 ^ (2 * t + 1 - k)` (`Inf_j ≥ 2 ^ (-k)`).
2. The sole low-degree Walsh coefficient satisfies `|W(e_0)| ≤ 2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - k)`.
3. The high-degree Walsh energy satisfies `((2 ^ (k + 1) - 1) * 4 ^ (2 * t + 1 - k) : Int) ≤ highDegreeEnergy (2 * t + 1) (coneApex t)`. -/
theorem odd_binomial_influence_and_spectral_bounds (t k : Nat) (hk : 1 ≤ k) (hkt : k ≤ t)
    (hodd : binom2 t k = true) :
    (∀ j ∈ westernStencil t k hk hkt, 2 ^ (2 * t + 1 - k) ≤ coordInfluence (2 * t + 1) (coneApex t) j) ∧
    (walshCoeff (2 * t + 1) (coneApex t) (westBasisWord (2 * t)) *
     walshCoeff (2 * t + 1) (coneApex t) (westBasisWord (2 * t)) ≤
     (((2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - k) : Nat) : Int)) *
     (((2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - k) : Nat) : Int))) ∧
    (((2 ^ (k + 1) - 1) * 4 ^ (2 * t + 1 - k) : Nat) : Int) ≤
      highDegreeEnergy (2 * t + 1) (coneApex t) := by
  let S := westernStencil t k hk hkt
  obtain ⟨hSlen, hSge, _, _⟩ := westernStencil_spec t k hk hkt
  have hStrue : ∀ u : Fin (2 ^ (2 * t + 1)), iterDeriv S (coneApex t) u = true := fun u => by
    rw [western_mixed_derivative_binom t k hk hkt u, hodd]
  have hinf : ∀ j ∈ S, 2 ^ (2 * t + 1 - k) ≤ coordInfluence (2 * t + 1) (coneApex t) j := by
    intro j hj
    obtain ⟨rest, hrest_len, hrest_eq⟩ := mem_erase_deriv S j hj
    have hcnt : 2 ^ (2 * t + 1) ≤ 2 ^ rest.length * coordInfluence (2 * t + 1) (coneApex t) j := by
      rw [coordInfluence_eq_countPow2_derivAt]
      have h1 : countPow2 (2 * t + 1) (iterDeriv rest (derivAt j (coneApex t))) = 2 ^ (2 * t + 1) := by
        rw [countPow2_congr (q := fun _ => true) (fun u => by rw [← hrest_eq, hStrue u]), countPow2_true]
      rw [← h1]; exact countPow2_iterDeriv_le rest (derivAt j (coneApex t))
    have hrl : rest.length = k := by dsimp only [S] at hrest_len; omega
    rw [hrl] at hcnt
    have hsplit : 2 ^ (2 * t + 1) = 2 ^ k * 2 ^ (2 * t + 1 - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit] at hcnt
    exact Nat.le_of_mul_le_mul_left hcnt (Nat.two_pow_pos k)
  let f0 : Fin (2 ^ (2 * t)) → Bool := fun u => coneApex t (prependBit false u)
  let S0 : List (Fin (2 * t)) := shiftDownStencil (2 * t) S hSge
  have hS0len : S0.length = k + 1 := by rw [shiftDownStencil_length, hSlen]
  have hS0true : ∀ u : Fin (2 ^ (2 * t)), iterDeriv S0 f0 u = true := fun u => by
    dsimp only [S0, f0]; rw [iterDeriv_prepend_false, hStrue]
  have hf0_both : 2 ^ (2 * t - k - 1) ≤ countPow2 (2 * t) f0 ∧
      2 ^ (2 * t - k - 1) ≤ countPow2 (2 * t) (fun u => !(f0 u)) := by
    have hcons : ∃ j0 rest0, S0 = j0 :: rest0 := by
      cases h : S0 with
      | nil => rw [h] at hS0len; simp at hS0len
      | cons a bs => exact ⟨a, bs, rfl⟩
    rcases hcons with ⟨j0, rest0, hS0eq⟩
    have hrest0_len : rest0.length = k := by rw [hS0eq] at hS0len; simp at hS0len; omega
    have hderiv_ge : 2 ^ (2 * t) ≤ 2 ^ k * countPow2 (2 * t) (derivAt j0 f0) := by
      have h1 : countPow2 (2 * t) (iterDeriv rest0 (derivAt j0 f0)) = 2 ^ (2 * t) := by
        rw [countPow2_congr (q := fun _ => true) (fun u => by
          rw [iterDeriv_derivAt_comm]
          have := hS0true u; rw [hS0eq] at this; exact this), countPow2_true]
      rw [← h1, ← hrest0_len]; exact countPow2_iterDeriv_le rest0 (derivAt j0 f0)
    have hpow_split : 2 ^ (2 * t) = 2 ^ (k + 1) * 2 ^ (2 * t - k - 1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpos : 2 ^ (2 * t - k - 1) ≤ countPow2 (2 * t) f0 := by
      have h1 := countPow2_derivAt_le j0 f0
      have h2 : 2 ^ (k + 1) * 2 ^ (2 * t - k - 1) ≤ 2 ^ (k + 1) * countPow2 (2 * t) f0 := by
        rw [← hpow_split, Nat.pow_succ, Nat.mul_assoc]
        exact Nat.le_trans hderiv_ge (Nat.mul_le_mul_left (2 ^ k) h1)
      exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos (k + 1))
    have hneg : 2 ^ (2 * t - k - 1) ≤ countPow2 (2 * t) (fun u => !(f0 u)) := by
      have h1 := countPow2_derivAt_le j0 (fun u => !(f0 u))
      have heq : countPow2 (2 * t) (derivAt j0 (fun u => !(f0 u))) = countPow2 (2 * t) (derivAt j0 f0) :=
        countPow2_congr (fun u => derivAt_not j0 f0 u)
      rw [heq] at h1
      have h2 : 2 ^ (k + 1) * 2 ^ (2 * t - k - 1) ≤ 2 ^ (k + 1) * countPow2 (2 * t) (fun u => !(f0 u)) := by
        rw [← hpow_split, Nat.pow_succ, Nat.mul_assoc]
        exact Nat.le_trans hderiv_ge (Nat.mul_le_mul_left (2 ^ k) h1)
      exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos (k + 1))
    exact ⟨hpos, hneg⟩
  have hsq_bound : walshCoeff (2 * t + 1) (coneApex t) (westBasisWord (2 * t)) *
      walshCoeff (2 * t + 1) (coneApex t) (westBasisWord (2 * t)) ≤
      (((2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - k) : Nat) : Int)) *
      (((2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - k) : Nat) : Int)) := by
    rw [coneApex_walsh_westBasis t]
    let A : Int := ((countPow2 (2 * t) (fun u => !(f0 u)) : Nat) : Int)
    let B : Int := ((countPow2 (2 * t) f0 : Nat) : Int)
    let D : Int := ((2 ^ (2 * t - k - 1) : Nat) : Int)
    have hAB : A + B = ((2 ^ (2 * t) : Nat) : Int) := by
      dsimp only [A, B]
      have hc := countPow2_compl (2 * t) f0
      omega
    have hle := abs_sub_sq_le A B D (Int.ofNat_le.mpr hf0_both.2) (Int.ofNat_le.mpr hf0_both.1)
    have hmul4 : (2 * (A - B)) * (2 * (A - B)) ≤ (2 * (A + B - 2 * D)) * (2 * (A + B - 2 * D)) := by
      have h1 : (2 * (A - B)) * (2 * (A - B)) = 4 * ((A - B) * (A - B)) := by
        rw [Int.mul_assoc 2 (A - B), Int.mul_left_comm (A - B) 2 (A - B), ← Int.mul_assoc]; omega
      have h2 : (2 * (A + B - 2 * D)) * (2 * (A + B - 2 * D)) = 4 * ((A + B - 2 * D) * (A + B - 2 * D)) := by
        rw [Int.mul_assoc 2 (A + B - 2 * D), Int.mul_left_comm (A + B - 2 * D) 2 _, ← Int.mul_assoc]; omega
      rw [h1, h2]; exact Int.mul_le_mul_of_nonneg_left hle (by omega)
    have hrhs_eq : 2 * (A + B - 2 * D) = (((2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - k) : Nat) : Int)) := by
      rw [hAB]; dsimp only [D]
      have hp1 : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ]; omega
      have hp2 : 2 ^ (2 * t + 1 - k) = 4 * 2 ^ (2 * t - k - 1) := by
        have : 2 * t + 1 - k = (2 * t - k - 1) + 2 := by omega
        rw [this, Nat.pow_add]; omega
      have hp_le : 2 ^ (2 * t + 1 - k) ≤ 2 ^ (2 * t + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [hrhs_eq] at hmul4
    exact hmul4
  have hhd : (((2 ^ (k + 1) - 1) * 4 ^ (2 * t + 1 - k) : Nat) : Int) ≤
      highDegreeEnergy (2 * t + 1) (coneApex t) := by
    have hpart := highDegreeEnergy_add_westBasis_sq t
    have hid : ((4 ^ (2 * t + 1) : Nat) : Int) -
        (((2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - k) : Nat) : Int)) *
        (((2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - k) : Nat) : Int)) =
        (((2 ^ (k + 1) - 1) * 4 ^ (2 * t + 1 - k) : Nat) : Int) := by
      let P : Nat := 2 ^ (2 * t + 1 - k)
      let Q : Nat := 2 ^ k
      have hPQ : 2 ^ (2 * t + 1) = Q * P := by
        dsimp only [P, Q]; rw [← Nat.pow_add]; congr 1; omega
      have hQ1 : 1 ≤ Q := Nat.two_pow_pos k
      have hdiff : 2 ^ (2 * t + 1) - P = (Q - 1) * P := by
        rw [hPQ, Nat.sub_mul, Nat.one_mul]
      have h4full : 4 ^ (2 * t + 1) = Q * Q * (P * P) := by
        rw [four_pow_eq_mul_self (2 * t + 1), hPQ]
        rw [Nat.mul_assoc Q P (Q * P), Nat.mul_left_comm P Q P, ← Nat.mul_assoc]
      have h4P : 4 ^ (2 * t + 1 - k) = P * P := four_pow_eq_mul_self (2 * t + 1 - k)
      have h2k1 : 2 ^ (k + 1) - 1 = 2 * Q - 1 := by dsimp only [Q]; rw [Nat.pow_succ]; omega
      have hnat_id : (Q - 1) * P * ((Q - 1) * P) + (2 * Q - 1) * (P * P) = Q * Q * (P * P) := by
        have hL : (Q - 1) * P * ((Q - 1) * P) = (Q - 1) * (Q - 1) * (P * P) := by
          rw [Nat.mul_assoc (Q - 1) P ((Q - 1) * P), Nat.mul_left_comm P (Q - 1) P, ← Nat.mul_assoc]
        rw [hL, ← Nat.add_mul]
        congr 1
        have hq : Q = (Q - 1) + 1 := by omega
        conv => rhs; rw [hq]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      change ((4 ^ (2 * t + 1) : Nat) : Int) - ((2 ^ (2 * t + 1) - P : Nat) : Int) * ((2 ^ (2 * t + 1) - P : Nat) : Int) =
             (((2 ^ (k + 1) - 1) * 4 ^ (2 * t + 1 - k) : Nat) : Int)
      rw [h4full, hdiff, h2k1, h4P, ← int_ofNat_mul]
      omega
    omega
  exact ⟨hinf, hsq_bound, hhd⟩

/-- Exact all-odd-`t` western influences and `3/4` high-degree Walsh energy:
for every odd `t = 2 * r + 1`:
1. `coordInfluence (2 * t + 1) (coneApex t) ⟨1, _⟩ = 2 ^ (2 * t)` (`Inf_1 = 1/2` exact).
2. `coordInfluence (2 * t + 1) (coneApex t) ⟨2, _⟩ = 2 ^ (2 * t)` (`Inf_2 = 1/2` exact).
3. `3 * 4 ^ (2 * t) ≤ highDegreeEnergy (2 * t + 1) (coneApex t)`.
4. `totalInfluence (2 * t + 1) (coneApex t) ≥ 2 * 2 ^ (2 * t + 1)`. -/
theorem odd_time_exact_western_influences (r : Nat) :
    let t := 2 * r + 1
    coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩ = 2 ^ (2 * t) ∧
    coordInfluence (2 * t + 1) (coneApex t) ⟨2, by omega⟩ = 2 ^ (2 * t) ∧
    ((3 * 4 ^ (2 * t) : Nat) : Int) ≤ highDegreeEnergy (2 * t + 1) (coneApex t) ∧
    2 * 2 ^ (2 * t + 1) ≤ totalInfluence (2 * t + 1) (coneApex t) := by
  intro t
  have hodd : binom2 t 1 = true := by
    rw [subset_bits]
    intro j hj
    cases j with
    | zero =>
      exact Nat.mod_two_eq_one_iff_testBit_zero.mp (by dsimp only [t]; omega)
    | succ j =>
      simp [Nat.testBit_succ] at hj
  have hderiv12 : ∀ u : Fin (2 ^ (2 * t + 1)),
      derivAt ⟨2, by omega⟩ (derivAt ⟨1, by omega⟩ (coneApex t)) u = true := fun u => by
    have h := western_mixed_derivative_binom t 1 (by omega) (by dsimp only [t]; omega) u
    rw [hodd] at h; exact h
  have hexact1 : coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩ = 2 ^ (2 * t) := by
    rw [coordInfluence_eq_countPow2_derivAt]
    have hneg : ∀ u, derivAt ⟨1, by omega⟩ (coneApex t) (flipCoord ⟨2, by omega⟩ u) =
        !(derivAt ⟨1, by omega⟩ (coneApex t) u) := fun u => by
      have h : xor (derivAt ⟨1, by omega⟩ (coneApex t) (flipCoord ⟨2, by omega⟩ u))
                   (derivAt ⟨1, by omega⟩ (coneApex t) u) = true := hderiv12 u
      cases h1 : derivAt ⟨1, by omega⟩ (coneApex t) (flipCoord ⟨2, by omega⟩ u) <;>
        cases h2 : derivAt ⟨1, by omega⟩ (coneApex t) u <;> simp_all
    have hcompl := countPow2_compl (2 * t + 1) (derivAt ⟨1, by omega⟩ (coneApex t))
    have hbij := countPow2_flipCoord ⟨2, by omega⟩ (derivAt ⟨1, by omega⟩ (coneApex t))
    rw [countPow2_congr hneg] at hbij
    have h2 : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ]; omega
    omega
  have hexact2 : coordInfluence (2 * t + 1) (coneApex t) ⟨2, by omega⟩ = 2 ^ (2 * t) := by
    rw [coordInfluence_eq_countPow2_derivAt]
    have hneg : ∀ u, derivAt ⟨2, by omega⟩ (coneApex t) (flipCoord ⟨1, by omega⟩ u) =
        !(derivAt ⟨2, by omega⟩ (coneApex t) u) := fun u => by
      have h : xor (derivAt ⟨2, by omega⟩ (coneApex t) (flipCoord ⟨1, by omega⟩ u))
                   (derivAt ⟨2, by omega⟩ (coneApex t) u) = true := by
        have := hderiv12 u; rwa [derivAt_comm] at this
      cases h1 : derivAt ⟨2, by omega⟩ (coneApex t) (flipCoord ⟨1, by omega⟩ u) <;>
        cases h2 : derivAt ⟨2, by omega⟩ (coneApex t) u <;> simp_all
    have hcompl := countPow2_compl (2 * t + 1) (derivAt ⟨2, by omega⟩ (coneApex t))
    have hbij := countPow2_flipCoord ⟨1, by omega⟩ (derivAt ⟨2, by omega⟩ (coneApex t))
    rw [countPow2_congr hneg] at hbij
    have h2 : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by rw [Nat.pow_succ]; omega
    omega
  have hspec := (odd_binomial_influence_and_spectral_bounds t 1 (by omega) (by dsimp only [t]; omega) hodd).2.2
  have hhd3 : ((3 * 4 ^ (2 * t) : Nat) : Int) ≤ highDegreeEnergy (2 * t + 1) (coneApex t) := by
    rwa [show 2 ^ (1 + 1) - 1 = 3 by decide, show 2 * t + 1 - 1 = 2 * t by omega] at hspec
  have htot : 2 * 2 ^ (2 * t + 1) ≤ totalInfluence (2 * t + 1) (coneApex t) := by
    have hwest : coordInfluence (2 * t + 1) (coneApex t) ⟨0, by omega⟩ = 2 ^ (2 * t + 1) := by
      rw [coordInfluence_eq_countPow2_derivAt]
      rw [countPow2_congr (q := fun _ => true) (fun u => by
        dsimp only [derivAt]; rw [coneApex_flipWest]; cases coneApex t u <;> rfl), countPow2_true]
    have h3sum : coordInfluence (2 * t + 1) (coneApex t) ⟨0, by omega⟩ +
        coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩ +
        coordInfluence (2 * t + 1) (coneApex t) ⟨2, by omega⟩ ≤
        totalInfluence (2 * t + 1) (coneApex t) := by
      have hpeel3 : ∀ (M : Nat) (g : Fin (M + 3) → Nat),
          g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ ≤ sumCoordsNat (M + 3) g := by
        intro M g
        change g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + g ⟨2, by omega⟩ ≤
          g ⟨0, by omega⟩ + (g ⟨1, by omega⟩ + (g ⟨2, by omega⟩ + sumCoordsNat M _))
        omega
      exact hpeel3 (2 * (2 * r)) (coordInfluence (2 * t + 1) (coneApex t))
    rw [hwest, hexact1, hexact2] at h3sum
    have hp : 2 ^ (2 * t + 1) = 2 ^ (2 * t) + 2 ^ (2 * t) := by rw [Nat.pow_succ]; omega
    omega
  exact ⟨hexact1, hexact2, hhd3, htot⟩

/-- All-`k` sub-dictator noise stability decay: whenever `1 ≤ k ≤ t`, `binom2 t k = true`, and
`0 ≤ b ≤ a`, `noiseCorrSum` decays strictly below a dictator by the `k`-dependent factor
`(a + b) * 4 ^ k - 2 * b * (2 ^ (k + 1) - 1)`. Setting `k = t` covers every `t ≥ 1`; small `k`
(such as `k = 1` for odd `t` or `k = 2` for `t % 4 ∈ {2, 3}`) give `t`-independent factors. -/
theorem uniform_sub_dictator_noise_decay (t k : Nat) (hk : 1 ≤ k) (hkt : k ≤ t)
    (hodd : binom2 t k = true) (a b : Int) (hb0 : 0 ≤ b) (hba : b ≤ a) :
    ((2 ^ (2 * t + 1) : Nat) : Int) * noiseCorrSum (2 * t + 1) a b (coneApex t) ≤
      (a - b) * powInt (a + b) (2 * t - 1) *
        ((a + b) * ((4 ^ k : Nat) : Int) - 2 * b * (((2 ^ (k + 1) - 1 : Nat) : Int))) *
        ((4 ^ (2 * t + 1 - k) : Nat) : Int) := by
  have hpow_nn : ∀ (x : Int) (n : Nat), 0 ≤ x → 0 ≤ powInt x n := by
    intro x n hx; induction n with
    | zero => dsimp only [powInt]; omega
    | succ d ih => exact Int.mul_nonneg hx ih
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hdec : ((2 ^ (2 * (m + 1) + 1) : Nat) : Int) * noiseCorrSum (2 * (m + 1) + 1) a b (coneApex (m + 1)) ≤
      (a - b) * powInt (a + b) (2 * (m + 1)) * ((4 ^ (2 * (m + 1) + 1) : Nat) : Int) -
      2 * b * (a - b) * powInt (a + b) (2 * (m + 1) - 1) * highDegreeEnergy (2 * (m + 1) + 1) (coneApex (m + 1)) :=
    (high_degree_spectral_weight_and_strict_noise_decay m).2 a b hb0 hba
  have hhd := (odd_binomial_influence_and_spectral_bounds (m + 1) k hk hkt hodd).2.2
  have hcoef_nn : 0 ≤ 2 * b * (a - b) * powInt (a + b) (2 * (m + 1) - 1) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (hpow_nn (a + b) _ (by omega))
  have hmul := Int.mul_le_mul_of_nonneg_left hhd hcoef_nn
  have hstep : powInt (a + b) (2 * (m + 1)) = (a + b) * powInt (a + b) (2 * (m + 1) - 1) := by
    have : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
    rw [this]; rfl
  have h4step : ((4 ^ (2 * (m + 1) + 1) : Nat) : Int) =
      ((4 ^ k : Nat) : Int) * ((4 ^ (2 * (m + 1) + 1 - k) : Nat) : Int) := by
    rw [← int_ofNat_mul, ← Nat.pow_add]; congr 2; omega
  rw [int_ofNat_mul] at hmul
  rw [hstep, h4step] at hdec
  let P : Int := powInt (a + b) (2 * (m + 1) - 1)
  let F : Int := ((4 ^ (2 * (m + 1) + 1 - k) : Nat) : Int)
  let Q4 : Int := ((4 ^ k : Nat) : Int)
  let Ck : Int := ((2 ^ (k + 1) - 1 : Nat) : Int)
  have halg : (a - b) * ((a + b) * P) * (Q4 * F) - 2 * b * (a - b) * P * (Ck * F) =
      (a - b) * P * ((a + b) * Q4 - 2 * b * Ck) * F := by grind
  dsimp only [P, F, Q4, Ck] at halg
  omega

/-! ### 4. Two-Step Western Influence and High-Degree Energy Lower Bound (All `t ≥ 1`) -/

private theorem countPow2_spatialStepWord : ∀ (L : Nat) (p : Fin (2 ^ L) → Bool),
    countPow2 (L + 2) (fun u => p (spatialStepWord L u)) = 4 * countPow2 L p
  | 0, p => by
    have hchk : ∀ b : Bool, countPow2 2 (fun _ : Fin (2 ^ 2) => b) = 4 * (if b then 1 else 0) := by decide
    have hfun : (fun u : Fin (2 ^ 2) => p (spatialStepWord 0 u)) = fun _ => p ⟨0, by decide⟩ :=
      funext fun _ => rfl
    rw [hfun]; exact hchk (p ⟨0, by decide⟩)
  | L + 1, p => by
    have hsplit : ∀ (u : Fin (2 ^ (L + 2))),
        p (spatialStepWord (L + 1) (prependBit false u)) =
          p (prependBit (rule false (headBit u) (headBit (edgeDst u))) (spatialStepWord L u)) ∧
        p (spatialStepWord (L + 1) (prependBit true u)) =
          p (prependBit (rule true (headBit u) (headBit (edgeDst u))) (spatialStepWord L u)) := by
      intro u; constructor <;> (dsimp only [spatialStepWord]; rw [headBit_prepend, edgeDst_prepend])
    have hpair_add : ∀ (M : Nat) (q0 q1 : Fin (2 ^ M) → Bool) (c : Fin (2 ^ M) → Bool),
        countPow2 M (fun u => if c u then q1 u else q0 u) +
        countPow2 M (fun u => if c u then q0 u else q1 u) =
        countPow2 M q0 + countPow2 M q1 := by
      intro M; induction M with
      | zero =>
        intro q0 q1 c; dsimp only [countPow2]
        have hbool : ∀ a b d : Bool,
            (if (if d = true then b else a) = true then 1 else 0) +
            (if (if d = true then a else b) = true then 1 else 0) =
            (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
          intro a b d; cases a <;> cases b <;> cases d <;> decide
        exact hbool (q0 ⟨0, by decide⟩) (q1 ⟨0, by decide⟩) (c ⟨0, by decide⟩)
      | succ d ih =>
        intro q0 q1 c; dsimp only [countPow2]
        have h0 := ih (fun u => q0 (prependBit false u)) (fun u => q1 (prependBit false u)) (fun u => c (prependBit false u))
        have h1 := ih (fun u => q0 (prependBit true u)) (fun u => q1 (prependBit true u)) (fun u => c (prependBit true u))
        omega
    change countPow2 (L + 2) (fun u => p (spatialStepWord (L + 1) (prependBit false u))) +
           countPow2 (L + 2) (fun u => p (spatialStepWord (L + 1) (prependBit true u))) =
           4 * (countPow2 L (fun z => p (prependBit false z)) + countPow2 L (fun z => p (prependBit true z)))
    have hl : (fun u : Fin (2 ^ (L + 2)) => p (spatialStepWord (L + 1) (prependBit false u))) =
        fun u => if (headBit u || headBit (edgeDst u)) then
          p (prependBit true (spatialStepWord L u)) else p (prependBit false (spatialStepWord L u)) := by
      funext u; rw [(hsplit u).1]; dsimp only [rule]
      cases (headBit u || headBit (edgeDst u)) <;> rfl
    have hr : (fun u : Fin (2 ^ (L + 2)) => p (spatialStepWord (L + 1) (prependBit true u))) =
        fun u => if (headBit u || headBit (edgeDst u)) then
          p (prependBit false (spatialStepWord L u)) else p (prependBit true (spatialStepWord L u)) := by
      funext u; rw [(hsplit u).2]; dsimp only [rule]
      cases (headBit u || headBit (edgeDst u)) <;> rfl
    rw [hl, hr, hpair_add (L + 2) (fun u => p (prependBit false (spatialStepWord L u)))
      (fun u => p (prependBit true (spatialStepWord L u))) (fun u => headBit u || headBit (edgeDst u))]
    rw [countPow2_spatialStepWord L (fun z => p (prependBit false z)),
        countPow2_spatialStepWord L (fun z => p (prependBit true z))]
    omega

private theorem countPow2_or_bits_3_4 : ∀ (M : Nat),
    countPow2 (M + 5) (fun u => wordBitFin u ⟨3, by omega⟩ || wordBitFin u ⟨4, by omega⟩) = 3 * 2 ^ (M + 3) := by
  intro M
  have hbase : ∀ (K : Nat), countPow2 (K + 2) (fun u => wordBitFin u ⟨0, by omega⟩ || wordBitFin u ⟨1, by omega⟩) =
      3 * 2 ^ K := by
    intro K
    change countPow2 (K + 1) (fun u => wordBitFin (prependBit false u) ⟨0, by omega⟩ ||
        wordBitFin (prependBit false u) ⟨1, by omega⟩) +
      countPow2 (K + 1) (fun u => wordBitFin (prependBit true u) ⟨0, by omega⟩ ||
        wordBitFin (prependBit true u) ⟨1, by omega⟩) = 3 * 2 ^ K
    have h0 : (fun u : Fin (2 ^ (K + 1)) => wordBitFin (prependBit false u) ⟨0, by omega⟩ ||
        wordBitFin (prependBit false u) ⟨1, by omega⟩) = fun u => headBit u := by
      funext u; dsimp only [wordBitFin]; rw [headBit_prepend, edgeDst_prepend]; rfl
    have h1 : (fun u : Fin (2 ^ (K + 1)) => wordBitFin (prependBit true u) ⟨0, by omega⟩ ||
        wordBitFin (prependBit true u) ⟨1, by omega⟩) = fun _ => true := by
      funext u; dsimp only [wordBitFin]; rw [headBit_prepend]; rfl
    rw [h0, h1, countPow2_true]
    have hhead : countPow2 (K + 1) headBit = 2 ^ K := by
      dsimp only [countPow2]
      have hf : (fun u : Fin (2 ^ K) => headBit (prependBit false u)) = fun _ => false :=
        funext (fun u => headBit_prepend false u)
      have ht : (fun u : Fin (2 ^ K) => headBit (prependBit true u)) = fun _ => true :=
        funext (fun u => headBit_prepend true u)
      rw [hf, ht, countPow2_false, countPow2_true]; omega
    rw [hhead, Nat.pow_succ]; omega
  have hpeel : ∀ (K : Nat) (p : Fin (2 ^ K) → Bool),
      countPow2 (K + 1) (fun u => p (edgeDst u)) = 2 * countPow2 K p := by
    intro K p; dsimp only [countPow2]
    have h0 : (fun u : Fin (2 ^ K) => p (edgeDst (prependBit false u))) = p := funext (fun u => by rw [edgeDst_prepend])
    have h1 : (fun u : Fin (2 ^ K) => p (edgeDst (prependBit true u))) = p := funext (fun u => by rw [edgeDst_prepend])
    rw [h0, h1]; omega
  have heq : (fun u : Fin (2 ^ (M + 5)) => wordBitFin u ⟨3, by omega⟩ || wordBitFin u ⟨4, by omega⟩) =
      fun u => (fun v : Fin (2 ^ (M + 2)) => wordBitFin v ⟨0, by omega⟩ || wordBitFin v ⟨1, by omega⟩)
        (edgeDst (edgeDst (edgeDst u))) := funext (fun u => rfl)
  rw [heq]
  have hp1 := hpeel (M + 4) (fun x => (fun v : Fin (2 ^ (M + 2)) => wordBitFin v ⟨0, by omega⟩ || wordBitFin v ⟨1, by omega⟩) (edgeDst (edgeDst x)))
  have hp2 := hpeel (M + 3) (fun x => (fun v : Fin (2 ^ (M + 2)) => wordBitFin v ⟨0, by omega⟩ || wordBitFin v ⟨1, by omega⟩) (edgeDst x))
  have hp3 := hpeel (M + 2) (fun v : Fin (2 ^ (M + 2)) => wordBitFin v ⟨0, by omega⟩ || wordBitFin v ⟨1, by omega⟩)
  rw [hp1, hp2, hp3, hbase M]
  rw [show M + 3 = M + 1 + 1 + 1 by omega, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega

/-- All-`t` two-step lower bound on western influence and high-degree Walsh energy:
1. For every `t ≥ 1`, `Inf_1(F_{t+2}) + Inf_1(F_t) ≥ 3/4` (in exact counts:
   `3 * 2 ^ (2 * t + 3) ≤ coordInfluence (2 * t + 5) (coneApex (t + 2)) ⟨1, _⟩ + 16 * coordInfluence (2 * t + 1) (coneApex t) ⟨1, _⟩`).
2. For every `t ≥ 1`, `W^(≥ 2)(F_{t+2}) + W^(≥ 2)(F_t) ≥ 3/4` (in exact integer energy:
   `3 * 4 ^ (2 * t + 4) ≤ highDegreeEnergy (2 * t + 5) (coneApex (t + 2)) + 256 * highDegreeEnergy (2 * t + 1) (coneApex t)`). -/
theorem two_step_western_influence_bound :
    (∀ (t : Nat) (ht : 1 ≤ t),
      3 * 2 ^ (2 * t + 3) ≤
        coordInfluence (2 * t + 5) (coneApex (t + 2)) ⟨1, by omega⟩ +
        16 * coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩) ∧
    (∀ t : Nat, 1 ≤ t →
      ((3 * 4 ^ (2 * t + 4) : Nat) : Int) ≤
        highDegreeEnergy (2 * t + 5) (coneApex (t + 2)) +
        256 * highDegreeEnergy (2 * t + 1) (coneApex t)) := by
  have hcons : ∀ (t : Nat) (ht : 1 ≤ t),
      3 * 2 ^ (2 * t + 3) ≤
        coordInfluence (2 * t + 5) (coneApex (t + 2)) ⟨1, by omega⟩ +
        16 * coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩ := by
    intro t ht
    let step2 : Fin (2 ^ (2 * t + 5)) → Fin (2 ^ (2 * t + 1)) :=
      fun u => spatialStepWord (2 * t + 1) (spatialStepWord (2 * t + 3) u)
    have hxor_id : ∀ u : Fin (2 ^ (2 * t + 5)),
        (wordBitFin u ⟨3, by omega⟩ || wordBitFin u ⟨4, by omega⟩) =
        xor (derivAt ⟨1, by omega⟩ (coneApex (t + 2)) u)
            (derivAt ⟨1, by omega⟩ (coneApex t) (step2 u)) := by
      intro u
      let cu : Int → Bool := toConf (t := t + 2) u
      have hd_big : derivAt ⟨1, by omega⟩ (coneApex (t + 2)) u =
          xorSum (fun s => !(evol cu s (-(t : Int) + s))) (t + 2) := by
        have h1 := iterDeriv_oddCoords (t + 2) 0 (by omega) u
        have h2 := derivInt_evol_second_left 0 (t + 2) cu
        dsimp only [westernOddCoords, iterDeriv, oddDerivInt] at h1
        rw [h1, h2]
        refine xorSum_congr (fun s _ => ?_)
        congr 2; omega
      have hd_small : derivAt ⟨1, by omega⟩ (coneApex t) (step2 u) =
          xorSum (fun s => !(evol cu (s + 2) (-(t : Int) + s + 2))) t := by
        have h1 := iterDeriv_oddCoords t 0 (by omega) (step2 u)
        have h2 := derivInt_evol_second_left 0 t (toConf (step2 u))
        dsimp only [westernOddCoords, iterDeriv, oddDerivInt] at h1
        rw [h1, h2]
        have hmatch : ∀ j : Fin (2 * t + 1),
            wordBitFin (step2 u) j = evol cu 2 (-(t : Int) + (j.val : Int)) := by
          intro j
          dsimp only [step2]
          rw [wordBitFin_spatialStepWord, wordBitFin_spatialStepWord, wordBitFin_spatialStepWord, wordBitFin_spatialStepWord]
          have hbit : ∀ (k : Nat) (hk : k < 2 * t + 5),
              wordBitFin u ⟨k, hk⟩ = cu (-(t : Int) - 2 + (k : Int)) := by
            intro k hk; dsimp only [cu, toConf]
            have hb : -((t + 2 : Nat) : Int) ≤ -(t : Int) - 2 + (k : Int) ∧
                      -(t : Int) - 2 + (k : Int) ≤ ((t + 2 : Nat) : Int) := by omega
            rw [dite_eq_left hb]; congr 1; apply Fin.ext; dsimp only; omega
          rw [hbit _ _, hbit _ _, hbit _ _, hbit _ _, hbit _ _]
          show rule (rule (cu (-(t : Int) - 2 + (j.val : Int)))
                          (cu (-(t : Int) - 2 + ((j.val + 1 : Nat) : Int)))
                          (cu (-(t : Int) - 2 + ((j.val + 2 : Nat) : Int))))
                    (rule (cu (-(t : Int) - 2 + ((j.val + 1 : Nat) : Int)))
                          (cu (-(t : Int) - 2 + ((j.val + 2 : Nat) : Int)))
                          (cu (-(t : Int) - 2 + ((j.val + 3 : Nat) : Int))))
                    (rule (cu (-(t : Int) - 2 + ((j.val + 2 : Nat) : Int)))
                          (cu (-(t : Int) - 2 + ((j.val + 3 : Nat) : Int)))
                          (cu (-(t : Int) - 2 + ((j.val + 4 : Nat) : Int)))) =
               rule (rule (cu (-(t : Int) + (j.val : Int) - 1 - 1))
                          (cu (-(t : Int) + (j.val : Int) - 1))
                          (cu (-(t : Int) + (j.val : Int) - 1 + 1)))
                    (rule (cu (-(t : Int) + (j.val : Int) - 1))
                          (cu (-(t : Int) + (j.val : Int)))
                          (cu (-(t : Int) + (j.val : Int) + 1)))
                    (rule (cu (-(t : Int) + (j.val : Int) + 1 - 1))
                          (cu (-(t : Int) + (j.val : Int) + 1))
                          (cu (-(t : Int) + (j.val : Int) + 1 + 1)))
          congr 1 <;> congr 1 <;> congr 1 <;> omega
        have hevol_agree : ∀ (s : Nat) (q : Int), -(t : Int) + s ≤ q → q + s ≤ (t : Int) →
            evol (toConf (step2 u)) s q = evol cu (s + 2) q := by
          intro s q hlo hhi
          have hshift : ∀ (r : Nat) (p : Int), evol (evol cu 2) r p = evol cu (r + 2) p := by
            intro r; induction r with
            | zero => intro _; rfl
            | succ r ihr =>
              intro p
              show rule (evol (evol cu 2) r (p - 1)) (evol (evol cu 2) r p) (evol (evol cu 2) r (p + 1)) =
                   rule (evol cu (r + 2) (p - 1)) (evol cu (r + 2) p) (evol cu (r + 2) (p + 1))
              rw [ihr, ihr, ihr]
          rw [← hshift s q]
          refine evol_window (fun p h1 h2 => ?_)
          dsimp only [toConf]
          have hb : -(t : Int) ≤ p ∧ p ≤ (t : Int) := by omega
          rw [dite_eq_left hb, hmatch ⟨(p + t).toNat, by omega⟩]
          congr 1; dsimp only; omega
        refine xorSum_congr (fun s hs => ?_)
        congr 1
        have hq : 0 - (t : Int) + s + 2 = -(t : Int) + s + 2 := by omega
        rw [hq]
        exact hevol_agree s (-(t : Int) + s + 2) (by omega) (by omega)
      have hsplit2 := xorSum_append 2 t (fun s => !(evol cu s (-(t : Int) + s)))
      rw [show 2 + t = t + 2 by omega] at hsplit2
      rw [hd_big, hsplit2, hd_small]
      have htail_eq : xorSum (fun j => !(evol cu (2 + j) (-(t : Int) + ((2 + j : Nat) : Int)))) t =
          xorSum (fun s => !(evol cu (s + 2) (-(t : Int) + s + 2))) t := by
        refine xorSum_congr (fun j _ => ?_)
        rw [show 2 + j = j + 2 by omega]
        congr 2; omega
      rw [htail_eq]
      have hhead2 : xorSum (fun s => !(evol cu s (-(t : Int) + s))) 2 =
          (wordBitFin u ⟨3, by omega⟩ || wordBitFin u ⟨4, by omega⟩) := by
        dsimp only [xorSum]
        rw [Bool.false_xor]
        have he0 : evol cu 0 (-(t : Int) + (0 : Nat)) = wordBitFin u ⟨2, by omega⟩ := by
          dsimp only [evol, cu, toConf]
          rw [dite_eq_left (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega
        have he1 : evol cu 1 (-(t : Int) + (1 : Nat)) =
            rule (wordBitFin u ⟨2, by omega⟩) (wordBitFin u ⟨3, by omega⟩) (wordBitFin u ⟨4, by omega⟩) := by
          show rule (cu (-(t : Int) + (1 : Nat) - 1)) (cu (-(t : Int) + (1 : Nat)))
                    (cu (-(t : Int) + (1 : Nat) + 1)) = _
          dsimp only [cu, toConf]
          rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
          congr 1 <;> (congr 1; apply Fin.ext; dsimp only; omega)
        rw [he0, he1]; dsimp only [rule]
        cases wordBitFin u ⟨2, by omega⟩ <;> cases wordBitFin u ⟨3, by omega⟩ <;>
          cases wordBitFin u ⟨4, by omega⟩ <;> rfl
      rw [hhead2]
      cases (wordBitFin u ⟨3, by omega⟩ || wordBitFin u ⟨4, by omega⟩) <;>
        cases xorSum (fun s => !(evol cu (s + 2) (-(t : Int) + s + 2))) t <;> rfl
    have hcnt := countPow2_xor_le (2 * t + 5)
      (derivAt ⟨1, by omega⟩ (coneApex (t + 2)))
      (fun u => derivAt ⟨1, by omega⟩ (coneApex t) (step2 u))
    rw [countPow2_congr (fun u => (hxor_id u).symm), countPow2_or_bits_3_4 (2 * t)] at hcnt
    rw [← coordInfluence_eq_countPow2_derivAt] at hcnt
    have hstep2_cnt : countPow2 (2 * t + 5) (fun u => derivAt ⟨1, by omega⟩ (coneApex t) (step2 u)) =
        16 * coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩ := by
      dsimp only [step2]
      rw [countPow2_spatialStepWord (2 * t + 3) (fun v => derivAt ⟨1, by omega⟩ (coneApex t) (spatialStepWord (2 * t + 1) v)),
          countPow2_spatialStepWord (2 * t + 1) (derivAt ⟨1, by omega⟩ (coneApex t)),
          ← coordInfluence_eq_countPow2_derivAt]
      omega
    rw [hstep2_cnt] at hcnt
    exact hcnt
  refine ⟨hcons, fun t ht => ?_⟩
  have h1 : ((2 ^ (2 * t + 5) : Nat) : Int) * ((coordInfluence (2 * t + 5) (coneApex (t + 2)) ⟨1, by omega⟩ : Nat) : Int) ≤
      highDegreeEnergy (2 * t + 5) (coneApex (t + 2)) :=
    highDegreeEnergy_ge_coordInfluence (t + 2) ⟨1, by omega⟩ (Nat.le_refl 1)
  have h2 := highDegreeEnergy_ge_coordInfluence t ⟨1, by omega⟩ (Nat.le_refl 1)
  have h2_mul := Int.mul_le_mul_of_nonneg_left h2 (show (0 : Int) ≤ 256 by omega)
  have hc := hcons t ht
  have hc_int : ((3 * 2 ^ (2 * t + 3) : Nat) : Int) ≤
      ((coordInfluence (2 * t + 5) (coneApex (t + 2)) ⟨1, by omega⟩ : Nat) : Int) +
      16 * ((coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩ : Nat) : Int) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hc_int (Int.natCast_nonneg (2 ^ (2 * t + 5)))
  have hlhs : ((2 ^ (2 * t + 5) : Nat) : Int) * ((3 * 2 ^ (2 * t + 3) : Nat) : Int) =
      ((3 * 4 ^ (2 * t + 4) : Nat) : Int) := by
    rw [← int_ofNat_mul, four_pow_eq_mul_self (2 * t + 4)]
    have hpow : 2 ^ (2 * t + 5) * 2 ^ (2 * t + 3) = 2 ^ (2 * t + 4) * 2 ^ (2 * t + 4) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    congr 1; rw [Nat.mul_left_comm, hpow]
  have h256 : ((2 ^ (2 * t + 5) : Nat) : Int) * (16 * ((coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩ : Nat) : Int)) =
      256 * (((2 ^ (2 * t + 1) : Nat) : Int) * ((coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩ : Nat) : Int)) := by
    have hp : ((2 ^ (2 * t + 5) : Nat) : Int) = 16 * ((2 ^ (2 * t + 1) : Nat) : Int) := by
      rw [show 2 * t + 5 = (2 * t + 1) + 4 by omega, Nat.pow_add]; omega
    rw [hp]
    let X : Int := ((2 ^ (2 * t + 1) : Nat) : Int)
    let Y : Int := ((coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩ : Nat) : Int)
    change (16 * X) * (16 * Y) = 256 * (X * Y)
    rw [Int.mul_assoc 16 X (16 * Y), Int.mul_left_comm X 16 Y, ← Int.mul_assoc 16 16 (X * Y)]
    rfl
  rw [hlhs, Int.mul_add, h256] at hmul
  omega

/-! ### 5. Zero-Input (`u = 0`) Sensitivity and Certificate Bounds via Single-Seed Row Popcount -/

private theorem coneApex_zero_eq_false (t : Nat) :
    coneApex t ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ = false := by
  rw [coneApex_eq_evol_toConf]
  have hzero : toConf (⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Fin (2 ^ (2 * t + 1))) = fun _ => false := by
    funext p; dsimp only [toConf]
    by_cases h : -(t : Int) ≤ p ∧ p ≤ (t : Int)
    · rw [dite_eq_left h, wordBitFin_zero]
    · rw [dite_eq_right h]
  rw [hzero, evol_const_false]

private theorem coneApex_flip_zero (t : Nat) (j : Fin (2 * t + 1)) :
    coneApex t (flipCoord j ⟨0, Nat.two_pow_pos (2 * t + 1)⟩) = cell t ((t : Int) - (j.val : Int)) := by
  rw [coneApex_eq_evol_toConf, toConf_flipCoord]
  have hconf : flipAt (toConf (⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Fin (2 ^ (2 * t + 1)))) ((j.val : Int) - t) =
      fun p => seed (p + ((t : Int) - (j.val : Int))) := by
    funext p; dsimp only [flipAt, toConf, seed]
    have h0 : (if h : -(t : Int) ≤ p ∧ p ≤ (t : Int) then
        wordBitFin (⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Fin (2 ^ (2 * t + 1))) ⟨(p + t).toNat, by omega⟩ else false) = false := by
      by_cases h : -(t : Int) ≤ p ∧ p ≤ (t : Int)
      · rw [dite_eq_left h, wordBitFin_zero]
      · rw [dite_eq_right h]
    rw [h0]
    by_cases hp : p = (j.val : Int) - t
    · rw [ite_eq_left hp, decide_eq_true (by omega)]; rfl
    · rw [ite_eq_right hp, decide_eq_false (by omega)]
  rw [hconf, evol_shift seed ((t : Int) - (j.val : Int)) t 0, evol_seed, Int.zero_add]

private theorem list_range_succ_cons : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1)
  | 0 => rfl
  | n + 1 => by
    conv => lhs; rw [List.range_succ, list_range_succ_cons n]
    conv => rhs; rw [List.range_succ, List.map_append]
    rfl

private theorem sumCoordsNat_eq_filter_range : ∀ (L : Nat) (off : Nat) (p : Nat → Bool),
    sumCoordsNat L (fun j : Fin L => if p (off + j.val) then 1 else 0) =
      ((List.range L).filter (fun i => p (off + i))).length
  | 0, _, _ => rfl
  | L + 1, off, p => by
    dsimp only [sumCoordsNat]
    rw [list_range_succ_cons L, List.filter_cons, List.filter_map]
    have hfn1 : (fun j : Fin L => if p (off + (j.val + 1)) then 1 else 0) =
        fun j : Fin L => if p ((off + 1) + j.val) then 1 else 0 := by
      funext j; rw [show off + (j.val + 1) = (off + 1) + j.val by omega]
    have hfn2 : ((fun i => p (off + i)) ∘ (· + 1)) = fun i => p ((off + 1) + i) := by
      funext i; dsimp only [Function.comp]; rw [show off + (i + 1) = (off + 1) + i by omega]
    rw [hfn1, hfn2, sumCoordsNat_eq_filter_range L (off + 1) p, Nat.add_zero]
    cases p off <;> simp <;> omega

private theorem filter_range_rev (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter (fun i => p (n - 1 - i))).length = ((List.range n).filter p).length := by
  have hrev : ∀ k : Nat, (List.range k).reverse = (List.range k).map (fun i => k - 1 - i) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      conv => lhs; rw [List.range_succ, List.reverse_append, ih]
      conv => rhs; rw [list_range_succ_cons k, List.map_cons, List.map_map]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, Nat.sub_zero,
        Nat.add_sub_cancel]
      congr 1; refine List.map_congr_left (fun i _ => ?_); dsimp only [Function.comp]; omega
  rw [← List.length_reverse, ← List.filter_reverse, hrev, List.filter_map, List.length_map]
  congr 1
  refine List.filter_congr (fun i hi => ?_)
  have hlt := List.mem_range.mp hi
  dsimp only [Function.comp]
  congr 1; omega

/-- Exact single-seed sensitivity identity: `pointSensitivity (2 * t + 1) (coneApex t) 0` equals
the number of black cells in row `t` of the single-seed Rule 30 evolution `cell`. -/
theorem zero_seed_sensitivity_eq_row_popcount (t : Nat) :
    pointSensitivity (2 * t + 1) (coneApex t) ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ =
      ((List.range (2 * t + 1)).filter (fun i : Nat => cell t ((i : Int) - t))).length := by
  dsimp only [pointSensitivity]
  have hfn : (fun j : Fin (2 * t + 1) =>
      if decide (coneApex t (flipCoord j ⟨0, Nat.two_pow_pos (2 * t + 1)⟩) ≠
                 coneApex t ⟨0, Nat.two_pow_pos (2 * t + 1)⟩) then 1 else 0) =
      fun j : Fin (2 * t + 1) => if cell t ((t : Int) - (0 + j.val : Nat)) then 1 else 0 := by
    funext j; rw [coneApex_flip_zero, coneApex_zero_eq_false, Nat.zero_add]
    cases cell t ((t : Int) - (j.val : Int)) <;> rfl
  rw [hfn, sumCoordsNat_eq_filter_range (2 * t + 1) 0 (fun i => cell t ((t : Int) - (i : Int)))]
  have hrev := filter_range_rev (2 * t + 1) (fun i => cell t ((i : Int) - t))
  rw [← hrev]
  congr 1
  refine List.filter_congr (fun i hi => ?_)
  have hlt := List.mem_range.mp hi
  congr 1; omega

private theorem filter_range_mono (n m : Nat) (p : Nat → Bool)
    (hzero : ∀ i, n ≤ i → p i = false) :
    ((List.range m).filter p).length ≤ ((List.range n).filter p).length := by
  have hgen : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
    intro a b; induction b with
    | zero => simp
    | succ b ih => rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ, List.map_append]; simp [List.append_assoc]
  by_cases hle : m ≤ n
  · have hsplit : List.range n = List.range m ++ (List.range (n - m)).map (fun j => m + j) := by
      have h := hgen m (n - m); rwa [show m + (n - m) = n by omega] at h
    rw [hsplit, List.filter_append, List.length_append]; omega
  · have hsplit : List.range m = List.range n ++ (List.range (m - n)).map (fun j => n + j) := by
      have h := hgen n (m - n); rwa [show n + (m - n) = m by omega] at h
    rw [hsplit, List.filter_append, List.length_append, List.filter_map]
    have hnil : ((List.range (m - n)).filter (p ∘ (n + ·))).length = 0 := by
      have hall : ∀ xs : List Nat, (∀ x ∈ xs, (p ∘ (n + ·)) x = false) → (xs.filter (p ∘ (n + ·))).length = 0 := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro h; dsimp only [List.filter]
          rw [h x List.mem_cons_self]; exact ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      exact hall _ (fun j _ => hzero (n + j) (by omega))
    rw [List.length_map, hnil]; omega

private theorem pigeonhole_total_range (n : Nat) (f : Nat → Int) (B : Int)
    (hn : 0 < n) (hB : B ≤ total (List.range n) f) :
    ∃ r : Nat, r < n ∧ B ≤ (n : Int) * f r := by
  refine Classical.byContradiction fun hnone => ?_
  have hlt : ∀ r, r < n → (n : Int) * f r < B := fun r hr =>
    Classical.byContradiction fun hge => hnone ⟨r, hr, by omega⟩
  have hsum_lt : ∀ k : Nat, k ≤ n → (n : Int) * total (List.range k) f ≤ (k : Int) * (B - 1) := by
    intro k; induction k with
    | zero => intro _; simp [total]
    | succ k ih =>
      intro hk
      rw [List.range_succ]
      have happ : total (List.range k ++ [k]) f = total (List.range k) f + f k := by
        dsimp only [total]; rw [List.map_append, List.sum_append]; simp
      rw [happ, Int.mul_add]
      have h1 := ih (by omega)
      have h2 := hlt k (by omega)
      have hcast : ((k + 1 : Nat) : Int) * (B - 1) = (k : Int) * (B - 1) + (B - 1) := by
        rw [Int.natCast_add, Int.add_mul]; omega
      omega
  have hfinal := hsum_lt n (Nat.le_refl n)
  have hmulB : (n : Int) * B ≤ (n : Int) * total (List.range n) f :=
    Int.mul_le_mul_of_nonneg_left hB (by omega)
  have hlt_n : (n : Int) * (B - 1) < (n : Int) * B := by
    rw [Int.mul_sub, Int.mul_one]; omega
  omega

/-- Zero-input (`u = 0`) sensitivity and certificate lower bounds via single-seed row popcount:
1. Cone bound (`k ≥ 3`): there exists `t ≤ 2 ^ k` with
   `5 * 3 ^ k + 18 * 2 ^ k + 45 ≤ 126 * (2 ^ k + 1) * pointSensitivity (2 * t + 1) (coneApex t) 0`.
2. Every dyadic window `[s, s + 2 ^ k)` (`s, k : Nat`) contains some time `t` whose zero-input
   sensitivity and every certificate codimension at `0` satisfy `5 * 3 ^ k ≤ 189 * 2 ^ k * s_0(t)`. -/
theorem zero_seed_sensitivity_and_certificate_bounds :
    (∀ k : Nat, 3 ≤ k →
      ∃ t : Nat, t ≤ 2 ^ k ∧
        5 * (3 : Int) ^ k + 18 * 2 ^ k + 45 ≤
          126 * ((2 ^ k + 1 : Nat) : Int) *
            ((pointSensitivity (2 * t + 1) (coneApex t) ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Nat) : Int)) ∧
    (∀ s k : Nat,
      ∃ t : Nat, s ≤ t ∧ t < s + 2 ^ k ∧
        5 * (3 : Int) ^ k ≤
          189 * (2 : Int) ^ k *
            ((pointSensitivity (2 * t + 1) (coneApex t) ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Nat) : Int) ∧
        ∀ mask : Fin (2 * t + 1) → Bool,
          IsCertFor (2 * t + 1) (coneApex t) ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ mask →
          5 * (3 : Int) ^ k ≤ 189 * (2 : Int) ^ k * ((codim (2 * t + 1) mask : Nat) : Int)) := by
  refine ⟨fun k hk => ?_, fun s k => ?_⟩
  · have hcone := singleton_cone k hk
    have hblacks : blacks (2 ^ k) cell =
        total (List.range (2 ^ k + 1)) (fun t =>
          ((pointSensitivity (2 * t + 1) (coneApex t) ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Nat) : Int)) := by
      dsimp only [blacks]
      exact total_congr (fun t _ => by rw [zero_seed_sensitivity_eq_row_popcount t])
    rw [hblacks] at hcone
    have hscaled : 5 * (3 : Int) ^ k + 18 * 2 ^ k + 45 ≤
        total (List.range (2 ^ k + 1)) (fun t =>
          126 * ((pointSensitivity (2 * t + 1) (coneApex t) ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Nat) : Int)) := by
      rw [total_mul]; exact hcone
    obtain ⟨t, ht, hbound⟩ := pigeonhole_total_range (2 ^ k + 1) _ _ (Nat.succ_pos _) hscaled
    refine ⟨t, by omega, ?_⟩
    rw [← Int.mul_assoc, Int.mul_comm ((2 ^ k + 1 : Nat) : Int) 126] at hbound
    exact hbound
  · have hright := singleton_right s k
    have hrow_le : ∀ t : Nat,
        rowMass (moving cell) (2 ^ k) t ≤
          ((pointSensitivity (2 * t + 1) (coneApex t) ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Nat) : Int) := by
      intro t
      rw [zero_seed_sensitivity_eq_row_popcount t]
      dsimp only [rowMass, moving]
      apply Int.ofNat_le.mpr
      have hrev := filter_range_rev (2 * t + 1) (fun i : Nat => cell t ((i : Int) - t))
      rw [← hrev]
      have hcongr : ((List.range (2 * t + 1)).filter (fun i : Nat => cell t (((2 * t + 1 - 1 - i : Nat) : Int) - t))).length =
          ((List.range (2 * t + 1)).filter (fun j : Nat => cell t ((t : Int) - (j : Int)))).length := by
        congr 1; refine List.filter_congr (fun j hj => ?_)
        have := List.mem_range.mp hj; congr 1; omega
      rw [hcongr]
      exact filter_range_mono (2 * t + 1) (2 ^ k) (fun j : Nat => cell t ((t : Int) - (j : Int)))
        (fun j hj => cell_eq_false_of_lt t ((t : Int) - (j : Int)) (by omega))
    have hwin_le : window (moving cell) (2 ^ k) s (2 ^ k) ≤
        total (List.range (2 ^ k)) (fun r =>
          ((pointSensitivity (2 * (s + r) + 1) (coneApex (s + r)) ⟨0, Nat.two_pow_pos (2 * (s + r) + 1)⟩ : Nat) : Int)) := by
      dsimp only [window]
      exact total_le (fun r _ => hrow_le (s + r))
    have hscaled : 5 * (3 : Int) ^ k ≤
        total (List.range (2 ^ k)) (fun r =>
          189 * ((pointSensitivity (2 * (s + r) + 1) (coneApex (s + r)) ⟨0, Nat.two_pow_pos (2 * (s + r) + 1)⟩ : Nat) : Int)) := by
      rw [total_mul]; omega
    obtain ⟨r, hr, hbound⟩ := pigeonhole_total_range (2 ^ k) _ _ (Nat.two_pow_pos k) hscaled
    have hpow2 : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by rw [Int.natCast_pow]; rfl
    rw [← Int.mul_assoc, Int.mul_comm ((2 ^ k : Nat) : Int) 189, hpow2] at hbound
    refine ⟨s + r, by omega, by omega, hbound, fun mask hcert => ?_⟩
    have hcert_le := (subcube_cardinality_and_sensitivity_certificate_bound (2 * (s + r) + 1) (coneApex (s + r))).2.1
      ⟨0, Nat.two_pow_pos _⟩ mask hcert
    have hnn : (0 : Int) ≤ 189 * (2 : Int) ^ k := by
      rw [← hpow2]; exact Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
    have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hcert_le) hnn
    exact Int.le_trans hbound hmul

/-! ### 6. Distance from Functions Annihilated by `westernStencil` and Affine Nonlinearity -/

private theorem xorCoords_xor : ∀ (L : Nat) (g h : Fin L → Bool),
    xorCoords L (fun j => xor (g j) (h j)) = xor (xorCoords L g) (xorCoords L h)
  | 0, _, _ => rfl
  | m + 1, g, h => by
    dsimp only [xorCoords]
    rw [xorCoords_xor m (fun j => g ⟨j.val + 1, _⟩) (fun j => h ⟨j.val + 1, _⟩)]
    cases g ⟨0, Nat.succ_pos m⟩ <;> cases h ⟨0, Nat.succ_pos m⟩ <;>
      cases xorCoords m (fun j => g ⟨j.val + 1, _⟩) <;>
      cases xorCoords m (fun j => h ⟨j.val + 1, _⟩) <;> rfl

private theorem xorCoords_single : ∀ {L : Nat} (j : Fin L) (g : Fin L → Bool),
    (∀ i, i ≠ j → g i = false) → xorCoords L g = g j
  | 0, j, _, _ => nomatch j
  | m + 1, ⟨0, _⟩, g, h => by
    dsimp only [xorCoords]
    have hrest : xorCoords m (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = false := by
      have hz : ∀ (K : Nat) (q : Fin K → Bool), (∀ i, q i = false) → xorCoords K q = false := by
        intro K; induction K with
        | zero => intros; rfl
        | succ d ih => intro q hq; dsimp only [xorCoords]; rw [hq ⟨0, Nat.succ_pos d⟩, ih _ (fun i => hq _)]; rfl
      exact hz m _ (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (fun heq => by injection heq; omega))
    rw [hrest, Bool.xor_false]
  | m + 1, ⟨j + 1, hj⟩, g, h => by
    dsimp only [xorCoords]
    rw [h ⟨0, Nat.succ_pos m⟩ (fun heq => by injection heq; omega), Bool.false_xor]
    exact xorCoords_single ⟨j, Nat.lt_of_succ_lt_succ hj⟩ _
      (fun i hi => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (fun heq => hi (Fin.ext (by
        have := congrArg Fin.val heq; dsimp only at this ⊢; omega))))

/-- Every affine Boolean function has identically vanishing second-order mixed derivatives. -/
theorem affine_mixed_derivative_zero (L : Nat) (f : Fin (2 ^ L) → Bool)
    (haff : IsAffine L f) (i j : Fin L) (u : Fin (2 ^ L)) :
    derivAt i (derivAt j f) u = false := by
  rcases haff with ⟨c, m, hf⟩
  have hderiv : ∀ (k : Fin L) (v : Fin (2 ^ L)), derivAt k f v = m k := by
    intro k v
    dsimp only [derivAt]
    rw [hf (flipCoord k v), hf v]
    have hcancel : ∀ a b : Bool, xor (xor c a) (xor c b) = xor a b := fun a b => by
      cases c <;> cases a <;> cases b <;> rfl
    rw [hcancel, ← xorCoords_xor]
    have hpt : (fun idx : Fin L => xor (m idx && wordBitFin (flipCoord k v) idx) (m idx && wordBitFin v idx)) =
        fun idx => if idx = k then m k else false := by
      funext idx; rw [wordBitFin_flipCoord]
      by_cases h : idx = k
      · subst h; simp; cases m idx <;> cases wordBitFin v idx <;> rfl
      · simp [h]
    rw [hpt, xorCoords_single k _ (fun idx hi => by simp [hi])]; simp
  change xor (derivAt j f (flipCoord i u)) (derivAt j f u) = false
  rw [hderiv j (flipCoord i u), hderiv j u]; exact Bool.xor_self _

private theorem derivAt_xor {L : Nat} (j : Fin L) (f g : Fin (2 ^ L) → Bool) (u : Fin (2 ^ L)) :
    derivAt j (fun v => xor (f v) (g v)) u = xor (derivAt j f u) (derivAt j g u) := by
  dsimp only [derivAt]
  cases f (flipCoord j u) <;> cases g (flipCoord j u) <;> cases f u <;> cases g u <;> rfl

private theorem iterDeriv_xor {L : Nat} : ∀ (S : List (Fin L)) (f g : Fin (2 ^ L) → Bool) (u : Fin (2 ^ L)),
    iterDeriv S (fun v => xor (f v) (g v)) u = xor (iterDeriv S f u) (iterDeriv S g u)
  | [], _, _, _ => rfl
  | j :: js, f, g, u => by
    dsimp only [iterDeriv]
    have hfun : iterDeriv js (fun v => xor (f v) (g v)) = fun v => xor (iterDeriv js f v) (iterDeriv js g v) :=
      funext (iterDeriv_xor js f g)
    rw [hfun, derivAt_xor]

private theorem iterDeriv_false {L : Nat} : ∀ (S : List (Fin L)) (u : Fin (2 ^ L)),
    iterDeriv S (fun _ => false) u = false
  | [], _ => rfl
  | j :: js, u => by
    dsimp only [iterDeriv]
    have hfun : iterDeriv js (fun _ : Fin (2 ^ L) => false) = fun _ => false :=
      funext (iterDeriv_false js)
    rw [hfun]; rfl

private theorem iterDeriv_affine_eq_false {L : Nat} (f : Fin (2 ^ L) → Bool) (haff : IsAffine L f) :
    ∀ (S : List (Fin L)), 2 ≤ S.length → ∀ u : Fin (2 ^ L), iterDeriv S f u = false
  | [], h, _ => by simp at h
  | [_], h, _ => by simp at h
  | a :: b :: rest, _, u => by
    have h2 : ∀ v, derivAt a (derivAt b f) v = false :=
      affine_mixed_derivative_zero L f haff a b
    have hcomm : iterDeriv (a :: b :: rest) f u = iterDeriv rest (derivAt a (derivAt b f)) u := by
      have h1 : (fun x => derivAt b (iterDeriv rest f) x) = iterDeriv rest (derivAt b f) :=
        funext fun x => (iterDeriv_derivAt_comm rest b f x).symm
      change derivAt a (fun x => derivAt b (iterDeriv rest f) x) u = _
      rw [h1, ← iterDeriv_derivAt_comm rest a (derivAt b f) u]
    rw [hcomm]
    have hfun : derivAt a (derivAt b f) = fun _ => false := funext h2
    rw [hfun, iterDeriv_false]

/-- Distance from any Boolean function annihilated by `westernStencil t k`: whenever `1 ≤ k ≤ t`
and `binom2 t k = true`, `coneApex t` disagrees on at least `2 ^ (2 * t - k)` of the `2 ^ (2 * t + 1)`
inputs with every function `f` satisfying `iterDeriv (westernStencil t k hk hkt) f u = false`
for all `u` (covering every polynomial over `𝔽₂` of degree at most `k`). -/
theorem coneApex_distance_of_iterDeriv_eq_false (t k : Nat) (hk : 1 ≤ k) (hkt : k ≤ t)
    (hodd : binom2 t k = true) (f : Fin (2 ^ (2 * t + 1)) → Bool)
    (hvan : ∀ u : Fin (2 ^ (2 * t + 1)), iterDeriv (westernStencil t k hk hkt) f u = false) :
    2 ^ (2 * t - k) ≤ countPow2 (2 * t + 1) (fun u => decide (coneApex t u ≠ f u)) := by
  let S := westernStencil t k hk hkt
  have hSlen : S.length = k + 1 := (westernStencil_spec t k hk hkt).1
  let g : Fin (2 ^ (2 * t + 1)) → Bool := fun u => xor (coneApex t u) (f u)
  have hg_eq : countPow2 (2 * t + 1) (fun u => decide (coneApex t u ≠ f u)) =
      countPow2 (2 * t + 1) g := by
    refine countPow2_congr (fun u => ?_)
    dsimp only [g]; cases coneApex t u <;> cases f u <;> decide
  rw [hg_eq]
  have hiter_true : ∀ u : Fin (2 ^ (2 * t + 1)), iterDeriv S g u = true := fun u => by
    dsimp only [g]
    rw [iterDeriv_xor, western_mixed_derivative_binom t k hk hkt u, hodd, hvan u]
    rfl
  have hcnt : 2 ^ (2 * t + 1) ≤ 2 ^ S.length * countPow2 (2 * t + 1) g := by
    have h1 : countPow2 (2 * t + 1) (iterDeriv S g) = 2 ^ (2 * t + 1) := by
      rw [countPow2_congr (q := fun _ => true) hiter_true, countPow2_true]
    rw [← h1]; exact countPow2_iterDeriv_le S g
  rw [hSlen] at hcnt
  have hsplit : 2 ^ (2 * t + 1) = 2 ^ (k + 1) * 2 ^ (2 * t - k) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hsplit] at hcnt
  exact Nat.le_of_mul_le_mul_left hcnt (Nat.two_pow_pos (k + 1))

/-- Affine nonlinearity corollary: whenever `1 ≤ k ≤ t` and `binom2 t k = true`, `coneApex t`
disagrees with every affine Boolean function `f` on at least `2 ^ (2 * t - k)` inputs. -/
theorem coneApex_affine_nonlinearity (t k : Nat) (hk : 1 ≤ k) (hkt : k ≤ t)
    (hodd : binom2 t k = true) (f : Fin (2 ^ (2 * t + 1)) → Bool)
    (haff : IsAffine (2 * t + 1) f) :
    2 ^ (2 * t - k) ≤ countPow2 (2 * t + 1) (fun u => decide (coneApex t u ≠ f u)) :=
  coneApex_distance_of_iterDeriv_eq_false t k hk hkt hodd f
    (iterDeriv_affine_eq_false f haff (westernStencil t k hk hkt)
      (by have := (westernStencil_spec t k hk hkt).1; omega))

end Ruliology.CellularAutomata.Rule30ConeWesternInfluence
