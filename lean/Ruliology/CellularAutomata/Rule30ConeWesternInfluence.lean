module

public import Ruliology.CellularAutomata.Rule30ConeNoiseStability
public import Ruliology.CellularAutomata.Rule30ConeCertificates
public import Ruliology.CellularAutomata.Rule30ConePacking
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Western mixed derivatives, constant-fraction Walsh energy, and zero-input sensitivity for Rule 30 cones

Establishes four universal structural theorems for the finite Rule 30 light-cone apex
`coneApex t : Fin (2 ^ (2 * t + 1)) -> Bool` in pure core Lean (no Mathlib):

1. **Exact binomial mixed-derivative law (`western_mixed_derivative_binom`)**:
   For every `t : Nat` and `1 <= k <= t`, differentiating `coneApex t` along the `(k + 1)`-element
   western stencil `S_k = [2k, 2k - 1, 2k - 3, ..., 3, 1]` yields the constant `binomMod2 t k`
   (the binomial coefficient `C(t, k) mod 2`). This extends the first- and second-order diagonal
   derivative formulas of `Rule30Equivalents.AlgebraicDegree` and `Rule30ConeTip` to all orders
   `1 <= k <= t`.

2. **Western influences, constant-fraction high-degree Walsh energy, and uniform noise decay
   (`odd_binomial_influence_and_spectral_bounds`, `odd_time_exact_western_influences`,
   `two_step_western_influence_conservation`, `uniform_sub_dictator_noise_decay`)**:
   - Whenever `binomMod2 t k = true`, every `j ∈ S_k` satisfies `Inf_j(coneApex t) >= 2 ^ (-k)`,
     `|walshCoeff (2t + 1) (coneApex t) e_0| <= 2 ^ (2t + 1) - 2 ^ (2t + 1 - k)`, and
     `highDegreeEnergy (2t + 1) (coneApex t) >= (2 ^ (k + 1) - 1) * 4 ^ (2t + 1 - k)`.
   - For every odd `t >= 1` (`k = 1`), `Inf_1 = Inf_2 = 1/2` exactly, `W^(>= 2) >= 3/4`
     (sharp with equality at `t = 1`), and noise stability decays below a dictator by the uniform
     `t`-independent factor `(1/4 + 3/4 * rho)`.
   - For every `t >= 2` with `t % 4 = 2` or `t % 4 = 3` (`k = 2`), `W^(>= 2) >= 7/16` and noise
     stability decays uniformly by `(9/16 + 7/16 * rho)`.
   - Across every consecutive two-step pair `(t, t + 2)` (`t >= 1`), `Inf_1(F_{t+2}) + Inf_1(F_t) >= 3/4`
     (with `Inf_1(F_2) = 3/4` exact), giving `W^(>= 2)(F_{t+2}) + W^(>= 2)(F_t) >= 3/4` everywhere.

3. **Zero-input (`u = 0`) sensitivity and certificate bounds via single-seed row popcount
   (`zero_seed_sensitivity_eq_row_popcount`, `zero_seed_sensitivity_and_certificate_bounds`)**:
   `pointSensitivity (2 * t + 1) (coneApex t) 0` equals the number of black cells in row `t` of
   the single-seed Rule 30 evolution `cell`. Combined with `Rule30ConePacking` and
   `Rule30ConeCertificates`, every dyadic window `[s, s + 2 ^ k)` contains some time `t` whose
   zero-input sensitivity and every certificate codimension at `0` are at least
   `(5 / 189) * (3 / 2) ^ k`.

4. **Affine separation and constant-fraction affine nonlinearity
   (`affine_mixed_derivative_zero_and_influence_binary`, `coneApex_affine_nonlinearity`)**:
   Every affine Boolean function (for instance, linear rules such as Rule 90) has identically
   vanishing second mixed derivatives and binary coordinate influences `{0, 2 ^ L}`. Consequently,
   whenever `1 <= k <= t` and `binomMod2 t k = true`, `coneApex t` disagrees with every affine
   function on at least `2 ^ (2 * t - k)` inputs (`1/4` of the hypercube for every odd `t`, sharp
   at `t = 1`, and `2 ^ t` for every `t >= 1` via `k = t`).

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
open Ruliology.CellularAutomata.Rule30ConeNoiseStability
open Ruliology.CellularAutomata.Rule30ConeCertificates
open Ruliology.CellularAutomata.Rule30ConePacking

/-! ### 0. Public Definitions -/

/-- Pascal's binomial coefficient `C(n, k)` as a natural number. -/
def binomNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomNat n (k + 1) + binomNat n k

/-- Parity `C(n, k) mod 2` defined directly by Pascal's recurrence over `Bool`. -/
def binomMod2 : Nat → Nat → Bool
  | _, 0 => true
  | 0, _ + 1 => false
  | n + 1, k + 1 => xor (binomMod2 n (k + 1)) (binomMod2 n k)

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

/-! ### 1. Private Bitwise, Counting, and `evol` Helpers -/

private theorem headBit_prepend {k : Nat} (b : Bool) (w : Fin (2 ^ k)) :
    headBit (prependBit b w) = b := by
  dsimp only [headBit, prependBit]; have hw := w.isLt; cases b <;> simp <;> omega

private theorem edgeDst_prepend {k : Nat} (b : Bool) (w : Fin (2 ^ k)) :
    edgeDst (prependBit b w) = w := by
  apply Fin.ext; dsimp only [edgeDst, prependBit]
  have hw := w.isLt
  cases b
  · simp [Nat.mod_eq_of_lt hw]
  · simp [Nat.add_mod_left, Nat.mod_eq_of_lt hw]

private theorem prepend_head_dst {k : Nat} (u : Fin (2 ^ (k + 1))) :
    prependBit (headBit u) (edgeDst u) = u := by
  apply Fin.ext; dsimp only [prependBit, headBit, edgeDst]
  let v := u.val
  have hv : v < 2 ^ (k + 1) := u.isLt
  rw [Nat.pow_succ] at hv
  change (if decide (2 ^ k ≤ v) = true then 2 ^ k else 0) + v % 2 ^ k = v
  by_cases hge : 2 ^ k ≤ v
  · have hsub : v - 2 ^ k < 2 ^ k := by omega
    have hmod : v % 2 ^ k = v - 2 ^ k := by rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
    simp only [decide_eq_true hge, ↓reduceIte, hmod]; omega
  · have hlt : v < 2 ^ k := by omega
    simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hlt]; omega

private theorem flipCoord_zero_prepend {L : Nat} (b : Bool) (u : Fin (2 ^ L)) :
    flipCoord ⟨0, Nat.succ_pos L⟩ (prependBit b u) = prependBit (!b) u := by
  dsimp only [flipCoord]; rw [headBit_prepend, edgeDst_prepend]

private theorem flipCoord_succ_prepend {L : Nat} (k : Nat) (hk : k + 1 < L + 1) (b : Bool) (u : Fin (2 ^ L)) :
    flipCoord ⟨k + 1, hk⟩ (prependBit b u) = prependBit b (flipCoord ⟨k, Nat.lt_of_succ_lt_succ hk⟩ u) := by
  dsimp only [flipCoord]; rw [headBit_prepend, edgeDst_prepend]

private theorem wordBitFin_flipCoord : ∀ {L : Nat} (j i : Fin L) (u : Fin (2 ^ L)),
    wordBitFin (flipCoord j u) i = if i = j then !(wordBitFin u i) else wordBitFin u i
  | 0, j, _, _ => nomatch j
  | _ + 1, ⟨0, _⟩, ⟨0, _⟩, u => by
    dsimp only [flipCoord, wordBitFin]; rw [headBit_prepend, ite_eq_left rfl]
  | _ + 1, ⟨0, _⟩, ⟨i' + 1, hi⟩, u => by
    dsimp only [flipCoord, wordBitFin]
    rw [edgeDst_prepend, ite_eq_right (fun h => by injection h; omega)]
  | _ + 1, ⟨j' + 1, hj⟩, ⟨0, _⟩, u => by
    dsimp only [flipCoord, wordBitFin]
    rw [headBit_prepend, ite_eq_right (fun h => by injection h; omega)]
  | _ + 1, ⟨j' + 1, hj⟩, ⟨i' + 1, hi⟩, u => by
    dsimp only [flipCoord, wordBitFin]
    rw [edgeDst_prepend, wordBitFin_flipCoord ⟨j', Nat.lt_of_succ_lt_succ hj⟩ ⟨i', Nat.lt_of_succ_lt_succ hi⟩ (edgeDst u)]
    by_cases he : i' = j'
    · subst he; simp
    · rw [ite_eq_right (fun h => he (by injection h)), ite_eq_right (fun h => he (by injection h; omega))]

private theorem ext_wordBitFin : ∀ {L : Nat} {u v : Fin (2 ^ L)},
    (∀ j : Fin L, wordBitFin u j = wordBitFin v j) → u = v
  | 0, u, v, _ => Fin.ext (by have := u.isLt; have := v.isLt; omega)
  | L + 1, u, v, hall => by
    rw [← prepend_head_dst u, ← prepend_head_dst v,
        show headBit u = headBit v from hall ⟨0, Nat.succ_pos L⟩,
        ext_wordBitFin (fun j => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]

private theorem flipCoord_comm {L : Nat} (a b : Fin L) (u : Fin (2 ^ L)) :
    flipCoord a (flipCoord b u) = flipCoord b (flipCoord a u) := by
  apply ext_wordBitFin; intro i
  rw [wordBitFin_flipCoord, wordBitFin_flipCoord, wordBitFin_flipCoord, wordBitFin_flipCoord]
  by_cases ha : i = a <;> by_cases hb : i = b
  · subst ha; subst hb; simp
  · subst ha; simp [hb]
  · subst hb; simp [ha]
  · simp [ha, hb]

private theorem wordBitFin_spatialStepWord : ∀ (k : Nat) (u : Fin (2 ^ (k + 2))) (i : Fin k),
    wordBitFin (spatialStepWord k u) i =
      rule (wordBitFin u ⟨i.val, by omega⟩) (wordBitFin u ⟨i.val + 1, by omega⟩) (wordBitFin u ⟨i.val + 2, by omega⟩)
  | 0, _, i => nomatch i
  | _ + 1, u, ⟨0, _⟩ => by
    dsimp only [spatialStepWord, wordBitFin]; rw [headBit_prepend]
  | k + 1, u, ⟨i' + 1, hi⟩ => by
    dsimp only [spatialStepWord, wordBitFin]; rw [edgeDst_prepend]
    exact wordBitFin_spatialStepWord k (edgeDst u) ⟨i', Nat.lt_of_succ_lt_succ hi⟩

private theorem wordBitFin_zero : ∀ (M : Nat) (idx : Fin M), wordBitFin ⟨0, Nat.two_pow_pos M⟩ idx = false
  | 0, idx => nomatch idx
  | r + 1, ⟨0, _⟩ => by dsimp only [wordBitFin, headBit]; exact decide_eq_false (by have := Nat.two_pow_pos r; omega)
  | r + 1, ⟨i' + 1, hi⟩ => by
    dsimp only [wordBitFin, edgeDst]
    have h0 : (⟨0 % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩ : Fin (2 ^ r)) = ⟨0, Nat.two_pow_pos r⟩ := Fin.ext (Nat.zero_mod _)
    rw [h0]; exact wordBitFin_zero r ⟨i', Nat.lt_of_succ_lt_succ hi⟩

private theorem rule_not_left (a b c : Bool) : rule (!a) b c = !(rule a b c) := by
  dsimp only [rule]; cases a <;> cases (b || c) <;> rfl

private theorem coneApex_flipWest : ∀ (t : Nat) (u : Fin (2 ^ (2 * t + 1))),
    coneApex t (flipCoord ⟨0, by omega⟩ u) = !(coneApex t u)
  | 0, u => by dsimp only [coneApex, flipCoord]; rw [headBit_prepend]
  | t + 1, u => by
    have hstep : ∀ (m : Nat) (v : Fin (2 ^ (m + 3))),
        spatialStepWord (m + 1) (flipCoord ⟨0, by omega⟩ v) = flipCoord ⟨0, by omega⟩ (spatialStepWord (m + 1) v) := by
      intro m v; dsimp only [spatialStepWord, flipCoord]
      rw [headBit_prepend, edgeDst_prepend, headBit_prepend, edgeDst_prepend, rule_not_left]
    dsimp only [coneApex]; rw [hstep (2 * t) u, coneApex_flipWest t]

private theorem countPow2_congr : ∀ {L : Nat} {p q : Fin (2 ^ L) → Bool},
    (∀ u, p u = q u) → countPow2 L p = countPow2 L q
  | 0, p, q, h => by dsimp only [countPow2]; rw [h]
  | L + 1, p, q, h => by
    dsimp only [countPow2]
    rw [countPow2_congr (fun u => h (prependBit false u)), countPow2_congr (fun u => h (prependBit true u))]

private theorem countPow2_compl : ∀ (L : Nat) (p : Fin (2 ^ L) → Bool),
    countPow2 L p + countPow2 L (fun u => !(p u)) = 2 ^ L
  | 0, p => by dsimp only [countPow2]; simp; by_cases h : p 0 = true <;> simp [h]
  | L + 1, p => by
    dsimp only [countPow2]
    have ih0 := countPow2_compl L (fun u => p (prependBit false u))
    have ih1 := countPow2_compl L (fun u => p (prependBit true u))
    rw [Nat.pow_succ]; omega

private theorem countPow2_true : ∀ L : Nat, countPow2 L (fun _ => true) = 2 ^ L
  | 0 => rfl
  | L + 1 => by dsimp only [countPow2]; rw [countPow2_true L, Nat.pow_succ]; omega

private theorem countPow2_false : ∀ L : Nat, countPow2 L (fun _ => false) = 0
  | 0 => rfl
  | L + 1 => by dsimp only [countPow2]; rw [countPow2_false L]

private theorem countPow2_xor_le : ∀ (L : Nat) (p q : Fin (2 ^ L) → Bool),
    countPow2 L (fun u => xor (p u) (q u)) ≤ countPow2 L p + countPow2 L q
  | 0, p, q => by
    dsimp only [countPow2]
    have hbool : ∀ a b : Bool, (if xor a b = true then 1 else 0) ≤ (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
      intro a b; cases a <;> cases b <;> decide
    exact hbool (p ⟨0, by decide⟩) (q ⟨0, by decide⟩)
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
    rw [h0, h1]; omega
  | L + 1, ⟨j + 1, hj⟩, p => by
    dsimp only [countPow2]
    have h0 : (fun u : Fin (2 ^ L) => p (flipCoord ⟨j + 1, hj⟩ (prependBit false u))) =
        fun u => p (prependBit false (flipCoord ⟨j, Nat.lt_of_succ_lt_succ hj⟩ u)) :=
      funext fun u => by rw [flipCoord_succ_prepend]
    have h1 : (fun u : Fin (2 ^ L) => p (flipCoord ⟨j + 1, hj⟩ (prependBit true u))) =
        fun u => p (prependBit true (flipCoord ⟨j, Nat.lt_of_succ_lt_succ hj⟩ u)) :=
      funext fun u => by rw [flipCoord_succ_prepend]
    rw [h0, h1, countPow2_flipCoord ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (fun u => p (prependBit false u)),
        countPow2_flipCoord ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (fun u => p (prependBit true u))]

private theorem countPow2_derivAt_le {L : Nat} (j : Fin L) (g : Fin (2 ^ L) → Bool) :
    countPow2 L (derivAt j g) ≤ 2 * countPow2 L g := by
  have hle := countPow2_xor_le L (fun u => g (flipCoord j u)) g
  rw [countPow2_flipCoord j g] at hle
  change countPow2 L (fun u => xor (g (flipCoord j u)) (g u)) ≤ 2 * countPow2 L g
  omega

private theorem countPow2_iterDeriv_le {L : Nat} : ∀ (js : List (Fin L)) (g : Fin (2 ^ L) → Bool),
    countPow2 L (iterDeriv js g) ≤ 2 ^ js.length * countPow2 L g
  | [], g => by simp [iterDeriv]
  | j :: js, g => by
    have h1 := countPow2_derivAt_le j (iterDeriv js g)
    have h2 := countPow2_iterDeriv_le js g
    have hmul := Nat.mul_le_mul_left 2 h2
    have hpow : 2 ^ (j :: js).length * countPow2 L g = 2 * (2 ^ js.length * countPow2 L g) := by
      dsimp only [List.length]; rw [Nat.pow_succ, Nat.mul_comm (2 ^ js.length) 2, Nat.mul_assoc]
    change countPow2 L (derivAt j (iterDeriv js g)) ≤ 2 ^ (j :: js).length * countPow2 L g
    omega

private theorem derivAt_comm {L : Nat} (a b : Fin L) (g : Fin (2 ^ L) → Bool) (u : Fin (2 ^ L)) :
    derivAt a (derivAt b g) u = derivAt b (derivAt a g) u := by
  dsimp only [derivAt]
  rw [flipCoord_comm a b u]
  cases g (flipCoord b (flipCoord a u)) <;> cases g (flipCoord a u) <;>
    cases g (flipCoord b u) <;> cases g u <;> rfl

private theorem iterDeriv_derivAt_comm {L : Nat} : ∀ (js : List (Fin L)) (j : Fin L)
    (f : Fin (2 ^ L) → Bool) (u : Fin (2 ^ L)),
    iterDeriv js (derivAt j f) u = derivAt j (iterDeriv js f) u
  | [], _, _, _ => rfl
  | a :: js, j, f, u => by
    dsimp only [iterDeriv]
    have hfun : iterDeriv js (derivAt j f) = derivAt j (iterDeriv js f) :=
      funext (iterDeriv_derivAt_comm js j f)
    rw [hfun, derivAt_comm a j (iterDeriv js f) u]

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
  | a :: xs, j, hj => by
    rcases List.mem_cons.mp hj with rfl | hmem
    · refine ⟨xs, by simp, fun f u => ?_⟩
      dsimp only [iterDeriv]
      exact (iterDeriv_derivAt_comm xs j f u).symm
    · obtain ⟨rest, hlen, heq⟩ := mem_erase_deriv xs j hmem
      refine ⟨a :: rest, by simp [hlen], fun f u => ?_⟩
      dsimp only [iterDeriv]
      have hfun : iterDeriv xs f = iterDeriv rest (derivAt j f) := funext (heq f)
      rw [hfun]

/-! ### 2. Exact Binomial Mixed-Derivative Theorem (`evol` and `coneApex`) -/

/-- Equivalence between `binomMod2` and `binomNat % 2 = 1`. -/
theorem binomMod2_eq_binomNat_mod2 : ∀ n k : Nat, binomMod2 n k = decide (binomNat n k % 2 = 1)
  | n, 0 => by cases n <;> rfl
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    change xor (binomMod2 n (k + 1)) (binomMod2 n k) = decide ((binomNat n (k + 1) + binomNat n k) % 2 = 1)
    rw [binomMod2_eq_binomNat_mod2 n (k + 1), binomMod2_eq_binomNat_mod2 n k]
    rcases Nat.mod_two_eq_zero_or_one (binomNat n (k + 1)) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (binomNat n k) with h2 | h2
    · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false (by omega), decide_eq_true h2, decide_eq_true (by omega)]; rfl
    · rw [decide_eq_true h1, decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
    · rw [decide_eq_true h1, decide_eq_true h2, decide_eq_false (by omega)]; rfl

/-- Explicit small-order formulas `binomMod2 n 1`, `binomMod2 n 2`, and `binomMod2 n n`. -/
theorem binomMod2_small :
    (∀ n : Nat, binomMod2 n 1 = decide (n % 2 = 1)) ∧
    (∀ n : Nat, binomMod2 n 2 = decide (n % 4 = 2 ∨ n % 4 = 3)) ∧
    (∀ n : Nat, binomMod2 n n = true) := by
  have h0 : ∀ n : Nat, binomMod2 n 0 = true := fun n => by cases n <;> rfl
  have h1 : ∀ n : Nat, binomMod2 n 1 = decide (n % 2 = 1) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [binomMod2]; rw [ih, h0 n]
      by_cases h : n % 2 = 1
      · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl
  have h2 : ∀ n : Nat, binomMod2 n 2 = decide (n % 4 = 2 ∨ n % 4 = 3) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [binomMod2]; rw [ih, h1 n]
      have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
      rcases hmod with h | h | h | h
      · rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
      · rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
      · rw [decide_eq_true (by omega), decide_eq_false (by omega), decide_eq_true (by omega)]; rfl
      · rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
  have hdiag : ∀ n : Nat, binomMod2 n n = true := by
    have hgt : ∀ n k : Nat, n < k → binomMod2 n k = false := by
      intro n; induction n with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ n ih =>
        intro k hk; cases k with
        | zero => omega
        | succ k => dsimp only [binomMod2]; rw [ih (k + 1) (by omega), ih k (by omega)]; rfl
    intro n; induction n with
    | zero => rfl
    | succ n ih => dsimp only [binomMod2]; rw [hgt n (n + 1) (by omega), ih]; rfl
  exact ⟨h1, h2, hdiag⟩

private def flipAt (x : Int → Bool) (i : Int) (p : Int) : Bool :=
  if p = i then !(x p) else x p

private def derivInt (i : Int) (F : (Int → Bool) → Bool) (x : Int → Bool) : Bool :=
  xor (F (flipAt x i)) (F x)

private def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, g => xor (xorRange n g) (g n)

private theorem xorRange_congr : ∀ {n : Nat} {g h : Nat → Bool},
    (∀ u, u < n → g u = h u) → xorRange n g = xorRange n h
  | 0, _, _, _ => rfl
  | n + 1, g, h, heq => by
    dsimp only [xorRange]
    rw [xorRange_congr (fun u hu => heq u (by omega)), heq n (by omega)]

private theorem xorRange_false : ∀ n : Nat, xorRange n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by dsimp only [xorRange]; rw [xorRange_false n]; rfl

private theorem xorRange_and_left (b : Bool) : ∀ (n : Nat) (g : Nat → Bool),
    (b && xorRange n g) = xorRange n (fun u => b && g u)
  | 0, _ => by cases b <;> rfl
  | n + 1, g => by
    dsimp only [xorRange]
    rw [← xorRange_and_left b n g]
    cases b <;> cases xorRange n g <;> cases g n <;> rfl

private theorem xorRange_xor : ∀ (n : Nat) (g h : Nat → Bool),
    xorRange n (fun u => xor (g u) (h u)) = xor (xorRange n g) (xorRange n h)
  | 0, _, _ => rfl
  | n + 1, g, h => by
    dsimp only [xorRange]; rw [xorRange_xor n g h]
    cases xorRange n g <;> cases xorRange n h <;> cases g n <;> cases h n <;> rfl

private theorem xorRange_append (a : Nat) : ∀ (b : Nat) (g : Nat → Bool),
    xorRange (a + b) g = xor (xorRange a g) (xorRange b (fun j => g (a + j)))
  | 0, g => by simp [xorRange]
  | b + 1, g => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    dsimp only [xorRange]
    rw [xorRange_append a b g]
    cases xorRange a g <;> cases xorRange b (fun j => g (a + j)) <;> cases g (a + b) <;> rfl

private theorem xorRange_rev : ∀ (n : Nat) (g : Nat → Bool),
    xorRange n (fun j => g (n - 1 - j)) = xorRange n g
  | 0, _ => rfl
  | n + 1, g => by
    have hsplit := xorRange_append 1 n (fun j => g (n - j))
    rw [show 1 + n = n + 1 by omega] at hsplit
    change xorRange (n + 1) (fun j => g (n - j)) = xor (xorRange n g) (g n)
    rw [hsplit]
    have h1 : xorRange 1 (fun j => g (n - j)) = g n := by simp [xorRange]
    have hrest : xorRange n (fun j => g (n - (1 + j))) = xorRange n g := by
      have heq : ∀ j, j < n → g (n - (1 + j)) = g (n - 1 - j) := fun j _ => by
        congr 1; omega
      rw [xorRange_congr heq, xorRange_rev n g]
    rw [h1, hrest]
    cases g n <;> cases xorRange n g <;> rfl

private theorem xorRange_triangle : ∀ (N : Nat) (A B : Nat → Bool),
    xorRange N (fun u => A u && xorRange u B) =
      xorRange (N - 1) (fun r => B r && xorRange (N - 1 - r) (fun j => A (r + 1 + j)))
  | 0, _, _ => rfl
  | 1, _, _ => by simp [xorRange]
  | n + 2, A, B => by
    have ih := xorRange_triangle (n + 1) A B
    change xor (xorRange (n + 1) (fun u => A u && xorRange u B)) (A (n + 1) && xorRange (n + 1) B) =
      xorRange (n + 1) (fun r => B r && xorRange (n + 1 - r) (fun j => A (r + 1 + j)))
    rw [ih, show n + 1 - 1 = n by omega]
    have hlast : xorRange (n + 1) (fun r => B r && xorRange (n + 1 - r) (fun j => A (r + 1 + j))) =
        xor (xorRange n (fun r => B r && xorRange (n + 1 - r) (fun j => A (r + 1 + j))))
            (B n && A (n + 1)) := by
      dsimp only [xorRange]
      have h1 : xorRange (n + 1 - n) (fun j => A (n + 1 + j)) = A (n + 1) := by
        rw [show n + 1 - n = 1 by omega]; simp [xorRange]
      rw [h1]
    rw [hlast]
    have hstep : ∀ r, r < n → (B r && xorRange (n + 1 - r) (fun j => A (r + 1 + j))) =
        xor (B r && xorRange (n - r) (fun j => A (r + 1 + j))) (B r && A (n + 1)) := by
      intro r hr
      rw [show n + 1 - r = (n - r) + 1 by omega]
      dsimp only [xorRange]
      rw [show r + 1 + (n - r) = n + 1 by omega]
      cases B r <;> cases xorRange (n - r) (fun j => A (r + 1 + j)) <;> cases A (n + 1) <;> rfl
    rw [xorRange_congr hstep, xorRange_xor]
    have htail : (A (n + 1) && xorRange (n + 1) B) =
        xor (xorRange n (fun r => B r && A (n + 1))) (B n && A (n + 1)) := by
      rw [xorRange_and_left (A (n + 1)) (n + 1) B]
      dsimp only [xorRange]
      have hcomm : ∀ r, r < n → (A (n + 1) && B r) = (B r && A (n + 1)) := fun r _ => Bool.and_comm _ _
      rw [xorRange_congr hcomm, Bool.and_comm (A (n + 1)) (B n)]
    rw [htail]
    cases xorRange n (fun r => B r && xorRange (n - r) (fun j => A (r + 1 + j))) <;>
      cases xorRange n (fun r => B r && A (n + 1)) <;> cases (B n && A (n + 1)) <;> rfl

private theorem binomMod2_eq_false_of_lt : ∀ n k : Nat, n < k → binomMod2 n k = false
  | 0, k, hk => by cases k with | zero => omega | succ _ => rfl
  | n + 1, k, hk => by
    cases k with
    | zero => omega
    | succ k =>
      dsimp only [binomMod2]
      rw [binomMod2_eq_false_of_lt n (k + 1) (by omega), binomMod2_eq_false_of_lt n k (by omega)]; rfl

private theorem hockey_stick_mod2 : ∀ (N m : Nat),
    xorRange N (fun s => binomMod2 s m) = binomMod2 N (m + 1)
  | 0, _ => rfl
  | N + 1, m => by
    dsimp only [xorRange, binomMod2]
    rw [hockey_stick_mod2 N m]

private theorem xorRange_binom_tail (M m : Nat) :
    xorRange (M - m) (fun u => binomMod2 (M - 1 - u) m) = binomMod2 M (m + 1) := by
  by_cases hle : M ≤ m
  · rw [show M - m = 0 by omega]; dsimp only [xorRange]
    exact (binomMod2_eq_false_of_lt M (m + 1) (by omega)).symm
  · have hrev := xorRange_rev (M - m) (fun j => binomMod2 (m + j) m)
    have hcongr : ∀ u, u < M - m → binomMod2 (M - 1 - u) m = binomMod2 (m + (M - m - 1 - u)) m := by
      intro u hu; congr 1; omega
    rw [xorRange_congr hcongr, hrev]
    have hsplit := xorRange_append m (M - m) (fun s => binomMod2 s m)
    rw [show m + (M - m) = M by omega, hockey_stick_mod2 M m] at hsplit
    have hzero : xorRange m (fun s => binomMod2 s m) = false := by
      rw [xorRange_congr (fun s hs => binomMod2_eq_false_of_lt s m hs), xorRange_false]
    rw [hzero, Bool.false_xor] at hsplit
    exact hsplit.symm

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

private theorem derivInt_xorRange (i : Int) : ∀ (n : Nat) (G : Nat → (Int → Bool) → Bool) (x : Int → Bool),
    derivInt i (fun y => xorRange n (fun u => G u y)) x = xorRange n (fun u => derivInt i (G u) x)
  | 0, _, _ => rfl
  | n + 1, G, x => by
    dsimp only [xorRange]
    rw [derivInt_xor, derivInt_xorRange i n G x]

private theorem evol_congr {x y : Int → Bool} : ∀ (s : Nat) (q : Int),
    (∀ p : Int, q - s ≤ p → p ≤ q + s → x p = y p) → evol x s q = evol y s q
  | 0, q, h => h q (by omega) (by omega)
  | s + 1, q, h => by
    show rule (evol x s (q - 1)) (evol x s q) (evol x s (q + 1)) =
         rule (evol y s (q - 1)) (evol y s q) (evol y s (q + 1))
    rw [evol_congr s (q - 1) (fun p h1 h2 => h p (by omega) (by omega)),
        evol_congr s q (fun p h1 h2 => h p (by omega) (by omega)),
        evol_congr s (q + 1) (fun p h1 h2 => h p (by omega) (by omega))]

private theorem evol_flipAt_far {s : Nat} {q i : Int} (hi : i < q - s ∨ q + s < i) (x : Int → Bool) :
    evol (flipAt x i) s q = evol x s q :=
  evol_congr s q (fun p h1 h2 => by dsimp only [flipAt]; rw [ite_eq_right (by omega)])

private theorem evol_flipAt_left : ∀ (s : Nat) (q : Int) (x : Int → Bool),
    evol (flipAt x (q - s)) s q = !(evol x s q)
  | 0, q, x => by simp [evol, flipAt]
  | s + 1, q, x => by
    have he : q - ((s + 1 : Nat) : Int) = (q - 1) - s := by omega
    show rule (evol (flipAt x (q - ((s + 1 : Nat) : Int))) s (q - 1))
              (evol (flipAt x (q - ((s + 1 : Nat) : Int))) s q)
              (evol (flipAt x (q - ((s + 1 : Nat) : Int))) s (q + 1)) =
         !(rule (evol x s (q - 1)) (evol x s q) (evol x s (q + 1)))
    rw [he, evol_flipAt_left s (q - 1) x,
        evol_flipAt_far (s := s) (q := q) (i := (q - 1) - s) (Or.inl (by omega)) x,
        evol_flipAt_far (s := s) (q := q + 1) (i := (q - 1) - s) (Or.inl (by omega)) x,
        rule_not_left]

private theorem derivInt_evol_second_left (q : Int) (t : Nat) (x : Int → Bool) :
    derivInt (q - t + 1) (fun y => evol y t q) x =
      xorRange t (fun u => !(evol x u (q - t + u + 2))) := by
  have hdiag : ∀ s : Nat, s ≤ t →
      derivInt (q - t + 1) (fun y => evol y s (q - t + s)) x =
        xorRange s (fun u => !(evol x u (q - t + u + 2))) := by
    intro s; induction s with
    | zero =>
      intro _; dsimp only [derivInt, xorRange, evol, flipAt]
      rw [ite_eq_right (by omega)]; exact Bool.xor_self _
    | succ s ih =>
      intro hs
      dsimp only [xorRange]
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

private theorem oddDerivInt_evol (q : Int) (t : Nat) : ∀ (m : Nat) (x : Int → Bool),
    oddDerivInt q t m (fun y => evol y t q) x =
      xorRange (t - m) (fun u => binomMod2 (t - 1 - u) m && !(evol x u (q - t + u + 2 * ((m + 1 : Nat) : Int))))
  | 0, x => by
    dsimp only [oddDerivInt]; rw [Nat.sub_zero, derivInt_evol_second_left]
    refine xorRange_congr (fun u _ => ?_)
    have h2 : 2 * ((0 + 1 : Nat) : Int) = 2 := by omega
    have h0 : ∀ n : Nat, binomMod2 n 0 = true := fun n => by cases n <;> rfl
    rw [h2, h0]; rfl
  | m + 1, x => by
    dsimp only [oddDerivInt]
    have hfun : oddDerivInt q t m (fun y => evol y t q) =
        fun y => xorRange (t - m) (fun u => binomMod2 (t - 1 - u) m && !(evol y u (q - t + u + 2 * ((m + 1 : Nat) : Int)))) :=
      funext (oddDerivInt_evol q t m)
    rw [hfun, derivInt_xorRange]
    have hterm : ∀ u, u < t - m →
        derivInt (q - t + 2 * ((m + 1 : Nat) : Int) + 1)
          (fun y => binomMod2 (t - 1 - u) m && !(evol y u (q - t + u + 2 * ((m + 1 : Nat) : Int)))) x =
        (binomMod2 (t - 1 - u) m && xorRange u (fun r => !(evol x r (q - t + r + 2 * ((m + 1 + 1 : Nat) : Int))))) := by
      intro u _
      rw [derivInt_and_const, derivInt_not]
      have hsec := derivInt_evol_second_left (q - t + u + 2 * ((m + 1 : Nat) : Int)) u x
      have hi : q - t + u + 2 * ((m + 1 : Nat) : Int) - u + 1 = q - t + 2 * ((m + 1 : Nat) : Int) + 1 := by omega
      rw [hi] at hsec; rw [hsec]
      congr 1
      refine xorRange_congr (fun r _ => ?_)
      congr 2; omega
    rw [xorRange_congr hterm, xorRange_triangle]
    rw [show t - m - 1 = t - (m + 1) by omega]
    refine xorRange_congr (fun r hr => ?_)
    rw [Bool.and_comm]
    congr 1
    have htail := xorRange_binom_tail (t - 1 - r) m
    have hlen : t - (m + 1) - r = (t - 1 - r) - m := by omega
    rw [hlen, ← htail]
    refine xorRange_congr (fun j hj => ?_)
    congr 1; omega

private theorem fullDerivInt_evol (q : Int) (t m : Nat) (x : Int → Bool) :
    derivInt (q - t + 2 * ((m + 1 : Nat) : Int)) (oddDerivInt q t m (fun y => evol y t q)) x =
      binomMod2 t (m + 1) := by
  have hfun : oddDerivInt q t m (fun y => evol y t q) =
      fun y => xorRange (t - m) (fun u => binomMod2 (t - 1 - u) m && !(evol y u (q - t + u + 2 * ((m + 1 : Nat) : Int)))) :=
    funext (oddDerivInt_evol q t m)
  rw [hfun, derivInt_xorRange]
  have hterm : ∀ u, u < t - m →
      derivInt (q - t + 2 * ((m + 1 : Nat) : Int))
        (fun y => binomMod2 (t - 1 - u) m && !(evol y u (q - t + u + 2 * ((m + 1 : Nat) : Int)))) x =
      binomMod2 (t - 1 - u) m := by
    intro u _
    rw [derivInt_and_const, derivInt_not]
    have hfl := evol_flipAt_left u (q - t + u + 2 * ((m + 1 : Nat) : Int)) x
    rw [show q - t + u + 2 * ((m + 1 : Nat) : Int) - u = q - t + 2 * ((m + 1 : Nat) : Int) by omega] at hfl
    have h1 : derivInt (q - t + 2 * ((m + 1 : Nat) : Int))
        (fun y => evol y u (q - t + u + 2 * ((m + 1 : Nat) : Int))) x = true := by
      dsimp only [derivInt]; rw [hfl]; cases evol x u (q - t + u + 2 * ((m + 1 : Nat) : Int)) <;> rfl
    rw [h1, Bool.and_true]
  rw [xorRange_congr hterm, xorRange_binom_tail]

private def toConf {t : Nat} (u : Fin (2 ^ (2 * t + 1))) (p : Int) : Bool :=
  if h : -(t : Int) ≤ p ∧ p ≤ (t : Int) then
    wordBitFin u ⟨(p + t).toNat, by omega⟩
  else
    false

private theorem coneApex_eq_evol_gen : ∀ (s : Nat) (x : Int → Bool) (x0 : Int) (u : Fin (2 ^ (2 * s + 1))),
    (∀ j : Fin (2 * s + 1), wordBitFin u j = x (x0 + (j.val : Int))) →
    coneApex s u = evol x s (x0 + (s : Int))
  | 0, x, x0, u, hu => by
    have h0 := hu ⟨0, by decide⟩
    dsimp only [coneApex, wordBitFin, evol] at h0 ⊢
    rw [h0]
  | s + 1, x, x0, u, hu => by
    dsimp only [coneApex]
    have hstep : ∀ i : Fin (2 * s + 1),
        wordBitFin (spatialStepWord (2 * s + 1) u) i = evol x 1 ((x0 + 1) + (i.val : Int)) := by
      intro i
      rw [wordBitFin_spatialStepWord (2 * s + 1) u i,
          hu ⟨i.val, by omega⟩, hu ⟨i.val + 1, by omega⟩, hu ⟨i.val + 2, by omega⟩]
      show rule (x (x0 + (i.val : Int))) (x (x0 + ((i.val + 1 : Nat) : Int))) (x (x0 + ((i.val + 2 : Nat) : Int))) =
           rule (x (x0 + 1 + (i.val : Int) - 1)) (x (x0 + 1 + (i.val : Int))) (x (x0 + 1 + (i.val : Int) + 1))
      congr 1 <;> congr 1 <;> omega
    have hevol_add : ∀ (a b : Nat) (y : Int → Bool) (p : Int), evol (evol y a) b p = evol y (a + b) p := by
      intro a b; induction b with
      | zero => intro y p; rfl
      | succ b ih =>
        intro y p
        show rule (evol (evol y a) b (p - 1)) (evol (evol y a) b p) (evol (evol y a) b (p + 1)) =
             rule (evol y (a + b) (p - 1)) (evol y (a + b) p) (evol y (a + b) (p + 1))
        rw [ih, ih, ih]
    rw [coneApex_eq_evol_gen s (evol x 1) (x0 + 1) (spatialStepWord (2 * s + 1) u) hstep, hevol_add 1 s x]
    rw [show 1 + s = s + 1 by omega]
    congr 1; omega

private theorem coneApex_eq_evol (t : Nat) (u : Fin (2 ^ (2 * t + 1))) :
    coneApex t u = evol (toConf u) t 0 := by
  have h := coneApex_eq_evol_gen t (toConf u) (-(t : Int)) u (fun j => by
    dsimp only [toConf]
    have hbound : -(t : Int) ≤ -(t : Int) + (j.val : Int) ∧ -(t : Int) + (j.val : Int) ≤ (t : Int) := by omega
    rw [dite_eq_left hbound]
    congr 1; apply Fin.ext; dsimp only; omega)
  rwa [show -(t : Int) + (t : Int) = 0 by omega] at h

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
    rw [coneApex_eq_evol, coneApex_eq_evol, toConf_flipCoord]
    have hi : ((1 : Nat) : Int) - t = 0 - (t : Int) + 1 := by omega
    rw [hi]
  | m + 1, hm, u => by
    dsimp only [westernOddCoords, iterDeriv, derivAt, oddDerivInt, derivInt]
    rw [iterDeriv_oddCoords t m (by omega), iterDeriv_oddCoords t m (by omega), toConf_flipCoord]
    have hi : ((2 * (m + 1) + 1 : Nat) : Int) - t = 0 - (t : Int) + 2 * ((m + 1 : Nat) : Int) + 1 := by omega
    rw [hi]

/-- **Exact binomial mixed-derivative theorem**: for every `t : Nat`, `1 ≤ k ≤ t`, and every input
`u : Fin (2 ^ (2 * t + 1))`, the `(k + 1)`-st mixed derivative of `coneApex t` along
`westernStencil t k` is identically equal to `binomMod2 t k` (`C(t, k) mod 2`). -/
theorem western_mixed_derivative_binom (t k : Nat) (hk : 1 ≤ k) (hkt : k ≤ t)
    (u : Fin (2 ^ (2 * t + 1))) :
    iterDeriv (westernStencil t k hk hkt) (coneApex t) u = binomMod2 t k := by
  dsimp only [westernStencil, iterDeriv, derivAt]
  rw [iterDeriv_oddCoords t (k - 1) (by omega), iterDeriv_oddCoords t (k - 1) (by omega), toConf_flipCoord]
  have h := fullDerivInt_evol 0 t (k - 1) (toConf u)
  rw [show k - 1 + 1 = k by omega] at h
  dsimp only [derivInt] at h
  have hi : ((2 * k : Nat) : Int) - t = 0 - (t : Int) + 2 * ((k : Nat) : Int) := by omega
  rw [hi]
  exact h

/-! ### 3. Walsh Energy, Exact Odd-Time Influences, and Uniform Noise Decay -/

private theorem sumPow2_add : ∀ (L : Nat) (f g : Fin (2 ^ L) → Int),
    sumPow2 L (fun u => f u + g u) = sumPow2 L f + sumPow2 L g
  | 0, _, _ => rfl
  | L + 1, f, g => by dsimp only [sumPow2]; rw [sumPow2_add L, sumPow2_add L]; omega

private theorem sumPow2_sub : ∀ (L : Nat) (f g : Fin (2 ^ L) → Int),
    sumPow2 L (fun u => f u - g u) = sumPow2 L f - sumPow2 L g
  | 0, _, _ => rfl
  | L + 1, f, g => by dsimp only [sumPow2]; rw [sumPow2_sub L, sumPow2_sub L]; omega

private theorem sumPow2_const_mul : ∀ (L : Nat) (c : Int) (f : Fin (2 ^ L) → Int),
    sumPow2 L (fun u => c * f u) = c * sumPow2 L f
  | 0, _, _ => rfl
  | L + 1, c, f => by dsimp only [sumPow2]; rw [sumPow2_const_mul L, sumPow2_const_mul L, Int.mul_add]

private theorem sumPow2_const : ∀ (L : Nat) (c : Int), sumPow2 L (fun _ => c) = (2 ^ L : Nat) * c
  | 0, c => by dsimp only [sumPow2]; simp
  | L + 1, c => by
    dsimp only [sumPow2]; rw [sumPow2_const L c, Nat.pow_succ]
    rw [show (((2 ^ L * 2 : Nat) : Int)) = ((2 ^ L : Nat) : Int) + ((2 ^ L : Nat) : Int) by omega, Int.add_mul]

private theorem sumPow2_le : ∀ (L : Nat) {f g : Fin (2 ^ L) → Int},
    (∀ u : Fin (2 ^ L), f u ≤ g u) → sumPow2 L f ≤ sumPow2 L g
  | 0, _, _, h => h ⟨0, by decide⟩
  | L + 1, _, _, h => by
    dsimp only [sumPow2]
    have h0 := sumPow2_le L (fun u => h (prependBit false u))
    have h1 := sumPow2_le L (fun u => h (prependBit true u))
    omega

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hm := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rwa [Int.neg_mul_neg] at hm

private theorem four_pow_eq_mul_self : ∀ k : Nat, 4 ^ k = 2 ^ k * 2 ^ k
  | 0 => rfl
  | u + 1 => by
    rw [Nat.pow_succ 4 u, Nat.pow_succ 2 u, four_pow_eq_mul_self u]
    rw [Nat.mul_assoc (2 ^ u) 2 (2 ^ u * 2), Nat.mul_left_comm 2 (2 ^ u) 2, ← Nat.mul_assoc]

private theorem int_ofNat_mul (a b : Nat) : ((a * b : Nat) : Int) = ((a : Nat) : Int) * ((b : Nat) : Int) :=
  Int.natCast_mul a b

private theorem plancherel_walsh : ∀ (L : Nat) (f g : Fin (2 ^ L) → Bool),
    sumPow2 L (fun w => walshCoeff L f w * walshCoeff L g w) =
      ((2 ^ L : Nat) : Int) * sumPow2 L (fun u => pm1 (f u) * pm1 (g u))
  | 0, f, g => by dsimp only [sumPow2, walshCoeff]; simp
  | L + 1, f, g => by
    let f0 : Fin (2 ^ L) → Bool := fun u => f (prependBit false u)
    let f1 : Fin (2 ^ L) → Bool := fun u => f (prependBit true u)
    let g0 : Fin (2 ^ L) → Bool := fun u => g (prependBit false u)
    let g1 : Fin (2 ^ L) → Bool := fun u => g (prependBit true u)
    dsimp only [sumPow2]
    have hw0 : (fun w => walshCoeff (L + 1) f (prependBit false w) * walshCoeff (L + 1) g (prependBit false w)) =
        (fun w => (walshCoeff L f0 w + walshCoeff L f1 w) * (walshCoeff L g0 w + walshCoeff L g1 w)) := by
      funext w; dsimp only [walshCoeff]; rw [headBit_prepend, edgeDst_prepend]; rfl
    have hw1 : (fun w => walshCoeff (L + 1) f (prependBit true w) * walshCoeff (L + 1) g (prependBit true w)) =
        (fun w => (walshCoeff L f0 w - walshCoeff L f1 w) * (walshCoeff L g0 w - walshCoeff L g1 w)) := by
      funext w; dsimp only [walshCoeff]; rw [headBit_prepend, edgeDst_prepend]; rfl
    rw [hw0, hw1, ← sumPow2_add]
    have halg : ∀ a b c d : Int, (a + b) * (c + d) + (a - b) * (c - d) = 2 * (a * c + b * d) := fun a b c d => by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hpair : (fun w => (walshCoeff L f0 w + walshCoeff L f1 w) * (walshCoeff L g0 w + walshCoeff L g1 w) +
        (walshCoeff L f0 w - walshCoeff L f1 w) * (walshCoeff L g0 w - walshCoeff L g1 w)) =
        (fun w => 2 * (walshCoeff L f0 w * walshCoeff L g0 w + walshCoeff L f1 w * walshCoeff L g1 w)) := by
      funext w; exact halg _ _ _ _
    rw [hpair, sumPow2_const_mul, sumPow2_add, plancherel_walsh L f0 g0, plancherel_walsh L f1 g1]
    rw [← Int.mul_add, ← Int.mul_assoc, Nat.pow_succ]
    congr 1; omega

private theorem parseval_walsh (L : Nat) (f : Fin (2 ^ L) → Bool) :
    sumPow2 L (fun w => walshCoeff L f w * walshCoeff L f w) = ((4 ^ L : Nat) : Int) := by
  rw [plancherel_walsh L f f]
  have h1 : (fun u : Fin (2 ^ L) => pm1 (f u) * pm1 (f u)) = (fun _ => (1 : Int)) := by
    funext u; cases f u <;> rfl
  rw [h1, sumPow2_const L 1, Int.mul_one, ← int_ofNat_mul, ← four_pow_eq_mul_self L]

private theorem walshCoeff_not : ∀ (k : Nat) (g : Fin (2 ^ k) → Bool) (w : Fin (2 ^ k)),
    walshCoeff k (fun u => !(g u)) w = -(walshCoeff k g w)
  | 0, g, _ => by dsimp only [walshCoeff, pm1]; simp; by_cases h : g 0 = true <;> simp [h]
  | k + 1, g, w => by
    dsimp only [walshCoeff]
    rw [walshCoeff_not k (fun u => g (prependBit false u)), walshCoeff_not k (fun u => g (prependBit true u))]
    cases headBit w <;> simp <;> omega

private theorem walsh_zero_eq_bias : ∀ (L : Nat) (f : Fin (2 ^ L) → Bool),
    walshCoeff L f ⟨0, Nat.two_pow_pos L⟩ =
      ((countPow2 L (fun u => !f u) : Nat) : Int) - ((countPow2 L f : Nat) : Int)
  | 0, f => by dsimp only [walshCoeff, countPow2, pm1]; simp; by_cases h : f 0 = true <;> simp [h]
  | L + 1, f => by
    have hpre0 : prependBit false (⟨0, Nat.two_pow_pos L⟩ : Fin (2 ^ L)) = ⟨0, Nat.two_pow_pos (L + 1)⟩ := Fin.ext rfl
    rw [← hpre0]; dsimp only [walshCoeff, countPow2]
    rw [headBit_prepend, edgeDst_prepend]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [walsh_zero_eq_bias L (fun u => f (prependBit false u)), walsh_zero_eq_bias L (fun u => f (prependBit true u))]
    omega

private theorem coneApex_walsh_head_false (t : Nat) (w : Fin (2 ^ (2 * t + 1)))
    (hw : headBit w = false) : walshCoeff (2 * t + 1) (coneApex t) w = 0 := by
  dsimp only [walshCoeff]; rw [hw]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hf1 : (fun u : Fin (2 ^ (2 * t)) => coneApex t (prependBit true u)) =
      fun u => !(coneApex t (prependBit false u)) := by
    funext u
    have hfw := coneApex_flipWest t (prependBit false u)
    rw [flipCoord_zero_prepend] at hfw; exact hfw
  rw [hf1, walshCoeff_not]; omega

private theorem coneApex_walsh_westBasis (t : Nat) :
    walshCoeff (2 * t + 1) (coneApex t) (westBasisWord (2 * t)) =
      2 * (((countPow2 (2 * t) (fun u => !(coneApex t (prependBit false u))) : Nat) : Int) -
           ((countPow2 (2 * t) (fun u => coneApex t (prependBit false u)) : Nat) : Int)) := by
  dsimp only [westBasisWord, walshCoeff]
  rw [headBit_prepend, edgeDst_prepend]; simp only [↓reduceIte]
  have hf1 : (fun u : Fin (2 ^ (2 * t)) => coneApex t (prependBit true u)) =
      fun u => !(coneApex t (prependBit false u)) := by
    funext u
    have hfw := coneApex_flipWest t (prependBit false u)
    rw [flipCoord_zero_prepend] at hfw; exact hfw
  rw [hf1, walshCoeff_not, walsh_zero_eq_bias]; omega

private theorem hammingWeight_eq_zero_iff : ∀ (L : Nat) (w : Fin (2 ^ L)),
    hammingWeight L w = 0 ↔ w = ⟨0, Nat.two_pow_pos L⟩
  | 0, w => ⟨fun _ => Fin.ext (by have := w.isLt; omega), fun _ => rfl⟩
  | L + 1, w => by
    dsimp only [hammingWeight]
    constructor
    · intro h
      have hhb : headBit w = false := by cases h0 : headBit w <;> simp_all
      have hed : edgeDst w = ⟨0, Nat.two_pow_pos L⟩ :=
        (hammingWeight_eq_zero_iff L (edgeDst w)).mp (by simp [hhb] at h; omega)
      rw [← prepend_head_dst w, hhb, hed]; rfl
    · intro hw; subst hw
      have hpre : prependBit false (⟨0, Nat.two_pow_pos L⟩ : Fin (2 ^ L)) = ⟨0, Nat.two_pow_pos (L + 1)⟩ := Fin.ext rfl
      rw [← hpre, headBit_prepend, edgeDst_prepend]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact (hammingWeight_eq_zero_iff L _).mpr rfl

private theorem sumPow2_singleton_zero : ∀ (L : Nat) (g : Fin (2 ^ L) → Int),
    (∀ w, w ≠ ⟨0, Nat.two_pow_pos L⟩ → g w = 0) → sumPow2 L g = g ⟨0, Nat.two_pow_pos L⟩
  | 0, g, _ => rfl
  | L + 1, g, h => by
    dsimp only [sumPow2]
    have h1 : sumPow2 L (fun u => g (prependBit true u)) = 0 := by
      have heq : (fun u : Fin (2 ^ L) => g (prependBit true u)) = fun _ => 0 := by
        funext u; refine h _ (fun heq => ?_)
        have hh := congrArg headBit heq
        rw [headBit_prepend] at hh
        have h0 : headBit (⟨0, Nat.two_pow_pos (L + 1)⟩ : Fin (2 ^ (L + 1))) = false := by
          dsimp only [headBit]; exact decide_eq_false (by have := Nat.two_pow_pos L; omega)
        rw [h0] at hh; nomatch hh
      rw [heq, sumPow2_const, Int.mul_zero]
    have h0 : sumPow2 L (fun u => g (prependBit false u)) = g (prependBit false ⟨0, Nat.two_pow_pos L⟩) := by
      refine sumPow2_singleton_zero L (fun u => g (prependBit false u)) (fun u hu => h _ (fun heq => hu ?_))
      have hd := congrArg edgeDst heq; rw [edgeDst_prepend] at hd
      rw [hd]; apply Fin.ext; dsimp only [edgeDst]; exact Nat.zero_mod _
    rw [h0, h1, Int.add_zero]; rfl

/-- Exact spectral partition for `coneApex t`: all weight-`< 2` energy is concentrated on `westBasisWord (2 * t)`. -/
theorem highDegreeEnergy_add_westBasis_sq (t : Nat) :
    highDegreeEnergy (2 * t + 1) (coneApex t) +
      walshCoeff (2 * t + 1) (coneApex t) (westBasisWord (2 * t)) *
      walshCoeff (2 * t + 1) (coneApex t) (westBasisWord (2 * t)) =
    ((4 ^ (2 * t + 1) : Nat) : Int) := by
  let L := 2 * t + 1
  let f := coneApex t
  have hsplit : sumPow2 L (fun w => walshCoeff L f w * walshCoeff L f w) =
      highDegreeEnergy L f +
      sumPow2 L (fun w => if 2 ≤ hammingWeight L w then 0 else walshCoeff L f w * walshCoeff L f w) := by
    dsimp only [highDegreeEnergy]; rw [← sumPow2_add]
    congr 1; funext w; by_cases h : 2 ≤ hammingWeight L w <;> simp [h]
  rw [parseval_walsh L f] at hsplit
  have hlow : sumPow2 L (fun w => if 2 ≤ hammingWeight L w then 0 else walshCoeff L f w * walshCoeff L f w) =
      walshCoeff L f (westBasisWord (2 * t)) * walshCoeff L f (westBasisWord (2 * t)) := by
    dsimp only [L, sumPow2]
    have hleft : sumPow2 (2 * t) (fun u => if 2 ≤ hammingWeight (2 * t + 1) (prependBit false u) then 0
        else walshCoeff (2 * t + 1) f (prependBit false u) * walshCoeff (2 * t + 1) f (prependBit false u)) = 0 := by
      have heq : (fun u : Fin (2 ^ (2 * t)) => if 2 ≤ hammingWeight (2 * t + 1) (prependBit false u) then 0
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

private theorem single_coord_fourier_inf : ∀ (L : Nat) (f : Fin (2 ^ L) → Bool) (j : Fin L),
    sumPow2 L (fun w => if wordBitFin w j then walshCoeff L f w * walshCoeff L f w else 0) =
      ((2 ^ L : Nat) : Int) * ((coordInfluence L f j : Nat) : Int)
  | 0, _, j => nomatch j
  | L + 1, f, ⟨0, _⟩ => by
    let f0 : Fin (2 ^ L) → Bool := fun u => f (prependBit false u)
    let f1 : Fin (2 ^ L) → Bool := fun u => f (prependBit true u)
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
    have hpm1_cnt : ∀ (M : Nat) (g0 g1 : Fin (2 ^ M) → Bool),
        sumPow2 M (fun u => pm1 (g0 u) * pm1 (g1 u)) = ((2 ^ M : Nat) : Int) - 2 * ((countPow2 M (fun u => decide (g0 u ≠ g1 u)) : Nat) : Int) := by
      intro M; induction M with
      | zero => intro g0 g1; dsimp only [sumPow2, countPow2, pm1]; simp; by_cases h0 : g0 0 = true <;> by_cases h1 : g1 0 = true <;> simp [h0, h1]
      | succ k ih =>
        intro g0 g1; dsimp only [sumPow2, countPow2]
        rw [ih (fun u => g0 (prependBit false u)) (fun u => g1 (prependBit false u)), ih (fun u => g0 (prependBit true u)) (fun u => g1 (prependBit true u)), Nat.pow_succ]; omega
    rw [hpm1_cnt L f0 f1]
    have hc_eq : coordInfluence (L + 1) f ⟨0, Nat.succ_pos L⟩ = 2 * countPow2 L (fun u => decide (f0 u ≠ f1 u)) := by
      dsimp only [coordInfluence, countPow2]
      have hl : (fun u => decide (f (flipCoord ⟨0, Nat.succ_pos L⟩ (prependBit false u)) ≠ f (prependBit false u))) = (fun u => decide (f1 u ≠ f0 u)) :=
        funext fun u => by rw [flipCoord_zero_prepend]; rfl
      have hr : (fun u => decide (f (flipCoord ⟨0, Nat.succ_pos L⟩ (prependBit true u)) ≠ f (prependBit true u))) = (fun u => decide (f0 u ≠ f1 u)) :=
        funext fun u => by rw [flipCoord_zero_prepend]; rfl
      have hsym : (fun u => decide (f1 u ≠ f0 u)) = (fun u => decide (f0 u ≠ f1 u)) := by
        funext u; cases f0 u <;> cases f1 u <;> rfl
      rw [hl, hr, hsym]; omega
    rw [hc_eq, Nat.pow_succ]
    have h4 : ((4 ^ L : Nat) : Int) = ((2 ^ L : Nat) : Int) * ((2 ^ L : Nat) : Int) := by
      rw [four_pow_eq_mul_self L, int_ofNat_mul]
    rw [h4]
    let P : Int := ((2 ^ L : Nat) : Int)
    let C : Int := ((countPow2 L (fun u => decide (f0 u ≠ f1 u)) : Nat) : Int)
    have h1 : (((2 ^ L * 2 : Nat) : Int)) * (((2 * countPow2 L (fun u => decide (f0 u ≠ f1 u)) : Nat) : Int)) = 4 * (P * C) := by
      rw [int_ofNat_mul, int_ofNat_mul]; dsimp only [P, C]; grind
    have h2 : P * P + P * P - 2 * (P * (P - 2 * C)) = 4 * (P * C) := by
      rw [Int.mul_sub, Int.mul_sub, Int.mul_left_comm P 2 C]; omega
    dsimp only [P, C] at h1 h2; omega
  | L + 1, f, ⟨k + 1, hk⟩ => by
    let f0 : Fin (2 ^ L) → Bool := fun u => f (prependBit false u)
    let f1 : Fin (2 ^ L) → Bool := fun u => f (prependBit true u)
    let j' : Fin L := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    dsimp only [sumPow2]
    have hwb0 : ∀ w : Fin (2 ^ L), wordBitFin (prependBit false w) ⟨k + 1, hk⟩ = wordBitFin w j' := fun w => by
      dsimp only [wordBitFin]; rw [edgeDst_prepend]
    have hwb1 : ∀ w : Fin (2 ^ L), wordBitFin (prependBit true w) ⟨k + 1, hk⟩ = wordBitFin w j' := fun w => by
      dsimp only [wordBitFin]; rw [edgeDst_prepend]
    have hw0 : (fun w : Fin (2 ^ L) => if wordBitFin (prependBit false w) ⟨k + 1, hk⟩ then walshCoeff (L + 1) f (prependBit false w) * walshCoeff (L + 1) f (prependBit false w) else 0) =
        (fun w => if wordBitFin w j' then (walshCoeff L f0 w + walshCoeff L f1 w) * (walshCoeff L f0 w + walshCoeff L f1 w) else 0) := by
      funext w; rw [hwb0 w]; dsimp only [walshCoeff]; rw [headBit_prepend, edgeDst_prepend]; rfl
    have hw1 : (fun w : Fin (2 ^ L) => if wordBitFin (prependBit true w) ⟨k + 1, hk⟩ then walshCoeff (L + 1) f (prependBit true w) * walshCoeff (L + 1) f (prependBit true w) else 0) =
        (fun w => if wordBitFin w j' then (walshCoeff L f0 w - walshCoeff L f1 w) * (walshCoeff L f0 w - walshCoeff L f1 w) else 0) := by
      funext w; rw [hwb1 w]; dsimp only [walshCoeff]; rw [headBit_prepend, edgeDst_prepend]; rfl
    rw [hw0, hw1, ← sumPow2_add]
    have halg : ∀ a b : Int, (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := fun a b => by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hpair : (fun w : Fin (2 ^ L) => (if wordBitFin w j' then (walshCoeff L f0 w + walshCoeff L f1 w) * (walshCoeff L f0 w + walshCoeff L f1 w) else 0) +
        (if wordBitFin w j' then (walshCoeff L f0 w - walshCoeff L f1 w) * (walshCoeff L f0 w - walshCoeff L f1 w) else 0)) =
        (fun w => 2 * ((if wordBitFin w j' then walshCoeff L f0 w * walshCoeff L f0 w else 0) +
                       (if wordBitFin w j' then walshCoeff L f1 w * walshCoeff L f1 w else 0))) := by
      funext w; cases wordBitFin w j' <;> simp [halg]
    rw [hpair, sumPow2_const_mul, sumPow2_add, single_coord_fourier_inf L f0 j', single_coord_fourier_inf L f1 j']
    have hc_eq : coordInfluence (L + 1) f ⟨k + 1, hk⟩ = coordInfluence L f0 j' + coordInfluence L f1 j' := by
      dsimp only [coordInfluence, countPow2]
      have hl : (fun u => decide (f (flipCoord ⟨k + 1, hk⟩ (prependBit false u)) ≠ f (prependBit false u))) =
          (fun u => decide (f0 (flipCoord j' u) ≠ f0 u)) :=
        funext fun u => by rw [flipCoord_succ_prepend]
      have hr : (fun u => decide (f (flipCoord ⟨k + 1, hk⟩ (prependBit true u)) ≠ f (prependBit true u))) =
          (fun u => decide (f1 (flipCoord j' u) ≠ f1 u)) :=
        funext fun u => by rw [flipCoord_succ_prepend]
      rw [hl, hr]
    rw [hc_eq, Nat.pow_succ, ← Int.mul_add, ← Int.mul_assoc, Int.mul_comm 2 ((2 ^ L : Nat) : Int), int_ofNat_mul, Int.natCast_add]
    rfl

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
    · rw [ite_eq_left h2]; exact sq_nonneg_int _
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

/-- **Universal odd-binomial western influence & constant-fraction Walsh energy theorem**:
whenever `1 ≤ k ≤ t` and `binomMod2 t k = true`:
1. Every coordinate `j ∈ westernStencil t k` has influence `≥ 2 ^ (2 * t + 1 - k)` (`Inf_j ≥ 2 ^ (-k)`).
2. The sole low-degree Walsh coefficient satisfies `|W(e_0)| ≤ 2 ^ (2 * t + 1) - 2 ^ (2 * t + 1 - k)`.
3. The high-degree Walsh energy satisfies `((2 ^ (k + 1) - 1) * 4 ^ (2 * t + 1 - k) : Int) ≤ highDegreeEnergy (2 * t + 1) (coneApex t)`. -/
theorem odd_binomial_influence_and_spectral_bounds (t k : Nat) (hk : 1 ≤ k) (hkt : k ≤ t)
    (hodd : binomMod2 t k = true) :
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

/-- **Exact all-odd-`t` western influences and sharp `3/4` high-degree Walsh energy**:
for every odd `t = 2 * r + 1`:
1. `coordInfluence (2 * t + 1) (coneApex t) ⟨1, _⟩ = 2 ^ (2 * t)` (`Inf_1 = 1/2` exact).
2. `coordInfluence (2 * t + 1) (coneApex t) ⟨2, _⟩ = 2 ^ (2 * t)` (`Inf_2 = 1/2` exact).
3. `3 * 4 ^ (2 * t) ≤ highDegreeEnergy (2 * t + 1) (coneApex t)` (sharp with equality `48 = 48` at `t = 1`).
4. `totalInfluence (2 * t + 1) (coneApex t) ≥ 2 * 2 ^ (2 * t + 1)`. -/
theorem odd_time_exact_western_influences (r : Nat) :
    let t := 2 * r + 1
    coordInfluence (2 * t + 1) (coneApex t) ⟨1, by omega⟩ = 2 ^ (2 * t) ∧
    coordInfluence (2 * t + 1) (coneApex t) ⟨2, by omega⟩ = 2 ^ (2 * t) ∧
    ((3 * 4 ^ (2 * t) : Nat) : Int) ≤ highDegreeEnergy (2 * t + 1) (coneApex t) ∧
    highDegreeEnergy 3 (coneApex 1) = 48 ∧
    2 * 2 ^ (2 * t + 1) ≤ totalInfluence (2 * t + 1) (coneApex t) := by
  intro t
  have hodd : binomMod2 t 1 = true := by
    rw [binomMod2_small.1]; exact decide_eq_true (by dsimp only [t]; omega)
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
  exact ⟨hexact1, hexact2, hhd3, by decide, htot⟩

/-- **Uniform `t`-independent sub-dictator noise stability decay**:
for every noise weight pair `0 ≤ b ≤ a`:
1. At every odd `t = 2 * r + 1`: `Stab_rho(coneApex t) ≤ rho * (1/4 + 3/4 * rho)` (fraction-free).
2. At every `t ≥ 2` with `t % 4 = 2` or `t % 4 = 3`: `Stab_rho(coneApex t) ≤ rho * (9/16 + 7/16 * rho)` (fraction-free). -/
theorem uniform_sub_dictator_noise_decay :
    (∀ (r : Nat) (a b : Int), 0 ≤ b → b ≤ a →
      let t := 2 * r + 1
      ((2 ^ (2 * t + 1) : Nat) : Int) * noiseCorrSum (2 * t + 1) a b (coneApex t) ≤
        2 * (2 * a - b) * (a - b) * powInt (a + b) (2 * t - 1) * ((4 ^ (2 * t) : Nat) : Int)) ∧
    (∀ (t : Nat) (a b : Int), 2 ≤ t → (t % 4 = 2 ∨ t % 4 = 3) → 0 ≤ b → b ≤ a →
      ((2 ^ (2 * t + 1) : Nat) : Int) * noiseCorrSum (2 * t + 1) a b (coneApex t) ≤
        2 * (8 * a + b) * (a - b) * powInt (a + b) (2 * t - 1) * ((4 ^ (2 * t - 1) : Nat) : Int)) := by
  have hpow_nn : ∀ (x : Int) (n : Nat), 0 ≤ x → 0 ≤ powInt x n := by
    intro x n hx; induction n with
    | zero => dsimp only [powInt]; omega
    | succ d ih => exact Int.mul_nonneg hx ih
  refine ⟨fun r a b hb0 hba => ?_, fun t a b ht2 hmod hb0 hba => ?_⟩
  · intro t
    have hdec : ((2 ^ (2 * t + 1) : Nat) : Int) * noiseCorrSum (2 * t + 1) a b (coneApex t) ≤
        (a - b) * powInt (a + b) (2 * t) * ((4 ^ (2 * t + 1) : Nat) : Int) -
        2 * b * (a - b) * powInt (a + b) (2 * t - 1) * highDegreeEnergy (2 * t + 1) (coneApex t) :=
      (high_degree_spectral_weight_and_strict_noise_decay (2 * r)).2 a b hb0 hba
    have hhd : ((3 * 4 ^ (2 * t) : Nat) : Int) ≤ highDegreeEnergy (2 * t + 1) (coneApex t) :=
      (odd_time_exact_western_influences r).2.2.1
    have hcoef_nn : 0 ≤ 2 * b * (a - b) * powInt (a + b) (2 * t - 1) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (hpow_nn (a + b) _ (by omega))
    have hmul := Int.mul_le_mul_of_nonneg_left hhd hcoef_nn
    have hstep : powInt (a + b) (2 * t) = (a + b) * powInt (a + b) (2 * t - 1) := by
      have : 2 * t = (2 * t - 1) + 1 := by dsimp only [t]; omega
      rw [this]; rfl
    have h4step : ((4 ^ (2 * t + 1) : Nat) : Int) = 4 * ((4 ^ (2 * t) : Nat) : Int) := by
      rw [Nat.pow_succ]; omega
    have h3step : ((3 * 4 ^ (2 * t) : Nat) : Int) = 3 * ((4 ^ (2 * t) : Nat) : Int) := by omega
    rw [h3step] at hmul
    rw [hstep, h4step] at hdec
    let P : Int := powInt (a + b) (2 * t - 1)
    let F : Int := ((4 ^ (2 * t) : Nat) : Int)
    have halg : (a - b) * ((a + b) * P) * (4 * F) - 2 * b * (a - b) * P * (3 * F) =
        2 * (2 * a - b) * (a - b) * P * F := by grind
    dsimp only [P, F] at halg
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have hdec : ((2 ^ (2 * (m + 1) + 1) : Nat) : Int) * noiseCorrSum (2 * (m + 1) + 1) a b (coneApex (m + 1)) ≤
        (a - b) * powInt (a + b) (2 * (m + 1)) * ((4 ^ (2 * (m + 1) + 1) : Nat) : Int) -
        2 * b * (a - b) * powInt (a + b) (2 * (m + 1) - 1) * highDegreeEnergy (2 * (m + 1) + 1) (coneApex (m + 1)) :=
      (high_degree_spectral_weight_and_strict_noise_decay m).2 a b hb0 hba
    have hodd2 : binomMod2 (m + 1) 2 = true := by
      rw [binomMod2_small.2.1]; exact decide_eq_true hmod
    have hhd := (odd_binomial_influence_and_spectral_bounds (m + 1) 2 (by omega) (by omega) hodd2).2.2
    have hhd7 : ((7 * 4 ^ (2 * (m + 1) - 1) : Nat) : Int) ≤ highDegreeEnergy (2 * (m + 1) + 1) (coneApex (m + 1)) := by
      rwa [show 2 ^ (2 + 1) - 1 = 7 by decide, show 2 * (m + 1) + 1 - 2 = 2 * (m + 1) - 1 by omega] at hhd
    have hcoef_nn : 0 ≤ 2 * b * (a - b) * powInt (a + b) (2 * (m + 1) - 1) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (hpow_nn (a + b) _ (by omega))
    have hmul := Int.mul_le_mul_of_nonneg_left hhd7 hcoef_nn
    have hstep : powInt (a + b) (2 * (m + 1)) = (a + b) * powInt (a + b) (2 * (m + 1) - 1) := by
      have : 2 * (m + 1) = (2 * (m + 1) - 1) + 1 := by omega
      rw [this]; rfl
    have h4step : ((4 ^ (2 * (m + 1) + 1) : Nat) : Int) = 16 * ((4 ^ (2 * (m + 1) - 1) : Nat) : Int) := by
      have : 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 := by omega
      rw [this, Nat.pow_add]; omega
    have h7step : ((7 * 4 ^ (2 * (m + 1) - 1) : Nat) : Int) = 7 * ((4 ^ (2 * (m + 1) - 1) : Nat) : Int) := by omega
    rw [h7step] at hmul
    rw [hstep, h4step] at hdec
    let P : Int := powInt (a + b) (2 * (m + 1) - 1)
    let F : Int := ((4 ^ (2 * (m + 1) - 1) : Nat) : Int)
    have halg : (a - b) * ((a + b) * P) * (16 * F) - 2 * b * (a - b) * P * (7 * F) =
        2 * (8 * a + b) * (a - b) * P * F := by grind
    dsimp only [P, F] at halg
    omega

/-! ### 4. Two-Step Western Influence & High-Degree Energy Conservation (All `t ≥ 1`) -/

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

/-- **Sharp all-`t` two-step conservation of western influence and high-degree Walsh energy**:
1. Exact base value `coordInfluence 5 (coneApex 2) ⟨1, _⟩ = 24` (`Inf_1(F_2) = 3/4`).
2. For every `t ≥ 1`, `Inf_1(F_{t+2}) + Inf_1(F_t) ≥ 3/4` (in exact counts:
   `3 * 2 ^ (2 * t + 3) ≤ coordInfluence (2 * t + 5) (coneApex (t + 2)) ⟨1, _⟩ + 16 * coordInfluence (2 * t + 1) (coneApex t) ⟨1, _⟩`).
3. For every `t ≥ 1`, `W^(≥ 2)(F_{t+2}) + W^(≥ 2)(F_t) ≥ 3/4` (in exact integer energy:
   `3 * 4 ^ (2 * t + 4) ≤ highDegreeEnergy (2 * t + 5) (coneApex (t + 2)) + 256 * highDegreeEnergy (2 * t + 1) (coneApex t)`). -/
theorem two_step_western_influence_conservation :
    coordInfluence 5 (coneApex 2) ⟨1, by decide⟩ = 24 ∧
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
          xorRange (t + 2) (fun s => !(evol cu s (-(t : Int) + s))) := by
        have h1 := iterDeriv_oddCoords (t + 2) 0 (by omega) u
        have h2 := derivInt_evol_second_left 0 (t + 2) cu
        dsimp only [westernOddCoords, iterDeriv, oddDerivInt] at h1
        rw [h1, h2]
        refine xorRange_congr (fun s _ => ?_)
        congr 2; omega
      have hd_small : derivAt ⟨1, by omega⟩ (coneApex t) (step2 u) =
          xorRange t (fun s => !(evol cu (s + 2) (-(t : Int) + s + 2))) := by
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
          refine evol_congr s q (fun p h1 h2 => ?_)
          dsimp only [toConf]
          have hb : -(t : Int) ≤ p ∧ p ≤ (t : Int) := by omega
          rw [dite_eq_left hb, hmatch ⟨(p + t).toNat, by omega⟩]
          congr 1; dsimp only; omega
        refine xorRange_congr (fun s hs => ?_)
        congr 1
        have hq : 0 - (t : Int) + s + 2 = -(t : Int) + s + 2 := by omega
        rw [hq]
        exact hevol_agree s (-(t : Int) + s + 2) (by omega) (by omega)
      have hsplit2 := xorRange_append 2 t (fun s => !(evol cu s (-(t : Int) + s)))
      rw [show 2 + t = t + 2 by omega] at hsplit2
      rw [hd_big, hsplit2, hd_small]
      have htail_eq : xorRange t (fun j => !(evol cu (2 + j) (-(t : Int) + ((2 + j : Nat) : Int)))) =
          xorRange t (fun s => !(evol cu (s + 2) (-(t : Int) + s + 2))) := by
        refine xorRange_congr (fun j _ => ?_)
        rw [show 2 + j = j + 2 by omega]
        congr 2; omega
      rw [htail_eq]
      have hhead2 : xorRange 2 (fun s => !(evol cu s (-(t : Int) + s))) =
          (wordBitFin u ⟨3, by omega⟩ || wordBitFin u ⟨4, by omega⟩) := by
        dsimp only [xorRange]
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
        cases xorRange t (fun s => !(evol cu (s + 2) (-(t : Int) + s + 2))) <;> rfl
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
  refine ⟨by decide, hcons, fun t ht => ?_⟩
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

/-! ### 5. Zero-Input (`u = 0`) Sensitivity & Certificate Bounds via Single-Seed Row Popcount -/

private theorem evol_false : ∀ (s : Nat) (q : Int), evol (fun _ => false) s q = false
  | 0, _ => rfl
  | s + 1, q => by
    show rule (evol (fun _ => false) s (q - 1)) (evol (fun _ => false) s q) (evol (fun _ => false) s (q + 1)) = false
    rw [evol_false s, evol_false s, evol_false s]; rfl

private theorem evol_shift (x : Int → Bool) (c : Int) : ∀ (s : Nat) (q : Int),
    evol (fun p => x (p + c)) s q = evol x s (q + c)
  | 0, _ => rfl
  | s + 1, q => by
    show rule (evol (fun p => x (p + c)) s (q - 1)) (evol (fun p => x (p + c)) s q) (evol (fun p => x (p + c)) s (q + 1)) =
         rule (evol x s (q + c - 1)) (evol x s (q + c)) (evol x s (q + c + 1))
    rw [evol_shift x c s (q - 1), evol_shift x c s q, evol_shift x c s (q + 1)]
    congr 1 <;> congr 1 <;> omega

private theorem evol_singleton_eq_cell : ∀ (s : Nat) (q : Int),
    evol (fun p => decide (p = 0)) s q = cell s q
  | 0, q => rfl
  | s + 1, q => by
    show rule (evol (fun p => decide (p = 0)) s (q - 1)) (evol (fun p => decide (p = 0)) s q)
              (evol (fun p => decide (p = 0)) s (q + 1)) =
         rule (cell s (q - 1)) (cell s q) (cell s (q + 1))
    rw [evol_singleton_eq_cell s, evol_singleton_eq_cell s, evol_singleton_eq_cell s]

private theorem cell_left_false : ∀ (s : Nat) (q : Int), q < -(s : Int) → cell s q = false
  | 0, q, h => by dsimp only [cell]; exact decide_eq_false (by omega)
  | s + 1, q, h => by
    show rule (cell s (q - 1)) (cell s q) (cell s (q + 1)) = false
    rw [cell_left_false s (q - 1) (by omega), cell_left_false s q (by omega), cell_left_false s (q + 1) (by omega)]; rfl

private theorem coneApex_zero_eq_false (t : Nat) :
    coneApex t ⟨0, Nat.two_pow_pos (2 * t + 1)⟩ = false := by
  rw [coneApex_eq_evol]
  have hzero : toConf (⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Fin (2 ^ (2 * t + 1))) = fun _ => false := by
    funext p; dsimp only [toConf]
    by_cases h : -(t : Int) ≤ p ∧ p ≤ (t : Int)
    · rw [dite_eq_left h, wordBitFin_zero]
    · rw [dite_eq_right h]
  rw [hzero, evol_false]

private theorem coneApex_flip_zero (t : Nat) (j : Fin (2 * t + 1)) :
    coneApex t (flipCoord j ⟨0, Nat.two_pow_pos (2 * t + 1)⟩) = cell t ((t : Int) - (j.val : Int)) := by
  rw [coneApex_eq_evol, toConf_flipCoord]
  have hconf : flipAt (toConf (⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Fin (2 ^ (2 * t + 1)))) ((j.val : Int) - t) =
      fun p => decide (p + ((t : Int) - (j.val : Int)) = 0) := by
    funext p; dsimp only [flipAt, toConf]
    have h0 : (if h : -(t : Int) ≤ p ∧ p ≤ (t : Int) then
        wordBitFin (⟨0, Nat.two_pow_pos (2 * t + 1)⟩ : Fin (2 ^ (2 * t + 1))) ⟨(p + t).toNat, by omega⟩ else false) = false := by
      by_cases h : -(t : Int) ≤ p ∧ p ≤ (t : Int)
      · rw [dite_eq_left h, wordBitFin_zero]
      · rw [dite_eq_right h]
    rw [h0]
    by_cases hp : p = (j.val : Int) - t
    · rw [ite_eq_left hp, decide_eq_true (by omega)]; rfl
    · rw [ite_eq_right hp, decide_eq_false (by omega)]
  rw [hconf, evol_shift (fun p => decide (p = 0)) ((t : Int) - (j.val : Int)) t 0,
      evol_singleton_eq_cell, Int.zero_add]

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

/-- **Zero-input (`u = 0`) sensitivity & certificate lower bounds via single-seed row popcount**:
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
        (fun j hj => cell_left_false t ((t : Int) - (j : Int)) (by omega))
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

/-! ### 6. Affine / Rule 90 Separation -/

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

/-- **Affine separation**: every affine Boolean function (for instance, linear rules such as Rule 90)
has identically vanishing second-order mixed derivatives and binary coordinate influences `{0, 2 ^ L}`,
contrasting with Rule 30's exact half-influences (`odd_time_exact_western_influences`),
`3/4` influence at `t = 2`, and non-vanishing arbitrary-order mixed derivatives (`western_mixed_derivative_binom`). -/
theorem affine_mixed_derivative_zero_and_influence_binary (L : Nat) (f : Fin (2 ^ L) → Bool)
    (haff : IsAffine L f) :
    (∀ (i j : Fin L) (u : Fin (2 ^ L)), derivAt i (derivAt j f) u = false) ∧
    (∀ j : Fin L, coordInfluence L f j = 0 ∨ coordInfluence L f j = 2 ^ L) := by
  rcases haff with ⟨c, m, hf⟩
  have hderiv : ∀ (j : Fin L) (u : Fin (2 ^ L)), derivAt j f u = m j := by
    intro j u
    dsimp only [derivAt]
    rw [hf (flipCoord j u), hf u]
    have hcancel : ∀ a b : Bool, xor (xor c a) (xor c b) = xor a b := fun a b => by
      cases c <;> cases a <;> cases b <;> rfl
    rw [hcancel, ← xorCoords_xor]
    have hpt : (fun i : Fin L => xor (m i && wordBitFin (flipCoord j u) i) (m i && wordBitFin u i)) =
        fun i => if i = j then m j else false := by
      funext i; rw [wordBitFin_flipCoord]
      by_cases h : i = j
      · subst h; simp; cases m i <;> cases wordBitFin u i <;> rfl
      · simp [h]
    rw [hpt, xorCoords_single j _ (fun i hi => by simp [hi])]; simp
  refine ⟨fun i j u => ?_, fun j => ?_⟩
  · change xor (derivAt j f (flipCoord i u)) (derivAt j f u) = false
    rw [hderiv j (flipCoord i u), hderiv j u]; exact Bool.xor_self _
  · rw [coordInfluence_eq_countPow2_derivAt, countPow2_congr (hderiv j)]
    cases m j
    · exact Or.inl (countPow2_false L)
    · exact Or.inr (countPow2_true L)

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
      (affine_mixed_derivative_zero_and_influence_binary L f haff).1 a b
    have hcomm : iterDeriv (a :: b :: rest) f u = iterDeriv rest (derivAt a (derivAt b f)) u := by
      have h1 : (fun x => derivAt b (iterDeriv rest f) x) = iterDeriv rest (derivAt b f) :=
        funext fun x => (iterDeriv_derivAt_comm rest b f x).symm
      change derivAt a (fun x => derivAt b (iterDeriv rest f) x) u = _
      rw [h1, ← iterDeriv_derivAt_comm rest a (derivAt b f) u]
    rw [hcomm]
    have hfun : derivAt a (derivAt b f) = fun _ => false := funext h2
    rw [hfun, iterDeriv_false]

/-- **Constant-fraction affine nonlinearity of `coneApex t`**:
whenever `1 ≤ k ≤ t` and `binomMod2 t k = true`, `coneApex t` disagrees with every affine Boolean
function `f` on at least `2 ^ (2 * t - k)` of the `2 ^ (2 * t + 1)` inputs:
- for every odd `t = 2 * r + 1` (`k = 1`): at least `2 ^ (2 * t - 1)` inputs (`1/4` of the hypercube,
  sharp at `t = 1`);
- for every `t ≥ 1` (`k = t`): at least `2 ^ t` inputs (matching `Rule30WalshFourier`). -/
theorem coneApex_affine_nonlinearity :
    (∀ (t k : Nat), 1 ≤ k → k ≤ t → binomMod2 t k = true →
      ∀ f : Fin (2 ^ (2 * t + 1)) → Bool, IsAffine (2 * t + 1) f →
        2 ^ (2 * t - k) ≤ countPow2 (2 * t + 1) (fun u => decide (coneApex t u ≠ f u))) ∧
    (∀ (r : Nat) (f : Fin (2 ^ (2 * (2 * r + 1) + 1)) → Bool),
      IsAffine (2 * (2 * r + 1) + 1) f →
        2 ^ (2 * (2 * r + 1) - 1) ≤
          countPow2 (2 * (2 * r + 1) + 1) (fun u => decide (coneApex (2 * r + 1) u ≠ f u))) ∧
    (∀ (t : Nat), 1 ≤ t →
      ∀ f : Fin (2 ^ (2 * t + 1)) → Bool, IsAffine (2 * t + 1) f →
        2 ^ t ≤ countPow2 (2 * t + 1) (fun u => decide (coneApex t u ≠ f u))) := by
  have hmain : ∀ (t k : Nat), 1 ≤ k → k ≤ t → binomMod2 t k = true →
      ∀ f : Fin (2 ^ (2 * t + 1)) → Bool, IsAffine (2 * t + 1) f →
        2 ^ (2 * t - k) ≤ countPow2 (2 * t + 1) (fun u => decide (coneApex t u ≠ f u)) := by
    intro t k hk hkt hodd f haff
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
      rw [iterDeriv_xor, western_mixed_derivative_binom t k hk hkt u, hodd,
          iterDeriv_affine_eq_false f haff S (by omega) u]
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
  refine ⟨hmain, fun r f haff => ?_, fun t ht f haff => ?_⟩
  · have hodd : binomMod2 (2 * r + 1) 1 = true := by
      rw [binomMod2_small.1]; exact decide_eq_true (by omega)
    exact hmain (2 * r + 1) 1 (by omega) (by omega) hodd f haff
  · have hdiag : binomMod2 t t = true := binomMod2_small.2.2 t
    have h := hmain t t ht (Nat.le_refl t) hdiag f haff
    rwa [show 2 * t - t = t by omega] at h

end Ruliology.CellularAutomata.Rule30ConeWesternInfluence
