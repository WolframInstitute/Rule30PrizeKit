module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30PairReadings
public import Ruliology.CellularAutomata.Rule30AffineFactors
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30OverlappingFactors
public import Ruliology.CellularAutomata.Rule30PermutiveFactors

/-!
# All-width, all-lag quadratic local Boolean factor classification of Rule 30

Complete classification of minimal-span Boolean sliding-block observations `PiB 1 Phi` of algebraic
normal form (ANF) degree at most two (`HasDegreeAtMostTwo w Phi`, meaning every third-order
discrete derivative vanishes identically) that admit a local cellular-automaton update `G`
(`Rule30CurtisHedlundShift.OriginLocal r G`) satisfying `∀ x, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)`
for any positive lag `k ≥ 1` and any positive window width `w ≥ 1`.

1. `quadratic_left_closing_imp_left_permutive`: every width-`w` (`w ≥ 1`) Boolean local rule `Phi`
   of ANF degree at most two that depends on coordinate `0` and whose unit-stride sliding-block map
   `PiB 1 Phi` is left-closing is left-permutive (`Rule30PermutiveFactors.IsLeftPermutive w Phi`).
   For `w ≥ 2`, the first-order derivative in coordinate `0` is affine; if it were nonconstant, an
   explicit recursive right-to-left construction produces two distinct configurations agreeing on
   all sites `i ≥ 1` with identical `PiB 1 Phi`-images, without compactness.
2. `quadratic_all_width_all_lag_factor_classification`: for every width `w ≥ 1`, every lag
   `k ≥ 1`, every minimal-span (`Rule30AffineFactors.MinimalSpan`) Boolean rule `Phi` with
   `HasDegreeAtMostTwo w Phi`, and every `G` with `OriginLocal r G` satisfying
   `∀ x, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)`, there exist `t ≤ 1` and `q0 : Bool` with
   `w = 2 * t + 1` and `PiB 1 Phi x i = xor (evol x t (i + t)) q0` for all `x` and `i`.
   Equivalently, the only minimal-span quadratic local Boolean factors of any positive iterate of
   Rule 30 are the width-1 projections `x i ⊕ q0` (`t = 0`) and the width-3 shifted one-step
   iterates `evol x 1 (i + 1) ⊕ q0` (`t = 1`).
3. `shifted_iterate_le_one_is_quadratic_factor`: converse witnessing that for every `t ≤ 1`, every
   lag `k`, and every `q0 : Bool`, the shifted iterate `xor (evol x t (i + t)) q0` is realized by a
   width-`(2 * t + 1)` minimal-span rule of ANF degree at most two admitting a local update `G`
   with `OriginLocal k G` satisfying `∀ x, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)`.

Relation to existing catalog modules: `Rule30OverlappingFactors.left_closing` supplies
left-closingness for every nonconstant exact factor of `evol · k` (`k ≥ 1`);
`Rule30PermutiveFactors.permutive_all_lag_classification` then reduces every left-permutive local
factor of width `w ≥ 2` to `xor (evol x t (i + t)) q0` (`t ≥ 1`, where `IsLeftPermutive` concerns
the observation map `Phi` rather than Rule 30's own left-permutivity used for retrodiction in
`Rule30EntropicBorders` and `Rule30Emulation`); and an explicit three-bit finite-state witness on
the rightmost three inputs `(2t - 2, 2t - 1, 2t)` (using the moving frame `Rule30PairReadings.frame`,
`A`, and `step`) rules out `t ≥ 2` (consistent with
`Rule30AlgebraicDegree.rule30_exact_anf_degree_all_n`, which establishes exact ANF degree `2t - 1`
for `t ≥ 2`).

These results concern arbitrary bi-infinite Rule 30 configurations and make no claim about
Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30QuadraticFactors
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Jen (rule)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30PairReadings (A frame step)
open Ruliology.CellularAutomata.Rule30AffineFactors (PiB MinimalSpan)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (OriginLocal)
open Ruliology.CellularAutomata.Rule30OverlappingFactors
  (Row strip Same jump Exact Nonconstant left_closing length_strip get_strip)
open Ruliology.CellularAutomata.Rule30PermutiveFactors
  (IsLeftPermutive permutive_all_lag_classification shifted_iterate_is_local_factor)

/-! ## Section 1: Discrete Boolean derivatives and ANF degree at most two -/

/-- Flip coordinate `i` of a width-`w` Boolean vector `u`. -/
def flipAtFin (w : Nat) (i : Fin w) (u : Fin w → Bool) : Fin w → Bool :=
  fun j => if j = i then !(u j) else u j

/-- First-order discrete Boolean derivative of `Phi` in coordinate `i`. -/
def boolDeriv (w : Nat) (i : Fin w) (Phi : (Fin w → Bool) → Bool) (u : Fin w → Bool) : Bool :=
  xor (Phi u) (Phi (flipAtFin w i u))

/-- A width-`w` Boolean rule `Phi` has algebraic normal form (ANF) degree at most two if every
third-order discrete Boolean derivative over distinct coordinates `i1 < i2 < i3` vanishes
identically. -/
def HasDegreeAtMostTwo (w : Nat) (Phi : (Fin w → Bool) → Bool) : Prop :=
  ∀ (i1 i2 i3 : Fin w), i1.val < i2.val → i2.val < i3.val →
    ∀ u : Fin w → Bool,
      boolDeriv w i1 (boolDeriv w i2 (boolDeriv w i3 Phi)) u = false

private def xorList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorList bs)

private def leftDeriv (w : Nat) (Phi : (Fin w → Bool) → Bool) (z : Fin (w - 1) → Bool) : Bool :=
  xor (Phi (fun j => if _ : j.val = 0 then false else z ⟨j.val - 1, by omega⟩))
      (Phi (fun j => if _ : j.val = 0 then true  else z ⟨j.val - 1, by omega⟩))

private theorem flipAtFin_self (w : Nat) (i : Fin w) (u : Fin w → Bool) :
    flipAtFin w i (flipAtFin w i u) = u := by
  funext j
  unfold flipAtFin
  by_cases h : j = i
  · subst h; simp
  · simp [h]

private theorem flipAtFin_comm (w : Nat) (i1 i2 : Fin w) (u : Fin w → Bool) :
    flipAtFin w i1 (flipAtFin w i2 u) = flipAtFin w i2 (flipAtFin w i1 u) := by
  funext j
  unfold flipAtFin
  by_cases h1 : j = i1
  · subst h1
    by_cases h2 : j = i2
    · subst h2; simp
    · simp [h2]
  · by_cases h2 : j = i2
    · subst h2; simp [h1]
    · simp [h1, h2]

private theorem boolDeriv_flip_self (w : Nat) (i : Fin w) (Phi : (Fin w → Bool) → Bool)
    (u : Fin w → Bool) :
    boolDeriv w i Phi (flipAtFin w i u) = boolDeriv w i Phi u := by
  unfold boolDeriv
  rw [flipAtFin_self, Bool.xor_comm]

private theorem boolDeriv_comm (w : Nat) (i1 i2 : Fin w) (Phi : (Fin w → Bool) → Bool)
    (u : Fin w → Bool) :
    boolDeriv w i1 (boolDeriv w i2 Phi) u = boolDeriv w i2 (boolDeriv w i1 Phi) u := by
  unfold boolDeriv
  rw [flipAtFin_comm w i2 i1 u]
  cases Phi u <;> cases Phi (flipAtFin w i2 u) <;> cases Phi (flipAtFin w i1 u) <;>
    cases Phi (flipAtFin w i1 (flipAtFin w i2 u)) <;> rfl

private theorem boolDeriv_leftDeriv_eq {w : Nat} (hw : 2 ≤ w)
    (Phi : (Fin w → Bool) → Bool) (j : Fin (w - 1)) (z : Fin (w - 1) → Bool) :
    boolDeriv (w - 1) j (leftDeriv w Phi) z =
      boolDeriv w ⟨0, by omega⟩ (boolDeriv w ⟨j.val + 1, by omega⟩ Phi)
        (fun k => if _ : k.val = 0 then false else z ⟨k.val - 1, by omega⟩) := by
  let ext : Bool → (Fin (w - 1) → Bool) → (Fin w → Bool) :=
    fun b v k => if _ : k.val = 0 then b else v ⟨k.val - 1, by omega⟩
  have hf0 : flipAtFin w ⟨0, by omega⟩ (ext false z) = ext true z := by
    funext k; unfold flipAtFin ext
    by_cases hk : k.val = 0
    · have hk' : k = ⟨0, by omega⟩ := Fin.ext hk
      simp [hk']
    · have hk' : k ≠ ⟨0, by omega⟩ := fun h => hk (congrArg Fin.val h)
      simp [hk, hk']
  have hfj : ∀ b : Bool,
      flipAtFin w ⟨j.val + 1, by omega⟩ (ext b z) = ext b (flipAtFin (w - 1) j z) := by
    intro b; funext k; unfold flipAtFin ext
    by_cases hk : k.val = 0
    · have hk' : k ≠ ⟨j.val + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp [hk, hk']
    · by_cases hkj : k.val = j.val + 1
      · have hk1 : k = ⟨j.val + 1, by omega⟩ := Fin.ext hkj
        have hk2 : (⟨k.val - 1, by omega⟩ : Fin (w - 1)) = j := Fin.ext (by dsimp only; omega)
        simp [hk1]
      · have hk1 : k ≠ ⟨j.val + 1, by omega⟩ := fun h => hkj (congrArg Fin.val h)
        have hk2 : (⟨k.val - 1, by omega⟩ : Fin (w - 1)) ≠ j := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        simp [hk, hk1, hk2]
  unfold boolDeriv leftDeriv
  change xor (xor (Phi (ext false z)) (Phi (ext true z)))
             (xor (Phi (ext false (flipAtFin (w - 1) j z))) (Phi (ext true (flipAtFin (w - 1) j z)))) =
         xor (xor (Phi (ext false z)) (Phi (flipAtFin w ⟨j.val + 1, by omega⟩ (ext false z))))
             (xor (Phi (flipAtFin w ⟨0, by omega⟩ (ext false z)))
                  (Phi (flipAtFin w ⟨j.val + 1, by omega⟩ (flipAtFin w ⟨0, by omega⟩ (ext false z)))))
  rw [hf0, hfj false, hfj true]
  cases Phi (ext false z) <;> cases Phi (ext true z) <;>
    cases Phi (ext false (flipAtFin (w - 1) j z)) <;>
    cases Phi (ext true (flipAtFin (w - 1) j z)) <;> rfl

private theorem leftDeriv_affine_of_hasDegreeAtMostTwo
    (w : Nat) (hw : 2 ≤ w) (Phi : (Fin w → Bool) → Bool)
    (hDeg : HasDegreeAtMostTwo w Phi) :
    let c0 := leftDeriv w Phi (fun _ => false)
    let s : Fin (w - 1) → Bool := fun j => xor c0 (leftDeriv w Phi (flipAtFin (w - 1) j (fun _ => false)))
    ∀ z : Fin (w - 1) → Bool,
      leftDeriv w Phi z = xor c0 (xorList ((List.finRange (w - 1)).map fun j => s j && z j)) := by
  intro c0 s
  have h2deriv : ∀ (j1 j2 : Fin (w - 1)), j1 ≠ j2 → ∀ z : Fin (w - 1) → Bool,
      boolDeriv (w - 1) j1 (boolDeriv (w - 1) j2 (leftDeriv w Phi)) z = false := by
    intro j1 j2 hne z
    have hlt_or : j1.val < j2.val ∨ j2.val < j1.val := by
      have : j1.val ≠ j2.val := fun h => hne (Fin.ext h)
      omega
    have hcase : ∀ (a b : Fin (w - 1)), a.val < b.val → ∀ v : Fin (w - 1) → Bool,
        boolDeriv (w - 1) a (boolDeriv (w - 1) b (leftDeriv w Phi)) v = false := by
      intro a b hab v
      have hbd : boolDeriv (w - 1) a (boolDeriv (w - 1) b (leftDeriv w Phi)) v =
          xor (boolDeriv (w - 1) b (leftDeriv w Phi) v)
              (boolDeriv (w - 1) b (leftDeriv w Phi) (flipAtFin (w - 1) a v)) := rfl
      rw [hbd, boolDeriv_leftDeriv_eq hw Phi b v,
          boolDeriv_leftDeriv_eq hw Phi b (flipAtFin (w - 1) a v)]
      let ext : (Fin (w - 1) → Bool) → (Fin w → Bool) :=
        fun u k => if _ : k.val = 0 then false else u ⟨k.val - 1, by omega⟩
      have hfa : ext (flipAtFin (w - 1) a v) = flipAtFin w ⟨a.val + 1, by omega⟩ (ext v) := by
        funext k; unfold flipAtFin ext
        by_cases hk : k.val = 0
        · have hk' : k ≠ ⟨a.val + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [hk, hk']
        · by_cases hka : k.val = a.val + 1
          · have hk1 : k = ⟨a.val + 1, by omega⟩ := Fin.ext hka
            simp [hk1]
          · have hk1 : k ≠ ⟨a.val + 1, by omega⟩ := fun h => hka (congrArg Fin.val h)
            have hk2 : (⟨k.val - 1, by omega⟩ : Fin (w - 1)) ≠ a := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp [hk, hk1, hk2]
      change xor (boolDeriv w ⟨0, by omega⟩ (boolDeriv w ⟨b.val + 1, by omega⟩ Phi) (ext v))
                 (boolDeriv w ⟨0, by omega⟩ (boolDeriv w ⟨b.val + 1, by omega⟩ Phi)
                   (ext (flipAtFin (w - 1) a v))) = false
      rw [hfa]
      change boolDeriv w ⟨a.val + 1, by omega⟩
        (boolDeriv w ⟨0, by omega⟩ (boolDeriv w ⟨b.val + 1, by omega⟩ Phi)) (ext v) = false
      rw [boolDeriv_comm w ⟨a.val + 1, by omega⟩ ⟨0, by omega⟩]
      exact hDeg ⟨0, by omega⟩ ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (ext v)
    rcases hlt_or with hlt | hgt
    · exact hcase j1 j2 hlt z
    · rw [boolDeriv_comm]
      exact hcase j2 j1 hgt z
  have hconst_deriv : ∀ (j : Fin (w - 1)) (z : Fin (w - 1) → Bool),
      boolDeriv (w - 1) j (leftDeriv w Phi) z = s j := by
    intro j z
    have hflip_inv : ∀ (k : Fin (w - 1)) (v : Fin (w - 1) → Bool),
        boolDeriv (w - 1) j (leftDeriv w Phi) (flipAtFin (w - 1) k v) =
        boolDeriv (w - 1) j (leftDeriv w Phi) v := by
      intro k v
      by_cases hkj : k = j
      · subst hkj; exact boolDeriv_flip_self (w - 1) k (leftDeriv w Phi) v
      · have h0 := h2deriv k j hkj v
        change xor (boolDeriv (w - 1) j (leftDeriv w Phi) v)
                   (boolDeriv (w - 1) j (leftDeriv w Phi) (flipAtFin (w - 1) k v)) = false at h0
        cases h1 : boolDeriv (w - 1) j (leftDeriv w Phi) v <;>
          cases h2 : boolDeriv (w - 1) j (leftDeriv w Phi) (flipAtFin (w - 1) k v)
        · rfl
        · rw [h1, h2] at h0; cases h0
        · rw [h1, h2] at h0; cases h0
        · rfl
    let zeroPrefix : Nat → (Fin (w - 1) → Bool) → (Fin (w - 1) → Bool) :=
      fun n v k => if k.val < n then false else v k
    have hzp : ∀ (n : Nat), n ≤ w - 1 →
        boolDeriv (w - 1) j (leftDeriv w Phi) (zeroPrefix n z) =
        boolDeriv (w - 1) j (leftDeriv w Phi) z := by
      intro n hn
      induction n with
      | zero =>
        have : zeroPrefix 0 z = z := by funext k; simp [zeroPrefix]
        rw [this]
      | succ n ih =>
        have hstep : zeroPrefix (n + 1) z =
            if z ⟨n, by omega⟩ then flipAtFin (w - 1) ⟨n, by omega⟩ (zeroPrefix n z)
            else zeroPrefix n z := by
          funext k
          unfold zeroPrefix flipAtFin
          by_cases hk : k.val = n
          · have hkeq : k = ⟨n, by omega⟩ := Fin.ext hk
            rw [hkeq]
            cases hz : z ⟨n, by omega⟩ <;> simp [hz]
          · by_cases hlt : k.val < n
            · have hne : k ≠ ⟨n, by omega⟩ := fun h => hk (congrArg Fin.val h)
              have hlt' : k.val < n + 1 := by omega
              cases z ⟨n, by omega⟩ <;> simp [hlt, hlt', hne]
            · have hne : k ≠ ⟨n, by omega⟩ := fun h => hk (congrArg Fin.val h)
              have hge' : ¬ k.val < n + 1 := by omega
              cases z ⟨n, by omega⟩ <;> simp [hlt, hge', hne]
        rw [hstep]
        cases z ⟨n, by omega⟩
        · exact ih (by omega)
        · simp only [↓reduceIte]
          rw [hflip_inv ⟨n, by omega⟩ (zeroPrefix n z)]
          exact ih (by omega)
    have hfull : zeroPrefix (w - 1) z = fun _ => false := by
      funext k; simp [zeroPrefix, k.isLt]
    have h0 := hzp (w - 1) (Nat.le_refl _)
    rw [hfull] at h0
    rw [← h0]
    rfl
  intro z
  let keepPrefix : Nat → (Fin (w - 1) → Bool) := fun n k => if k.val < n then z k else false
  have hkeep : ∀ (n : Nat), n ≤ w - 1 →
      leftDeriv w Phi (keepPrefix n) =
      xor c0 (xorList (((List.finRange (w - 1)).take n).map fun j => s j && z j)) := by
    intro n hn
    induction n with
    | zero =>
      have : keepPrefix 0 = fun _ => false := by funext k; simp [keepPrefix]
      rw [this]; simp [xorList, c0]
    | succ n ih =>
      have htake : (List.finRange (w - 1)).take (n + 1) =
          (List.finRange (w - 1)).take n ++ [⟨n, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro idx hi1 hi2
          by_cases hlt : idx < n
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hidx : idx = n := by simp at hi1; omega
            rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
            simp [hidx, show min n (w - 1) = n by omega]
      have hxor_append : ∀ xs ys : List Bool, xorList (xs ++ ys) = xor (xorList xs) (xorList ys) := by
        intro xs ys; induction xs with | nil => simp [xorList] | cons a xs ixs => simp [xorList, ixs]
      rw [htake, List.map_append, hxor_append]
      simp only [List.map_singleton, xorList, Bool.xor_false]
      have hkp : keepPrefix (n + 1) =
          if z ⟨n, by omega⟩ then flipAtFin (w - 1) ⟨n, by omega⟩ (keepPrefix n)
          else keepPrefix n := by
        funext k; unfold keepPrefix flipAtFin
        by_cases hk : k.val = n
        · have hkeq : k = ⟨n, by omega⟩ := Fin.ext hk
          rw [hkeq]
          cases z ⟨n, by omega⟩ <;> simp
        · by_cases hlt : k.val < n
          · have hne : k ≠ ⟨n, by omega⟩ := fun h => hk (congrArg Fin.val h)
            have hlt' : k.val < n + 1 := by omega
            cases z ⟨n, by omega⟩ <;> simp [hlt, hlt', hne]
          · have hne : k ≠ ⟨n, by omega⟩ := fun h => hk (congrArg Fin.val h)
            have hge' : ¬ k.val < n + 1 := by omega
            cases z ⟨n, by omega⟩ <;> simp [hlt, hge', hne]
      rw [hkp]
      cases hzn : z ⟨n, by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.xor_false]
        exact ih (by omega)
      · simp only [↓reduceIte, Bool.and_true]
        have hder := hconst_deriv ⟨n, by omega⟩ (keepPrefix n)
        unfold boolDeriv at hder
        have hstep : leftDeriv w Phi (flipAtFin (w - 1) ⟨n, by omega⟩ (keepPrefix n)) =
            xor (leftDeriv w Phi (keepPrefix n)) (s ⟨n, by omega⟩) := by
          rw [← hder]
          cases leftDeriv w Phi (keepPrefix n) <;>
            cases leftDeriv w Phi (flipAtFin (w - 1) ⟨n, by omega⟩ (keepPrefix n)) <;> rfl
        rw [hstep, ih (by omega), Bool.xor_assoc]
  have hfull : keepPrefix (w - 1) = z := by
    funext k; simp [keepPrefix, k.isLt]
  have htake_all : (List.finRange (w - 1)).take (w - 1) = List.finRange (w - 1) := by
    conv => lhs; arg 1; rw [← List.length_finRange (n := w - 1)]
    exact List.take_length
  have hres := hkeep (w - 1) (Nat.le_refl _)
  rw [hfull, htake_all] at hres
  exact hres

/-! ## Section 2: Quadratic left-closing implies left-permutive -/

private theorem exists_min_fin {n : Nat} (f : Fin n → Bool) (hex : ∃ j : Fin n, f j = true) :
    ∃ j0 : Fin n, f j0 = true ∧ ∀ j : Fin n, j.val < j0.val → f j = false := by
  suffices h : ∀ k : Nat, (∃ j : Fin n, j.val < k ∧ f j = true) →
      ∃ j0 : Fin n, f j0 = true ∧ ∀ j : Fin n, j.val < j0.val → f j = false by
    obtain ⟨j, hj⟩ := hex
    exact h n ⟨j, j.isLt, hj⟩
  intro k
  induction k with
  | zero => rintro ⟨_, hlt, _⟩; omega
  | succ k ih =>
    rintro ⟨j, hjlt, hj⟩
    by_cases hex' : ∃ j' : Fin n, j'.val < k ∧ f j' = true
    · exact ih hex'
    · refine ⟨j, hj, ?_⟩
      intro j' hj'
      have hlt_k : j'.val < k := by omega
      cases hfj' : f j'
      · rfl
      · exact False.elim (hex' ⟨j', hlt_k, hfj'⟩)

private def quadPosRow (m : Nat) (c0 : Bool) (Ttail : Row → Int → Bool) : Nat → Row
  | 0, i => if i = (m : Int) then c0 else false
  | d + 1, i =>
    let prev := quadPosRow m c0 Ttail d
    if i = ((m - (d + 1) : Nat) : Int) then
      xor true (xor c0 (Ttail prev (i - (m : Int))))
    else prev i

private def quadBuildPair (m : Nat) (c0 : Bool) (Ttail Qwin Lwin : Row → Int → Bool)
    (basePos : Row) : Nat → Row × Row
  | 0 =>
    (fun i => if i = 0 then false else basePos i,
     fun i => if i = 0 then true  else basePos i)
  | n + 1 =>
    let (px, py) := quadBuildPair m c0 Ttail Qwin Lwin basePos n
    let k : Int := -1 - (n : Int)
    let lx := Lwin px k
    let ly := Lwin py k
    let delta := xor (Qwin px k) (Qwin py k)
    let (xk, yk) : Bool × Bool :=
      if lx && ly then
        let xval := xor true (xor c0 (Ttail px (k - (m : Int))))
        (xval, xor xval delta)
      else if lx then
        (delta, xor true (xor c0 (Ttail py (k - (m : Int)))))
      else
        (xor true (xor c0 (Ttail px (k - (m : Int)))), delta)
    (fun i => if i = k then xk else px i,
     fun i => if i = k then yk else py i)

/-- Every width-`w` (`w ≥ 1`) Boolean rule `Phi` of ANF degree at most two (`HasDegreeAtMostTwo`)
that depends on coordinate `0` and whose unit-stride sliding-block map `PiB 1 Phi` is left-closing
is left-permutive (`Rule30PermutiveFactors.IsLeftPermutive w Phi`). -/
theorem quadratic_left_closing_imp_left_permutive
    (w : Nat) (hw : 1 ≤ w)
    (Phi : (Fin w → Bool) → Bool)
    (hDeg : HasDegreeAtMostTwo w Phi)
    (hDep0 : ∃ u1 u2 : Fin w → Bool,
      (∀ j : Fin w, j.val ≠ 0 → u1 j = u2 j) ∧ Phi u1 ≠ Phi u2)
    (hLC : ∀ x y : Int → Bool, PiB 1 Phi x = PiB 1 Phi y →
      (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y) :
    IsLeftPermutive w Phi := by
  by_cases hw1 : w = 1
  · subst hw1
    refine ⟨by omega, ?_⟩
    intro v1 v2 _ hvdiff
    obtain ⟨u1, u2, _, hune⟩ := hDep0
    have hpair : ∀ a b : Fin 1 → Bool, a ⟨0, by omega⟩ ≠ b ⟨0, by omega⟩ →
        (a = u1 ∧ b = u2) ∨ (a = u2 ∧ b = u1) := by
      intro a b hab
      have hu_diff : u1 ⟨0, by omega⟩ ≠ u2 ⟨0, by omega⟩ := by
        intro heq
        apply hune
        congr 1; funext j
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hj0, heq]
      have hfun : ∀ p q : Fin 1 → Bool, p ⟨0, by omega⟩ = q ⟨0, by omega⟩ → p = q := by
        intro p q hpq; funext j
        have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
        rw [hj0, hpq]
      cases ha : a ⟨0, by omega⟩ <;> cases hb : b ⟨0, by omega⟩
      · exact absurd (by rw [ha, hb]) hab
      · cases hu1 : u1 ⟨0, by omega⟩ <;> cases hu2 : u2 ⟨0, by omega⟩
        · exact absurd (by rw [hu1, hu2]) hu_diff
        · exact Or.inl ⟨hfun a u1 (by rw [ha, hu1]), hfun b u2 (by rw [hb, hu2])⟩
        · exact Or.inr ⟨hfun a u2 (by rw [ha, hu2]), hfun b u1 (by rw [hb, hu1])⟩
        · exact absurd (by rw [hu1, hu2]) hu_diff
      · cases hu1 : u1 ⟨0, by omega⟩ <;> cases hu2 : u2 ⟨0, by omega⟩
        · exact absurd (by rw [hu1, hu2]) hu_diff
        · exact Or.inr ⟨hfun a u2 (by rw [ha, hu2]), hfun b u1 (by rw [hb, hu1])⟩
        · exact Or.inl ⟨hfun a u1 (by rw [ha, hu1]), hfun b u2 (by rw [hb, hu2])⟩
        · exact absurd (by rw [hu1, hu2]) hu_diff
      · exact absurd (by rw [ha, hb]) hab
    rcases hpair v1 v2 hvdiff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hune
    · exact Ne.symm hune
  have hw2 : 2 ≤ w := by omega
  suffices hall : ∀ z : Fin (w - 1) → Bool, leftDeriv w Phi z = true by
    refine ⟨hw, ?_⟩
    intro u1 u2 htail hdiff0
    let z : Fin (w - 1) → Bool := fun j => u1 ⟨j.val + 1, by omega⟩
    have hu1 : u1 = fun j => if _ : j.val = 0 then u1 ⟨0, by omega⟩ else z ⟨j.val - 1, by omega⟩ := by
      funext j
      by_cases hj : j.val = 0
      · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj
        simp only [hj, ↓reduceDIte]; rw [h0]
      · simp only [hj, ↓reduceDIte, z]
        congr 1; exact Fin.ext (by dsimp only; omega)
    have hu2 : u2 = fun j => if _ : j.val = 0 then u2 ⟨0, by omega⟩ else z ⟨j.val - 1, by omega⟩ := by
      funext j
      by_cases hj : j.val = 0
      · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj
        simp only [hj, ↓reduceDIte]; rw [h0]
      · simp only [hj, ↓reduceDIte, z]
        have h := htail j hj
        rw [← h]
        congr 1; exact Fin.ext (by dsimp only; omega)
    have hld := hall z
    unfold leftDeriv at hld
    rw [hu1, hu2]
    cases h01 : u1 ⟨0, by omega⟩ <;> cases h02 : u2 ⟨0, by omega⟩
    · exact False.elim (hdiff0 (by rw [h01, h02]))
    · intro heq; simp only [h01, h02] at heq; rw [heq, Bool.xor_self] at hld; cases hld
    · intro heq; simp only [h01, h02] at heq; rw [heq, Bool.xor_self] at hld; cases hld
    · exact False.elim (hdiff0 (by rw [h01, h02]))
  apply Classical.byContradiction
  intro hnot
  have hbad : ∃ zBad : Fin (w - 1) → Bool, leftDeriv w Phi zBad = false := by
    apply Classical.byContradiction
    intro h
    apply hnot
    intro z
    cases hz : leftDeriv w Phi z
    · exact False.elim (h ⟨z, hz⟩)
    · rfl
  obtain ⟨zBad, hzBad⟩ := hbad
  let c0 := leftDeriv w Phi (fun _ => false)
  let s : Fin (w - 1) → Bool := fun j => xor c0 (leftDeriv w Phi (flipAtFin (w - 1) j (fun _ => false)))
  have haff : ∀ z : Fin (w - 1) → Bool,
      leftDeriv w Phi z = xor c0 (xorList ((List.finRange (w - 1)).map fun j => s j && z j)) :=
    leftDeriv_affine_of_hasDegreeAtMostTwo w hw2 Phi hDeg
  have hex_s : ∃ j : Fin (w - 1), s j = true := by
    apply Classical.byContradiction
    intro hno
    have hs_zero : ∀ j : Fin (w - 1), s j = false := fun j => by
      cases hsj : s j
      · rfl
      · exact False.elim (hno ⟨j, hsj⟩)
    have hconst : ∀ z : Fin (w - 1) → Bool, leftDeriv w Phi z = c0 := by
      intro z
      rw [haff z]
      have hz : ∀ (L : List (Fin (w - 1))), xorList (L.map fun j => s j && z j) = false := by
        intro L; induction L with
        | nil => rfl
        | cons a L ih => simp only [List.map_cons, xorList, hs_zero a, Bool.false_and, Bool.false_xor]; exact ih
      rw [hz, Bool.xor_false]
    have hc0_false : c0 = false := by rw [← hconst zBad, hzBad]
    obtain ⟨u1, u2, htail, hne⟩ := hDep0
    have hu2_eq : u2 = flipAtFin w ⟨0, by omega⟩ u1 := by
      funext j; unfold flipAtFin
      by_cases hj : j = ⟨0, by omega⟩
      · subst hj
        simp only [↓reduceIte]
        cases h1 : u1 ⟨0, by omega⟩ <;> cases h2 : u2 ⟨0, by omega⟩
        · have heq : u1 = u2 := by
            funext k'
            by_cases hk0 : k'.val = 0
            · have hk' : k' = ⟨0, by omega⟩ := Fin.ext hk0; rw [hk', h1, h2]
            · exact htail k' hk0
          exact False.elim (hne (congrArg Phi heq))
        · rfl
        · rfl
        · have heq : u1 = u2 := by
            funext k'
            by_cases hk0 : k'.val = 0
            · have hk' : k' = ⟨0, by omega⟩ := Fin.ext hk0; rw [hk', h1, h2]
            · exact htail k' hk0
          exact False.elim (hne (congrArg Phi heq))
      · simp only [hj, ↓reduceIte]
        exact (htail j (fun h => hj (Fin.ext h))).symm
    have hbd_true : boolDeriv w ⟨0, by omega⟩ Phi u1 = true := by
      unfold boolDeriv
      rw [← hu2_eq]
      cases h1 : Phi u1 <;> cases h2 : Phi u2 <;> simp_all
    let z0 : Fin (w - 1) → Bool := fun j => u1 ⟨j.val + 1, by omega⟩
    have hld0 : leftDeriv w Phi z0 = boolDeriv w ⟨0, by omega⟩ Phi u1 := by
      unfold leftDeriv boolDeriv
      have h1 : (fun j : Fin w => if _ : j.val = 0 then false else z0 ⟨j.val - 1, by omega⟩) =
          if u1 ⟨0, by omega⟩ then flipAtFin w ⟨0, by omega⟩ u1 else u1 := by
        funext j; unfold flipAtFin z0
        by_cases hj : j.val = 0
        · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj
          simp only [hj, ↓reduceDIte]; rw [h0]
          cases hu : u1 ⟨0, by omega⟩ <;> simp [hu]
        · have hne' : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
          have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin w) = j := Fin.ext (by dsimp only; omega)
          cases u1 ⟨0, by omega⟩ <;> simp [hj, hne', hfin]
      have h2 : (fun j : Fin w => if _ : j.val = 0 then true else z0 ⟨j.val - 1, by omega⟩) =
          if u1 ⟨0, by omega⟩ then u1 else flipAtFin w ⟨0, by omega⟩ u1 := by
        funext j; unfold flipAtFin z0
        by_cases hj : j.val = 0
        · have h0 : j = ⟨0, by omega⟩ := Fin.ext hj
          simp only [hj, ↓reduceDIte]; rw [h0]
          cases hu : u1 ⟨0, by omega⟩ <;> simp [hu]
        · have hne' : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
          have hfin : (⟨j.val - 1 + 1, by omega⟩ : Fin w) = j := Fin.ext (by dsimp only; omega)
          cases u1 ⟨0, by omega⟩ <;> simp [hj, hne', hfin]
      rw [h1, h2]
      cases u1 ⟨0, by omega⟩
      · simp
      · simp [Bool.xor_comm]
    rw [hconst z0, hc0_false, hbd_true] at hld0
    cases hld0
  obtain ⟨j0, hj0_true, hj0_min⟩ := exists_min_fin s hex_s
  let m : Nat := j0.val + 1
  have hm1 : 1 ≤ m := by omega
  have hmw : m ≤ w - 1 := by omega
  let Ttail : (Int → Bool) → Int → Bool := fun r k =>
    xorList ((List.finRange (w - 1)).map fun j =>
      if m ≤ j.val then s j && r (k + ((j.val + 1 : Nat) : Int)) else false)
  let Qwin : (Int → Bool) → Int → Bool := fun r k =>
    Phi (fun j => if _ : j.val = 0 then false else r (k + (j.val : Int)))
  let Lwin : (Int → Bool) → Int → Bool := fun r k =>
    leftDeriv w Phi (fun j => r (k + ((j.val + 1 : Nat) : Int)))
  have hLwin_eq : ∀ (r : Int → Bool) (k : Int),
      Lwin r k = xor c0 (xor (r (k + (m : Int))) (Ttail r k)) := by
    intro r k
    dsimp only [Lwin, Ttail]
    rw [haff]
    congr 1
    have hsplit_fin : ∀ (f : Fin (w - 1) → Bool),
        (∀ j : Fin (w - 1), j.val < j0.val → f j = false) →
        xorList ((List.finRange (w - 1)).map f) =
        xor (f j0) (xorList ((List.finRange (w - 1)).map fun j => if m ≤ j.val then f j else false)) := by
      intro f hf0
      have hgen : ∀ (L : List (Fin (w - 1))), L.Nodup → j0 ∈ L →
          (∀ j ∈ L, j.val < j0.val → f j = false) →
          xorList (L.map f) = xor (f j0) (xorList (L.map fun j => if m ≤ j.val then f j else false)) := by
        intro L
        induction L with
        | nil => intro _ hmem; cases hmem
        | cons a L ih =>
          intro hnd hmem hlt0
          rw [List.nodup_cons] at hnd
          simp only [List.mem_cons] at hmem
          simp only [List.map_cons, xorList]
          rcases hmem with rfl | hmemL
          · have hnotm : ¬ m ≤ j0.val := by omega
            simp only [hnotm, ↓reduceIte, Bool.false_xor]
            congr 1
            apply congrArg xorList
            apply List.map_congr_left
            intro j hjL
            have hj_ne : j ≠ j0 := fun h => hnd.1 (h ▸ hjL)
            by_cases hjm : m ≤ j.val
            · simp [hjm]
            · have hltj : j.val < j0.val := by
                have : j.val ≠ j0.val := fun h => hj_ne (Fin.ext h)
                omega
              simp [hjm, hlt0 j (List.mem_cons_of_mem _ hjL) hltj]
          · have ha_ne : a ≠ j0 := fun h => hnd.1 (h ▸ hmemL)
            rw [ih hnd.2 hmemL (fun j hj => hlt0 j (List.mem_cons_of_mem _ hj))]
            by_cases ham : m ≤ a.val
            · simp only [ham, ↓reduceIte]
              cases f a <;> cases f j0 <;>
                cases xorList (L.map fun j => if m ≤ j.val then f j else false) <;> rfl
            · have hlta : a.val < j0.val := by
                have : a.val ≠ j0.val := fun h => ha_ne (Fin.ext h)
                omega
              simp [ham, hlt0 a (List.mem_cons_self ..) hlta]
      exact hgen (List.finRange (w - 1)) (List.nodup_finRange (w - 1)) (List.mem_finRange j0)
        (fun j _ hj => hf0 j hj)
    have hres := hsplit_fin (fun j => s j && r (k + ((j.val + 1 : Nat) : Int)))
      (fun j hj => by rw [hj0_min j hj, Bool.false_and])
    rw [hres, hj0_true, Bool.true_and]
  have hPhi_eq : ∀ (r : Int → Bool) (k : Int),
      Phi (fun j => r (k + (j.val : Int))) = xor (Qwin r k) (r k && Lwin r k) := by
    intro r k
    dsimp only [Qwin, Lwin, leftDeriv]
    cases hrk : r k
    · simp only [Bool.false_and, Bool.xor_false]
      congr 1; funext j
      by_cases hj : j.val = 0
      · simp [hj, hrk]
      · simp [hj]
    · simp only [Bool.true_and]
      have htrue : (fun j : Fin w => r (k + (j.val : Int))) =
          (fun j : Fin w => if _ : j.val = 0 then true else r (k + (((j.val - 1) + 1 : Nat) : Int))) := by
        funext j
        by_cases hj : j.val = 0
        · simp [hj, hrk]
        · simp only [hj, ↓reduceDIte]
          congr 1; omega
      have hfalse : (fun j : Fin w => if _ : j.val = 0 then false else r (k + (j.val : Int))) =
          (fun j : Fin w => if _ : j.val = 0 then false else r (k + (((j.val - 1) + 1 : Nat) : Int))) := by
        funext j
        by_cases hj : j.val = 0
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          congr 1; omega
      rw [htrue, hfalse]
      cases Phi (fun j : Fin w => if _ : j.val = 0 then false else r (k + (((j.val - 1) + 1 : Nat) : Int))) <;>
        cases Phi (fun j : Fin w => if _ : j.val = 0 then true else r (k + (((j.val - 1) + 1 : Nat) : Int))) <;> rfl
  have hTtail_agree : ∀ (r1 r2 : Int → Bool) (k : Int),
      (∀ i : Int, k + (m : Int) + 1 ≤ i → r1 i = r2 i) → Ttail r1 k = Ttail r2 k := by
    intro r1 r2 k h
    dsimp only [Ttail]
    apply congrArg xorList
    apply List.map_congr_left
    intro j _
    by_cases hjm : m ≤ j.val
    · simp only [hjm, ↓reduceIte]
      rw [h (k + ((j.val + 1 : Nat) : Int)) (by omega)]
    · simp [hjm]
  let posRow : Nat → Row := quadPosRow m c0 Ttail
  let basePos : Row := posRow (m - 1)
  let buildPair : Nat → Row × Row := quadBuildPair m c0 Ttail Qwin Lwin basePos
  have hpos_stable : ∀ (d : Nat) (i : Int), ((m - d : Nat) : Int) < i →
      posRow (m - 1) i = posRow d i := by
    intro d
    suffices hstep : ∀ (e : Nat), d ≤ e → ∀ i : Int, ((m - d : Nat) : Int) < i →
        posRow e i = posRow d i by
      intro i hi
      by_cases hdm : d ≤ m - 1
      · exact hstep (m - 1) hdm i hi
      · have hdm' : m - 1 ≤ d := by omega
        have hst2 : ∀ (e1 e2 : Nat), m - 1 ≤ e1 → e1 ≤ e2 → ∀ j : Int, (0 : Int) < j →
            posRow e2 j = posRow e1 j := by
          intro e1 e2 h1 h2
          induction e2 with
          | zero =>
            intro j _
            have he0 : e1 = 0 := by omega
            rw [he0]
          | succ e2 ih =>
            intro j hj
            by_cases he : e1 = e2 + 1
            · rw [he]
            · change quadPosRow m c0 Ttail (e2 + 1) j = posRow e1 j
              unfold quadPosRow; dsimp only
              have hne : j ≠ ((m - (e2 + 1) : Nat) : Int) := by omega
              rw [ite_eq_right hne]
              exact ih (by omega) j hj
        exact (hst2 (m - 1) d (Nat.le_refl _) hdm' i (by omega)).symm
    intro e hde
    induction e with
    | zero =>
      intro i _
      have hd0 : d = 0 := by omega
      rw [hd0]
    | succ e ih =>
      intro i hi
      by_cases he : d = e + 1
      · rw [he]
      · change quadPosRow m c0 Ttail (e + 1) i = posRow d i
        unfold quadPosRow; dsimp only
        have hne : i ≠ ((m - (e + 1) : Nat) : Int) := by omega
        rw [ite_eq_right hne]
        exact ih (by omega) i hi
  have hbase_gt : ∀ i : Int, (m : Int) < i → basePos i = false := by
    intro i hi
    dsimp only [basePos]
    rw [hpos_stable 0 i (by simpa using hi)]
    change quadPosRow m c0 Ttail 0 i = false
    unfold quadPosRow
    rw [ite_eq_right (by omega)]
  have hbase_m : basePos (m : Int) = c0 := by
    by_cases hm_eq : m = 1
    · dsimp only [basePos]
      rw [show m - 1 = 0 by omega]
      change quadPosRow m c0 Ttail 0 (m : Int) = c0
      unfold quadPosRow; simp
    · dsimp only [basePos]
      have h1 : ∀ (d : Nat), d ≤ m - 1 → posRow d (m : Int) = c0 := by
        intro d hd
        induction d with
        | zero => change quadPosRow m c0 Ttail 0 (m : Int) = c0; unfold quadPosRow; simp
        | succ d ih =>
          change quadPosRow m c0 Ttail (d + 1) (m : Int) = c0
          unfold quadPosRow; dsimp only
          rw [ite_eq_right (by omega)]
          exact ih (by omega)
      exact h1 (m - 1) (Nat.le_refl _)
  have hbase_L0 : Lwin basePos 0 = false := by
    rw [hLwin_eq, Int.zero_add, hbase_m]
    have hT0 : Ttail basePos 0 = false := by
      dsimp only [Ttail]
      have hcon : ∀ j ∈ List.finRange (w - 1),
          (if m ≤ j.val then s j && basePos (0 + ((j.val + 1 : Nat) : Int)) else false) = false := by
        intro j _
        by_cases hjm : m ≤ j.val
        · simp only [hjm, ↓reduceIte]
          rw [hbase_gt (0 + ((j.val + 1 : Nat) : Int)) (by omega), Bool.and_false]
        · simp [hjm]
      rw [List.map_congr_left hcon]
      have hz : ∀ (L : List (Fin (w - 1))), xorList (L.map fun _ => false) = false := by
        intro L; induction L with | nil => rfl | cons _ _ ih => simp only [List.map_cons, xorList, Bool.false_xor]; exact ih
      exact hz _
    rw [hT0, Bool.xor_false]
    cases c0 <;> rfl
  have hbase_Lneg : ∀ k' : Int, -((m - 1 : Nat) : Int) ≤ k' → k' ≤ -1 → Lwin basePos k' = true := by
    intro k' hk1 hk2
    let d : Nat := (-k').toNat
    have hd1 : 1 ≤ d := by omega
    have hdm : d ≤ m - 1 := by omega
    have hkm : k' + (m : Int) = ((m - d : Nat) : Int) := by omega
    have hval : basePos (k' + (m : Int)) = xor true (xor c0 (Ttail basePos k')) := by
      dsimp only [basePos]
      have hstep : posRow (m - 1) (k' + (m : Int)) = posRow d (k' + (m : Int)) := by
        have hst : ∀ (e : Nat), d ≤ e → e ≤ m - 1 → posRow e (k' + (m : Int)) = posRow d (k' + (m : Int)) := by
          intro e hde hem
          induction e with
          | zero => omega
          | succ e ih =>
            by_cases he : d = e + 1
            · rw [he]
            · change quadPosRow m c0 Ttail (e + 1) (k' + (m : Int)) = posRow d (k' + (m : Int))
              unfold quadPosRow; dsimp only
              rw [ite_eq_right (by omega)]
              exact ih (by omega) (by omega)
        exact hst (m - 1) hdm (Nat.le_refl _)
      rw [hstep]
      have hd_eq : d = (d - 1) + 1 := by omega
      change quadPosRow m c0 Ttail d (k' + (m : Int)) = _
      conv => lhs; rw [hd_eq]; unfold quadPosRow
      dsimp only
      have hkm' : k' + (m : Int) = ((m - (d - 1 + 1) : Nat) : Int) := by omega
      rw [ite_eq_left hkm']
      have hsub : k' + (m : Int) - (m : Int) = k' := by omega
      rw [hsub]
      congr 2
      apply hTtail_agree
      intro i hi
      have h1 : posRow (m - 1) i = posRow d i := hpos_stable d i (by omega)
      have h2 : posRow d i = posRow (d - 1) i := by
        change quadPosRow m c0 Ttail d i = quadPosRow m c0 Ttail (d - 1) i
        conv => lhs; rw [hd_eq]; unfold quadPosRow
        dsimp only
        rw [ite_eq_right (by omega)]
      exact (h1.trans h2).symm
    rw [hLwin_eq, hval]
    cases c0 <;> cases Ttail basePos k' <;> rfl
  have hpair_stable : ∀ (n1 n2 : Nat), n1 ≤ n2 → ∀ i : Int, -(n1 : Int) ≤ i →
      (buildPair n2).1 i = (buildPair n1).1 i ∧ (buildPair n2).2 i = (buildPair n1).2 i := by
    intro n1 n2 hle
    induction n2 with
    | zero =>
      intro i _
      have : n1 = 0 := by omega
      subst this; exact ⟨rfl, rfl⟩
    | succ n2 ih =>
      intro i hi
      by_cases heq : n1 = n2 + 1
      · subst heq; exact ⟨rfl, rfl⟩
      · change (quadBuildPair m c0 Ttail Qwin Lwin basePos (n2 + 1)).1 i = (buildPair n1).1 i ∧
               (quadBuildPair m c0 Ttail Qwin Lwin basePos (n2 + 1)).2 i = (buildPair n1).2 i
        unfold quadBuildPair; dsimp only
        have hne : i ≠ -1 - (n2 : Int) := by omega
        rw [ite_eq_right hne, ite_eq_right hne]
        exact ih (by omega) i hi
  let xRow : Row := fun i => (buildPair (-i).toNat).1 i
  let yRow : Row := fun i => (buildPair (-i).toNat).2 i
  have hxy_agree_stage : ∀ (n : Nat) (i : Int), -(n : Int) ≤ i →
      xRow i = (buildPair n).1 i ∧ yRow i = (buildPair n).2 i := by
    intro n i hi
    have hle : (-i).toNat ≤ n := by omega
    have hst := hpair_stable (-i).toNat n hle i (by omega)
    exact ⟨hst.1.symm, hst.2.symm⟩
  have hinv : ∀ n : Nat,
      (∀ k' : Int, -(n : Int) ≤ k' →
        Phi (fun j => (buildPair n).1 (k' + (j.val : Int))) =
        Phi (fun j => (buildPair n).2 (k' + (j.val : Int)))) ∧
      (∀ k' : Int, -(n : Int) - (m : Int) ≤ k' → k' ≤ -(n : Int) - 1 →
        Lwin (buildPair n).1 k' = true ∨ Lwin (buildPair n).2 k' = true) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro k' hk'
        by_cases hk0 : k' = 0
        · subst hk0
          rw [hPhi_eq, hPhi_eq]
          have hQ : Qwin (buildPair 0).1 0 = Qwin (buildPair 0).2 0 := by
            dsimp only [Qwin]
            congr 1; funext j
            by_cases hj : j.val = 0
            · simp [hj]
            · simp only [hj, ↓reduceDIte, buildPair, quadBuildPair]
              rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          have hL1 : Lwin (buildPair 0).1 0 = false := by
            have heq : Lwin (buildPair 0).1 0 = Lwin basePos 0 := by
              apply congrArg (leftDeriv w Phi); funext j
              simp only [buildPair, quadBuildPair]; rw [ite_eq_right (by omega)]
            rw [heq, hbase_L0]
          have hL2 : Lwin (buildPair 0).2 0 = false := by
            have heq : Lwin (buildPair 0).2 0 = Lwin basePos 0 := by
              apply congrArg (leftDeriv w Phi); funext j
              simp only [buildPair, quadBuildPair]; rw [ite_eq_right (by omega)]
            rw [heq, hbase_L0]
          rw [hQ, hL1, hL2]
          simp
        · congr 1; funext j
          simp only [buildPair, quadBuildPair]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      · intro k' hk1 hk2
        by_cases hkm : k' = -(m : Int)
        · subst hkm
          rw [hLwin_eq, hLwin_eq]
          have hT : Ttail (buildPair 0).1 (-(m : Int)) = Ttail (buildPair 0).2 (-(m : Int)) :=
            hTtail_agree _ _ _ (fun i hi => by
              simp only [buildPair, quadBuildPair]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
          have hx0 : (buildPair 0).1 (-(m : Int) + (m : Int)) = false := by
            rw [show -(m : Int) + (m : Int) = 0 by omega]; simp [buildPair, quadBuildPair]
          have hy0 : (buildPair 0).2 (-(m : Int) + (m : Int)) = true := by
            rw [show -(m : Int) + (m : Int) = 0 by omega]; simp [buildPair, quadBuildPair]
          rw [hT, hx0, hy0]
          cases c0 <;> cases Ttail (buildPair 0).2 (-(m : Int)) <;> simp
        · left
          have heq : Lwin (buildPair 0).1 k' = Lwin basePos k' := by
            rw [hLwin_eq, hLwin_eq]
            have h1 : (buildPair 0).1 (k' + (m : Int)) = basePos (k' + (m : Int)) := by
              simp only [buildPair, quadBuildPair]; rw [ite_eq_right (by omega)]
            have hT : Ttail (buildPair 0).1 k' = Ttail basePos k' :=
              hTtail_agree _ _ _ (fun i hi => by
                simp only [buildPair, quadBuildPair]; rw [ite_eq_right (by omega)])
            rw [h1, hT]
          rw [heq]
          exact hbase_Lneg k' (by omega) (by omega)
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      let k : Int := -1 - (n : Int)
      have hst1 : ∀ i : Int, k < i → (buildPair (n + 1)).1 i = (buildPair n).1 i ∧
          (buildPair (n + 1)).2 i = (buildPair n).2 i :=
        fun i hi => hpair_stable n (n + 1) (by omega) i (by omega)
      have hL_same : Lwin (buildPair (n + 1)).1 k = Lwin (buildPair n).1 k ∧
          Lwin (buildPair (n + 1)).2 k = Lwin (buildPair n).2 k := by
        constructor <;> (dsimp only [Lwin]; congr 1; funext j)
        · exact (hst1 (k + ((j.val + 1 : Nat) : Int)) (by omega)).1
        · exact (hst1 (k + ((j.val + 1 : Nat) : Int)) (by omega)).2
      have hQ_same : Qwin (buildPair (n + 1)).1 k = Qwin (buildPair n).1 k ∧
          Qwin (buildPair (n + 1)).2 k = Qwin (buildPair n).2 k := by
        constructor <;> (dsimp only [Qwin]; congr 1; funext j; by_cases hj : j.val = 0)
        · simp [hj]
        · simp only [hj, ↓reduceDIte]; exact (hst1 (k + (j.val : Int)) (by omega)).1
        · simp [hj]
        · simp only [hj, ↓reduceDIte]; exact (hst1 (k + (j.val : Int)) (by omega)).2
      have hT_same : Ttail (buildPair (n + 1)).1 (k - (m : Int)) = Ttail (buildPair n).1 (k - (m : Int)) ∧
          Ttail (buildPair (n + 1)).2 (k - (m : Int)) = Ttail (buildPair n).2 (k - (m : Int)) := by
        constructor <;> apply hTtail_agree
        · intro i hi; exact (hst1 i (by omega)).1
        · intro i hi; exact (hst1 i (by omega)).2
      have hL_or : Lwin (buildPair n).1 k = true ∨ Lwin (buildPair n).2 k = true :=
        ih2 k (by omega) (by omega)
      have hxk : (buildPair (n + 1)).1 k =
          (if Lwin (buildPair n).1 k && Lwin (buildPair n).2 k then
            xor true (xor c0 (Ttail (buildPair n).1 (k - (m : Int))))
          else if Lwin (buildPair n).1 k then
            xor (Qwin (buildPair n).1 k) (Qwin (buildPair n).2 k)
          else xor true (xor c0 (Ttail (buildPair n).1 (k - (m : Int))))) := by
        change (quadBuildPair m c0 Ttail Qwin Lwin basePos (n + 1)).1 k = _
        unfold quadBuildPair; dsimp only
        rw [ite_eq_left (rfl : k = k)]
        cases Lwin (buildPair n).1 k <;> cases Lwin (buildPair n).2 k <;> rfl
      have hyk : (buildPair (n + 1)).2 k =
          (if Lwin (buildPair n).1 k && Lwin (buildPair n).2 k then
            xor (xor true (xor c0 (Ttail (buildPair n).1 (k - (m : Int)))))
                (xor (Qwin (buildPair n).1 k) (Qwin (buildPair n).2 k))
          else if Lwin (buildPair n).1 k then
            xor true (xor c0 (Ttail (buildPair n).2 (k - (m : Int))))
          else xor (Qwin (buildPair n).1 k) (Qwin (buildPair n).2 k)) := by
        change (quadBuildPair m c0 Ttail Qwin Lwin basePos (n + 1)).2 k = _
        unfold quadBuildPair; dsimp only
        rw [ite_eq_left (rfl : k = k)]
        cases Lwin (buildPair n).1 k <;> cases Lwin (buildPair n).2 k <;> rfl
      constructor
      · intro k' hk'
        by_cases hk_eq : k' = k
        · subst hk_eq
          rw [hPhi_eq, hPhi_eq, hQ_same.1, hQ_same.2, hL_same.1, hL_same.2, hxk, hyk]
          rcases hL_or with hlx | hly
          · cases hly' : Lwin (buildPair n).2 k
            · simp only [hlx, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                Bool.and_true, Bool.xor_false]
              cases Qwin (buildPair n).1 k <;> cases Qwin (buildPair n).2 k <;> rfl
            · simp only [hlx, Bool.and_true, ↓reduceIte]
              cases Qwin (buildPair n).1 k <;> cases Qwin (buildPair n).2 k <;>
                cases xor true (xor c0 (Ttail (buildPair n).1 (k - (m : Int)))) <;> rfl
          · cases hlx' : Lwin (buildPair n).1 k
            · simp only [hly, Bool.false_eq_true, ↓reduceIte,
                Bool.and_false, Bool.and_true, Bool.xor_false]
              cases Qwin (buildPair n).1 k <;> cases Qwin (buildPair n).2 k <;> rfl
            · simp only [hly, Bool.and_true, ↓reduceIte]
              cases Qwin (buildPair n).1 k <;> cases Qwin (buildPair n).2 k <;>
                cases xor true (xor c0 (Ttail (buildPair n).1 (k - (m : Int)))) <;> rfl
        · have hx_eq : (fun j : Fin w => (buildPair (n + 1)).1 (k' + (j.val : Int))) =
              (fun j : Fin w => (buildPair n).1 (k' + (j.val : Int))) := by
            funext j; exact (hst1 (k' + (j.val : Int)) (by omega)).1
          have hy_eq : (fun j : Fin w => (buildPair (n + 1)).2 (k' + (j.val : Int))) =
              (fun j : Fin w => (buildPair n).2 (k' + (j.val : Int))) := by
            funext j; exact (hst1 (k' + (j.val : Int)) (by omega)).2
          rw [hx_eq, hy_eq]
          exact ih1 k' (by omega)
      · intro k' hk1 hk2
        by_cases hk_eq : k' = k - (m : Int)
        · subst hk_eq
          rw [hLwin_eq, hLwin_eq, show k - (m : Int) + (m : Int) = k by omega,
              hT_same.1, hT_same.2, hxk, hyk]
          rcases hL_or with hlx | hly
          · cases hly' : Lwin (buildPair n).2 k
            · right
              simp only [hlx, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              cases c0 <;> cases Ttail (buildPair n).2 (k - (m : Int)) <;> rfl
            · left
              simp only [hlx, Bool.and_true, ↓reduceIte]
              cases c0 <;> cases Ttail (buildPair n).1 (k - (m : Int)) <;> rfl
          · cases hlx' : Lwin (buildPair n).1 k
            · left
              simp only [hly, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              cases c0 <;> cases Ttail (buildPair n).1 (k - (m : Int)) <;> rfl
            · left
              simp only [hly, Bool.and_true, ↓reduceIte]
              cases c0 <;> cases Ttail (buildPair n).1 (k - (m : Int)) <;> rfl
        · rw [hLwin_eq, hLwin_eq]
          have hst_m := hst1 (k' + (m : Int)) (by omega)
          have hT1 := hTtail_agree (buildPair (n + 1)).1 (buildPair n).1 k' (fun i hi => (hst1 i (by omega)).1)
          have hT2 := hTtail_agree (buildPair (n + 1)).2 (buildPair n).2 k' (fun i hi => (hst1 i (by omega)).2)
          rw [hst_m.1, hst_m.2, hT1, hT2, ← hLwin_eq, ← hLwin_eq]
          exact ih2 k' (by omega) (by omega)
  have hPiEq : PiB 1 Phi xRow = PiB 1 Phi yRow := by
    funext k
    unfold PiB
    let n := (-k).toNat
    have h1 : (fun j : Fin w => xRow (((1 : Nat) : Int) * k + (j.val : Int))) =
        fun j : Fin w => (buildPair n).1 (k + (j.val : Int)) := by
      funext j
      rw [show ((1 : Nat) : Int) * k + (j.val : Int) = k + (j.val : Int) by omega]
      exact (hxy_agree_stage n (k + (j.val : Int)) (by omega)).1
    have h2 : (fun j : Fin w => yRow (((1 : Nat) : Int) * k + (j.val : Int))) =
        fun j : Fin w => (buildPair n).2 (k + (j.val : Int)) := by
      funext j
      rw [show ((1 : Nat) : Int) * k + (j.val : Int) = k + (j.val : Int) by omega]
      exact (hxy_agree_stage n (k + (j.val : Int)) (by omega)).2
    rw [h1, h2]
    exact (hinv n).1 k (by omega)
  have hRight : ∃ b : Int, ∀ i : Int, b ≤ i → xRow i = yRow i := by
    refine ⟨1, fun i hi => ?_⟩
    have h0 := hxy_agree_stage 0 i (by omega)
    rw [h0.1, h0.2]
    simp only [buildPair, quadBuildPair]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hEq : xRow = yRow := hLC xRow yRow hPiEq hRight
  have h0 := congrFun hEq 0
  have hx0 : xRow 0 = false := by
    have := (hxy_agree_stage 0 0 (by omega)).1
    rw [this]; simp [buildPair, quadBuildPair]
  have hy0 : yRow 0 = true := by
    have := (hxy_agree_stage 0 0 (by omega)).2
    rw [this]; simp [buildPair, quadBuildPair]
  rw [hx0, hy0] at h0
  cases h0

/-! ## Section 3: Rightmost three-cube derivative witness for iterates `t ≥ 2` -/

private def fsmStep (p q s : Bool) : Bool × Bool × Bool :=
  (p, p || q, xor p (q || s))

private def fsmIter : Nat → Bool × Bool × Bool → Bool × Bool × Bool
  | 0, st => st
  | r + 1, st =>
    let (p, q, s) := fsmIter r st
    fsmStep p q s

private theorem fsmIter_closed (t : Nat) (ht : 2 ≤ t) (a b c : Bool) :
    (fsmIter t (a, b, c)).2.2 = ((!a) && (b || c)) := by
  cases a
  · have hfp : ∀ r : Nat, 1 ≤ r → fsmIter r (false, b, c) = (false, b, b || c) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero =>
          unfold fsmIter fsmStep
          cases b <;> cases c <;> rfl
        | succ r' =>
          unfold fsmIter
          rw [ih (by omega)]
          unfold fsmStep
          cases b <;> cases c <;> rfl
    rw [hfp t (by omega)]
    rfl
  · have hfp : ∀ r : Nat, 2 ≤ r → fsmIter r (true, b, c) = (true, true, false) := by
      intro r hr
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => omega
        | succ r' =>
          cases r' with
          | zero =>
            unfold fsmIter fsmStep
            cases b <;> cases c <;> rfl
          | succ r'' =>
            unfold fsmIter
            rw [ih (by omega)]
            rfl
    rw [hfp t ht]
    rfl

private theorem evol_not_degree_at_most_two
    (t : Nat) (ht : 2 ≤ t) (q0 : Bool) :
    ¬ HasDegreeAtMostTwo (2 * t + 1)
        (fun u => xor (evol (fun i =>
          if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then u ⟨i.toNat, by omega⟩ else false)
          t (t : Int)) q0) := by
  intro hDeg
  let Phi : (Fin (2 * t + 1) → Bool) → Bool := fun u =>
    xor (evol (fun i =>
      if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then u ⟨i.toNat, by omega⟩ else false) t (t : Int)) q0
  let i1 : Fin (2 * t + 1) := ⟨2 * t - 2, by omega⟩
  let i2 : Fin (2 * t + 1) := ⟨2 * t - 1, by omega⟩
  let i3 : Fin (2 * t + 1) := ⟨2 * t, by omega⟩
  have hzero := hDeg i1 i2 i3 (by dsimp only [i1, i2]; omega) (by dsimp only [i2, i3]; omega) (fun _ => false)
  let mkCube : Bool → Bool → Bool → (Fin (2 * t + 1) → Bool) := fun a b c j =>
    if j = i1 then a else if j = i2 then b else if j = i3 then c else false
  have heval : ∀ a b c : Bool, Phi (mkCube a b c) = xor ((!a) && (b || c)) q0 := by
    intro a b c
    let y : Int → Bool := fun i =>
      if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then mkCube a b c ⟨i.toNat, by omega⟩ else false
    have hinv : ∀ r : Nat,
        (∀ i : Int, i < (2 * t - 2 : Int) - 2 * (r : Int) → frame y r i = false) ∧
        (frame y r ((2 * t - 2 : Int) - 2 * (r : Int)),
         frame y r ((2 * t - 1 : Int) - 2 * (r : Int)),
         frame y r ((2 * t : Int) - 2 * (r : Int))) = fsmIter r (a, b, c) := by
      intro r
      induction r with
      | zero =>
        constructor
        · intro i hi
          simp only [frame, evol, Int.natCast_zero, Int.add_zero]
          dsimp only [y]
          split
          · next h =>
            dsimp only [mkCube]
            have h1 : (⟨i.toNat, by omega⟩ : Fin (2 * t + 1)) ≠ i1 := fun heq => by
              have := congrArg Fin.val heq; simp [i1] at this; omega
            have h2 : (⟨i.toNat, by omega⟩ : Fin (2 * t + 1)) ≠ i2 := fun heq => by
              have := congrArg Fin.val heq; simp [i2] at this; omega
            have h3 : (⟨i.toNat, by omega⟩ : Fin (2 * t + 1)) ≠ i3 := fun heq => by
              have := congrArg Fin.val heq; simp [i3] at this; omega
            simp [h1, h2, h3]
          · rfl
        · simp only [frame, evol, Int.natCast_zero, Int.add_zero]
          dsimp only [fsmIter, y]
          have h1 : 0 ≤ (2 * t - 2 : Int) - 2 * 0 ∧ (2 * t - 2 : Int) - 2 * 0 < (2 * t + 1 : Int) := by omega
          have h2 : 0 ≤ (2 * t - 1 : Int) - 2 * 0 ∧ (2 * t - 1 : Int) - 2 * 0 < (2 * t + 1 : Int) := by omega
          have h3 : 0 ≤ (2 * t : Int) - 2 * 0 ∧ (2 * t : Int) - 2 * 0 < (2 * t + 1 : Int) := by omega
          have he1 : (⟨((2 * t - 2 : Int) - 2 * 0).toNat, by omega⟩ : Fin (2 * t + 1)) = i1 := Fin.ext (by simp [i1]; omega)
          have he2 : (⟨((2 * t - 1 : Int) - 2 * 0).toNat, by omega⟩ : Fin (2 * t + 1)) = i2 := Fin.ext (by simp [i2]; omega)
          have he3 : (⟨((2 * t : Int) - 2 * 0).toNat, by omega⟩ : Fin (2 * t + 1)) = i3 := Fin.ext (by simp [i3]; omega)
          have hne21 : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this; omega
          have hne31 : i3 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1, i3] at this; omega
          have hne32 : i3 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i2, i3] at this; omega
          rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, he1, he2, he3]
          simp [mkCube, hne21, hne31, hne32]
      | succ r ih =>
        obtain ⟨ih0, ihst⟩ := ih
        have hp : frame y r ((2 * t - 2 : Int) - 2 * (r : Int)) = (fsmIter r (a, b, c)).1 :=
          congrArg Prod.fst ihst
        have hq : frame y r ((2 * t - 1 : Int) - 2 * (r : Int)) = (fsmIter r (a, b, c)).2.1 :=
          congrArg (fun z => z.2.1) ihst
        have hs : frame y r ((2 * t : Int) - 2 * (r : Int)) = (fsmIter r (a, b, c)).2.2 :=
          congrArg (fun z => z.2.2) ihst
        constructor
        · intro i hi
          rw [step y r]
          dsimp only [A]
          rw [ih0 i (by omega), ih0 (i + 1) (by omega), ih0 (i + 2) (by omega)]
          rfl
        · rw [step y r]
          dsimp only [A]
          unfold fsmIter fsmStep
          have hz1 : frame y r ((2 * t - 2 : Int) - 2 * ((r + 1 : Nat) : Int)) = false := ih0 _ (by omega)
          have hz2 : frame y r ((2 * t - 2 : Int) - 2 * ((r + 1 : Nat) : Int) + 1) = false := ih0 _ (by omega)
          have hz3 : frame y r ((2 * t - 1 : Int) - 2 * ((r + 1 : Nat) : Int)) = false := ih0 _ (by omega)
          have ha1 : (2 * t - 2 : Int) - 2 * ((r + 1 : Nat) : Int) + 2 = (2 * t - 2 : Int) - 2 * (r : Int) := by omega
          have ha2 : (2 * t - 1 : Int) - 2 * ((r + 1 : Nat) : Int) + 1 = (2 * t - 2 : Int) - 2 * (r : Int) := by omega
          have ha3 : (2 * t - 1 : Int) - 2 * ((r + 1 : Nat) : Int) + 2 = (2 * t - 1 : Int) - 2 * (r : Int) := by omega
          have ha4 : (2 * t : Int) - 2 * ((r + 1 : Nat) : Int) = (2 * t - 2 : Int) - 2 * (r : Int) := by omega
          have ha5 : (2 * t : Int) - 2 * ((r + 1 : Nat) : Int) + 1 = (2 * t - 1 : Int) - 2 * (r : Int) := by omega
          have ha6 : (2 * t : Int) - 2 * ((r + 1 : Nat) : Int) + 2 = (2 * t : Int) - 2 * (r : Int) := by omega
          rw [hz1, hz2, hz3, ha1, ha2, ha3, ha5, ha6, ha4, hp, hq, hs]
          rcases fsmIter r (a, b, c) with ⟨p, q, s⟩
          cases p <;> cases q <;> cases s <;> rfl
    have ht_eq := congrArg (fun z => z.2.2) (hinv t).2
    dsimp only at ht_eq
    rw [show (2 * t : Int) - 2 * (t : Int) = 0 by omega, frame, Int.zero_add,
        fsmIter_closed t ht a b c] at ht_eq
    dsimp only [Phi]
    rw [ht_eq]
  have hbase : (fun _ : Fin (2 * t + 1) => false) = mkCube false false false := by
    funext j; simp [mkCube]
  have hf1 : ∀ a b c, flipAtFin (2 * t + 1) i1 (mkCube a b c) = mkCube (!a) b c := by
    intro a b c; funext j; unfold flipAtFin mkCube
    by_cases h1 : j = i1
    · subst h1; simp
    · simp [h1]
  have hf2 : ∀ a b c, flipAtFin (2 * t + 1) i2 (mkCube a b c) = mkCube a (!b) c := by
    intro a b c; funext j; unfold flipAtFin mkCube
    have hne12 : i2 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this; omega
    by_cases h2 : j = i2
    · subst h2; simp [hne12]
    · simp [h2]
  have hf3 : ∀ a b c, flipAtFin (2 * t + 1) i3 (mkCube a b c) = mkCube a b (!c) := by
    intro a b c; funext j; unfold flipAtFin mkCube
    have hne13 : i3 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i1, i3] at this; omega
    have hne23 : i3 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i2, i3] at this; omega
    by_cases h3 : j = i3
    · subst h3; simp [hne13, hne23]
    · simp [h3]
  change boolDeriv (2 * t + 1) i1 (boolDeriv (2 * t + 1) i2 (boolDeriv (2 * t + 1) i3 Phi))
    (fun _ => false) = false at hzero
  rw [hbase] at hzero
  unfold boolDeriv at hzero
  rw [hf1, hf2, hf2, hf3, hf3, hf3, hf3] at hzero
  simp only [Bool.not_false] at hzero
  rw [heval, heval, heval, heval, heval, heval, heval, heval] at hzero
  cases q0 <;> simp at hzero

/-! ## Section 4: Complete all-width, all-lag quadratic factor classification and converse -/

private theorem strip_getD_eq (r : Row) (a : Int) (w j : Nat) (hj : j < w) :
    (strip r a w).getD j false = r (a + (j : Int)) := by
  have hlen : j < (strip r a w).length := by rw [length_strip]; exact hj
  rw [List.getD, List.getElem?_eq_getElem hlen]
  exact get_strip r a w j hlen

/-- Complete all-width (`w ≥ 1`), all-lag (`k ≥ 1`) classification of minimal-span ANF
degree-at-most-two local Boolean factors of Rule 30: every `MinimalSpan` Boolean rule `Phi` with
`HasDegreeAtMostTwo w Phi` whose sliding-block map `PiB 1 Phi` admits a local update `G`
(`OriginLocal r G`) satisfying `∀ x, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)` has width
`w = 2 * t + 1` with `t ≤ 1` and equals `fun x i => xor (evol x t (i + t)) q0` for some
`q0 : Bool`. -/
theorem quadratic_all_width_all_lag_factor_classification
    (w k : Nat) (hw : 1 ≤ w) (hk : 1 ≤ k)
    (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan hw Phi)
    (hDeg : HasDegreeAtMostTwo w Phi)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    ∃ (t : Nat) (q0 : Bool), t ≤ 1 ∧ w = 2 * t + 1 ∧
      ∀ (x : Int → Bool) (i : Int),
        PiB 1 Phi x i = xor (evol x t (i + (t : Int))) q0 := by
  by_cases hw1 : w = 1
  · subst hw1
    let q0 : Bool := Phi (fun _ => false)
    have hq1 : Phi (fun _ => true) = !q0 := by
      obtain ⟨u1, u2, _, hne⟩ := hMS.1
      have hsub : ∀ u : Fin 1 → Bool, u = (fun _ => false) ∨ u = (fun _ => true) := by
        intro u
        cases hu : u ⟨0, by omega⟩
        · left; funext j; have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hj, hu]
        · right; funext j; have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega); rw [hj, hu]
      rcases hsub u1 with rfl | rfl <;> rcases hsub u2 with rfl | rfl
      · exact False.elim (hne rfl)
      · cases h0 : Phi (fun _ => false) <;> cases h1 : Phi (fun _ => true) <;> simp_all [q0]
      · cases h0 : Phi (fun _ => false) <;> cases h1 : Phi (fun _ => true) <;> simp_all [q0]
      · exact False.elim (hne rfl)
    refine ⟨0, q0, by omega, by omega, ?_⟩
    intro x i
    unfold PiB
    simp only [evol, Int.natCast_zero, Int.add_zero]
    have harg : (fun j : Fin 1 => x (((1 : Nat) : Int) * i + (j.val : Int))) = fun _ => x i := by
      funext j
      have hj : j.val = 0 := by omega
      rw [hj]; congr 1; omega
    rw [harg]
    cases hx : x i
    · simp [q0]
    · simp [hq1]
  have hw2 : 2 ≤ w := by omega
  let P : List Bool → Bool := fun l => Phi (fun j => l.getD j.val false)
  have hpi_eq : ∀ (x : Row) (i : Int), P (strip x (i * (1 : Nat)) w) = PiB 1 Phi x i := by
    intro x i
    dsimp only [P, PiB]
    congr 1; funext j
    rw [show i * ((1 : Nat) : Int) = i by omega, strip_getD_eq x i w j.val j.isLt]
    congr 1; omega
  have hEx : Exact 1 w k 0 P := by
    intro x y hSame i
    have hpi : PiB 1 Phi x = PiB 1 Phi y := by
      funext j
      rw [← hpi_eq x j, ← hpi_eq y j]
      exact hSame j
    have hjx : jump k 0 x = evol x k := by funext j; simp only [jump, Int.add_zero]
    have hjy : jump k 0 y = evol y k := by funext j; simp only [jump, Int.add_zero]
    rw [hjx, hjy, hpi_eq, hpi_eq, hFac x, hFac y, hpi]
  have hNC : Nonconstant w P := by
    obtain ⟨u1, u2, _, hne⟩ := hMS.1
    refine ⟨List.ofFn u1, List.ofFn u2, List.length_ofFn, List.length_ofFn, ?_⟩
    have h1 : P (List.ofFn u1) = Phi u1 := by
      dsimp only [P]; congr 1; funext j; simp [List.getD]
    have h2 : P (List.ofFn u2) = Phi u2 := by
      dsimp only [P]; congr 1; funext j; simp [List.getD]
    rw [h1, h2]
    exact hne
  have hLC : ∀ x y : Int → Bool, PiB 1 Phi x = PiB 1 Phi y →
      (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y := by
    intro x y hPi ⟨b, hb⟩
    have hSame : Same 1 w P x y := fun j => by
      rw [hpi_eq x j, hpi_eq y j, hPi]
    exact left_closing (by omega) hk hEx hNC hSame b hb
  have hLP : IsLeftPermutive w Phi :=
    quadratic_left_closing_imp_left_permutive w hw Phi hDeg hMS.1 hLC
  obtain ⟨t, q0, ht1, hw_eq, hform⟩ :=
    permutive_all_lag_classification w k hw2 hk Phi hMS (Or.inl hLP) r G hLoc hFac
  have ht_eq : t = 1 := by
    by_cases ht2 : 2 ≤ t
    · exfalso
      apply evol_not_degree_at_most_two t ht2 q0
      subst hw_eq
      have hPhi_form : Phi = fun u =>
          xor (evol (fun i =>
            if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then u ⟨i.toNat, by omega⟩ else false)
            t (t : Int)) q0 := by
        funext u
        let x : Int → Bool := fun i =>
          if h : 0 ≤ i ∧ i < (2 * t + 1 : Int) then u ⟨i.toNat, by omega⟩ else false
        have h0 := hform x 0
        have hpi0 : PiB 1 Phi x 0 = Phi u := by
          dsimp only [PiB]
          congr 1; funext j
          dsimp only [x]
          have hj : 0 ≤ ((1 : Nat) : Int) * 0 + (j.val : Int) ∧
              ((1 : Nat) : Int) * 0 + (j.val : Int) < (2 * t + 1 : Int) := by omega
          rw [dite_eq_left hj]
          congr 1; exact Fin.ext (by dsimp only; omega)
        rw [hpi0, Int.zero_add] at h0
        exact h0
      rw [← hPhi_form]
      exact hDeg
    · omega
  subst ht_eq
  exact ⟨1, q0, by omega, hw_eq, hform⟩

/-- Converse: for every `t ≤ 1`, every lag `k`, and every Boolean offset `q0`, the shifted Rule 30
iterate `fun x i => xor (evol x t (i + t)) q0` is realized by a minimal-span width-`(2 * t + 1)`
Boolean rule `Phi` of ANF degree at most two (`HasDegreeAtMostTwo`) admitting a local update `G`
(`OriginLocal k G`) satisfying `∀ x, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)`. -/
theorem shifted_iterate_le_one_is_quadratic_factor
    (t k : Nat) (ht : t ≤ 1) (q0 : Bool) :
    ∃ Phi : (Fin (2 * t + 1) → Bool) → Bool,
      MinimalSpan (by omega : 1 ≤ 2 * t + 1) Phi ∧
      HasDegreeAtMostTwo (2 * t + 1) Phi ∧
      (∀ (x : Int → Bool) (i : Int),
        PiB 1 Phi x i = xor (evol x t (i + (t : Int))) q0) ∧
      ∃ G : (Int → Bool) → (Int → Bool), OriginLocal k G ∧
        ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x) := by
  have ht01 : t = 0 ∨ t = 1 := by omega
  rcases ht01 with rfl | rfl
  · let Phi : (Fin 1 → Bool) → Bool := fun u => xor (u ⟨0, by omega⟩) q0
    have hPi : ∀ (x : Int → Bool) (i : Int),
        PiB 1 Phi x i = xor (evol x 0 (i + (0 : Nat))) q0 := by
      intro x i
      unfold PiB Phi
      simp only [evol, Int.natCast_zero, Int.add_zero]
      congr 1; congr 1; omega
    obtain ⟨G, hLoc, hFac⟩ := shifted_iterate_is_local_factor 0 k q0
    refine ⟨Phi, ?_, ?_, hPi, G, hLoc, ?_⟩
    · constructor
      · refine ⟨fun _ => false, fun _ => true, fun j hj => by omega, ?_⟩
        dsimp only [Phi]; cases q0 <;> decide
      · refine ⟨fun _ => false, fun _ => true, fun j hj => by omega, ?_⟩
        dsimp only [Phi]; cases q0 <;> decide
    · intro i1 i2 i3 h12 h23; omega
    · intro x
      have hx1 : PiB 1 Phi (evol x k) = fun i => xor (evol (evol x k) 0 (i + (0 : Nat))) q0 :=
        funext (hPi (evol x k))
      have hx2 : PiB 1 Phi x = fun i => xor (evol x 0 (i + (0 : Nat))) q0 :=
        funext (hPi x)
      rw [hx1, hx2]
      exact hFac x
  · let Phi : (Fin 3 → Bool) → Bool := fun u =>
      xor (rule (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)) q0
    have hPi : ∀ (x : Int → Bool) (i : Int),
        PiB 1 Phi x i = xor (evol x 1 (i + (1 : Nat))) q0 := by
      intro x i
      unfold PiB Phi
      change xor (rule (x (((1 : Nat) : Int) * i + ((0 : Nat) : Int)))
                       (x (((1 : Nat) : Int) * i + ((1 : Nat) : Int)))
                       (x (((1 : Nat) : Int) * i + ((2 : Nat) : Int)))) q0 =
        xor (rule (x (i + (1 : Int) - 1)) (x (i + (1 : Int))) (x (i + (1 : Int) + 1))) q0
      congr 1; congr 1
      · congr 1; omega
      · congr 1; omega
      · congr 1; omega
    obtain ⟨G, hLoc, hFac⟩ := shifted_iterate_is_local_factor 1 k q0
    refine ⟨Phi, ?_, ?_, hPi, G, hLoc, ?_⟩
    · constructor
      · refine ⟨fun j => if j.val = 0 then false else false,
                fun j => if j.val = 0 then true  else false,
                fun j hj => by simp [hj], ?_⟩
        dsimp only [Phi, rule]; cases q0 <;> decide
      · refine ⟨fun j => if j.val = 2 then false else false,
                fun j => if j.val = 2 then true  else false,
                fun j hj => by simp [hj], ?_⟩
        dsimp only [Phi, rule]; cases q0 <;> decide
    · intro i1 i2 i3 h12 h23 u
      have hi1 : i1 = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hi2 : i2 = ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hi3 : i3 = ⟨2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hi1, hi2, hi3]
      unfold boolDeriv flipAtFin Phi rule
      dsimp only
      simp only [Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte]
      cases u ⟨0, by omega⟩ <;> cases u ⟨1, by omega⟩ <;>
        cases u ⟨2, by omega⟩ <;> cases q0 <;> rfl
    · intro x
      have hx1 : PiB 1 Phi (evol x k) = fun i => xor (evol (evol x k) 1 (i + (1 : Nat))) q0 :=
        funext (hPi (evol x k))
      have hx2 : PiB 1 Phi x = fun i => xor (evol x 1 (i + (1 : Nat))) q0 :=
        funext (hPi x)
      rw [hx1, hx2]
      exact hFac x

end Ruliology.CellularAutomata.Rule30QuadraticFactors
