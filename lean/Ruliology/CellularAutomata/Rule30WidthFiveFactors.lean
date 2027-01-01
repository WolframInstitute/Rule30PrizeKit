module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30OverlappingFactors
public import Ruliology.CellularAutomata.Rule30FactorBalanceAndSurjectivity
public import Ruliology.CellularAutomata.Rule30AffineFactors
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30RightPermutiveFactors
public import Ruliology.CellularAutomata.Rule30PermutiveFactors
public import Ruliology.CellularAutomata.Rule30QuadraticFactors
public import Ruliology.CellularAutomata.Rule30LinearComplexity
public import Ruliology.CellularAutomata.Rule30CubicFactors
public import Ruliology.CellularAutomata.Rule30SmallWidthFactors
public import Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactors
public import Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactorsP0
public import Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactorsP1
public import Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactorsP2
public import Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactorsP3
public import Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactorsP4
public import Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactorsP5
public import Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactorsP6
public import Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactorsP7

/-!
# Top-degree exclusion, quartic reversible factors, and cubic classification at width 5 for Rule 30

Structural results for unit-stride minimal-span Boolean sliding-block observations
`Rule30AffineFactors.PiB 1 Phi` of Rule 30 iterates `Rule30Realization.evol · k` (`k ≥ 1`),
building on `Rule30FactorBalanceAndSurjectivity`, `Rule30OverlappingFactors`,
`Rule30PermutiveFactors`, and `Rule30CubicFactors`:

1. Top-degree exclusion at all widths `w ≥ 2` (`no_top_degree_exact_factor_all_widths`,
   `no_top_degree_local_factor_all_widths`, `width_five_local_factor_degree_le_four`):
   by `Rule30FactorBalanceAndSurjectivity.local_factor_uniform_cylinder_balance` at `m = 1`,
   every minimal-span `Exact 1 w k d` observation has `2 ^ (w - 1)` preimages of `true`, an even
   count for `w ≥ 2`. Every `w`-th discrete Boolean derivative along distinct coordinates sums
   all `2 ^ w` inputs modulo 2 and therefore vanishes, so `HasDegreeAtMost (w - 1) w Phi`.
   At `w = 5`, every minimal-span local factor has ANF degree at most 4.
2. Width-5 quartic reversible local factors and inverse-span expansion (`w5QuarticRule`,
   `w5QuarticInvRule`, `w5QuarticInv`, `w5Quartic_involutive_shift`,
   `w5Quartic_all_lag_non_iterate_factors`, `w5Quartic_asymmetric_inverse_span_six`,
   `width_five_thirty_eight_distinct_factors`):
   eighteen base rules `w5QuarticRule id false` and their complements `q0 : Bool` give 36
   minimal-span width-5 rules of exact ANF degree 4 that are neither left- nor right-permutive,
   reversible with local shift-commuting two-sided inverses, local factors of `evol · k` at every
   lag `k ≥ 1` with update radius `10 + k`, and distinct from all shifted Rule 30 iterates.
   Fourteen base rules (`id < 14`) are shift-involutive with width-5 self-inverses at shifts
   2, 4, or 6; the remaining four (`14 ≤ id`) have minimal-span width-6 two-sided inverses and
   admit no width-`≤ 5` shifted local left inverse. Together with the two shifted two-step
   iterates `Rule30CubicFactors.evolRule 2 q0`, these yield 38 pairwise distinct minimal-span
   width-5 all-lag local factors.
3. Width-5 cubic all-lag classification (`width_five_nonpermutive_cubic_not_exact`,
   `width_five_cubic_all_lag_factor_classification`):
   no minimal-span width-5 Boolean rule with `HasDegreeAtMost 3 5 Phi` that is neither
   left-permutive nor right-permutive satisfies `Exact 1 5 k d` for any `k ≥ 1` and shift `d`.
   Combining with `Rule30PermutiveFactors.permutive_all_lag_classification` and
   `Rule30CubicFactors.evol_two_exact_degree_three`, a minimal-span width-5 Boolean rule of ANF
   degree at most 3 is a local factor of `evol · k` (`k ≥ 1`) if and only if it equals
   `evolRule 2 q0` for some `q0 : Bool`.

These results concern arbitrary bi-infinite Rule 30 configurations and make no claim about
Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WidthFiveFactors
set_option autoImplicit false
set_option Elab.async false

open Ruliology.CellularAutomata.Rule30Jen (rule allLists mem_allLists length_allLists nodup_map_of_inj length_le_of_subset)
open Ruliology.CellularAutomata.Rule30FiniteRoots (allLists_nodup length_of_mem_allLists)
open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_flip_leftmost)
open Ruliology.CellularAutomata.Rule30OverlappingFactors
  (Row strip Same jump Exact Nonconstant length_strip get_strip strip_eq strip_shift payload_injective place)
open Ruliology.CellularAutomata.Rule30FactorBalanceAndSurjectivity
  (obsWord fiberCount local_factor_uniform_cylinder_balance)
open Ruliology.CellularAutomata.Rule30AffineFactors (PiB MinimalSpan)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (shiftCfg ShiftCommutes OriginLocal)
open Ruliology.CellularAutomata.Rule30PermutiveFactors
  (IsLeftPermutive IsRightPermutive permutive_all_lag_classification)
open Ruliology.CellularAutomata.Rule30QuadraticFactors (flipAtFin boolDeriv)
open Ruliology.CellularAutomata.Rule30LinearComplexity (DistinctList)
open Ruliology.CellularAutomata.Rule30CubicFactors
  (iterBoolDeriv HasDegreeAtMost hasDegreeAtMost_mono reversible_is_local_factor
   evolRule evol_two_exact_degree_three shifted_iterate_le_two_is_cubic_factor)
open Ruliology.CellularAutomata.Rule30CubicFactors (piB_one_shiftCommutes piB_one_originLocal)
open Ruliology.CellularAutomata.Rule30SmallWidthFactors
  (piB_one_eq_ruleList exact_of_local_factor bitCons bitCons_testBit_zero bitCons_testBit_succ
   bitCons_lt packBitsFrom packBitsFrom_testBit packBitsFrom_lt packRule testBit_packRule
   packRule_lt eq_of_packRule_eq two_pow_pred_mul unpackBoolList unpackBoolList_length
   unpackBoolList_getD cntRange cntRange_congr cntRange_add cntRange_not_add matchObs countPre
   countPre_eq_cntRange obsFrom_eq_matchObs checkDep0Go checkDepLastGo checkLPGo checkRPGo
   bool_xor_eq_true ringCfg stepRingAux stepRing stepRingAux_eq iterStepRing evol_ringCfg
   winRingAux winRing winRingAux_eq obsRingAux obsRing obsRingAux_eq obsRing_testBit
   checkOrbitSteps checkOrbit checkOrbitSteps_spec iterStepRing_reduce checkOrbit_refutes_exact
   negRule_properties)

/-! ## Section 1: Binary packing helpers and top-degree exclusion at all widths `w ≥ 2` -/

private def packFin (w : Nat) (u : Fin w → Bool) : Nat :=
  packBitsFrom 0 w (fun j => if h : j < w then u ⟨j, h⟩ else false)

private theorem packFin_lt (w : Nat) (u : Fin w → Bool) : packFin w u < 2 ^ w :=
  packBitsFrom_lt 0 w _

private theorem packFin_testBit (w : Nat) (u : Fin w → Bool) (j : Fin w) :
    (packFin w u).testBit j.val = u j := by
  unfold packFin
  rw [packBitsFrom_testBit 0 w _ j.val j.isLt, Nat.zero_add]
  simp only [j.isLt, ↓reduceDIte]

private theorem testBit_packRule_of_lt {w : Nat} (Phi : (Fin w → Bool) → Bool)
    (mask : Nat) (h : mask < 2 ^ w) :
    (packRule w Phi).testBit mask = Phi (fun j => mask.testBit j.val) := by
  have e := testBit_packRule Phi mask
  rwa [Nat.mod_eq_of_lt h] at e

private theorem nonconstant_of_minimalSpan {w : Nat} (hw : 1 ≤ w) (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan hw Phi) :
    Nonconstant w (fun l => Phi (fun j => l.getD j.val false)) := by
  obtain ⟨u1, u2, _, hne⟩ := hMS.1
  let toW : (Fin w → Bool) → List Bool :=
    fun u => (List.range w).map (fun i => if h : i < w then u ⟨i, h⟩ else false)
  refine ⟨toW u1, toW u2, by simp [toW], by simp [toW], ?_⟩
  have hl : ∀ u : Fin w → Bool, (fun j : Fin w => (toW u).getD j.val false) = u := by
    intro u; funext j
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.isLt]
    simp [j.isLt]
  dsimp only
  rw [hl u1, hl u2]; exact hne

private def listXor : List Bool → Bool
  | [] => false
  | b :: bs => xor b (listXor bs)

private theorem listXor_append (l1 l2 : List Bool) :
    listXor (l1 ++ l2) = xor (listXor l1) (listXor l2) := by
  induction l1 with
  | nil => simp [listXor]
  | cons b bs ih =>
    simp only [List.cons_append, listXor, ih]
    cases b <;> cases listXor bs <;> cases listXor l2 <;> rfl

private theorem listXor_map_parity {α : Type} (L : List α) (f : α → Bool) :
    listXor (L.map f) = ((L.filter f).length % 2 == 1) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, listXor, List.filter_cons, ih]
    cases fa : f a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    · simp only [↓reduceIte, List.length_cons]
      have hm : (L.filter f).length % 2 = 0 ∨ (L.filter f).length % 2 = 1 := by omega
      rcases hm with h0 | h1
      · simp [h0, show ((L.filter f).length + 1) % 2 = 1 by omega]
      · simp [h1, show ((L.filter f).length + 1) % 2 = 0 by omega]

private def subcubeInputs (w : Nat) : List (Fin w) → (Fin w → Bool) → List (Fin w → Bool)
  | [], u => [u]
  | i :: is, u => subcubeInputs w is u ++ subcubeInputs w is (flipAtFin w i u)

private theorem iterBoolDeriv_eq_listXor (w : Nat) (coords : List (Fin w))
    (Phi : (Fin w → Bool) → Bool) (u : Fin w → Bool) :
    iterBoolDeriv w coords Phi u = listXor ((subcubeInputs w coords u).map Phi) := by
  induction coords generalizing u with
  | nil => simp [iterBoolDeriv, subcubeInputs, listXor]
  | cons i is ih =>
    change xor (iterBoolDeriv w is Phi u) (iterBoolDeriv w is Phi (flipAtFin w i u)) = _
    rw [ih u, ih (flipAtFin w i u), subcubeInputs, List.map_append, listXor_append]

private theorem subcubeInputs_length (w : Nat) (coords : List (Fin w)) (u : Fin w → Bool) :
    (subcubeInputs w coords u).length = 2 ^ coords.length := by
  induction coords generalizing u with
  | nil => rfl
  | cons i is ih =>
    rw [subcubeInputs, List.length_append, ih u, ih (flipAtFin w i u), List.length_cons,
        Nat.pow_succ]
    omega

private theorem subcubeInputs_eval_not_mem (w : Nat) (coords : List (Fin w))
    (u v : Fin w → Bool) (k : Fin w) (hk : k ∉ coords) (hv : v ∈ subcubeInputs w coords u) :
    v k = u k := by
  induction coords generalizing u with
  | nil =>
    simp only [subcubeInputs, List.mem_singleton] at hv
    rw [hv]
  | cons i is ih =>
    have hki : k ≠ i := fun h => hk (List.mem_cons.mpr (Or.inl h))
    have hkis : k ∉ is := fun h => hk (List.mem_cons.mpr (Or.inr h))
    rw [subcubeInputs, List.mem_append] at hv
    rcases hv with hv | hv
    · exact ih u hkis hv
    · rw [ih (flipAtFin w i u) hkis hv]
      dsimp only [flipAtFin]
      rw [ite_eq_right hki]

private theorem subcubeInputs_nodup (w : Nat) (coords : List (Fin w)) (u : Fin w → Bool)
    (hd : DistinctList coords) : (subcubeInputs w coords u).Nodup := by
  induction coords generalizing u with
  | nil => simp [subcubeInputs]
  | cons i is ih =>
    cases hd with
    | cons hi hdis =>
      rw [subcubeInputs, List.nodup_append]
      refine ⟨ih u hdis, ih (flipAtFin w i u) hdis, ?_⟩
      intro v1 hv1 v2 hv2 hEq
      subst hEq
      have e1 := subcubeInputs_eval_not_mem w is u v1 i hi hv1
      have e2 := subcubeInputs_eval_not_mem w is (flipAtFin w i u) v1 i hi hv2
      rw [e1] at e2
      dsimp only [flipAtFin] at e2
      simp only [↓reduceIte] at e2
      cases u i <;> simp at e2

private theorem filter_length_add_not {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !(p x))).length = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases hpa : p a <;> simp [hpa] <;> omega

private theorem filter_length_eq_of_nodup_subset {α : Type} [DecidableEq α] (L1 L2 : List α) (p : α → Bool)
    (hnd1 : L1.Nodup) (hnd2 : L2.Nodup) (hlen : L1.length = L2.length)
    (hsub : ∀ x ∈ L1, x ∈ L2) :
    (L1.filter p).length = (L2.filter p).length := by
  have h1 : (L1.filter p).length ≤ (L2.filter p).length :=
    length_le_of_subset (hnd1.filter p) (fun x hx => by
      rw [List.mem_filter] at hx ⊢
      exact ⟨hsub x hx.1, hx.2⟩)
  have h2 : (L1.filter (fun x => !(p x))).length ≤ (L2.filter (fun x => !(p x))).length :=
    length_le_of_subset (hnd1.filter _) (fun x hx => by
      rw [List.mem_filter] at hx ⊢
      exact ⟨hsub x hx.1, hx.2⟩)
  have s1 := filter_length_add_not L1 p
  have s2 := filter_length_add_not L2 p
  have _ := hnd2
  omega

private def finToWord (w : Nat) (v : Fin w → Bool) : List Bool :=
  (List.range w).map (fun q => if h : q < w then v ⟨q, h⟩ else false)

private theorem finToWord_length (w : Nat) (v : Fin w → Bool) : (finToWord w v).length = w := by
  simp [finToWord]

private theorem finToWord_getD (w : Nat) (v : Fin w → Bool) (j : Fin w) :
    (finToWord w v).getD j.val false = v j := by
  rw [List.getD_eq_getElem?_getD, finToWord, List.getElem?_map, List.getElem?_range j.isLt]
  simp [j.isLt]

private theorem finToWord_inj (w : Nat) (v1 v2 : Fin w → Bool)
    (h : finToWord w v1 = finToWord w v2) : v1 = v2 := by
  funext j
  rw [← finToWord_getD w v1 j, ← finToWord_getD w v2 j, h]

private theorem obsWord_one_finToWord (w : Nat) (Phi : (Fin w → Bool) → Bool) (v : Fin w → Bool) :
    (obsWord w 1 (fun l => Phi (fun j => l.getD j.val false)) (finToWord w v) == [true]) = Phi v := by
  have hstrip : strip (place 0 (finToWord w v)) (0 : Int) w = finToWord w v := by
    apply List.ext_getElem
    · rw [length_strip, finToWord_length]
    · intro i hi1 hi2
      rw [get_strip, Int.zero_add]
      unfold place Rule30OverlappingFactors.replaceTail
      have hnn : ¬ ((i : Int) < ((0 : Nat) : Int)) := by omega
      rw [ite_eq_right hnn]
      simp only [Int.natCast_zero, Int.sub_zero, Int.toNat_natCast]
      rw [List.getElem?_eq_getElem hi2, Option.getD_some]
  simp only [obsWord, List.range_one, List.map_singleton, Int.natCast_zero, hstrip]
  have harg : (fun j : Fin w => (finToWord w v).getD j.val false) = v :=
    funext (finToWord_getD w v)
  rw [harg]
  cases Phi v <;> rfl

/-- No minimal-span `Exact 1 w k d` observation of width `w ≥ 2` and lag `k ≥ 1` has ANF
degree `w`. -/
theorem no_top_degree_exact_factor_all_widths
    (w k : Nat) (d : Int) (hw : 2 ≤ w) (hk : 1 ≤ k)
    (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan (by omega : 1 ≤ w) Phi)
    (hEx : Exact 1 w k d (fun l => Phi (fun j => l.getD j.val false))) :
    HasDegreeAtMost (w - 1) w Phi := by
  intro coords hd hlen u
  have hlen_w : coords.length = w := by omega
  let P : List Bool → Bool := fun l => Phi (fun j => l.getD j.val false)
  have hnc : Nonconstant w P := nonconstant_of_minimalSpan (by omega) Phi hMS
  have hfc : fiberCount w 1 P [true] = 2 ^ (w - 1) :=
    local_factor_uniform_cylinder_balance w k d P (by omega) hk hnc hEx 1 (by omega) [true] rfl
  let L1 : List (List Bool) := (subcubeInputs w coords u).map (finToWord w)
  let L2 : List (List Bool) := allLists w
  have hnd1 : L1.Nodup :=
    nodup_map_of_inj (finToWord w) (subcubeInputs_nodup w coords u hd)
      (fun v1 _ v2 _ h => finToWord_inj w v1 v2 h)
  have hnd2 : L2.Nodup := allLists_nodup w
  have hLlen : L1.length = L2.length := by
    simp only [L1, L2, List.length_map, subcubeInputs_length, hlen_w, length_allLists]
  have hsub : ∀ x ∈ L1, x ∈ L2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
    exact Rule30FactorBalanceAndSurjectivity.mem_allLists_iff.mpr (finToWord_length w v)
  let q : List Bool → Bool := fun l => obsWord w 1 P l == [true]
  have hfeq := filter_length_eq_of_nodup_subset L1 L2 q hnd1 hnd2 hLlen hsub
  have hmap_len : (L1.filter q).length = ((subcubeInputs w coords u).filter Phi).length := by
    rw [show L1 = (subcubeInputs w coords u).map (finToWord w) from rfl, List.filter_map,
        List.length_map]
    congr 1; apply List.filter_congr; intro v _
    exact obsWord_one_finToWord w Phi v
  have hL2_eq : (L2.filter q).length = fiberCount w 1 P [true] := by
    unfold fiberCount
    rw [show 1 + w - 1 = w by omega]
  rw [iterBoolDeriv_eq_listXor, listXor_map_parity, ← hmap_len, hfeq, hL2_eq, hfc]
  have hpow : 2 ^ (w - 1) = 2 * 2 ^ (w - 2) := by
    rw [show w - 1 = (w - 2) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  simp [show 2 * 2 ^ (w - 2) % 2 = 0 by omega]

/-- No minimal-span local Boolean factor of Rule 30 of width `w ≥ 2` at any lag `k ≥ 1` has ANF
degree `w`. -/
theorem no_top_degree_local_factor_all_widths
    (w k : Nat) (hw : 2 ≤ w) (hk : 1 ≤ k)
    (Phi : (Fin w → Bool) → Bool)
    (hMS : MinimalSpan (by omega : 1 ≤ w) Phi)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    HasDegreeAtMost (w - 1) w Phi :=
  no_top_degree_exact_factor_all_widths w k 0 hw hk Phi hMS
    (exact_of_local_factor Phi G hLoc hFac)

/-- Every minimal-span width-5 local Boolean factor of Rule 30 at any lag `k ≥ 1` has ANF degree
at most 4. -/
theorem width_five_local_factor_degree_le_four
    (k : Nat) (hk : 1 ≤ k)
    (Phi : (Fin 5 → Bool) → Bool)
    (hMS : MinimalSpan (by omega : 1 ≤ 5) Phi)
    (r : Nat) (G : (Int → Bool) → (Int → Bool))
    (hLoc : OriginLocal r G)
    (hFac : ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) :
    HasDegreeAtMost 4 5 Phi :=
  no_top_degree_local_factor_all_widths 5 k (by omega) hk Phi hMS r G hLoc hFac

/-! ## Section 2: Width-5 quartic reversible local factors and width-6 inverse span -/

/-- Inverse window width of the `id`-th base quartic reversible width-5 rule: 5 for the 14
shift-involutive rules (`id < 14`) and 6 for the 4 asymmetric rules (`14 ≤ id`). -/
def w5InvWidth (id : Fin 18) : Nat := if id.val < 14 then 5 else 6

/-- Spatial shift recovered by `w5QuarticInv id q0` after applying `w5QuarticRule id q0`. -/
def w5InvShift (id : Fin 18) : Nat :=
  if id.val < 4 then 2
  else if id.val < 10 then 4
  else if id.val < 14 then 6
  else if id.val < 16 then 3
  else 6

private def w5QuarticMask (id : Fin 18) : Nat :=
  match id.val with
  | 0  => 0xc9cccccc | 1  => 0xccc6cccc | 2  => 0xcccc9ccc | 3  => 0xcccccc6c
  | 4  => 0xd2f0f0f0 | 5  => 0xf078f0f0 | 6  => 0xf0b4f0f0 | 7  => 0xf0f0d2f0
  | 8  => 0xf0f0e1f0 | 9  => 0xf0f0f0b4 | 10 => 0xef10ff00 | 11 => 0xfd02ff00
  | 12 => 0xff00bf40 | 13 => 0xff00f708 | 14 => 0xc64ec6cc | 15 => 0xcc9c8d9c
  | 16 => 0xd30eff00 | _  => 0xff008f34

private def w5InvMask (id : Fin 18) : Nat :=
  match id.val with
  | 14 => 0xf036f03cf036f0f0
  | 15 => 0xf0f093f0c3f093f0
  | 16 => 0xf102ff0cf10eff00
  | 17 => 0xff008f70cf00bf70
  | _  => w5QuarticMask id

/-- The 36 width-5 quartic reversible Boolean rules indexed by `id : Fin 18` and output offset
`q0 : Bool`. -/
def w5QuarticRule (id : Fin 18) (q0 : Bool) (u : Fin 5 → Bool) : Bool :=
  let mask : Nat :=
    match id.val with
    | 0  => 0xc9cccccc | 1  => 0xccc6cccc | 2  => 0xcccc9ccc | 3  => 0xcccccc6c
    | 4  => 0xd2f0f0f0 | 5  => 0xf078f0f0 | 6  => 0xf0b4f0f0 | 7  => 0xf0f0d2f0
    | 8  => 0xf0f0e1f0 | 9  => 0xf0f0f0b4 | 10 => 0xef10ff00 | 11 => 0xfd02ff00
    | 12 => 0xff00bf40 | 13 => 0xff00f708 | 14 => 0xc64ec6cc | 15 => 0xcc9c8d9c
    | 16 => 0xd30eff00 | _  => 0xff008f34
  let idx : Nat :=
    (u ⟨0, by omega⟩).toNat + 2 * ((u ⟨1, by omega⟩).toNat + 2 * ((u ⟨2, by omega⟩).toNat +
      2 * ((u ⟨3, by omega⟩).toNat + 2 * (u ⟨4, by omega⟩).toNat)))
  xor (mask.testBit idx) q0

/-- Local rule of the two-sided inverse of `PiB 1 (w5QuarticRule id q0)`, of width
`w5InvWidth id` (5 for `id < 14`, 6 for `14 ≤ id`). -/
def w5QuarticInvRule (id : Fin 18) (q0 : Bool) (v : Fin (w5InvWidth id) → Bool) : Bool :=
  let mask : Nat :=
    match id.val with
    | 0  => 0xc9cccccc | 1  => 0xccc6cccc | 2  => 0xcccc9ccc | 3  => 0xcccccc6c
    | 4  => 0xd2f0f0f0 | 5  => 0xf078f0f0 | 6  => 0xf0b4f0f0 | 7  => 0xf0f0d2f0
    | 8  => 0xf0f0e1f0 | 9  => 0xf0f0f0b4 | 10 => 0xef10ff00 | 11 => 0xfd02ff00
    | 12 => 0xff00bf40 | 13 => 0xff00f708 | 14 => 0xf036f03cf036f0f0
    | 15 => 0xf0f093f0c3f093f0 | 16 => 0xf102ff0cf10eff00 | _ => 0xff008f70cf00bf70
  let bit5 (k : Nat) (hk : k < 5) : Nat :=
    (xor (v ⟨k, by unfold w5InvWidth; split <;> omega⟩) q0).toNat
  let base := bit5 0 (by omega) + 2 * (bit5 1 (by omega) + 2 * (bit5 2 (by omega) +
    2 * (bit5 3 (by omega) + 2 * bit5 4 (by omega))))
  let idx : Nat :=
    if h : 5 < w5InvWidth id then base + 32 * (xor (v ⟨5, h⟩) q0).toNat else base
  mask.testBit idx

private theorem packFin_five (u : Fin 5 → Bool) :
    packFin 5 u = (u ⟨0, by omega⟩).toNat + 2 * ((u ⟨1, by omega⟩).toNat +
      2 * ((u ⟨2, by omega⟩).toNat + 2 * ((u ⟨3, by omega⟩).toNat + 2 * (u ⟨4, by omega⟩).toNat))) := rfl

private theorem packFin_six (u : Fin 6 → Bool) :
    packFin 6 u = (u ⟨0, by omega⟩).toNat + 2 * ((u ⟨1, by omega⟩).toNat +
      2 * ((u ⟨2, by omega⟩).toNat + 2 * ((u ⟨3, by omega⟩).toNat +
        2 * ((u ⟨4, by omega⟩).toNat + 2 * (u ⟨5, by omega⟩).toNat)))) := rfl

private theorem w5QuarticRule_eq_mask (id : Fin 18) (q0 : Bool) :
    w5QuarticRule id q0 = fun u : Fin 5 → Bool => xor ((w5QuarticMask id).testBit (packFin 5 u)) q0 := by
  funext u
  rw [packFin_five]
  rfl

private theorem w5QuarticInvRule_eq_mask (id : Fin 18) (q0 : Bool) :
    w5QuarticInvRule id q0 =
      fun v : Fin (w5InvWidth id) → Bool =>
        (w5InvMask id).testBit (packFin (w5InvWidth id) (fun j => xor (v j) q0)) := by
  funext v
  unfold w5QuarticInvRule
  have hmask : (match id.val with
    | 0  => 0xc9cccccc | 1  => 0xccc6cccc | 2  => 0xcccc9ccc | 3  => 0xcccccc6c
    | 4  => 0xd2f0f0f0 | 5  => 0xf078f0f0 | 6  => 0xf0b4f0f0 | 7  => 0xf0f0d2f0
    | 8  => 0xf0f0e1f0 | 9  => 0xf0f0f0b4 | 10 => 0xef10ff00 | 11 => 0xfd02ff00
    | 12 => 0xff00bf40 | 13 => 0xff00f708 | 14 => 0xf036f03cf036f0f0
    | 15 => 0xf0f093f0c3f093f0 | 16 => 0xf102ff0cf10eff00 | _ => 0xff008f70cf00bf70) = w5InvMask id := by
    rcases id with ⟨k, hk⟩
    unfold w5InvMask w5QuarticMask
    dsimp only
    match k with
    | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17 => rfl
    | _ + 18 => omega
  have hidx : (if h : 5 < w5InvWidth id then
      (xor (v ⟨0, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
        2 * ((xor (v ⟨1, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
          2 * ((xor (v ⟨2, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
            2 * ((xor (v ⟨3, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
              2 * (xor (v ⟨4, by unfold w5InvWidth; split <;> omega⟩) q0).toNat))) +
        32 * (xor (v ⟨5, h⟩) q0).toNat
    else
      (xor (v ⟨0, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
        2 * ((xor (v ⟨1, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
          2 * ((xor (v ⟨2, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
            2 * ((xor (v ⟨3, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
              2 * (xor (v ⟨4, by unfold w5InvWidth; split <;> omega⟩) q0).toNat)))) =
    packFin (w5InvWidth id) (fun j => xor (v j) q0) := by
    by_cases h14 : id.val < 14
    · have hw5 : w5InvWidth id = 5 := by unfold w5InvWidth; simp [h14]
      rw [dite_eq_right (by omega : ¬ 5 < w5InvWidth id)]
      rw [show packFin (w5InvWidth id) (fun j => xor (v j) q0) =
              packFin 5 (fun j => xor (v ⟨j.val, by omega⟩) q0) by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 5
            · rw [packFin_testBit _ _ ⟨k, by omega⟩, packFin_testBit 5 _ ⟨k, hk⟩]
            · have hge1 : 2 ^ w5InvWidth id ≤ 2 ^ k := by rw [hw5]; exact Nat.pow_le_pow_right (by decide) (by omega)
              have hge2 : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt _ _) hge1),
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt _ _) hge2)]]
      exact (packFin_five (fun j => xor (v ⟨j.val, by omega⟩) q0)).symm
    · have hw6 : w5InvWidth id = 6 := by unfold w5InvWidth; simp [h14]
      rw [dite_eq_left (by omega : 5 < w5InvWidth id)]
      have hpf : ∀ (u : Fin 6 → Bool),
          packFin 6 u = (u ⟨0, by omega⟩).toNat + 2 * ((u ⟨1, by omega⟩).toNat +
            2 * ((u ⟨2, by omega⟩).toNat + 2 * ((u ⟨3, by omega⟩).toNat +
              2 * (u ⟨4, by omega⟩).toNat))) + 32 * (u ⟨5, by omega⟩).toNat := by
        intro u; rw [packFin_six u]; omega
      rw [show packFin (w5InvWidth id) (fun j => xor (v j) q0) =
              packFin 6 (fun j => xor (v ⟨j.val, by omega⟩) q0) by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 6
            · rw [packFin_testBit _ _ ⟨k, by omega⟩, packFin_testBit 6 _ ⟨k, hk⟩]
            · have hge1 : 2 ^ w5InvWidth id ≤ 2 ^ k := by rw [hw6]; exact Nat.pow_le_pow_right (by decide) (by omega)
              have hge2 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt _ _) hge1),
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt _ _) hge2)]]
      exact (hpf (fun j => xor (v ⟨j.val, by omega⟩) q0)).symm
  change (match id.val with
    | 0  => 0xc9cccccc | 1  => 0xccc6cccc | 2  => 0xcccc9ccc | 3  => 0xcccccc6c
    | 4  => 0xd2f0f0f0 | 5  => 0xf078f0f0 | 6  => 0xf0b4f0f0 | 7  => 0xf0f0d2f0
    | 8  => 0xf0f0e1f0 | 9  => 0xf0f0f0b4 | 10 => 0xef10ff00 | 11 => 0xfd02ff00
    | 12 => 0xff00bf40 | 13 => 0xff00f708 | 14 => 0xf036f03cf036f0f0
    | 15 => 0xf0f093f0c3f093f0 | 16 => 0xf102ff0cf10eff00 | _ => 0xff008f70cf00bf70).testBit
    (if h : 5 < w5InvWidth id then
      (xor (v ⟨0, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
        2 * ((xor (v ⟨1, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
          2 * ((xor (v ⟨2, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
            2 * ((xor (v ⟨3, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
              2 * (xor (v ⟨4, by unfold w5InvWidth; split <;> omega⟩) q0).toNat))) +
        32 * (xor (v ⟨5, h⟩) q0).toNat
    else
      (xor (v ⟨0, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
        2 * ((xor (v ⟨1, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
          2 * ((xor (v ⟨2, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
            2 * ((xor (v ⟨3, by unfold w5InvWidth; split <;> omega⟩) q0).toNat +
              2 * (xor (v ⟨4, by unfold w5InvWidth; split <;> omega⟩) q0).toNat)))) = _
  rw [hmask, hidx]

/-- Explicit two-sided shift-commuting local inverse of `PiB 1 (w5QuarticRule id q0)`. -/
def w5QuarticInv (id : Fin 18) (q0 : Bool) (y : Int → Bool) (i : Int) : Bool :=
  PiB 1 (w5QuarticInvRule id q0) y (i - (w5InvShift id : Int))

private def evalSeqMask (m w tt : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | k, n + 1 =>
      bitCons (tt.testBit ((m >>> k) &&& (2 ^ w - 1))) (evalSeqMask m w tt (k + 1) n)

private theorem evalSeqMask_testBit (m w tt k n j : Nat) (hj : j < n) :
    (evalSeqMask m w tt k n).testBit j = tt.testBit ((m >>> (k + j)) &&& (2 ^ w - 1)) := by
  induction n generalizing k j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rw [evalSeqMask, bitCons_testBit_zero, Nat.add_zero]
    | succ j =>
      rw [evalSeqMask, bitCons_testBit_succ, ih (k + 1) j (by omega)]
      congr 1; congr 1; congr 1; omega

private def checkCompPair (tt1 w1 tt2 w2 sh : Nat) : Bool :=
  let total := w1 + w2 - 1
  Nat.rec true (fun m ih =>
    let y := evalSeqMask m w1 tt1 0 w2
    Bool.and (Bool.not (Bool.xor (tt2.testBit y) (m.testBit sh))) ih) (2 ^ total)

private theorem checkCompPair_spec (tt1 w1 tt2 w2 sh : Nat)
    (h : checkCompPair tt1 w1 tt2 w2 sh = true)
    (m : Nat) (hm : m < 2 ^ (w1 + w2 - 1)) :
    tt2.testBit (evalSeqMask m w1 tt1 0 w2) = m.testBit sh := by
  have hall : ∀ n,
      Nat.rec true (fun x ih =>
        Bool.and (Bool.not (Bool.xor (tt2.testBit (evalSeqMask x w1 tt1 0 w2)) (x.testBit sh))) ih) n = true →
      ∀ x, x < n → tt2.testBit (evalSeqMask x w1 tt1 0 w2) = x.testBit sh := by
    intro n hn x hx
    induction n with
    | zero => omega
    | succ n ih =>
      dsimp only at hn; rw [Bool.and_eq_true] at hn
      by_cases hxn : x = n
      · subst hxn
        cases ha : tt2.testBit (evalSeqMask x w1 tt1 0 w2) <;> cases hb : x.testBit sh <;> simp_all
      · exact ih hn.2 (by omega)
  exact hall (2 ^ (w1 + w2 - 1)) h m hm

private def checkW5Id (idNat : Nat) : Bool :=
  if h : idNat < 18 then
    let id : Fin 18 := ⟨idNat, h⟩
    let wI := w5InvWidth id
    let sh := w5InvShift id
    let tt := w5QuarticMask id
    let inv := w5InvMask id
    checkCompPair tt 5 inv wI sh && checkCompPair inv wI tt 5 sh
  else true

private theorem checkW5Id_all_ok :
    Nat.rec true (fun k ih => checkW5Id k && ih) 18 = true := by
  decide +kernel

private theorem checkW5Id_spec (id : Fin 18) :
    checkCompPair (w5QuarticMask id) 5 (w5InvMask id) (w5InvWidth id) (w5InvShift id) = true ∧
    checkCompPair (w5InvMask id) (w5InvWidth id) (w5QuarticMask id) 5 (w5InvShift id) = true := by
  have hall : ∀ n,
      Nat.rec true (fun k ih => checkW5Id k && ih) n = true →
      ∀ k, k < n → checkW5Id k = true := by
    intro n hn k hk
    induction n with
    | zero => omega
    | succ n ih =>
      dsimp only at hn; rw [Bool.and_eq_true] at hn
      by_cases hkn : k = n
      · subst hkn; exact hn.1
      · exact ih hn.2 (by omega)
  have hk := hall 18 checkW5Id_all_ok id.val id.isLt
  unfold checkW5Id at hk
  simp only [id.isLt, ↓reduceDIte, Bool.and_eq_true] at hk
  exact hk

private theorem forall_fin18 {P : Fin 18 → Prop} (f : Fin 18 → Bool)
    (hf : ∀ id, f id = true → P id)
    (hok : Nat.rec true (fun k ih => (if h : k < 18 then f ⟨k, h⟩ else true) && ih) 18 = true) :
    ∀ id : Fin 18, P id := by
  have hall : ∀ n,
      Nat.rec true (fun k ih => (if h : k < 18 then f ⟨k, h⟩ else true) && ih) n = true →
      ∀ k, k < n → (if h : k < 18 then f ⟨k, h⟩ else true) = true := by
    intro n hn k hk; induction n with
    | zero => omega
    | succ n ih =>
      dsimp only at hn; rw [Bool.and_eq_true] at hn
      by_cases hkn : k = n
      · subst hkn; exact hn.1
      · exact ih hn.2 (by omega)
  intro id
  have h := hall 18 hok id.val id.isLt
  simp only [id.isLt, ↓reduceDIte] at h
  exact hf id h

private theorem w5InvShift_lt : ∀ id : Fin 18, w5InvShift id < 5 + w5InvWidth id - 1 :=
  forall_fin18 (fun id => decide (w5InvShift id < 5 + w5InvWidth id - 1))
    (fun _ h => of_decide_eq_true h) (by decide +kernel)

private theorem w5InvBounds : ∀ id : Fin 18, w5InvWidth id ≤ 6 ∧ w5InvShift id ≤ 6 :=
  forall_fin18 (fun id => decide (w5InvWidth id ≤ 6 ∧ w5InvShift id ≤ 6))
    (fun _ h => of_decide_eq_true h) (by decide +kernel)

private theorem w5QuarticMask_lt : ∀ id : Fin 18, w5QuarticMask id < 2 ^ 32 :=
  forall_fin18 (fun id => decide (w5QuarticMask id < 2 ^ 32))
    (fun _ h => of_decide_eq_true h) (by decide +kernel)

private theorem piB_comp_mask_bound (tt1 w1 tt2 w2 sh : Nat) (hsh : sh < w1 + w2 - 1)
    (h : checkCompPair tt1 w1 tt2 w2 sh = true)
    (x : Int → Bool) (i : Int) :
    PiB 1 (fun v : Fin w2 → Bool => tt2.testBit (packFin w2 v))
      (PiB 1 (fun u : Fin w1 → Bool => tt1.testBit (packFin w1 u)) x) i =
    x (i + (sh : Int)) := by
  let total := w1 + w2 - 1
  let m := packBitsFrom 0 total (fun j => x (i + (j : Int)))
  have hm_lt : m < 2 ^ total := packBitsFrom_lt 0 total _
  have hm_bit : ∀ j, j < total → m.testBit j = x (i + (j : Int)) := by
    intro j hj
    rw [packBitsFrom_testBit 0 total _ j hj, Nat.zero_add]
  have hpack : packFin w2 (fun j : Fin w2 =>
      PiB 1 (fun u : Fin w1 → Bool => tt1.testBit (packFin w1 u)) x (((1 : Nat) : Int) * i + (j.val : Int))) =
      evalSeqMask m w1 tt1 0 w2 := by
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < w2
    · rw [packFin_testBit w2 _ ⟨j, hj⟩, evalSeqMask_testBit m w1 tt1 0 w2 j hj, Nat.zero_add]
      dsimp only [PiB]; congr 1
      apply Nat.eq_of_testBit_eq; intro b
      by_cases hb : b < w1
      · rw [packFin_testBit w1 _ ⟨b, hb⟩, Nat.and_two_pow_sub_one_eq_mod,
            Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and,
            Nat.testBit_shiftRight, hm_bit (j + b) (by omega)]
        dsimp only; apply congrArg x; omega
      · have hge : 2 ^ w1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        have hlt1 := packFin_lt w1 (fun q : Fin w1 => x (((1 : Nat) : Int) * (((1 : Nat) : Int) * i + (j : Int)) + (q.val : Int)))
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hge),
            Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
        simp [hb]
    · have hge : 2 ^ w2 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt1 := packFin_lt w2 (fun q : Fin w2 =>
        PiB 1 (fun u : Fin w1 → Bool => tt1.testBit (packFin w1 u)) x (((1 : Nat) : Int) * i + (q.val : Int)))
      have hlt2 : evalSeqMask m w1 tt1 0 w2 < 2 ^ w2 := by
        have aux : ∀ k n, evalSeqMask m w1 tt1 k n < 2 ^ n := by
          intro k n; induction n generalizing k with
          | zero => simp [evalSeqMask]
          | succ n ih => exact bitCons_lt (ih (k + 1))
        exact aux 0 w2
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hge),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 hge)]
  change tt2.testBit (packFin w2 (fun j : Fin w2 =>
    PiB 1 (fun u : Fin w1 → Bool => tt1.testBit (packFin w1 u)) x (((1 : Nat) : Int) * i + (j.val : Int)))) = x (i + (sh : Int))
  rw [hpack, checkCompPair_spec tt1 w1 tt2 w2 sh h m hm_lt, hm_bit sh hsh]

private theorem w5Quartic_left_inv (id : Fin 18) (q0 : Bool) (x : Int → Bool) :
    w5QuarticInv id q0 (PiB 1 (w5QuarticRule id q0) x) = x := by
  funext i
  unfold w5QuarticInv
  rw [w5QuarticInvRule_eq_mask, w5QuarticRule_eq_mask]
  have hcancel : (fun j : Fin (w5InvWidth id) =>
      xor (PiB 1 (fun u : Fin 5 → Bool => xor ((w5QuarticMask id).testBit (packFin 5 u)) q0) x
        (((1 : Nat) : Int) * (i - (w5InvShift id : Int)) + (j.val : Int))) q0) =
      (fun j : Fin (w5InvWidth id) =>
      PiB 1 (fun u : Fin 5 → Bool => (w5QuarticMask id).testBit (packFin 5 u)) x
        (((1 : Nat) : Int) * (i - (w5InvShift id : Int)) + (j.val : Int))) := by
    funext j; dsimp only [PiB]
    cases (w5QuarticMask id).testBit (packFin 5 _) <;> cases q0 <;> rfl
  change (w5InvMask id).testBit (packFin (w5InvWidth id) (fun j : Fin (w5InvWidth id) =>
    xor (PiB 1 (fun u : Fin 5 → Bool => xor ((w5QuarticMask id).testBit (packFin 5 u)) q0) x
      (((1 : Nat) : Int) * (i - (w5InvShift id : Int)) + (j.val : Int))) q0)) = x i
  rw [hcancel]
  have hc := piB_comp_mask_bound (w5QuarticMask id) 5 (w5InvMask id) (w5InvWidth id) (w5InvShift id)
    (w5InvShift_lt id) (checkW5Id_spec id).1 x (i - (w5InvShift id : Int))
  change (w5InvMask id).testBit (packFin (w5InvWidth id) (fun j : Fin (w5InvWidth id) =>
    PiB 1 (fun u : Fin 5 → Bool => (w5QuarticMask id).testBit (packFin 5 u)) x
      (((1 : Nat) : Int) * (i - (w5InvShift id : Int)) + (j.val : Int)))) = _ at hc
  rw [hc]; apply congrArg x; omega

private theorem w5Quartic_right_inv (id : Fin 18) (q0 : Bool) (y : Int → Bool) :
    PiB 1 (w5QuarticRule id q0) (w5QuarticInv id q0 y) = y := by
  funext i
  have hq : PiB 1 (w5QuarticRule id q0) (w5QuarticInv id q0 y) i =
      xor (PiB 1 (fun u : Fin 5 → Bool => (w5QuarticMask id).testBit (packFin 5 u)) (w5QuarticInv id q0 y) i) q0 := by
    simp only [PiB, w5QuarticRule_eq_mask]
  rw [hq]
  let y0 : Int → Bool := fun p => xor (y p) q0
  have hinv_eq : w5QuarticInv id q0 y =
      shiftCfg (-(w5InvShift id : Int))
        (PiB 1 (fun v : Fin (w5InvWidth id) → Bool => (w5InvMask id).testBit (packFin (w5InvWidth id) v)) y0) := by
    funext p; unfold w5QuarticInv shiftCfg; rw [w5QuarticInvRule_eq_mask]
    dsimp only [PiB, y0]
    apply congrArg (w5InvMask id).testBit; apply congrArg (packFin (w5InvWidth id)); funext j
    apply congrArg (fun b => xor b q0); apply congrArg y; omega
  rw [hinv_eq, piB_one_shiftCommutes _ (-(w5InvShift id : Int)) _ i]
  unfold shiftCfg
  have hsh : w5InvShift id < w5InvWidth id + 5 - 1 := by
    have := w5InvShift_lt id; omega
  have hc := piB_comp_mask_bound (w5InvMask id) (w5InvWidth id) (w5QuarticMask id) 5 (w5InvShift id)
    hsh (checkW5Id_spec id).2 y0 (i + -(w5InvShift id : Int))
  rw [hc, show i + -(w5InvShift id : Int) + (w5InvShift id : Int) = i by omega]
  dsimp only [y0]
  cases y i <;> cases q0 <;> rfl

/-- The 14 base rules `w5QuarticRule id false` (`id.val < 14`) are involutive up to spatial shift
`w5InvShift id` (2, 4, or 6). -/
theorem w5Quartic_involutive_shift (id : Fin 18) (hid : id.val < 14) (x : Int → Bool) (i : Int) :
    PiB 1 (w5QuarticRule id false) (PiB 1 (w5QuarticRule id false) x) i =
      x (i + (w5InvShift id : Int)) := by
  have hmask_eq : w5InvMask id = w5QuarticMask id := by
    unfold w5InvMask
    rcases id with ⟨v, hv⟩
    dsimp only at hid ⊢
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl
    | 14 | 15 | 16 | 17 => omega
  have hw_eq : w5InvWidth id = 5 := by unfold w5InvWidth; simp [hid]
  have hsh : w5InvShift id < 5 + 5 - 1 := by
    have := w5InvShift_lt id; rw [hw_eq] at this; exact this
  have h1 := (checkW5Id_spec id).1
  rw [hmask_eq, hw_eq] at h1
  have hbase : w5QuarticRule id false = fun u : Fin 5 → Bool => (w5QuarticMask id).testBit (packFin 5 u) := by
    funext u; rw [w5QuarticRule_eq_mask]; exact Bool.xor_false _
  rw [hbase]
  exact piB_comp_mask_bound (w5QuarticMask id) 5 (w5QuarticMask id) 5 (w5InvShift id) hsh h1 x i

private theorem w5QuarticInv_shiftCommutes (id : Fin 18) (q0 : Bool) :
    ShiftCommutes (w5QuarticInv id q0) := by
  intro d y i
  unfold w5QuarticInv shiftCfg PiB
  congr 1; funext j; dsimp only; apply congrArg y; omega

private theorem w5QuarticInv_originLocal (id : Fin 18) (q0 : Bool) :
    OriginLocal 6 (w5QuarticInv id q0) := by
  intro y1 y2 hag
  unfold w5QuarticInv PiB
  congr 1; funext j
  have ⟨hw_le, hsh_le⟩ := w5InvBounds id
  have hlt := j.isLt
  rw [hag (((1 : Nat) : Int) * (0 - (w5InvShift id : Int)) + (j.val : Int)) (by omega) (by omega)]

private theorem xor_ne_iff (a b c : Bool) : xor a c ≠ xor b c ↔ a ≠ b := by
  cases a <;> cases b <;> cases c <;> decide

private theorem minimalSpan_of_depChecks {w : Nat} (hw : 1 ≤ w) (tt : Nat) (q0 : Bool)
    (h0 : checkDep0Go tt (2 ^ (w - 1)) = true)
    (hL : checkDepLastGo (2 ^ (w - 1)) tt (2 ^ (w - 1)) = true) :
    MinimalSpan hw (fun u : Fin w → Bool => xor (tt.testBit (packFin w u)) q0) := by
  let Phi : (Fin w → Bool) → Bool := fun u => xor (tt.testBit (packFin w u)) q0
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_pred_mul w hw
  have hget0 : ∀ n, checkDep0Go tt n = true → ∃ s, s < n ∧ tt.testBit (2 * s) ≠ tt.testBit (1 + 2 * s) := by
    intro n hn; induction n with
    | zero => cases hn
    | succ n ih =>
      unfold checkDep0Go at hn; dsimp only at hn; rw [Bool.or_eq_true] at hn
      rcases hn with he | hr
      · exact ⟨n, by omega, bool_xor_eq_true.mp he⟩
      · obtain ⟨s, hs, hne⟩ := ih hr; exact ⟨s, by omega, hne⟩
  have hgetL : ∀ n, checkDepLastGo (2 ^ (w - 1)) tt n = true →
      ∃ s, s < n ∧ tt.testBit s ≠ tt.testBit (s + 2 ^ (w - 1)) := by
    intro n hn; induction n with
    | zero => cases hn
    | succ n ih =>
      unfold checkDepLastGo at hn; dsimp only at hn; rw [Bool.or_eq_true] at hn
      rcases hn with he | hr
      · exact ⟨n, by omega, bool_xor_eq_true.mp he⟩
      · obtain ⟨s, hs, hne⟩ := ih hr; exact ⟨s, by omega, hne⟩
  have hpf_mask : ∀ m, m < 2 ^ w → packFin w (fun j : Fin w => m.testBit j.val) = m := by
    intro m hm; apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < w
    · exact packFin_testBit w _ ⟨j, hj⟩
    · have hge : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt w _) hge),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hge)]
  constructor
  · obtain ⟨s, hs, hne⟩ := hget0 (2 ^ (w - 1)) h0
    let m1 := 2 * s
    let m2 := 1 + 2 * s
    refine ⟨fun j => m1.testBit j.val, fun j => m2.testBit j.val, ?_, ?_⟩
    · intro j hj
      dsimp only
      have hjpos : 1 ≤ j.val := by omega
      cases hjd : j.val with
      | zero => omega
      | succ j' =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        congr 1; omega
    · dsimp only [Phi]
      rw [hpf_mask m1 (by omega), hpf_mask m2 (by omega)]
      exact (xor_ne_iff _ _ q0).mpr hne
  · obtain ⟨s, hs, hne⟩ := hgetL (2 ^ (w - 1)) hL
    let m1 := s
    let m2 := s + 2 ^ (w - 1)
    refine ⟨fun j => m1.testBit j.val, fun j => m2.testBit j.val, ?_, ?_⟩
    · intro j hj
      dsimp only
      have hjlt : j.val < w - 1 := by omega
      have h1 : m1.testBit j.val = (m1 % 2 ^ (w - 1)).testBit j.val := by
        rw [Nat.testBit_mod_two_pow]; simp [hjlt]
      have h2 : m2.testBit j.val = (m2 % 2 ^ (w - 1)).testBit j.val := by
        rw [Nat.testBit_mod_two_pow]; simp [hjlt]
      rw [h1, h2]; congr 1
      dsimp only [m1, m2]; rw [Nat.add_mod_right]
    · dsimp only [Phi]
      rw [hpf_mask m1 (by omega), hpf_mask m2 (by omega)]
      exact (xor_ne_iff _ _ q0).mpr hne

private theorem not_lp_of_checkLP_false {w : Nat} (hw : 1 ≤ w) (tt : Nat) (q0 : Bool)
    (h : checkLPGo tt (2 ^ (w - 1)) = false) :
    ¬ IsLeftPermutive w (fun u : Fin w → Bool => xor (tt.testBit (packFin w u)) q0) := by
  have hget : ∀ n, checkLPGo tt n = false → ∃ s, s < n ∧ tt.testBit (2 * s) = tt.testBit (1 + 2 * s) := by
    intro n hn; induction n with
    | zero => cases hn
    | succ n ih =>
      unfold checkLPGo at hn; dsimp only at hn; rw [Bool.and_eq_false_iff] at hn
      rcases hn with he | hr
      · refine ⟨n, by omega, ?_⟩
        cases h1 : tt.testBit (2 * n) <;> cases h2 : tt.testBit (1 + 2 * n) <;> simp_all
      · obtain ⟨s, hs, heq⟩ := ih hr; exact ⟨s, by omega, heq⟩
  obtain ⟨s, hs, heq⟩ := hget (2 ^ (w - 1)) h
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_pred_mul w hw
  have hpf_mask : ∀ m, m < 2 ^ w → packFin w (fun j : Fin w => m.testBit j.val) = m := by
    intro m hm; apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < w
    · exact packFin_testBit w _ ⟨j, hj⟩
    · have hge : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt w _) hge),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hge)]
  rintro ⟨_, hLP⟩
  let m1 := 2 * s
  let m2 := 1 + 2 * s
  apply hLP (fun j => m1.testBit j.val) (fun j => m2.testBit j.val)
  · intro j hj
    cases hjd : j.val with
    | zero => exact False.elim (hj hjd)
    | succ j' => rw [Nat.testBit_succ, Nat.testBit_succ]; congr 1; omega
  · rw [Nat.testBit_zero, Nat.testBit_zero]; simp [m1, m2, show (1 + 2 * s) % 2 = 1 by omega]
  · dsimp only; rw [hpf_mask m1 (by omega), hpf_mask m2 (by omega), heq]

private theorem not_rp_of_checkRP_false {w : Nat} (hw : 1 ≤ w) (tt : Nat) (q0 : Bool)
    (h : checkRPGo (2 ^ (w - 1)) tt (2 ^ (w - 1)) = false) :
    ¬ IsRightPermutive w (fun u : Fin w → Bool => xor (tt.testBit (packFin w u)) q0) := by
  have hget : ∀ n, checkRPGo (2 ^ (w - 1)) tt n = false →
      ∃ s, s < n ∧ tt.testBit s = tt.testBit (s + 2 ^ (w - 1)) := by
    intro n hn; induction n with
    | zero => cases hn
    | succ n ih =>
      unfold checkRPGo at hn; dsimp only at hn; rw [Bool.and_eq_false_iff] at hn
      rcases hn with he | hr
      · refine ⟨n, by omega, ?_⟩
        cases h1 : tt.testBit n <;> cases h2 : tt.testBit (n + 2 ^ (w - 1)) <;> simp_all
      · obtain ⟨s, hs, heq⟩ := ih hr; exact ⟨s, by omega, heq⟩
  obtain ⟨s, hs, heq⟩ := hget (2 ^ (w - 1)) h
  have h2w : 2 ^ w = 2 * 2 ^ (w - 1) := two_pow_pred_mul w hw
  have hpf_mask : ∀ m, m < 2 ^ w → packFin w (fun j : Fin w => m.testBit j.val) = m := by
    intro m hm; apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < w
    · exact packFin_testBit w _ ⟨j, hj⟩
    · have hge : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt w _) hge),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hge)]
  rintro ⟨_, hRP⟩
  let m1 := s
  let m2 := s + 2 ^ (w - 1)
  apply hRP (fun j => m1.testBit j.val) (fun j => m2.testBit j.val)
  · intro j hj
    have hjlt : j.val < w - 1 := by omega
    have h1 : m1.testBit j.val = (m1 % 2 ^ (w - 1)).testBit j.val := by
      rw [Nat.testBit_mod_two_pow]; simp [hjlt]
    have h2 : m2.testBit j.val = (m2 % 2 ^ (w - 1)).testBit j.val := by
      rw [Nat.testBit_mod_two_pow]; simp [hjlt]
    rw [h1, h2]; congr 1; dsimp only [m1, m2]; rw [Nat.add_mod_right]
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hp : 0 < 2 ^ (w - 1) := Nat.pow_pos (by decide)
    have h1 : m1 / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt hs
    have h2 : m2 / 2 ^ (w - 1) = 1 := by
      dsimp only [m2]
      rw [Nat.add_div_right _ hp, Nat.div_eq_of_lt hs]
    simp [h1, h2]
  · dsimp only; rw [hpf_mask m1 (by omega), hpf_mask m2 (by omega), heq]

private def w5QuarticPropsOk : Bool :=
  Nat.rec true (fun k ih =>
    (if h : k < 18 then
      let id : Fin 18 := ⟨k, h⟩
      let tt := w5QuarticMask id
      checkDep0Go tt 16 &&
      checkDepLastGo 16 tt 16 &&
      !(checkLPGo tt 16) &&
      !(checkRPGo 16 tt 16) &&
      (if 14 ≤ k then
        checkDep0Go (w5InvMask id) 32 && checkDepLastGo 32 (w5InvMask id) 32
       else true)
     else true) && ih) 18

private theorem w5QuarticProps_all_ok : w5QuarticPropsOk = true := by
  decide +kernel

private theorem w5QuarticProps_spec (id : Fin 18) :
    checkDep0Go (w5QuarticMask id) 16 = true ∧
    checkDepLastGo 16 (w5QuarticMask id) 16 = true ∧
    checkLPGo (w5QuarticMask id) 16 = false ∧
    checkRPGo 16 (w5QuarticMask id) 16 = false ∧
    (14 ≤ id.val →
      checkDep0Go (w5InvMask id) 32 = true ∧
      checkDepLastGo 32 (w5InvMask id) 32 = true) := by
  have hall : ∀ n,
      Nat.rec true (fun k ih =>
        (if h : k < 18 then
          let id : Fin 18 := ⟨k, h⟩
          let tt := w5QuarticMask id
          checkDep0Go tt 16 &&
          checkDepLastGo 16 tt 16 &&
          !(checkLPGo tt 16) &&
          !(checkRPGo 16 tt 16) &&
          (if 14 ≤ k then
            checkDep0Go (w5InvMask id) 32 && checkDepLastGo 32 (w5InvMask id) 32
           else true)
         else true) && ih) n = true →
      ∀ k, k < n →
        (if h : k < 18 then
          let id : Fin 18 := ⟨k, h⟩
          let tt := w5QuarticMask id
          checkDep0Go tt 16 &&
          checkDepLastGo 16 tt 16 &&
          !(checkLPGo tt 16) &&
          !(checkRPGo 16 tt 16) &&
          (if 14 ≤ k then
            checkDep0Go (w5InvMask id) 32 && checkDepLastGo 32 (w5InvMask id) 32
           else true)
         else true) = true := by
    intro n hn k hk; induction n with
    | zero => omega
    | succ n ih =>
      dsimp only at hn; rw [Bool.and_eq_true] at hn
      by_cases hkn : k = n
      · subst hkn; exact hn.1
      · exact ih hn.2 (by omega)
  have h := hall 18 w5QuarticProps_all_ok id.val id.isLt
  simp only [id.isLt, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, fun hge => ?_⟩
  have h2 := h.2
  simp only [hge, ↓reduceIte, Bool.and_eq_true] at h2
  exact h2

private def skipCoords (skip : Nat) : List (Fin 5) :=
  match skip with
  | 0 => [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
  | 1 => [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
  | 2 => [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩]
  | 3 => [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩]
  | _ => [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩]

private def hasNonzeroDeriv4 (id : Fin 18) (q0 : Bool) : Bool :=
  iterBoolDeriv 5 (skipCoords 0) (w5QuarticRule id q0) (fun _ => false) ||
  iterBoolDeriv 5 (skipCoords 1) (w5QuarticRule id q0) (fun _ => false) ||
  iterBoolDeriv 5 (skipCoords 2) (w5QuarticRule id q0) (fun _ => false) ||
  iterBoolDeriv 5 (skipCoords 3) (w5QuarticRule id q0) (fun _ => false) ||
  iterBoolDeriv 5 (skipCoords 4) (w5QuarticRule id q0) (fun _ => false)

private theorem w5Quartic_hasNonzeroDeriv4 :
    ∀ id : Fin 18, hasNonzeroDeriv4 id false = true ∧ hasNonzeroDeriv4 id true = true :=
  forall_fin18 (fun id => hasNonzeroDeriv4 id false && hasNonzeroDeriv4 id true)
    (fun _ h => by rw [Bool.and_eq_true] at h; exact h) (by decide +kernel)

private theorem w5Quartic_not_degree_le_three (id : Fin 18) (q0 : Bool) :
    ¬ HasDegreeAtMost 3 5 (w5QuarticRule id q0) := by
  intro hDeg
  have hd : ∀ (a b c e : Fin 5), a.val ≠ b.val → a.val ≠ c.val → a.val ≠ e.val →
      b.val ≠ c.val → b.val ≠ e.val → c.val ≠ e.val →
      DistinctList [a, b, c, e] := fun a b c e hab hac hae hbc hbe hce =>
    .cons (by simp [Fin.ne_of_val_ne hab, Fin.ne_of_val_ne hac, Fin.ne_of_val_ne hae])
      (.cons (by simp [Fin.ne_of_val_ne hbc, Fin.ne_of_val_ne hbe])
        (.cons (by simp [Fin.ne_of_val_ne hce]) (.cons (by simp) .nil)))
  have hz0 := hDeg (skipCoords 0) (hd _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) rfl (fun _ => false)
  have hz1 := hDeg (skipCoords 1) (hd _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) rfl (fun _ => false)
  have hz2 := hDeg (skipCoords 2) (hd _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) rfl (fun _ => false)
  have hz3 := hDeg (skipCoords 3) (hd _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) rfl (fun _ => false)
  have hz4 := hDeg (skipCoords 4) (hd _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) rfl (fun _ => false)
  have hok : hasNonzeroDeriv4 id q0 = true := by
    cases q0
    · exact (w5Quartic_hasNonzeroDeriv4 id).1
    · exact (w5Quartic_hasNonzeroDeriv4 id).2
  unfold hasNonzeroDeriv4 at hok
  rw [hz0, hz1, hz2, hz3, hz4] at hok
  cases hok

private theorem w5Quartic_not_shifted_iterate (id : Fin 18) (q0 : Bool)
    (t : Nat) (c : Bool) :
    PiB 1 (w5QuarticRule id q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c := by
  intro heq
  have hnLP := not_lp_of_checkLP_false (by omega : 1 ≤ 5) (w5QuarticMask id) q0
    (w5QuarticProps_spec id).2.2.1
  apply hnLP
  refine ⟨by omega, fun v1 v2 htail hdiff0 => ?_⟩
  let x1 : Int → Bool := fun p => if h : 0 ≤ p ∧ p < 5 then v1 ⟨p.toNat, by omega⟩ else false
  let x2 : Int → Bool := fun p => if h : 0 ≤ p ∧ p < 5 then v2 ⟨p.toNat, by omega⟩ else false
  have hpi1 : PiB 1 (w5QuarticRule id q0) x1 0 = w5QuarticRule id q0 v1 := by
    unfold PiB; congr 1; funext j; dsimp only [x1]
    have hj : 0 ≤ ((1 : Nat) : Int) * 0 + (j.val : Int) ∧
        ((1 : Nat) : Int) * 0 + (j.val : Int) < 5 := by omega
    rw [dite_eq_left hj]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hpi2 : PiB 1 (w5QuarticRule id q0) x2 0 = w5QuarticRule id q0 v2 := by
    unfold PiB; congr 1; funext j; dsimp only [x2]
    have hj : 0 ≤ ((1 : Nat) : Int) * 0 + (j.val : Int) ∧
        ((1 : Nat) : Int) * 0 + (j.val : Int) < 5 := by omega
    rw [dite_eq_left hj]; congr 1; exact Fin.ext (by dsimp only; omega)
  have e1 := congrFun (congrFun heq x1) 0
  have e2 := congrFun (congrFun heq x2) 0
  rw [hpi1, Int.zero_add] at e1
  rw [hpi2, Int.zero_add] at e2
  rw [← w5QuarticRule_eq_mask, e1, e2]
  have hflip : evol x2 t (t : Int) = !(evol x1 t (t : Int)) := by
    apply evol_flip_leftmost t (t : Int)
    · intro q hq1 _
      dsimp only [x1, x2]
      by_cases hq5 : q < 5
      · have hin : 0 ≤ q ∧ q < 5 := by omega
        rw [dite_eq_left hin, dite_eq_left hin]
        exact (htail ⟨q.toNat, by omega⟩ (by dsimp only; omega)).symm
      · have hout : ¬ (0 ≤ q ∧ q < 5) := by omega
        rw [dite_eq_right hout, dite_eq_right hout]
    · dsimp only [x1, x2]
      have h0 : 0 ≤ (t : Int) - (t : Int) ∧ (t : Int) - (t : Int) < 5 := by omega
      rw [dite_eq_left h0, dite_eq_left h0]
      have hidx : (⟨((t : Int) - (t : Int)).toNat, by omega⟩ : Fin 5) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx]
      cases h1 : v1 ⟨0, by omega⟩ <;> cases h2 : v2 ⟨0, by omega⟩ <;> simp_all
  rw [hflip]
  cases evol x1 t (t : Int) <;> cases c <;> decide

/-- Every one of the 36 rules `w5QuarticRule id q0` (`id : Fin 18`, `q0 : Bool`) has minimal span
5, exact ANF degree 4, is neither left- nor right-permutive, has two-sided local inverse
`w5QuarticInv id q0`, admits a shift-commuting local update of radius `10 + k` at every lag
`k ≥ 1`, and equals no shifted Rule 30 iterate. -/
theorem w5Quartic_all_lag_non_iterate_factors
    (id : Fin 18) (k : Nat) (hk : 1 ≤ k) (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ 5) (w5QuarticRule id q0) ∧
    HasDegreeAtMost 4 5 (w5QuarticRule id q0) ∧
    ¬ HasDegreeAtMost 3 5 (w5QuarticRule id q0) ∧
    ¬ IsLeftPermutive 5 (w5QuarticRule id q0) ∧
    ¬ IsRightPermutive 5 (w5QuarticRule id q0) ∧
    (∀ x : Int → Bool, w5QuarticInv id q0 (PiB 1 (w5QuarticRule id q0) x) = x) ∧
    (∀ y : Int → Bool, PiB 1 (w5QuarticRule id q0) (w5QuarticInv id q0 y) = y) ∧
    (∃ G : (Int → Bool) → (Int → Bool), ShiftCommutes G ∧ OriginLocal (10 + k) G ∧
      ∀ x : Int → Bool, PiB 1 (w5QuarticRule id q0) (evol x k) = G (PiB 1 (w5QuarticRule id q0) x)) ∧
    (∀ (t : Nat) (c : Bool),
      PiB 1 (w5QuarticRule id q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c) := by
  have hp := w5QuarticProps_spec id
  have hMS : MinimalSpan (by omega : 1 ≤ 5) (w5QuarticRule id q0) := by
    rw [w5QuarticRule_eq_mask]
    exact minimalSpan_of_depChecks (by omega) (w5QuarticMask id) q0 hp.1 hp.2.1
  have hRev := reversible_is_local_factor 4 6 k
    (PiB 1 (w5QuarticRule id q0)) (w5QuarticInv id q0)
    (piB_one_shiftCommutes (w5QuarticRule id q0))
    (by simpa using piB_one_originLocal (w5QuarticRule id q0))
    (w5QuarticInv_shiftCommutes id q0)
    (w5QuarticInv_originLocal id q0)
    (w5Quartic_left_inv id q0)
  obtain ⟨G, hSCG, hLocG, hFacG⟩ := hRev
  have hRad : 4 + k + 6 = 10 + k := by omega
  rw [hRad] at hLocG
  have hDeg4 : HasDegreeAtMost 4 5 (w5QuarticRule id q0) :=
    width_five_local_factor_degree_le_four k hk (w5QuarticRule id q0) hMS (10 + k) G hLocG hFacG
  exact ⟨hMS, hDeg4, w5Quartic_not_degree_le_three id q0,
         not_lp_of_checkLP_false (by omega) (w5QuarticMask id) q0 hp.2.2.1,
         not_rp_of_checkRP_false (w := 5) (by omega) (w5QuarticMask id) q0 hp.2.2.2.1,
         w5Quartic_left_inv id q0, w5Quartic_right_inv id q0,
         ⟨G, hSCG, hLocG, hFacG⟩,
         w5Quartic_not_shifted_iterate id q0⟩

/-- Each of the four asymmetric width-5 quartic reversible rules (`14 ≤ id.val`) has a
minimal-span width-6 two-sided local inverse and admits no shifted local left inverse of width at
most 5. -/
theorem w5Quartic_asymmetric_inverse_span_six
    (id : Fin 18) (hid : 14 ≤ id.val) (q0 : Bool) :
    w5InvWidth id = 6 ∧
    MinimalSpan (by unfold w5InvWidth; split <;> omega : 1 ≤ w5InvWidth id) (w5QuarticInvRule id q0) ∧
    ∀ (w' : Nat) (_hw' : 1 ≤ w') (_hw5 : w' ≤ 5) (Psi : (Fin w' → Bool) → Bool) (s : Int),
      ¬ (∀ (x : Int → Bool) (i : Int),
        PiB 1 Psi (PiB 1 (w5QuarticRule id q0) x) (i - s) = x i) := by
  have hw6 : w5InvWidth id = 6 := by
    unfold w5InvWidth; rw [ite_eq_right (by omega : ¬ id.val < 14)]
  have hp := (w5QuarticProps_spec id).2.2.2.2 hid
  have hMS_false : MinimalSpan (by unfold w5InvWidth; split <;> omega : 1 ≤ w5InvWidth id)
      (fun u : Fin (w5InvWidth id) → Bool => xor ((w5InvMask id).testBit (packFin (w5InvWidth id) u)) false) := by
    have h0 : checkDep0Go (w5InvMask id) (2 ^ (w5InvWidth id - 1)) = true := by rw [hw6]; exact hp.1
    have hL : checkDepLastGo (2 ^ (w5InvWidth id - 1)) (w5InvMask id) (2 ^ (w5InvWidth id - 1)) = true := by
      rw [hw6]; exact hp.2
    exact minimalSpan_of_depChecks (by unfold w5InvWidth; split <;> omega) (w5InvMask id) false h0 hL
  have hMS_inv : MinimalSpan (by unfold w5InvWidth; split <;> omega : 1 ≤ w5InvWidth id) (w5QuarticInvRule id q0) := by
    constructor
    · obtain ⟨u1, u2, hag, hne⟩ := hMS_false.1
      refine ⟨fun j => xor (u1 j) q0, fun j => xor (u2 j) q0,
              fun j hj => by dsimp only; rw [hag j hj], ?_⟩
      rw [w5QuarticInvRule_eq_mask]; dsimp only
      have hxc : ∀ u : Fin (w5InvWidth id) → Bool, (fun j => xor (xor (u j) q0) q0) = u := by
        intro u; funext j; cases u j <;> cases q0 <;> rfl
      rw [hxc u1, hxc u2]; simpa [Bool.xor_false] using hne
    · obtain ⟨u1, u2, hag, hne⟩ := hMS_false.2
      refine ⟨fun j => xor (u1 j) q0, fun j => xor (u2 j) q0,
              fun j hj => by dsimp only; rw [hag j hj], ?_⟩
      rw [w5QuarticInvRule_eq_mask]; dsimp only
      have hxc : ∀ u : Fin (w5InvWidth id) → Bool, (fun j => xor (xor (u j) q0) q0) = u := by
        intro u; funext j; cases u j <;> cases q0 <;> rfl
      rw [hxc u1, hxc u2]; simpa [Bool.xor_false] using hne
  refine ⟨hw6, hMS_inv, ?_⟩
  intro w' hw' hw5 Psi s hLeft
  -- Surjectivity via right inverse forces `PiB 1 Psi y (-s) = w5QuarticInv id q0 y 0` for all `y`.
  have hEq0 : ∀ y : Int → Bool, PiB 1 Psi y (-s) = w5QuarticInv id q0 y 0 := by
    intro y
    have h1 := hLeft (w5QuarticInv id q0 y) 0
    rw [w5Quartic_right_inv id q0 y, Int.zero_sub] at h1
    exact h1
  let sh : Int := (w5InvShift id : Int)
  -- Window of `Psi` is `[-s, -s + w' - 1]`, while `w5QuarticInv` depends on both `-sh` and `-sh + 5`.
  by_cases hL : -s ≤ -sh
  · -- Then `-sh + 5 > -s + w' - 1`, contradicting dependence on coordinate 5 of `w5QuarticInvRule`.
    obtain ⟨u1, u2, hag, hne⟩ := hMS_inv.2
    let y1 : Int → Bool := fun p => if h : 0 ≤ p + sh ∧ p + sh < (w5InvWidth id : Int) then u1 ⟨(p + sh).toNat, by omega⟩ else false
    let y2 : Int → Bool := fun p => if h : 0 ≤ p + sh ∧ p + sh < (w5InvWidth id : Int) then u2 ⟨(p + sh).toNat, by omega⟩ else false
    have hpsi : PiB 1 Psi y1 (-s) = PiB 1 Psi y2 (-s) := by
      unfold PiB; congr 1; funext j
      dsimp only [y1, y2]
      have hlt : j.val < w' := j.isLt
      have hlt5 : ((1 : Nat) : Int) * (-s) + (j.val : Int) + sh < 5 := by omega
      by_cases hin : 0 ≤ ((1 : Nat) : Int) * (-s) + (j.val : Int) + sh ∧
          ((1 : Nat) : Int) * (-s) + (j.val : Int) + sh < (w5InvWidth id : Int)
      · rw [dite_eq_left hin, dite_eq_left hin]
        exact hag ⟨(((1 : Nat) : Int) * (-s) + (j.val : Int) + sh).toNat, by omega⟩ (by dsimp only; omega)
      · rw [dite_eq_right hin, dite_eq_right hin]
    have hi1 : w5QuarticInv id q0 y1 0 = w5QuarticInvRule id q0 u1 := by
      unfold w5QuarticInv PiB; congr 1; funext j; dsimp only [y1]
      have hin : 0 ≤ ((1 : Nat) : Int) * (0 - sh) + (j.val : Int) + sh ∧
          ((1 : Nat) : Int) * (0 - sh) + (j.val : Int) + sh < (w5InvWidth id : Int) := by omega
      rw [dite_eq_left hin]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hi2 : w5QuarticInv id q0 y2 0 = w5QuarticInvRule id q0 u2 := by
      unfold w5QuarticInv PiB; congr 1; funext j; dsimp only [y2]
      have hin : 0 ≤ ((1 : Nat) : Int) * (0 - sh) + (j.val : Int) + sh ∧
          ((1 : Nat) : Int) * (0 - sh) + (j.val : Int) + sh < (w5InvWidth id : Int) := by omega
      rw [dite_eq_left hin]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hEq0 y1, hEq0 y2, hi1, hi2] at hpsi
    exact hne hpsi
  · -- Then `-sh < -s`, contradicting dependence on coordinate 0 of `w5QuarticInvRule`.
    obtain ⟨u1, u2, hag, hne⟩ := hMS_inv.1
    let y1 : Int → Bool := fun p => if h : 0 ≤ p + sh ∧ p + sh < (w5InvWidth id : Int) then u1 ⟨(p + sh).toNat, by omega⟩ else false
    let y2 : Int → Bool := fun p => if h : 0 ≤ p + sh ∧ p + sh < (w5InvWidth id : Int) then u2 ⟨(p + sh).toNat, by omega⟩ else false
    have hpsi : PiB 1 Psi y1 (-s) = PiB 1 Psi y2 (-s) := by
      unfold PiB; congr 1; funext j
      dsimp only [y1, y2]
      have hpos : 0 < ((1 : Nat) : Int) * (-s) + (j.val : Int) + sh := by omega
      by_cases hin : 0 ≤ ((1 : Nat) : Int) * (-s) + (j.val : Int) + sh ∧
          ((1 : Nat) : Int) * (-s) + (j.val : Int) + sh < (w5InvWidth id : Int)
      · rw [dite_eq_left hin, dite_eq_left hin]
        exact hag ⟨(((1 : Nat) : Int) * (-s) + (j.val : Int) + sh).toNat, by omega⟩ (by dsimp only; omega)
      · rw [dite_eq_right hin, dite_eq_right hin]
    have hi1 : w5QuarticInv id q0 y1 0 = w5QuarticInvRule id q0 u1 := by
      unfold w5QuarticInv PiB; congr 1; funext j; dsimp only [y1]
      have hin : 0 ≤ ((1 : Nat) : Int) * (0 - sh) + (j.val : Int) + sh ∧
          ((1 : Nat) : Int) * (0 - sh) + (j.val : Int) + sh < (w5InvWidth id : Int) := by omega
      rw [dite_eq_left hin]; congr 1; exact Fin.ext (by dsimp only; omega)
    have hi2 : w5QuarticInv id q0 y2 0 = w5QuarticInvRule id q0 u2 := by
      unfold w5QuarticInv PiB; congr 1; funext j; dsimp only [y2]
      have hin : 0 ≤ ((1 : Nat) : Int) * (0 - sh) + (j.val : Int) + sh ∧
          ((1 : Nat) : Int) * (0 - sh) + (j.val : Int) + sh < (w5InvWidth id : Int) := by omega
      rw [dite_eq_left hin]; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hEq0 y1, hEq0 y2, hi1, hi2] at hpsi
    exact hne hpsi

private theorem w5QuarticMask_inj_ok :
    Nat.rec true (fun i ihi =>
      Nat.rec true (fun j ihj =>
        (if hi : i < 18 then if hj : j < 18 then
          if i == j then true else w5QuarticMask ⟨i, hi⟩ != w5QuarticMask ⟨j, hj⟩
         else true else true) && ihj) 18 && ihi) 18 = true := by
  decide +kernel

private theorem w5QuarticMask_zero_ok :
    Nat.rec true (fun i ih =>
      (if hi : i < 18 then !(w5QuarticMask ⟨i, hi⟩).testBit 0 else true) && ih) 18 = true := by
  decide +kernel

/-- The 36 quartic reversible rules `w5QuarticRule id q0` and the 2 cubic shifted two-step
iterates `evolRule 2 q0` are 38 pairwise distinct minimal-span width-5 local factors of
`evol · k` at every lag `k ≥ 1`. -/
theorem width_five_thirty_eight_distinct_factors :
    (∀ (id1 id2 : Fin 18) (q1 q2 : Bool),
      w5QuarticRule id1 q1 = w5QuarticRule id2 q2 ↔ id1 = id2 ∧ q1 = q2) ∧
    (∀ (q1 q2 : Bool), evolRule 2 q1 = evolRule 2 q2 ↔ q1 = q2) ∧
    (∀ (id : Fin 18) (q1 q2 : Bool), w5QuarticRule id q1 ≠ evolRule 2 q2) ∧
    (∀ (id : Fin 18) (q0 : Bool) (k : Nat), 1 ≤ k →
      MinimalSpan (by omega : 1 ≤ 5) (w5QuarticRule id q0) ∧
      ∃ (r : Nat) (G : (Int → Bool) → (Int → Bool)), OriginLocal r G ∧
        ∀ x : Int → Bool, PiB 1 (w5QuarticRule id q0) (evol x k) = G (PiB 1 (w5QuarticRule id q0) x)) ∧
    (∀ (q0 : Bool) (k : Nat),
      MinimalSpan (by omega : 1 ≤ 5) (evolRule 2 q0) ∧
      ∃ (r : Nat) (G : (Int → Bool) → (Int → Bool)), OriginLocal r G ∧
        ∀ x : Int → Bool, PiB 1 (evolRule 2 q0) (evol x k) = G (PiB 1 (evolRule 2 q0) x)) := by
  have hzero : ∀ id : Fin 18, (w5QuarticMask id).testBit 0 = false := by
    intro id
    have hall : ∀ n,
        Nat.rec true (fun i ih =>
          (if hi : i < 18 then !(w5QuarticMask ⟨i, hi⟩).testBit 0 else true) && ih) n = true →
        ∀ i, i < n → (if hi : i < 18 then !(w5QuarticMask ⟨i, hi⟩).testBit 0 else true) = true := by
      intro n hn i hi; induction n with
      | zero => omega
      | succ n ih =>
        dsimp only at hn; rw [Bool.and_eq_true] at hn
        by_cases hin : i = n
        · subst hin; exact hn.1
        · exact ih hn.2 (by omega)
    have h := hall 18 w5QuarticMask_zero_ok id.val id.isLt
    simp only [id.isLt, ↓reduceDIte, Bool.not_eq_true'] at h
    exact h
  have hne_mask : ∀ (id1 id2 : Fin 18), id1 ≠ id2 → w5QuarticMask id1 ≠ w5QuarticMask id2 := by
    intro id1 id2 hne
    have hall1 : ∀ n,
        Nat.rec true (fun i ihi =>
          Nat.rec true (fun j ihj =>
            (if hi : i < 18 then if hj : j < 18 then
              if i == j then true else w5QuarticMask ⟨i, hi⟩ != w5QuarticMask ⟨j, hj⟩
             else true else true) && ihj) 18 && ihi) n = true →
        ∀ i, i < n →
          Nat.rec true (fun j ihj =>
            (if hi : i < 18 then if hj : j < 18 then
              if i == j then true else w5QuarticMask ⟨i, hi⟩ != w5QuarticMask ⟨j, hj⟩
             else true else true) && ihj) 18 = true := by
      intro n hn i hi; induction n with
      | zero => omega
      | succ n ih =>
        dsimp only at hn; rw [Bool.and_eq_true] at hn
        by_cases hin : i = n
        · subst hin; exact hn.1
        · exact ih hn.2 (by omega)
    have hrow := hall1 18 w5QuarticMask_inj_ok id1.val id1.isLt
    have hall2 : ∀ n,
        Nat.rec true (fun j ihj =>
          (if hi : id1.val < 18 then if hj : j < 18 then
            if id1.val == j then true else w5QuarticMask ⟨id1.val, hi⟩ != w5QuarticMask ⟨j, hj⟩
           else true else true) && ihj) n = true →
        ∀ j, j < n →
          (if hi : id1.val < 18 then if hj : j < 18 then
            if id1.val == j then true else w5QuarticMask ⟨id1.val, hi⟩ != w5QuarticMask ⟨j, hj⟩
           else true else true) = true := by
      intro n hn j hj; induction n with
      | zero => omega
      | succ n ih =>
        dsimp only at hn; rw [Bool.and_eq_true] at hn
        by_cases hjn : j = n
        · subst hjn; exact hn.1
        · exact ih hn.2 (by omega)
    have hcell := hall2 18 hrow id2.val id2.isLt
    have hvne : id1.val ≠ id2.val := fun h => hne (Fin.ext h)
    simp only [id1.isLt, id2.isLt, ↓reduceDIte, show (id1.val == id2.val) = false from beq_false_of_ne hvne,
               Bool.false_eq_true, ↓reduceIte] at hcell
    exact bne_iff_ne.mp hcell
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro id1 id2 q1 q2
    constructor
    · intro heq
      have h0 := congrFun heq (fun _ => false)
      have hpf0 : packFin 5 (fun _ => false) = 0 := by decide +kernel
      rw [w5QuarticRule_eq_mask, w5QuarticRule_eq_mask] at h0; dsimp only at h0
      rw [hpf0, hzero id1, hzero id2, Bool.false_xor, Bool.false_xor] at h0
      subst h0
      refine ⟨?_, rfl⟩
      apply Classical.byContradiction
      intro hne
      have hmask_ne := hne_mask id1 id2 hne
      have hlt1 : w5QuarticMask id1 < 2 ^ 32 := w5QuarticMask_lt id1
      have hlt2 : w5QuarticMask id2 < 2 ^ 32 := w5QuarticMask_lt id2
      have hex : ∃ m : Nat, m < 32 ∧ (w5QuarticMask id1).testBit m ≠ (w5QuarticMask id2).testBit m := by
        apply Classical.byContradiction
        intro hno; apply hmask_ne; apply Nat.eq_of_testBit_eq; intro m
        by_cases hm : m < 32
        · exact Classical.byContradiction fun hd => hno ⟨m, hm, hd⟩
        · have hge : 2 ^ 32 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt1 hge),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 hge)]
      obtain ⟨m, hm, hbit⟩ := hex
      let u : Fin 5 → Bool := fun j => m.testBit j.val
      have hpf : packFin 5 u = m := by
        apply Nat.eq_of_testBit_eq; intro j
        by_cases hj : j < 5
        · exact packFin_testBit 5 u ⟨j, hj⟩
        · have hge : 2 ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt 5 u) hge),
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm hge)]
      have hu := congrFun heq u
      rw [w5QuarticRule_eq_mask, w5QuarticRule_eq_mask] at hu; dsimp only at hu
      rw [hpf] at hu
      exact (xor_ne_iff _ _ q1).mpr hbit hu
    · rintro ⟨rfl, rfl⟩; rfl
  · intro q1 q2
    constructor
    · intro heq
      have h1 := (shifted_iterate_le_two_is_cubic_factor 2 1 (by omega) q1).2.2.2.1 (fun _ => false) 0
      have h2 := (shifted_iterate_le_two_is_cubic_factor 2 1 (by omega) q2).2.2.2.1 (fun _ => false) 0
      rw [heq, Int.zero_add, Rule30LightCone.evol_const_false 2 ((2 : Nat) : Int), Bool.false_xor] at h1
      rw [Int.zero_add, Rule30LightCone.evol_const_false 2 ((2 : Nat) : Int), Bool.false_xor] at h2
      exact h1.symm.trans h2
    · rintro rfl; rfl
  · intro id q1 q2 heq
    have hdeg3 : HasDegreeAtMost 3 5 (w5QuarticRule id q1) := by
      rw [heq]; exact (evol_two_exact_degree_three q2).1
    exact w5Quartic_not_degree_le_three id q1 hdeg3
  · intro id q0 k hk
    obtain ⟨hMS, _, _, _, _, _, _, ⟨G, _, hLoc, hFac⟩, _⟩ :=
      w5Quartic_all_lag_non_iterate_factors id k hk q0
    exact ⟨hMS, 10 + k, G, hLoc, hFac⟩
  · intro q0 k
    obtain ⟨hMS, _, _, _, G, hLoc, hFac⟩ :=
      shifted_iterate_le_two_is_cubic_factor 2 k (by omega) q0
    exact ⟨hMS, k, G, hLoc, hFac⟩

/-! ## Section 3: Width-5 non-permutive cubic exclusion and classification -/

open Ruliology.CellularAutomata.Rule30Certificates.WidthFiveFactors

private theorem nat_xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
private theorem nat_lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
private theorem nat_land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
private theorem nat_shr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl

private theorem nat_beq_eq_false_iff_ne {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · constructor
    · intro _ he; subst he; rw [Nat.beq_refl] at h; cases h
    · intro _; rfl
  · constructor
    · intro hf; cases hf
    · intro hne; exact False.elim (hne (Nat.beq_eq.mp h))

private theorem nat_ble_eq_false_iff {a b : Nat} : Nat.ble a b = false ↔ ¬ (a ≤ b) := by
  cases h : Nat.ble a b
  · constructor
    · intro _ hle; rw [Nat.ble_eq.mpr hle] at h; cases h
    · intro _; rfl
  · constructor
    · intro hf; cases hf
    · intro hn; exact False.elim (hn (Nat.ble_eq.mp h))

private theorem zero_testBit_false (k : Nat) : (0 : Nat).testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.pow_pos (by decide))

private theorem add_mul_two_pow_eq_or (k a b : Nat) (ha : a < 2 ^ k) :
    a + b * 2 ^ k = a ||| (b <<< k) := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0; simp [Nat.shiftLeft_eq]
  | succ k ih =>
    have hdiv : (a + b * 2 ^ (k + 1)) / 2 = a / 2 + b * 2 ^ k := by
      rw [Nat.pow_succ, show b * (2 ^ k * 2) = (b * 2 ^ k) * 2 by rw [Nat.mul_assoc]]; omega
    have hmod : (a + b * 2 ^ (k + 1)) % 2 = a % 2 := by
      rw [Nat.pow_succ, show b * (2 ^ k * 2) = (b * 2 ^ k) * 2 by rw [Nat.mul_assoc]]; omega
    apply Nat.eq_of_testBit_eq; intro t; cases t with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_zero, hmod]; simp
    | succ t =>
      rw [Nat.testBit_succ, hdiv, ih (a / 2) (by rw [Nat.pow_succ] at ha; omega),
          Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      by_cases htk : k ≤ t
      · have ha0 : a.testBit (t + 1) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
        have ha0' : (a / 2).testBit t = false := by rw [← Nat.testBit_succ]; exact ha0
        rw [show decide (k ≤ t) = true by simp [htk],
            show decide (k + 1 ≤ t + 1) = true by simp; omega,
            Bool.true_and, Bool.true_and, show t + 1 - (k + 1) = t - k by omega, ha0, ha0']
      · rw [show decide (k ≤ t) = false by simp; omega,
            show decide (k + 1 ≤ t + 1) = false by simp; omega,
            Bool.false_and, Bool.false_and, Bool.or_false, Bool.or_false, ← Nat.testBit_succ]

private theorem sub_one_sub_div (D Q X : Nat) (hD : 0 < D) (hX : X < D * Q) :
    (D * Q - 1 - X) / D = Q - 1 - X / D := by
  have hdm := Nat.div_add_mod X D
  have hmod : X % D < D := Nat.mod_lt X hD
  have hq_lt : X / D < Q := Nat.div_lt_of_lt_mul hX
  have heq : D * Q - 1 - X = (D - 1 - X % D) + D * (Q - 1 - X / D) := by
    have hQ_pos : 0 < Q := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le X) hX)
    have h1 : D * (X / D) + D * (Q - 1 - X / D) + D = D * Q := by
      rw [← Nat.mul_add, show X / D + (Q - 1 - X / D) = Q - 1 by omega]
      have h2 : D * (Q - 1) + D * 1 = D * Q := by rw [← Nat.mul_add, show Q - 1 + 1 = Q by omega]
      simpa using h2
    have hle_q : X / D ≤ Q - 1 := Nat.le_sub_one_of_lt hq_lt
    have hX_le : X ≤ D * Q - 1 := Nat.le_sub_one_of_lt hX
    have hsum : (D * Q - 1 - X) + (X + 1) = D * Q := by omega
    have hrhs : ((D - 1 - X % D) + D * (Q - 1 - X / D)) + (X + 1) = D * Q := by
      have hsub1 : (D - 1 - X % D) + (X % D + 1) = D := by omega
      calc ((D - 1 - X % D) + D * (Q - 1 - X / D)) + (X + 1)
          = (D - 1 - X % D) + D * (Q - 1 - X / D) + (D * (X / D) + X % D + 1) := by rw [hdm]
        _ = (D * (X / D) + D * (Q - 1 - X / D)) + ((D - 1 - X % D) + (X % D + 1)) := by omega
        _ = D * (X / D) + D * (Q - 1 - X / D) + D := by rw [hsub1]
        _ = D * Q := h1
    exact Nat.add_right_cancel (hsum.trans hrhs.symm)
  rw [heq, Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt (by omega), Nat.zero_add]

private theorem bEq_eq_true {a b : Bool} : bEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem bit16_eq_testBit (m z : Nat) : bit16 m z = m.testBit z := by
  unfold bit16
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  change Nat.beq ((m / 2 ^ z) % 2) 1 = decide ((m / 2 ^ z) % 2 = 1)
  by_cases h : (m / 2 ^ z) % 2 = 1
  · simp [h]
  · simp [h, nat_beq_eq_false_iff_ne.mpr h]

private theorem tbit_eq_testBit (tt w : Nat) : tbit tt w = tt.testBit w :=
  bit16_eq_testBit tt w

private theorem packBitsFromCert_eq (k n : Nat) (f : Nat → Bool) :
    packBitsFromCert k n f = packBitsFrom k n f := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [packBitsFromCert, packBitsFrom, bitCons, ih]
    cases f k <;> rfl

private theorem conjPMask_eq_pack (pm : Nat) :
    conjPMask pm = packBitsFrom 0 16 (fun z => pm.testBit (15 - z)) :=
  packBitsFromCert_eq 0 16 _

private theorem cntRange_split_even_odd (p : Nat → Bool) (K : Nat) :
    cntRange p (2 * K) = cntRange (fun u => p (2 * u)) K + cntRange (fun u => p (2 * u + 1)) K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, cntRange, cntRange, cntRange, cntRange, ih]
    omega

private theorem cntRange_add_cond (p q : Nat → Bool) (N : Nat)
    (hdisj : ∀ u, u < N → !(p u && q u) = true) :
    cntRange (fun u => p u || q u) N = cntRange p N + cntRange q N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hd := hdisj N (by omega)
    rw [cntRange, cntRange, cntRange, ih (fun u hu => hdisj u (by omega))]
    cases hp : p N <;> cases hq : q N
    · simp only [Bool.or_false, Bool.cond_false]; omega
    · simp only [Bool.or_true, Bool.cond_true, Bool.cond_false]; omega
    · simp only [Bool.or_false, Bool.cond_true, Bool.cond_false]; omega
    · simp [hp, hq] at hd

private theorem quadPMask_lt (c : Nat) : quadPMask c < 65536 := by
  have hb : ∀ i, basis11 i < 65536 := by
    intro i; unfold basis11; split <;> decide
  have hxor : ∀ a b, a < 65536 → b < 65536 → a ^^^ b < 65536 := by
    intro a b ha hb'
    have haux : ∀ k x y, x < 2 ^ k → y < 2 ^ k → x ^^^ y < 2 ^ k := by
      intro k; induction k with
      | zero => intro x y hx hy; simp at hx hy; simp [hx, hy]
      | succ k ih =>
        intro x y hx hy
        have hdiv : (x ^^^ y) / 2 = (x / 2) ^^^ (y / 2) := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor,
              ← Nat.testBit_succ, ← Nat.testBit_succ]
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        have hle := ih (x / 2) (y / 2) (by omega) (by omega)
        omega
    exact haux 16 a b ha hb'
  have hgo : ∀ n, Nat.rec 0 (fun i ih => if c.testBit i then basis11 i ^^^ ih else ih) n < 65536 := by
    intro n; induction n with
    | zero => change 0 < 65536; decide
    | succ n ih =>
      dsimp only; split
      · exact hxor _ _ (hb n) ih
      · exact ih
  exact hgo 11

private def quadPos : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6
  | 7 => 8 | 8 => 9 | 9 => 10 | _ => 12

private def packQuad11 (pm : Nat) : Nat :=
  packBitsFrom 0 11 (fun k => pm.testBit (quadPos k))

private def mkQuadPM (m : Nat) : Nat :=
  let x0 := m.testBit 0
  let x1 := m.testBit 1
  let x2 := m.testBit 2
  let x3 := m.testBit 3
  let x4 := m.testBit 4
  let x5 := m.testBit 5
  let x6 := m.testBit 6
  let x8 := m.testBit 7
  let x9 := m.testBit 8
  let x10 := m.testBit 9
  let x12 := m.testBit 10
  let x7 := xor x0 (xor x1 (xor x2 (xor x3 (xor x4 (xor x5 x6)))))
  let x11 := xor x0 (xor x1 (xor x2 (xor x3 (xor x8 (xor x9 x10)))))
  let x13 := xor x0 (xor x1 (xor x4 (xor x5 (xor x8 (xor x9 x12)))))
  let x14 := xor x0 (xor x2 (xor x4 (xor x6 (xor x8 (xor x10 x12)))))
  let x15 := xor x8 (xor x9 (xor x10 (xor x11 (xor x12 (xor x13 x14)))))
  packBitsFrom 0 16 (fun z =>
    match z with
    | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
    | 4 => x4 | 5 => x5 | 6 => x6 | 7 => x7
    | 8 => x8 | 9 => x9 | 10 => x10 | 11 => x11
    | 12 => x12 | 13 => x13 | 14 => x14 | _ => x15)

private theorem packQuad11_lt (pm : Nat) : packQuad11 pm < 2048 := by
  unfold packQuad11; exact packBitsFrom_lt 0 11 _

private theorem mkQuadPM_lt (m : Nat) : mkQuadPM m < 2 ^ 16 := by
  unfold mkQuadPM; exact packBitsFrom_lt 0 16 _

private def mkQuadPMCheckGo : Nat → Bool
  | 0 => true
  | m + 1 =>
      (quadPMask (quadIdxOf (mkQuadPM m)) == mkQuadPM m) &&
      (quadIdxOf (mkQuadPM m) ≤ 2047) &&
      mkQuadPMCheckGo m

private theorem mkQuadPM_check : mkQuadPMCheckGo 2048 = true := by
  decide +kernel

private theorem quadPMask_quadIdxOf (pm : Nat) (hpm : pm < 65536)
    (h7  : xor (pm.testBit 0) (xor (pm.testBit 1) (xor (pm.testBit 2) (xor (pm.testBit 3)
           (xor (pm.testBit 4) (xor (pm.testBit 5) (xor (pm.testBit 6) (pm.testBit 7))))))) = false)
    (h11 : xor (pm.testBit 0) (xor (pm.testBit 1) (xor (pm.testBit 2) (xor (pm.testBit 3)
           (xor (pm.testBit 8) (xor (pm.testBit 9) (xor (pm.testBit 10) (pm.testBit 11))))))) = false)
    (h13 : xor (pm.testBit 0) (xor (pm.testBit 1) (xor (pm.testBit 4) (xor (pm.testBit 5)
           (xor (pm.testBit 8) (xor (pm.testBit 9) (xor (pm.testBit 12) (pm.testBit 13))))))) = false)
    (h14 : xor (pm.testBit 0) (xor (pm.testBit 2) (xor (pm.testBit 4) (xor (pm.testBit 6)
           (xor (pm.testBit 8) (xor (pm.testBit 10) (xor (pm.testBit 12) (pm.testBit 14))))))) = false)
    (h15 : xor (pm.testBit 8) (xor (pm.testBit 9) (xor (pm.testBit 10) (xor (pm.testBit 11)
           (xor (pm.testBit 12) (xor (pm.testBit 13) (xor (pm.testBit 14) (pm.testBit 15))))))) = false) :
    quadPMask (quadIdxOf pm) = pm ∧ quadIdxOf pm < 2048 := by
  have hsplit : ∀ (a b : Bool), xor a b = false → a = b := by
    intro a b h; cases a <;> cases b <;> first | rfl | cases h
  have hb7 : xor (pm.testBit 0) (xor (pm.testBit 1) (xor (pm.testBit 2)
      (xor (pm.testBit 3) (xor (pm.testBit 4) (xor (pm.testBit 5) (pm.testBit 6)))))) = pm.testBit 7 :=
    hsplit _ _ (by simpa only [Bool.xor_assoc] using h7)
  have hb11 : xor (pm.testBit 0) (xor (pm.testBit 1) (xor (pm.testBit 2)
      (xor (pm.testBit 3) (xor (pm.testBit 8) (xor (pm.testBit 9) (pm.testBit 10)))))) = pm.testBit 11 :=
    hsplit _ _ (by simpa only [Bool.xor_assoc] using h11)
  have hb13 : xor (pm.testBit 0) (xor (pm.testBit 1) (xor (pm.testBit 4)
      (xor (pm.testBit 5) (xor (pm.testBit 8) (xor (pm.testBit 9) (pm.testBit 12)))))) = pm.testBit 13 :=
    hsplit _ _ (by simpa only [Bool.xor_assoc] using h13)
  have hb14 : xor (pm.testBit 0) (xor (pm.testBit 2) (xor (pm.testBit 4)
      (xor (pm.testBit 6) (xor (pm.testBit 8) (xor (pm.testBit 10) (pm.testBit 12)))))) = pm.testBit 14 :=
    hsplit _ _ (by simpa only [Bool.xor_assoc] using h14)
  have hb15 : xor (pm.testBit 8) (xor (pm.testBit 9) (xor (pm.testBit 10)
      (xor (pm.testBit 11) (xor (pm.testBit 12) (xor (pm.testBit 13) (pm.testBit 14)))))) = pm.testBit 15 :=
    hsplit _ _ (by simpa only [Bool.xor_assoc] using h15)
  have hmk : mkQuadPM (packQuad11 pm) = pm := by
    apply Nat.eq_of_testBit_eq; intro z
    by_cases hz : z < 16
    · unfold mkQuadPM
      rw [packBitsFrom_testBit 0 16 _ z hz, Nat.zero_add]
      have hpb : ∀ k, k < 11 → (packQuad11 pm).testBit k = pm.testBit (quadPos k) := by
        intro k hk; unfold packQuad11; rw [packBitsFrom_testBit 0 11 _ k hk, Nat.zero_add]
      have hzc : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨
          z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 := by omega
      rcases hzc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpb 0 (by omega)
      · exact hpb 1 (by omega)
      · exact hpb 2 (by omega)
      · exact hpb 3 (by omega)
      · exact hpb 4 (by omega)
      · exact hpb 5 (by omega)
      · exact hpb 6 (by omega)
      · simp only [hpb 0 (by omega), hpb 1 (by omega), hpb 2 (by omega), hpb 3 (by omega),
                   hpb 4 (by omega), hpb 5 (by omega), hpb 6 (by omega), quadPos]
        exact hb7
      · exact hpb 7 (by omega)
      · exact hpb 8 (by omega)
      · exact hpb 9 (by omega)
      · simp only [hpb 0 (by omega), hpb 1 (by omega), hpb 2 (by omega), hpb 3 (by omega),
                   hpb 7 (by omega), hpb 8 (by omega), hpb 9 (by omega), quadPos]
        exact hb11
      · exact hpb 10 (by omega)
      · simp only [hpb 0 (by omega), hpb 1 (by omega), hpb 4 (by omega), hpb 5 (by omega),
                   hpb 7 (by omega), hpb 8 (by omega), hpb 10 (by omega), quadPos]
        exact hb13
      · simp only [hpb 0 (by omega), hpb 2 (by omega), hpb 4 (by omega), hpb 6 (by omega),
                   hpb 7 (by omega), hpb 9 (by omega), hpb 10 (by omega), quadPos]
        exact hb14
      · simp only [hpb 0 (by omega), hpb 1 (by omega), hpb 2 (by omega), hpb 3 (by omega),
                   hpb 4 (by omega), hpb 5 (by omega), hpb 6 (by omega), hpb 7 (by omega),
                   hpb 8 (by omega), hpb 9 (by omega), hpb 10 (by omega), quadPos]
        rw [hb11, hb13, hb14]
        exact hb15
    · have hlt : mkQuadPM (packQuad11 pm) < 2 ^ 16 := mkQuadPM_lt (packQuad11 pm)
      have hge : 2 ^ 16 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hge),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hpm hge)]
  have hall : ∀ n, mkQuadPMCheckGo n = true → ∀ m, m < n →
      quadPMask (quadIdxOf (mkQuadPM m)) = mkQuadPM m ∧ quadIdxOf (mkQuadPM m) < 2048 := by
    intro n hn m hm; induction n with
    | zero => omega
    | succ n ih =>
      unfold mkQuadPMCheckGo at hn
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hn
      by_cases hmn : m = n
      · subst hmn; exact ⟨hn.1.1, by omega⟩
      · exact ih hn.2 (by omega)
  have hres := hall 2048 mkQuadPM_check (packQuad11 pm) (packQuad11_lt pm)
  rwa [hmk] at hres

/-! ### Finite-diamond and periodic-ring refutation soundness for width 5 -/

private theorem unpackBoolList_inj (n u1 u2 : Nat) (h1 : u1 < 2 ^ n) (h2 : u2 < 2 ^ n)
    (heq : unpackBoolList n u1 = unpackBoolList n u2) : u1 = u2 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < n
  · have e := congrArg (fun l => l.getD k false) heq
    rw [unpackBoolList_getD, unpackBoolList_getD] at e
    simpa [hk] using e
  · have hge : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 hge),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 hge)]

private def checkDiamondSteps (tt w1 w2 : Nat) : Nat → Bool
  | 0 => true
  | j + 1 =>
      bEq (tbit tt (w1 % 32)) (tbit tt (w2 % 32)) &&
      checkDiamondSteps tt (w1 / 2) (w2 / 2) j

private def checkDiamond (m tt l r u1 u2 : Nat) : Bool :=
  (l < 16) && (r < 16) && (u1 < 2 ^ m) && (u2 < 2 ^ m) && (u1 != u2) &&
  checkDiamondSteps tt
    (l + u1 * 16 + r * (2 ^ (4 + m)))
    (l + u2 * 16 + r * (2 ^ (4 + m)))
    (m + 4)

private theorem checkDiamondSteps_spec (tt w1 w2 n j : Nat)
    (h : checkDiamondSteps tt w1 w2 n = true) (hj : j < n) :
    tt.testBit ((w1 / 2 ^ j) % 32) = tt.testBit ((w2 / 2 ^ j) % 32) := by
  induction n generalizing w1 w2 j with
  | zero => omega
  | succ n ih =>
    unfold checkDiamondSteps at h; rw [Bool.and_eq_true] at h
    cases j with
    | zero =>
      have h0 := bEq_eq_true.mp h.1
      rw [tbit_eq_testBit, tbit_eq_testBit] at h0
      simpa using h0
    | succ j =>
      have e := ih (w1 / 2) (w2 / 2) j h.2 (by omega)
      rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
           show 2 * 2 ^ j = 2 ^ (j + 1) by rw [Nat.pow_succ, Nat.mul_comm]] at e

private theorem checkDiamondStepsFast_eq (tt w1 w2 n : Nat) :
    checkDiamondStepsFast tt w1 w2 n = checkDiamondSteps tt w1 w2 n := by
  induction n generalizing w1 w2 with
  | zero => rfl
  | succ n ih =>
    unfold checkDiamondStepsFast checkDiamondSteps
    have hm : ∀ w, w &&& 31 = w % 32 := fun w => by
      change w &&& (2 ^ 5 - 1) = w % 2 ^ 5; exact Nat.and_two_pow_sub_one_eq_mod w 5
    have hd : ∀ w, w >>> 1 = w / 2 := fun w => by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [hm w1, hm w2, hd w1, hd w2, ih]

private theorem checkDiamond_of_fast {m tt l r u1 u2 : Nat}
    (h : checkDiamondFast m tt l r u1 u2 = true) :
    checkDiamond m tt l r u1 u2 = true := by
  unfold checkDiamondFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Nat.shiftLeft_eq, Nat.one_mul] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, hl⟩, hr⟩, hu1⟩, hu2⟩, hne⟩, hsteps⟩
  have hpack : ∀ u, u < 2 ^ m →
      l ||| ((u <<< 4) ||| (r <<< (4 + m))) = l + u * 16 + r * 2 ^ (4 + m) := by
    intro u hu
    have hlt1 : u * 2 ^ 4 < 2 ^ (4 + m) := by
      rw [Nat.pow_add, Nat.mul_comm (2 ^ 4)]
      exact Nat.mul_lt_mul_of_pos_right hu (by decide)
    have heq2 : (u <<< 4) ||| (r <<< (4 + m)) = u * 16 + r * 2 ^ (4 + m) := by
      rw [show (2 ^ 4 : Nat) = 16 by decide] at hlt1
      rw [show u <<< 4 = u * 16 by rw [Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide]]
      exact (add_mul_two_pow_eq_or (4 + m) (u * 16) r hlt1).symm
    rw [heq2, show u * 16 + r * 2 ^ (4 + m) = (u + r * 2 ^ m) * 2 ^ 4 by
          rw [Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ m) (2 ^ 4),
              show (2 ^ 4 : Nat) = 16 by decide],
        ← Nat.shiftLeft_eq, ← add_mul_two_pow_eq_or 4 l (u + r * 2 ^ m) hl,
        Nat.add_mul, Nat.mul_assoc, show (2 ^ 4 : Nat) = 16 by decide,
        show 2 ^ m * 16 = 2 ^ (4 + m) by rw [Nat.pow_add, Nat.mul_comm], Nat.add_assoc]
  unfold checkDiamond
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨hl, hr⟩, hu1⟩, hu2⟩, hne⟩, ?_⟩
  rw [checkDiamondStepsFast_eq] at hsteps
  have hp1 : l ||| (u1 <<< 4 ||| r <<< (4 + m)) = l + u1 * 16 + r * 2 ^ (4 + m) := hpack u1 hu1
  have hp2 : l ||| (u2 <<< 4 ||| r <<< (4 + m)) = l + u2 * 16 + r * 2 ^ (4 + m) := hpack u2 hu2
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, show (2 ^ 4 : Nat) = 16 by decide] at hp1 hp2
  rw [hp1, hp2] at hsteps
  exact hsteps

private theorem checkDiamond_refutes_exact {m k : Nat} {d : Int} (hk : 1 ≤ k)
    (Phi : (Fin 5 → Bool) → Bool) (hMS : MinimalSpan (by omega : 1 ≤ 5) Phi)
    (l r u1 u2 : Nat)
    (hChk : checkDiamond m (packRule 5 Phi) l r u1 u2 = true) :
    ¬ Exact 1 5 k d (fun lst => Phi (fun j => lst.getD j.val false)) := by
  intro hEx
  unfold checkDiamond at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hl', hr'⟩, hu1'⟩, hu2'⟩, hne⟩, hsteps⟩
  let P : List Bool → Bool := fun lst => Phi (fun j => lst.getD j.val false)
  have hnc : Nonconstant 5 P := nonconstant_of_minimalSpan (by omega) Phi hMS
  let U : List Bool := unpackBoolList 4 l ++ unpackBoolList m u1 ++ unpackBoolList 4 r
  let V : List Bool := unpackBoolList 4 l ++ unpackBoolList m u2 ++ unpackBoolList 4 r
  have hUlen : U.length = m + 8 := by simp [U, unpackBoolList_length]; omega
  have hVlen : V.length = m + 8 := by simp [V, unpackBoolList_length]; omega
  have hUV : U = V := by
    apply payload_injective (s := 1) (w := 5) (t := k) (d := d) (P := P)
      (by omega) (by omega) hEx hnc (m + 12) U V (hUlen.trans hVlen.symm) (by omega)
    intro idx hidx0 hidxN
    have hi : idx.toNat < m + 12 := by omega
    by_cases hlo : idx.toNat < 4
    · apply congrArg P; apply strip_eq; intro p hp1 hp2
      unfold place Rule30OverlappingFactors.replaceTail
      simp only [show (5 - 1 : Nat) = 4 by rfl]
      by_cases hlt4 : p < 4
      · rw [ite_eq_left (show p < ((4 : Nat) : Int) from hlt4),
            ite_eq_left (show p < ((4 : Nat) : Int) from hlt4)]
      · rw [ite_eq_right (show ¬ p < ((4 : Nat) : Int) from hlt4),
            ite_eq_right (show ¬ p < ((4 : Nat) : Int) from hlt4)]
        have hpm : (p - 4).toNat < 4 := by omega
        change U.getD (p - 4).toNat false = V.getD (p - 4).toNat false
        dsimp only [U, V]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.append_assoc, List.append_assoc,
            List.getElem?_append_left (by simp [unpackBoolList_length]; omega),
            List.getElem?_append_left (by simp [unpackBoolList_length]; omega)]
    · by_cases hhi : idx.toNat < m + 8
      · let j := idx.toNat - 4
        have hj : j < m + 4 := by omega
        have hstep := checkDiamondSteps_spec (packRule 5 Phi)
          (l + u1 * 16 + r * 2 ^ (4 + m))
          (l + u2 * 16 + r * 2 ^ (4 + m)) (m + 4) j hsteps hj
        have hwin : ∀ (u : Nat), u < 2 ^ m →
            P (strip (place 4 (unpackBoolList 4 l ++ unpackBoolList m u ++ unpackBoolList 4 r))
              (idx * ((1 : Nat) : Int)) 5) =
            (packRule 5 Phi).testBit (((l + u * 16 + r * 2 ^ (4 + m)) / 2 ^ j) % 32) := by
          intro u hu
          rw [testBit_packRule Phi]
          dsimp only [P]; congr 1; funext b
          have hblen : b.val < (strip (place 4 (unpackBoolList 4 l ++ unpackBoolList m u ++ unpackBoolList 4 r))
              (idx * ((1 : Nat) : Int)) 5).length := by rw [length_strip]; exact b.isLt
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hblen, Option.getD_some,
              get_strip _ _ _ b.val hblen, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
          unfold place Rule30OverlappingFactors.replaceTail
          have hge4 : ¬ (idx * ((1 : Nat) : Int) + (b.val : Int) < (4 : Nat)) := by omega
          simp only [hge4, ↓reduceIte]
          have hidx_eq : (idx * ((1 : Nat) : Int) + (b.val : Int) - (4 : Nat)).toNat = j + b.val := by omega
          rw [hidx_eq, ← List.getD_eq_getElem?_getD]
          have hadd_eq : l + u * 16 + r * 2 ^ (4 + m) = l ||| (u <<< 4) ||| (r <<< (4 + m)) := by
            have hpow : 16 = 2 ^ 4 := by decide
            have hdisj1 : l + u * 2 ^ 4 = l ||| (u <<< 4) := add_mul_two_pow_eq_or 4 l u hl'
            have hlt1 : l + u * 16 < 2 ^ (4 + m) := by
              rw [Nat.pow_add]
              calc l + u * 16 < 16 + u * 16 := by omega
                _ = (u + 1) * 16 := by rw [Nat.succ_mul, Nat.add_comm]
                _ ≤ 2 ^ m * 16 := Nat.mul_le_mul_right 16 (by omega)
                _ = 2 ^ 4 * 2 ^ m := by rw [Nat.mul_comm]
            have hdisj2 : (l + u * 16) + r * 2 ^ (4 + m) = (l + u * 16) ||| (r <<< (4 + m)) :=
              add_mul_two_pow_eq_or (4 + m) (l + u * 16) r hlt1
            rw [hdisj2, show l + u * 16 = l + u * 2 ^ 4 by rw [hpow], hdisj1]
          rw [hadd_eq, Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
          have hl4 : l < 2 ^ 4 := hl'
          by_cases hc1 : j + b.val < 4
          · rw [List.append_assoc, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by simp [unpackBoolList_length]; omega),
                ← List.getD_eq_getElem?_getD, unpackBoolList_getD]
            simp [hc1, show ¬ (4 ≤ j + b.val) by omega, show ¬ (4 + m ≤ j + b.val) by omega]
          · by_cases hc2 : j + b.val < 4 + m
            · rw [List.append_assoc, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by simp [unpackBoolList_length]; omega),
                  show (unpackBoolList 4 l).length = 4 by simp [unpackBoolList_length],
                  List.getElem?_append_left (by simp [unpackBoolList_length]; omega),
                  ← List.getD_eq_getElem?_getD, unpackBoolList_getD]
              have hl0 : l.testBit (j + b.val) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl4 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
              simp [hl0, show j + b.val - 4 < m by omega, show 4 ≤ j + b.val by omega,
                    show ¬ (4 + m ≤ j + b.val) by omega]
            · rw [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by simp [unpackBoolList_length]; omega),
                  show (unpackBoolList 4 l ++ unpackBoolList m u).length = 4 + m by simp [unpackBoolList_length],
                  ← List.getD_eq_getElem?_getD, unpackBoolList_getD]
              have hl0 : l.testBit (j + b.val) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl4 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
              have hu0 : u.testBit (j + b.val - 4) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [hl0, hu0, show j + b.val - (4 + m) < 4 by omega, show 4 + m ≤ j + b.val by omega]
        simp only [show (5 - 1 : Nat) = 4 by rfl]
        rw [hwin u1 hu1', hwin u2 hu2', hstep]
      · apply congrArg P; apply strip_eq; intro p hp1 hp2
        unfold place Rule30OverlappingFactors.replaceTail
        simp only [show (5 - 1 : Nat) = 4 by rfl]
        have hge4 : ¬ (p < (4 : Nat)) := by omega
        simp only [hge4, ↓reduceIte]
        by_cases hltR : (p - 4).toNat < m + 8
        · have hgeR : 4 + m ≤ (p - 4).toNat := by omega
          change U[(p - 4).toNat]?.getD false = V[(p - 4).toNat]?.getD false
          dsimp only [U, V]
          rw [List.getElem?_append_right (by simp [unpackBoolList_length]; omega),
              List.getElem?_append_right (by simp [unpackBoolList_length]; omega),
              show (unpackBoolList 4 l ++ unpackBoolList m u1).length = 4 + m by simp [unpackBoolList_length],
              show (unpackBoolList 4 l ++ unpackBoolList m u2).length = 4 + m by simp [unpackBoolList_length]]
        · change U[(p - 4).toNat]?.getD false = V[(p - 4).toNat]?.getD false
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hmid : unpackBoolList m u1 = unpackBoolList m u2 := by
    dsimp only [U, V] at hUV
    rw [List.append_assoc, List.append_assoc] at hUV
    exact List.append_cancel_right (List.append_cancel_left hUV)
  exact hne (unpackBoolList_inj m u1 u2 hu1' hu2' hmid)

private theorem iterStepRing_succ_left (L t m : Nat) :
    iterStepRing L (t + 1) m = iterStepRing L t (stepRing L m) := by
  induction t with
  | zero => rfl
  | succ t iht =>
    change stepRing L (iterStepRing L (t + 1) m) = stepRing L (iterStepRing L t (stepRing L m))
    rw [iht]

private theorem iterStepRing_add (L a b m : Nat) :
    iterStepRing L (a + b) m = iterStepRing L a (iterStepRing L b m) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    change stepRing L (iterStepRing L (a + b) m) = stepRing L (iterStepRing L a (iterStepRing L b m))
    rw [ih]

private theorem stepRingBit_lt (L mask : Nat) :
    stepRingBit L ((1 <<< L) - 1) mask < 2 ^ L := by
  unfold stepRingBit
  rw [show 1 <<< L = 2 ^ L by rw [Nat.shiftLeft_eq, Nat.one_mul], Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.pow_pos (by decide))

private theorem stepRingBit_eq_stepRing (L mask : Nat) (hL : 1 ≤ L) (hm : mask < 2 ^ L) :
    stepRingBit L ((1 <<< L) - 1) mask = stepRing L mask := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold stepRingBit stepRing
  rw [stepRingAux_eq, show 1 <<< L = 2 ^ L by rw [Nat.shiftLeft_eq, Nat.one_mul]]
  by_cases hi : i < L
  · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, show decide (i < L) = true by simp [hi],
        Bool.and_true, Nat.testBit_xor, Nat.testBit_or,
        packBitsFrom_testBit 0 L _ i hi, Nat.zero_add]
    have hlf : (((mask <<< 1) ||| (mask >>> (L - 1))) &&& (2 ^ L - 1)).testBit i =
        mask.testBit ((i + L - 1) % L) := by
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, show decide (i < L) = true by simp [hi],
          Bool.and_true, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
      by_cases hi0 : i = 0
      · subst hi0
        rw [show decide (1 ≤ 0) = false by decide, Bool.false_and, Bool.false_or,
            Nat.add_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]
      · have hhi : mask.testBit (L - 1 + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [show decide (1 ≤ i) = true by simp; omega, Bool.true_and, hhi, Bool.or_false,
            show (i + L - 1) % L = i - 1 by
              rw [show i + L - 1 = (i - 1) + L by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : i - 1 < L)]]
    have hrt : ((mask >>> 1) ||| ((mask &&& 1) <<< (L - 1))).testBit i =
        mask.testBit ((i + 1) % L) := by
      rw [Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      by_cases hiL : i = L - 1
      · subst hiL
        have hhi : mask.testBit (1 + (L - 1)) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hhi, Bool.false_or, show decide (L - 1 ≤ L - 1) = true by simp, Bool.true_and,
            Nat.sub_self, Nat.testBit_and, Nat.testBit_one_zero, Bool.and_true,
            show (L - 1 + 1) % L = 0 by rw [show L - 1 + 1 = L by omega, Nat.mod_self]]
      · rw [show decide (L - 1 ≤ i) = false by simp; omega, Bool.false_and, Bool.or_false,
            show 1 + i = i + 1 by omega, Nat.mod_eq_of_lt (by omega : i + 1 < L)]
    rw [hlf, hrt]; rfl
  · rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, show decide (i < L) = false by simp [hi],
        Bool.and_false]
    have hge : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBitsFrom_lt 0 L _) hge)).symm

private theorem muxL_testBit (sel a b i : Nat) :
    (muxL sel a b).testBit i = if sel.testBit i then b.testBit i else a.testBit i := by
  unfold muxL
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
  cases sel.testBit i <;> cases a.testBit i <;> cases b.testBit i <;> rfl

private theorem muxL_lt (L sel a b : Nat) (ha : a < 2 ^ L) (hb : b < 2 ^ L) :
    muxL sel a b < 2 ^ L := by
  have haux : ∀ k x, (∀ i, k ≤ i → x.testBit i = false) → x < 2 ^ k := by
    intro k; induction k with
    | zero =>
      intro x hx
      have hx0 : x = 0 := by apply Nat.eq_of_testBit_eq; intro i; rw [hx i (by omega), zero_testBit_false]
      rw [hx0]; decide
    | succ k ih =>
      intro x hx
      have hdiv : x / 2 < 2 ^ k := ih (x / 2) (fun i hi => by
        rw [← Nat.testBit_succ]; exact hx (i + 1) (by omega))
      rw [Nat.pow_succ, Nat.mul_comm]; omega
  apply haux L; intro i hi
  rw [muxL_testBit]
  have hge : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha hge),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb hge)]
  simp

private theorem bcastL_lt (L : Nat) (b : Bool) : bcastL ((1 <<< L) - 1) b < 2 ^ L := by
  unfold bcastL; rw [Nat.shiftLeft_eq, Nat.one_mul]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.pow_pos (by decide)
  · simp only [↓reduceIte]; have : 0 < 2 ^ L := Nat.pow_pos (by decide); omega

private theorem bcastL_testBit (L i : Nat) (hi : i < L) (b : Bool) :
    (bcastL ((1 <<< L) - 1) b).testBit i = b := by
  unfold bcastL; rw [Nat.shiftLeft_eq, Nat.one_mul]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact zero_testBit_false i
  · simp only [↓reduceIte]; rw [Nat.testBit_two_pow_sub_one]; simp [hi]

private theorem obsRingBit_eq_obsRing (L tt mask : Nat) (hL : 4 ≤ L) (hm : mask < 2 ^ L) :
    obsRingBit L ((1 <<< L) - 1) tt mask = obsRing L 5 tt mask := by
  let maskL := (1 <<< L) - 1
  have hml : maskL = 2 ^ L - 1 := by dsimp only [maskL]; rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hbc_lt : ∀ b, bcastL maskL b < 2 ^ L := bcastL_lt L
  have hm0_lt : ∀ k, muxL ((mask ||| (mask <<< L)) &&& maskL)
      (bcastL maskL (tbit tt (2 * k))) (bcastL maskL (tbit tt (2 * k + 1))) < 2 ^ L :=
    fun k => muxL_lt L _ _ _ (hbc_lt _) (hbc_lt _)
  have hrep_bit : ∀ q i, q < 5 → i < L →
      (((mask ||| (mask <<< L)) >>> q) &&& maskL).testBit i = mask.testBit ((i + q) % L) := by
    intro q i hq hi
    rw [hml, Nat.testBit_and, Nat.testBit_two_pow_sub_one, show decide (i < L) = true by simp [hi],
        Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft,
        show q + i = i + q by omega]
    by_cases hlt : i + q < L
    · rw [show decide (L ≤ i + q) = false by simp; omega, Bool.false_and, Bool.or_false,
          Nat.mod_eq_of_lt hlt]
    · have hhi : mask.testBit (i + q) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hhi, Bool.false_or, show decide (L ≤ i + q) = true by simp; omega, Bool.true_and,
          show (i + q) % L = i + q - L by
            have hsub : i + q - L < L := by omega
            have hsum : i + q = (i + q - L) + L := by omega
            calc (i + q) % L = ((i + q - L) + L) % L := congrArg (· % L) hsum
              _ = (i + q - L) % L := Nat.add_mod_right _ _
              _ = i + q - L := Nat.mod_eq_of_lt hsub]
  apply Nat.eq_of_testBit_eq; intro i
  unfold obsRingBit obsRing; rw [obsRingAux_eq]
  by_cases hi : i < L
  · rw [packBitsFrom_testBit 0 L _ i hi, Nat.zero_add]
    have hx0 := hrep_bit 0 i (by omega) hi
    have hx1 := hrep_bit 1 i (by omega) hi
    have hx2 := hrep_bit 2 i (by omega) hi
    have hx3 := hrep_bit 3 i (by omega) hi
    have hx4 := hrep_bit 4 i (by omega) hi
    simp only [Nat.shiftRight_zero, Nat.add_zero] at hx0
    have hwin_eq : winRing L 5 mask i =
        (mask.testBit (i % L)).toNat + 2 * ((mask.testBit ((i + 1) % L)).toNat +
        2 * ((mask.testBit ((i + 2) % L)).toNat + 2 * ((mask.testBit ((i + 3) % L)).toNat +
        2 * (mask.testBit ((i + 4) % L)).toNat))) := by
      unfold winRing; rw [winRingAux_eq]
      simp only [packBitsFrom, bitCons, Nat.add_zero, Nat.mul_zero]
    dsimp only [maskL] at hx0 hx1 hx2 hx3 hx4
    simp only [muxL_testBit, bcastL_testBit L i hi, tbit_eq_testBit]
    rw [hx0, hx1, hx2, hx3, hx4, hwin_eq]
    cases mask.testBit (i % L) <;> cases mask.testBit ((i + 1) % L) <;>
      cases mask.testBit ((i + 2) % L) <;> cases mask.testBit ((i + 3) % L) <;>
      cases mask.testBit ((i + 4) % L) <;> rfl
  · have hlt_lhs : obsRingBit L ((1 <<< L) - 1) tt mask < 2 ^ L := by
      unfold obsRingBit
      apply muxL_lt L <;> apply muxL_lt L <;> apply muxL_lt L <;> apply muxL_lt L <;>
        apply muxL_lt L <;> exact bcastL_lt L _
    have hge : 2 ^ L ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    change (obsRingBit L ((1 <<< L) - 1) tt mask).testBit i = (packBitsFrom 0 L _).testBit i
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_lhs hge),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBitsFrom_lt 0 L _) hge)]

private theorem walkOrbitPer_spec (L tt px py rem cx cy : Nat)
    (hL : 4 ≤ L) (hx : cx < 2 ^ L) (hy : cy < 2 ^ L)
    (h : walkOrbitPer L ((1 <<< L) - 1) tt px py rem cx cy = true) :
    1 ≤ rem ∧
    checkOrbitSteps L 5 tt (rem - 1) cx cy = true ∧
    iterStepRing L rem cx = px ∧ iterStepRing L rem cy = py := by
  induction rem generalizing cx cy with
  | zero => cases h
  | succ rem ih =>
    cases rem with
    | zero =>
      unfold walkOrbitPer at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [stepRingBit_eq_stepRing L cx (by omega) hx,
          stepRingBit_eq_stepRing L cy (by omega) hy] at h
      exact ⟨by omega, rfl, h.1, h.2⟩
    | succ rem' =>
      unfold walkOrbitPer at h
      rw [Bool.and_eq_true] at h
      have hnx_lt : stepRingBit L ((1 <<< L) - 1) cx < 2 ^ L := stepRingBit_lt L cx
      have hny_lt : stepRingBit L ((1 <<< L) - 1) cy < 2 ^ L := stepRingBit_lt L cy
      have hnx_eq := stepRingBit_eq_stepRing L cx (by omega) hx
      have hny_eq := stepRingBit_eq_stepRing L cy (by omega) hy
      have ⟨_, hst, hix, hiy⟩ := ih _ _ hnx_lt hny_lt h.2
      rw [hnx_eq, hny_eq] at hst; rw [hnx_eq] at hix; rw [hny_eq] at hiy
      have hobs := h.1
      rw [hnx_eq, hny_eq, obsRingBit_eq_obsRing L tt _ hL (by rwa [← hnx_eq]),
          obsRingBit_eq_obsRing L tt _ hL (by rwa [← hny_eq])] at hobs
      refine ⟨by omega, ?_, ?_, ?_⟩
      · change (obsRing L 5 tt (stepRing L cx) != obsRing L 5 tt (stepRing L cy)) &&
               checkOrbitSteps L 5 tt rem' (stepRing L cx) (stepRing L cy) = true
        rw [Bool.and_eq_true]; exact ⟨hobs, hst⟩
      · rw [iterStepRing_succ_left]; exact hix
      · rw [iterStepRing_succ_left]; exact hiy

private theorem walkOrbitFull_spec (L tt per pre cx cy : Nat)
    (hL : 4 ≤ L) (hper : 1 ≤ per) (hx : cx < 2 ^ L) (hy : cy < 2 ^ L)
    (h : walkOrbitFull L ((1 <<< L) - 1) tt per pre cx cy = true) :
    checkOrbitSteps L 5 tt (pre + per - 1) cx cy = true ∧
    iterStepRing L (pre + per) cx = iterStepRing L pre cx ∧
    iterStepRing L (pre + per) cy = iterStepRing L pre cy := by
  induction pre generalizing cx cy with
  | zero =>
    unfold walkOrbitFull at h
    have ⟨_, hst, hix, hiy⟩ := walkOrbitPer_spec L tt cx cy per cx cy hL hx hy h
    exact ⟨by rw [Nat.zero_add]; exact hst, by rw [Nat.zero_add]; exact hix,
           by rw [Nat.zero_add]; exact hiy⟩
  | succ pre ih =>
    unfold walkOrbitFull at h
    rw [Bool.and_eq_true] at h
    have hnx_lt : stepRingBit L ((1 <<< L) - 1) cx < 2 ^ L := stepRingBit_lt L cx
    have hny_lt : stepRingBit L ((1 <<< L) - 1) cy < 2 ^ L := stepRingBit_lt L cy
    have hnx_eq := stepRingBit_eq_stepRing L cx (by omega) hx
    have hny_eq := stepRingBit_eq_stepRing L cy (by omega) hy
    have ⟨hst, hix, hiy⟩ := ih _ _ hnx_lt hny_lt h.2
    rw [hnx_eq, hny_eq] at hst; rw [hnx_eq] at hix; rw [hny_eq] at hiy
    have hobs := h.1
    rw [hnx_eq, hny_eq, obsRingBit_eq_obsRing L tt _ hL (by rwa [← hnx_eq]),
        obsRingBit_eq_obsRing L tt _ hL (by rwa [← hny_eq])] at hobs
    refine ⟨?_, ?_, ?_⟩
    · rw [show pre + 1 + per - 1 = (pre + per - 1) + 1 by omega, checkOrbitSteps, Bool.and_eq_true]
      exact ⟨hobs, hst⟩
    · rw [show pre + 1 + per = (pre + per) + 1 by omega, iterStepRing_succ_left,
          iterStepRing_succ_left]; exact hix
    · rw [show pre + 1 + per = (pre + per) + 1 by omega, iterStepRing_succ_left,
          iterStepRing_succ_left]; exact hiy

private theorem checkOrbit_of_fast {L tt xMask yMask pre per : Nat}
    (h : checkOrbitFast L tt xMask yMask pre per = true) :
    0 < L ∧ checkOrbit L 5 tt xMask yMask pre per = true := by
  unfold checkOrbitFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hL, hpre⟩, hper⟩, hx⟩, hy⟩, hobs0, hwalk⟩
  rw [show 1 <<< L = 2 ^ L by rw [Nat.shiftLeft_eq, Nat.one_mul]] at hx hy
  rw [obsRingBit_eq_obsRing L tt xMask hL hx, obsRingBit_eq_obsRing L tt yMask hL hy] at hobs0
  have ⟨hst, hix, hiy⟩ := walkOrbitFull_spec L tt per pre xMask yMask hL hper hx hy hwalk
  refine ⟨by omega, ?_⟩
  unfold checkOrbit
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨hpre, hper⟩, hobs0⟩, hst⟩, hix⟩, hiy⟩

/-! ### Uniform cylinder balance and width-5 degree/negation/conjugation reductions -/

private theorem countPre_five_of_exact {k m v : Nat} {d : Int} (Phi : (Fin 5 → Bool) → Bool)
    (hk : 1 ≤ k) (hMS : MinimalSpan (by omega : 1 ≤ 5) Phi)
    (hEx : Exact 1 5 k d (fun l => Phi (fun j => l.getD j.val false)))
    (hm : 1 ≤ m) (_hv : v < 2 ^ m) :
    countPre m 31 (packRule 5 Phi) v (2 ^ (m + 4)) = 16 := by
  let P : List Bool → Bool := fun l => Phi (fun j => l.getD j.val false)
  have hnc : Nonconstant 5 P := nonconstant_of_minimalSpan (by omega) Phi hMS
  have hfc := local_factor_uniform_cylinder_balance 5 k d P (by omega) hk hnc hEx m hm
    (unpackBoolList m v) (unpackBoolList_length m v)
  have hcnt : cntRange (fun u => matchObs m 31 (packRule 5 Phi) u v) (2 ^ (m + 4)) =
      fiberCount 5 m P (unpackBoolList m v) := by
    unfold fiberCount
    rw [show m + 5 - 1 = m + 4 by omega]
    have hfilt : ∀ n (q : List Bool → Bool),
        ((allLists n).filter q).length = cntRange (fun u => q (unpackBoolList n u)) (2 ^ n) := by
      intro n; induction n with
      | zero =>
        intro q; simp only [allLists, List.filter_cons, List.filter_nil, Nat.pow_zero, cntRange, unpackBoolList]
        cases q [] <;> rfl
      | succ n ihn =>
        intro q
        have hmap : ∀ (b : Bool) (L : List (List Bool)),
            ((L.map (b :: ·)).filter q).length = (L.filter (fun l => q (b :: l))).length := by
          intro b L; induction L with
          | nil => rfl
          | cons a L ihL => simp only [List.map_cons, List.filter_cons]; cases q (b :: a) <;> simp [ihL]
        have hsplit : ∀ (p : Nat → Bool) K,
            cntRange p (2 * K) = cntRange (fun u => p (2 * u)) K + cntRange (fun u => p (1 + 2 * u)) K := by
          intro p K; induction K with
          | zero => rfl
          | succ K ihK =>
            rw [show 2 * (K + 1) = (2 * K + 1) + 1 by omega, cntRange, cntRange, cntRange, cntRange,
                ihK, show 2 * K + 1 = 1 + 2 * K by omega]
            omega
        rw [allLists, List.filter_append, List.length_append, hmap false, hmap true,
            ihn (fun l => q (false :: l)), ihn (fun l => q (true :: l)),
            show 2 ^ (n + 1) = 2 * 2 ^ n by rw [Nat.pow_succ, Nat.mul_comm], hsplit]
        congr 1
        · congr 1; funext u
          rw [show unpackBoolList (n + 1) (2 * u) = false :: unpackBoolList n u by
            simp [unpackBoolList, show 2 * u % 2 = 0 by omega, show 2 * u / 2 = u by omega]]
        · congr 1; funext u
          rw [show unpackBoolList (n + 1) (1 + 2 * u) = true :: unpackBoolList n u by
            simp [unpackBoolList, show (1 + 2 * u) % 2 = 1 by omega, show (1 + 2 * u) / 2 = u by omega]]
    rw [hfilt (m + 4)]
    apply cntRange_congr; intro u _
    have h := obsFrom_eq_matchObs 5 Phi (unpackBoolList (m + 4) u) 0 m u v (fun j hj => by
      rw [Nat.zero_add, unpackBoolList_getD]; simp only [show j < m + 4 by omega, ↓reduceIte])
    have h31 : (2 : Nat) ^ 5 - 1 = 31 := by decide
    rw [h31] at h
    simpa [obsWord, P] using h.symm
  rw [countPre_eq_cntRange, hcnt, hfc]

private theorem deriv_zero_subcube4 (Phi : (Fin 5 → Bool) → Bool)
    (c0 c1 c2 c3 : Fin 5) (hd : DistinctList [c0, c1, c2, c3]) (u : Fin 5 → Bool)
    (hDeg : HasDegreeAtMost 3 5 Phi) :
    let q := fun j : Nat => (packRule 5 Phi).testBit j
    let base := packFin 5 u
    let b0 := 2 ^ c0.val
    let b1 := 2 ^ c1.val
    let b2 := 2 ^ c2.val
    let b3 := 2 ^ c3.val
    xor (q base)
    (xor (q (base ^^^ b3))
    (xor (q (base ^^^ b2))
    (xor (q (base ^^^ b2 ^^^ b3))
    (xor (q (base ^^^ b1))
    (xor (q (base ^^^ b1 ^^^ b3))
    (xor (q (base ^^^ b1 ^^^ b2))
    (xor (q (base ^^^ b1 ^^^ b2 ^^^ b3))
    (xor (q (base ^^^ b0))
    (xor (q (base ^^^ b0 ^^^ b3))
    (xor (q (base ^^^ b0 ^^^ b2))
    (xor (q (base ^^^ b0 ^^^ b2 ^^^ b3))
    (xor (q (base ^^^ b0 ^^^ b1))
    (xor (q (base ^^^ b0 ^^^ b1 ^^^ b3))
    (xor (q (base ^^^ b0 ^^^ b1 ^^^ b2))
         (q (base ^^^ b0 ^^^ b1 ^^^ b2 ^^^ b3)))))))))))))))) = false := by
  have hflip : ∀ (v : Fin 5 → Bool) (i : Fin 5),
      packFin 5 (flipAtFin 5 i v) = packFin 5 v ^^^ 2 ^ i.val := by
    intro v i; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 5
    · rw [packFin_testBit 5 _ ⟨k, hk⟩, Nat.testBit_xor, packFin_testBit 5 v ⟨k, hk⟩,
          Nat.testBit_two_pow]
      dsimp only [flipAtFin]
      by_cases heq : k = i.val
      · subst heq; simp
      · have hne : (⟨k, hk⟩ : Fin 5) ≠ i := fun h => heq (congrArg Fin.val h)
        simp [hne, Ne.symm heq]
    · have hge : 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt 5 _) hge),
          Nat.testBit_xor, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt 5 _) hge),
          Nat.testBit_two_pow]
      simp [show i.val ≠ k by omega]
  have heval : ∀ v : Fin 5 → Bool, (packRule 5 Phi).testBit (packFin 5 v) = Phi v := by
    intro v
    rw [testBit_packRule_of_lt Phi _ (packFin_lt 5 v)]
    congr 1; funext j; exact packFin_testBit 5 v j
  have h0 := hDeg [c0, c1, c2, c3] hd rfl u
  change xor (xor (xor (xor (Phi u) (Phi (flipAtFin 5 c3 u)))
                       (xor (Phi (flipAtFin 5 c2 u)) (Phi (flipAtFin 5 c3 (flipAtFin 5 c2 u)))))
                  (xor (xor (Phi (flipAtFin 5 c1 u)) (Phi (flipAtFin 5 c3 (flipAtFin 5 c1 u))))
                       (xor (Phi (flipAtFin 5 c2 (flipAtFin 5 c1 u))) (Phi (flipAtFin 5 c3 (flipAtFin 5 c2 (flipAtFin 5 c1 u)))))))
             (xor (xor (xor (Phi (flipAtFin 5 c0 u)) (Phi (flipAtFin 5 c3 (flipAtFin 5 c0 u))))
                       (xor (Phi (flipAtFin 5 c2 (flipAtFin 5 c0 u))) (Phi (flipAtFin 5 c3 (flipAtFin 5 c2 (flipAtFin 5 c0 u))))))
                  (xor (xor (Phi (flipAtFin 5 c1 (flipAtFin 5 c0 u))) (Phi (flipAtFin 5 c3 (flipAtFin 5 c1 (flipAtFin 5 c0 u)))))
                       (xor (Phi (flipAtFin 5 c2 (flipAtFin 5 c1 (flipAtFin 5 c0 u))))
                            (Phi (flipAtFin 5 c3 (flipAtFin 5 c2 (flipAtFin 5 c1 (flipAtFin 5 c0 u)))))))) = false at h0
  simp only [← heval, hflip] at h0
  simpa only [Bool.xor_assoc] using h0

private theorem testBit_two_pow_sub_one_sub (n w j : Nat) (hw : w < 2 ^ n) (hj : j < n) :
    (2 ^ n - 1 - w).testBit j = !(w.testBit j) := by
  induction n generalizing w j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
      by_cases hmod : w % 2 = 0
      · have : (2 ^ (n + 1) - 1 - w) % 2 = 1 := by omega
        simp [hmod, this]
      · have hm1 : w % 2 = 1 := by omega
        have : (2 ^ (n + 1) - 1 - w) % 2 = 0 := by omega
        simp [hm1, this]
    | succ j =>
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
      have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
      rw [Nat.testBit_succ, Nat.testBit_succ,
          show (2 ^ (n + 1) - 1 - w) / 2 = 2 ^ n - 1 - w / 2 by omega]
      exact ih (w / 2) j (by omega) (by omega)

private def conjRule (Psi : (Fin 5 → Bool) → Bool) (u : Fin 5 → Bool) : Bool :=
  xor (Psi (fun j => !(u j))) (Psi (fun _ => true))

private def conjTT (tt : Nat) : Nat :=
  packBitsFrom 0 32 (fun w => xor (tt.testBit (31 - w)) (tt.testBit 31))

private theorem rev32Go_lt (k cur acc m : Nat) (ha : acc < 2 ^ m) :
    rev32Go k cur acc < 2 ^ (k + m) := by
  induction k generalizing cur acc m with
  | zero => simpa [rev32Go] using ha
  | succ k ih =>
    unfold rev32Go
    have hstep : (acc <<< 1) ||| (cur &&& 1) < 2 ^ (m + 1) := by
      have h1 : (acc <<< 1) ||| (cur &&& 1) = (cur &&& 1) + acc * 2 ^ 1 := by
        rw [Nat.or_comm, ← add_mul_two_pow_eq_or 1 (cur &&& 1) acc (by rw [Nat.and_one_is_mod]; omega)]
      rw [h1, Nat.pow_succ, Nat.and_one_is_mod]; omega
    have h := ih (cur >>> 1) ((acc <<< 1) ||| (cur &&& 1)) (m + 1) hstep
    rwa [show k + (m + 1) = k + 1 + m by omega] at h

private theorem rev32Go_testBit (k cur acc m j : Nat) (ha : acc < 2 ^ m) (hj : j < k + m) :
    (rev32Go k cur acc).testBit j =
      if j < k then cur.testBit (k - 1 - j) else acc.testBit (j - k) := by
  induction k generalizing cur acc m j with
  | zero => simp [rev32Go]
  | succ k ih =>
    unfold rev32Go
    have hstep_eq : (acc <<< 1) ||| (cur &&& 1) = (cur &&& 1) + acc * 2 ^ 1 := by
      rw [Nat.or_comm, ← add_mul_two_pow_eq_or 1 (cur &&& 1) acc (by rw [Nat.and_one_is_mod]; omega)]
    have hstep_lt : (acc <<< 1) ||| (cur &&& 1) < 2 ^ (m + 1) := by
      rw [hstep_eq, Nat.pow_succ, Nat.and_one_is_mod]; omega
    rw [ih (cur >>> 1) ((acc <<< 1) ||| (cur &&& 1)) (m + 1) j hstep_lt (by omega)]
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte, show j < k + 1 by omega, Nat.testBit_shiftRight]
      congr 1; omega
    · by_cases hjeq : j = k
      · subst hjeq
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Nat.sub_self, Nat.add_sub_cancel,
                   Nat.testBit_zero]
        rw [hstep_eq, Nat.and_one_is_mod, Nat.pow_one, Nat.mul_comm acc 2,
            Nat.add_mul_mod_self_left, Nat.mod_mod]
      · have hgt : k + 1 ≤ j := by omega
        have h1f : Nat.testBit 1 (j - k) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        simp only [hjk, ↓reduceIte, show ¬ j < k + 1 by omega,
                   Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, h1f,
                   Bool.and_false, Bool.or_false,
                   show decide (1 ≤ j - k) = true by simp; omega, Bool.true_and,
                   show j - k - 1 = j - (k + 1) by omega]

private theorem conjTTFast_eq_conjTT (tt : Nat) :
    conjTTFast tt = conjTT tt := by
  apply Nat.eq_of_testBit_eq; intro w
  unfold conjTTFast conjTT
  have hr_lt : rev32Go 32 tt 0 < 2 ^ 32 := by
    have := rev32Go_lt 32 tt 0 0 (by decide); simpa using this
  have hb31 : (((tt >>> 31) &&& 1) == 1) = tt.testBit 31 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
    change Nat.beq ((tt / 2 ^ 31) % 2) 1 = decide ((tt / 2 ^ 31) % 2 = 1)
    by_cases h : (tt / 2 ^ 31) % 2 = 1 <;> simp [h, nat_beq_eq_false_iff_ne]
  by_cases hw : w < 32
  · rw [packBitsFrom_testBit 0 32 _ w hw, Nat.zero_add, hb31]
    have hr_bit : (rev32Go 32 tt 0).testBit w = tt.testBit (31 - w) := by
      have := rev32Go_testBit 32 tt 0 0 w (by decide) (by omega)
      simpa [hw] using this
    cases h31 : tt.testBit 31
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, hr_bit]
    · simp only [↓reduceIte, Nat.testBit_xor,
                 show (4294967295 : Nat) = 2 ^ 32 - 1 by decide,
                 Nat.testBit_two_pow_sub_one, decide_eq_true hw, hr_bit]
      cases tt.testBit (31 - w) <;> rfl
  · have hge : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBitsFrom_lt 0 32 _) hge)]
    split
    · rw [Nat.testBit_xor, show (4294967295 : Nat) = 2 ^ 32 - 1 by decide,
          Nat.testBit_two_pow_sub_one, show decide (w < 32) = false by simp [hw],
          Bool.false_xor,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr_lt hge)]
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr_lt hge)

private theorem conjRule_zero (Psi : (Fin 5 → Bool) → Bool) :
    conjRule Psi (fun _ => false) = false := by
  unfold conjRule; simp

private theorem conjRule_minimalSpan (Psi : (Fin 5 → Bool) → Bool)
    (hMS : MinimalSpan (by omega : 1 ≤ 5) Psi) :
    MinimalSpan (by omega : 1 ≤ 5) (conjRule Psi) := by
  have hx2 : ∀ a b c : Bool, a ≠ b → xor a c ≠ xor b c := by
    intro a b c h heq; apply h; cases a <;> cases b <;> cases c <;> simp_all
  constructor
  · obtain ⟨u1, u2, hag, hne⟩ := hMS.1
    refine ⟨fun j => !(u1 j), fun j => !(u2 j), fun j hj => congrArg Bool.not (hag j hj), ?_⟩
    unfold conjRule; simp only [Bool.not_not]; exact hx2 _ _ _ hne
  · obtain ⟨u1, u2, hag, hne⟩ := hMS.2
    refine ⟨fun j => !(u1 j), fun j => !(u2 j), fun j hj => congrArg Bool.not (hag j hj), ?_⟩
    unfold conjRule; simp only [Bool.not_not]; exact hx2 _ _ _ hne

private theorem conjRule_notLP (Psi : (Fin 5 → Bool) → Bool) (h : ¬ IsLeftPermutive 5 Psi) :
    ¬ IsLeftPermutive 5 (conjRule Psi) := by
  rintro ⟨hw, hlp⟩
  apply h; refine ⟨hw, fun u1 u2 hag hne => ?_⟩
  have h1 := hlp (fun j => !(u1 j)) (fun j => !(u2 j))
    (fun j hj => congrArg Bool.not (hag j hj))
    (by intro he; exact hne (Bool.not_inj he))
  unfold conjRule at h1; simp only [Bool.not_not] at h1
  intro he; apply h1; rw [he]

private theorem conjRule_notRP (Psi : (Fin 5 → Bool) → Bool) (h : ¬ IsRightPermutive 5 Psi) :
    ¬ IsRightPermutive 5 (conjRule Psi) := by
  rintro ⟨hw, hrp⟩
  apply h; refine ⟨hw, fun u1 u2 hag hne => ?_⟩
  have h1 := hrp (fun j => !(u1 j)) (fun j => !(u2 j))
    (fun j hj => congrArg Bool.not (hag j hj))
    (by intro he; exact hne (Bool.not_inj he))
  unfold conjRule at h1; simp only [Bool.not_not] at h1
  intro he; apply h1; rw [he]

private theorem conjRule_degree (Psi : (Fin 5 → Bool) → Bool) (hDeg : HasDegreeAtMost 3 5 Psi) :
    HasDegreeAtMost 3 5 (conjRule Psi) := by
  have hcomp : ∀ (coords : List (Fin 5)) (u : Fin 5 → Bool),
      coords ≠ [] →
      iterBoolDeriv 5 coords (conjRule Psi) u =
        iterBoolDeriv 5 coords Psi (fun j => !(u j)) := by
    intro coords u hne
    have hfl : ∀ (i : Fin 5) (v : Fin 5 → Bool),
        (fun j => !(flipAtFin 5 i v j)) = flipAtFin 5 i (fun j => !(v j)) := by
      intro i v; funext j; unfold flipAtFin; by_cases h : j = i <;> simp [h]
    induction coords generalizing u with
    | nil => exact False.elim (hne rfl)
    | cons i is ih =>
      cases is with
      | nil =>
        change xor (conjRule Psi u) (conjRule Psi (flipAtFin 5 i u)) =
               xor (Psi (fun j => !(u j))) (Psi (flipAtFin 5 i (fun j => !(u j))))
        unfold conjRule; rw [hfl i u]
        cases Psi (fun j => !(u j)) <;> cases Psi (flipAtFin 5 i (fun j => !(u j))) <;>
          cases Psi (fun _ => true) <;> rfl
      | cons j js =>
        change xor (iterBoolDeriv 5 (j :: js) (conjRule Psi) u)
                   (iterBoolDeriv 5 (j :: js) (conjRule Psi) (flipAtFin 5 i u)) =
               xor (iterBoolDeriv 5 (j :: js) Psi (fun k => !(u k)))
                   (iterBoolDeriv 5 (j :: js) Psi (flipAtFin 5 i (fun k => !(u k))))
        rw [ih u (by simp), ih (flipAtFin 5 i u) (by simp), hfl i u]
  intro coords hd hlen u
  rw [hcomp coords u (by intro h; rw [h] at hlen; simp at hlen)]
  exact hDeg coords hd hlen (fun j => !(u j))

private theorem packRule_conjRule (Psi : (Fin 5 → Bool) → Bool) :
    packRule 5 (conjRule Psi) = conjTT (packRule 5 Psi) := by
  apply Nat.eq_of_testBit_eq; intro w
  by_cases hw : w < 32
  · rw [testBit_packRule_of_lt _ w hw, conjTT, packBitsFrom_testBit 0 32 _ w hw, Nat.zero_add,
        testBit_packRule_of_lt Psi (31 - w) (by omega),
        testBit_packRule_of_lt Psi 31 (by omega)]
    unfold conjRule; congr 1
    · congr 1; funext j
      exact (testBit_two_pow_sub_one_sub 5 w j.val hw j.isLt).symm
    · congr 1; funext j
      symm; change (2 ^ 5 - 1).testBit j.val = true
      rw [Nat.testBit_two_pow_sub_one]; simp [j.isLt]
  · have hge : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    unfold conjTT
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packRule_lt 5 _) hge),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBitsFrom_lt 0 32 _) hge)]

private theorem conjTT_invol (tt : Nat) (htt : tt < 2 ^ 32) (h0 : tt.testBit 0 = false) :
    conjTT (conjTT tt) = tt := by
  apply Nat.eq_of_testBit_eq; intro w
  by_cases hw : w < 32
  · unfold conjTT
    rw [packBitsFrom_testBit 0 32 _ w hw, Nat.zero_add,
        packBitsFrom_testBit 0 32 _ (31 - w) (by omega), Nat.zero_add,
        packBitsFrom_testBit 0 32 _ 31 (by omega), Nat.zero_add,
        show 31 - (31 - w) = w by omega, show 31 - 31 = 0 by omega, h0]
    cases tt.testBit w <;> cases tt.testBit 31 <;> rfl
  · have hge : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    have hlt : conjTT (conjTT tt) < 2 ^ 32 := by unfold conjTT; exact packBitsFrom_lt 0 32 _
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt hge),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le htt hge)]

private theorem conjRule_pMask_eq (Psi : (Fin 5 → Bool) → Bool) :
    packBitsFrom 0 16 (fun z =>
      xor ((packRule 5 (conjRule Psi)).testBit (2 * z))
          ((packRule 5 (conjRule Psi)).testBit (1 + 2 * z))) =
    conjPMask (packBitsFrom 0 16 (fun z =>
      xor ((packRule 5 Psi).testBit (2 * z))
          ((packRule 5 Psi).testBit (1 + 2 * z)))) := by
  apply Nat.eq_of_testBit_eq; intro z
  by_cases hz : z < 16
  · rw [packBitsFrom_testBit 0 16 _ z hz, Nat.zero_add,
        conjPMask_eq_pack, packBitsFrom_testBit 0 16 _ z hz, Nat.zero_add,
        packBitsFrom_testBit 0 16 _ (15 - z) (by omega), Nat.zero_add,
        packRule_conjRule Psi, conjTT,
        packBitsFrom_testBit 0 32 _ (2 * z) (by omega), Nat.zero_add,
        packBitsFrom_testBit 0 32 _ (1 + 2 * z) (by omega), Nat.zero_add,
        show 31 - 2 * z = 1 + 2 * (15 - z) by omega,
        show 31 - (1 + 2 * z) = 2 * (15 - z) by omega]
    cases (packRule 5 Psi).testBit (2 * (15 - z)) <;>
      cases (packRule 5 Psi).testBit (1 + 2 * (15 - z)) <;>
      cases (packRule 5 Psi).testBit 31 <;> rfl
  · have hge : 2 ^ 16 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) (by omega)
    rw [conjPMask_eq_pack]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBitsFrom_lt 0 16 _) hge),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packBitsFrom_lt 0 16 _) hge)]

private theorem conjRule_leftClosing (Psi : (Fin 5 → Bool) → Bool)
    (hLC : ∀ x y : Int → Bool, PiB 1 Psi x = PiB 1 Psi y →
      (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y) :
    ∀ x y : Int → Bool, PiB 1 (conjRule Psi) x = PiB 1 (conjRule Psi) y →
      (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y := by
  intro x y hEq ⟨b, hb⟩
  have hflip_eq : PiB 1 Psi (fun i => !(x i)) = PiB 1 Psi (fun i => !(y i)) := by
    funext i
    have hi := congrFun hEq i
    unfold PiB at hi ⊢
    unfold conjRule at hi
    cases h1 : Psi (fun j => !(x (1 * i + j.val))) <;>
      cases h2 : Psi (fun j => !(y (1 * i + j.val))) <;>
      cases h3 : Psi (fun _ => true) <;> simp_all
  have heq := hLC (fun i => !(x i)) (fun i => !(y i)) hflip_eq
    ⟨b, fun i hi => congrArg Bool.not (hb i hi)⟩
  funext i; exact Bool.not_inj (congrFun heq i)

private theorem matchObs_conj_generic (tt tt' : Nat) (b31 : Bool)
    (hbits : ∀ w, w < 32 → tt'.testBit w = xor (tt.testBit (31 - w)) b31)
    (r x y : Nat) (hx : x < 2 ^ (r + 4)) (hy : y < 2 ^ r) :
    matchObs r 31 tt' x y =
    matchObs r 31 tt (2 ^ (r + 4) - 1 - x) (if b31 then 2 ^ r - 1 - y else y) := by
  induction r generalizing x y with
  | zero => rfl
  | succ r ih =>
    unfold matchObs
    have hpos : 0 < 2 ^ (r + 4) := Nat.pow_pos (by decide)
    have hland : ∀ a, Nat.land a 31 = a % 32 := fun a => by
      change a &&& (2 ^ 5 - 1) = a % 2 ^ 5; exact Nat.and_two_pow_sub_one_eq_mod a 5
    have hsh : ∀ a, Nat.shiftRight a 1 = a / 2 := fun a => by
      change a >>> 1 = a / 2 ^ 1; rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    rw [hland, hland, hsh, hsh, hbits (x % 32) (Nat.mod_lt x (by decide))]
    have hmod : (2 ^ (r + 1 + 4) - 1 - x) % 32 = 31 - x % 32 := by
      have hd := Nat.div_add_mod x 32
      have h32 : 32 ∣ 2 ^ (r + 1 + 4) := by
        refine ⟨2 ^ r, ?_⟩
        rw [show r + 1 + 4 = r + 5 by omega, Nat.pow_add, Nat.mul_comm]
      rcases h32 with ⟨q, hq⟩
      rw [hq] at hx ⊢; omega
    rw [hmod]
    have hybit : (if b31 then 2 ^ (r + 1) - 1 - y else y).testBit 0 =
        xor (y.testBit 0) b31 := by
      cases b31
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      · simp only [↓reduceIte]
        rw [testBit_two_pow_sub_one_sub (r + 1) y 0 hy (by omega)]
        cases y.testBit 0 <;> rfl
    rw [hybit]
    have hhead :
        Bool.not (Bool.xor (xor (tt.testBit (31 - x % 32)) b31) (y.testBit 0)) =
        Bool.not (Bool.xor (tt.testBit (31 - x % 32)) (xor (y.testBit 0) b31)) := by
      cases tt.testBit (31 - x % 32) <;> cases b31 <;> cases y.testBit 0 <;> rfl
    rw [hhead]
    have hdivx : (2 ^ (r + 1 + 4) - 1 - x) / 2 = 2 ^ (r + 4) - 1 - x / 2 := by
      have hp : 2 ^ (r + 1 + 4) = 2 * 2 ^ (r + 4) := by
        rw [show r + 1 + 4 = (r + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    have hdivy : (if b31 then 2 ^ (r + 1) - 1 - y else y) / 2 =
        if b31 then 2 ^ r - 1 - y / 2 else y / 2 := by
      split
      · have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
        have hposr : 0 < 2 ^ r := Nat.pow_pos (by decide)
        omega
      · rfl
    have hx' : x / 2 < 2 ^ (r + 4) := by
      rw [show r + 1 + 4 = (r + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm] at hx; omega
    have hy' : y / 2 < 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm] at hy; omega
    congr 1
    rw [nat_shr_eq, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.pow_one, hdivx, hdivy]
    exact ih (x / 2) (y / 2) hx' hy'

private theorem conjRule_countPre {k m v : Nat} {d : Int} (Psi : (Fin 5 → Bool) → Bool)
    (hk : 1 ≤ k) (hMS : MinimalSpan (by omega : 1 ≤ 5) Psi)
    (hEx : Exact 1 5 k d (fun l => Psi (fun j => l.getD j.val false)))
    (hm : 1 ≤ m) (hv : v < 2 ^ m) :
    countPre m 31 (packRule 5 (conjRule Psi)) v (2 ^ (m + 4)) = 16 := by
  let tt := packRule 5 Psi
  let v' := if tt.testBit 31 then 2 ^ m - 1 - v else v
  have hv' : v' < 2 ^ m := by
    dsimp only [v']; split
    · have : 0 < 2 ^ m := Nat.pow_pos (by decide); omega
    · exact hv
  have hmatch : ∀ u, u < 2 ^ (m + 4) →
      matchObs m 31 (packRule 5 (conjRule Psi)) u v =
      matchObs m 31 tt (2 ^ (m + 4) - 1 - u) v' := by
    intro u hu; rw [packRule_conjRule Psi]
    exact matchObs_conj_generic tt (conjTT tt) (tt.testBit 31)
      (fun w hw => by unfold conjTT; rw [packBitsFrom_testBit 0 32 _ w hw, Nat.zero_add])
      m u v hu hv
  have hrev : ∀ (f : Nat → Bool) (N : Nat),
      cntRange (fun u => f (N - 1 - u)) N = cntRange f N := by
    intro f N
    have haux : ∀ (a b : Nat), a + b = N →
        cntRange (fun u => f (N - 1 - u)) a + cntRange f b = cntRange f N := by
      intro a; induction a with
      | zero => intro b hab; simp at hab; subst hab; simp [cntRange]
      | succ a ih =>
        intro b hab; rw [cntRange]
        have heq : cntRange f (b + 1) = (cond (f b) 1 0) + cntRange f b := rfl
        have hfb : N - 1 - a = b := by omega
        rw [hfb]; have hstep := ih (b + 1) (by omega); rw [heq] at hstep; omega
    have := haux N 0 (by omega); simpa [cntRange] using this
  rw [countPre_eq_cntRange, cntRange_congr hmatch]
  have hrev0 := hrev (fun w => matchObs m 31 tt w v') (2 ^ (m + 4))
  rw [hrev0, ← countPre_eq_cntRange]
  exact countPre_five_of_exact Psi hk hMS hEx hm hv'

private theorem conjRule_checkDiamond_refutes {m k : Nat} {d : Int} (hk : 1 ≤ k)
    (Psi : (Fin 5 → Bool) → Bool) (hMS : MinimalSpan (by omega : 1 ≤ 5) Psi)
    (hEx : Exact 1 5 k d (fun l => Psi (fun j => l.getD j.val false)))
    (l r u1 u2 : Nat)
    (hChk : checkDiamond m (packRule 5 (conjRule Psi)) l r u1 u2 = true) : False := by
  unfold checkDiamond at hChk
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hChk
  rcases hChk with ⟨⟨⟨⟨⟨hl, hr⟩, hu1⟩, hu2⟩, hne⟩, hsteps⟩
  have hposm : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have hChkPsi : checkDiamond m (packRule 5 Psi) (15 - l) (15 - r) (2 ^ m - 1 - u1) (2 ^ m - 1 - u2) = true := by
    unfold checkDiamond
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
    refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩,
             by intro he; apply hne; omega⟩, ?_⟩
    have hstep_all : ∀ j, j < m + 4 →
        bEq (tbit (packRule 5 Psi) (((15 - l + (2 ^ m - 1 - u1) * 16 + (15 - r) * 2 ^ (4 + m)) / 2 ^ j) % 32))
            (tbit (packRule 5 Psi) (((15 - l + (2 ^ m - 1 - u2) * 16 + (15 - r) * 2 ^ (4 + m)) / 2 ^ j) % 32)) = true := by
      intro j hj
      have h0 := checkDiamondSteps_spec (packRule 5 (conjRule Psi)) _ _ (m + 4) j hsteps hj
      rw [packRule_conjRule Psi, conjTT,
          packBitsFrom_testBit 0 32 _ _ (Nat.mod_lt _ (by decide)), Nat.zero_add,
          packBitsFrom_testBit 0 32 _ _ (Nat.mod_lt _ (by decide)), Nat.zero_add] at h0
      have hcompl : ∀ u, u < 2 ^ m →
          ((15 - l + (2 ^ m - 1 - u) * 16 + (15 - r) * 2 ^ (4 + m)) / 2 ^ j) % 32 =
            31 - ((l + u * 16 + r * 2 ^ (4 + m)) / 2 ^ j) % 32 := by
        intro u hu
        have hp1 : 2 ^ (4 + m) = 16 * 2 ^ m := by simp [Nat.pow_add]
        have hp2 : 2 ^ (m + 8) = 16 * 2 ^ (4 + m) := by
          rw [show m + 8 = 4 + (4 + m) by omega, Nat.pow_add]
        have hlt_a : l + u * 16 + r * 2 ^ (4 + m) < 2 ^ (m + 8) := by
          have hu16 : (u + 1) * 16 ≤ 2 ^ (4 + m) := by
            rw [hp1, Nat.mul_comm 16]; exact Nat.mul_le_mul_right 16 (by omega)
          have hr16 : (r + 1) * 2 ^ (4 + m) ≤ 16 * 2 ^ (4 + m) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at hu16 hr16; rw [hp2]; omega
        have htot : 15 - l + (2 ^ m - 1 - u) * 16 + (15 - r) * 2 ^ (4 + m) =
            2 ^ (m + 8) - 1 - (l + u * 16 + r * 2 ^ (4 + m)) := by
          have hu_le : u * 16 ≤ 2 ^ (4 + m) - 16 := by
            have := Nat.mul_le_mul_right 16 (show u + 1 ≤ 2 ^ m by omega)
            rw [Nat.succ_mul, Nat.mul_comm (2 ^ m) 16, ← hp1] at this; omega
          have hr_le : r * 2 ^ (4 + m) ≤ 15 * 2 ^ (4 + m) := Nat.mul_le_mul_right _ (by omega)
          have hA_ge : 16 ≤ 2 ^ (4 + m) := by
            rw [hp1]; exact Nat.le_mul_of_pos_right 16 hposm
          rw [Nat.sub_mul, Nat.sub_mul, Nat.sub_mul, Nat.one_mul,
              Nat.mul_comm (2 ^ m) 16, ← hp1, hp2]
          omega
        rw [htot]
        have hp : 2 ^ (m + 8) = 2 ^ j * 2 ^ (m + 8 - j) := by
          rw [← Nat.pow_add, show j + (m + 8 - j) = m + 8 by omega]
        have hdiv : (2 ^ (m + 8) - 1 - (l + u * 16 + r * 2 ^ (4 + m))) / 2 ^ j =
            2 ^ (m + 8 - j) - 1 - (l + u * 16 + r * 2 ^ (4 + m)) / 2 ^ j := by
          rw [hp] at hlt_a ⊢
          exact sub_one_sub_div (2 ^ j) (2 ^ (m + 8 - j)) (l + u * 16 + r * 2 ^ (4 + m))
            (Nat.pow_pos (by decide)) hlt_a
        rw [hdiv]
        have h32 : 32 ∣ 2 ^ (m + 8 - j) := by
          refine ⟨2 ^ (m + 8 - j - 5), ?_⟩
          rw [show 32 = 2 ^ 5 by decide, ← Nat.pow_add, show 5 + (m + 8 - j - 5) = m + 8 - j by omega]
        rcases h32 with ⟨q, hq⟩
        have hlt_w : (l + u * 16 + r * 2 ^ (4 + m)) / 2 ^ j < 32 * q := by
          rw [← hq]; rw [hp] at hlt_a; exact Nat.div_lt_of_lt_mul hlt_a
        rw [hq]
        let W := (l + u * 16 + r * 2 ^ (4 + m)) / 2 ^ j
        have hdm := Nat.div_add_mod W 32
        have hq_lt : W / 32 < q := Nat.div_lt_of_lt_mul hlt_w
        omega
      rw [tbit_eq_testBit, tbit_eq_testBit, hcompl u1 hu1, hcompl u2 hu2]
      have hxc : ∀ a b c : Bool, xor a c = xor b c → bEq a b = true := by
        intro a b c; cases a <;> cases b <;> cases c <;> decide
      exact hxc _ _ _ h0
    have hfold : ∀ (n w1 w2 : Nat),
        (∀ j, j < n → bEq (tbit (packRule 5 Psi) ((w1 / 2 ^ j) % 32))
                          (tbit (packRule 5 Psi) ((w2 / 2 ^ j) % 32)) = true) →
        checkDiamondSteps (packRule 5 Psi) w1 w2 n = true := by
      intro n; induction n with
      | zero => intro _ _ _; rfl
      | succ n ih =>
        intro w1 w2 hall
        unfold checkDiamondSteps; rw [Bool.and_eq_true]
        refine ⟨by simpa using hall 0 (by omega), ih (w1 / 2) (w2 / 2) (fun j hj => ?_)⟩
        have h := hall (j + 1) (by omega)
        rwa [show 2 ^ (j + 1) = 2 * 2 ^ j by rw [Nat.pow_succ, Nat.mul_comm],
             ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h
    exact hfold (m + 4) _ _ hstep_all
  exact checkDiamond_refutes_exact hk Psi hMS (15 - l) (15 - r) (2 ^ m - 1 - u1) (2 ^ m - 1 - u2) hChkPsi hEx

/-! ### Stage-0 unordered 120-pair left-closing witness soundness -/

private theorem pairIdx_step (zx zy : Nat) (h1 : zx < zy) (h2 : zy < 16)
    (hlast : pairIdx zx zy + 1 < 120) :
    let nzx := if zy = 15 then zx + 1 else zx
    let nzy := if zy = 15 then zx + 2 else zy + 1
    nzx < nzy ∧ nzy < 16 ∧ pairIdx nzx nzy = pairIdx zx zy + 1 := by
  have hfin : ∀ (x y : Fin 16), x.val < y.val → pairIdx x.val y.val + 1 < 120 →
      (if y.val = 15 then x.val + 1 else x.val) < (if y.val = 15 then x.val + 2 else y.val + 1) ∧
      (if y.val = 15 then x.val + 2 else y.val + 1) < 16 ∧
      pairIdx (if y.val = 15 then x.val + 1 else x.val) (if y.val = 15 then x.val + 2 else y.val + 1) =
        pairIdx x.val y.val + 1 := by decide +kernel
  exact hfin ⟨zx, by omega⟩ ⟨zy, h2⟩ h1 hlast

private theorem pairIdx_start_hi : pairIdx 4 11 = 60 := by decide +kernel
private theorem pairIdx_start_lo : pairIdx 0 1 = 0 := by decide +kernel

private theorem pairIdx_lt_120 {a b : Nat} (ha : a < 16) (hb : b < 16) (hne : a ≠ b) :
    pairIdx a b < 120 := by
  have hfin : ∀ (x y : Fin 16), x.val ≠ y.val → pairIdx x.val y.val < 120 := by decide +kernel
  exact hfin ⟨a, ha⟩ ⟨b, hb⟩ hne

private theorem pairIdx_comm (a b : Nat) : pairIdx a b = pairIdx b a := by
  unfold pairIdx
  by_cases hab : a = b
  · subst hab; rfl
  · by_cases hlt : a < b
    · simp [show a ≤ b by omega, show ¬ b ≤ a by omega]
    · simp [show ¬ a ≤ b by omega, show b ≤ a by omega]

private theorem pairIdx_inj {x1 y1 x2 y2 : Nat}
    (h1 : x1 < y1) (hy1 : y1 < 16) (h2 : x2 < y2) (hy2 : y2 < 16)
    (heq : pairIdx x1 y1 = pairIdx x2 y2) : x1 = x2 ∧ y1 = y2 := by
  have hfin : ∀ (a b c d : Fin 16), a.val < b.val → c.val < d.val →
      pairIdx a.val b.val = pairIdx c.val d.val → a.val = c.val ∧ b.val = d.val := by decide +kernel
  exact hfin ⟨x1, by omega⟩ ⟨y1, hy1⟩ ⟨x2, by omega⟩ ⟨y2, hy2⟩ h1 h2 heq

private theorem verifyW120_closed {P z0 wLo wHi : Nat}
    (h : verifyW120 P z0 wLo wHi = true) :
    z0 < 16 ∧ bit16 P z0 = false ∧
    inW120 wLo wHi ((z0 * 2) % 16) (((z0 * 2) % 16) + 1) = true ∧
    ∀ (a b : Nat), a < 16 → b < 16 → a ≠ b → inW120 wLo wHi a b = true →
      ∀ d : Bool, ∃ xk yk : Bool,
        xor (xk && bit16 P a) (yk && bit16 P b) = d ∧
        inW120 wLo wHi ((a * 2) % 16 + xk.toNat) ((b * 2) % 16 + yk.toNat) = true := by
  unfold verifyW120 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨hz0, hPz0⟩, hinit⟩, hlo⟩, hhi⟩
  have hgo : ∀ (rem zx zy bits a b : Nat),
      verifyActive120Go P wLo wHi rem zx zy bits = true →
      zx < zy → zy < 16 → a < b → b < 16 →
      pairIdx zx zy ≤ pairIdx a b → pairIdx a b < pairIdx zx zy + rem →
      bits.testBit (pairIdx a b - pairIdx zx zy) = true →
      ∀ d : Bool, ∃ xk yk : Bool,
        xor (xk && bit16 P a) (yk && bit16 P b) = d ∧
        inW120 wLo wHi ((a * 2) % 16 + xk.toNat) ((b * 2) % 16 + yk.toNat) = true := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ hlt; omega
    | succ rem ih =>
      intro zx zy bits a b hv hzx hzy ha hb hle hlt hbit d
      unfold verifyActive120Go at hv; dsimp only at hv
      have hshr : bits >>> 1 = bits / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have hbmod_eq : bits &&& 1 = bits % 2 := Nat.and_one_is_mod bits
      rw [hshr, hbmod_eq] at hv
      by_cases hcur : pairIdx zx zy = pairIdx a b
      · rcases pairIdx_inj hzx hzy ha hb hcur with ⟨rfl, rfl⟩
        have hb0 : bits % 2 ≠ 0 := by
          have := hbit; rw [hcur, Nat.sub_self, Nat.testBit_zero] at this
          intro h0; simp [h0] at this
        have hbf : ((bits % 2) == 0) = false := beq_false_of_ne hb0
        rw [hbf] at hv; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hv
        have hpick : ∀ d0 : Bool,
            (!(xor (xor (false && bit16 P zx) (false && bit16 P zy)) d0) &&
              inW120 wLo wHi ((zx * 2) % 16 + (false : Bool).toNat) ((zy * 2) % 16 + (false : Bool).toNat) ||
             !(xor (xor (false && bit16 P zx) (true && bit16 P zy)) d0) &&
              inW120 wLo wHi ((zx * 2) % 16 + (false : Bool).toNat) ((zy * 2) % 16 + (true : Bool).toNat) ||
             !(xor (xor (true && bit16 P zx) (false && bit16 P zy)) d0) &&
              inW120 wLo wHi ((zx * 2) % 16 + (true : Bool).toNat) ((zy * 2) % 16 + (false : Bool).toNat) ||
             !(xor (xor (true && bit16 P zx) (true && bit16 P zy)) d0) &&
              inW120 wLo wHi ((zx * 2) % 16 + (true : Bool).toNat) ((zy * 2) % 16 + (true : Bool).toNat)) = true →
            ∃ xk yk : Bool,
              xor (xk && bit16 P zx) (yk && bit16 P zy) = d0 ∧
              inW120 wLo wHi ((zx * 2) % 16 + xk.toNat) ((zy * 2) % 16 + yk.toNat) = true := by
          intro d0 hd0
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hd0
          have h1 : ∀ (xk yk : Bool),
              !(xor (xor (xk && bit16 P zx) (yk && bit16 P zy)) d0) = true →
              xor (xk && bit16 P zx) (yk && bit16 P zy) = d0 := by
            intro xk yk hx
            generalize bit16 P zx = bx at hx ⊢; generalize bit16 P zy = byy at hx ⊢
            cases xk <;> cases yk <;> cases bx <;> cases byy <;> cases d0 <;> simp_all
          rcases hd0 with ((h00 | h01) | h10) | h11
          · exact ⟨false, false, h1 false false h00.1, h00.2⟩
          · exact ⟨false, true, h1 false true h01.1, h01.2⟩
          · exact ⟨true, false, h1 true false h10.1, h10.2⟩
          · exact ⟨true, true, h1 true true h11.1, h11.2⟩
        cases d
        · exact hpick false hv.1.1
        · exact hpick true hv.1.2
      · have hle1 : pairIdx zx zy + 1 ≤ pairIdx a b := by omega
        have ha16 : a < 16 := by omega
        have hab' : a ≠ b := by omega
        have h120 : pairIdx zx zy + 1 < 120 := Nat.lt_of_le_of_lt hle1 (pairIdx_lt_120 ha16 hb hab')
        have ⟨hnl, hnh, hnpi⟩ := pairIdx_step zx zy hzx hzy h120
        have hv_rec : verifyActive120Go P wLo wHi rem
            (if zy = 15 then zx + 1 else zx) (if zy = 15 then zx + 2 else zy + 1) (bits / 2) = true := by
          have hzy_eq : (zy == 15) = decide (zy = 15) := by
            by_cases hz : zy = 15 <;> simp [hz, beq_false_of_ne]
          rw [hzy_eq] at hv
          by_cases hz : bits % 2 = 0
          · simpa [hz] using hv
          · have hbf : ((bits % 2) == 0) = false := beq_false_of_ne hz
            rw [hbf] at hv; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hv
            simpa [hz] using hv.2
        have hbit' : (bits / 2).testBit (pairIdx a b - (pairIdx zx zy + 1)) = true := by
          rw [← Nat.testBit_succ]
          change bits.testBit ((pairIdx a b - (pairIdx zx zy + 1)) + 1) = true
          rwa [show (pairIdx a b - (pairIdx zx zy + 1)) + 1 = pairIdx a b - pairIdx zx zy by omega]
        exact ih _ _ (bits / 2) a b hv_rec hnl hnh ha hb (by omega) (by omega) (by rwa [hnpi]) d
  have hbit_of_get : ∀ u, u < 120 → getBit120 wLo wHi u = true →
      (if u < 60 then wLo.testBit u else wHi.testBit (u - 60)) = true := by
    intro u _ hg; unfold getBit120 at hg
    by_cases h60 : u < 60
    · simp only [h60, ↓reduceIte] at hg ⊢
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hg
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      exact beq_iff_eq.mp hg
    · simp only [h60, ↓reduceIte] at hg ⊢
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] at hg
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      exact beq_iff_eq.mp hg
  refine ⟨hz0, hPz0, hinit, fun a b ha hb hab hin d => ?_⟩
  by_cases hlt : a < b
  · have hget : getBit120 wLo wHi (pairIdx a b) = true := by
      unfold inW120 at hin; simp [beq_false_of_ne hab] at hin; exact hin
    have hidx120 : pairIdx a b < 120 := pairIdx_lt_120 ha hb hab
    have hbt := hbit_of_get (pairIdx a b) hidx120 hget
    by_cases h60 : pairIdx a b < 60
    · simp only [h60, ↓reduceIte] at hbt
      exact hgo 60 0 1 wLo a b hlo (by omega) (by omega) hlt hb
        (by rw [pairIdx_start_lo]; omega) (by rw [pairIdx_start_lo]; omega)
        (by rwa [pairIdx_start_lo, Nat.sub_zero]) d
    · simp only [h60, ↓reduceIte] at hbt
      exact hgo 60 4 11 wHi a b hhi (by omega) (by omega) hlt hb
        (by rw [pairIdx_start_hi]; omega) (by rw [pairIdx_start_hi]; omega)
        (by rwa [pairIdx_start_hi]) d
  · have hgt : b < a := by omega
    have hin' : inW120 wLo wHi b a = true := by
      unfold inW120 at hin ⊢; rw [pairIdx_comm b a]
      simp [beq_false_of_ne (Ne.symm hab)]
      simp [beq_false_of_ne hab] at hin; exact hin
    have hget : getBit120 wLo wHi (pairIdx b a) = true := by
      unfold inW120 at hin'; simp [beq_false_of_ne (Ne.symm hab)] at hin'; exact hin'
    have hidx120 : pairIdx b a < 120 := pairIdx_lt_120 hb ha (Ne.symm hab)
    have hbt := hbit_of_get (pairIdx b a) hidx120 hget
    have hres : ∃ xk yk : Bool,
        xor (xk && bit16 P b) (yk && bit16 P a) = d ∧
        inW120 wLo wHi ((b * 2) % 16 + xk.toNat) ((a * 2) % 16 + yk.toNat) = true := by
      by_cases h60 : pairIdx b a < 60
      · simp only [h60, ↓reduceIte] at hbt
        exact hgo 60 0 1 wLo b a hlo (by omega) (by omega) hgt ha
          (by rw [pairIdx_start_lo]; omega) (by rw [pairIdx_start_lo]; omega)
          (by rwa [pairIdx_start_lo, Nat.sub_zero]) d
      · simp only [h60, ↓reduceIte] at hbt
        exact hgo 60 4 11 wHi b a hhi (by omega) (by omega) hgt ha
          (by rw [pairIdx_start_hi]; omega) (by rw [pairIdx_start_hi]; omega)
          (by rwa [pairIdx_start_hi]) d
    obtain ⟨yk, xk, heq, hnxt⟩ := hres
    refine ⟨xk, yk, by rw [Bool.xor_comm]; exact heq, ?_⟩
    unfold inW120 at hnxt ⊢
    by_cases hsm : (a * 2) % 16 + xk.toNat = (b * 2) % 16 + yk.toNat
    · simp [hsm]
    · rw [pairIdx_comm]; simp [beq_false_of_ne hsm]
      simp [beq_false_of_ne (Ne.symm hsm)] at hnxt; exact hnxt

private noncomputable def w120StatePair (pMask z0 wLo wHi : Nat) (Qfn : Nat → Bool) : Nat → Nat × Nat
  | 0 => ((z0 * 2) % 16, ((z0 * 2) % 16) + 1)
  | n + 1 =>
    let st := w120StatePair pMask z0 wLo wHi Qfn n
    if st.1 = st.2 then ((st.1 * 2) % 16, (st.2 * 2) % 16)
    else if h : ∃ xk yk : Bool,
        xor (xk && bit16 pMask st.1) (yk && bit16 pMask st.2) = xor (Qfn st.1) (Qfn st.2) ∧
        inW120 wLo wHi ((st.1 * 2) % 16 + xk.toNat) ((st.2 * 2) % 16 + yk.toNat) = true
    then
      let xk := Classical.choose h
      let yk := Classical.choose (Classical.choose_spec h)
      ((st.1 * 2) % 16 + xk.toNat, (st.2 * 2) % 16 + yk.toNat)
    else ((st.1 * 2) % 16, (st.2 * 2) % 16)

private noncomputable def w120XRow (pMask z0 wLo wHi : Nat) (Qfn : Nat → Bool) (i : Int) : Bool :=
  if 5 ≤ i then false
  else if 1 ≤ i then z0.testBit (i - 1).toNat
  else if i = 0 then false
  else ((w120StatePair pMask z0 wLo wHi Qfn (-i).toNat).1).testBit 0

private noncomputable def w120YRow (pMask z0 wLo wHi : Nat) (Qfn : Nat → Bool) (i : Int) : Bool :=
  if 5 ≤ i then false
  else if 1 ≤ i then z0.testBit (i - 1).toNat
  else if i = 0 then true
  else ((w120StatePair pMask z0 wLo wHi Qfn (-i).toNat).2).testBit 0

private theorem w120_contradiction {pMask z0 wLo wHi : Nat}
    (Psi : (Fin 5 → Bool) → Bool) (Qfn : Nat → Bool)
    (hPsi_split : ∀ (x0 : Bool) (z : Nat), z < 16 →
      Psi (fun j => if j.val = 0 then x0 else z.testBit (j.val - 1)) =
      xor (Qfn z) (x0 && bit16 pMask z))
    (hV : verifyW120 pMask z0 wLo wHi = true)
    (hLC : ∀ x y : Int → Bool, PiB 1 Psi x = PiB 1 Psi y →
      (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y) : False := by
  rcases verifyW120_closed hV with ⟨hz0, hPz0, hinit, hstep⟩
  let statePair := w120StatePair pMask z0 wLo wHi Qfn
  let xRow := w120XRow pMask z0 wLo wHi Qfn
  let yRow := w120YRow pMask z0 wLo wHi Qfn
  have hinv : ∀ n, (statePair n).1 < 16 ∧ (statePair n).2 < 16 ∧
      inW120 wLo wHi (statePair n).1 (statePair n).2 = true := by
    intro n; induction n with
    | zero =>
      refine ⟨by dsimp only [statePair, w120StatePair]; omega, ?_, hinit⟩
      dsimp only [statePair, w120StatePair]
      rw [show (z0 * 2) % 16 = 2 * (z0 % 8) by omega]; omega
    | succ n ih =>
      rcases ih with ⟨h1, h2, hin⟩
      have hsp_def : statePair (n + 1) =
          if (statePair n).1 = (statePair n).2
          then (((statePair n).1 * 2) % 16, ((statePair n).2 * 2) % 16)
          else if h : ∃ xk yk : Bool,
              xor (xk && bit16 pMask (statePair n).1) (yk && bit16 pMask (statePair n).2) =
                xor (Qfn (statePair n).1) (Qfn (statePair n).2) ∧
              inW120 wLo wHi (((statePair n).1 * 2) % 16 + xk.toNat)
                             (((statePair n).2 * 2) % 16 + yk.toNat) = true
          then (((statePair n).1 * 2) % 16 + (Classical.choose h).toNat,
                ((statePair n).2 * 2) % 16 + (Classical.choose (Classical.choose_spec h)).toNat)
          else (((statePair n).1 * 2) % 16, ((statePair n).2 * 2) % 16) := rfl
      rw [hsp_def]
      by_cases heq : (statePair n).1 = (statePair n).2
      · simp only [heq, ↓reduceIte]
        exact ⟨by omega, by omega, by unfold inW120; simp⟩
      · have hex := hstep (statePair n).1 (statePair n).2 h1 h2 heq hin
          (xor (Qfn (statePair n).1) (Qfn (statePair n).2))
        simp only [heq, ↓reduceIte, hex, ↓reduceDIte]
        have hspec := Classical.choose_spec (Classical.choose_spec hex)
        refine ⟨?_, ?_, hspec.2⟩
        · have hev : (statePair n).1 * 2 % 16 = 2 * ((statePair n).1 % 8) := by omega
          cases Classical.choose hex <;> simp <;> omega
        · have hev : (statePair n).2 * 2 % 16 = 2 * ((statePair n).2 % 8) := by omega
          cases Classical.choose (Classical.choose_spec hex) <;> simp <;> omega
  have hst_bits : ∀ (n : Nat) (j : Fin 4),
      (statePair n).1.testBit j.val = xRow ((j.val : Int) - (n : Int)) ∧
      (statePair n).2.testBit j.val = yRow ((j.val : Int) - (n : Int)) := by
    intro n; induction n with
    | zero =>
      intro ⟨jv, hlt⟩
      change (((z0 * 2) % 16).testBit jv = xRow ((jv : Int) - 0)) ∧
             ((((z0 * 2) % 16) + 1).testBit jv = yRow ((jv : Int) - 0))
      rw [Int.sub_zero]
      cases jv with
      | zero =>
        simp only [Nat.testBit_zero, Int.ofNat_zero, xRow, yRow, w120XRow, w120YRow]
        have h1 : (z0 * 2) % 16 % 2 = 0 := by omega
        have h2 : ((z0 * 2) % 16 + 1) % 2 = 1 := by omega
        simp [h1, h2]
      | succ j' =>
        have h1 : ((z0 * 2) % 16).testBit (j' + 1) = z0.testBit j' := by
          rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow,
              Nat.testBit_succ, show (z0 * 2) / 2 = z0 by omega]
          simp [show j' + 1 < 4 by omega]
        have h2 : (((z0 * 2) % 16) + 1).testBit (j' + 1) = z0.testBit j' := by
          rw [Nat.testBit_succ, show ((z0 * 2) % 16 + 1) / 2 = ((z0 * 2) % 16) / 2 by omega,
              ← Nat.testBit_succ, h1]
        have hlt5 : j' + 1 < 5 := by omega
        have hx' : xRow ((j' + 1 : Nat) : Int) = z0.testBit j' := by
          dsimp only [xRow, w120XRow]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          congr 1; omega
        have hy' : yRow ((j' + 1 : Nat) : Int) = z0.testBit j' := by
          dsimp only [yRow, w120YRow]
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          congr 1; omega
        rw [h1, h2, hx', hy']; exact ⟨rfl, rfl⟩
    | succ n ih =>
      intro ⟨jv, hlt⟩
      have hst_n := hinv n
      have hnext_def : ∀ (xk yk : Bool),
          (statePair (n + 1) = (((statePair n).1 * 2) % 16 + xk.toNat,
                                ((statePair n).2 * 2) % 16 + yk.toNat)) →
          ((statePair (n + 1)).1.testBit jv = xRow ((jv : Int) - ((n + 1 : Nat) : Int)) ∧
           (statePair (n + 1)).2.testBit jv = yRow ((jv : Int) - ((n + 1 : Nat) : Int))) := by
        intro xk yk hsp
        cases jv with
        | zero =>
          have hi_eq : ((0 : Nat) : Int) - ((n + 1 : Nat) : Int) = -((n + 1 : Nat) : Int) := by omega
          rw [hi_eq]; dsimp only [xRow, yRow, w120XRow, w120YRow]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
              ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          have ht : (- -((n + 1 : Nat) : Int)).toNat = n + 1 := by omega
          rw [ht]; exact ⟨rfl, rfl⟩
        | succ j' =>
          have ⟨ix, iy⟩ := ih ⟨j', by omega⟩
          have hbit_shift : ∀ (a : Nat) (b : Bool),
              (((a * 2) % 16) + b.toNat).testBit (j' + 1) = a.testBit j' := by
            intro a b
            rw [Nat.testBit_succ,
                show ((a * 2) % 16 + b.toNat) / 2 = ((a * 2) % 16) / 2 by cases b <;> simp <;> omega,
                ← Nat.testBit_succ,
                show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow,
                Nat.testBit_succ, show (a * 2) / 2 = a by omega]
            simp [show j' + 1 < 4 by omega]
          rw [hsp, hbit_shift, hbit_shift, ix, iy,
              show ((j' + 1 : Nat) : Int) - ((n + 1 : Nat) : Int) = (j' : Int) - (n : Int) by omega]
          exact ⟨rfl, rfl⟩
      have hsp_def : statePair (n + 1) =
          if (statePair n).1 = (statePair n).2
          then (((statePair n).1 * 2) % 16, ((statePair n).2 * 2) % 16)
          else if h : ∃ xk yk : Bool,
              xor (xk && bit16 pMask (statePair n).1) (yk && bit16 pMask (statePair n).2) =
                xor (Qfn (statePair n).1) (Qfn (statePair n).2) ∧
              inW120 wLo wHi (((statePair n).1 * 2) % 16 + xk.toNat)
                             (((statePair n).2 * 2) % 16 + yk.toNat) = true
          then (((statePair n).1 * 2) % 16 + (Classical.choose h).toNat,
                ((statePair n).2 * 2) % 16 + (Classical.choose (Classical.choose_spec h)).toNat)
          else (((statePair n).1 * 2) % 16, ((statePair n).2 * 2) % 16) := rfl
      by_cases heq : (statePair n).1 = (statePair n).2
      · exact hnext_def false false (by rw [hsp_def]; simp [heq])
      · have hex := hstep (statePair n).1 (statePair n).2 hst_n.1 hst_n.2.1 heq hst_n.2.2
          (xor (Qfn (statePair n).1) (Qfn (statePair n).2))
        exact hnext_def (Classical.choose hex) (Classical.choose (Classical.choose_spec hex))
          (by rw [hsp_def, ite_eq_right heq, dite_eq_left hex])
  have hobs : PiB 1 Psi xRow = PiB 1 Psi yRow := by
    funext i
    by_cases hpos : 1 ≤ i
    · unfold PiB; congr 1; funext j
      let idx := ((1 : Nat) : Int) * i + (j.val : Int)
      have h1 : 1 ≤ idx := by dsimp only [idx]; omega
      change xRow idx = yRow idx
      dsimp only [xRow, yRow, w120XRow, w120YRow]
      by_cases h5 : 5 ≤ idx
      · rw [ite_eq_left h5, ite_eq_left h5]
      · rw [ite_eq_right h5, ite_eq_right h5, ite_eq_left h1, ite_eq_left h1]
    · by_cases hi0 : i = 0
      · subst hi0; unfold PiB
        have hx0 : (fun j : Fin 5 => xRow (((1 : Nat) : Int) * 0 + (j.val : Int))) =
            (fun j : Fin 5 => if j.val = 0 then false else z0.testBit (j.val - 1)) := by
          funext j; dsimp only [xRow, w120XRow]
          rw [show ((1 : Nat) : Int) * 0 + (j.val : Int) = (j.val : Int) by omega]
          cases jv : j.val with
          | zero => simp
          | succ j' =>
            have hj5 : j' + 1 < 5 := by have := j.isLt; omega
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            congr 1; omega
        have hy0 : (fun j : Fin 5 => yRow (((1 : Nat) : Int) * 0 + (j.val : Int))) =
            (fun j : Fin 5 => if j.val = 0 then true else z0.testBit (j.val - 1)) := by
          funext j; dsimp only [yRow, w120YRow]
          rw [show ((1 : Nat) : Int) * 0 + (j.val : Int) = (j.val : Int) by omega]
          cases jv : j.val with
          | zero => simp
          | succ j' =>
            have hj5 : j' + 1 < 5 := by have := j.isLt; omega
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            congr 1; omega
        rw [hx0, hy0, hPsi_split false z0 hz0, hPsi_split true z0 hz0, hPz0]
        simp
      · let n := (-i - 1).toNat
        have hi_eq : i = -((n + 1 : Nat) : Int) := by omega
        have hst_n := hinv n
        have hbits_x : (fun j : Fin 5 => xRow (((1 : Nat) : Int) * i + (j.val : Int))) =
            (fun j : Fin 5 => if j.val = 0 then xRow i else (statePair n).1.testBit (j.val - 1)) := by
          funext j; cases jv : j.val with
          | zero => simp
          | succ j' =>
            have hj4 : j' < 4 := by have := j.isLt; omega
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [(hst_bits n ⟨j', hj4⟩).1]; congr 1
            rw [hi_eq, Int.natCast_one, Int.one_mul]; dsimp only; omega
        have hbits_y : (fun j : Fin 5 => yRow (((1 : Nat) : Int) * i + (j.val : Int))) =
            (fun j : Fin 5 => if j.val = 0 then yRow i else (statePair n).2.testBit (j.val - 1)) := by
          funext j; cases jv : j.val with
          | zero => simp
          | succ j' =>
            have hj4 : j' < 4 := by have := j.isLt; omega
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [(hst_bits n ⟨j', hj4⟩).2]; congr 1
            rw [hi_eq, Int.natCast_one, Int.one_mul]; dsimp only; omega
        unfold PiB
        rw [hbits_x, hbits_y, hPsi_split (xRow i) _ hst_n.1, hPsi_split (yRow i) _ hst_n.2.1]
        have hxi_bit : xRow i = (statePair (n + 1)).1.testBit 0 := by
          dsimp only [xRow, w120XRow]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hi0]
          have ht : (-i).toNat = n + 1 := by omega
          rw [ht]
        have hyi_bit : yRow i = (statePair (n + 1)).2.testBit 0 := by
          dsimp only [yRow, w120YRow]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hi0]
          have ht : (-i).toNat = n + 1 := by omega
          rw [ht]
        rw [hxi_bit, hyi_bit]
        have hbit0 : ∀ (a : Nat) (b : Bool), (((a * 2) % 16) + b.toNat).testBit 0 = b := by
          intro a b; rw [Nat.testBit_zero]; cases b <;> simp <;> omega
        have hsp_def : statePair (n + 1) =
            if (statePair n).1 = (statePair n).2
            then (((statePair n).1 * 2) % 16, ((statePair n).2 * 2) % 16)
            else if h : ∃ xk yk : Bool,
                xor (xk && bit16 pMask (statePair n).1) (yk && bit16 pMask (statePair n).2) =
                  xor (Qfn (statePair n).1) (Qfn (statePair n).2) ∧
                inW120 wLo wHi (((statePair n).1 * 2) % 16 + xk.toNat)
                               (((statePair n).2 * 2) % 16 + yk.toNat) = true
            then (((statePair n).1 * 2) % 16 + (Classical.choose h).toNat,
                  ((statePair n).2 * 2) % 16 + (Classical.choose (Classical.choose_spec h)).toNat)
            else (((statePair n).1 * 2) % 16, ((statePair n).2 * 2) % 16) := rfl
        by_cases heq : (statePair n).1 = (statePair n).2
        · have hsp : statePair (n + 1) = (((statePair n).1 * 2) % 16, ((statePair n).2 * 2) % 16) := by
            rw [hsp_def]; rw [ite_eq_left heq]
          rw [hsp, show ((statePair n).1 * 2) % 16 = ((statePair n).1 * 2) % 16 + (false : Bool).toNat by simp,
              show ((statePair n).2 * 2) % 16 = ((statePair n).2 * 2) % 16 + (false : Bool).toNat by simp,
              hbit0, hbit0, heq]
        · have hex := hstep (statePair n).1 (statePair n).2 hst_n.1 hst_n.2.1 heq hst_n.2.2
            (xor (Qfn (statePair n).1) (Qfn (statePair n).2))
          let xk := Classical.choose hex
          let yk := Classical.choose (Classical.choose_spec hex)
          have hcond := (Classical.choose_spec (Classical.choose_spec hex)).1
          have hsp : statePair (n + 1) = (((statePair n).1 * 2) % 16 + xk.toNat,
                                          ((statePair n).2 * 2) % 16 + yk.toNat) := by
            rw [hsp_def]; rw [ite_eq_right heq, dite_eq_left hex]
          rw [hsp, hbit0, hbit0]
          have hbool : ∀ (q1 q2 p1 p2 : Bool), xor p1 p2 = xor q1 q2 → xor q1 p1 = xor q2 p2 := by
            intro q1 q2 p1 p2 h; cases q1 <;> cases q2 <;> cases p1 <;> cases p2 <;> first | rfl | cases h
          exact hbool _ _ _ _ hcond
  have hxy_eq := hLC xRow yRow hobs ⟨1, fun i hi => by dsimp only [xRow, yRow, w120XRow, w120YRow]; simp [hi]⟩
  have h0 := congrFun hxy_eq 0
  simp [xRow, yRow, w120XRow, w120YRow] at h0

private theorem verifyW120_not_leftClosing {pMask z0 wLo wHi : Nat}
    (Psi : (Fin 5 → Bool) → Bool)
    (hp_bit : ∀ z, z < 16 → bit16 pMask z =
      xor ((packRule 5 Psi).testBit (2 * z)) ((packRule 5 Psi).testBit (1 + 2 * z)))
    (hV : verifyW120 pMask z0 wLo wHi = true)
    (hLC : ∀ x y : Int → Bool, PiB 1 Psi x = PiB 1 Psi y →
      (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y) : False := by
  have hPsi_split : ∀ (x0 : Bool) (z : Nat), z < 16 →
      Psi (fun j => if j.val = 0 then x0 else z.testBit (j.val - 1)) =
      xor ((packRule 5 Psi).testBit (2 * z)) (x0 && bit16 pMask z) := by
    intro x0 z hz
    have heval := testBit_packRule_of_lt Psi (x0.toNat + 2 * z) (by cases x0 <;> simp <;> omega)
    have harg : (fun j : Fin 5 => (x0.toNat + 2 * z).testBit j.val) =
        (fun j : Fin 5 => if j.val = 0 then x0 else z.testBit (j.val - 1)) := by
      funext j; cases jv : j.val with
      | zero => rw [Nat.testBit_zero]; cases x0 <;> simp
      | succ j' =>
        rw [Nat.testBit_succ, show (x0.toNat + 2 * z) / 2 = z by cases x0 <;> simp <;> omega]
        simp
    rw [harg] at heval; rw [← heval]
    have hp := hp_bit z hz
    cases x0
    · simp
    · simp only [Bool.toNat_true, Bool.true_and, hp]
      cases (packRule 5 Psi).testBit (2 * z) <;>
        cases (packRule 5 Psi).testBit (1 + 2 * z) <;> rfl
  exact w120_contradiction Psi (fun z => (packRule 5 Psi).testBit (2 * z)) hPsi_split hV hLC

/-! ### Stage-1 shift-register balance, dynamic diamond, and witness-tree soundness -/

private def matchObsBits (tt u v : Nat) : Nat → Bool
  | 0 => true
  | j + 1 => bEq (tt.testBit ((u / 2 ^ j) % 32)) (v.testBit j) && matchObsBits tt u v j

private theorem matchObs_eq_bits (m tt u v : Nat) :
    matchObs m 31 tt u v = matchObsBits tt u v m := by
  induction m generalizing u v with
  | zero => rfl
  | succ m ih =>
    unfold matchObs
    have hland : Nat.land u 31 = u % 32 := by
      change u &&& (2 ^ 5 - 1) = u % 2 ^ 5; exact Nat.and_two_pow_sub_one_eq_mod u 5
    have hsh : ∀ a, Nat.shiftRight a 1 = a / 2 := fun a => by
      change a >>> 1 = a / 2 ^ 1; rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hstep : ∀ (k a b : Nat),
        matchObsBits tt a b (k + 1) =
        (bEq (tt.testBit (a % 32)) (b.testBit 0) && matchObsBits tt (a / 2) (b / 2) k) := by
      intro k; induction k with
      | zero => intro a b; simp [matchObsBits, Nat.pow_zero, Nat.div_one]
      | succ k ihk =>
        intro a b
        rw [matchObsBits, ihk a b, Nat.testBit_succ,
            show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm],
            ← Nat.div_div_eq_div_mul, matchObsBits]
        cases bEq (tt.testBit (a / 2 / 2 ^ k % 32)) ((b / 2).testBit k) <;>
          cases bEq (tt.testBit (a % 32)) (b.testBit 0) <;>
          cases matchObsBits tt (a / 2) (b / 2) k <;> rfl
    rw [hland, hsh, hsh, ih (u / 2) (v / 2), hstep m u v]
    rfl

/-! ### Byte-level SWAR helpers, 16,384-bit SIMD planes, and inline survivor soundness -/

private theorem lt_pow_of_forall_testBit {k x : Nat}
    (hx : ∀ i, k ≤ i → x.testBit i = false) : x < 2 ^ k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [hx i (Nat.zero_le _), zero_testBit_false]
    rw [hx0]; decide
  | succ k ih =>
    have hd : x / 2 < 2 ^ k := ih fun i hi => by
      rw [← Nat.testBit_succ]; exact hx (i + 1) (by omega)
    rw [Nat.pow_succ, Nat.mul_comm]; omega

private theorem testBit_and_pow_sub_one (x n i : Nat) :
    (x &&& (2 ^ n - 1)).testBit i = (decide (i < n) && x.testBit i) := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_comm]

private theorem and_pow_sub_one_lt (x n : Nat) : x &&& (2 ^ n - 1) < 2 ^ n := by
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt x (Nat.pow_pos (by decide))

private theorem checkRefWit_refutes_exact {k : Nat} {d : Int} (hk : 1 ≤ k)
    (Psi : (Fin 5 → Bool) → Bool) (hMS : MinimalSpan (by omega : 1 ≤ 5) Psi)
    (w : RefWit) (hw : checkRefWit (packRule 5 Psi) w = true) :
    ¬ Exact 1 5 k d (fun l => Psi (fun j => l.getD j.val false)) := by
  cases w with
  | diam m l r u1 u2 =>
    exact checkDiamond_refutes_exact hk Psi hMS l r u1 u2 (checkDiamond_of_fast hw)
  | orbit L x y pre per =>
    have ⟨hL, horb⟩ := checkOrbit_of_fast hw
    exact checkOrbit_refutes_exact hL hk Psi x y pre per horb

private theorem stretchByte_all :
    (List.range 256).all (fun b =>
      decide (stretchByte b < 65536) &&
      (List.range 16).all (fun i => (stretchByte b).testBit i == b.testBit (i / 2))) = true := by
  decide +kernel

private theorem stretchByte_lt_65536 {b : Nat} (hb : b < 256) : stretchByte b < 65536 := by
  have h := List.all_eq_true.mp stretchByte_all b (List.mem_range.mpr hb)
  rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

private theorem stretchByte_testBit {b i : Nat} (hb : b < 256) (hi : i < 16) :
    (stretchByte b).testBit i = b.testBit (i / 2) := by
  have h := List.all_eq_true.mp stretchByte_all b (List.mem_range.mpr hb)
  rw [Bool.and_eq_true] at h
  exact beq_iff_eq.mp (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi))

private theorem stretch32_lt (x : Nat) : stretch32 x < 2 ^ 64 := by
  have h0 : stretchByte (x &&& 0xff) < 2 ^ 16 :=
    stretchByte_lt_65536 (and_pow_sub_one_lt x 8)
  have h1 : stretchByte ((x >>> 8) &&& 0xff) < 2 ^ 16 :=
    stretchByte_lt_65536 (and_pow_sub_one_lt (x >>> 8) 8)
  have h2 : stretchByte ((x >>> 16) &&& 0xff) < 2 ^ 16 :=
    stretchByte_lt_65536 (and_pow_sub_one_lt (x >>> 16) 8)
  have h3 : stretchByte ((x >>> 24) &&& 0xff) < 2 ^ 16 :=
    stretchByte_lt_65536 (and_pow_sub_one_lt (x >>> 24) 8)
  apply lt_pow_of_forall_testBit; intro i hi
  unfold stretch32
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hf : ∀ (a k : Nat), a < 2 ^ 16 → k + 16 ≤ i → a.testBit (i - k) = false :=
    fun a k ha hk => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [show (stretchByte (x &&& 0xff)).testBit i = false by simpa using hf _ 0 h0 (by omega),
      hf _ 16 h1 (by omega), hf _ 32 h2 (by omega), hf _ 48 h3 (by omega)]
  simp

private theorem stretch32_testBit {x i : Nat} (hi : i < 64) :
    (stretch32 x).testBit i = x.testBit (i / 2) := by
  have h0 : stretchByte (x &&& 0xff) < 2 ^ 16 :=
    stretchByte_lt_65536 (and_pow_sub_one_lt x 8)
  have h1 : stretchByte ((x >>> 8) &&& 0xff) < 2 ^ 16 :=
    stretchByte_lt_65536 (and_pow_sub_one_lt (x >>> 8) 8)
  have h2 : stretchByte ((x >>> 16) &&& 0xff) < 2 ^ 16 :=
    stretchByte_lt_65536 (and_pow_sub_one_lt (x >>> 16) 8)
  have h3 : stretchByte ((x >>> 24) &&& 0xff) < 2 ^ 16 :=
    stretchByte_lt_65536 (and_pow_sub_one_lt (x >>> 24) 8)
  have hlane : ∀ k, 16 * k ≤ i → i < 16 * k + 16 →
      (stretchByte ((x >>> (8 * k)) &&& 0xff)).testBit (i - 16 * k) = x.testBit (i / 2) := by
    intro k hlo hhi
    rw [stretchByte_testBit (and_pow_sub_one_lt (x >>> (8 * k)) 8) (by omega),
        testBit_and_pow_sub_one,
        show decide ((i - 16 * k) / 2 < 8) = true by simp; omega, Bool.true_and,
        Nat.testBit_shiftRight]; congr 1; omega
  have hge_f : ∀ (a k : Nat), a < 2 ^ 16 → k + 16 ≤ i → a.testBit (i - k) = false :=
    fun a k ha hk => Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by decide) (by omega)))
  unfold stretch32
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases c0 : i < 16
  · have e0 : (stretchByte (x &&& 0xff)).testBit i = x.testBit (i / 2) := by
      have := hlane 0 (by omega) (by omega); simpa using this
    rw [e0, show decide (16 ≤ i) = false by simp; omega,
        show decide (32 ≤ i) = false by simp; omega,
        show decide (48 ≤ i) = false by simp; omega]
    simp only [Bool.false_and, Bool.or_false]
  · by_cases c1 : i < 32
    · have e1 : (stretchByte ((x >>> 8) &&& 0xff)).testBit (i - 16) = x.testBit (i / 2) :=
        hlane 1 (by omega) (by omega)
      rw [show (stretchByte (x &&& 0xff)).testBit i = false by simpa using hge_f _ 0 h0 (by omega),
          show decide (16 ≤ i) = true by simp; omega, Bool.true_and, e1,
          show decide (32 ≤ i) = false by simp; omega,
          show decide (48 ≤ i) = false by simp; omega]
      simp
    · by_cases c2 : i < 48
      · have e2 : (stretchByte ((x >>> 16) &&& 0xff)).testBit (i - 32) = x.testBit (i / 2) :=
          hlane 2 (by omega) (by omega)
        rw [show (stretchByte (x &&& 0xff)).testBit i = false by simpa using hge_f _ 0 h0 (by omega),
            hge_f _ 16 h1 (by omega),
            show decide (32 ≤ i) = true by simp; omega, Bool.true_and, e2,
            show decide (48 ≤ i) = false by simp; omega]
        simp
      · have e3 : (stretchByte ((x >>> 24) &&& 0xff)).testBit (i - 48) = x.testBit (i / 2) :=
          hlane 3 (by omega) (by omega)
        rw [show (stretchByte (x &&& 0xff)).testBit i = false by simpa using hge_f _ 0 h0 (by omega),
            hge_f _ 16 h1 (by omega), hge_f _ 32 h2 (by omega),
            show decide (48 ≤ i) = true by simp; omega, Bool.true_and, e3]
        simp

private theorem stretchEvByte_all :
    (List.range 256).all (fun b =>
      decide (stretchEvByte b < 65536) &&
      (List.range 16).all (fun i =>
        (stretchEvByte b).testBit i == (if i % 2 == 0 then b.testBit (i / 2) else false))) = true := by
  decide +kernel

private theorem stretchEvByte_lt_65536 {b : Nat} (hb : b < 256) : stretchEvByte b < 65536 := by
  have h := List.all_eq_true.mp stretchEvByte_all b (List.mem_range.mpr hb)
  rw [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1

private theorem stretchEvByte_testBit {b i : Nat} (hb : b < 256) (hi : i < 16) :
    (stretchEvByte b).testBit i = if i % 2 = 0 then b.testBit (i / 2) else false := by
  have h := List.all_eq_true.mp stretchEvByte_all b (List.mem_range.mpr hb)
  rw [Bool.and_eq_true] at h
  have e := beq_iff_eq.mp (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi))
  by_cases hm : i % 2 = 0 <;> simp [hm, beq_false_of_ne] at e ⊢ <;> exact e

private theorem stretchEv16_lt (x : Nat) : stretchEv16 x < 2 ^ 32 := by
  have h0 : stretchEvByte (x &&& 0xff) < 2 ^ 16 :=
    stretchEvByte_lt_65536 (and_pow_sub_one_lt x 8)
  have h1 : stretchEvByte ((x >>> 8) &&& 0xff) < 2 ^ 16 :=
    stretchEvByte_lt_65536 (and_pow_sub_one_lt (x >>> 8) 8)
  apply lt_pow_of_forall_testBit; intro i hi
  unfold stretchEv16
  rw [Nat.testBit_or, Nat.testBit_shiftLeft,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp

private theorem stretchEv16_testBit {x i : Nat} (hi : i < 32) :
    (stretchEv16 x).testBit i = if i % 2 = 0 then x.testBit (i / 2) else false := by
  have h0 : stretchEvByte (x &&& 0xff) < 2 ^ 16 :=
    stretchEvByte_lt_65536 (and_pow_sub_one_lt x 8)
  unfold stretchEv16
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases c0 : i < 16
  · rw [show decide (16 ≤ i) = false by simp; omega, Bool.false_and, Bool.or_false]
    rw [stretchEvByte_testBit (and_pow_sub_one_lt x 8) c0]
    by_cases hm : i % 2 = 0
    · simp only [hm, ↓reduceIte]
      rw [testBit_and_pow_sub_one,
          show decide (i / 2 < 8) = true by simp; omega, Bool.true_and]
    · simp only [hm, ↓reduceIte]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.false_or, show decide (16 ≤ i) = true by simp; omega, Bool.true_and,
        stretchEvByte_testBit (and_pow_sub_one_lt _ 8) (by omega)]
    by_cases hm : i % 2 = 0
    · simp only [hm, show (i - 16) % 2 = 0 by omega, ↓reduceIte]
      rw [testBit_and_pow_sub_one,
          show decide ((i - 16) / 2 < 8) = true by simp; omega, Bool.true_and,
          Nat.testBit_shiftRight]; congr 1; omega
    · simp only [hm, show ¬ ((i - 16) % 2 = 0) by omega, ↓reduceIte]

private theorem popByte_all :
    (List.range 256).all (fun b => popByte b == cntRange (fun u => b.testBit u) 8) = true := by
  decide +kernel

private theorem popByte_eq {b : Nat} (hb : b < 256) :
    popByte b = cntRange (fun u => b.testBit u) 8 :=
  beq_iff_eq.mp (List.all_eq_true.mp popByte_all b (List.mem_range.mpr hb))

private theorem pop32_eq (w : Nat) : pop32 w = cntRange (fun u => w.testBit u) 32 := by
  have hp : ∀ k, popByte ((w >>> (8 * k)) &&& 0xff) = cntRange (fun u => w.testBit (8 * k + u)) 8 := by
    intro k
    rw [show (0xff : Nat) = 2 ^ 8 - 1 by decide, popByte_eq (and_pow_sub_one_lt _ 8)]
    apply cntRange_congr; intro u hu
    rw [testBit_and_pow_sub_one, decide_eq_true hu, Bool.true_and, Nat.testBit_shiftRight]
  unfold pop32
  rw [show w &&& 0xff = (w >>> 0) &&& 0xff by simp, hp 0, hp 1, hp 2, hp 3]
  have h1 := cntRange_add (fun u => w.testBit u) 8 8
  have h2 := cntRange_add (fun u => w.testBit u) 16 8
  have h3 := cntRange_add (fun u => w.testBit u) 24 8
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one,
             show (8 * 2 : Nat) = 16 by decide, show (8 * 3 : Nat) = 24 by decide]
  rw [show (32 : Nat) = 24 + 8 by decide, h3, show (24 : Nat) = 16 + 8 by decide, h2,
      show (16 : Nat) = 8 + 8 by decide, h1]

private theorem pop128_eq (w : Nat) : pop128 w = cntRange (fun u => w.testBit u) 128 := by
  have hp : ∀ k, pop32 ((w >>> (32 * k)) &&& 0xffffffff) = cntRange (fun u => w.testBit (32 * k + u)) 32 := by
    intro k; rw [pop32_eq]
    apply cntRange_congr; intro u hu
    rw [show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide, testBit_and_pow_sub_one,
        decide_eq_true hu, Bool.true_and, Nat.testBit_shiftRight]
  unfold pop128
  rw [show w &&& 0xffffffff = (w >>> 0) &&& 0xffffffff by simp, hp 0, hp 1, hp 2, hp 3]
  have h1 := cntRange_add (fun u => w.testBit u) 32 32
  have h2 := cntRange_add (fun u => w.testBit u) 64 32
  have h3 := cntRange_add (fun u => w.testBit u) 96 32
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one,
             show (32 * 2 : Nat) = 64 by decide, show (32 * 3 : Nat) = 96 by decide]
  rw [show (128 : Nat) = 96 + 32 by decide, h3, show (96 : Nat) = 64 + 32 by decide, h2,
      show (64 : Nat) = 32 + 32 by decide, h1]

private theorem pop256_eq (w : Nat) : pop256 w = cntRange (fun u => w.testBit u) 256 := by
  have hp : ∀ k, pop128 ((w >>> (128 * k)) &&& 0xffffffffffffffffffffffffffffffff) =
      cntRange (fun u => w.testBit (128 * k + u)) 128 := by
    intro k; rw [pop128_eq]
    apply cntRange_congr; intro u hu
    rw [show (0xffffffffffffffffffffffffffffffff : Nat) = 2 ^ 128 - 1 by decide,
        testBit_and_pow_sub_one, decide_eq_true hu, Bool.true_and, Nat.testBit_shiftRight]
  unfold pop256
  rw [show w &&& 0xffffffffffffffffffffffffffffffff =
        (w >>> 0) &&& 0xffffffffffffffffffffffffffffffff by simp, hp 0, hp 1]
  have h1 := cntRange_add (fun u => w.testBit u) 128 128
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
  rw [show (256 : Nat) = 128 + 128 by decide, h1]

private theorem par8_all :
    (List.range 256).all (fun b =>
      par8 b == xor (b.testBit 0) (xor (b.testBit 1) (xor (b.testBit 2) (xor (b.testBit 3)
        (xor (b.testBit 4) (xor (b.testBit 5) (xor (b.testBit 6) (b.testBit 7)))))))) = true := by
  decide +kernel

private theorem par14_eq_xor (idx : Nat) :
    par14 idx =
      xor (idx.testBit 0) (xor (idx.testBit 1) (xor (idx.testBit 2) (xor (idx.testBit 3)
      (xor (idx.testBit 4) (xor (idx.testBit 5) (xor (idx.testBit 6) (xor (idx.testBit 7)
      (xor (idx.testBit 8) (xor (idx.testBit 9) (xor (idx.testBit 10) (xor (idx.testBit 11)
      (xor (idx.testBit 12) (idx.testBit 13))))))))))))) := by
  have hb0 := beq_iff_eq.mp (List.all_eq_true.mp par8_all (idx &&& 0xff)
    (List.mem_range.mpr (and_pow_sub_one_lt idx 8)))
  have hb1 := beq_iff_eq.mp (List.all_eq_true.mp par8_all ((idx >>> 8) &&& 0x3f)
    (List.mem_range.mpr (Nat.lt_of_lt_of_le (and_pow_sub_one_lt _ 6) (by decide))))
  have h0 : ∀ j, j < 8 → (idx &&& 0xff).testBit j = idx.testBit j := fun j hj => by
    rw [show (0xff : Nat) = 2 ^ 8 - 1 by decide, testBit_and_pow_sub_one, decide_eq_true hj, Bool.true_and]
  have h1 : ∀ j, j < 6 → ((idx >>> 8) &&& 0x3f).testBit j = idx.testBit (8 + j) := fun j hj => by
    rw [show (0x3f : Nat) = 2 ^ 6 - 1 by decide, testBit_and_pow_sub_one, decide_eq_true hj, Bool.true_and,
        Nat.testBit_shiftRight]
  have h1f : ∀ j, 6 ≤ j → ((idx >>> 8) &&& 0x3f).testBit j = false := fun j hj =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (and_pow_sub_one_lt _ 6)
      (Nat.pow_le_pow_right (by decide) hj))
  unfold par14
  rw [hb0, hb1,
      h0 0 (by omega), h0 1 (by omega), h0 2 (by omega), h0 3 (by omega),
      h0 4 (by omega), h0 5 (by omega), h0 6 (by omega), h0 7 (by omega),
      h1 0 (by omega), h1 1 (by omega), h1 2 (by omega), h1 3 (by omega),
      h1 4 (by omega), h1 5 (by omega), h1f 6 (by omega), h1f 7 (by omega)]
  simp only [Bool.xor_false, Bool.xor_assoc]

private theorem stretch32_testBit_high {a u k : Nat} (hk : k + 64 ≤ u) :
    (stretch32 a).testBit (u - k) = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (stretch32_lt a)
    (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem stretch32_testBit_shr {x k i : Nat} (hi : i < 64) :
    (stretch32 (x >>> k)).testBit i = x.testBit (k + i / 2) := by
  rw [stretch32_testBit hi, Nat.testBit_shiftRight]

private theorem badB4SWAR_sound {tt v : Nat} (htt : tt < 2 ^ 32) (_hv : v < 16)
    (h : badB4SWAR tt v = true) :
    countPre 4 31 tt v 256 ≠ 16 := by
  unfold badB4SWAR at h; dsimp only at h
  rw [pop256_eq] at h
  have hs0 : ∀ u, u < 256 →
      let s0a := tt ||| (tt <<< 32)
      let s0b := s0a ||| (s0a <<< 64)
      (s0b ||| (s0b <<< 128)).testBit u = tt.testBit (u % 32) := by
    intro u hu
    have hrep : ∀ (k x j : Nat), x < 2 ^ k → j < 2 * k →
        (x ||| (x <<< k)).testBit j = x.testBit (j % k) := by
      intro k x j hx hj
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hjk : j < k
      · rw [show decide (k ≤ j) = false by simp; omega, Bool.false_and, Bool.or_false,
            Nat.mod_eq_of_lt hjk]
      · have hsub : j - k < k := by omega
        have hsum : j = (j - k) + k := by omega
        have hmod : j % k = j - k := by
          calc j % k = ((j - k) + k) % k := congrArg (· % k) hsum
            _ = (j - k) % k := Nat.add_mod_right _ _
            _ = j - k := Nat.mod_eq_of_lt hsub
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))),
            Bool.false_or, show decide (k ≤ j) = true by simp; omega, Bool.true_and, hmod]
    have hlt64 : tt ||| (tt <<< 32) < 2 ^ 64 := lt_pow_of_forall_testBit fun i hi => by
      rw [Nat.testBit_or, Nat.testBit_shiftLeft,
          show tt.testBit i = false from Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le htt (Nat.pow_le_pow_right (by decide) (by omega))),
          show decide (32 ≤ i) = true by simp; omega, Bool.true_and,
          show tt.testBit (i - 32) = false from Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le htt (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl
    have hlt128 : (tt ||| (tt <<< 32)) ||| ((tt ||| (tt <<< 32)) <<< 64) < 2 ^ 128 :=
      lt_pow_of_forall_testBit fun i hi => by
        have h1 : 64 ≤ i := by omega
        have h2 : 64 ≤ i - 64 := by omega
        rw [Nat.testBit_or, Nat.testBit_shiftLeft,
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by decide) h1)),
            decide_eq_true h1, Bool.true_and,
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt64 (Nat.pow_le_pow_right (by decide) h2))]
        rfl
    dsimp only
    rw [hrep 128 _ u hlt128 hu,
        hrep 64 _ (u % 128) hlt64 (Nat.mod_lt u (by decide)),
        hrep 32 _ (u % 128 % 64) htt (Nat.mod_lt _ (by decide)),
        show u % 128 % 64 % 32 = u % 32 by omega]
  have hrep_pow : ∀ (k x j : Nat), x < 2 ^ k → j < 2 * k →
      (x ||| (x <<< k)).testBit j = x.testBit (j % k) := by
    intro k x j hx hj
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hjk : j < k
    · rw [show decide (k ≤ j) = false by simp; omega, Bool.false_and, Bool.or_false,
          Nat.mod_eq_of_lt hjk]
    · have hsub : j - k < k := by omega
      have hsum : j = (j - k) + k := by omega
      have hmod : j % k = j - k := by
        calc j % k = ((j - k) + k) % k := congrArg (· % k) hsum
          _ = (j - k) % k := Nat.add_mod_right _ _
          _ = j - k := Nat.mod_eq_of_lt hsub
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))),
          Bool.false_or, show decide (k ≤ j) = true by simp; omega, Bool.true_and, hmod]
  let t1 := stretch32 tt
  have ht1_lt : t1 < 2 ^ 64 := stretch32_lt tt
  have hs1 : ∀ u, u < 256 → ((t1 ||| (t1 <<< 64)) ||| ((t1 ||| (t1 <<< 64)) <<< 128)).testBit u =
      tt.testBit ((u / 2) % 32) := by
    intro u hu
    have hlt128_1 : t1 ||| (t1 <<< 64) < 2 ^ 128 := lt_pow_of_forall_testBit fun i hi => by
      have h1 : 64 ≤ i := by omega
      have h2 : 64 ≤ i - 64 := by omega
      rw [Nat.testBit_or, Nat.testBit_shiftLeft,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht1_lt (Nat.pow_le_pow_right (by decide) h1)),
          decide_eq_true h1, Bool.true_and,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ht1_lt (Nat.pow_le_pow_right (by decide) h2))]
      rfl
    rw [hrep_pow 128 _ u hlt128_1 hu,
        hrep_pow 64 _ (u % 128) ht1_lt (Nat.mod_lt u (by decide)),
        stretch32_testBit (Nat.mod_lt _ (by decide)),
        show u % 128 % 64 / 2 = (u / 2) % 32 by omega]
  let t2 := stretch32 (t1 &&& 0xffffffff) ||| (stretch32 (t1 >>> 32) <<< 64)
  have ht2_bit : ∀ j, j < 128 → t2.testBit j = t1.testBit (j / 2) := by
    intro j hj; dsimp only [t2]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h64 : j < 64
    · rw [show decide (64 ≤ j) = false by simp; omega, Bool.false_and, Bool.or_false,
          stretch32_testBit h64, show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide,
          testBit_and_pow_sub_one, show decide (j / 2 < 32) = true by simp; omega, Bool.true_and]
    · have hlo : stretch32 (t1 &&& 0xffffffff) < 2 ^ 64 := stretch32_lt _
      have hle : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
      have hj_eq : 32 + (j - 64) / 2 = j / 2 := by omega
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo hle),
          Bool.false_or, show decide (64 ≤ j) = true by simp; omega, Bool.true_and,
          stretch32_testBit_shr (x := t1) (k := 32) (i := j - 64) (by omega), hj_eq]
  have ht2_lt : t2 < 2 ^ 128 := lt_pow_of_forall_testBit fun i hi => by
    have h1 : 64 ≤ i := by omega
    have h2 : 64 ≤ i - 64 := by omega
    have ha := Nat.lt_of_lt_of_le (stretch32_lt (t1 &&& 0xffffffff)) (Nat.pow_le_pow_right (by decide) h1)
    have hb := Nat.lt_of_lt_of_le (stretch32_lt (t1 >>> 32)) (Nat.pow_le_pow_right (by decide) h2)
    dsimp only [t2]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_lt_two_pow ha, decide_eq_true h1,
        Bool.true_and, Nat.testBit_lt_two_pow hb]
    rfl
  have hs2 : ∀ u, u < 256 → (t2 ||| (t2 <<< 128)).testBit u = tt.testBit ((u / 4) % 32) := by
    intro u hu
    rw [hrep_pow 128 _ u ht2_lt hu, ht2_bit (u % 128) (Nat.mod_lt u (by decide)),
        stretch32_testBit (by omega), show u % 128 / 2 / 2 = (u / 4) % 32 by omega]
  let s3 := stretch32 (t2 &&& 0xffffffff) |||
            (stretch32 ((t2 >>> 32) &&& 0xffffffff) <<< 64) |||
            (stretch32 ((t2 >>> 64) &&& 0xffffffff) <<< 128) |||
            (stretch32 ((t2 >>> 96) &&& 0xffffffff) <<< 192)
  have hs3 : ∀ u, u < 256 → s3.testBit u = tt.testBit ((u / 8) % 32) := by
    intro u hu; dsimp only [s3]
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    have hlo : ∀ (a k : Nat), k + 64 ≤ u → (stretch32 a).testBit (u - k) = false :=
      fun _ _ hk => stretch32_testBit_high hk
    have ht2u : t2.testBit (u / 2) = tt.testBit ((u / 8) % 32) := by
      rw [ht2_bit (u / 2) (by omega), stretch32_testBit (by omega),
          show u / 2 / 2 / 2 = (u / 8) % 32 by omega]
    by_cases c0 : u < 64
    · rw [stretch32_testBit c0, show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide,
          testBit_and_pow_sub_one, show decide (u / 2 < 32) = true by simp; omega, Bool.true_and,
          show decide (64 ≤ u) = false by simp; omega, show decide (128 ≤ u) = false by simp; omega,
          show decide (192 ≤ u) = false by simp; omega]
      simp [ht2u]
    · by_cases c1 : u < 128
      · rw [show (stretch32 (t2 &&& 0xffffffff)).testBit u = false by simpa using hlo _ 0 (by omega),
            show decide (64 ≤ u) = true by simp; omega, Bool.true_and,
            stretch32_testBit (by omega), show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide,
            testBit_and_pow_sub_one, show decide ((u - 64) / 2 < 32) = true by simp; omega, Bool.true_and,
            Nat.testBit_shiftRight, show 32 + (u - 64) / 2 = u / 2 by omega,
            show decide (128 ≤ u) = false by simp; omega, show decide (192 ≤ u) = false by simp; omega]
        simp [ht2u]
      · by_cases c2 : u < 192
        · rw [show (stretch32 (t2 &&& 0xffffffff)).testBit u = false by simpa using hlo _ 0 (by omega),
              hlo _ 64 (by omega), show decide (128 ≤ u) = true by simp; omega, Bool.true_and,
              stretch32_testBit (by omega), show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide,
              testBit_and_pow_sub_one, show decide ((u - 128) / 2 < 32) = true by simp; omega, Bool.true_and,
              Nat.testBit_shiftRight, show 64 + (u - 128) / 2 = u / 2 by omega,
              show decide (192 ≤ u) = false by simp; omega]
          simp [ht2u]
        · rw [show (stretch32 (t2 &&& 0xffffffff)).testBit u = false by simpa using hlo _ 0 (by omega),
              hlo _ 64 (by omega), hlo _ 128 (by omega), show decide (192 ≤ u) = true by simp; omega, Bool.true_and,
              stretch32_testBit (by omega), show (0xffffffff : Nat) = 2 ^ 32 - 1 by decide,
              testBit_and_pow_sub_one, show decide ((u - 192) / 2 < 32) = true by simp; omega, Bool.true_and,
              Nat.testBit_shiftRight, show 96 + (u - 192) / 2 = u / 2 by omega]
          simp [ht2u]
  have hcnt_eq : cntRange (fun u =>
      let m256 := (1 <<< 256) - 1
      let s0a := tt ||| (tt <<< 32)
      let s0b := s0a ||| (s0a <<< 64)
      let s0 := s0b ||| (s0b <<< 128)
      let t1 := stretch32 tt
      let s1a := t1 ||| (t1 <<< 64)
      let s1 := s1a ||| (s1a <<< 128)
      let t2 := stretch32 (t1 &&& 0xffffffff) ||| (stretch32 (t1 >>> 32) <<< 64)
      let s2 := t2 ||| (t2 <<< 128)
      let s3 := stretch32 (t2 &&& 0xffffffff) |||
                (stretch32 ((t2 >>> 32) &&& 0xffffffff) <<< 64) |||
                (stretch32 ((t2 >>> 64) &&& 0xffffffff) <<< 128) |||
                (stretch32 ((t2 >>> 96) &&& 0xffffffff) <<< 192)
      let w0 := if (v &&& 1) == 1 then s0 else m256 ^^^ s0
      let w1 := if ((v >>> 1) &&& 1) == 1 then s1 else m256 ^^^ s1
      let w2 := if ((v >>> 2) &&& 1) == 1 then s2 else m256 ^^^ s2
      let w3 := if ((v >>> 3) &&& 1) == 1 then s3 else m256 ^^^ s3
      (w0 &&& w1 &&& w2 &&& w3 &&& m256).testBit u) 256 = countPre 4 31 tt v 256 := by
    rw [countPre_eq_cntRange]; apply cntRange_congr; intro u hu
    rw [matchObs_eq_bits]
    have hvb : ∀ j, (((v >>> j) &&& 1) == 1) = v.testBit j := fun j => by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
      change Nat.beq ((v / 2 ^ j) % 2) 1 = decide ((v / 2 ^ j) % 2 = 1)
      by_cases hj : (v / 2 ^ j) % 2 = 1 <;> simp [hj, nat_beq_eq_false_iff_ne]
    have hm256 : ((1 <<< 256) - 1).testBit u = true := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [hu]
    have hwbit : ∀ (s : Nat) (j : Nat),
        (if v.testBit j then s else ((1 <<< 256) - 1) ^^^ s).testBit u =
        bEq (s.testBit u) (v.testBit j) := fun s j => by
      cases v.testBit j <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.testBit_xor, hm256] <;>
        cases s.testBit u <;> rfl
    have hs0' := hs0 u hu; dsimp only at hs0'
    have hs1' := hs1 u hu; dsimp only [t1] at hs1'
    have hs2' := hs2 u hu; dsimp only [t1, t2] at hs2'
    have hs3' := hs3 u hu; dsimp only [t1, t2, s3] at hs3'
    dsimp only
    simp only [show v &&& 1 = (v >>> 0) &&& 1 by simp, hvb, Nat.testBit_and, hm256, Bool.and_true, hwbit,
               hs0', hs1', hs2', hs3']
    simp only [matchObsBits, Nat.pow_zero, Nat.div_one, Nat.pow_one,
               show (2 ^ 2 : Nat) = 4 by decide, show (2 ^ 3 : Nat) = 8 by decide, Bool.and_true]
    generalize bEq (tt.testBit (u % 32)) (v.testBit 0) = c0
    generalize bEq (tt.testBit ((u / 2) % 32)) (v.testBit 1) = c1
    generalize bEq (tt.testBit ((u / 4) % 32)) (v.testBit 2) = c2
    generalize bEq (tt.testBit ((u / 8) % 32)) (v.testBit 3) = c3
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> rfl
  rw [hcnt_eq] at h
  exact bne_iff_ne.mp h

set_option exponentiation.threshold 20000 in
private theorem all14_testBit {idx : Nat} (hidx : idx < 16384) : all14.testBit idx = true := by
  unfold all14; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hidx

private theorem dupPlane_spec (s w pat : Nat) (hw : 0 < w) (hpat : pat < 2 ^ w) :
    dupPlane s w pat < 2 ^ (w * 2 ^ s) ∧
    ∀ i, i < w * 2 ^ s → (dupPlane s w pat).testBit i = pat.testBit (i % w) := by
  induction s generalizing w pat with
  | zero =>
    refine ⟨by simpa [dupPlane] using hpat, fun i hi => ?_⟩
    simp only [dupPlane, Nat.pow_zero, Nat.mul_one] at hi ⊢
    rw [Nat.mod_eq_of_lt hi]
  | succ s ih =>
    have hpat' : pat ||| (pat <<< w) < 2 ^ (2 * w) := lt_pow_of_forall_testBit fun i hi => by
      rw [Nat.testBit_or, Nat.testBit_shiftLeft,
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp
    have ⟨hlt, hbit⟩ := ih (2 * w) (pat ||| (pat <<< w)) (by omega) hpat'
    have hmul : 2 * w * 2 ^ s = w * 2 ^ (s + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, ← Nat.mul_assoc, Nat.mul_comm w 2]
    refine ⟨by rwa [hmul] at hlt, fun i hi => ?_⟩
    unfold dupPlane; rw [hbit i (by rwa [hmul])]
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hltw : i % (2 * w) < w
    · have hmeq : i % (2 * w) = i % w := by
        calc i % (2 * w) = (i % (2 * w)) % w := (Nat.mod_eq_of_lt hltw).symm
          _ = i % w := Nat.mod_mod_of_dvd i ⟨2, by rw [Nat.mul_comm]⟩
      rw [show decide (w ≤ i % (2 * w)) = false by simp; omega, Bool.false_and, Bool.or_false, hmeq]
    · have hw_pos : 0 < w := hw
      have hsub : i % (2 * w) < 2 * w := Nat.mod_lt i (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by decide) (by omega))),
          Bool.false_or, show decide (w ≤ i % (2 * w)) = true by simp; omega, Bool.true_and]
      congr 1
      have hmod2 := Nat.div_add_mod i (2 * w)
      have hq : i = (i % (2 * w) - w) + w * (2 * (i / (2 * w)) + 1) := by
        rw [Nat.mul_add, Nat.mul_one, show w * (2 * (i / (2 * w))) = 2 * w * (i / (2 * w)) by
          rw [← Nat.mul_assoc, Nat.mul_comm w 2]]; omega
      have hmod_eq : ((i % (2 * w) - w) + w * (2 * (i / (2 * w)) + 1)) % w = i % (2 * w) - w := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [← hmod_eq, ← hq]

private theorem mkQPlane_testBit {b idx : Nat} (hb : b < 14) (hidx : idx < 16384) :
    (mkQPlane b).testBit idx = idx.testBit b := by
  unfold mkQPlane; dsimp only
  have hh : 1 <<< b = 2 ^ b := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hh]
  have hpat_lt : ((1 <<< 2 ^ b) - 1) <<< 2 ^ b < 2 ^ (2 * 2 ^ b) := by
    apply lt_pow_of_forall_testBit; intro i hi
    rw [Nat.testBit_shiftLeft, show 1 <<< 2 ^ b = 2 ^ 2 ^ b by rw [Nat.shiftLeft_eq, Nat.one_mul],
        Nat.testBit_two_pow_sub_one, show decide (i - 2 ^ b < 2 ^ b) = false by simp; omega, Bool.and_false]
  have hsz : 2 * 2 ^ b * 2 ^ (13 - b) = 16384 := by
    rw [show 2 * 2 ^ b = 2 ^ (b + 1) by rw [Nat.pow_succ, Nat.mul_comm], ← Nat.pow_add,
        show b + 1 + (13 - b) = 14 by omega]
  rw [(dupPlane_spec (13 - b) (2 * 2 ^ b) _ (by have := Nat.pow_pos (a := 2) (n := b) (by decide); omega) hpat_lt).2 idx (by rwa [hsz])]
  rw [Nat.testBit_shiftLeft, show 1 <<< 2 ^ b = 2 ^ 2 ^ b by rw [Nat.shiftLeft_eq, Nat.one_mul],
      Nat.testBit_two_pow_sub_one]
  have hpos : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have hlt2 : idx % (2 * 2 ^ b) < 2 * 2 ^ b := Nat.mod_lt idx (by omega)
  have hdiv : (idx / 2 ^ b) % 2 = if 2 ^ b ≤ idx % (2 * 2 ^ b) then 1 else 0 := by
    have hdm := Nat.div_add_mod idx (2 * 2 ^ b)
    have h1 := Nat.div_add_mod (idx / 2 ^ b) 2
    by_cases hge : 2 ^ b ≤ idx % (2 * 2 ^ b)
    · have : idx = 2 ^ b * (2 * (idx / (2 * 2 ^ b)) + 1) + (idx % (2 * 2 ^ b) - 2 ^ b) := by
        rw [Nat.mul_add, Nat.mul_one, show 2 ^ b * (2 * (idx / (2 * 2 ^ b))) = 2 * 2 ^ b * (idx / (2 * 2 ^ b)) by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ b) 2]]; omega
      have hrem0 : (idx % (2 * 2 ^ b) - 2 ^ b) / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      have hq : idx / 2 ^ b = 2 * (idx / (2 * 2 ^ b)) + 1 := by
        calc idx / 2 ^ b = (2 ^ b * (2 * (idx / (2 * 2 ^ b)) + 1) + (idx % (2 * 2 ^ b) - 2 ^ b)) / 2 ^ b :=
              congrArg (· / 2 ^ b) this
          _ = 2 * (idx / (2 * 2 ^ b)) + 1 + (idx % (2 * 2 ^ b) - 2 ^ b) / 2 ^ b := Nat.mul_add_div hpos _ _
          _ = 2 * (idx / (2 * 2 ^ b)) + 1 := by rw [hrem0, Nat.add_zero]
      rw [ite_eq_left hge, hq]; omega
    · have : idx = 2 ^ b * (2 * (idx / (2 * 2 ^ b))) + idx % (2 * 2 ^ b) := by
        rw [show 2 ^ b * (2 * (idx / (2 * 2 ^ b))) = 2 * 2 ^ b * (idx / (2 * 2 ^ b)) by
          rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ b) 2]]; omega
      have hrem0 : (idx % (2 * 2 ^ b)) / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      have hq : idx / 2 ^ b = 2 * (idx / (2 * 2 ^ b)) := by
        calc idx / 2 ^ b = (2 ^ b * (2 * (idx / (2 * 2 ^ b))) + idx % (2 * 2 ^ b)) / 2 ^ b :=
              congrArg (· / 2 ^ b) this
          _ = 2 * (idx / (2 * 2 ^ b)) + idx % (2 * 2 ^ b) / 2 ^ b := Nat.mul_add_div hpos _ _
          _ = 2 * (idx / (2 * 2 ^ b)) := by rw [hrem0, Nat.add_zero]
      rw [ite_eq_right hge, hq]; omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  by_cases hge : 2 ^ b ≤ idx % (2 * 2 ^ b) <;> simp [hge, show idx % (2 * 2 ^ b) - 2 ^ b < 2 ^ b by omega]

private theorem buildTTFast_eq_packRule (Xi : (Fin 5 → Bool) → Bool)
    (h0 : Xi (fun _ => false) = false) (hDeg : HasDegreeAtMost 3 5 Xi) :
    let tt := packRule 5 Xi
    let P := packBitsFrom 0 16 (fun z => xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)))
    let idx := packBitsFrom 0 14 (fun b => tt.testBit (2 * (b + 1)))
    idx < 16384 ∧ buildTTFast P idx = tt := by
  intro tt P idx
  have hidx_lt : idx < 16384 := packBitsFrom_lt 0 14 _
  have htt0 : tt.testBit 0 = false := by
    have e := testBit_packRule_of_lt Xi 0 (by decide); simpa [tt, h0] using e
  have hidx_bit : ∀ b, b < 14 → idx.testBit b = tt.testBit (2 * (b + 1)) := fun b hb => by
    dsimp only [idx]; rw [packBitsFrom_testBit 0 14 _ b hb, Nat.zero_add]
  have hp_bit : ∀ z, z < 16 → P.testBit z = xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)) :=
    fun z hz => by dsimp only [P]; rw [packBitsFrom_testBit 0 16 _ z hz, Nat.zero_add]
  have hd_dist : DistinctList [⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, (⟨4, by omega⟩ : Fin 5)] :=
    .cons (by simp) (.cons (by simp) (.cons (by simp) (.cons (by simp) .nil)))
  have h15_raw := deriv_zero_subcube4 Xi ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
    hd_dist (fun _ => false) hDeg
  have hpf0 : packFin 5 (fun _ => false) = 0 := by decide +kernel
  dsimp only at h15_raw; rw [hpf0] at h15_raw
  have hq15 : par14 idx = tt.testBit 30 := by
    have hswap : ∀ a b c : Bool, xor a (xor b c) = xor b (xor a c) := fun a b c => by
      cases a <;> cases b <;> cases c <;> rfl
    have hsplit : ∀ a b : Bool, xor a b = false → a = b := fun a b h => by
      cases a <;> cases b <;> first | rfl | cases h
    have hx_norm : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Bool),
        xor a0 (xor a8 (xor a4 (xor a12 (xor a2 (xor a10 (xor a6 (xor a14
          (xor a1 (xor a9 (xor a5 (xor a13 (xor a3 (xor a11 (xor a7 a15)))))))))))))) =
        xor (xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a6 (xor a7
          (xor a8 (xor a9 (xor a10 (xor a11 (xor a12 (xor a13 a14)))))))))))))) a15 := by
      intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
      have hl : ∀ x0 x1 x2 x3 : Bool,
          xor (xor x0 x2) (xor x1 x3) = xor (xor x0 x1) (xor x2 x3) := by
        intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
      have hgrp8 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool,
          xor x0 (xor x1 (xor x2 (xor x3 (xor x4 (xor x5 (xor x6 x7)))))) =
          xor (xor (xor x0 x4) (xor x1 x5)) (xor (xor x2 x6) (xor x3 x7)) := by
        intro x0 x1 x2 x3 x4 x5 x6 x7
        calc xor x0 (xor x1 (xor x2 (xor x3 (xor x4 (xor x5 (xor x6 x7))))))
            = xor (xor (xor x0 x1) (xor x2 x3)) (xor (xor x4 x5) (xor x6 x7)) := by
                simp only [Bool.xor_assoc]
          _ = xor (xor (xor x0 x1) (xor x4 x5)) (xor (xor x2 x3) (xor x6 x7)) := hl _ _ _ _
          _ = xor (xor (xor x0 x4) (xor x1 x5)) (xor (xor x2 x6) (xor x3 x7)) := by
                rw [hl x0 x4 x1 x5, hl x2 x6 x3 x7]
      have hL : xor a0 (xor a8 (xor a4 (xor a12 (xor a2 (xor a10 (xor a6 (xor a14
          (xor a1 (xor a9 (xor a5 (xor a13 (xor a3 (xor a11 (xor a7 a15)))))))))))))) =
          xor (xor (xor (xor a0 a8) (xor a4 a12)) (xor (xor a1 a9) (xor a5 a13)))
              (xor (xor (xor a2 a10) (xor a6 a14)) (xor (xor a3 a11) (xor a7 a15))) := by
        calc xor a0 (xor a8 (xor a4 (xor a12 (xor a2 (xor a10 (xor a6 (xor a14
              (xor a1 (xor a9 (xor a5 (xor a13 (xor a3 (xor a11 (xor a7 a15))))))))))))))
            = xor (xor (xor (xor a0 a8) (xor a4 a12)) (xor (xor a2 a10) (xor a6 a14)))
                  (xor (xor (xor a1 a9) (xor a5 a13)) (xor (xor a3 a11) (xor a7 a15))) := by
                simp only [Bool.xor_assoc]
          _ = _ := hl _ _ _ _
      have hR : xor (xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a6 (xor a7
          (xor a8 (xor a9 (xor a10 (xor a11 (xor a12 (xor a13 a14)))))))))))))) a15 =
          xor (xor (xor (xor a0 a8) (xor a4 a12)) (xor (xor a1 a9) (xor a5 a13)))
              (xor (xor (xor a2 a10) (xor a6 a14)) (xor (xor a3 a11) (xor a7 a15))) := by
        calc xor (xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a6 (xor a7
              (xor a8 (xor a9 (xor a10 (xor a11 (xor a12 (xor a13 a14)))))))))))))) a15
            = xor (xor a0 (xor a1 (xor a2 (xor a3 (xor a4 (xor a5 (xor a6 a7)))))))
                  (xor a8 (xor a9 (xor a10 (xor a11 (xor a12 (xor a13 (xor a14 a15))))))) := by
                simp only [Bool.xor_assoc]
          _ = xor (xor (xor (xor a0 a4) (xor a1 a5)) (xor (xor a2 a6) (xor a3 a7)))
                  (xor (xor (xor a8 a12) (xor a9 a13)) (xor (xor a10 a14) (xor a11 a15))) := by
                rw [hgrp8 a0 a1 a2 a3 a4 a5 a6 a7, hgrp8 a8 a9 a10 a11 a12 a13 a14 a15]
          _ = xor (xor (xor (xor a0 a4) (xor a1 a5)) (xor (xor a8 a12) (xor a9 a13)))
                  (xor (xor (xor a2 a6) (xor a3 a7)) (xor (xor a10 a14) (xor a11 a15))) := hl _ _ _ _
          _ = xor (xor (xor (xor a0 a4) (xor a8 a12)) (xor (xor a1 a5) (xor a9 a13)))
                  (xor (xor (xor a2 a6) (xor a10 a14)) (xor (xor a3 a7) (xor a11 a15))) := by
                rw [hl (xor a0 a4) (xor a8 a12) (xor a1 a5) (xor a9 a13),
                    hl (xor a2 a6) (xor a10 a14) (xor a3 a7) (xor a11 a15)]
          _ = _ := by
                rw [hl a0 a8 a4 a12, hl a1 a9 a5 a13, hl a2 a10 a6 a14, hl a3 a11 a7 a15]
      rw [hL, hR]
    change xor (tt.testBit 0) (xor (tt.testBit (0 ^^^ 16)) (xor (tt.testBit (0 ^^^ 8))
      (xor (tt.testBit (0 ^^^ 8 ^^^ 16)) (xor (tt.testBit (0 ^^^ 4)) (xor (tt.testBit (0 ^^^ 4 ^^^ 16))
      (xor (tt.testBit (0 ^^^ 4 ^^^ 8)) (xor (tt.testBit (0 ^^^ 4 ^^^ 8 ^^^ 16))
      (xor (tt.testBit (0 ^^^ 2)) (xor (tt.testBit (0 ^^^ 2 ^^^ 16)) (xor (tt.testBit (0 ^^^ 2 ^^^ 8))
      (xor (tt.testBit (0 ^^^ 2 ^^^ 8 ^^^ 16)) (xor (tt.testBit (0 ^^^ 2 ^^^ 4))
      (xor (tt.testBit (0 ^^^ 2 ^^^ 4 ^^^ 16)) (xor (tt.testBit (0 ^^^ 2 ^^^ 4 ^^^ 8))
        (tt.testBit (0 ^^^ 2 ^^^ 4 ^^^ 8 ^^^ 16)))))))))))))))) = false at h15_raw
    have hnorm : xor (tt.testBit 0) (xor (tt.testBit 16) (xor (tt.testBit 8)
      (xor (tt.testBit 24) (xor (tt.testBit 4) (xor (tt.testBit 20)
      (xor (tt.testBit 12) (xor (tt.testBit 28) (xor (tt.testBit 2)
      (xor (tt.testBit 18) (xor (tt.testBit 10) (xor (tt.testBit 26)
      (xor (tt.testBit 6) (xor (tt.testBit 22) (xor (tt.testBit 14)
        (tt.testBit 30))))))))))))))) = false := h15_raw
    rw [hx_norm] at hnorm
    have hxor := hsplit _ _ hnorm
    rw [par14_eq_xor, hidx_bit 0 (by omega), hidx_bit 1 (by omega), hidx_bit 2 (by omega),
        hidx_bit 3 (by omega), hidx_bit 4 (by omega), hidx_bit 5 (by omega), hidx_bit 6 (by omega),
        hidx_bit 7 (by omega), hidx_bit 8 (by omega), hidx_bit 9 (by omega), hidx_bit 10 (by omega),
        hidx_bit 11 (by omega), hidx_bit 12 (by omega), hidx_bit 13 (by omega)]
    rw [htt0, Bool.false_xor] at hxor
    exact hxor
  refine ⟨hidx_lt, Nat.eq_of_testBit_eq fun w => ?_⟩
  unfold buildTTFast; dsimp only
  let qm := ((idx &&& 16383) <<< 1) ||| ((if par14 idx then 1 else 0) <<< 15)
  have hqm_bit : ∀ z, z < 16 → qm.testBit z = tt.testBit (2 * z) := fun z hz => by
    dsimp only [qm]; rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    cases z with
    | zero => simpa using htt0.symm
    | succ z' =>
      by_cases hz15 : z' = 14
      · subst hz15
        rw [show decide (1 ≤ 15) = true by decide, Bool.true_and,
            show (16383 : Nat) = 2 ^ 14 - 1 by decide, testBit_and_pow_sub_one,
            show decide (15 - 1 < 14) = false by decide, Bool.false_and, Bool.false_or,
            show decide (15 ≤ 15) = true by decide, Bool.true_and, Nat.sub_self, hq15]
        cases tt.testBit 30 <;> decide
      · rw [show decide (1 ≤ z' + 1) = true by simp, Bool.true_and,
            show (16383 : Nat) = 2 ^ 14 - 1 by decide, testBit_and_pow_sub_one,
            show decide (z' + 1 - 1 < 14) = true by simp; omega, Bool.true_and,
            show decide (15 ≤ z' + 1) = false by simp; omega, Bool.false_and, Bool.or_false,
            Nat.add_sub_cancel, hidx_bit z' (by omega)]
  by_cases hw : w < 32
  · rw [Nat.testBit_or, Nat.testBit_shiftLeft, stretchEv16_testBit hw]
    by_cases hev : w % 2 = 0
    · rw [ite_eq_left hev]
      cases w with
      | zero =>
        rw [show decide (1 ≤ 0) = false by decide, Bool.false_and, Bool.or_false,
            hqm_bit 0 (by omega)]
      | succ w' =>
        have hodd' : ¬ (w' % 2 = 0) := by omega
        rw [show decide (1 ≤ w' + 1) = true by simp, Bool.true_and, Nat.add_sub_cancel,
            stretchEv16_testBit (by omega), ite_eq_right hodd', Bool.or_false,
            hqm_bit ((w' + 1) / 2) (by omega)]
        congr 1; omega
    · have hodd : w % 2 = 1 := by omega
      have hevm1 : (w - 1) % 2 = 0 := by omega
      rw [ite_eq_right hev, Bool.false_or, show decide (1 ≤ w) = true by simp; omega, Bool.true_and,
          stretchEv16_testBit (by omega), ite_eq_left hevm1, Nat.testBit_xor,
          hqm_bit ((w - 1) / 2) (by omega), hp_bit ((w - 1) / 2) (by omega),
          show 2 * ((w - 1) / 2) = w - 1 by omega, show 1 + (w - 1) = w by omega]
      cases tt.testBit (w - 1) <;> cases tt.testBit w <;> rfl
  · have hge : 2 ^ 32 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (stretchEv16_lt _) hge),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packRule_lt 5 Xi) hge)]
    by_cases hw32 : w = 32
    · subst hw32
      rw [show decide (1 ≤ 32) = true by decide, Bool.true_and,
          stretchEv16_testBit (by omega), ite_eq_right (by decide : ¬ ((32 - 1) % 2 = 0))]
      rfl
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (stretchEv16_lt _)
            (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp

private theorem tpOf_mkPlanes_testBit (Xi : (Fin 5 → Bool) → Bool)
    (h0 : Xi (fun _ => false) = false) (hDeg : HasDegreeAtMost 3 5 Xi) {w : Nat} (hw : w < 32) :
    let tt := packRule 5 Xi
    let P := packBitsFrom 0 16 (fun z => xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)))
    let idx := packBitsFrom 0 14 (fun b => tt.testBit (2 * (b + 1)))
    (tpOf mkPlanes P w).testBit idx = tt.testBit w := by
  intro tt P idx
  have ⟨hidx_lt, hbuild⟩ := buildTTFast_eq_packRule Xi h0 hDeg
  have h15_bit : (mkPlanes.q15).testBit idx = par14 idx := by
    unfold mkPlanes; simp only [show ∀ a b : Nat, Nat.xor a b = a ^^^ b from fun _ _ => rfl, Nat.testBit_xor]
    have hq : ∀ b, b < 14 → (mkQPlane b).testBit idx = idx.testBit b :=
      fun b hb => mkQPlane_testBit hb hidx_lt
    rw [hq 0 (by omega), hq 1 (by omega), hq 2 (by omega), hq 3 (by omega),
        hq 4 (by omega), hq 5 (by omega), hq 6 (by omega), hq 7 (by omega),
        hq 8 (by omega), hq 9 (by omega), hq 10 (by omega), hq 11 (by omega),
        hq 12 (by omega), hq 13 (by omega), par14_eq_xor]
  have hgetQ : ∀ z, z < 16 → (getQ mkPlanes z).testBit idx = tt.testBit (2 * z) := by
    intro z hz
    have hidx_bit : ∀ b, b < 14 → idx.testBit b = tt.testBit (2 * (b + 1)) := fun b hb => by
      dsimp only [idx]; rw [packBitsFrom_testBit 0 14 _ b hb, Nat.zero_add]
    have htt0 : tt.testBit 0 = false := by
      have e := testBit_packRule_of_lt Xi 0 (by decide); simpa [tt, h0] using e
    have hq15 : par14 idx = tt.testBit 30 := by
      have := congrArg (fun n => n.testBit 30) hbuild
      unfold buildTTFast at this; dsimp only at this
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, stretchEv16_testBit (by omega)] at this
      have hodd : (30 - 1) % 2 ≠ 0 := by decide
      rw [stretchEv16_testBit (by omega)] at this
      simp only [hodd, ↓reduceIte, Bool.and_false, Bool.or_false,
                 show (30 : Nat) % 2 = 0 by decide, show (30 : Nat) / 2 = 15 by decide,
                 Nat.testBit_or, Nat.testBit_shiftLeft,
                 show decide (15 ≤ 15) = true by decide, Bool.true_and, Nat.sub_self,
                 show (16383 : Nat) = 2 ^ 14 - 1 by decide, testBit_and_pow_sub_one,
                 show decide (15 - 1 < 14) = false by decide, Bool.false_and, Bool.false_or] at this
      change (if par14 idx = true then 1 else 0).testBit 0 = tt.testBit 30 at this
      cases hp : par14 idx <;> cases ht : tt.testBit 30 <;> simp [hp, ht] at this ⊢
    have hzc : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨
        z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 ∨ z = 12 ∨ z = 13 ∨ z = 14 ∨ z = 15 := by omega
    rcases hzc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (zero_testBit_false idx).trans htt0.symm
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 0 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 1 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 2 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 3 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 4 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 5 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 6 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 7 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 8 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 9 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 10 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 11 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 12 (by omega))
    · exact (mkQPlane_testBit (by omega) hidx_lt).trans (hidx_bit 13 (by omega))
    · exact h15_bit.trans hq15
  unfold tpOf; dsimp only
  have hsh : w >>> 1 = w / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hmod : ((w &&& 1) == 1) = decide (w % 2 = 1) := by
    rw [Nat.and_one_is_mod]; by_cases hm : w % 2 = 1 <;> simp [hm]
  rw [hsh, hmod]
  by_cases ho : w % 2 = 1
  · simp only [ho, decide_true, Bool.true_and, bit16_eq_testBit]
    have hp : P.testBit (w / 2) = xor (tt.testBit (2 * (w / 2))) (tt.testBit (1 + 2 * (w / 2))) := by
      dsimp only [P]; rw [packBitsFrom_testBit 0 16 _ (w / 2) (by omega), Nat.zero_add]
    rw [hp]
    have hw_eq : 1 + 2 * (w / 2) = w := by omega
    rw [hw_eq]
    cases hpx : xor (tt.testBit (2 * (w / 2))) (tt.testBit w)
    · simp only [Bool.false_eq_true, ↓reduceIte, hgetQ (w / 2) (by omega)]
      cases h1 : tt.testBit (2 * (w / 2)) <;> cases h2 : tt.testBit w <;>
        simp only [h1, h2] at hpx ⊢ <;> first | rfl | cases hpx
    · simp only [↓reduceIte]
      rw [nat_xor_eq, Nat.testBit_xor, all14_testBit hidx_lt, hgetQ (w / 2) (by omega)]
      cases h1 : tt.testBit (2 * (w / 2)) <;> cases h2 : tt.testBit w <;>
        simp only [h1, h2] at hpx ⊢ <;> first | rfl | cases hpx
  · simp only [ho, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
               hgetQ (w / 2) (by omega)]
    congr 1; omega

private theorem depOr_testBit_of_ms (Xi : (Fin 5 → Bool) → Bool)
    (h0 : Xi (fun _ => false) = false) (hDeg : HasDegreeAtMost 3 5 Xi)
    (hMS : MinimalSpan (by omega : 1 ≤ 5) Xi) :
    let tt := packRule 5 Xi
    let P := packBitsFrom 0 16 (fun z => xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)))
    let idx := packBitsFrom 0 14 (fun b => tt.testBit (2 * (b + 1)))
    (depOr mkPlanes P 16).testBit idx = true := by
  intro tt P idx
  obtain ⟨u1, u2, hag, hne⟩ := hMS.2
  have hmod16 : packFin 5 u1 % 16 = packFin 5 u2 % 16 := by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 4
    · rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
          decide_eq_true hk, Bool.true_and, Bool.true_and,
          packFin_testBit 5 u1 ⟨k, by omega⟩, packFin_testBit 5 u2 ⟨k, by omega⟩]
      exact hag ⟨k, by omega⟩ (by dsimp; omega)
    · have hm1 : packFin 5 u1 % 16 < 2 ^ 4 := Nat.mod_lt _ (by decide)
      have hm2 : packFin 5 u2 % 16 < 2 ^ 4 := Nat.mod_lt _ (by decide)
      have hle : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm1 hle),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm2 hle)]
  let w := packFin 5 u1 % 16
  have hw : w < 16 := Nat.mod_lt _ (by decide)
  have hne_t : tt.testBit w ≠ tt.testBit (w + 16) := by
    have e1 := testBit_packRule_of_lt Xi (packFin 5 u1) (packFin_lt 5 u1)
    have e2 := testBit_packRule_of_lt Xi (packFin 5 u2) (packFin_lt 5 u2)
    rw [show (fun j : Fin 5 => (packFin 5 u1).testBit j.val) = u1 from funext (packFin_testBit 5 u1)] at e1
    rw [show (fun j : Fin 5 => (packFin 5 u2).testBit j.val) = u2 from funext (packFin_testBit 5 u2)] at e2
    have hd1 : packFin 5 u1 = w ∨ packFin 5 u1 = w + 16 := by have := packFin_lt 5 u1; omega
    have hd2 : packFin 5 u2 = w ∨ packFin 5 u2 = w + 16 := by have := packFin_lt 5 u2; omega
    rcases hd1 with h1 | h1 <;> rcases hd2 with h2 | h2
    · rw [h1] at e1; rw [h2] at e2; exact absurd (e1.symm.trans e2) hne
    · rw [h1] at e1; rw [h2] at e2; rwa [e1, e2]
    · rw [h1] at e1; rw [h2] at e2; exact fun h => hne (e1.symm.trans (h.symm.trans e2))
    · rw [h1] at e1; rw [h2] at e2; exact absurd (e1.symm.trans e2) hne
  have hgo : ∀ n, w < n → (depOr mkPlanes P n).testBit idx = true := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hlt; unfold depOr
      change Nat.testBit ((Nat.xor (tpOf mkPlanes P n) (tpOf mkPlanes P (n + 16))) ||| depOr mkPlanes P n) idx = true
      rw [Nat.testBit_or]
      by_cases hwn : w = n
      · subst hwn
        rw [nat_xor_eq, Nat.testBit_xor,
            tpOf_mkPlanes_testBit Xi h0 hDeg (w := w) (by omega),
            tpOf_mkPlanes_testBit Xi h0 hDeg (w := w + 16) (by omega),
            bool_xor_eq_true.mpr hne_t, Bool.true_or]
      · rw [ih (by omega), Bool.or_true]
  exact hgo 16 hw

private theorem notRPOr_testBit_of_notRP (Xi : (Fin 5 → Bool) → Bool)
    (h0 : Xi (fun _ => false) = false) (hDeg : HasDegreeAtMost 3 5 Xi)
    (hnRP : ¬ IsRightPermutive 5 Xi) :
    let tt := packRule 5 Xi
    let P := packBitsFrom 0 16 (fun z => xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)))
    let idx := packBitsFrom 0 14 (fun b => tt.testBit (2 * (b + 1)))
    (notRPOr mkPlanes P 16).testBit idx = true := by
  intro tt P idx
  have ⟨hidx_lt, _⟩ := buildTTFast_eq_packRule Xi h0 hDeg
  have hex : ∃ w, w < 16 ∧ tt.testBit w = tt.testBit (w + 16) := by
    apply Classical.byContradiction; intro hno
    apply hnRP; refine ⟨by omega, fun u1 u2 hag hne4 => ?_⟩
    have hmod16 : packFin 5 u1 % 16 = packFin 5 u2 % 16 := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 4
      · rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
            decide_eq_true hk, Bool.true_and, Bool.true_and,
            packFin_testBit 5 u1 ⟨k, by omega⟩, packFin_testBit 5 u2 ⟨k, by omega⟩]
        exact hag ⟨k, by omega⟩ (by dsimp; omega)
      · have hm1 : packFin 5 u1 % 16 < 2 ^ 4 := Nat.mod_lt _ (by decide)
        have hm2 : packFin 5 u2 % 16 < 2 ^ 4 := Nat.mod_lt _ (by decide)
        have hle : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm1 hle),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm2 hle)]
    let w := packFin 5 u1 % 16
    have hw : w < 16 := Nat.mod_lt _ (by decide)
    have hne_t : tt.testBit w ≠ tt.testBit (w + 16) := fun he => hno ⟨w, hw, he⟩
    have hb4_1 := packFin_testBit 5 u1 ⟨4, by omega⟩
    have hb4_2 := packFin_testBit 5 u2 ⟨4, by omega⟩
    have e1 := testBit_packRule_of_lt Xi (packFin 5 u1) (packFin_lt 5 u1)
    have e2 := testBit_packRule_of_lt Xi (packFin 5 u2) (packFin_lt 5 u2)
    rw [show (fun j : Fin 5 => (packFin 5 u1).testBit j.val) = u1 from funext (packFin_testBit 5 u1)] at e1
    rw [show (fun j : Fin 5 => (packFin 5 u2).testBit j.val) = u2 from funext (packFin_testBit 5 u2)] at e2
    have hbit4 : ∀ u : Fin 5 → Bool, (packFin 5 u).testBit 4 = decide (16 ≤ packFin 5 u) := fun u => by
      rw [Nat.testBit_eq_decide_div_mod_eq]; have := packFin_lt 5 u
      by_cases h16 : 16 ≤ packFin 5 u <;> simp [h16] <;> omega
    have hlt1 := packFin_lt 5 u1; have hlt2 := packFin_lt 5 u2
    cases h41 : u1 ⟨4, by omega⟩ <;> cases h42 : u2 ⟨4, by omega⟩
    · exact absurd (h41.trans h42.symm) hne4
    · rw [h41, hbit4] at hb4_1; rw [h42, hbit4] at hb4_2
      have hb1 : packFin 5 u1 < 16 := by simp at hb4_1; omega
      have hb2 : 16 ≤ packFin 5 u2 := by simp at hb4_2; omega
      rw [show packFin 5 u1 = w by omega] at e1; rw [show packFin 5 u2 = w + 16 by omega] at e2
      rwa [← e1, ← e2]
    · rw [h41, hbit4] at hb4_1; rw [h42, hbit4] at hb4_2
      have hb1 : 16 ≤ packFin 5 u1 := by simp at hb4_1; omega
      have hb2 : packFin 5 u2 < 16 := by simp at hb4_2; omega
      rw [show packFin 5 u1 = w + 16 by omega] at e1; rw [show packFin 5 u2 = w by omega] at e2
      exact fun he => hne_t (e2.trans (he.symm.trans e1.symm))
    · exact absurd (h41.trans h42.symm) hne4
  obtain ⟨w, hw, heq_t⟩ := hex
  have hgo : ∀ n, w < n → (notRPOr mkPlanes P n).testBit idx = true := by
    intro n; induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro hlt; unfold notRPOr
      change Nat.testBit ((Nat.xor all14 (Nat.xor (tpOf mkPlanes P n) (tpOf mkPlanes P (n + 16)))) ||| notRPOr mkPlanes P n) idx = true
      rw [Nat.testBit_or]
      by_cases hwn : w = n
      · subst hwn
        rw [nat_xor_eq, nat_xor_eq, Nat.testBit_xor, Nat.testBit_xor, all14_testBit hidx_lt,
            tpOf_mkPlanes_testBit Xi h0 hDeg (w := w) (by omega),
            tpOf_mkPlanes_testBit Xi h0 hDeg (w := w + 16) (by omega), heq_t]
        cases tt.testBit (w + 16) <;> rfl
      · rw [ih (by omega), Bool.or_true]
  exact hgo 16 hw

private theorem diam1All_false_of_no_diam1 (Xi : (Fin 5 → Bool) → Bool)
    (h0 : Xi (fun _ => false) = false) (hDeg : HasDegreeAtMost 3 5 Xi)
    (hDiam1 : ∀ l r, checkDiamond 1 (packRule 5 Xi) l r 0 1 = true → False) :
    let tt := packRule 5 Xi
    let P := packBitsFrom 0 16 (fun z => xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)))
    let idx := packBitsFrom 0 14 (fun b => tt.testBit (2 * (b + 1)))
    (diam1All mkPlanes P 8).testBit idx = false := by
  intro tt P idx
  have ⟨hidx_lt, _⟩ := buildTTFast_eq_packRule Xi h0 hDeg
  have hmask : ∀ r, r < 8 → !(bit16 P r && bit16 P (r + 8)) = true →
      (diam1MaskR mkPlanes P r).testBit idx = false := by
    intro r hr hPr
    cases hbt : (diam1MaskR mkPlanes P r).testBit idx
    · rfl
    · exfalso
      have heq_bit : ∀ a b, a < 32 → b < 32 →
          (Nat.xor all14 (Nat.xor (tpOf mkPlanes P a) (tpOf mkPlanes P b))).testBit idx =
          bEq (tt.testBit a) (tt.testBit b) := fun a b ha hb => by
        change Nat.testBit (all14 ^^^ (tpOf mkPlanes P a ^^^ tpOf mkPlanes P b)) idx = _
        rw [Nat.testBit_xor, Nat.testBit_xor, all14_testBit hidx_lt,
            tpOf_mkPlanes_testBit Xi h0 hDeg ha, tpOf_mkPlanes_testBit Xi h0 hDeg hb]
        cases tt.testBit a <;> cases tt.testBit b <;> rfl
      unfold diam1MaskR at hbt; dsimp only at hbt
      have hr0 : r &&& 1 = r % 2 := Nat.and_one_is_mod r
      have hr01 : r &&& 3 = r % 4 := by
        change r &&& (2 ^ 2 - 1) = r % 2 ^ 2; exact Nat.and_two_pow_sub_one_eq_mod r 2
      simp only [hr0, hr01, nat_lor_eq, nat_land_eq, Nat.testBit_or, Nat.testBit_and,
                 Bool.or_eq_true, Bool.and_eq_true] at hbt
      have hex_eq : ∀ {a b : Nat}, a < 32 → b < 32 →
          (Nat.xor all14 (Nat.xor (tpOf mkPlanes P a) (tpOf mkPlanes P b))).testBit idx = true →
          bEq (tt.testBit a) (tt.testBit b) = true := fun ha hb h => by rwa [heq_bit _ _ ha hb] at h
      have ⟨l3, hl3, h3_eq, hm2⟩ : ∃ l3, l3 < 2 ∧
          bEq (tt.testBit (l3 + 4 * r)) (tt.testBit (l3 + 2 + 4 * r)) = true ∧
          ∃ l2, l2 < 2 ∧
            bEq (tt.testBit (l2 + 2 * l3 + 8 * (r % 4))) (tt.testBit (l2 + 2 * l3 + 4 + 8 * (r % 4))) = true ∧
            ∃ l1, l1 < 2 ∧
              bEq (tt.testBit (l1 + 2 * l2 + 4 * l3 + 16 * (r % 2)))
                  (tt.testBit (l1 + 2 * l2 + 4 * l3 + 8 + 16 * (r % 2))) = true ∧
              ∃ l0, l0 < 2 ∧
                bEq (tt.testBit (l0 + 2 * l1 + 4 * l2 + 8 * l3))
                    (tt.testBit (l0 + 2 * l1 + 4 * l2 + 8 * l3 + 16)) = true := by
        have hstep1 : ∀ l3, l3 < 2 →
            ((Nat.lor (Nat.land
                (Nat.lor (Nat.land
                  (Nat.lor (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * (2 * l3)))) (tpOf mkPlanes P (2 * (2 * (2 * l3)) + 16))))
                           (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * (2 * l3)) + 1)) (tpOf mkPlanes P (2 * (2 * (2 * l3)) + 17)))))
                  (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * l3) + 16 * (r % 2))) (tpOf mkPlanes P (2 * (2 * l3) + 8 + 16 * (r % 2))))))
                 (Nat.land
                  (Nat.lor (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * (2 * l3) + 1))) (tpOf mkPlanes P (2 * (2 * (2 * l3) + 1) + 16))))
                           (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * (2 * l3) + 1) + 1)) (tpOf mkPlanes P (2 * (2 * (2 * l3) + 1) + 17)))))
                  (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * l3) + 1 + 16 * (r % 2))) (tpOf mkPlanes P (2 * (2 * l3) + 1 + 8 + 16 * (r % 2)))))))
                (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * l3 + 8 * (r % 4))) (tpOf mkPlanes P (2 * l3 + 4 + 8 * (r % 4))))))
               (Nat.land
                (Nat.lor (Nat.land
                  (Nat.lor (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * (2 * l3 + 1)))) (tpOf mkPlanes P (2 * (2 * (2 * l3 + 1)) + 16))))
                           (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * (2 * l3 + 1)) + 1)) (tpOf mkPlanes P (2 * (2 * (2 * l3 + 1)) + 17)))))
                  (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * l3 + 1) + 16 * (r % 2))) (tpOf mkPlanes P (2 * (2 * l3 + 1) + 8 + 16 * (r % 2))))))
                 (Nat.land
                  (Nat.lor (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * (2 * l3 + 1) + 1))) (tpOf mkPlanes P (2 * (2 * (2 * l3 + 1) + 1) + 16))))
                           (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * (2 * l3 + 1) + 1) + 1)) (tpOf mkPlanes P (2 * (2 * (2 * l3 + 1) + 1) + 17)))))
                  (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * (2 * l3 + 1) + 1 + 16 * (r % 2))) (tpOf mkPlanes P (2 * (2 * l3 + 1) + 1 + 8 + 16 * (r % 2)))))))
                (Nat.xor all14 (Nat.xor (tpOf mkPlanes P (2 * l3 + 1 + 8 * (r % 4))) (tpOf mkPlanes P (2 * l3 + 1 + 4 + 8 * (r % 4)))))))).testBit idx = true →
            ∃ l2, l2 < 2 ∧
              bEq (tt.testBit (l2 + 2 * l3 + 8 * (r % 4))) (tt.testBit (l2 + 2 * l3 + 4 + 8 * (r % 4))) = true ∧
              ∃ l1, l1 < 2 ∧
                bEq (tt.testBit (l1 + 2 * l2 + 4 * l3 + 16 * (r % 2)))
                    (tt.testBit (l1 + 2 * l2 + 4 * l3 + 8 + 16 * (r % 2))) = true ∧
                ∃ l0, l0 < 2 ∧
                  bEq (tt.testBit (l0 + 2 * l1 + 4 * l2 + 8 * l3))
                      (tt.testBit (l0 + 2 * l1 + 4 * l2 + 8 * l3 + 16)) = true := by
          intro l3 hl3 hm
          have hpair : ∀ {a b a' b' : Nat}, a < 32 → b < 32 → a = a' → b = b' →
              (Nat.xor all14 (Nat.xor (tpOf mkPlanes P a) (tpOf mkPlanes P b))).testBit idx = true →
              bEq (tt.testBit a') (tt.testBit b') = true := by
            intro a b a' b' ha hb h1 h2 h; subst h1; subst h2; exact hex_eq ha hb h
          simp only [show ∀ a b : Nat, Nat.lor a b = a ||| b from fun _ _ => rfl,
                     show ∀ a b : Nat, Nat.land a b = a &&& b from fun _ _ => rfl,
                     Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hm
          rcases hm with ⟨⟨h0 | h1, hq1⟩ | ⟨h0 | h1, hq1⟩, hq2⟩ | ⟨⟨h0 | h1, hq1⟩ | ⟨h0 | h1, hq1⟩, hq2⟩
          · exact ⟨0, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq2,
                   0, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq1,
                   0, by omega, hpair (by omega) (by omega) (by omega) (by omega) h0⟩
          · exact ⟨0, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq2,
                   0, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq1,
                   1, by omega, hpair (by omega) (by omega) (by omega) (by omega) h1⟩
          · exact ⟨0, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq2,
                   1, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq1,
                   0, by omega, hpair (by omega) (by omega) (by omega) (by omega) h0⟩
          · exact ⟨0, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq2,
                   1, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq1,
                   1, by omega, hpair (by omega) (by omega) (by omega) (by omega) h1⟩
          · exact ⟨1, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq2,
                   0, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq1,
                   0, by omega, hpair (by omega) (by omega) (by omega) (by omega) h0⟩
          · exact ⟨1, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq2,
                   0, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq1,
                   1, by omega, hpair (by omega) (by omega) (by omega) (by omega) h1⟩
          · exact ⟨1, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq2,
                   1, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq1,
                   0, by omega, hpair (by omega) (by omega) (by omega) (by omega) h0⟩
          · exact ⟨1, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq2,
                   1, by omega, hpair (by omega) (by omega) (by omega) (by omega) hq1,
                   1, by omega, hpair (by omega) (by omega) (by omega) (by omega) h1⟩
        have hpair0 : ∀ {a b a' b' : Nat}, a < 32 → b < 32 → a = a' → b = b' →
            (Nat.xor all14 (Nat.xor (tpOf mkPlanes P a) (tpOf mkPlanes P b))).testBit idx = true →
            bEq (tt.testBit a') (tt.testBit b') = true := by
          intro a b a' b' ha hb h1 h2 h; subst h1; subst h2; exact hex_eq ha hb h
        rcases hbt with ⟨hm0, hq0⟩ | ⟨hm1, hq1⟩
        · exact ⟨0, by omega, hpair0 (by omega) (by omega) (by omega) (by omega) hq0,
                 hstep1 0 (by omega) (by simpa only [show ∀ a b : Nat, Nat.lor a b = a ||| b from fun _ _ => rfl,
                   show ∀ a b : Nat, Nat.land a b = a &&& b from fun _ _ => rfl,
                   Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] using hm0)⟩
        · exact ⟨1, by omega, hpair0 (by omega) (by omega) (by omega) (by omega) hq1,
                 hstep1 1 (by omega) (by simpa only [show ∀ a b : Nat, Nat.lor a b = a ||| b from fun _ _ => rfl,
                   show ∀ a b : Nat, Nat.land a b = a &&& b from fun _ _ => rfl,
                   Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] using hm1)⟩
      rcases hm2 with ⟨l2, hl2, h2_eq, l1, hl1, h1_eq, l0, hl0, h0_eq⟩
      let r' := if bit16 P r then r + 8 else r
      have hr'_lt : r' < 16 := by dsimp only [r']; split <;> omega
      have hPr' : bit16 P r' = false := by
        dsimp only [r']; cases hpr : bit16 P r
        · simp [hpr]
        · simp only [↓reduceIte]; simp [hpr] at hPr; exact hPr
      have hPz : bEq (tt.testBit (2 * r')) (tt.testBit (1 + 2 * r')) = true := by
        rw [bit16_eq_testBit] at hPr'; dsimp only [P] at hPr'
        rw [packBitsFrom_testBit 0 16 _ r' hr'_lt, Nat.zero_add] at hPr'
        cases h1 : tt.testBit (2 * r') <;> cases h2 : tt.testBit (1 + 2 * r') <;>
          rw [h1, h2] at hPr' <;> first | rfl | cases hPr'
      let l := l0 + 2 * l1 + 4 * l2 + 8 * l3
      apply hDiam1 l r'
      simp only [checkDiamond, checkDiamondSteps, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
                 Bool.and_true, show (2 ^ 1 : Nat) = 2 by decide, show (2 ^ (4 + 1) : Nat) = 32 by decide]
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rw [tbit_eq_testBit, tbit_eq_testBit, show (l + 0 * 16 + r' * 32) % 32 = l by omega,
            show (l + 1 * 16 + r' * 32) % 32 = l + 16 by omega]; exact h0_eq
      · rw [tbit_eq_testBit, tbit_eq_testBit,
            show ((l + 0 * 16 + r' * 32) / 2) % 32 = l1 + 2 * l2 + 4 * l3 + 16 * (r % 2) by
              dsimp only [r']; split <;> omega,
            show ((l + 1 * 16 + r' * 32) / 2) % 32 = l1 + 2 * l2 + 4 * l3 + 8 + 16 * (r % 2) by
              dsimp only [r']; split <;> omega]; exact h1_eq
      · rw [tbit_eq_testBit, tbit_eq_testBit,
            show ((l + 0 * 16 + r' * 32) / 2 / 2) % 32 = l2 + 2 * l3 + 8 * (r % 4) by
              dsimp only [r']; split <;> omega,
            show ((l + 1 * 16 + r' * 32) / 2 / 2) % 32 = l2 + 2 * l3 + 4 + 8 * (r % 4) by
              dsimp only [r']; split <;> omega]; exact h2_eq
      · rw [tbit_eq_testBit, tbit_eq_testBit,
            show ((l + 0 * 16 + r' * 32) / 2 / 2 / 2) % 32 = l3 + 4 * r by
              dsimp only [r']; split <;> omega,
            show ((l + 1 * 16 + r' * 32) / 2 / 2 / 2) % 32 = l3 + 2 + 4 * r by
              dsimp only [r']; split <;> omega]; exact h3_eq
      · rw [tbit_eq_testBit, tbit_eq_testBit,
            show ((l + 0 * 16 + r' * 32) / 2 / 2 / 2 / 2) % 32 = 2 * r' by omega,
            show ((l + 1 * 16 + r' * 32) / 2 / 2 / 2 / 2) % 32 = 1 + 2 * r' by omega]; exact hPz
  have hgo : ∀ n, n ≤ 8 → (diam1All mkPlanes P n).testBit idx = false := by
    intro n; induction n with
    | zero => intro _; exact zero_testBit_false idx
    | succ n ih =>
      intro hn; unfold diam1All
      split
      · rename_i hcond; rw [nat_lor_eq, Nat.testBit_or, hmask n (by omega) hcond, ih (by omega)]; rfl
      · exact ih (by omega)
  exact hgo 8 (by omega)

private def evalPlanes : List Nat → Nat → Nat
  | [], _ => 0
  | b :: rest, idx => cond (b.testBit idx) 1 0 + 2 * evalPlanes rest idx

private theorem evalPlanes_addPlane (bs : List Nat) (c idx : Nat) :
    evalPlanes (addPlane bs c) idx = evalPlanes bs idx + cond (c.testBit idx) 1 0 := by
  induction bs generalizing c with
  | nil =>
    unfold addPlane
    by_cases hc : c = 0
    · subst hc; simp [evalPlanes]
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte, evalPlanes]; omega
  | cons b rest ih =>
    unfold addPlane
    by_cases hc : c = 0
    · subst hc; simp [evalPlanes]
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte, evalPlanes, ih,
                 show ∀ x y : Nat, Nat.xor x y = x ^^^ y from fun _ _ => rfl,
                 show ∀ x y : Nat, Nat.land x y = x &&& y from fun _ _ => rfl,
                 Nat.testBit_xor, Nat.testBit_and]
      cases b.testBit idx <;> cases c.testBit idx <;> simp [cond] <;> omega

private theorem evalPlanes_addPlane2 (bs : List Nat) (c idx : Nat) :
    evalPlanes (addPlane2 bs c) idx = evalPlanes bs idx + cond (c.testBit idx) 2 0 := by
  cases bs with
  | nil =>
    unfold addPlane2
    by_cases hc : c = 0
    · subst hc; simp [evalPlanes]
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte, evalPlanes, zero_testBit_false]
      cases c.testBit idx <;> simp
  | cons b0 rest =>
    unfold addPlane2
    by_cases hc : c = 0
    · subst hc; simp [evalPlanes]
    · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte, evalPlanes, evalPlanes_addPlane]
      cases c.testBit idx <;> simp <;> omega

private theorem eqConstMask_testBit (bs : List Nat) (t k idx : Nat) (hidx : idx < 16384) :
    (eqConstMask bs t k).testBit idx = decide (evalPlanes bs idx % 2 ^ k = t % 2 ^ k) := by
  have hmod_decomp : ∀ (m x : Nat),
      x % (2 * 2 ^ m) = x % 2 + 2 * ((x / 2) % 2 ^ m) := by
    intro m x
    have hx2 := Nat.div_add_mod x 2
    have hx1 := Nat.div_add_mod (x / 2) (2 ^ m)
    have hlt : x % 2 + 2 * ((x / 2) % 2 ^ m) < 2 * 2 ^ m := by
      have := Nat.mod_lt (x / 2) (Nat.pow_pos (a := 2) (n := m) (by decide)); omega
    have hxe : x = (x % 2 + 2 * ((x / 2) % 2 ^ m)) + (2 * 2 ^ m) * ((x / 2) / 2 ^ m) := by
      have h1 : 2 * (x / 2) = 2 * ((x / 2) % 2 ^ m) + 2 * (2 ^ m * ((x / 2) / 2 ^ m)) := by
        rw [← Nat.mul_add, Nat.add_comm, hx1]
      rw [Nat.mul_assoc]; omega
    calc x % (2 * 2 ^ m)
        = ((x % 2 + 2 * ((x / 2) % 2 ^ m)) + (2 * 2 ^ m) * ((x / 2) / 2 ^ m)) % (2 * 2 ^ m) :=
            congrArg (· % (2 * 2 ^ m)) hxe
      _ = (x % 2 + 2 * ((x / 2) % 2 ^ m)) % (2 * 2 ^ m) := Nat.add_mul_mod_self_left _ _ _
      _ = x % 2 + 2 * ((x / 2) % 2 ^ m) := Nat.mod_eq_of_lt hlt
  induction k generalizing bs t with
  | zero => simp [eqConstMask, all14_testBit hidx, Nat.mod_one]
  | succ k ih =>
    have hsh : t >>> 1 = t / 2 := by rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have ht0 : ((t &&& 1) == 1) = decide (t % 2 = 1) := by
      rw [Nat.and_one_is_mod]; by_cases hm : t % 2 = 1 <;> simp [hm]
    have hmod_split : ∀ (x y : Nat), (x % 2 ^ (k + 1) = y % 2 ^ (k + 1)) ↔
        (x % 2 = y % 2 ∧ (x / 2) % 2 ^ k = (y / 2) % 2 ^ k) := by
      intro x y
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm],
          hmod_decomp k x, hmod_decomp k y]
      omega
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hmod_split]
    cases bs with
    | nil =>
      unfold eqConstMask; rw [ht0, hsh]
      by_cases hm : t % 2 = 1
      · rw [show decide (t % 2 = 1) = true by rw [hm]; rfl]
        simp only [↓reduceIte, zero_testBit_false, evalPlanes, Nat.zero_mod]
        constructor
        · intro h; cases h
        · rintro ⟨h1, _⟩; omega
      · have h0 : t % 2 = 0 := by omega
        rw [show decide (t % 2 = 1) = false by rw [h0]; rfl, h0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih [] (t / 2), decide_eq_true_eq, evalPlanes, Nat.zero_mod]
        exact Iff.intro (fun h => ⟨rfl, h⟩) (fun ⟨_, h⟩ => h)
    | cons b rest =>
      unfold eqConstMask; dsimp only
      rw [nat_land_eq, ht0, hsh]
      by_cases hm : t % 2 = 1
      · rw [show decide (t % 2 = 1) = true by rw [hm]; rfl, hm]
        simp only [↓reduceIte]
        rw [Nat.testBit_and, ih rest (t / 2), Bool.and_eq_true, decide_eq_true_eq, evalPlanes]
        cases hb : b.testBit idx
        · simp only [cond, Bool.false_eq_true, false_and, false_iff, not_and]; intro h1; omega
        · simp only [cond, true_and]
          exact ⟨fun h => ⟨by omega, by rwa [show (1 + 2 * evalPlanes rest idx) / 2 = evalPlanes rest idx by omega]⟩,
                 fun ⟨_, h⟩ => by rwa [show (1 + 2 * evalPlanes rest idx) / 2 = evalPlanes rest idx by omega] at h⟩
      · have h0 : t % 2 = 0 := by omega
        rw [show decide (t % 2 = 1) = false by rw [h0]; rfl, h0]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Nat.testBit_and, ih rest (t / 2), Bool.and_eq_true, decide_eq_true_eq, evalPlanes,
            nat_xor_eq, Nat.testBit_xor, all14_testBit hidx]
        cases hb : b.testBit idx
        · simp only [cond, Bool.xor_false, true_and]
          exact ⟨fun h => ⟨by omega, by rwa [show (0 + 2 * evalPlanes rest idx) / 2 = evalPlanes rest idx by omega]⟩,
                 fun ⟨_, h⟩ => by rwa [show (0 + 2 * evalPlanes rest idx) / 2 = evalPlanes rest idx by omega] at h⟩
        · simp only [cond]
          constructor
          · rintro ⟨h, _⟩; cases h
          · rintro ⟨h1, _⟩; omega

private theorem matchObs_succ (j maskW tt u v : Nat) :
    matchObs (j + 1) maskW tt u v =
      (bEq (tt.testBit (u &&& maskW)) (v.testBit 0) && matchObs j maskW tt (u >>> 1) (v >>> 1)) := by
  change (!(tt.testBit (u &&& maskW) ^^ v.testBit 0) && matchObs j maskW tt (u >>> 1) (v >>> 1)) = _
  cases tt.testBit (u &&& maskW) <;> cases v.testBit 0 <;> rfl

private theorem matchObsHi_testBit (Xi : (Fin 5 → Bool) → Bool)
    (h0 : Xi (fun _ => false) = false) (hDeg : HasDegreeAtMost 3 5 Xi)
    (j u v act : Nat) :
    let tt := packRule 5 Xi
    let P := packBitsFrom 0 16 (fun z => xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)))
    let idx := packBitsFrom 0 14 (fun b => tt.testBit (2 * (b + 1)))
    (matchObsHi mkPlanes P j u v act).testBit idx =
    (act.testBit idx && matchObs j 31 tt u v) := by
  intro tt P idx
  have hidx : idx < 16384 := packBitsFrom_lt 0 14 _
  induction j generalizing u v act with
  | zero => simp [matchObsHi, matchObs]
  | succ j ih =>
    unfold matchObsHi
    by_cases ha : act = 0
    · subst ha; simp
    · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte]
      rw [ih _ _ _, matchObs_succ]
      have hu : u &&& 31 = u % 32 := by
        change u &&& (2 ^ 5 - 1) = u % 2 ^ 5; exact Nat.and_two_pow_sub_one_eq_mod u 5
      have hv : ((v &&& 1) == 1) = v.testBit 0 := by
        rw [Nat.and_one_is_mod, Nat.testBit_zero]
        by_cases hm : v % 2 = 1 <;> simp [hm]
      rw [hu, hv, nat_land_eq, Nat.testBit_and]
      have htp : (tpOf mkPlanes P (u % 32)).testBit idx = tt.testBit (u % 32) :=
        tpOf_mkPlanes_testBit Xi h0 hDeg (Nat.mod_lt u (by decide))
      have hm_bit : (if v.testBit 0 then tpOf mkPlanes P (u % 32)
          else Nat.xor all14 (tpOf mkPlanes P (u % 32))).testBit idx =
          bEq (tt.testBit (u % 32)) (v.testBit 0) := by
        cases hvb : v.testBit 0
        · simp only [Bool.false_eq_true, ↓reduceIte, nat_xor_eq, Nat.testBit_xor,
                     all14_testBit hidx, htp]
          cases tt.testBit (u % 32) <;> rfl
        · simp only [↓reduceIte, htp]
          cases tt.testBit (u % 32) <;> rfl
      rw [hm_bit, Bool.and_assoc]

private theorem countPreHalf_evalPlanes (Xi : (Fin 5 → Bool) → Bool)
    (h0 : Xi (fun _ => false) = false) (hDeg : HasDegreeAtMost 3 5 Xi)
    (m1 v act N : Nat)
    (hact : act.testBit (packBitsFrom 0 14 (fun b => (packRule 5 Xi).testBit (2 * (b + 1)))) = true) :
    let tt := packRule 5 Xi
    let P := packBitsFrom 0 16 (fun z => xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)))
    let idx := packBitsFrom 0 14 (fun b => tt.testBit (2 * (b + 1)))
    evalPlanes (countPreHalf mkPlanes P m1 v act N) idx =
    cntRange (fun u => matchObs (m1 + 1) 31 tt u v) (2 * N) := by
  intro tt P idx
  have hidx : idx < 16384 := packBitsFrom_lt 0 14 _
  have hm_step : ∀ (u1 : Nat) (x0 : Bool),
      matchObs (m1 + 1) 31 tt (2 * u1 + x0.toNat) v =
      (bEq (tt.testBit (2 * (u1 % 16) + x0.toNat)) (v.testBit 0) &&
       matchObs m1 31 tt u1 (v >>> 1)) := fun u1 x0 => by
    rw [matchObs_succ]
    have h1 : (2 * u1 + x0.toNat) &&& 31 = 2 * (u1 % 16) + x0.toNat := by
      change (2 * u1 + x0.toNat) &&& (2 ^ 5 - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod]; cases x0 <;> simp <;> omega
    have h2 : (2 * u1 + x0.toNat) >>> 1 = u1 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]; cases x0 <;> simp <;> omega
    rw [h1, h2]
  induction N with
  | zero => simp [countPreHalf, evalPlanes, cntRange]
  | succ N ih =>
    unfold countPreHalf
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, cntRange, cntRange]
    have hrest_bit : (matchObsHi mkPlanes P m1 N (v >>> 1) act).testBit idx =
        matchObs m1 31 tt N (v >>> 1) := by
      rw [matchObsHi_testBit Xi h0 hDeg m1 N (v >>> 1) act, hact, Bool.true_and]
    have hpair :
        cond (matchObs (m1 + 1) 31 tt (2 * N + 1) v) 1 0 +
        cond (matchObs (m1 + 1) 31 tt (2 * N) v) 1 0 =
        if matchObs m1 31 tt N (v >>> 1) then
          if bit16 P (N % 16) then 1
          else if tt.testBit (2 * (N % 16)) = v.testBit 0 then 2 else 0
        else 0 := by
      have e0 := hm_step N false; have e1 := hm_step N true
      simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at e0 e1
      rw [e0, e1]
      cases hm : matchObs m1 31 tt N (v >>> 1)
      · simp
      · simp only [Bool.and_true, ↓reduceIte, bit16_eq_testBit]
        have hp : P.testBit (N % 16) = xor (tt.testBit (2 * (N % 16))) (tt.testBit (1 + 2 * (N % 16))) := by
          dsimp only [P]; rw [packBitsFrom_testBit 0 16 _ (N % 16) (Nat.mod_lt _ (by decide)), Nat.zero_add]
        rw [hp, show 2 * (N % 16) + 1 = 1 + 2 * (N % 16) by omega]
        cases tt.testBit (2 * (N % 16)) <;> cases tt.testBit (1 + 2 * (N % 16)) <;>
          cases v.testBit 0 <;> decide
    have hrest_zero : matchObsHi mkPlanes P m1 N (v >>> 1) act = 0 →
        matchObs m1 31 tt N (v >>> 1) = false := fun hz => by
      rw [← hrest_bit, hz, zero_testBit_false]
    dsimp only
    by_cases hr : matchObsHi mkPlanes P m1 N (v >>> 1) act = 0
    · simp only [hr, beq_self_eq_true, ↓reduceIte, ih, hrest_zero hr, Bool.false_eq_true] at hpair ⊢; omega
    · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
      have hz_and : N &&& 15 = N % 16 := by
        change N &&& (2 ^ 4 - 1) = N % 2 ^ 4; exact Nat.and_two_pow_sub_one_eq_mod N 4
      rw [hz_and]
      by_cases hPz : bit16 P (N % 16) = true
      · simp only [hPz, ↓reduceIte, evalPlanes_addPlane, ih, hrest_bit]
        rw [hPz] at hpair; simp only [↓reduceIte] at hpair
        cases hm : matchObs m1 31 tt N (v >>> 1) <;> simp [hm, cond] at hpair ⊢ <;> omega
      · have hPf : bit16 P (N % 16) = false := by cases hc : bit16 P (N % 16) <;> simp_all
        simp only [hPf, Bool.false_eq_true, ↓reduceIte, evalPlanes_addPlane2, ih]
        have hv0 : ((v &&& 1) == 1) = v.testBit 0 := by
          rw [Nat.and_one_is_mod, Nat.testBit_zero]
          by_cases hm : v % 2 = 1 <;> simp [hm]
        have htp : (tpOf mkPlanes P ((N % 16) <<< 1)).testBit idx = tt.testBit (2 * (N % 16)) := by
          rw [show (N % 16) <<< 1 = 2 * (N % 16) by rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm]]
          exact tpOf_mkPlanes_testBit Xi h0 hDeg (w := 2 * (N % 16)) (by omega)
        have hm0_bit : (if v.testBit 0 then tpOf mkPlanes P ((N % 16) <<< 1)
            else Nat.xor all14 (tpOf mkPlanes P ((N % 16) <<< 1))).testBit idx =
            bEq (tt.testBit (2 * (N % 16))) (v.testBit 0) := by
          cases hvb : v.testBit 0
          · simp only [Bool.false_eq_true, ↓reduceIte, nat_xor_eq, Nat.testBit_xor,
                       all14_testBit hidx, htp]
            cases tt.testBit (2 * (N % 16)) <;> rfl
          · simp only [↓reduceIte, htp]
            cases tt.testBit (2 * (N % 16)) <;> rfl
        rw [hv0, nat_land_eq, Nat.testBit_and, hrest_bit, hm0_bit]
        rw [hPf] at hpair; simp only [Bool.false_eq_true, ↓reduceIte] at hpair
        cases hm : matchObs m1 31 tt N (v >>> 1) <;>
          cases h1 : tt.testBit (2 * (N % 16)) <;> cases h2 : v.testBit 0 <;>
          simp [hm, h1, h2, bEq, cond] at hpair ⊢ <;> omega

private theorem filterBalHalf_testBit (Xi : (Fin 5 → Bool) → Bool)
    (h0 : Xi (fun _ => false) = false) (hDeg : HasDegreeAtMost 3 5 Xi)
    (m1 : Nat) (_hm1 : m1 ≤ 2) (vs : List Nat) (act : Nat)
    (hact : act.testBit (packBitsFrom 0 14 (fun b => (packRule 5 Xi).testBit (2 * (b + 1)))) = true)
    (hBal : ∀ v ∈ vs, countPre (m1 + 1) 31 (packRule 5 Xi) v (2 ^ (m1 + 5)) = 16) :
    let tt := packRule 5 Xi
    let P := packBitsFrom 0 16 (fun z => xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)))
    let idx := packBitsFrom 0 14 (fun b => tt.testBit (2 * (b + 1)))
    (filterBalHalf mkPlanes P m1 vs act).testBit idx = true := by
  intro tt P idx
  have hidx : idx < 16384 := packBitsFrom_lt 0 14 _
  induction vs generalizing act with
  | nil => simpa [filterBalHalf] using hact
  | cons v vs ih =>
    unfold filterBalHalf
    have hact_ne : act ≠ 0 := fun hz => by rw [hz, zero_testBit_false] at hact; cases hact
    simp only [beq_false_of_ne hact_ne, Bool.false_eq_true, ↓reduceIte]
    have hsh : 1 <<< (m1 + 4) = 2 ^ (m1 + 4) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hcnt := countPreHalf_evalPlanes Xi h0 hDeg m1 v act (2 ^ (m1 + 4)) hact
    have hpow5 : 2 * 2 ^ (m1 + 4) = 2 ^ (m1 + 5) := by
      calc 2 * 2 ^ (m1 + 4) = 2 ^ (m1 + 4) * 2 := Nat.mul_comm _ _
        _ = 2 ^ (m1 + 4 + 1) := (Nat.pow_succ 2 (m1 + 4)).symm
        _ = 2 ^ (m1 + 5) := rfl
    rw [hpow5] at hcnt
    have hbal_v := hBal v (List.mem_cons_self ..)
    rw [countPre_eq_cntRange] at hbal_v
    have heq16 : evalPlanes (countPreHalf mkPlanes P m1 v act (2 ^ (m1 + 4))) idx = 16 :=
      hcnt.trans hbal_v
    have hnact : (Nat.land act (eqConstMask (countPreHalf mkPlanes P m1 v act (1 <<< (m1 + 4))) 16 (m1 + 6))).testBit idx = true := by
      rw [hsh, nat_land_eq, Nat.testBit_and, hact, Bool.true_and,
          eqConstMask_testBit _ 16 (m1 + 6) idx hidx, heq16]
      simp
    exact ih _ hnact (fun w hw => hBal w (List.mem_cons_of_mem _ hw))

private theorem checkSurvList_sound {P act idx : Nat} {es : List SurvEntry}
    (hidx : idx < 16384) (hact : act.testBit idx = true)
    (hchk : checkSurvList P act es = true) :
    (∃ v, v < 16 ∧ badB4SWAR (buildTTFast P idx) v = true) ∨
    (∃ w1 w2, checkRefWit (buildTTFast P idx) w1 = true ∧
              checkRefWit (conjTTFast (buildTTFast P idx)) w2 = true) := by
  induction es generalizing act with
  | nil =>
    unfold checkSurvList at hchk
    have hz : act = 0 := beq_iff_eq.mp hchk
    rw [hz, zero_testBit_false] at hact; cases hact
  | cons e rest ih =>
    unfold checkSurvList at hchk
    cases e with
    | b4 j v =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases hje : j = idx
      · subst hje; exact Or.inl ⟨v, hchk.1.1.2, hchk.1.2⟩
      · have hpres : (act &&& (all14 ^^^ (1 <<< j))).testBit idx = true := by
          rw [Nat.testBit_and, Nat.testBit_xor, all14_testBit hidx,
              Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
              show decide (j = idx) = false by simp [hje], hact]
          rfl
        exact ih hpres hchk.2
    | rw j w1 w2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      by_cases hje : j = idx
      · subst hje; exact Or.inr ⟨w1, w2, hchk.1.1.2, hchk.1.2⟩
      · have hpres : (act &&& (all14 ^^^ (1 <<< j))).testBit idx = true := by
          rw [Nat.testBit_and, Nat.testBit_xor, all14_testBit hidx,
              Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
              show decide (j = idx) = false by simp [hje], hact]
          rfl
        exact ih hpres hchk.2

private theorem runOneCert_sound (Xi : (Fin 5 → Bool) → Bool)
    (h0 : Xi (fun _ => false) = false) (hDeg : HasDegreeAtMost 3 5 Xi)
    (hMS : MinimalSpan (by omega : 1 ≤ 5) Xi) (hnRP : ¬ IsRightPermutive 5 Xi)
    (hBal : ∀ m v, 1 ≤ m → m ≤ 5 → v < 2 ^ m → countPre m 31 (packRule 5 Xi) v (2 ^ (m + 4)) = 16)
    (hDiam1 : ∀ l r, checkDiamond 1 (packRule 5 Xi) l r 0 1 = true → False)
    {es : List SurvEntry}
    (hrun : runOneCert mkPlanes
      (packBitsFrom 0 16 (fun z => xor ((packRule 5 Xi).testBit (2 * z)) ((packRule 5 Xi).testBit (1 + 2 * z))))
      es = true) :
    ∃ w1 w2, checkRefWit (packRule 5 Xi) w1 = true ∧
             checkRefWit (conjTTFast (packRule 5 Xi)) w2 = true := by
  let tt := packRule 5 Xi
  let P := packBitsFrom 0 16 (fun z => xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)))
  let idx := packBitsFrom 0 14 (fun b => tt.testBit (2 * (b + 1)))
  have ⟨hidx_lt, hbuild⟩ := buildTTFast_eq_packRule Xi h0 hDeg
  have hact0 : (Nat.land (depOr mkPlanes P 16) (notRPOr mkPlanes P 16)).testBit idx = true := by
    change (depOr mkPlanes P 16 &&& notRPOr mkPlanes P 16).testBit idx = true
    rw [Nat.testBit_and, depOr_testBit_of_ms Xi h0 hDeg hMS,
        notRPOr_testBit_of_notRP Xi h0 hDeg hnRP]; rfl
  have hact1 : (Nat.land (Nat.land (depOr mkPlanes P 16) (notRPOr mkPlanes P 16))
      (Nat.xor all14 (diam1All mkPlanes P 8))).testBit idx = true := by
    change (Nat.land (depOr mkPlanes P 16) (notRPOr mkPlanes P 16) &&&
      (all14 ^^^ diam1All mkPlanes P 8)).testBit idx = true
    rw [Nat.testBit_and, hact0, Nat.testBit_xor, all14_testBit hidx_lt,
        diam1All_false_of_no_diam1 Xi h0 hDeg hDiam1]; rfl
  have hact2 := filterBalHalf_testBit Xi h0 hDeg 0 (by omega) [1] _ hact1
    (fun v hv => by simp at hv; subst hv; exact hBal 1 1 (by omega) (by omega) (by decide))
  have hact3 := filterBalHalf_testBit Xi h0 hDeg 1 (by omega) [3] _ hact2
    (fun v hv => by simp at hv; subst hv; exact hBal 2 3 (by omega) (by omega) (by decide))
  have hact4 := filterBalHalf_testBit Xi h0 hDeg 2 (by omega) [7, 5] _ hact3
    (fun v hv => by
      simp at hv; rcases hv with rfl | rfl
      · exact hBal 3 7 (by omega) (by omega) (by decide)
      · exact hBal 3 5 (by omega) (by omega) (by decide))
  unfold runOneCert at hrun; dsimp only at hrun
  rcases checkSurvList_sound hidx_lt hact4 hrun with ⟨v, hv, hbad⟩ | ⟨w1, w2, hw1, hw2⟩
  · rw [hbuild] at hbad
    exact False.elim (badB4SWAR_sound (packRule_lt 5 Xi) hv hbad (hBal 4 v (by omega) (by omega) hv))
  · rw [hbuild] at hw1 hw2
    exact ⟨w1, w2, hw1, hw2⟩

private theorem forceNat_eq (x : Nat) (k : Nat → Bool) : forceNat x k = k x := by
  cases x <;> rfl

private theorem allStage1Cert_eq (es : List (Nat × List SurvEntry)) :
    allStage1Cert es = allCertGo mkPlanes es := by
  unfold allStage1Cert mkPlanes
  simp only [forceNat_eq]

private theorem allCertGo_append (pl : Planes) (a b : List (Nat × List SurvEntry)) :
    allCertGo pl (a ++ b) = (allCertGo pl a && allCertGo pl b) := by
  induction a with
  | nil => simp [allCertGo]
  | cons x xs ih =>
    simp only [List.cons_append, allCertGo, ih, Bool.and_assoc]

private theorem mem_append_eight {α : Type} {x : α}
    {l0 l1 l2 l3 l4 l5 l6 l7 : List α}
    (h : x ∈ l0 ++ l1 ++ l2 ++ l3 ++ l4 ++ l5 ++ l6 ++ l7) :
    x ∈ l0 ∨ x ∈ l1 ∨ x ∈ l2 ∨ x ∈ l3 ∨ x ∈ l4 ∨ x ∈ l5 ∨ x ∈ l6 ∨ x ∈ l7 := by
  simp only [List.mem_append] at h
  rcases h with ((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))))

private theorem allStage1Cert_mem {xs : List (Nat × List SurvEntry)}
    (hok : allStage1Cert xs = true) {c : Nat} (hmem : c ∈ xs.map Prod.fst) :
    ∃ es, runOneCert mkPlanes (quadPMask c) es = true := by
  rw [allStage1Cert_eq] at hok
  rcases List.mem_map.mp hmem with ⟨e, he, hfc⟩
  have hgo : ∀ ys, allCertGo mkPlanes ys = true → ∀ y ∈ ys,
      runOneCert mkPlanes (quadPMask y.1) y.2 = true := by
    intro ys; induction ys with
    | nil => intro _ _ hy; cases hy
    | cons a as ih =>
      intro ha y hy
      unfold allCertGo at ha; rw [Bool.and_eq_true] at ha
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact ha.1
      · exact ih ha.2 y hrest
  exact ⟨e.2, hfc ▸ hgo xs hok e he⟩

private theorem testBit_sub_two_pow_ne {m x c : Nat}
    (hx : m.testBit x = true) (hcx : c ≠ x) :
    (m - 2 ^ x).testBit c = m.testBit c := by
  induction x generalizing m c with
  | zero =>
    rw [Nat.pow_zero]
    have hm1 : m % 2 = 1 := by rw [Nat.testBit_zero] at hx; exact of_decide_eq_true hx
    cases c with
    | zero => exact absurd rfl hcx
    | succ c' =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (m - 1) / 2 = m / 2 := by omega
      rw [hdiv]
  | succ x ih =>
    have hpow : 2 ^ (x + 1) = 2 * 2 ^ x := by rw [Nat.pow_succ, Nat.mul_comm]
    have hge : 2 ^ (x + 1) ≤ m := by
      apply Nat.le_of_not_lt; intro hlt
      rw [Nat.testBit_lt_two_pow hlt] at hx; cases hx
    rw [Nat.testBit_succ] at hx
    cases c with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have : (m - 2 ^ (x + 1)) % 2 = m % 2 := by rw [hpow]; omega
      rw [this]
    | succ c' =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (m - 2 ^ (x + 1)) / 2 = m / 2 - 2 ^ x := by
        rw [hpow] at hge ⊢; omega
      rw [hdiv]
      exact ih hx (by omega)

private theorem testBit_sub_one_shiftLeft_ne {m x c : Nat}
    (hx : m.testBit x = true) (hcx : c ≠ x) :
    (m - (1 <<< x)).testBit c = m.testBit c := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact testBit_sub_two_pow_ne hx hcx

private theorem clearBits_mem {m : Nat} {cs : List Nat}
    (h : clearBits m cs = 0) {c : Nat} (hc : m.testBit c = true) : c ∈ cs := by
  induction cs generalizing m with
  | nil =>
    unfold clearBits at h; rw [h, zero_testBit_false] at hc; cases hc
  | cons x xs ih =>
    unfold clearBits at h
    by_cases hcx : x = c
    · subst hcx; exact List.mem_cons_self ..
    · apply List.mem_cons_of_mem _ (ih h ?_)
      split
      · rename_i hbx
        rw [bit16_eq_testBit] at hbx
        rwa [testBit_sub_one_shiftLeft_ne hbx (Ne.symm hcx)]
      · exact hc

private theorem stage0_mem_sound {c : Nat} (hc : stage0Mask.testBit c = true) :
    ∃ e ∈ stage0AllData, e.1 = c ∧ verifyW120 (quadPMask c) e.2.1 e.2.2.1 e.2.2.2 = true := by
  have hmem := clearBits_mem stage0Mask_covered hc
  rcases List.mem_map.mp hmem with ⟨e, he, hfc⟩
  have hok : ∀ xs, allStage0 xs = true → ∀ x ∈ xs,
      verifyW120 (quadPMask x.1) x.2.1 x.2.2.1 x.2.2.2 = true := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
      intro ha x hx
      unfold allStage0 at ha; rw [Bool.and_eq_true] at ha
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact ha.1
      · exact ih ha.2 x hrest
  exact ⟨e, he, hfc, hfc ▸ hok stage0AllData stage0All_ok e he⟩

private theorem stage1_mem_sound {c : Nat} (hc : stage1Mask.testBit c = true) :
    ∃ es, runOneCert mkPlanes (quadPMask c) es = true := by
  rcases mem_append_eight (clearBits_mem stage1Mask_covered hc) with
    h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact allStage1Cert_mem Rule30Certificates.WidthFiveFactorsP0.page_ok h0
  · exact allStage1Cert_mem Rule30Certificates.WidthFiveFactorsP1.page_ok h1
  · exact allStage1Cert_mem Rule30Certificates.WidthFiveFactorsP2.page_ok h2
  · exact allStage1Cert_mem Rule30Certificates.WidthFiveFactorsP3.page_ok h3
  · exact allStage1Cert_mem Rule30Certificates.WidthFiveFactorsP4.page_ok h4
  · exact allStage1Cert_mem Rule30Certificates.WidthFiveFactorsP5.page_ok h5
  · exact allStage1Cert_mem Rule30Certificates.WidthFiveFactorsP6.page_ok h6
  · exact allStage1Cert_mem Rule30Certificates.WidthFiveFactorsP7.page_ok h7

private theorem canon_covered {c : Nat} (hc2 : 2 ≤ c) (hc : c < 2048) :
    let cm := min c (conjIdx c)
    stage0Mask.testBit cm = true ∨ stage1Mask.testBit cm = true := by
  have h := List.all_eq_true.mp canon_cov_all c (List.mem_range.mpr hc)
  have hnotlt : decide (c < 2) = false := by simp; omega
  rw [hnotlt, Bool.false_or, Bool.or_eq_true, bit16_eq_testBit, bit16_eq_testBit] at h
  exact h

private def rulePMask (Xi : (Fin 5 → Bool) → Bool) : Nat :=
  packBitsFrom 0 16 (fun z =>
    xor ((packRule 5 Xi).testBit (2 * z)) ((packRule 5 Xi).testBit (1 + 2 * z)))

private theorem pMask_quadIdxOf_spec (Xi : (Fin 5 → Bool) → Bool)
    (hDegx : HasDegreeAtMost 3 5 Xi) :
    rulePMask Xi < 65536 ∧
    quadPMask (quadIdxOf (rulePMask Xi)) = rulePMask Xi ∧
    quadIdxOf (rulePMask Xi) < 2048 := by
  let tt := packRule 5 Xi
  have hp_lt : rulePMask Xi < 65536 := packBitsFrom_lt 0 16 _
  have hp_bit : ∀ z, z < 16 → (rulePMask Xi).testBit z =
      xor (tt.testBit (2 * z)) (tt.testBit (1 + 2 * z)) := by
    intro z hz; unfold rulePMask; rw [packBitsFrom_testBit 0 16 _ z hz, Nat.zero_add]
  have hd_dist : ∀ (a b c e : Fin 5), a.val ≠ b.val → a.val ≠ c.val → a.val ≠ e.val →
      b.val ≠ c.val → b.val ≠ e.val → c.val ≠ e.val → DistinctList [a, b, c, e] :=
    fun a b c e hab hac hae hbc hbe hce =>
      .cons (by simp [Fin.ne_of_val_ne hab, Fin.ne_of_val_ne hac, Fin.ne_of_val_ne hae])
        (.cons (by simp [Fin.ne_of_val_ne hbc, Fin.ne_of_val_ne hbe])
          (.cons (by simp [Fin.ne_of_val_ne hce]) (.cons (by simp) .nil)))
  have hpf0 : packFin 5 (fun _ => false) = 0 := by decide +kernel
  have hpf4 : packFin 5 (fun j : Fin 5 => decide (j.val = 4)) = 16 := by decide +kernel
  have h7_raw := deriv_zero_subcube4 Xi ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    (hd_dist _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (fun _ => false) hDegx
  have h11_raw := deriv_zero_subcube4 Xi ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩
    (hd_dist _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (fun _ => false) hDegx
  have h13_raw := deriv_zero_subcube4 Xi ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
    (hd_dist _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (fun _ => false) hDegx
  have h14_raw := deriv_zero_subcube4 Xi ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
    (hd_dist _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) (fun _ => false) hDegx
  have h15_raw := deriv_zero_subcube4 Xi ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩
    (hd_dist _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
    (fun j => decide (j.val = 4)) hDegx
  dsimp only at h7_raw h11_raw h13_raw h14_raw h15_raw
  rw [hpf0] at h7_raw h11_raw h13_raw h14_raw; rw [hpf4] at h15_raw
  have hl : ∀ x0 x1 x2 x3 : Bool,
      xor (xor x0 x2) (xor x1 x3) = xor (xor x0 x1) (xor x2 x3) := by
    intro x0 x1 x2 x3; cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> rfl
  have hx_norm16 : ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 : Bool),
      xor a0 (xor a8 (xor a4 (xor a12 (xor a2 (xor a10 (xor a6 (xor a14
        (xor a1 (xor a9 (xor a5 (xor a13 (xor a3 (xor a11 (xor a7 a15)))))))))))))) =
      xor (xor a0 a1) (xor (xor a2 a3) (xor (xor a4 a5) (xor (xor a6 a7)
        (xor (xor a8 a9) (xor (xor a10 a11) (xor (xor a12 a13) (xor a14 a15))))))) := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    have hL : xor a0 (xor a8 (xor a4 (xor a12 (xor a2 (xor a10 (xor a6 (xor a14
        (xor a1 (xor a9 (xor a5 (xor a13 (xor a3 (xor a11 (xor a7 a15)))))))))))))) =
        xor (xor (xor (xor a0 a8) (xor a4 a12)) (xor (xor a1 a9) (xor a5 a13)))
            (xor (xor (xor a2 a10) (xor a6 a14)) (xor (xor a3 a11) (xor a7 a15))) := by
      calc xor a0 (xor a8 (xor a4 (xor a12 (xor a2 (xor a10 (xor a6 (xor a14
            (xor a1 (xor a9 (xor a5 (xor a13 (xor a3 (xor a11 (xor a7 a15))))))))))))))
          = xor (xor (xor (xor a0 a8) (xor a4 a12)) (xor (xor a2 a10) (xor a6 a14)))
                (xor (xor (xor a1 a9) (xor a5 a13)) (xor (xor a3 a11) (xor a7 a15))) := by
              simp only [Bool.xor_assoc]
        _ = _ := hl _ _ _ _
    have hR : xor (xor a0 a1) (xor (xor a2 a3) (xor (xor a4 a5) (xor (xor a6 a7)
        (xor (xor a8 a9) (xor (xor a10 a11) (xor (xor a12 a13) (xor a14 a15))))))) =
        xor (xor (xor (xor a0 a8) (xor a4 a12)) (xor (xor a1 a9) (xor a5 a13)))
            (xor (xor (xor a2 a10) (xor a6 a14)) (xor (xor a3 a11) (xor a7 a15))) := by
      calc xor (xor a0 a1) (xor (xor a2 a3) (xor (xor a4 a5) (xor (xor a6 a7)
            (xor (xor a8 a9) (xor (xor a10 a11) (xor (xor a12 a13) (xor a14 a15)))))))
          = xor (xor (xor (xor a0 a1) (xor a2 a3)) (xor (xor a4 a5) (xor a6 a7)))
                (xor (xor (xor a8 a9) (xor a10 a11)) (xor (xor a12 a13) (xor a14 a15))) := by
              simp only [Bool.xor_assoc]
        _ = xor (xor (xor (xor a0 a1) (xor a4 a5)) (xor (xor a2 a3) (xor a6 a7)))
                (xor (xor (xor a8 a9) (xor a12 a13)) (xor (xor a10 a11) (xor a14 a15))) := by
              rw [hl (xor a0 a1) (xor a4 a5) (xor a2 a3) (xor a6 a7),
                  hl (xor a8 a9) (xor a12 a13) (xor a10 a11) (xor a14 a15)]
        _ = xor (xor (xor (xor a0 a1) (xor a4 a5)) (xor (xor a8 a9) (xor a12 a13)))
                (xor (xor (xor a2 a3) (xor a6 a7)) (xor (xor a10 a11) (xor a14 a15))) := hl _ _ _ _
        _ = xor (xor (xor (xor a0 a1) (xor a8 a9)) (xor (xor a4 a5) (xor a12 a13)))
                (xor (xor (xor a2 a3) (xor a10 a11)) (xor (xor a6 a7) (xor a14 a15))) := by
              rw [hl (xor a0 a1) (xor a8 a9) (xor a4 a5) (xor a12 a13),
                  hl (xor a2 a3) (xor a10 a11) (xor a6 a7) (xor a14 a15)]
        _ = xor (xor (xor (xor a0 a8) (xor a1 a9)) (xor (xor a4 a12) (xor a5 a13)))
                (xor (xor (xor a2 a10) (xor a3 a11)) (xor (xor a6 a14) (xor a7 a15))) := by
              rw [hl a0 a8 a1 a9, hl a4 a12 a5 a13, hl a2 a10 a3 a11, hl a6 a14 a7 a15]
        _ = _ := by
              rw [hl (xor a0 a8) (xor a4 a12) (xor a1 a9) (xor a5 a13),
                  hl (xor a2 a10) (xor a6 a14) (xor a3 a11) (xor a7 a15)]
    rw [hL, hR]
  have hpair_zero : ∀ (i0 i1 i2 i3 i4 i5 i6 i7 : Nat),
      i0 < 16 → i1 < 16 → i2 < 16 → i3 < 16 → i4 < 16 → i5 < 16 → i6 < 16 → i7 < 16 →
      xor (tt.testBit (2 * i0)) (xor (tt.testBit (2 * i4)) (xor (tt.testBit (2 * i2))
      (xor (tt.testBit (2 * i6)) (xor (tt.testBit (2 * i1)) (xor (tt.testBit (2 * i5))
      (xor (tt.testBit (2 * i3)) (xor (tt.testBit (2 * i7))
      (xor (tt.testBit (1 + 2 * i0)) (xor (tt.testBit (1 + 2 * i4)) (xor (tt.testBit (1 + 2 * i2))
      (xor (tt.testBit (1 + 2 * i6)) (xor (tt.testBit (1 + 2 * i1)) (xor (tt.testBit (1 + 2 * i5))
      (xor (tt.testBit (1 + 2 * i3)) (tt.testBit (1 + 2 * i7)))))))))))))))) = false →
      xor ((rulePMask Xi).testBit i0) (xor ((rulePMask Xi).testBit i1) (xor ((rulePMask Xi).testBit i2)
      (xor ((rulePMask Xi).testBit i3) (xor ((rulePMask Xi).testBit i4) (xor ((rulePMask Xi).testBit i5)
      (xor ((rulePMask Xi).testBit i6) ((rulePMask Xi).testBit i7))))))) = false := by
    intro i0 i1 i2 i3 i4 i5 i6 i7 hi0 hi1 hi2 hi3 hi4 hi5 hi6 hi7 h
    rw [hp_bit i0 hi0, hp_bit i1 hi1, hp_bit i2 hi2, hp_bit i3 hi3,
        hp_bit i4 hi4, hp_bit i5 hi5, hp_bit i6 hi6, hp_bit i7 hi7, ← hx_norm16]
    exact h
  exact ⟨hp_lt, quadPMask_quadIdxOf (rulePMask Xi) hp_lt
    (hpair_zero 0 1 2 3 4 5 6 7 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) h7_raw)
    (hpair_zero 0 1 2 3 8 9 10 11 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) h11_raw)
    (hpair_zero 0 1 4 5 8 9 12 13 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) h13_raw)
    (hpair_zero 0 2 4 6 8 10 12 14 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) h14_raw)
    (hpair_zero 8 9 10 11 12 13 14 15 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) h15_raw)⟩

/-- No minimal-span width-5 Boolean rule of ANF degree at most 3 that is neither left-permutive
nor right-permutive satisfies `Exact 1 5 k d` for any lag `k ≥ 1` and spatial shift `d : Int`. -/
theorem width_five_nonpermutive_cubic_not_exact
    (k : Nat) (d : Int) (hk : 1 ≤ k)
    (Phi : (Fin 5 → Bool) → Bool)
    (hMS : MinimalSpan (by omega : 1 ≤ 5) Phi)
    (hDeg : HasDegreeAtMost 3 5 Phi)
    (hNotLP : ¬ IsLeftPermutive 5 Phi)
    (hNotRP : ¬ IsRightPermutive 5 Phi) :
    ¬ Exact 1 5 k d (fun l => Phi (fun j => l.getD j.val false)) := by
  have hEven : ∀ (Psi : (Fin 5 → Bool) → Bool),
      Psi (fun _ => false) = false →
      MinimalSpan (by omega : 1 ≤ 5) Psi →
      HasDegreeAtMost 3 5 Psi →
      ¬ IsLeftPermutive 5 Psi →
      ¬ IsRightPermutive 5 Psi →
      ¬ Exact 1 5 k d (fun l => Psi (fun j => l.getD j.val false)) := by
    intro Psi h0 hMSp hDegp hnLP hnRP hExp
    have ⟨hp_lt, hcp, hclt⟩ := pMask_quadIdxOf_spec Psi hDegp
    have hpMask_ex : ∃ pm, pm = rulePMask Psi := ⟨rulePMask Psi, rfl⟩
    obtain ⟨pMask, hpMask_def⟩ := hpMask_ex
    rw [← hpMask_def] at hp_lt hcp hclt
    have hc_ex : ∃ cv, cv = quadIdxOf pMask := ⟨quadIdxOf pMask, rfl⟩
    obtain ⟨c, hc_def⟩ := hc_ex
    rw [← hc_def] at hcp hclt
    have hp_bit : ∀ z, z < 16 → pMask.testBit z =
        xor ((packRule 5 Psi).testBit (2 * z)) ((packRule 5 Psi).testBit (1 + 2 * z)) := by
      intro z hz; rw [hpMask_def]; unfold rulePMask
      rw [packBitsFrom_testBit 0 16 _ z hz, Nat.zero_add]
    have hc_ge2 : 2 ≤ c := by
      by_cases hc0 : c = 0
      · exfalso
        have hp0 : pMask = 0 := by rw [← hcp, hc0]; decide +kernel
        obtain ⟨u1, u2, hag, hne⟩ := hMSp.1
        have hp_zero : ∀ z, z < 16 → (packRule 5 Psi).testBit (2 * z) = (packRule 5 Psi).testBit (1 + 2 * z) := by
          intro z hz; have e := hp_bit z hz; rw [hp0, zero_testBit_false] at e
          cases h1 : (packRule 5 Psi).testBit (2 * z) <;>
            cases h2 : (packRule 5 Psi).testBit (1 + 2 * z) <;>
            rw [h1, h2] at e <;> first | rfl | cases e
        have hdiv : packFin 5 u1 / 2 = packFin 5 u2 / 2 := by
          apply Nat.eq_of_testBit_eq; intro j
          rw [← Nat.testBit_succ, ← Nat.testBit_succ]
          by_cases hj : j + 1 < 5
          · rw [packFin_testBit 5 u1 ⟨j + 1, hj⟩, packFin_testBit 5 u2 ⟨j + 1, hj⟩]
            exact hag ⟨j + 1, hj⟩ (by dsimp only; omega)
          · have hge : 2 ^ 5 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt 5 u1) hge),
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt 5 u2) hge)]
        have hz_lt : packFin 5 u1 / 2 < 16 := by have := packFin_lt 5 u1; omega
        have heq_t : (packRule 5 Psi).testBit (packFin 5 u1) = (packRule 5 Psi).testBit (packFin 5 u2) := by
          have hd1 := Nat.div_add_mod (packFin 5 u1) 2; have hd2 := Nat.div_add_mod (packFin 5 u2) 2
          have hr1 : packFin 5 u1 % 2 = 0 ∨ packFin 5 u1 % 2 = 1 := by omega
          have hr2 : packFin 5 u2 % 2 = 0 ∨ packFin 5 u2 % 2 = 1 := by omega
          have hpz := hp_zero (packFin 5 u1 / 2) hz_lt
          rcases hr1 with r1 | r1 <;> rcases hr2 with r2 | r2
          · congr 1; omega
          · rw [show packFin 5 u1 = 2 * (packFin 5 u1 / 2) by omega,
                show packFin 5 u2 = 1 + 2 * (packFin 5 u1 / 2) by omega]; exact hpz
          · rw [show packFin 5 u1 = 1 + 2 * (packFin 5 u1 / 2) by omega,
                show packFin 5 u2 = 2 * (packFin 5 u1 / 2) by omega]; exact hpz.symm
          · congr 1; omega
        have e1 := testBit_packRule_of_lt Psi (packFin 5 u1) (packFin_lt 5 u1)
        have e2 := testBit_packRule_of_lt Psi (packFin 5 u2) (packFin_lt 5 u2)
        rw [show (fun j : Fin 5 => (packFin 5 u1).testBit j.val) = u1 from funext (packFin_testBit 5 u1)] at e1
        rw [show (fun j : Fin 5 => (packFin 5 u2).testBit j.val) = u2 from funext (packFin_testBit 5 u2)] at e2
        exact hne (e1.symm.trans (heq_t.trans e2))
      · by_cases hc1 : c = 1
        · exfalso
          have hpf_all : pMask = 0xffff := by rw [← hcp, hc1]; decide +kernel
          apply hnLP; refine ⟨by omega, fun u1 u2 hag hne0 => ?_⟩
          have hdiv : packFin 5 u1 / 2 = packFin 5 u2 / 2 := by
            apply Nat.eq_of_testBit_eq; intro j
            rw [← Nat.testBit_succ, ← Nat.testBit_succ]
            by_cases hj : j + 1 < 5
            · rw [packFin_testBit 5 u1 ⟨j + 1, hj⟩, packFin_testBit 5 u2 ⟨j + 1, hj⟩]
              exact hag ⟨j + 1, hj⟩ (by dsimp only; omega)
            · have hge : 2 ^ 5 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt 5 u1) hge),
                  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (packFin_lt 5 u2) hge)]
          have hz_lt : packFin 5 u1 / 2 < 16 := by have := packFin_lt 5 u1; omega
          have hne_z : (packRule 5 Psi).testBit (2 * (packFin 5 u1 / 2)) ≠
              (packRule 5 Psi).testBit (1 + 2 * (packFin 5 u1 / 2)) := by
            have e := hp_bit (packFin 5 u1 / 2) hz_lt
            rw [hpf_all, show (0xffff : Nat) = 2 ^ 16 - 1 by decide, Nat.testBit_two_pow_sub_one] at e
            simp only [hz_lt, decide_true] at e
            exact bool_xor_eq_true.mp e.symm
          have e1 := testBit_packRule_of_lt Psi (packFin 5 u1) (packFin_lt 5 u1)
          have e2 := testBit_packRule_of_lt Psi (packFin 5 u2) (packFin_lt 5 u2)
          rw [show (fun j : Fin 5 => (packFin 5 u1).testBit j.val) = u1 from funext (packFin_testBit 5 u1)] at e1
          rw [show (fun j : Fin 5 => (packFin 5 u2).testBit j.val) = u2 from funext (packFin_testBit 5 u2)] at e2
          rw [← e1, ← e2]
          have hd1 := Nat.div_add_mod (packFin 5 u1) 2; have hd2 := Nat.div_add_mod (packFin 5 u2) 2
          have hb0_1 : (packFin 5 u1).testBit 0 = u1 ⟨0, by omega⟩ := packFin_testBit 5 u1 ⟨0, by omega⟩
          have hb0_2 : (packFin 5 u2).testBit 0 = u2 ⟨0, by omega⟩ := packFin_testBit 5 u2 ⟨0, by omega⟩
          rw [Nat.testBit_zero] at hb0_1 hb0_2
          have hr1 : packFin 5 u1 % 2 = 0 ∨ packFin 5 u1 % 2 = 1 := by omega
          have hr2 : packFin 5 u2 % 2 = 0 ∨ packFin 5 u2 % 2 = 1 := by omega
          rcases hr1 with r1 | r1 <;> rcases hr2 with r2 | r2
          · simp [r1, r2] at hb0_1 hb0_2; exact False.elim (hne0 (hb0_1.trans hb0_2.symm))
          · rw [show packFin 5 u1 = 2 * (packFin 5 u1 / 2) by omega,
                show packFin 5 u2 = 1 + 2 * (packFin 5 u1 / 2) by omega]; exact hne_z
          · rw [show packFin 5 u1 = 1 + 2 * (packFin 5 u1 / 2) by omega,
                show packFin 5 u2 = 2 * (packFin 5 u1 / 2) by omega]; exact hne_z.symm
          · simp [r1, r2] at hb0_1 hb0_2; exact False.elim (hne0 (hb0_1.trans hb0_2.symm))
        · omega
    have hLC_psi : ∀ x y : Int → Bool, PiB 1 Psi x = PiB 1 Psi y →
        (∃ b : Int, ∀ i : Int, b ≤ i → x i = y i) → x = y := by
      intro x y hEq ⟨b, hb⟩
      have hSame : Same 1 5 (fun l => Psi (fun j => l.getD j.val false)) x y := by
        intro q
        have h := congrFun hEq q
        rw [← piB_one_eq_ruleList Psi x q, ← piB_one_eq_ruleList Psi y q] at h
        simpa [show q * ((1 : Nat) : Int) = q by omega] using h
      exact Rule30OverlappingFactors.left_closing (by omega) (by omega) hExp
        (nonconstant_of_minimalSpan (by omega) Psi hMSp) hSame b hb
    have hcov := canon_covered hc_ge2 hclt
    dsimp only at hcov
    by_cases hcan : c ≤ conjIdx c
    · rw [Nat.min_eq_left hcan] at hcov
      rcases hcov with h0m | h1m
      · obtain ⟨e, _, _, hv⟩ := stage0_mem_sound h0m
        rw [hcp] at hv
        exact verifyW120_not_leftClosing Psi (fun z hz => by rw [bit16_eq_testBit]; exact hp_bit z hz) hv hLC_psi
      · obtain ⟨es, hrun⟩ := stage1_mem_sound h1m
        rw [hcp, hpMask_def] at hrun; unfold rulePMask at hrun
        obtain ⟨w1, _, hw1, _⟩ := runOneCert_sound Psi h0 hDegp hMSp hnRP
          (fun m v hm _ hv => countPre_five_of_exact Psi hk hMSp hExp hm hv)
          (fun l r hl => checkDiamond_refutes_exact hk Psi hMSp l r 0 1 hl hExp)
          hrun
        exact checkRefWit_refutes_exact hk Psi hMSp w1 hw1 hExp
    · rw [Nat.min_eq_right (by omega : conjIdx c ≤ c)] at hcov
      let Psi' := conjRule Psi
      have hcp' : quadPMask (conjIdx c) = conjPMask pMask := by
        unfold conjIdx; rw [hcp]
        have ⟨_, h1, _⟩ := pMask_quadIdxOf_spec Psi' (conjRule_degree Psi hDegp)
        have heq : rulePMask Psi' = conjPMask pMask := by
          rw [hpMask_def]; exact conjRule_pMask_eq Psi
        rw [heq] at h1; exact h1
      have hp_lt' : conjPMask pMask < 65536 := by
        rw [conjPMask_eq_pack]; exact packBitsFrom_lt 0 16 _
      have hp_bit' : ∀ z, z < 16 → (conjPMask pMask).testBit z =
          xor ((packRule 5 Psi').testBit (2 * z)) ((packRule 5 Psi').testBit (1 + 2 * z)) := by
        intro z hz
        rw [hpMask_def]
        unfold rulePMask
        rw [← conjRule_pMask_eq Psi, packBitsFrom_testBit 0 16 _ z hz, Nat.zero_add]
      rcases hcov with h0m | h1m
      · obtain ⟨e, _, _, hv⟩ := stage0_mem_sound h0m
        rw [hcp'] at hv
        exact verifyW120_not_leftClosing Psi' (fun z hz => by rw [bit16_eq_testBit]; exact hp_bit' z hz) hv
          (conjRule_leftClosing Psi hLC_psi)
      · obtain ⟨es, hrun⟩ := stage1_mem_sound h1m
        rw [hcp', hpMask_def] at hrun; unfold rulePMask at hrun; rw [← conjRule_pMask_eq Psi] at hrun
        obtain ⟨_, w2, _, hw2⟩ := runOneCert_sound Psi' (conjRule_zero Psi)
          (conjRule_degree Psi hDegp) (conjRule_minimalSpan Psi hMSp)
          (conjRule_notRP Psi hnRP)
          (fun m v hm _ hv => conjRule_countPre Psi hk hMSp hExp hm hv)
          (fun l r hl => conjRule_checkDiamond_refutes hk Psi hMSp hExp l r 0 1 hl)
          hrun
        have htt0 : (packRule 5 Psi).testBit 0 = false := by
          have e := testBit_packRule_of_lt Psi 0 (by decide); simpa [h0] using e
        rw [conjTTFast_eq_conjTT, packRule_conjRule Psi,
            conjTT_invol _ (packRule_lt 5 Psi) htt0] at hw2
        exact checkRefWit_refutes_exact hk Psi hMSp w2 hw2 hExp
  cases h0 : Phi (fun _ => false)
  · exact hEven Phi h0 hMS hDeg hNotLP hNotRP
  · have ⟨hm, hl, hr, he⟩ := negRule_properties (k := k) (d := d) (by omega) Phi
    have hd' : HasDegreeAtMost 3 5 (fun u => !(Phi u)) := by
      intro coords hdist hlen u
      have hne : coords ≠ [] := by intro hc; rw [hc] at hlen; simp at hlen
      have hnot : (fun v : Fin 5 → Bool => !(Phi v)) = (fun v => xor (Phi v) true) := by
        funext v; cases Phi v <;> rfl
      rw [hnot, Rule30CubicFactors.iterBoolDeriv_xor_const 5 coords hne Phi true u]
      exact hDeg coords hdist hlen u
    have hno := hEven (fun u => !(Phi u)) (by simp [h0]) (hm.mpr hMS) hd'
      (fun h => hNotLP (hl.mp h)) (fun h => hNotRP (hr.mp h))
    intro hEx; exact hno (he.mpr hEx)

/-- For every lag `k ≥ 1`, a minimal-span width-5 Boolean rule of ANF degree at most 3 admits a
local update on its unit-stride sliding-block image under `evol · k` if and only if it is one of
the two shifted two-step Rule 30 iterates `evolRule 2 q0`. -/
theorem width_five_cubic_all_lag_factor_classification
    (k : Nat) (hk : 1 ≤ k)
    (Phi : (Fin 5 → Bool) → Bool)
    (hMS : MinimalSpan (by omega : 1 ≤ 5) Phi)
    (hDeg : HasDegreeAtMost 3 5 Phi) :
    (∃ (r : Nat) (G : (Int → Bool) → (Int → Bool)),
      OriginLocal r G ∧ ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) ↔
      ∃ q0 : Bool, Phi = evolRule 2 q0 := by
  constructor
  · rintro ⟨r, G, hLoc, hFac⟩
    by_cases hPerm : IsLeftPermutive 5 Phi ∨ IsRightPermutive 5 Phi
    · obtain ⟨t, q0, _, hw_eq, hform⟩ :=
        permutive_all_lag_classification 5 k (by omega) hk Phi hMS hPerm r G hLoc hFac
      have ht2 : t = 2 := by omega
      subst ht2
      refine ⟨q0, funext fun u => ?_⟩
      let x : Int → Bool := fun p =>
        if h : 0 ≤ p ∧ p < 5 then u ⟨p.toNat, by omega⟩ else false
      have h0 := hform x 0
      have hpi0 : PiB 1 Phi x 0 = Phi u := by
        unfold PiB; congr 1; funext j; dsimp only [x]
        have hj : 0 ≤ ((1 : Nat) : Int) * 0 + (j.val : Int) ∧
            ((1 : Nat) : Int) * 0 + (j.val : Int) < 5 := by omega
        rw [dite_eq_left hj]; congr 1; exact Fin.ext (by dsimp only; omega)
      have hev := (shifted_iterate_le_two_is_cubic_factor 2 1 (by omega) q0).2.2.2.1 x 0
      have hpiev : PiB 1 (evolRule 2 q0) x 0 = evolRule 2 q0 u := by
        unfold PiB; congr 1; funext j; dsimp only [x]
        have hj : 0 ≤ ((1 : Nat) : Int) * 0 + (j.val : Int) ∧
            ((1 : Nat) : Int) * 0 + (j.val : Int) < 5 := by omega
        rw [dite_eq_left hj]; congr 1; exact Fin.ext (by dsimp only; omega)
      rw [hpi0] at h0
      rw [hpiev] at hev
      exact h0.trans hev.symm
    · exfalso
      have hNotLP : ¬ IsLeftPermutive 5 Phi := fun h => hPerm (Or.inl h)
      have hNotRP : ¬ IsRightPermutive 5 Phi := fun h => hPerm (Or.inr h)
      exact width_five_nonpermutive_cubic_not_exact k 0 hk Phi hMS hDeg hNotLP hNotRP
        (exact_of_local_factor Phi G hLoc hFac)
  · rintro ⟨q0, rfl⟩
    obtain ⟨_, _, _, _, G, hLoc, hFac⟩ :=
      shifted_iterate_le_two_is_cubic_factor 2 k (by omega) q0
    exact ⟨k, G, hLoc, hFac⟩

end Ruliology.CellularAutomata.Rule30WidthFiveFactors
