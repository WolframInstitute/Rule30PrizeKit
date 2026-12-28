module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone
public import Ruliology.CellularAutomata.Rule30AffineFactors
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30PermutiveFactors
public import Ruliology.CellularAutomata.Rule30QuadraticFactors
public import Ruliology.CellularAutomata.Rule30LinearComplexity
public import Ruliology.CellularAutomata.Rule30AlgebraicDegree
public import Ruliology.CellularAutomata.Rule30CubicFactors

/-!
# Asymmetric reversible marker-cascade factors and inverse-span rigidity for Rule 30

Structural theory of reversible Boolean sliding-block local factors of Rule 30
(`Rule30Realization.evol`) with strictly unequal forward and inverse minimal spans:

1. Finite-ring surjectivity and inverse-span rigidity (`shift_local_left_inv_imp_right_inv`,
   `reversible_left_inverse_width_ge`, `reversible_minimal_inverse_unique`,
   `asymmetric_reversible_not_shift_involutive`): every shift-commuting local map on `Int → Bool`
   with a shift-commuting local left inverse is also a right inverse; any minimal-span shifted
   local inverse of `PiB 1 Phi` minimizes width over all shifted local left inverses and is
   unique; and whenever minimal forward and inverse spans differ, `PiB 1 Phi` is not involutive
   up to any spatial shift.
2. Two-parameter marker-cascade family (`cascadeRule`, `cascadeInvRule`,
   `cascade_two_sided_inverse`): for every order `m ≥ 1`, spacing `s ≥ 1`, and offset `q0 : Bool`,
   `cascadeRule m s q0` on width `(m + 2) * s + 1` flips cell `s` when cell `0` is black and
   cells `s .. (r + 2) * s` (`1 ≤ r ≤ m`) form a constant run followed by `01`, and
   `cascadeInvRule m s q0` on width `(2 * m + 1) * s + 1` is its exact two-sided shifted local
   inverse at offset `(m + 1) * s`. At `m = 1` this recovers Patt's cubic reversible family on
   width `3 * s + 1`; at `m = 2, s = 1` it gives a width-5 quartic reversible rule with minimal
   inverse width 6.
3. Exact ANF degree, minimal inverse width, and factor properties (`cascade_exact_degree`,
   `cascade_exact_minimal_inverse_width`, `cascade_asymmetric_non_iterate_factor`): for every
   `m ≥ 1, s ≥ 1, q0 : Bool`, `cascadeRule m s q0` has minimal span and exact ANF degree `m + 2`,
   and `cascadeInvRule m s q0` is its unique minimal-span shifted local inverse (giving span gap
   `(m - 1) * s` in both directions). For `m ≥ 2`, `cascadeRule m s q0` is neither left- nor
   right-permutive, is not involutive up to any spatial shift, differs from every shifted Rule 30
   iterate, and is a local factor of `evol · k` at every lag `k`.
4. Filling the left-permutive even-degree gap (`all_degree_even_gap_filled_by_reversible_factors`):
   for every degree `d ≥ 3` and lag `k`, `cascadeRule (d - 2) 1 false` gives a contiguous
   width-`(d + 1)` minimal-span non-permutive reversible local factor of `evol · k` of exact ANF
   degree `d` and minimal local-inverse width `2 * d - 2`, complementing
   `Rule30CubicFactors.no_left_permutive_even_degree_ge_four`.

These results concern arbitrary bi-infinite Rule 30 configurations and make no claim about
Rule 30 Prize Problems 1, 2, or 3.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AsymmetricReversibleFactors
set_option Elab.async false
set_option autoImplicit false

open Ruliology.CellularAutomata.Rule30Realization (evol)
open Ruliology.CellularAutomata.Rule30LightCone (evol_flip_leftmost)
open Ruliology.CellularAutomata.Rule30AffineFactors (PiB MinimalSpan)
open Ruliology.CellularAutomata.Rule30CurtisHedlundShift (shiftCfg ShiftCommutes OriginLocal)
open Ruliology.CellularAutomata.Rule30PermutiveFactors (IsLeftPermutive IsRightPermutive)
open Ruliology.CellularAutomata.Rule30QuadraticFactors
  (flipAtFin boolDeriv flipAtFin_comm boolDeriv_comm)
open Ruliology.CellularAutomata.Rule30LinearComplexity (DistinctList)
open Ruliology.CellularAutomata.Rule30CubicFactors
  (iterBoolDeriv HasDegreeAtMost reversible_is_local_factor
   local_at_site shiftCommutes_comp originLocal_comp piB_one_shiftCommutes
   piB_one_originLocal distinctList_map_inj boolDeriv_xor iterBoolDeriv_xor
   iterBoolDeriv_const iterBoolDeriv_xor_const iterBoolDeriv_zero_of_indep)

/-! ## Section 1: Finite-ring surjectivity and inverse-span rigidity -/

private theorem inj_surj_fin : ∀ {M : Nat} (f : Fin M → Fin M),
    (∀ a b, f a = f b → a = b) → ∀ y : Fin M, ∃ x : Fin M, f x = y
  | 0, _, _, y => nomatch y
  | M + 1, f, hinj, y => by
    let top : Fin (M + 1) := ⟨M, by omega⟩
    by_cases hhit : ∃ x0 : Fin (M + 1), f x0 = top
    · obtain ⟨x0, hx0⟩ := hhit
      let domSwap : Fin (M + 1) → Fin (M + 1) := fun i =>
        if i = x0 then top else if i = top then x0 else i
      have hswap_inv : ∀ i : Fin (M + 1), domSwap (domSwap i) = i := by
        intro i
        dsimp only [domSwap]
        by_cases h1 : i = x0
        · by_cases h2 : top = x0
          · rw [ite_eq_left h1, ite_eq_left h2, h2, h1]
          · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left rfl, h1]
        · by_cases h2 : i = top
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left rfl, h2]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      let g : Fin (M + 1) → Fin (M + 1) := fun i => f (domSwap i)
      have hg_inj : ∀ a b, g a = g b → a = b := by
        intro a b hab
        have h := hinj (domSwap a) (domSwap b) hab
        have h' := congrArg domSwap h
        simpa [hswap_inv] using h'
      have hg_top : g top = top := by
        dsimp only [g, domSwap]
        by_cases h : top = x0
        · rw [ite_eq_left h, h, hx0, h]
        · rw [ite_eq_right h, ite_eq_left rfl, hx0]
      let g' : Fin M → Fin M := fun j =>
        let v := g ⟨j.val, by omega⟩
        ⟨v.val, by
          have hne : v ≠ top := fun heq => by
            have := hg_inj ⟨j.val, by omega⟩ top (heq.trans hg_top.symm)
            have hv := congrArg Fin.val this
            dsimp only [top] at hv
            omega
          have hlt := v.isLt
          have hval : v.val ≠ M := fun heq => hne (Fin.ext heq)
          omega⟩
      have hg'_inj : ∀ a b : Fin M, g' a = g' b → a = b := by
        intro a b hab
        have hval : (g' a).val = (g' b).val := congrArg Fin.val hab
        have hval' : (g ⟨a.val, by omega⟩).val = (g ⟨b.val, by omega⟩).val := hval
        have := hg_inj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.ext hval')
        exact Fin.ext (congrArg (fun z : Fin (M + 1) => z.val) this)
      by_cases hy : y = top
      · exact ⟨domSwap top, by simpa [g, hy] using hg_top⟩
      · have hylt : y.val < M := by
          have h1 := y.isLt
          have h2 : y.val ≠ M := fun heq => hy (Fin.ext heq)
          omega
        obtain ⟨j, hj⟩ := inj_surj_fin g' hg'_inj ⟨y.val, hylt⟩
        refine ⟨domSwap ⟨j.val, by omega⟩, ?_⟩
        exact Fin.ext (show (g' j).val = y.val from congrArg Fin.val hj)
    · have hlt_all : ∀ i : Fin (M + 1), (f i).val < M := by
        intro i
        have hne : f i ≠ top := fun heq => hhit ⟨i, heq⟩
        have h1 := (f i).isLt
        have h2 : (f i).val ≠ M := fun heq => hne (Fin.ext heq)
        omega
      let f' : Fin M → Fin M := fun j => ⟨(f ⟨j.val, by omega⟩).val, hlt_all ⟨j.val, by omega⟩⟩
      have hf'_inj : ∀ a b : Fin M, f' a = f' b → a = b := by
        intro a b hab
        have hval : (f' a).val = (f' b).val := congrArg Fin.val hab
        have := hinj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ (Fin.ext hval)
        exact Fin.ext (congrArg (fun z : Fin (M + 1) => z.val) this)
      obtain ⟨j, hj⟩ := inj_surj_fin f' hf'_inj ⟨(f top).val, hlt_all top⟩
      have hval : (f' j).val = (f top).val := congrArg Fin.val hj
      have heq := hinj ⟨j.val, by omega⟩ top (Fin.ext hval)
      have hv := congrArg Fin.val heq
      dsimp only [top] at hv
      omega

private def packFinBool : (N : Nat) → (Fin N → Bool) → Fin (2 ^ N)
  | 0, _ => ⟨0, by simp⟩
  | N + 1, u =>
    let lo := packFinBool N (fun j => u ⟨j.val, by omega⟩)
    let bit := if u ⟨N, by omega⟩ then 1 else 0
    ⟨2 * lo.val + bit, by
      have hlo := lo.isLt
      have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hb : u ⟨N, by omega⟩ <;> simp [bit, hb] <;> omega⟩

private def unpackFinBool : (N : Nat) → Fin (2 ^ N) → (Fin N → Bool)
  | 0, _ => fun j => nomatch j
  | N + 1, v => fun j =>
    if h : j.val < N then
      unpackFinBool N ⟨v.val / 2, by
        have hv := v.isLt
        have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
        omega⟩ ⟨j.val, h⟩
    else
      v.val % 2 == 1

private theorem unpack_pack_finBool : ∀ (N : Nat) (u : Fin N → Bool),
    unpackFinBool N (packFinBool N u) = u
  | 0, _ => funext fun j => nomatch j
  | N + 1, u => by
    funext j
    dsimp only [unpackFinBool, packFinBool]
    let lo := packFinBool N (fun k => u ⟨k.val, by omega⟩)
    by_cases h : j.val < N
    · rw [dite_eq_left h]
      have hdiv : (2 * lo.val + (if u ⟨N, by omega⟩ then 1 else 0)) / 2 = lo.val := by
        cases u ⟨N, by omega⟩ <;> simp <;> omega
      have hfin : (⟨(2 * lo.val + (if u ⟨N, by omega⟩ then 1 else 0)) / 2, by
          have hlo := lo.isLt
          have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
          cases u ⟨N, by omega⟩ <;> simp <;> omega⟩ : Fin (2 ^ N)) = lo := Fin.ext hdiv
      rw [hfin, unpack_pack_finBool N]
    · rw [dite_eq_right h]
      have hjv : j.val = N := by have := j.isLt; omega
      have hj : j = ⟨N, by omega⟩ := Fin.ext hjv
      rw [hj]
      cases u ⟨N, by omega⟩ <;> simp <;> omega

private theorem pack_unpack_finBool : ∀ (N : Nat) (v : Fin (2 ^ N)),
    packFinBool N (unpackFinBool N v) = v
  | 0, v => Fin.ext (by have := v.isLt; simp at this; omega)
  | N + 1, v => by
    apply Fin.ext
    dsimp only [packFinBool, unpackFinBool]
    have hsub : (fun j : Fin N =>
        if h : j.val < N then
          unpackFinBool N ⟨v.val / 2, by
            have hv := v.isLt
            have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
            omega⟩ ⟨j.val, h⟩
        else
          v.val % 2 == 1) =
        unpackFinBool N ⟨v.val / 2, by
          have hv := v.isLt
          have hpow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
          omega⟩ := by
      funext j
      rw [dite_eq_left j.isLt]
    rw [hsub, pack_unpack_finBool N]
    simp only [Nat.lt_irrefl, dite_false]
    by_cases hmod : v.val % 2 = 1
    · simp only [hmod, beq_self_eq_true, ↓reduceIte]; omega
    · have h0 : v.val % 2 = 0 := by omega
      simp only [h0, Nat.reduceBeqDiff, Bool.false_eq_true, ↓reduceIte]; omega

private theorem inj_surj_finBool (N : Nat) (f : (Fin N → Bool) → (Fin N → Bool))
    (hinj : ∀ a b, f a = f b → a = b) (y : Fin N → Bool) :
    ∃ x : Fin N → Bool, f x = y := by
  let g : Fin (2 ^ N) → Fin (2 ^ N) := fun v => packFinBool N (f (unpackFinBool N v))
  have hg_inj : ∀ a b, g a = g b → a = b := by
    intro a b hab
    have hf : f (unpackFinBool N a) = f (unpackFinBool N b) := by
      have := congrArg (unpackFinBool N) hab
      simpa [g, unpack_pack_finBool] using this
    have hu := hinj _ _ hf
    have := congrArg (packFinBool N) hu
    simpa [pack_unpack_finBool] using this
  obtain ⟨v, hv⟩ := inj_surj_fin g hg_inj (packFinBool N y)
  refine ⟨unpackFinBool N v, ?_⟩
  have := congrArg (unpackFinBool N) hv
  simpa [g, unpack_pack_finBool] using this

private def ofBlock {N : Nat} (hN : 1 ≤ N) (u : Fin N → Bool) (j : Int) : Bool :=
  u ⟨(j % (N : Int)).toNat, by
    have hpos : (0 : Int) < (N : Int) := by omega
    have h1 : 0 ≤ j % (N : Int) := Int.emod_nonneg j (by omega)
    have h2 : j % (N : Int) < (N : Int) := Int.emod_lt_of_pos j hpos
    omega⟩

private def toBlock (N : Nat) (x : Int → Bool) (k : Fin N) : Bool := x (k.val : Int)

private theorem ofBlock_periodic {N : Nat} (hN : 1 ≤ N) (u : Fin N → Bool) :
    shiftCfg (N : Int) (ofBlock hN u) = ofBlock hN u := by
  funext j
  unfold shiftCfg ofBlock
  congr 1; apply Fin.ext; dsimp only
  rw [Int.add_emod_right]

private theorem toBlock_ofBlock {N : Nat} (hN : 1 ≤ N) (u : Fin N → Bool) :
    toBlock N (ofBlock hN u) = u := by
  funext k
  unfold toBlock ofBlock
  congr 1; apply Fin.ext; dsimp only
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

private theorem periodic_ofBlock_toBlock {N : Nat} (hN : 1 ≤ N) {x : Int → Bool}
    (hper : shiftCfg (N : Int) x = x) :
    ofBlock hN (toBlock N x) = x := by
  have hstep : ∀ a : Int, x (a + (N : Int)) = x a := fun a => congrFun hper a
  have hadd_nat : ∀ (a : Int) (m : Nat), x (a + (N : Int) * (m : Int)) = x a := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      have harg : a + (N : Int) * ((m + 1 : Nat) : Int) = (a + (N : Int) * (m : Int)) + (N : Int) := by
        rw [Int.natCast_succ, Int.mul_add, Int.mul_one, Int.add_assoc]
      rw [harg, hstep, ih]
  have hsub_nat : ∀ (a : Int) (m : Nat), x (a - (N : Int) * (m : Int)) = x a := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      have harg : a - (N : Int) * ((m + 1 : Nat) : Int) + (N : Int) = a - (N : Int) * (m : Int) := by
        rw [Int.natCast_succ, Int.mul_add, Int.mul_one]; omega
      have h := hstep (a - (N : Int) * ((m + 1 : Nat) : Int))
      rw [harg] at h
      rw [← h, ih]
  funext j
  unfold ofBlock toBlock
  have hnonneg : 0 ≤ j % (N : Int) := Int.emod_nonneg j (by omega)
  have hcast : ((j % (N : Int)).toNat : Int) = j % (N : Int) := by omega
  rw [hcast]
  have hdiv : j = j % (N : Int) + (N : Int) * (j / (N : Int)) := by
    have := Int.mul_ediv_add_emod j (N : Int)
    omega
  by_cases hq : 0 ≤ j / (N : Int)
  · let m : Nat := (j / (N : Int)).toNat
    have hm : (m : Int) = j / (N : Int) := by omega
    calc x (j % (N : Int))
        = x (j % (N : Int) + (N : Int) * (m : Int)) := (hadd_nat (j % (N : Int)) m).symm
      _ = x j := congrArg x (by rw [hm, ← hdiv])
  · let m : Nat := (-(j / (N : Int))).toNat
    have hm : j / (N : Int) = -(m : Int) := by omega
    have hrew : j % (N : Int) + (N : Int) * -(m : Int) = j % (N : Int) - (N : Int) * (m : Int) := by
      rw [Int.mul_neg, Int.sub_eq_add_neg]
    calc x (j % (N : Int))
        = x (j % (N : Int) - (N : Int) * (m : Int)) := (hsub_nat (j % (N : Int)) m).symm
      _ = x j := congrArg x (by rw [← hrew, ← hm, ← hdiv])

/-- Every shift-commuting local map `M` on `Int → Bool` that admits a shift-commuting local left
inverse `Minv` also has `Minv` as its right inverse. -/
theorem shift_local_left_inv_imp_right_inv
    (rM rInv : Nat) (M Minv : (Int → Bool) → (Int → Bool))
    (hSCM : ShiftCommutes M) (hLocM : OriginLocal rM M)
    (hSCInv : ShiftCommutes Minv) (hLocInv : OriginLocal rInv Minv)
    (hLeftInv : ∀ x : Int → Bool, Minv (M x) = x) :
    ∀ y : Int → Bool, M (Minv y) = y := by
  let R := rM + rInv
  let N := 2 * R + 1
  have hN : 1 ≤ N := by omega
  have hSCComp : ShiftCommutes (fun z => M (Minv z)) := shiftCommutes_comp hSCM hSCInv
  have hLocComp : OriginLocal R (fun z => M (Minv z)) := originLocal_comp hLocM hSCInv hLocInv
  let fM : (Fin N → Bool) → (Fin N → Bool) := fun u => toBlock N (M (ofBlock hN u))
  have hfM_inj : ∀ a b, fM a = fM b → a = b := by
    intro a b hab
    have hperA : shiftCfg (N : Int) (M (ofBlock hN a)) = M (ofBlock hN a) := by
      funext j
      change M (ofBlock hN a) (j + (N : Int)) = M (ofBlock hN a) j
      have h := hSCM (N : Int) (ofBlock hN a) j
      rw [ofBlock_periodic hN a] at h
      exact h.symm
    have hperB : shiftCfg (N : Int) (M (ofBlock hN b)) = M (ofBlock hN b) := by
      funext j
      change M (ofBlock hN b) (j + (N : Int)) = M (ofBlock hN b) j
      have h := hSCM (N : Int) (ofBlock hN b) j
      rw [ofBlock_periodic hN b] at h
      exact h.symm
    have hM_eq : M (ofBlock hN a) = M (ofBlock hN b) := by
      rw [← periodic_ofBlock_toBlock hN hperA, ← periodic_ofBlock_toBlock hN hperB]
      exact congrArg (ofBlock hN) hab
    have hof_eq : ofBlock hN a = ofBlock hN b := by
      rw [← hLeftInv (ofBlock hN a), ← hLeftInv (ofBlock hN b), hM_eq]
    rw [← toBlock_ofBlock hN a, ← toBlock_ofBlock hN b, hof_eq]
  intro y
  funext i
  let y0 := shiftCfg i y
  have hyi : M (Minv y) i = M (Minv y0) 0 := by
    have h := hSCComp i y 0
    dsimp only [shiftCfg] at h
    rw [Int.zero_add] at h
    exact h.symm
  have hgoal : M (Minv y0) 0 = y0 0 := by
    let uy : Fin N → Bool := fun k =>
      if k.val ≤ R then y0 (k.val : Int) else y0 ((k.val : Int) - (N : Int))
    obtain ⟨ux, hux⟩ := inj_surj_finBool N fM hfM_inj uy
    have hperX : shiftCfg (N : Int) (M (ofBlock hN ux)) = M (ofBlock hN ux) := by
      funext j
      change M (ofBlock hN ux) (j + (N : Int)) = M (ofBlock hN ux) j
      have h := hSCM (N : Int) (ofBlock hN ux) j
      rw [ofBlock_periodic hN ux] at h
      exact h.symm
    have hM_eq : M (ofBlock hN ux) = ofBlock hN uy := by
      rw [← periodic_ofBlock_toBlock hN hperX]
      exact congrArg (ofBlock hN) hux
    have hfix : M (Minv (ofBlock hN uy)) = ofBlock hN uy := by
      rw [← hM_eq, hLeftInv]
    have hag : ∀ j : Int, -(R : Int) ≤ j → j ≤ (R : Int) → y0 j = ofBlock hN uy j := by
      intro j hj1 hj2
      unfold ofBlock
      dsimp only [uy]
      by_cases hj0 : 0 ≤ j
      · have hmod : j % (N : Int) = j := Int.emod_eq_of_lt hj0 (by omega)
        have hle : (j % (N : Int)).toNat ≤ R := by rw [hmod]; omega
        rw [ite_eq_left hle]
        congr 1; rw [hmod]; omega
      · have hmod : j % (N : Int) = j + (N : Int) := by
          have := Int.emod_eq_of_lt (show 0 ≤ j + (N : Int) by omega) (show j + (N : Int) < (N : Int) by omega)
          rwa [Int.add_emod_right] at this
        have hgt : ¬((j % (N : Int)).toNat ≤ R) := by rw [hmod]; omega
        rw [ite_eq_right hgt]
        congr 1; rw [hmod]; omega
    have hloc : M (Minv y0) 0 = M (Minv (ofBlock hN uy)) 0 := hLocComp y0 (ofBlock hN uy) hag
    rw [hloc, hfix, ← hag 0 (by omega) (by omega)]
  rw [hyi, hgoal]
  dsimp only [y0, shiftCfg]
  rw [Int.zero_add]

private theorem shifted_piB_shiftCommutes {w : Nat} (Psi : (Fin w → Bool) → Bool) (sh : Int) :
    ShiftCommutes (fun y i => PiB 1 Psi y (i - sh)) := by
  intro d y i
  unfold PiB shiftCfg
  apply congrArg Psi
  funext j
  apply congrArg y
  omega

private theorem shifted_piB_originLocal {w : Nat} (Psi : (Fin w → Bool) → Bool) (sh : Int) :
    OriginLocal (sh.natAbs + w) (fun y i => PiB 1 Psi y (i - sh)) := by
  intro y1 y2 hag
  unfold PiB
  apply congrArg Psi
  funext j
  exact hag (((1 : Nat) : Int) * (0 - sh) + (j.val : Int)) (by omega) (by omega)

private theorem shifted_inverse_agree {w1 w2 w' : Nat}
    (Phi : (Fin w1 → Bool) → Bool) (Psi : (Fin w2 → Bool) → Bool)
    (Theta : (Fin w' → Bool) → Bool) (sh sh' : Int)
    (hLeft : ∀ (x : Int → Bool) (i : Int), PiB 1 Psi (PiB 1 Phi x) (i - sh) = x i)
    (hLeft' : ∀ (x : Int → Bool) (i : Int), PiB 1 Theta (PiB 1 Phi x) (i - sh') = x i) :
    ∀ y : Int → Bool, PiB 1 Theta y 0 = PiB 1 Psi y (sh' - sh) := by
  let Minv : (Int → Bool) → (Int → Bool) := fun y i => PiB 1 Psi y (i - sh)
  have hRight : ∀ y : Int → Bool, PiB 1 Phi (Minv y) = y :=
    shift_local_left_inv_imp_right_inv (w1 - 1) (sh.natAbs + w2) (PiB 1 Phi) Minv
      (piB_one_shiftCommutes Phi) (piB_one_originLocal Phi)
      (shifted_piB_shiftCommutes Psi sh) (shifted_piB_originLocal Psi sh)
      (fun x => funext (hLeft x))
  intro y
  have h := hLeft' (Minv y) sh'
  rw [hRight y, Int.sub_self] at h
  exact h

private theorem sensitive_coord_in_window {w2 w' : Nat}
    (Psi : (Fin w2 → Bool) → Bool) (Theta : (Fin w' → Bool) → Bool) (d : Int)
    (hEq : ∀ y : Int → Bool, PiB 1 Theta y 0 = PiB 1 Psi y d)
    (idx : Fin w2)
    (u1 u2 : Fin w2 → Bool)
    (hag : ∀ j : Fin w2, j ≠ idx → u1 j = u2 j)
    (hne : Psi u1 ≠ Psi u2) :
    0 ≤ d + (idx.val : Int) ∧ d + (idx.val : Int) < (w' : Int) := by
  let y1 : Int → Bool := fun q =>
    if h : d ≤ q ∧ q < d + (w2 : Int) then u1 ⟨(q - d).toNat, by omega⟩ else false
  let y2 : Int → Bool := fun q =>
    if h : d ≤ q ∧ q < d + (w2 : Int) then u2 ⟨(q - d).toNat, by omega⟩ else false
  have hpi1 : PiB 1 Psi y1 d = Psi u1 := by
    unfold PiB; congr 1; funext j; dsimp only [y1]
    have hin : d ≤ ((1 : Nat) : Int) * d + (j.val : Int) ∧
        ((1 : Nat) : Int) * d + (j.val : Int) < d + (w2 : Int) := by omega
    rw [dite_eq_left hin]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hpi2 : PiB 1 Psi y2 d = Psi u2 := by
    unfold PiB; congr 1; funext j; dsimp only [y2]
    have hin : d ≤ ((1 : Nat) : Int) * d + (j.val : Int) ∧
        ((1 : Nat) : Int) * d + (j.val : Int) < d + (w2 : Int) := by omega
    rw [dite_eq_left hin]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hth_ne : PiB 1 Theta y1 0 ≠ PiB 1 Theta y2 0 := by
    rw [hEq y1, hEq y2, hpi1, hpi2]; exact hne
  apply Classical.byContradiction
  intro hout
  apply hth_ne
  unfold PiB; congr 1; funext j
  have hq_ne : ((1 : Nat) : Int) * 0 + (j.val : Int) ≠ d + (idx.val : Int) := by omega
  dsimp only [y1, y2]
  by_cases hin : d ≤ ((1 : Nat) : Int) * 0 + (j.val : Int) ∧
      ((1 : Nat) : Int) * 0 + (j.val : Int) < d + (w2 : Int)
  · rw [dite_eq_left hin, dite_eq_left hin]
    exact hag _ (fun heq => hq_ne (by have := congrArg Fin.val heq; dsimp only at this; omega))
  · rw [dite_eq_right hin, dite_eq_right hin]

/-- Lower bound on the width of every shifted local left inverse: if `Psi` has minimal span on
width `w2` and gives a shifted left inverse of `PiB 1 Phi`, then every shifted local left inverse
`Theta` of `PiB 1 Phi` has width `w' ≥ w2`. -/
theorem reversible_left_inverse_width_ge
    {w1 w2 w' : Nat} (hw2 : 1 ≤ w2)
    (Phi : (Fin w1 → Bool) → Bool) (Psi : (Fin w2 → Bool) → Bool)
    (hMS2 : MinimalSpan hw2 Psi) (sh : Int)
    (hLeft : ∀ (x : Int → Bool) (i : Int), PiB 1 Psi (PiB 1 Phi x) (i - sh) = x i)
    (Theta : (Fin w' → Bool) → Bool) (sh' : Int)
    (hLeft' : ∀ (x : Int → Bool) (i : Int), PiB 1 Theta (PiB 1 Phi x) (i - sh') = x i) :
    w2 ≤ w' := by
  have hEq := shifted_inverse_agree Phi Psi Theta sh sh' hLeft hLeft'
  obtain ⟨u1, u2, hag0, hne0⟩ := hMS2.1
  have hL := sensitive_coord_in_window Psi Theta (sh' - sh) hEq ⟨0, by omega⟩ u1 u2
    (fun j hj => hag0 j (fun hv => hj (Fin.ext hv))) hne0
  obtain ⟨v1, v2, hagR, hneR⟩ := hMS2.2
  have hR := sensitive_coord_in_window Psi Theta (sh' - sh) hEq ⟨w2 - 1, by omega⟩ v1 v2
    (fun j hj => hagR j (fun hv => hj (Fin.ext (by dsimp only; omega)))) hneR
  dsimp only at hL hR
  omega

/-- Uniqueness of the minimal-span shifted local inverse: two shifted left inverses of `PiB 1 Phi`
on the minimal width `w2` share the exact same shift and local rule. -/
theorem reversible_minimal_inverse_unique
    {w1 w2 : Nat} (hw2 : 1 ≤ w2)
    (Phi : (Fin w1 → Bool) → Bool) (Psi Theta : (Fin w2 → Bool) → Bool)
    (hMS2 : MinimalSpan hw2 Psi) (sh sh' : Int)
    (hLeft : ∀ (x : Int → Bool) (i : Int), PiB 1 Psi (PiB 1 Phi x) (i - sh) = x i)
    (hLeft' : ∀ (x : Int → Bool) (i : Int), PiB 1 Theta (PiB 1 Phi x) (i - sh') = x i) :
    sh' = sh ∧ Theta = Psi := by
  have hEq := shifted_inverse_agree Phi Psi Theta sh sh' hLeft hLeft'
  obtain ⟨u1, u2, hag0, hne0⟩ := hMS2.1
  have hL := sensitive_coord_in_window Psi Theta (sh' - sh) hEq ⟨0, by omega⟩ u1 u2
    (fun j hj => hag0 j (fun hv => hj (Fin.ext hv))) hne0
  obtain ⟨v1, v2, hagR, hneR⟩ := hMS2.2
  have hR := sensitive_coord_in_window Psi Theta (sh' - sh) hEq ⟨w2 - 1, by omega⟩ v1 v2
    (fun j hj => hagR j (fun hv => hj (Fin.ext (by dsimp only; omega)))) hneR
  dsimp only at hL hR
  have hsh : sh' = sh := by omega
  refine ⟨hsh, funext fun u => ?_⟩
  let y : Int → Bool := fun q =>
    if h : 0 ≤ q ∧ q < (w2 : Int) then u ⟨q.toNat, by omega⟩ else false
  have h0 := hEq y
  rw [hsh, Int.sub_self] at h0
  have harg : (fun j : Fin w2 => y (((1 : Nat) : Int) * 0 + (j.val : Int))) = u := by
    funext j; dsimp only [y]
    have hin : 0 ≤ ((1 : Nat) : Int) * 0 + (j.val : Int) ∧
        ((1 : Nat) : Int) * 0 + (j.val : Int) < (w2 : Int) := by omega
    rw [dite_eq_left hin]; congr 1; exact Fin.ext (by dsimp only; omega)
  simpa only [PiB, harg] using h0

/-- A minimal-span reversible block rule whose minimal inverse width differs from its forward
width is not involutive up to any spatial shift. -/
theorem asymmetric_reversible_not_shift_involutive
    {w1 w2 : Nat} (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2)
    (Phi : (Fin w1 → Bool) → Bool) (Psi : (Fin w2 → Bool) → Bool)
    (hMS1 : MinimalSpan hw1 Phi) (hMS2 : MinimalSpan hw2 Psi)
    (hNe : w1 ≠ w2) (sh : Int)
    (hLeft : ∀ (x : Int → Bool) (i : Int), PiB 1 Psi (PiB 1 Phi x) (i - sh) = x i) :
    ∀ d : Int, ∃ x : Int → Bool, PiB 1 Phi (PiB 1 Phi x) ≠ fun i => x (i + d) := by
  intro d
  apply Classical.byContradiction
  intro hno
  have hinv : ∀ (x : Int → Bool) (i : Int), PiB 1 Phi (PiB 1 Phi x) (i - d) = x i := by
    intro x i
    have hx : PiB 1 Phi (PiB 1 Phi x) = fun j => x (j + d) :=
      Classical.byContradiction fun h => hno ⟨x, h⟩
    have hi := congrFun hx (i - d)
    simpa [Int.sub_add_cancel] using hi
  have hle1 : w2 ≤ w1 := reversible_left_inverse_width_ge hw2 Phi Psi hMS2 sh hLeft Phi d hinv
  have hle2 : w1 ≤ w2 := reversible_left_inverse_width_ge hw1 Phi Phi hMS1 d hinv Psi sh hLeft
  omega

/-! ## Section 2: Two-parameter asymmetric marker-cascade family -/

private theorem mul_s_lt (a b s : Nat) (h : a ≤ b) : a * s < b * s + 1 := by
  have := Nat.mul_le_mul_right s h; omega

private theorem s_lt_mul (b s : Nat) (hb : 1 ≤ b) : s < b * s + 1 := by
  have := Nat.mul_le_mul_right s hb; simp only [Nat.one_mul] at this; omega

/-- Two-parameter reversible marker-cascade Boolean local rule of order `m` and spacing `s`
on width `(m + 2) * s + 1`. At `m = 1` this is Patt's cubic reversible rule on width `3 * s + 1`;
at `m = 2, s = 1` it is a width-5 quartic reversible rule with minimal inverse width 6. -/
def cascadeRule (m s : Nat) (q0 : Bool) (u : Fin ((m + 2) * s + 1) → Bool) : Bool :=
  let hs1 : s < (m + 2) * s + 1 := by
    have h := Nat.mul_le_mul_right s (show 1 ≤ m + 2 by omega); simp only [Nat.one_mul] at h; omega
  let trig := u ⟨0, by omega⟩ &&
    (List.finRange m).any fun r0 : Fin m =>
      let r := r0.val + 1
      ((List.finRange r).all fun d : Fin r =>
        u ⟨(d.val + 1) * s, by have := Nat.mul_le_mul_right s (show d.val + 1 ≤ m + 2 by omega); omega⟩ ==
          u ⟨s, hs1⟩) &&
      !(u ⟨(r + 1) * s, by have := Nat.mul_le_mul_right s (show r + 1 ≤ m + 2 by omega); omega⟩) &&
      u ⟨(r + 2) * s, by have := Nat.mul_le_mul_right s (show r + 2 ≤ m + 2 by omega); omega⟩
  xor (xor (u ⟨s, hs1⟩) trig) q0

/-- Explicit minimal-span inverse block rule of `cascadeRule m s q0` on width
`(2 * m + 1) * s + 1`, recovering site `i` from `PiB 1 (cascadeRule m s q0) x` at spatial
offset `i - (m + 1) * s`. -/
def cascadeInvRule (m s : Nat) (q0 : Bool) (v : Fin ((2 * m + 1) * s + 1) → Bool) : Bool :=
  let y : Fin ((2 * m + 1) * s + 1) → Bool := fun j => xor (v j) q0
  let yc := y ⟨m * s, by have := Nat.mul_le_mul_right s (show m ≤ 2 * m + 1 by omega); omega⟩
  let fl :=
    if yc then
      y ⟨(m - 1) * s, by have := Nat.mul_le_mul_right s (show m - 1 ≤ 2 * m + 1 by omega); omega⟩ &&
      (List.finRange m).any fun r0 : Fin m =>
        let r := r0.val + 1
        ((List.finRange r).all fun d : Fin r =>
          !(y ⟨(m + d.val + 1) * s, by
            have := Nat.mul_le_mul_right s (show m + d.val + 1 ≤ 2 * m + 1 by omega); omega⟩)) &&
        y ⟨(m + r + 1) * s, by
          have := Nat.mul_le_mul_right s (show m + r + 1 ≤ 2 * m + 1 by omega); omega⟩
    else
      (List.finRange m).any fun a : Fin m =>
        (List.finRange (m - a.val)).any fun r0 : Fin (m - a.val) =>
          let r := r0.val + 1
          y ⟨(m - a.val - 1) * s, by
            have := Nat.mul_le_mul_right s (show m - a.val - 1 ≤ 2 * m + 1 by omega); omega⟩ &&
          ((List.finRange (a.val + r + 1)).all fun d : Fin (a.val + r + 1) =>
            !(y ⟨(m - a.val + d.val) * s, by
              have := Nat.mul_le_mul_right s (show m - a.val + d.val ≤ 2 * m + 1 by omega); omega⟩)) &&
          y ⟨(m + r + 1) * s, by
            have := Nat.mul_le_mul_right s (show m + r + 1 ≤ 2 * m + 1 by omega); omega⟩ &&
          (decide (a.val + r = m) || !(y ⟨(m - (a.val + 2)) * s, by
            have := Nat.mul_le_mul_right s (show m - (a.val + 2) ≤ 2 * m + 1 by omega); omega⟩))
  xor yc fl

private def S0 (m : Nat) (z : Int → Bool) (p : Int) : Bool :=
  xor (z p) (z (p - 1) &&
    (List.finRange m).any fun r0 : Fin m =>
      let r := r0.val + 1
      ((List.finRange r).all fun d : Fin r => z (p + (d.val : Int)) == z p) &&
      !(z (p + (r : Int))) &&
      z (p + (r : Int) + 1))

private def I0 (m : Nat) (w : Int → Bool) (p : Int) : Bool :=
  let fl :=
    if w p then
      w (p - 1) &&
      (List.finRange m).any fun r0 : Fin m =>
        let r := r0.val + 1
        ((List.finRange r).all fun d : Fin r => !(w (p + (d.val : Int) + 1))) &&
        w (p + (r : Int) + 1)
    else
      (List.finRange m).any fun a : Fin m =>
        (List.finRange (m - a.val)).any fun r0 : Fin (m - a.val) =>
          let r := r0.val + 1
          w (p - (a.val : Int) - 1) &&
          ((List.finRange (a.val + r + 1)).all fun d : Fin (a.val + r + 1) =>
            !(w (p - (a.val : Int) + (d.val : Int)))) &&
          w (p + (r : Int) + 1) &&
          (decide (a.val + r = m) || !(w (p - (a.val : Int) - 2)))
  xor (w p) fl

private def S0Trig (m : Nat) (z : Int → Bool) (p : Int) : Prop :=
  z (p - 1) = true ∧
  ∃ r : Nat, 1 ≤ r ∧ r ≤ m ∧
    (∀ t : Int, p ≤ t → t < p + (r : Int) → z t = z p) ∧
    z (p + (r : Int)) = false ∧
    z (p + (r : Int) + 1) = true

private theorem s0_flip_iff (m : Nat) (z : Int → Bool) (p : Int) :
    S0 m z p = !(z p) ↔ S0Trig m z p := by
  unfold S0 S0Trig
  have hxor : ∀ a b : Bool, xor a b = !a ↔ b = true := by intro a b; cases a <;> cases b <;> decide
  rw [hxor, Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hm1, r0, _, hbody⟩
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq] at hbody
    obtain ⟨⟨hall, hf⟩, ht⟩ := hbody
    refine ⟨hm1, r0.val + 1, by omega, by omega, ?_, hf, ht⟩
    intro t ht1 ht2
    have h := hall ⟨(t - p).toNat, by omega⟩ (List.mem_finRange _)
    rw [show p + (((t - p).toNat : Nat) : Int) = t by omega] at h
    exact h
  · rintro ⟨hm1, r, hr1, hrm, hall, hf, ht⟩
    refine ⟨hm1, ⟨r - 1, by omega⟩, List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', beq_iff_eq]
    have hrr : r - 1 + 1 = r := by omega
    rw [hrr]
    exact ⟨⟨fun d _ => hall (p + (d.val : Int)) (by omega) (by omega), hf⟩, ht⟩

private theorem s0_after_false (m : Nat) (z : Int → Bool) (p : Int) (hf : z (p - 1) = false) :
    S0 m z p = z p := by
  unfold S0; rw [hf]; simp

private theorem s0_wall_iff (m : Nat) (z : Int → Bool) (p : Int) :
    (S0 m z p = false ∧ S0 m z (p + 1) = true) ↔ (z p = false ∧ z (p + 1) = true) := by
  constructor
  · rintro ⟨h0, h1⟩
    have hzp : z p = false := by
      cases hz : z p with
      | false => rfl
      | true =>
        exfalso
        have hfl : S0 m z p = !(z p) := by rw [h0, hz]; rfl
        obtain ⟨_, r, hr1, hrm, hall, hrf, hrt⟩ := (s0_flip_iff m z p).mp hfl
        by_cases hre : r = 1
        · subst hre
          have hz1 : z (p + 1) = false := by simpa using hrf
          have hz2 : z (p + 2) = true := by rw [show p + 2 = p + ((1 : Nat) : Int) + 1 by omega]; exact hrt
          have hfl1 : S0 m z (p + 1) = !(z (p + 1)) := by rw [h1, hz1]; rfl
          obtain ⟨_, r', hr'1, _, hall', hr'f, _⟩ := (s0_flip_iff m z (p + 1)).mp hfl1
          by_cases hr'e : r' = 1
          · subst hr'e
            have := hr'f
            rw [show p + 1 + ((1 : Nat) : Int) = p + 2 by omega, hz2] at this
            cases this
          · have h2 := hall' (p + 2) (by omega) (by omega)
            rw [hz2, hz1] at h2; cases h2
        · have hz1 : z (p + 1) = true := by
            have := hall (p + 1) (by omega) (by omega)
            rwa [hz] at this
          have htrig1 : S0Trig m z (p + 1) := by
            refine ⟨by simpa using hz, r - 1, by omega, by omega, ?_, ?_, ?_⟩
            · intro t ht1 ht2
              rw [hz1]
              have := hall t (by omega) (by omega)
              rwa [hz] at this
            · rw [show p + 1 + ((r - 1 : Nat) : Int) = p + (r : Int) by omega]; exact hrf
            · rw [show p + 1 + ((r - 1 : Nat) : Int) + 1 = p + (r : Int) + 1 by omega]; exact hrt
          have hfl1 := (s0_flip_iff m z (p + 1)).mpr htrig1
          rw [h1, hz1] at hfl1; cases hfl1
    refine ⟨hzp, ?_⟩
    cases hz1 : z (p + 1) with
    | true => rfl
    | false =>
      have := s0_after_false m z (p + 1) (by simpa using hzp)
      rw [h1, hz1] at this; cases this
  · rintro ⟨hz0, hz1⟩
    refine ⟨?_, ?_⟩
    · cases hw0 : S0 m z p with
      | false => rfl
      | true =>
        exfalso
        have hfl : S0 m z p = !(z p) := by rw [hw0, hz0]; rfl
        obtain ⟨_, r, hr1, _, hall, hrf, _⟩ := (s0_flip_iff m z p).mp hfl
        by_cases hre : r = 1
        · subst hre; rw [show p + ((1 : Nat) : Int) = p + 1 by omega, hz1] at hrf; cases hrf
        · have := hall (p + 1) (by omega) (by omega)
          rw [hz1, hz0] at this; cases this
    · have := s0_after_false m z (p + 1) (by simpa using hz0)
      rw [this, hz1]

private theorem no_wall_mono {f : Int → Bool} {A B : Int}
    (hnowall : ∀ q : Int, A ≤ q → q < B → ¬(f q = false ∧ f (q + 1) = true))
    {q q' : Int} (h1 : A ≤ q) (h2 : q ≤ q') (h3 : q' ≤ B) (hf : f q = false) :
    f q' = false := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, q' = q + (k : Int) := ⟨(q' - q).toNat, by omega⟩
  subst hk
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have hprev : f (q + (k : Int)) = false := ih (by omega) (by omega)
    cases hcur : f (q + ((k + 1 : Nat) : Int)) with
    | false => rfl
    | true =>
      exfalso
      apply hnowall (q + (k : Int)) (by omega) (by omega)
      refine ⟨hprev, ?_⟩
      rwa [show q + (k : Int) + 1 = q + ((k + 1 : Nat) : Int) by omega]

private theorem s0_no_wall_of_w {m : Nat} {z : Int → Bool} {A B : Int}
    (hnowall : ∀ q : Int, A ≤ q → q < B → ¬(S0 m z q = false ∧ S0 m z (q + 1) = true)) :
    ∀ q : Int, A ≤ q → q < B → ¬(z q = false ∧ z (q + 1) = true) :=
  fun q h1 h2 hz => hnowall q h1 h2 ((s0_wall_iff m z q).mpr hz)

private theorem i0_flip_true_iff (m : Nat) (w : Int → Bool) (p : Int) (hwp : w p = true) :
    I0 m w p = false ↔
      w (p - 1) = true ∧
      ∃ r : Nat, 1 ≤ r ∧ r ≤ m ∧
        (∀ t : Int, p + 1 ≤ t → t ≤ p + (r : Int) → w t = false) ∧
        w (p + (r : Int) + 1) = true := by
  unfold I0
  simp only [hwp, ↓reduceIte, Bool.true_xor, Bool.not_eq_false',
             Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hm1, r0, _, hall, ht⟩
    refine ⟨hm1, r0.val + 1, by omega, by omega, ?_, ht⟩
    intro t ht1 ht2
    have hlt : (t - p - 1).toNat < r0.val + 1 := by omega
    have h := hall ⟨(t - p - 1).toNat, hlt⟩ (List.mem_finRange _)
    rwa [show p + (((t - p - 1).toNat : Nat) : Int) + 1 = t by omega] at h
  · rintro ⟨hm1, r, hr1, hrm, hall, ht⟩
    refine ⟨hm1, ⟨r - 1, by omega⟩, List.mem_finRange _, ?_, ?_⟩
    · intro d _; have hd := d.isLt; dsimp only at hd; exact hall (p + (d.val : Int) + 1) (by omega) (by omega)
    · simpa only [show r - 1 + 1 = r by omega] using ht

private theorem i0_flip_false_iff (m : Nat) (w : Int → Bool) (p : Int) (hwp : w p = false) :
    I0 m w p = true ↔
      ∃ a r : Nat, 1 ≤ r ∧ a + r ≤ m ∧
        w (p - (a : Int) - 1) = true ∧
        (∀ t : Int, p - (a : Int) ≤ t → t ≤ p + (r : Int) → w t = false) ∧
        w (p + (r : Int) + 1) = true ∧
        (a + r = m ∨ w (p - (a : Int) - 2) = false) := by
  unfold I0
  simp only [hwp, Bool.false_eq_true, ↓reduceIte, Bool.false_xor,
             List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
             Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨a0, _, r0, _, ⟨⟨hL, hall⟩, hR⟩, hB⟩
    have hr0lt : r0.val < m - a0.val := r0.isLt
    refine ⟨a0.val, r0.val + 1, by omega, by omega, hL, ?_, hR, hB⟩
    intro t ht1 ht2
    have h := hall ⟨(t - (p - (a0.val : Int))).toNat, by omega⟩ (List.mem_finRange _)
    rwa [show p - (a0.val : Int) + (((t - (p - (a0.val : Int))).toNat : Nat) : Int) = t by omega] at h
  · rintro ⟨a, r, hr1, harm, hL, hall, hR, hB⟩
    refine ⟨⟨a, by omega⟩, List.mem_finRange _, ⟨r - 1, by dsimp only; omega⟩, List.mem_finRange _,
            ⟨⟨hL, ?_⟩, ?_⟩, ?_⟩
    · intro d _; have hd := d.isLt; dsimp only at hd; exact hall (p - (a : Int) + (d.val : Int)) (by omega) (by omega)
    · simpa only [show r - 1 + 1 = r by omega] using hR
    · simpa only [show r - 1 + 1 = r by omega] using hB

private theorem exists_left_true_run (z : Int → Bool) (p : Int) (hm1 : z (p - 1) = true) :
    ∀ K : Nat, ∃ a : Nat, a ≤ K ∧
      (∀ t : Int, p - (a : Int) - 1 ≤ t → t ≤ p - 1 → z t = true) ∧
      (a = K ∨ z (p - (a : Int) - 2) = false)
  | 0 => ⟨0, by omega, fun t ht1 ht2 => by rwa [show t = p - 1 by omega], Or.inl rfl⟩
  | K + 1 => by
    obtain ⟨a, haK, htrue, hstop⟩ := exists_left_true_run z p hm1 K
    rcases hstop with haeq | hf
    · subst haeq
      cases hz : z (p - (a : Int) - 2) with
      | false => exact ⟨a, by omega, htrue, Or.inr hz⟩
      | true =>
        refine ⟨a + 1, by omega, ?_, Or.inl rfl⟩
        intro t ht1 ht2
        by_cases heq : t = p - (a : Int) - 2
        · rw [heq, hz]
        · exact htrue t (by omega) ht2
    · exact ⟨a, by omega, htrue, Or.inr hf⟩

private theorem i0_s0_id (m : Nat) (hm : 1 ≤ m) (z : Int → Bool) (p : Int) :
    I0 m (S0 m z) p = z p := by
  let w := S0 m z
  change I0 m w p = z p
  cases hzp : z p with
  | false =>
    cases hwp : w p with
    | false =>
      -- Did not grow: I0 m w p must be false
      cases hi : I0 m w p with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨a, r, hr1, harm, hL, hall, hR, hB⟩ := (i0_flip_false_iff m w p hwp).mp hi
        have hnowall_z := s0_no_wall_of_w (m := m) (z := z) (A := p - (a : Int) - 1)
          (B := p + (r : Int)) (fun q hq1 hq2 ⟨h1, h2⟩ => by
            have hq1' := hall (q + 1) (by omega) (by omega)
            have h2w : w (q + 1) = true := h2
            rw [h2w] at hq1'; cases hq1')
        have ⟨hzr0, hzr1⟩ := (s0_wall_iff m z (p + (r : Int))).mp
          ⟨hall (p + (r : Int)) (by omega) (by omega), hR⟩
        have hz_back : ∀ t : Int, p - (a : Int) ≤ t → t ≤ p → z t = true := by
          intro t ht1 ht2
          cases hzt : z t with
          | true => rfl
          | false =>
            exfalso
            -- find first false in [p - a - 1, t]
            have hL_true : z (p - (a : Int) - 1) = true := by
              cases hzl : z (p - (a : Int) - 1) with
              | true => rfl
              | false =>
                exfalso
                have hflL : S0 m z (p - (a : Int) - 1) = !(z (p - (a : Int) - 1)) := by
                  have hLw : S0 m z (p - (a : Int) - 1) = true := hL
                  rw [hLw, hzl]; rfl
                obtain ⟨_, r', hr'1, hr'm, hall', hr'f, hr't⟩ := (s0_flip_iff m z _).mp hflL
                have hfalse_right : ∀ q : Int, p - (a : Int) - 1 ≤ q → q ≤ p + (r : Int) →
                    z q = false :=
                  fun q hq1 hq2 => no_wall_mono hnowall_z (by omega) hq1 hq2 hzl
                have hr'_ge : p + (r : Int) < p - (a : Int) - 1 + (r' : Int) + 1 := by
                  apply Classical.byContradiction
                  intro hle
                  have := hfalse_right (p - (a : Int) - 1 + (r' : Int) + 1) (by omega) (by omega)
                  rw [hr't] at this; cases this
                rcases hB with heq_m | hw_prev
                · omega
                · have hzp_m2 : z (p - (a : Int) - 2) = true := by
                    obtain ⟨hprev, _⟩ := (s0_flip_iff m z _).mp hflL
                    simpa [show p - (a : Int) - 1 - 1 = p - (a : Int) - 2 by omega] using hprev
                  have hwp_m2 : w (p - (a : Int) - 2) = true := by
                    cases hw2 : w (p - (a : Int) - 2) with
                    | true => rfl
                    | false =>
                      exfalso
                      have hfl2 : S0 m z (p - (a : Int) - 2) = !(z (p - (a : Int) - 2)) := by
                        have h2w : S0 m z (p - (a : Int) - 2) = false := hw2
                        rw [h2w, hzp_m2]; rfl
                      obtain ⟨_, r2, hr21, _, hall2, _, hr2t⟩ := (s0_flip_iff m z _).mp hfl2
                      have hz_next : z (p - (a : Int) - 2 + 1) = false := by
                        simpa [show p - (a : Int) - 2 + 1 = p - (a : Int) - 1 by omega] using hzl
                      by_cases hr2e : r2 = 1
                      · subst hr2e
                        have hz_a : z (p - (a : Int)) = false :=
                          hfalse_right (p - (a : Int)) (by omega) (by omega)
                        rw [show p - (a : Int) - 2 + ((1 : Nat) : Int) + 1 = p - (a : Int) by omega,
                            hz_a] at hr2t
                        cases hr2t
                      · have := hall2 (p - (a : Int) - 1) (by omega) (by omega)
                        rw [show p - (a : Int) - 1 = p - (a : Int) - 2 + 1 by omega,
                            hz_next, hzp_m2] at this
                        cases this
                  rw [hw_prev] at hwp_m2; cases hwp_m2
            -- find first false cell s ∈ [p - a, t]
            have hex : ∃ s : Int, p - (a : Int) ≤ s ∧ s ≤ t ∧
                z (s - 1) = true ∧ z s = false := by
              obtain ⟨k, hk⟩ : ∃ k : Nat, t = (p - (a : Int) - 1) + (k : Int) :=
                ⟨(t - (p - (a : Int) - 1)).toNat, by omega⟩
              suffices ∀ j : Nat, z ((p - (a : Int) - 1) + (j : Int)) = false →
                  ∃ s : Int, p - (a : Int) ≤ s ∧ s ≤ (p - (a : Int) - 1) + (j : Int) ∧
                    z (s - 1) = true ∧ z s = false by
                have := this k (hk ▸ hzt)
                rwa [← hk] at this
              intro j
              induction j with
              | zero =>
                intro h0; simp at h0; rw [hL_true] at h0; cases h0
              | succ j ih =>
                intro hj
                cases hprev : z ((p - (a : Int) - 1) + (j : Int)) with
                | false =>
                  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih hprev
                  exact ⟨s, hs1, by omega, hs3, hs4⟩
                | true =>
                  exact ⟨(p - (a : Int) - 1) + ((j + 1 : Nat) : Int), by omega, by omega,
                    by rwa [show (p - (a : Int) - 1) + ((j + 1 : Nat) : Int) - 1 =
                      (p - (a : Int) - 1) + (j : Int) by omega], hj⟩
            obtain ⟨s, hs1, hs2, hs_prev, hs_f⟩ := hex
            have htrig_s : S0Trig m z s := by
              refine ⟨hs_prev, (p + (r : Int) - s).toNat, by omega, by omega, ?_, ?_, ?_⟩
              · intro u hu1 hu2
                rw [hs_f]
                exact no_wall_mono hnowall_z (by omega) hu1 (by omega) hs_f
              · rw [show s + (((p + (r : Int) - s).toNat : Nat) : Int) = p + (r : Int) by omega]
                exact hzr0
              · rw [show s + (((p + (r : Int) - s).toNat : Nat) : Int) + 1 = p + (r : Int) + 1 by omega]
                exact hzr1
            have hws := (s0_flip_iff m z s).mpr htrig_s
            rw [hs_f] at hws
            have := hall s hs1 (by omega)
            rw [show w s = S0 m z s from rfl, hws] at this; cases this
        have := hz_back p (by omega) (by omega)
        rw [hzp] at this; cases this
    | true =>
      -- Grew at p: I0 m w p must be true
      have hfl : S0 m z p = !(z p) := by
        have hpw : S0 m z p = true := hwp
        rw [hpw, hzp]; rfl
      obtain ⟨hzm1, r, hr1, hrm, hall, hrf, hrt⟩ := (s0_flip_iff m z p).mp hfl
      have hwm1 : w (p - 1) = true := by
        cases hw1 : w (p - 1) with
        | true => rfl
        | false =>
          exfalso
          have hfl1 : S0 m z (p - 1) = !(z (p - 1)) := by
            have h1w : S0 m z (p - 1) = false := hw1
            rw [h1w, hzm1]; rfl
          obtain ⟨_, r1, hr11, _, hall1, _, hr1t⟩ := (s0_flip_iff m z (p - 1)).mp hfl1
          by_cases hr1e : r1 = 1
          · subst hr1e
            have hz1 : z (p + 1) = false := by
              by_cases hre : r = 1
              · subst hre; simpa using hrf
              · have := hall (p + 1) (by omega) (by omega); rwa [hzp] at this
            rw [show p - 1 + ((1 : Nat) : Int) + 1 = p + 1 by omega, hz1] at hr1t
            cases hr1t
          · have := hall1 p (by omega) (by omega)
            rw [hzp, hzm1] at this; cases this
      have hw_run : ∀ t : Int, p + 1 ≤ t → t ≤ p + (r : Int) → w t = false := by
        intro t ht1 ht2
        have hprev_f : z (t - 1) = false := by
          have := hall (t - 1) (by omega) (by omega); rwa [hzp] at this
        have hcur_f : z t = false := by
          by_cases hte : t = p + (r : Int)
          · rw [hte, hrf]
          · have := hall t (by omega) (by omega); rwa [hzp] at this
        rw [show w t = S0 m z t from rfl, s0_after_false m z t hprev_f, hcur_f]
      have hw_end : w (p + (r : Int) + 1) = true :=
        ((s0_wall_iff m z (p + (r : Int))).mpr ⟨hrf, hrt⟩).2
      exact (i0_flip_true_iff m w p hwp).mpr ⟨hwm1, r, hr1, hrm, hw_run, hw_end⟩
  | true =>
    cases hwp : w p with
    | false =>
      -- Reset at p: I0 m w p must be true
      have hfl : S0 m z p = !(z p) := by
        have hpw : S0 m z p = false := hwp
        rw [hpw, hzp]; rfl
      obtain ⟨hzm1, r, hr1, hrm, hall, hrf, hrt⟩ := (s0_flip_iff m z p).mp hfl
      obtain ⟨a, ha_le, hz_left, hstop⟩ := exists_left_true_run z p hzm1 (m - r)
      have hw_L : w (p - (a : Int) - 1) = true := by
        rcases hstop with ha_eq | hz_prev
        · cases hwL : w (p - (a : Int) - 1) with
          | true => rfl
          | false =>
            exfalso
            have hzL := hz_left (p - (a : Int) - 1) (by omega) (by omega)
            have hflL : S0 m z (p - (a : Int) - 1) = !(z (p - (a : Int) - 1)) := by
              have hLw : S0 m z (p - (a : Int) - 1) = false := hwL
              rw [hLw, hzL]; rfl
            obtain ⟨_, rL, hrL1, hrLm, hallL, hrLf, _⟩ := (s0_flip_iff m z _).mp hflL
            have hlt_r : p - (a : Int) - 1 + (rL : Int) < p + (r : Int) := by omega
            have htrue_here : z (p - (a : Int) - 1 + (rL : Int)) = true := by
              by_cases hcmp : p - (a : Int) - 1 + (rL : Int) ≤ p - 1
              · exact hz_left _ (by omega) hcmp
              · have := hall (p - (a : Int) - 1 + (rL : Int)) (by omega) (by omega)
                rwa [hzp] at this
            rw [htrue_here] at hrLf; cases hrLf
        · have hzL := hz_left (p - (a : Int) - 1) (by omega) (by omega)
          have h := s0_after_false m z (p - (a : Int) - 1)
            (by simpa [show p - (a : Int) - 1 - 1 = p - (a : Int) - 2 by omega] using hz_prev)
          rw [show w (p - (a : Int) - 1) = S0 m z (p - (a : Int) - 1) from rfl, h, hzL]
      have hw_run : ∀ t : Int, p - (a : Int) ≤ t → t ≤ p + (r : Int) → w t = false := by
        intro t ht1 ht2
        by_cases hte : t = p + (r : Int)
        · rw [hte]; exact ((s0_wall_iff m z (p + (r : Int))).mpr ⟨hrf, hrt⟩).1
        · have hzt : z t = true := by
            by_cases hlt : t ≤ p - 1
            · exact hz_left t (by omega) hlt
            · have := hall t (by omega) (by omega); rwa [hzp] at this
          have hztm1 : z (t - 1) = true := by
            by_cases hlt : t - 1 ≤ p - 1
            · exact hz_left (t - 1) (by omega) hlt
            · have := hall (t - 1) (by omega) (by omega); rwa [hzp] at this
          have htrig_t : S0Trig m z t := by
            refine ⟨hztm1, (p + (r : Int) - t).toNat, by omega, by omega, ?_, ?_, ?_⟩
            · intro u hu1 hu2
              rw [hzt]
              by_cases hlt : u ≤ p - 1
              · exact hz_left u (by omega) hlt
              · have := hall u (by omega) (by omega); rwa [hzp] at this
            · rw [show t + (((p + (r : Int) - t).toNat : Nat) : Int) = p + (r : Int) by omega]
              exact hrf
            · rw [show t + (((p + (r : Int) - t).toNat : Nat) : Int) + 1 = p + (r : Int) + 1 by omega]
              exact hrt
          have hfl_t := (s0_flip_iff m z t).mpr htrig_t
          rw [show w t = S0 m z t from rfl, hfl_t, hzt]
          rfl
      have hw_end : w (p + (r : Int) + 1) = true :=
        ((s0_wall_iff m z (p + (r : Int))).mpr ⟨hrf, hrt⟩).2
      have hw_B : a + r = m ∨ w (p - (a : Int) - 2) = false := by
        rcases hstop with ha_eq | hz_prev
        · exact Or.inl (by omega)
        · right
          cases hw2 : w (p - (a : Int) - 2) with
          | false => rfl
          | true =>
            exfalso
            have hfl2 : S0 m z (p - (a : Int) - 2) = !(z (p - (a : Int) - 2)) := by
              have h2w : S0 m z (p - (a : Int) - 2) = true := hw2
              rw [h2w, hz_prev]; rfl
            obtain ⟨_, r2, hr21, _, hall2, hr2f, _⟩ := (s0_flip_iff m z _).mp hfl2
            have hzL := hz_left (p - (a : Int) - 1) (by omega) (by omega)
            by_cases hr2e : r2 = 1
            · subst hr2e
              rw [show p - (a : Int) - 2 + ((1 : Nat) : Int) = p - (a : Int) - 1 by omega,
                  hzL] at hr2f
              cases hr2f
            · have := hall2 (p - (a : Int) - 1) (by omega) (by omega)
              rw [hzL, hz_prev] at this; cases this
      exact (i0_flip_false_iff m w p hwp).mpr ⟨a, r, hr1, by omega, hw_L, hw_run, hw_end, hw_B⟩
    | true =>
      -- Did not reset: I0 m w p must be true
      cases hi : I0 m w p with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨hm1_w, r, hr1, hrm, hw_run, hw_end⟩ := (i0_flip_true_iff m w p hwp).mp hi
        have hnowall_z := s0_no_wall_of_w (m := m) (z := z) (A := p) (B := p + (r : Int))
          (fun q hq1 hq2 ⟨_, h2⟩ => by
            have hq2w : w (q + 1) = true := h2
            have := hw_run (q + 1) (by omega) (by omega)
            rw [hq2w] at this; cases this)
        have ⟨hzr0, hzr1⟩ := (s0_wall_iff m z (p + (r : Int))).mp
          ⟨hw_run (p + (r : Int)) (by omega) (by omega), hw_end⟩
        have hzm1 : z (p - 1) = true := by
          cases hz1 : z (p - 1) with
          | true => rfl
          | false =>
            exfalso
            have hfl1 : S0 m z (p - 1) = !(z (p - 1)) := by
              have h1w : S0 m z (p - 1) = true := hm1_w
              rw [h1w, hz1]; rfl
            obtain ⟨_, r1, hr11, _, hall1, hr1f, _⟩ := (s0_flip_iff m z (p - 1)).mp hfl1
            by_cases hr1e : r1 = 1
            · subst hr1e
              rw [show p - 1 + ((1 : Nat) : Int) = p by omega, hzp] at hr1f; cases hr1f
            · have := hall1 p (by omega) (by omega)
              rw [hzp, hz1] at this; cases this
        have hall_true : ∀ t : Int, p ≤ t → t < p + (r : Int) → z t = true := by
          intro t ht1 ht2
          cases hzt : z t with
          | true => rfl
          | false =>
            exfalso
            have hex : ∃ s : Int, p + 1 ≤ s ∧ s ≤ t ∧ z (s - 1) = true ∧ z s = false := by
              obtain ⟨k, hk⟩ : ∃ k : Nat, t = p + (k : Int) := ⟨(t - p).toNat, by omega⟩
              suffices ∀ j : Nat, z (p + (j : Int)) = false →
                  ∃ s : Int, p + 1 ≤ s ∧ s ≤ p + (j : Int) ∧ z (s - 1) = true ∧ z s = false by
                have := this k (hk ▸ hzt)
                rwa [← hk] at this
              intro j
              induction j with
              | zero => intro h0; simp at h0; rw [hzp] at h0; cases h0
              | succ j ih =>
                intro hj
                cases hprev : z (p + (j : Int)) with
                | false =>
                  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ih hprev
                  exact ⟨s, hs1, by omega, hs3, hs4⟩
                | true =>
                  exact ⟨p + ((j + 1 : Nat) : Int), by omega, by omega,
                    by rwa [show p + ((j + 1 : Nat) : Int) - 1 = p + (j : Int) by omega], hj⟩
            obtain ⟨s, hs1, hs2, hs_prev, hs_f⟩ := hex
            have htrig_s : S0Trig m z s := by
              refine ⟨hs_prev, (p + (r : Int) - s).toNat, by omega, by omega, ?_, ?_, ?_⟩
              · intro u hu1 hu2
                rw [hs_f]
                exact no_wall_mono hnowall_z (by omega) hu1 (by omega) hs_f
              · rw [show s + (((p + (r : Int) - s).toNat : Nat) : Int) = p + (r : Int) by omega]
                exact hzr0
              · rw [show s + (((p + (r : Int) - s).toNat : Nat) : Int) + 1 = p + (r : Int) + 1 by omega]
                exact hzr1
            have hws := (s0_flip_iff m z s).mpr htrig_s
            rw [hs_f] at hws
            have := hw_run s hs1 (by omega)
            rw [show w s = S0 m z s from rfl, hws] at this; cases this
        have htrig_p : S0Trig m z p :=
          ⟨hzm1, r, hr1, hrm, fun t ht1 ht2 => by rw [hall_true t ht1 ht2, hzp], hzr0, hzr1⟩
        have hfl_p := (s0_flip_iff m z p).mpr htrig_p
        rw [show S0 m z p = w p from rfl, hwp, hzp] at hfl_p
        cases hfl_p

private theorem piB_cascadeRule_eq_S0 (m s : Nat) (q0 : Bool) (x : Int → Bool) (i p : Int) :
    xor (PiB 1 (cascadeRule m s q0) x (i + (p - 1) * (s : Int))) q0 =
      S0 m (fun q => x (i + q * (s : Int))) p := by
  unfold PiB cascadeRule S0
  have hcancel : ∀ a : Bool, xor (xor a q0) q0 = a := by intro a; cases a <;> cases q0 <;> rfl
  rw [hcancel]
  have hidx : ∀ k : Nat, ((1 : Nat) : Int) * (i + (p - 1) * (s : Int)) + ((k * s : Nat) : Int) =
      i + (p + (k : Int) - 1) * (s : Int) := by
    intro k; push_cast; rw [Int.one_mul]
    calc i + (p - 1) * (s : Int) + (k : Int) * (s : Int)
        = i + ((p - 1) + (k : Int)) * (s : Int) := by rw [Int.add_assoc, ← Int.add_mul]
      _ = i + (p + (k : Int) - 1) * (s : Int) := by congr 2; omega
  have h0 : ((1 : Nat) : Int) * (i + (p - 1) * (s : Int)) + ((0 : Nat) : Int) =
      i + (p - 1) * (s : Int) := by omega
  have hs : ((1 : Nat) : Int) * (i + (p - 1) * (s : Int)) + ((s : Nat) : Int) =
      i + p * (s : Int) := by
    have := hidx 1
    simp only [Nat.one_mul, Int.natCast_one] at this
    rwa [show p + 1 - 1 = p by omega] at this
  dsimp only
  simp only [h0, hs]
  congr 1; congr 1; congr 1; funext r0
  have h1 : ((1 : Nat) : Int) * (i + (p - 1) * (s : Int)) + (((r0.val + 1 + 1) * s : Nat) : Int) =
      i + (p + ((r0.val + 1 : Nat) : Int)) * (s : Int) := by
    rw [hidx (r0.val + 1 + 1)]; congr 2; push_cast; omega
  have h2 : ((1 : Nat) : Int) * (i + (p - 1) * (s : Int)) + (((r0.val + 1 + 2) * s : Nat) : Int) =
      i + (p + ((r0.val + 1 : Nat) : Int) + 1) * (s : Int) := by
    rw [hidx (r0.val + 1 + 2)]; congr 2; push_cast; omega
  simp only [h1, h2]
  congr 1; congr 1; congr 1; funext d
  have hd : ((1 : Nat) : Int) * (i + (p - 1) * (s : Int)) + (((d.val + 1) * s : Nat) : Int) =
      i + (p + (d.val : Int)) * (s : Int) := by
    rw [hidx (d.val + 1)]; congr 2; push_cast; omega
  rw [hd]

private theorem piB_cascadeInvRule_eq_I0 (m s : Nat) (q0 : Bool) (y : Int → Bool) (i : Int) :
    PiB 1 (cascadeInvRule m s q0) y (i - (((m + 1) * s : Nat) : Int)) =
      I0 m (fun p => xor (y (i + (p - 1) * (s : Int))) q0) 0 := by
  unfold PiB cascadeInvRule I0
  have hidx : ∀ k : Nat,
      ((1 : Nat) : Int) * (i - (((m + 1) * s : Nat) : Int)) + ((k * s : Nat) : Int) =
      i + (((k : Int) - (m : Int)) - 1) * (s : Int) := by
    intro k; push_cast
    rw [Int.one_mul, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.one_mul]
    omega
  dsimp only
  simp only [hidx]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hm1s : (((m - 1 : Nat) : Int) - (m : Int) - 1) = 0 - 1 - 1 := by omega
    have hstep : ∀ (a : Nat), a < m →
        (((m - a - 1 : Nat) : Int) - (m : Int) - 1) = 0 - (a : Int) - 1 - 1 := by
      intro a ha
      have hnat : (m - a - 1) + a + 1 = m := by omega
      have hint := congrArg (fun n : Nat => (n : Int)) hnat
      simp only [Int.natCast_add, Int.natCast_one] at hint; omega
    have hprev : ∀ (a r : Nat), 1 ≤ r → a + r < m →
        (((m - (a + 2) : Nat) : Int) - (m : Int) - 1) = 0 - (a : Int) - 2 - 1 := by
      intro a r hr har
      have hnat : (m - (a + 2)) + (a + 2) = m := by omega
      have hint := congrArg (fun n : Nat => (n : Int)) hnat
      simp only [Int.natCast_add] at hint; omega
    have hcenter : ((m : Int) - (m : Int) - 1) = 0 - 1 := by omega
    simp only [hcenter, hm1s]
    have hcond : ∀ (c : Bool) (t1 e1 t2 e2 : Bool),
        t1 = t2 → e1 = e2 → xor c (if c then t1 else e1) = xor c (if c then t2 else e2) := by
      intro c t1 e1 t2 e2 h1 h2; rw [h1, h2]
    apply hcond
    · congr 1; congr 1; funext r0
      have hR : (((m + (r0.val + 1) + 1 : Nat) : Int) - (m : Int) - 1) =
          0 + ((r0.val + 1 : Nat) : Int) + 1 - 1 := by push_cast; omega
      rw [hR]; congr 1; congr 1; congr 1; funext d
      have hD : (((m + d.val + 1 : Nat) : Int) - (m : Int) - 1) =
          0 + (d.val : Int) + 1 - 1 := by push_cast; omega
      rw [hD]
    · congr 1; funext a; congr 1; funext r0
      have hL : (((m - a.val - 1 : Nat) : Int) - (m : Int) - 1) =
          0 - (a.val : Int) - 1 - 1 := hstep a.val a.isLt
      have hR : (((m + (r0.val + 1) + 1 : Nat) : Int) - (m : Int) - 1) =
          0 + ((r0.val + 1 : Nat) : Int) + 1 - 1 := by push_cast; omega
      rw [hL, hR]
      have hall_eq :
          ((List.finRange (a.val + (r0.val + 1) + 1)).all fun d : Fin (a.val + (r0.val + 1) + 1) =>
            !(xor (y (i + ((((m - a.val + d.val : Nat) : Int) - (m : Int)) - 1) * (s : Int))) q0)) =
          ((List.finRange (a.val + (r0.val + 1) + 1)).all fun d : Fin (a.val + (r0.val + 1) + 1) =>
            !(xor (y (i + (0 - (a.val : Int) + (d.val : Int) - 1) * (s : Int))) q0)) := by
        congr 1; funext d
        have hD : (((m - a.val + d.val : Nat) : Int) - (m : Int) - 1) =
            0 - (a.val : Int) + (d.val : Int) - 1 := by omega
        rw [hD]
      rw [hall_eq]
      by_cases heqm : a.val + (r0.val + 1) = m
      · simp [heqm]
      · have hlt : a.val + (r0.val + 1) < m := by omega
        have hB := hprev a.val (r0.val + 1) (by omega) hlt
        simp [heqm, hB]

/-- Two-sided shifted local invertibility of the marker-cascade family for all orders `m ≥ 1`,
spacings `s ≥ 1`, and Boolean offsets `q0`. -/
theorem cascade_two_sided_inverse (m s : Nat) (hm : 1 ≤ m) (_hs : 1 ≤ s) (q0 : Bool) :
    (∀ (x : Int → Bool) (i : Int),
      PiB 1 (cascadeInvRule m s q0) (PiB 1 (cascadeRule m s q0) x)
        (i - (((m + 1) * s : Nat) : Int)) = x i) ∧
    (∀ (y : Int → Bool) (i : Int),
      PiB 1 (cascadeRule m s q0)
        (fun j => PiB 1 (cascadeInvRule m s q0) y (j - (((m + 1) * s : Nat) : Int))) i = y i) := by
  have hLeft : ∀ (x : Int → Bool) (i : Int),
      PiB 1 (cascadeInvRule m s q0) (PiB 1 (cascadeRule m s q0) x)
        (i - (((m + 1) * s : Nat) : Int)) = x i := by
    intro x i
    rw [piB_cascadeInvRule_eq_I0]
    have hfun : (fun p : Int =>
        xor (PiB 1 (cascadeRule m s q0) x (i + (p - 1) * (s : Int))) q0) =
        S0 m (fun q => x (i + q * (s : Int))) :=
      funext (piB_cascadeRule_eq_S0 m s q0 x i)
    rw [hfun, i0_s0_id m hm]
    simp
  have hRight : ∀ (y : Int → Bool) (i : Int),
      PiB 1 (cascadeRule m s q0)
        (fun j => PiB 1 (cascadeInvRule m s q0) y (j - (((m + 1) * s : Nat) : Int))) i = y i := by
    intro y
    have h := shift_local_left_inv_imp_right_inv
      ((m + 2) * s + 1 - 1) ((((m + 1) * s : Nat) : Int).natAbs + ((2 * m + 1) * s + 1))
      (PiB 1 (cascadeRule m s q0))
      (fun z j => PiB 1 (cascadeInvRule m s q0) z (j - (((m + 1) * s : Nat) : Int)))
      (piB_one_shiftCommutes _) (piB_one_originLocal _)
      (shifted_piB_shiftCommutes _ _) (shifted_piB_originLocal _ _)
      (fun x => funext (hLeft x)) y
    exact congrFun h
  exact ⟨hLeft, hRight⟩

/-! ## Section 3: Minimal span, exact ANF degree, non-involutivity, and Rule 30 factor gap -/

private theorem mul_s_ne (a b s : Nat) (hs : 1 ≤ s) (h : a ≠ b) : a * s ≠ b * s :=
  fun heq => h (Nat.eq_of_mul_eq_mul_right (by omega) heq)

private theorem mul_s_zero_ne (a s : Nat) (hs : 1 ≤ s) (h : a ≠ 0) : a * s ≠ 0 := by
  have := mul_s_ne a 0 s hs h; simpa using this

private theorem s_ne_mul (b s : Nat) (hs : 1 ≤ s) (h : 1 ≠ b) : s ≠ b * s := by
  have := mul_s_ne 1 b s hs h; simpa using this

private theorem distinct_finRange (n : Nat) : DistinctList (List.finRange n) := by
  have hconv : ∀ {α : Type} (l : List α), l.Nodup → DistinctList l := by
    intro α l hl
    induction l with
    | nil => exact .nil
    | cons a as ih => rw [List.nodup_cons] at hl; exact .cons hl.1 (ih hl.2)
  exact hconv _ (List.nodup_finRange n)

private theorem cascadeRule_minimalSpan (m s : Nat) (hm : 1 ≤ m) (hs : 1 ≤ s) (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ (m + 2) * s + 1) (cascadeRule m s q0) := by
  have heval_base : ∀ (b0 bR : Bool),
      let u : Fin ((m + 2) * s + 1) → Bool := fun j =>
        (b0 && decide (j.val = 0)) || (bR && decide (j.val = (m + 2) * s))
      cascadeRule m s q0 u = xor (b0 && bR) q0 := by
    intro b0 bR u
    unfold cascadeRule
    have hne_s0 : s ≠ 0 := by omega
    have hne_sR : s ≠ (m + 2) * s := s_ne_mul (m + 2) s hs (by omega)
    have hne_0R : 0 ≠ (m + 2) * s := (mul_s_zero_ne (m + 2) s hs (by omega)).symm
    have hus : u ⟨s, s_lt_mul (m + 2) s (by omega)⟩ = false := by
      dsimp only [u]; simp [hne_s0, hne_sR]
    have hu0 : u ⟨0, by omega⟩ = b0 := by dsimp only [u]; simp [hne_0R]
    have hany : ((List.finRange m).any fun r0 : Fin m =>
        ((List.finRange (r0.val + 1)).all fun d : Fin (r0.val + 1) =>
          u ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ == u ⟨s, s_lt_mul (m + 2) s (by omega)⟩) &&
        !(u ⟨(r0.val + 1 + 1) * s, mul_s_lt _ _ s (by omega)⟩) &&
        u ⟨(r0.val + 1 + 2) * s, mul_s_lt _ _ s (by omega)⟩) = bR := by
      rw [Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · rintro ⟨r0, _, hbody⟩
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at hbody
        obtain ⟨⟨_, _⟩, ht⟩ := hbody
        dsimp only [u] at ht
        have hne1 : (r0.val + 1 + 2) * s ≠ 0 := mul_s_zero_ne _ s hs (by omega)
        simp [hne1] at ht
        exact ht.1
      · intro hbR
        refine ⟨⟨m - 1, by omega⟩, List.mem_finRange _, ?_⟩
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true']
        have hrm : m - 1 + 1 = m := by omega
        simp only [hrm, hus]
        refine ⟨⟨fun d _ => ?_, ?_⟩, ?_⟩
        · dsimp only [u]
          have h1 : (d.val + 1) * s ≠ 0 := mul_s_zero_ne _ s hs (by omega)
          have h2 : (d.val + 1) * s ≠ (m + 2) * s := mul_s_ne _ _ s hs (by omega)
          simp [h1, h2]
        · dsimp only [u]
          have h1 : (m + 1) * s ≠ 0 := mul_s_zero_ne _ s hs (by omega)
          have h2 : (m + 1) * s ≠ (m + 2) * s := mul_s_ne _ _ s hs (by omega)
          simp [h1, h2]
        · dsimp only [u]
          simp [hbR]
    dsimp only
    rw [hany, hus, hu0, Bool.false_xor]
  constructor
  · refine ⟨fun j => decide (j.val = (m + 2) * s),
            fun j => decide (j.val = 0) || decide (j.val = (m + 2) * s), ?_, ?_⟩
    · intro j hj; simp [hj]
    · have h1 := heval_base false true
      have h2 := heval_base true true
      dsimp only at h1 h2
      simp only [Bool.false_and, Bool.true_and, Bool.false_or] at h1 h2
      rw [h1, h2]
      cases q0 <;> decide
  · refine ⟨fun j => decide (j.val = 0),
            fun j => decide (j.val = 0) || decide (j.val = (m + 2) * s), ?_, ?_⟩
    · intro j hj
      have hne : j.val ≠ (m + 2) * s := by omega
      simp [hne]
    · have h1 := heval_base true false
      have h2 := heval_base true true
      dsimp only at h1 h2
      simp only [Bool.false_and, Bool.true_and, Bool.or_false] at h1 h2
      rw [h1, h2]
      cases q0 <;> decide

private theorem cascadeInvRule_minimalSpan (m s : Nat) (hm : 1 ≤ m) (hs : 1 ≤ s) (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ (2 * m + 1) * s + 1) (cascadeInvRule m s q0) := by
  have hshift : ∀ (v : Fin ((2 * m + 1) * s + 1) → Bool),
      cascadeInvRule m s q0 v = cascadeInvRule m s false (fun j => xor (v j) q0) := by
    intro v; unfold cascadeInvRule; simp only [Bool.xor_false]
  have hleft_false : cascadeInvRule m s false (fun j => decide (j.val = (m + 2) * s)) = false := by
    unfold cascadeInvRule
    simp only [Bool.xor_false]
    have hms : m * s ≠ (m + 2) * s := mul_s_ne _ _ s hs (by omega)
    simp only [hms, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨a, _, hany⟩
    rw [List.any_eq_true] at hany
    obtain ⟨r0, _, hbody⟩ := hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨⟨⟨hL, _⟩, _⟩, _⟩ := hbody
    exact mul_s_ne _ _ s hs (by omega) hL
  have hleft_true : cascadeInvRule m s false
      (fun j => decide (j.val = 0) || decide (j.val = (m + 2) * s)) = true := by
    unfold cascadeInvRule
    simp only [Bool.xor_false]
    have hms0 : m * s ≠ 0 := mul_s_zero_ne _ s hs (by omega)
    have hmsR : m * s ≠ (m + 2) * s := mul_s_ne _ _ s hs (by omega)
    simp only [hms0, hmsR, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    rw [List.any_eq_true]
    refine ⟨⟨m - 1, by omega⟩, List.mem_finRange _, ?_⟩
    rw [List.any_eq_true]
    refine ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
               decide_eq_true_eq]
    have ha : m - (m - 1) - 1 = 0 := by omega
    have hR : m + (0 + 1) + 1 = m + 2 := by omega
    have heqm : m - 1 + (0 + 1) = m := by omega
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Or.inl heqm⟩
    · simp [ha]
    · intro d _
      have hd1 : (m - (m - 1) + d.val) * s ≠ 0 := mul_s_zero_ne _ s hs (by omega)
      have hd2 : (m - (m - 1) + d.val) * s ≠ (m + 2) * s := mul_s_ne _ _ s hs (by omega)
      simp [hd1, hd2]
    · simp [hR]
  have hright_false : cascadeInvRule m s false (fun j => decide (j.val = (m - 1) * s)) = false := by
    unfold cascadeInvRule
    simp only [Bool.xor_false]
    have hms : m * s ≠ (m - 1) * s := mul_s_ne _ _ s hs (by omega)
    simp only [hms, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
    rintro ⟨a, _, hany⟩
    rw [List.any_eq_true] at hany
    obtain ⟨r0, _, hbody⟩ := hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
    obtain ⟨⟨_, hR⟩, _⟩ := hbody
    exact mul_s_ne _ _ s hs (by omega) hR
  have hright_true : cascadeInvRule m s false
      (fun j => decide (j.val = (m - 1) * s) || decide (j.val = (2 * m + 1) * s)) = true := by
    unfold cascadeInvRule
    simp only [Bool.xor_false]
    have hms1 : m * s ≠ (m - 1) * s := mul_s_ne _ _ s hs (by omega)
    have hms2 : m * s ≠ (2 * m + 1) * s := mul_s_ne _ _ s hs (by omega)
    simp only [hms1, hms2, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
    rw [List.any_eq_true]
    refine ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩
    rw [List.any_eq_true]
    refine ⟨⟨m - 1, by dsimp only; omega⟩, List.mem_finRange _, ?_⟩
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', Bool.or_eq_true,
               decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Or.inl (by omega)⟩
    · simp
    · intro d _
      have hdlt : d.val < 0 + (m - 1 + 1) + 1 := d.isLt
      have hd1 : (m + d.val) * s ≠ (m - 1) * s := mul_s_ne _ _ s hs (by omega)
      have hd2 : (m + d.val) * s ≠ (2 * m + 1) * s := mul_s_ne _ _ s hs (by omega)
      simp only [Nat.sub_zero, hd1, hd2, decide_false, Bool.false_or]
    · have hR : m + (m - 1 + 1) + 1 = 2 * m + 1 := by omega
      simp [hR]
  have hcancel : ∀ a : Bool, xor (xor a q0) q0 = a := by intro a; cases a <;> cases q0 <;> rfl
  constructor
  · refine ⟨fun j => xor (decide (j.val = (m + 2) * s)) q0,
            fun j => xor (decide (j.val = 0) || decide (j.val = (m + 2) * s)) q0, ?_, ?_⟩
    · intro j hj; simp [hj]
    · rw [hshift, hshift]
      simp only [hcancel, hleft_false, hleft_true, ne_eq, Bool.false_eq_true, not_false_eq_true]
  · refine ⟨fun j => xor (decide (j.val = (m - 1) * s)) q0,
            fun j => xor (decide (j.val = (m - 1) * s) || decide (j.val = (2 * m + 1) * s)) q0,
            ?_, ?_⟩
    · intro j hj
      have hne : j.val ≠ (2 * m + 1) * s := by omega
      simp [hne]
    · rw [hshift, hshift]
      simp only [hcancel, hright_false, hright_true, ne_eq, Bool.false_eq_true, not_false_eq_true]

private theorem iterBoolDeriv_flip_pull_front {w : Nat} (k : Fin w) :
    ∀ (coords : List (Fin w)), DistinctList coords → k ∈ coords →
      ∃ rest : List (Fin w),
        k ∉ rest ∧
        DistinctList rest ∧
        rest.length + 1 = coords.length ∧
        (∀ x, x ∈ coords ↔ x = k ∨ x ∈ rest) ∧
        ∀ (f : (Fin w → Bool) → Bool) (u : Fin w → Bool),
          iterBoolDeriv w coords f u = iterBoolDeriv w (k :: rest) f u
  | [], _, hk => by cases hk
  | a :: as, hd, hk => by
    rcases hd with _ | ⟨hnin, hdas⟩
    by_cases hka : k = a
    · subst hka
      exact ⟨as, hnin, hdas, rfl, fun x => List.mem_cons, fun _ _ => rfl⟩
    · have hkas : k ∈ as := (List.mem_cons.mp hk).resolve_left hka
      obtain ⟨rest, hknin, hdrest, hlen, hmem, heq⟩ :=
        iterBoolDeriv_flip_pull_front k as hdas hkas
      refine ⟨a :: rest, fun hm => (List.mem_cons.mp hm).elim hka hknin,
              .cons (fun hm => hnin ((hmem a).mpr (Or.inr hm))) hdrest,
              by simp [hlen], ?_, fun f u => ?_⟩
      · intro x; constructor
        · intro hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact Or.inr (List.mem_cons_self ..)
          · rcases (hmem x).mp hrest with rfl | hr
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem a hr)
        · rintro (hxk | hrest)
          · exact List.mem_cons_of_mem a ((hmem x).mpr (Or.inl hxk))
          · rcases List.mem_cons.mp hrest with rfl | hr
            · exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem a ((hmem x).mpr (Or.inr hr))
      · change boolDeriv w a (iterBoolDeriv w as f) u =
               boolDeriv w k (boolDeriv w a (iterBoolDeriv w rest f)) u
        have h1 : iterBoolDeriv w as f = boolDeriv w k (iterBoolDeriv w rest f) :=
          funext (heq f)
        rw [h1, boolDeriv_comm]

private theorem flipList_comm_single {w : Nat} (k : Fin w) :
    ∀ (L : List (Fin w)) (u : Fin w → Bool),
      flipAtFin w k (L.foldr (flipAtFin w) u) = L.foldr (flipAtFin w) (flipAtFin w k u)
  | [], _ => rfl
  | a :: as, u => by
    dsimp only [List.foldr]
    rw [flipAtFin_comm w k a, flipList_comm_single k as u]

private theorem iterBoolDeriv_conj_flipList {w : Nat} (coords : List (Fin w))
    (M : List (Fin w)) (f : (Fin w → Bool) → Bool)
    (hinv : ∀ v, f (M.foldr (flipAtFin w) v) = f v) (u : Fin w → Bool) :
    iterBoolDeriv w coords f (M.foldr (flipAtFin w) u) = iterBoolDeriv w coords f u := by
  induction coords generalizing u with
  | nil => exact hinv u
  | cons i is ih =>
    change xor (iterBoolDeriv w is f (M.foldr (flipAtFin w) u))
               (iterBoolDeriv w is f (flipAtFin w i (M.foldr (flipAtFin w) u))) =
           xor (iterBoolDeriv w is f u) (iterBoolDeriv w is f (flipAtFin w i u))
    rw [flipList_comm_single i M u, ih u, ih (flipAtFin w i u)]

private theorem exists_not_mem_of_lt_length {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), DistinctList xs → ys.length < xs.length → ∃ x ∈ xs, x ∉ ys
  | [], _, _, hlt => by simp at hlt
  | x :: xs, ys, .cons hnin hdx, hlt => by
    by_cases hx : x ∈ ys
    · let ys' := ys.erase x
      have hlen_er : (ys.erase x).length + 1 = ys.length := by
        have h1 := List.length_erase_of_mem hx
        have h2 := List.length_pos_of_mem hx
        omega
      obtain ⟨z, hz_xs, hz_not⟩ := exists_not_mem_of_lt_length xs ys' hdx (by dsimp only [ys']; simp at hlt; omega)
      have hz_ne : z ≠ x := fun heq => hnin (heq ▸ hz_xs)
      refine ⟨z, List.mem_cons_of_mem x hz_xs, fun hm => hz_not ?_⟩
      exact (List.mem_erase_of_ne hz_ne).mpr hm
    · exact ⟨x, List.mem_cons_self .., hx⟩

private theorem iterBoolDeriv_zero_of_distinct_flip_inv {w : Nat}
    (coords M : List (Fin w)) (hdis : DistinctList coords) (hMdis : DistinctList M)
    (hMne : M ≠ []) (hsub : ∀ k ∈ M, k ∈ coords)
    (f : (Fin w → Bool) → Bool)
    (hinv : ∀ v, f (M.foldr (flipAtFin w) v) = f v)
    (u : Fin w → Bool) :
    iterBoolDeriv w coords f u = false := by
  have hderiv_flip_inv : ∀ (cs : List (Fin w)) (j : Fin w) (h : (Fin w → Bool) → Bool)
      (v : Fin w → Bool), j ∈ cs →
      iterBoolDeriv w cs h (flipAtFin w j v) = iterBoolDeriv w cs h v := by
    intro cs j h v hj
    induction cs generalizing v with
    | nil => cases hj
    | cons a as ih =>
      rcases List.mem_cons.mp hj with rfl | hmem
      · change xor (iterBoolDeriv w as h (flipAtFin w j v))
                   (iterBoolDeriv w as h (flipAtFin w j (flipAtFin w j v))) =
               xor (iterBoolDeriv w as h v) (iterBoolDeriv w as h (flipAtFin w j v))
        have hff : flipAtFin w j (flipAtFin w j v) = v := by
          funext q; unfold flipAtFin; by_cases hq : q = j <;> simp [hq]
        rw [hff, Bool.xor_comm]
      · change xor (iterBoolDeriv w as h (flipAtFin w j v))
                   (iterBoolDeriv w as h (flipAtFin w a (flipAtFin w j v))) =
               xor (iterBoolDeriv w as h v) (iterBoolDeriv w as h (flipAtFin w a v))
        rw [flipAtFin_comm w a j v, ih v hmem, ih (flipAtFin w a v) hmem]
  cases M with
  | nil => exact False.elim (hMne rfl)
  | cons k0 ks =>
    rcases hMdis with _ | ⟨hk0_nin, _⟩
    obtain ⟨rest, _, _, _, hmem, heq⟩ :=
      iterBoolDeriv_flip_pull_front k0 coords hdis (hsub k0 (List.mem_cons_self ..))
    rw [heq f u]
    let g := iterBoolDeriv w rest f
    have hks_sub : ∀ j ∈ ks, j ∈ rest := fun j hj =>
      ((hmem j).mp (hsub j (List.mem_cons_of_mem k0 hj))).resolve_left
        (fun hjk => hk0_nin (hjk ▸ hj))
    have hdrop : ∀ (L : List (Fin w)) (v : Fin w → Bool),
        (∀ j ∈ L, j ∈ rest) → g (L.foldr (flipAtFin w) v) = g v := by
      intro L v hL
      induction L generalizing v with
      | nil => rfl
      | cons j js ih =>
        dsimp only [List.foldr, g]
        rw [hderiv_flip_inv rest j f _ (hL j (List.mem_cons_self ..))]
        exact ih v (fun q hq => hL q (List.mem_cons_of_mem j hq))
    have htot := iterBoolDeriv_conj_flipList rest (k0 :: ks) f hinv u
    dsimp only [List.foldr] at htot
    rw [flipList_comm_single k0 ks u] at htot
    have hdrop_ks : iterBoolDeriv w rest f (ks.foldr (flipAtFin w) (flipAtFin w k0 u)) =
        iterBoolDeriv w rest f (flipAtFin w k0 u) :=
      hdrop ks (flipAtFin w k0 u) hks_sub
    rw [hdrop_ks] at htot
    change xor (g u) (g (flipAtFin w k0 u)) = false
    dsimp only [g]
    rw [htot, Bool.xor_self]

private theorem iterBoolDeriv_foldr_xor {w : Nat} (coords : List (Fin w)) :
    ∀ (ps : List ((Fin w → Bool) → Bool)) (u : Fin w → Bool),
      iterBoolDeriv w coords (fun v => ps.foldr (fun p acc => xor (p v) acc) false) u =
        ps.foldr (fun p acc => xor (iterBoolDeriv w coords p u) acc) false
  | [], u => by
    cases coords with
    | nil => rfl
    | cons i is => exact iterBoolDeriv_const w (i :: is) (by simp) false u
  | p :: ps, u => by
    dsimp only [List.foldr]
    rw [iterBoolDeriv_xor, iterBoolDeriv_foldr_xor coords ps u]

private def eqVecBool (w : Nat) (v target : Fin w → Bool) : Bool :=
  (List.finRange w).all fun q => v q == target q

private theorem eqVecBool_eq_true_iff {w : Nat} (v target : Fin w → Bool) :
    eqVecBool w v target = true ↔ v = target := by
  unfold eqVecBool
  rw [List.all_eq_true]
  constructor
  · intro h; funext q; exact beq_iff_eq.mp (h q (List.mem_finRange q))
  · intro heq q _; rw [heq]; simp

private theorem iterBoolDeriv_point_true {w : Nat} :
    ∀ (coords : List (Fin w)) (target u : Fin w → Bool),
      DistinctList coords →
      (∀ q : Fin w, q ∉ coords → u q = target q) →
      iterBoolDeriv w coords (fun v => eqVecBool w v target) u = true
  | [], target, u, _, hag => by
    have heq : u = target := funext fun q => hag q (by simp)
    exact (eqVecBool_eq_true_iff u target).mpr heq
  | i :: is, target, u, .cons hnin hdis, hag => by
    change xor (iterBoolDeriv w is (fun v => eqVecBool w v target) u)
               (iterBoolDeriv w is (fun v => eqVecBool w v target) (flipAtFin w i u)) = true
    have hzero : ∀ (cs : List (Fin w)) (v : Fin w → Bool), i ∉ cs → v i ≠ target i →
        iterBoolDeriv w cs (fun x => eqVecBool w x target) v = false := by
      intro cs v hi hne
      induction cs generalizing v with
      | nil =>
        change eqVecBool w v target = false
        rw [Bool.eq_false_iff, ne_eq, eqVecBool_eq_true_iff]
        exact fun heq => hne (congrFun heq i)
      | cons a as ih =>
        have hia : i ≠ a := fun heq => hi (heq ▸ List.mem_cons_self ..)
        have hias : i ∉ as := fun hm => hi (List.mem_cons_of_mem a hm)
        change xor (iterBoolDeriv w as _ v) (iterBoolDeriv w as _ (flipAtFin w a v)) = false
        rw [ih v hias hne, ih (flipAtFin w a v) hias (by unfold flipAtFin; simp [hia, hne])]
        rfl
    by_cases hui : u i = target i
    · have h1 := iterBoolDeriv_point_true is target u hdis (fun q hq => by
        by_cases hqi : q = i
        · subst hqi; exact hui
        · exact hag q (fun hm => (List.mem_cons.mp hm).elim hqi hq))
      have h2 := hzero is (flipAtFin w i u) hnin (by unfold flipAtFin; simp [hui])
      rw [h1, h2]; rfl
    · have h1 := hzero is u hnin hui
      have h2 := iterBoolDeriv_point_true is target (flipAtFin w i u) hdis (fun q hq => by
        by_cases hqi : q = i
        · rw [hqi]; unfold flipAtFin; simp; cases hu : u i <;> cases ht : target i <;> simp_all
        · unfold flipAtFin; simp [hqi]; exact hag q (fun hm => (List.mem_cons.mp hm).elim hqi hq))
      rw [h1, h2]; rfl

private theorem iterBoolDeriv_congr_on_subcube {w : Nat} :
    ∀ (coords : List (Fin w)) (f g : (Fin w → Bool) → Bool) (u : Fin w → Bool),
      (∀ v : Fin w → Bool, (∀ q : Fin w, q ∉ coords → v q = u q) → f v = g v) →
      iterBoolDeriv w coords f u = iterBoolDeriv w coords g u
  | [], f, g, u, h => h u (fun _ _ => rfl)
  | i :: is, f, g, u, h => by
    change xor (iterBoolDeriv w is f u) (iterBoolDeriv w is f (flipAtFin w i u)) =
           xor (iterBoolDeriv w is g u) (iterBoolDeriv w is g (flipAtFin w i u))
    have h1 := iterBoolDeriv_congr_on_subcube is f g u (fun v hv => h v (fun q hq => by
      exact hv q (fun hm => hq (List.mem_cons_of_mem i hm))))
    have h2 := iterBoolDeriv_congr_on_subcube is f g (flipAtFin w i u) (fun v hv => h v (fun q hq => by
      have hqi : q ≠ i := fun heq => hq (heq ▸ List.mem_cons_self ..)
      have := hv q (fun hm => hq (List.mem_cons_of_mem i hm))
      unfold flipAtFin at this; rwa [ite_eq_right hqi] at this))
    rw [h1, h2]

private def cascadeClause (m s : Nat) (r0 : Fin m) (u : Fin ((m + 2) * s + 1) → Bool) : Bool :=
  let r := r0.val + 1
  u ⟨0, by omega⟩ &&
  ((List.finRange r).all fun d : Fin r =>
    u ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ == u ⟨s, s_lt_mul (m + 2) s (by omega)⟩) &&
  !(u ⟨(r + 1) * s, mul_s_lt _ _ s (by omega)⟩) &&
  u ⟨(r + 2) * s, mul_s_lt _ _ s (by omega)⟩

private theorem cascadeRule_eq_xor_clauses (m s : Nat) (q0 : Bool)
    (u : Fin ((m + 2) * s + 1) → Bool) :
    cascadeRule m s q0 u =
      xor (xor (u ⟨s, s_lt_mul (m + 2) s (by omega)⟩)
        (((List.finRange m).map (cascadeClause m s)).foldr (fun p acc => xor (p u) acc) false)) q0 := by
  have hdisj : ∀ (i j : Nat) (hi : i < m) (hj : j < m), i ≠ j →
      ¬(cascadeClause m s ⟨i, hi⟩ u = true ∧ cascadeClause m s ⟨j, hj⟩ u = true) := by
    intro i j hi hj hne ⟨h1, h2⟩
    unfold cascadeClause at h1 h2
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1 h2
    by_cases hlt : i < j
    · obtain ⟨⟨⟨_, hall2⟩, hf2⟩, _⟩ := h2
      obtain ⟨⟨⟨_, _⟩, hf1⟩, ht1⟩ := h1
      have hsame := hall2 ⟨i + 1, by omega⟩ (List.mem_finRange _)
      have hsame0 : u ⟨(i + 2) * s, mul_s_lt _ _ s (by omega)⟩ =
          u ⟨s, s_lt_mul (m + 2) s (by omega)⟩ := by
        simpa only [show i + 1 + 1 = i + 2 by omega] using hsame
      by_cases hstep : i + 1 = j
      · have ht1' : u ⟨(j + 2) * s, mul_s_lt _ _ s (by omega)⟩ = true := by
          simpa only [show i + 1 + 2 = j + 2 by omega] using ht1
        have hf2' : u ⟨(j + 2) * s, mul_s_lt _ _ s (by omega)⟩ = false := by
          simpa only [show j + 1 + 1 = j + 2 by omega] using hf2
        rw [ht1'] at hf2'; cases hf2'
      · have hsame2 := hall2 ⟨i + 2, by omega⟩ (List.mem_finRange _)
        have hf1' : u ⟨(i + 2) * s, mul_s_lt _ _ s (by omega)⟩ = false := by
          simpa only [show i + 1 + 1 = i + 2 by omega] using hf1
        have ht1' : u ⟨(i + 3) * s, mul_s_lt _ _ s (by omega)⟩ = true := by
          simpa only [show i + 1 + 2 = i + 3 by omega] using ht1
        have hsame2' : u ⟨(i + 3) * s, mul_s_lt _ _ s (by omega)⟩ =
            u ⟨s, s_lt_mul (m + 2) s (by omega)⟩ := by
          simpa only [show i + 2 + 1 = i + 3 by omega] using hsame2
        rw [hf1'] at hsame0
        rw [ht1', ← hsame0] at hsame2'
        cases hsame2'
    · have hgt : j < i := by omega
      obtain ⟨⟨⟨_, hall1⟩, hf1⟩, _⟩ := h1
      obtain ⟨⟨⟨_, _⟩, hf2⟩, ht2⟩ := h2
      have hsame := hall1 ⟨j + 1, by omega⟩ (List.mem_finRange _)
      have hsame0 : u ⟨(j + 2) * s, mul_s_lt _ _ s (by omega)⟩ =
          u ⟨s, s_lt_mul (m + 2) s (by omega)⟩ := by
        simpa only [show j + 1 + 1 = j + 2 by omega] using hsame
      by_cases hstep : j + 1 = i
      · have ht2' : u ⟨(i + 2) * s, mul_s_lt _ _ s (by omega)⟩ = true := by
          simpa only [show j + 1 + 2 = i + 2 by omega] using ht2
        have hf1' : u ⟨(i + 2) * s, mul_s_lt _ _ s (by omega)⟩ = false := by
          simpa only [show i + 1 + 1 = i + 2 by omega] using hf1
        rw [ht2'] at hf1'; cases hf1'
      · have hsame2 := hall1 ⟨j + 2, by omega⟩ (List.mem_finRange _)
        have hf2' : u ⟨(j + 2) * s, mul_s_lt _ _ s (by omega)⟩ = false := by
          simpa only [show j + 1 + 1 = j + 2 by omega] using hf2
        have ht2' : u ⟨(j + 3) * s, mul_s_lt _ _ s (by omega)⟩ = true := by
          simpa only [show j + 1 + 2 = j + 3 by omega] using ht2
        have hsame2' : u ⟨(j + 3) * s, mul_s_lt _ _ s (by omega)⟩ =
            u ⟨s, s_lt_mul (m + 2) s (by omega)⟩ := by
          simpa only [show j + 2 + 1 = j + 3 by omega] using hsame2
        rw [hf2'] at hsame0
        rw [ht2', ← hsame0] at hsame2'
        cases hsame2'
  have hany_xor : ∀ (L : List (Fin m)),
      DistinctList L →
      (L.any fun r0 => cascadeClause m s r0 u) =
      (L.map (cascadeClause m s)).foldr (fun p acc => xor (p u) acc) false := by
    intro L hDL
    induction L with
    | nil => rfl
    | cons r0 rs ih =>
      rcases hDL with _ | ⟨hnin, hDrs⟩
      dsimp only [List.any, List.map, List.foldr]
      rw [ih hDrs]
      cases hcur : cascadeClause m s r0 u with
      | false => simp
      | true =>
        have htail : rs.any (fun r1 => cascadeClause m s r1 u) = false := by
          rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
          rintro ⟨r1, hr1, hr1t⟩
          exact hdisj r0.val r1.val r0.isLt r1.isLt
            (fun heq => hnin ((Fin.ext heq : r0 = r1) ▸ hr1)) ⟨hcur, hr1t⟩
        rw [ih hDrs] at htail
        simp [htail]
  unfold cascadeRule
  dsimp only
  have htrig : (u ⟨0, by omega⟩ &&
      (List.finRange m).any fun r0 : Fin m =>
        ((List.finRange (r0.val + 1)).all fun d : Fin (r0.val + 1) =>
          u ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ == u ⟨s, s_lt_mul (m + 2) s (by omega)⟩) &&
        !(u ⟨(r0.val + 1 + 1) * s, mul_s_lt _ _ s (by omega)⟩) &&
        u ⟨(r0.val + 1 + 2) * s, mul_s_lt _ _ s (by omega)⟩) =
      (List.finRange m).any (fun r0 => cascadeClause m s r0 u) := by
    cases hu0 : u ⟨0, by omega⟩ with
    | false =>
      simp only [Bool.false_and]
      symm
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨r0, _, hr0⟩ := List.any_eq_true.mp h
      unfold cascadeClause at hr0
      rw [hu0] at hr0
      simp at hr0
    | true =>
      simp only [Bool.true_and]
      congr 1; funext r0
      unfold cascadeClause
      rw [hu0]
      simp only [Bool.true_and]
  rw [htrig, hany_xor (List.finRange m) (distinct_finRange m)]

private theorem cascadeClause_indep (m s : Nat) (r0 : Fin m) (k : Fin ((m + 2) * s + 1))
    (hk : ∀ j : Nat, j ≤ r0.val + 3 → k.val ≠ j * s) (u : Fin ((m + 2) * s + 1) → Bool) :
    cascadeClause m s r0 (flipAtFin ((m + 2) * s + 1) k u) = cascadeClause m s r0 u := by
  unfold cascadeClause flipAtFin
  have hne : ∀ (j : Nat) (hj : j ≤ r0.val + 3),
      (⟨j * s, mul_s_lt _ _ s (by omega)⟩ : Fin ((m + 2) * s + 1)) ≠ k :=
    fun j hj heq => hk j hj (congrArg Fin.val heq).symm
  have h0 : (⟨0, by omega⟩ : Fin ((m + 2) * s + 1)) ≠ k := by
    simpa only [Nat.zero_mul] using hne 0 (by omega)
  have hs : (⟨s, s_lt_mul (m + 2) s (by omega)⟩ : Fin ((m + 2) * s + 1)) ≠ k := by
    simpa only [Nat.one_mul] using hne 1 (by omega)
  have hf : (⟨(r0.val + 1 + 1) * s, mul_s_lt _ _ s (by omega)⟩ : Fin ((m + 2) * s + 1)) ≠ k :=
    hne (r0.val + 2) (by omega)
  have ht : (⟨(r0.val + 1 + 2) * s, mul_s_lt _ _ s (by omega)⟩ : Fin ((m + 2) * s + 1)) ≠ k :=
    hne (r0.val + 3) (by omega)
  simp only [h0, hs, hf, ht, ↓reduceIte]
  have hall_eq : ((List.finRange (r0.val + 1)).all fun d : Fin (r0.val + 1) =>
      (if (⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ : Fin ((m + 2) * s + 1)) = k then
        !(u ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩)
      else u ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩) == u ⟨s, s_lt_mul (m + 2) s (by omega)⟩) =
      ((List.finRange (r0.val + 1)).all fun d : Fin (r0.val + 1) =>
        u ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ == u ⟨s, s_lt_mul (m + 2) s (by omega)⟩) := by
    congr 1; funext d
    rw [ite_eq_right (hne (d.val + 1) (by omega))]
  rw [hall_eq]

/-- Exact ANF degree of `cascadeRule m s q0` for every `m ≥ 1`, `s ≥ 1`, and `q0 : Bool`:
degree at most `m + 2` and not at most `m + 1`. -/
theorem cascade_exact_degree (m s : Nat) (hm : 1 ≤ m) (hs : 1 ≤ s) (q0 : Bool) :
    HasDegreeAtMost (m + 2) ((m + 2) * s + 1) (cascadeRule m s q0) ∧
    ¬ HasDegreeAtMost (m + 1) ((m + 2) * s + 1) (cascadeRule m s q0) := by
  let W := (m + 2) * s + 1
  have hlin_zero : ∀ (coords : List (Fin W)) (p : Fin W) (u : Fin W → Bool),
      DistinctList coords → 2 ≤ coords.length →
      iterBoolDeriv W coords (fun v => v p) u = false := by
    intro coords p u hd hlen
    rcases coords with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · rcases hd with _ | ⟨ha, _⟩
      have hab : a ≠ b := fun h => ha (h ▸ List.mem_cons_self ..)
      have hpick : ∃ k ∈ a :: b :: rest, k ≠ p := by
        by_cases hap : a = p
        · exact ⟨b, List.mem_cons_of_mem a (List.mem_cons_self ..), fun hb => hab (hap.trans hb.symm)⟩
        · exact ⟨a, List.mem_cons_self .., hap⟩
      obtain ⟨k, hkmem, hkne⟩ := hpick
      exact iterBoolDeriv_zero_of_indep W (a :: b :: rest) _ k hkmem
        (fun v => by unfold flipAtFin; simp [Ne.symm hkne]) u
  constructor
  · intro coords hd hlen u
    have hne : coords ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hfn := funext (cascadeRule_eq_xor_clauses m s q0)
    rw [hfn, iterBoolDeriv_xor_const W coords hne _ q0 u,
        iterBoolDeriv_xor W coords,
        hlin_zero coords ⟨s, s_lt_mul (m + 2) s (by omega)⟩ u hd (by omega),
        Bool.false_xor,
        iterBoolDeriv_foldr_xor coords ((List.finRange m).map (cascadeClause m s)) u]
    have hclause_zero : ∀ r0 : Fin m, iterBoolDeriv W coords (cascadeClause m s r0) u = false := by
      intro r0
      let supp : List (Fin W) :=
        (List.finRange (r0.val + 4)).map fun j => ⟨j.val * s, mul_s_lt _ _ s (by omega)⟩
      by_cases hlt : r0.val + 1 < m
      · have hlen_supp : supp.length < coords.length := by simp [supp]; omega
        obtain ⟨k, hk_c, hk_not⟩ := exists_not_mem_of_lt_length coords supp hd hlen_supp
        apply iterBoolDeriv_zero_of_indep W coords _ k hk_c _ u
        intro v
        apply cascadeClause_indep m s r0 k
        intro j hj heq
        apply hk_not
        exact List.mem_map.mpr ⟨⟨j, by omega⟩, List.mem_finRange _, Fin.ext heq.symm⟩
      · have hr_eq : r0.val = m - 1 := by omega
        by_cases hout : ∃ k ∈ coords, k ∉ supp
        · obtain ⟨k, hk_c, hk_not⟩ := hout
          apply iterBoolDeriv_zero_of_indep W coords _ k hk_c _ u
          intro v
          apply cascadeClause_indep m s r0 k
          intro j hj heq
          apply hk_not
          exact List.mem_map.mpr ⟨⟨j, by omega⟩, List.mem_finRange _, Fin.ext heq.symm⟩
        · have hall_in : ∀ k ∈ coords, k ∈ supp := fun k hk =>
            Classical.byContradiction fun hn => hout ⟨k, hk, hn⟩
          have hsupp_in : ∀ g ∈ supp, g ∈ coords := by
            intro g hg
            apply Classical.byContradiction
            intro hgn
            have hlen' : (supp.erase g).length < coords.length := by
              have her := List.length_erase_of_mem hg
              have hpos := List.length_pos_of_mem hg
              have hs_len : supp.length = r0.val + 4 := by simp [supp]
              omega
            obtain ⟨k, hk_c, hk_not⟩ := exists_not_mem_of_lt_length coords (supp.erase g) hd hlen'
            apply hk_not
            exact (List.mem_erase_of_ne (fun heq => hgn (by rwa [← heq]))).mpr (hall_in k hk_c)
          let M : List (Fin W) :=
            (List.finRange m).map fun j => ⟨(j.val + 1) * s, mul_s_lt _ _ s (by omega)⟩
          have hMne : M ≠ [] := by intro h; have := congrArg List.length h; simp [M] at this; omega
          have hMdis : DistinctList M :=
            distinctList_map_inj (fun j : Fin m => (⟨(j.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ : Fin W))
              (fun a b hab => by
                have hv := congrArg Fin.val hab; dsimp only at hv
                exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (by omega) hv)))
              (List.finRange m) (distinct_finRange m)
          have hMsub : ∀ k ∈ M, k ∈ coords := by
            intro k hk
            rcases List.mem_map.mp hk with ⟨j, _, rfl⟩
            exact hsupp_in _ (List.mem_map.mpr ⟨⟨j.val + 1, by omega⟩, List.mem_finRange _, rfl⟩)
          have hMinv : ∀ v : Fin W → Bool,
              cascadeClause m s r0 (M.foldr (flipAtFin W) v) = cascadeClause m s r0 v := by
            have hfold_distinct : ∀ (L : List (Fin W)), DistinctList L →
                ∀ (v : Fin W → Bool) (q : Fin W),
                  L.foldr (flipAtFin W) v q = if q ∈ L then !(v q) else v q := by
              intro L hDL v q
              induction L with
              | nil => simp
              | cons a as ih =>
                rcases hDL with _ | ⟨hnin, hDas⟩
                dsimp only [List.foldr, flipAtFin]
                by_cases hqa : q = a
                · subst hqa; simp [hnin, ih hDas]
                · simp [hqa, ih hDas]
            intro v
            have hval := hfold_distinct M hMdis v
            have h0_out : (⟨0, by omega⟩ : Fin W) ∉ M := by
              intro hm0; rcases List.mem_map.mp hm0 with ⟨j, _, hj⟩
              have hv := congrArg Fin.val hj; dsimp only at hv
              exact mul_s_zero_ne (j.val + 1) s hs (by omega) hv
            have hs_in : (⟨s, s_lt_mul (m + 2) s (by omega)⟩ : Fin W) ∈ M :=
              List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, by simp⟩
            have hrm1_out : (⟨(r0.val + 1 + 1) * s, mul_s_lt _ _ s (by omega)⟩ : Fin W) ∉ M := by
              intro hm1; rcases List.mem_map.mp hm1 with ⟨j, _, hj⟩
              have hv := congrArg Fin.val hj; dsimp only at hv
              have heq := Nat.eq_of_mul_eq_mul_right (by omega) hv
              omega
            have hrm2_out : (⟨(r0.val + 1 + 2) * s, mul_s_lt _ _ s (by omega)⟩ : Fin W) ∉ M := by
              intro hm2; rcases List.mem_map.mp hm2 with ⟨j, _, hj⟩
              have hv := congrArg Fin.val hj; dsimp only at hv
              have heq := Nat.eq_of_mul_eq_mul_right (by omega) hv
              omega
            unfold cascadeClause
            dsimp only
            rw [hval ⟨0, by omega⟩, ite_eq_right h0_out,
                hval ⟨(r0.val + 1 + 1) * s, mul_s_lt _ _ s (by omega)⟩, ite_eq_right hrm1_out,
                hval ⟨(r0.val + 1 + 2) * s, mul_s_lt _ _ s (by omega)⟩, ite_eq_right hrm2_out]
            have hall_eq : ((List.finRange (r0.val + 1)).all fun d : Fin (r0.val + 1) =>
                M.foldr (flipAtFin W) v ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ ==
                  M.foldr (flipAtFin W) v ⟨s, s_lt_mul (m + 2) s (by omega)⟩) =
                ((List.finRange (r0.val + 1)).all fun d : Fin (r0.val + 1) =>
                  v ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ ==
                    v ⟨s, s_lt_mul (m + 2) s (by omega)⟩) := by
              congr 1; funext d
              have hd_in : (⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ : Fin W) ∈ M :=
                List.mem_map.mpr ⟨⟨d.val, by omega⟩, List.mem_finRange _, rfl⟩
              rw [hval ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩, ite_eq_left hd_in,
                  hval ⟨s, s_lt_mul (m + 2) s (by omega)⟩, ite_eq_left hs_in]
              cases v ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ <;>
                cases v ⟨s, s_lt_mul (m + 2) s (by omega)⟩ <;> rfl
            rw [hall_eq]
          exact iterBoolDeriv_zero_of_distinct_flip_inv coords M hd hMdis hMne hMsub _ hMinv u
    have hfold_zero : ∀ (L : List (Fin m)),
        (L.map (cascadeClause m s)).foldr
          (fun p acc => xor (iterBoolDeriv W coords p u) acc) false = false := by
      intro L
      induction L with
      | nil => rfl
      | cons r0 rs ih =>
        dsimp only [List.map, List.foldr]
        rw [hclause_zero r0, ih]; rfl
    exact hfold_zero (List.finRange m)
  · intro hDeg
    let coords : List (Fin W) :=
      ⟨0, by omega⟩ :: (List.finRange (m + 1)).map
        fun j => ⟨(j.val + 2) * s, mul_s_lt _ _ s (by omega)⟩
    have hlen : coords.length = (m + 1) + 1 := by simp [coords]
    have hdis : DistinctList coords := by
      refine .cons ?_ (distinctList_map_inj
        (fun j : Fin (m + 1) => (⟨(j.val + 2) * s, mul_s_lt _ _ s (by omega)⟩ : Fin W))
        (fun a b hab => by
          have hv := congrArg Fin.val hab; dsimp only at hv
          exact Fin.ext (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right (by omega) hv)))
        (List.finRange (m + 1)) (distinct_finRange (m + 1)))
      intro hm0
      rcases List.mem_map.mp hm0 with ⟨j, _, hj⟩
      have hv := congrArg Fin.val hj; dsimp only at hv
      exact mul_s_zero_ne (j.val + 2) s hs (by omega) hv
    have hzero := hDeg coords hdis hlen (fun _ => false)
    have hne : coords ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have hfn := funext (cascadeRule_eq_xor_clauses m s q0)
    rw [hfn, iterBoolDeriv_xor_const W coords hne _ q0,
        iterBoolDeriv_xor W coords,
        hlin_zero coords ⟨s, s_lt_mul (m + 2) s (by omega)⟩ (fun _ => false) hdis (by omega),
        Bool.false_xor,
        iterBoolDeriv_foldr_xor coords ((List.finRange m).map (cascadeClause m s)) (fun _ => false)]
      at hzero
    have htop_mem : (⟨(m + 2) * s, mul_s_lt _ _ s (by omega)⟩ : Fin W) ∈ coords :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨m, by omega⟩, List.mem_finRange _, rfl⟩)
    let rTop : Fin m := ⟨m - 1, by omega⟩
    have hsmall_zero : ∀ r0 : Fin m, r0 ≠ rTop →
        iterBoolDeriv W coords (cascadeClause m s r0) (fun _ => false) = false := by
      intro r0 hne_top
      have hlt : r0.val < m - 1 := by
        have := r0.isLt; have : r0.val ≠ m - 1 := fun hv => hne_top (Fin.ext hv); omega
      apply iterBoolDeriv_zero_of_indep W coords _
        ⟨(m + 2) * s, mul_s_lt _ _ s (by omega)⟩ htop_mem _ _
      intro v
      apply cascadeClause_indep m s r0 ⟨(m + 2) * s, mul_s_lt _ _ s (by omega)⟩
      intro j hj heq
      have hne : (m + 2) * s ≠ j * s := mul_s_ne (m + 2) j s hs (by omega)
      exact hne (by dsimp only at heq; exact heq)
    have htop_true : iterBoolDeriv W coords (cascadeClause m s rTop) (fun _ => false) = true := by
      let target : Fin W → Bool := fun j => decide (j.val = 0 ∨ j.val = (m + 2) * s)
      have hcongr : iterBoolDeriv W coords (cascadeClause m s rTop) (fun _ => false) =
          iterBoolDeriv W coords (fun v => eqVecBool W v target) (fun _ => false) := by
        apply iterBoolDeriv_congr_on_subcube
        intro v hv
        have hvs : v ⟨s, s_lt_mul (m + 2) s (by omega)⟩ = false := by
          apply hv
          intro hsm
          rcases List.mem_cons.mp hsm with h0 | hrest
          · have := congrArg Fin.val h0; dsimp only at this; omega
          · rcases List.mem_map.mp hrest with ⟨j, _, hj⟩
            have hvj := congrArg Fin.val hj; dsimp only at hvj
            have h1 : (j.val + 2) * s = 1 * s := by simpa only [Nat.one_mul] using hvj
            have := Nat.eq_of_mul_eq_mul_right (by omega) h1
            omega
        rw [Bool.eq_iff_iff]
        unfold cascadeClause
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.not_eq_true',
                   eqVecBool_eq_true_iff]
        constructor
        · rintro ⟨⟨⟨hv0, hall⟩, hvf⟩, hvt⟩
          funext q
          by_cases hq : q ∈ coords
          · rcases List.mem_cons.mp hq with rfl | hrest
            · rw [hv0]; simp [target]
            · rcases List.mem_map.mp hrest with ⟨j, _, rfl⟩
              by_cases hjm : j.val = m
              · have hvt' : v ⟨(m + 2) * s, mul_s_lt _ _ s (by omega)⟩ = true := by
                  simpa [rTop, show m - 1 + 1 + 2 = m + 2 by omega] using hvt
                simp [target, hjm, hvt']
              · by_cases hjm1 : j.val = m - 1
                · have hvf' : v ⟨(m + 1) * s, mul_s_lt _ _ s (by omega)⟩ = false := by
                    simpa [rTop, show m - 1 + 1 + 1 = m + 1 by omega] using hvf
                  have hne0 : (j.val + 2) * s ≠ 0 := mul_s_zero_ne _ s hs (by omega)
                  have hneR : (j.val + 2) * s ≠ (m + 2) * s := mul_s_ne _ _ s hs (by omega)
                  have hrew : (j.val + 2) * s = (m + 1) * s := by congr 1; omega
                  simp only [target, hne0, hneR, or_self, decide_false]
                  have harg : (⟨(j.val + 2) * s, mul_s_lt _ _ s (by omega)⟩ : Fin W) =
                      ⟨(m + 1) * s, mul_s_lt _ _ s (by omega)⟩ := Fin.ext hrew
                  rw [harg, hvf']
                · have hjlt : j.val < m - 1 := by omega
                  have hd := hall ⟨j.val + 1, by dsimp only [rTop]; omega⟩ (List.mem_finRange _)
                  rw [hvs] at hd
                  have hne0 : (j.val + 2) * s ≠ 0 := mul_s_zero_ne _ s hs (by omega)
                  have hneR : (j.val + 2) * s ≠ (m + 2) * s := mul_s_ne _ _ s hs (by omega)
                  simp [target, hne0, hneR, hd]
          · have hq0 : q.val ≠ 0 := fun h0 =>
              hq ((Fin.ext h0 : q = ⟨0, by omega⟩) ▸ List.mem_cons_self ..)
            have hqR : q.val ≠ (m + 2) * s := fun hR =>
              hq ((Fin.ext hR : q = ⟨(m + 2) * s, mul_s_lt _ _ s (by omega)⟩) ▸ htop_mem)
            dsimp only [target]
            simp [hq0, hqR, hv q hq]
        · intro heq
          subst heq
          refine ⟨⟨⟨by simp [target], fun d _ => ?_⟩, ?_⟩, ?_⟩
          · simp only [target, decide_eq_decide]
            have h1 : (d.val + 1) * s ≠ 0 := mul_s_zero_ne _ s hs (by omega)
            have h2 : (d.val + 1) * s ≠ (m + 2) * s := mul_s_ne _ _ s hs (by omega)
            have h3 : s ≠ 0 := by omega
            have h4 : s ≠ (m + 2) * s := s_ne_mul (m + 2) s hs (by omega)
            simp [h1, h2, h3, h4]
          · have h1 : (m + 1) * s ≠ 0 := mul_s_zero_ne _ s hs (by omega)
            have h2 : (m + 1) * s ≠ (m + 2) * s := mul_s_ne _ _ s hs (by omega)
            simp [target, rTop, show m - 1 + 1 + 1 = m + 1 by omega, h1, h2]
          · simp [target, rTop, show m - 1 + 1 + 2 = m + 2 by omega]
      rw [hcongr]
      exact iterBoolDeriv_point_true coords target (fun _ => false) hdis (fun q hq => by
        have hq0 : q.val ≠ 0 := fun h0 =>
          hq ((Fin.ext h0 : q = ⟨0, by omega⟩) ▸ List.mem_cons_self ..)
        have hqR : q.val ≠ (m + 2) * s := fun hR =>
          hq ((Fin.ext hR : q = ⟨(m + 2) * s, mul_s_lt _ _ s (by omega)⟩) ▸ htop_mem)
        dsimp only [target]
        simp [hq0, hqR])
    have hfold_val : ∀ (L : List (Fin m)), DistinctList L →
        (L.map (cascadeClause m s)).foldr
          (fun p acc => xor (iterBoolDeriv W coords p (fun _ => false)) acc) false =
        decide (rTop ∈ L) := by
      intro L hDL
      induction L with
      | nil => rfl
      | cons r0 rs ih =>
        rcases hDL with _ | ⟨hnin, hDrs⟩
        dsimp only [List.map, List.foldr]
        rw [ih hDrs]
        by_cases heq : r0 = rTop
        · subst heq
          simp [htop_true, hnin]
        · simp [hsmall_zero r0 heq, Ne.symm heq]
    rw [hfold_val (List.finRange m) (distinct_finRange m)] at hzero
    simp [List.mem_finRange] at hzero

/-- Exact minimal inverse widths of the marker-cascade family in both directions: every shifted
local left inverse of `cascadeRule m s q0` has width at least `(2 * m + 1) * s + 1` (attained
uniquely by `cascadeInvRule m s q0`), and every shifted local left inverse of
`cascadeInvRule m s q0` has width at least `(m + 2) * s + 1` (attained uniquely by
`cascadeRule m s q0`). -/
theorem cascade_exact_minimal_inverse_width (m s : Nat) (hm : 1 ≤ m) (hs : 1 ≤ s) (q0 : Bool) :
    (∀ (w' : Nat) (Theta : (Fin w' → Bool) → Bool) (sh' : Int),
      (∀ (x : Int → Bool) (i : Int),
        PiB 1 Theta (PiB 1 (cascadeRule m s q0) x) (i - sh') = x i) →
      (2 * m + 1) * s + 1 ≤ w') ∧
    (∀ (Theta : (Fin ((2 * m + 1) * s + 1) → Bool) → Bool) (sh' : Int),
      (∀ (x : Int → Bool) (i : Int),
        PiB 1 Theta (PiB 1 (cascadeRule m s q0) x) (i - sh') = x i) →
      sh' = (((m + 1) * s : Nat) : Int) ∧ Theta = cascadeInvRule m s q0) ∧
    (∀ (w' : Nat) (Theta : (Fin w' → Bool) → Bool) (sh' : Int),
      (∀ (y : Int → Bool) (i : Int),
        PiB 1 Theta (PiB 1 (cascadeInvRule m s q0) y) (i - sh') = y i) →
      (m + 2) * s + 1 ≤ w') ∧
    (∀ (Theta : (Fin ((m + 2) * s + 1) → Bool) → Bool) (sh' : Int),
      (∀ (y : Int → Bool) (i : Int),
        PiB 1 Theta (PiB 1 (cascadeInvRule m s q0) y) (i - sh') = y i) →
      sh' = (((m + 1) * s : Nat) : Int) ∧ Theta = cascadeRule m s q0) := by
  obtain ⟨hL, hR⟩ := cascade_two_sided_inverse m s hm hs q0
  have hMSF := cascadeRule_minimalSpan m s hm hs q0
  have hMSI := cascadeInvRule_minimalSpan m s hm hs q0
  have hR' : ∀ (y : Int → Bool) (i : Int),
      PiB 1 (cascadeRule m s q0) (PiB 1 (cascadeInvRule m s q0) y)
        (i - (((m + 1) * s : Nat) : Int)) = y i := by
    intro y i
    have h := hR y i
    have hsh : PiB 1 (cascadeRule m s q0)
        (fun j => PiB 1 (cascadeInvRule m s q0) y (j - (((m + 1) * s : Nat) : Int))) i =
        PiB 1 (cascadeRule m s q0) (PiB 1 (cascadeInvRule m s q0) y)
          (i - (((m + 1) * s : Nat) : Int)) := by
      unfold PiB
      apply congrArg (cascadeRule m s q0)
      funext j
      apply congrArg (PiB 1 (cascadeInvRule m s q0) y)
      omega
    exact hsh.symm.trans h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w' Theta sh' hL'
    exact reversible_left_inverse_width_ge (by omega)
      (cascadeRule m s q0) (cascadeInvRule m s q0) hMSI _ hL Theta sh' hL'
  · intro Theta sh' hL'
    exact reversible_minimal_inverse_unique (by omega)
      (cascadeRule m s q0) (cascadeInvRule m s q0) Theta hMSI _ sh' hL hL'
  · intro w' Theta sh' hL'
    exact reversible_left_inverse_width_ge (by omega)
      (cascadeInvRule m s q0) (cascadeRule m s q0) hMSF _ hR' Theta sh' hL'
  · intro Theta sh' hL'
    exact reversible_minimal_inverse_unique (by omega)
      (cascadeInvRule m s q0) (cascadeRule m s q0) Theta hMSF _ sh' hR' hL'

private theorem cascade_not_leftPermutive (m s : Nat) (hm : 1 ≤ m) (hs : 1 ≤ s) (q0 : Bool) :
    ¬ IsLeftPermutive ((m + 2) * s + 1) (cascadeRule m s q0) := by
  rintro ⟨_, hLP⟩
  let u1 : Fin ((m + 2) * s + 1) → Bool := fun _ => false
  let u2 : Fin ((m + 2) * s + 1) → Bool := flipAtFin _ ⟨0, by omega⟩ u1
  apply hLP u1 u2
    (fun j hj => by dsimp only [u2, flipAtFin]; rw [ite_eq_right (fun h => hj (congrArg Fin.val h))])
    (by dsimp only [u1, u2, flipAtFin]; simp)
  have hu1 : cascadeRule m s q0 u1 = q0 := by
    unfold cascadeRule; dsimp only [u1]; simp
  have hu2 : cascadeRule m s q0 u2 = q0 := by
    unfold cascadeRule
    have hs0 : (⟨s, s_lt_mul (m + 2) s (by omega)⟩ : Fin ((m + 2) * s + 1)) ≠ ⟨0, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    have hu2s : u2 ⟨s, s_lt_mul (m + 2) s (by omega)⟩ = false := by
      dsimp only [u2, u1, flipAtFin]; rw [ite_eq_right hs0]
    have hzero : ((List.finRange m).any fun r0 : Fin m =>
        ((List.finRange (r0.val + 1)).all fun d : Fin (r0.val + 1) =>
          u2 ⟨(d.val + 1) * s, mul_s_lt _ _ s (by omega)⟩ ==
            u2 ⟨s, s_lt_mul (m + 2) s (by omega)⟩) &&
        !(u2 ⟨(r0.val + 1 + 1) * s, mul_s_lt _ _ s (by omega)⟩) &&
        u2 ⟨(r0.val + 1 + 2) * s, mul_s_lt _ _ s (by omega)⟩) = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨r0, _, hr0⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true] at hr0
      have hne : (⟨(r0.val + 1 + 2) * s, mul_s_lt _ _ s (by omega)⟩ : Fin ((m + 2) * s + 1)) ≠
          ⟨0, by omega⟩ := fun heq =>
        mul_s_zero_ne (r0.val + 1 + 2) s hs (by omega) (congrArg Fin.val heq)
      have hf : u2 ⟨(r0.val + 1 + 2) * s, mul_s_lt _ _ s (by omega)⟩ = false := by
        dsimp only [u2, u1, flipAtFin]; rw [ite_eq_right hne]
      rw [hf] at hr0
      cases hr0.2
    dsimp only
    rw [hzero, hu2s]
    simp
  rw [hu1, hu2]

private theorem cascade_not_rightPermutive (m s : Nat) (_hm : 1 ≤ m) (hs : 1 ≤ s) (q0 : Bool) :
    ¬ IsRightPermutive ((m + 2) * s + 1) (cascadeRule m s q0) := by
  rintro ⟨_, hRP⟩
  let u1 : Fin ((m + 2) * s + 1) → Bool := fun _ => false
  let u2 : Fin ((m + 2) * s + 1) → Bool := flipAtFin _ ⟨(m + 2) * s, by omega⟩ u1
  apply hRP u1 u2
    (fun j hj => by
      dsimp only [u2, flipAtFin]
      rw [ite_eq_right (fun h => hj (by have := congrArg Fin.val h; dsimp only at this; omega))])
    (by dsimp only [u1, u2, flipAtFin]; simp)
  unfold cascadeRule
  have hsR : (⟨s, s_lt_mul (m + 2) s (by omega)⟩ : Fin ((m + 2) * s + 1)) ≠
      ⟨(m + 2) * s, by omega⟩ := fun h =>
    s_ne_mul (m + 2) s hs (by omega) (congrArg Fin.val h)
  have h0R : (⟨0, by omega⟩ : Fin ((m + 2) * s + 1)) ≠ ⟨(m + 2) * s, by omega⟩ := fun h =>
    mul_s_zero_ne (m + 2) s hs (by omega) (congrArg Fin.val h).symm
  dsimp only [u1, u2, flipAtFin]
  simp only [hsR, h0R, ↓reduceIte, Bool.false_and]

private theorem cascade_not_shifted_iterate (m s : Nat) (_hm : 1 ≤ m) (hs : 1 ≤ s) (q0 : Bool)
    (t : Nat) (c : Bool) :
    PiB 1 (cascadeRule m s q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c := by
  intro heq
  let x1 : Int → Bool := fun _ => false
  let x2 : Int → Bool := fun j => decide (j = 0)
  have h1 := congrFun (congrFun heq x1) 0
  have h2 := congrFun (congrFun heq x2) 0
  have hx1 : PiB 1 (cascadeRule m s q0) x1 0 = q0 := by
    unfold PiB cascadeRule x1; simp
  have hx2 : PiB 1 (cascadeRule m s q0) x2 0 = q0 := by
    unfold PiB cascadeRule x2
    have h0 : ((1 : Nat) : Int) * 0 + ((s : Nat) : Int) ≠ 0 := by omega
    have hzero : ((List.finRange m).any fun r0 : Fin m =>
        ((List.finRange (r0.val + 1)).all fun d : Fin (r0.val + 1) =>
          decide (((1 : Nat) : Int) * 0 + (((d.val + 1) * s : Nat) : Int) = 0) ==
            decide (((1 : Nat) : Int) * 0 + ((s : Nat) : Int) = 0)) &&
        !(decide (((1 : Nat) : Int) * 0 + (((r0.val + 1 + 1) * s : Nat) : Int) = 0)) &&
        decide (((1 : Nat) : Int) * 0 + (((r0.val + 1 + 2) * s : Nat) : Int) = 0)) = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨r0, _, hr0⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr0
      have hnat : (r0.val + 1 + 2) * s = 0 := by omega
      exact mul_s_zero_ne (r0.val + 1 + 2) s hs (by omega) hnat
    dsimp only
    rw [hzero, decide_eq_false h0]
    simp
  have hc_eq : PiB 1 (cascadeRule m s q0) x1 0 = PiB 1 (cascadeRule m s q0) x2 0 := by
    rw [hx1, hx2]
  rw [h1, h2, Int.zero_add] at hc_eq
  have hflip : evol x2 t (t : Int) = !(evol x1 t (t : Int)) :=
    evol_flip_leftmost t (t : Int)
      (fun q hq1 _ => by dsimp only [x1, x2]; simp [show q ≠ 0 by omega])
      (by dsimp only [x1, x2]; rw [Int.sub_self]; rfl)
  rw [hflip] at hc_eq
  cases evol x1 t (t : Int) <;> cases c <;> simp at hc_eq

/-- Infinite two-parameter family of asymmetric reversible non-iterate local factors of Rule 30:
for every order `m ≥ 2`, spacing `s ≥ 1`, lag `k ≥ 1`, and offset `q0 : Bool`, `cascadeRule m s q0`
has minimal span on width `(m + 2) * s + 1`, exact ANF degree `m + 2`, strictly larger minimal
local-inverse width `(2 * m + 1) * s + 1`, is neither left- nor right-permutive, is not
involutive up to any spatial shift, admits a shift-commuting local update of radius
`(2 * m + 3) * s + k` at lag `k`, and equals no shifted Rule 30 iterate. -/
theorem cascade_asymmetric_non_iterate_factor (m s k : Nat) (hm : 2 ≤ m) (hs : 1 ≤ s)
    (q0 : Bool) :
    MinimalSpan (by omega : 1 ≤ (m + 2) * s + 1) (cascadeRule m s q0) ∧
    HasDegreeAtMost (m + 2) ((m + 2) * s + 1) (cascadeRule m s q0) ∧
    ¬ HasDegreeAtMost (m + 1) ((m + 2) * s + 1) (cascadeRule m s q0) ∧
    (m + 2) * s + 1 < (2 * m + 1) * s + 1 ∧
    (∀ (w' : Nat) (Theta : (Fin w' → Bool) → Bool) (sh' : Int),
      (∀ (x : Int → Bool) (i : Int),
        PiB 1 Theta (PiB 1 (cascadeRule m s q0) x) (i - sh') = x i) →
      (2 * m + 1) * s + 1 ≤ w') ∧
    ¬ IsLeftPermutive ((m + 2) * s + 1) (cascadeRule m s q0) ∧
    ¬ IsRightPermutive ((m + 2) * s + 1) (cascadeRule m s q0) ∧
    (∀ d : Int, ∃ x : Int → Bool,
      PiB 1 (cascadeRule m s q0) (PiB 1 (cascadeRule m s q0) x) ≠ fun i => x (i + d)) ∧
    (∃ G : (Int → Bool) → (Int → Bool), ShiftCommutes G ∧
      OriginLocal ((2 * m + 3) * s + k) G ∧
      ∀ x : Int → Bool, PiB 1 (cascadeRule m s q0) (evol x k) = G (PiB 1 (cascadeRule m s q0) x)) ∧
    (∀ (t : Nat) (c : Bool),
      PiB 1 (cascadeRule m s q0) ≠ fun x i => xor (evol x t (i + (t : Int))) c) := by
  have hm1 : 1 ≤ m := by omega
  have hMSF := cascadeRule_minimalSpan m s hm1 hs q0
  have hMSI := cascadeInvRule_minimalSpan m s hm1 hs q0
  obtain ⟨hDegUp, hDegLow⟩ := cascade_exact_degree m s hm1 hs q0
  obtain ⟨hLeft, _⟩ := cascade_two_sided_inverse m s hm1 hs q0
  have hlt_w : (m + 2) * s + 1 < (2 * m + 1) * s + 1 := by
    have : m + 2 < 2 * m + 1 := by omega
    have := Nat.mul_lt_mul_of_pos_right this (by omega : 0 < s)
    omega
  have hInvLB : ∀ (w' : Nat) (Theta : (Fin w' → Bool) → Bool) (sh' : Int),
      (∀ (x : Int → Bool) (i : Int),
        PiB 1 Theta (PiB 1 (cascadeRule m s q0) x) (i - sh') = x i) →
      (2 * m + 1) * s + 1 ≤ w' :=
    fun _ Theta sh' hL' => reversible_left_inverse_width_ge (by omega) _ _ hMSI _ hLeft Theta sh' hL'
  have hNotInv := asymmetric_reversible_not_shift_involutive (by omega) (by omega) _ _ hMSF hMSI
    (by omega) _ hLeft
  have hLocM : OriginLocal ((m + 2) * s) (PiB 1 (cascadeRule m s q0)) := by
    intro x y hag; unfold PiB; apply congrArg (cascadeRule m s q0); funext j
    exact hag (((1 : Nat) : Int) * 0 + (j.val : Int)) (by omega) (by omega)
  have hLocInv : OriginLocal ((m + 1) * s)
      (fun y i => PiB 1 (cascadeInvRule m s q0) y (i - (((m + 1) * s : Nat) : Int))) := by
    intro y1 y2 hag; unfold PiB; apply congrArg (cascadeInvRule m s q0); funext j
    have hj := j.isLt
    have hmul : (2 * m + 1) * s = (m + 1) * s + m * s := by rw [← Nat.add_mul]; congr 1; omega
    have hle : m * s ≤ (m + 1) * s := Nat.mul_le_mul_right s (by omega)
    exact hag (((1 : Nat) : Int) * (0 - (((m + 1) * s : Nat) : Int)) + (j.val : Int))
      (by omega) (by omega)
  obtain ⟨G, hSCG, hLocG, hFacG⟩ := reversible_is_local_factor
    ((m + 2) * s) ((m + 1) * s) k
    (PiB 1 (cascadeRule m s q0))
    (fun y i => PiB 1 (cascadeInvRule m s q0) y (i - (((m + 1) * s : Nat) : Int)))
    (piB_one_shiftCommutes _) hLocM
    (shifted_piB_shiftCommutes _ _) hLocInv
    (fun x => funext (hLeft x))
  have hrad : (m + 2) * s + k + (m + 1) * s = (2 * m + 3) * s + k := by
    have : (m + 2) * s + (m + 1) * s = (2 * m + 3) * s := by rw [← Nat.add_mul]; congr 1; omega
    omega
  rw [hrad] at hLocG
  exact ⟨hMSF, hDegUp, hDegLow, hlt_w, hInvLB,
         cascade_not_leftPermutive m s hm1 hs q0,
         cascade_not_rightPermutive m s hm1 hs q0,
         hNotInv, ⟨G, hSCG, hLocG, hFacG⟩,
         cascade_not_shifted_iterate m s hm1 hs q0⟩

/-- Every ANF degree `d ≥ 3` (including every even degree `d ≥ 4` absent among minimal-span
left-permutive factors by `Rule30CubicFactors.no_left_permutive_even_degree_ge_four`) is realized
at every lag `k ≥ 1` by a contiguous width-`(d + 1)` minimal-span non-permutive reversible local
factor of Rule 30 whose minimal local-inverse width is `2 * d - 2`. -/
theorem all_degree_even_gap_filled_by_reversible_factors (d k : Nat) (hd : 3 ≤ d) :
    ∃ (Phi : (Fin (d + 1) → Bool) → Bool) (Psi : (Fin (2 * d - 2) → Bool) → Bool),
      MinimalSpan (by omega : 1 ≤ d + 1) Phi ∧
      MinimalSpan (by omega : 1 ≤ 2 * d - 2) Psi ∧
      HasDegreeAtMost d (d + 1) Phi ∧
      ¬ HasDegreeAtMost (d - 1) (d + 1) Phi ∧
      ¬ IsLeftPermutive (d + 1) Phi ∧
      ¬ IsRightPermutive (d + 1) Phi ∧
      (∀ (x : Int → Bool) (i : Int), PiB 1 Psi (PiB 1 Phi x) (i - ((d - 1 : Nat) : Int)) = x i) ∧
      (∀ (w' : Nat) (Theta : (Fin w' → Bool) → Bool) (sh' : Int),
        (∀ (x : Int → Bool) (i : Int), PiB 1 Theta (PiB 1 Phi x) (i - sh') = x i) →
        2 * d - 2 ≤ w') ∧
      (∃ G : (Int → Bool) → (Int → Bool), ShiftCommutes G ∧ OriginLocal (2 * d - 1 + k) G ∧
        ∀ x : Int → Bool, PiB 1 Phi (evol x k) = G (PiB 1 Phi x)) := by
  let m := d - 2
  have hm : 1 ≤ m := by omega
  have hw1 : (m + 2) * 1 + 1 = d + 1 := by omega
  have hw2 : (2 * m + 1) * 1 + 1 = 2 * d - 2 := by omega
  have hsh : ((m + 1) * 1 : Nat) = d - 1 := by omega
  let Phi : (Fin (d + 1) → Bool) → Bool := fun u =>
    cascadeRule m 1 false (fun j => u ⟨j.val, by omega⟩)
  let Psi : (Fin (2 * d - 2) → Bool) → Bool := fun v =>
    cascadeInvRule m 1 false (fun j => v ⟨j.val, by omega⟩)
  have hpiF : ∀ x, PiB 1 Phi x = PiB 1 (cascadeRule m 1 false) x := by
    intro x; funext i; unfold PiB; dsimp only [Phi]
  have hpiI : ∀ y, PiB 1 Psi y = PiB 1 (cascadeInvRule m 1 false) y := by
    intro y; funext i; unfold PiB; dsimp only [Psi]
  have hcast_msF : MinimalSpan (by omega : 1 ≤ d + 1) Phi := by
    obtain ⟨⟨u1, u2, h1, h2⟩, ⟨v1, v2, h3, h4⟩⟩ := cascadeRule_minimalSpan m 1 hm (by omega) false
    exact ⟨⟨fun j => u1 ⟨j.val, by omega⟩, fun j => u2 ⟨j.val, by omega⟩,
            fun j hj => h1 _ hj, h2⟩,
           ⟨fun j => v1 ⟨j.val, by omega⟩, fun j => v2 ⟨j.val, by omega⟩,
            fun j hj => h3 _ (by dsimp only [m]; omega), h4⟩⟩
  have hcast_msI : MinimalSpan (by omega : 1 ≤ 2 * d - 2) Psi := by
    obtain ⟨⟨u1, u2, h1, h2⟩, ⟨v1, v2, h3, h4⟩⟩ := cascadeInvRule_minimalSpan m 1 hm (by omega) false
    exact ⟨⟨fun j => u1 ⟨j.val, by omega⟩, fun j => u2 ⟨j.val, by omega⟩,
            fun j hj => h1 _ hj, h2⟩,
           ⟨fun j => v1 ⟨j.val, by omega⟩, fun j => v2 ⟨j.val, by omega⟩,
            fun j hj => h3 _ (by dsimp only [m]; omega), h4⟩⟩
  obtain ⟨hDegUp, hDegLow⟩ := cascade_exact_degree m 1 hm (by omega) false
  have hmap_deriv : ∀ (coords : List (Fin (d + 1))) (u : Fin (d + 1) → Bool),
      iterBoolDeriv (d + 1) coords Phi u =
        iterBoolDeriv ((m + 2) * 1 + 1) (coords.map fun j => ⟨j.val, by omega⟩)
          (cascadeRule m 1 false) (fun j => u ⟨j.val, by omega⟩) := by
    intro coords
    induction coords with
    | nil => intro _; rfl
    | cons a as ih =>
      intro u
      change xor (iterBoolDeriv (d + 1) as Phi u)
                 (iterBoolDeriv (d + 1) as Phi (flipAtFin (d + 1) a u)) =
             xor (iterBoolDeriv _ (as.map _) (cascadeRule m 1 false) _)
                 (iterBoolDeriv _ (as.map _) (cascadeRule m 1 false) _)
      rw [ih u, ih (flipAtFin (d + 1) a u)]
      congr 2; funext j; unfold flipAtFin
      by_cases hj : j.val = a.val
      · have h1 : (⟨j.val, by omega⟩ : Fin (d + 1)) = a := Fin.ext hj
        have h2 : j = ⟨a.val, by omega⟩ := Fin.ext hj
        simp only [h2, ↓reduceIte]
      · have h1 : (⟨j.val, by omega⟩ : Fin (d + 1)) ≠ a := fun h => hj (congrArg Fin.val h)
        have h2 : j ≠ ⟨a.val, by omega⟩ := fun h => hj (congrArg Fin.val h)
        simp [h1, h2]
  have hmap_dis : ∀ {α β : Type} (g : α → β), (∀ a b, g a = g b → a = b) →
      ∀ l : List α, DistinctList l → DistinctList (l.map g) := by
    intro α β g hinj l hl
    induction l with
    | nil => exact .nil
    | cons a as ih =>
      rcases hl with _ | ⟨hnin, hdas⟩
      exact .cons (fun hm => by
        rcases List.mem_map.mp hm with ⟨b, hb, hgb⟩
        exact hnin (hinj b a hgb ▸ hb)) (ih hdas)
  have hPhi_degUp : HasDegreeAtMost d (d + 1) Phi := by
    intro coords hd_c hlen u
    rw [hmap_deriv]
    exact hDegUp _ (hmap_dis (fun j : Fin (d + 1) => (⟨j.val, by dsimp only [m]; omega⟩ : Fin ((m + 2) * 1 + 1)))
      (fun a b h => Fin.ext (congrArg (fun z : Fin ((m + 2) * 1 + 1) => z.val) h)) coords hd_c)
      (by simp [hlen]; omega) _
  have hPhi_degLow : ¬ HasDegreeAtMost (d - 1) (d + 1) Phi := by
    intro hDeg
    apply hDegLow
    intro coords hd_c hlen u
    have h := hDeg (coords.map fun j => ⟨j.val, by omega⟩)
      (hmap_dis (fun j : Fin ((m + 2) * 1 + 1) => (⟨j.val, by dsimp only [m]; omega⟩ : Fin (d + 1)))
        (fun a b h => Fin.ext (congrArg (fun z : Fin (d + 1) => z.val) h)) coords hd_c)
      (by simp [hlen]; omega) (fun j => u ⟨j.val, by omega⟩)
    rw [hmap_deriv] at h
    have hcoords : (coords.map fun j => (⟨j.val, by omega⟩ : Fin (d + 1))).map
        (fun j => (⟨j.val, by omega⟩ : Fin ((m + 2) * 1 + 1))) = coords := by
      rw [List.map_map]
      simp [Function.comp_def]
    rw [hcoords] at h
    exact h
  have hNotLP : ¬ IsLeftPermutive (d + 1) Phi := by
    rintro ⟨_, hLP⟩
    apply cascade_not_leftPermutive m 1 hm (by omega) false
    exact ⟨by omega, fun u1 u2 hag hne => hLP
      (fun j => u1 ⟨j.val, by omega⟩) (fun j => u2 ⟨j.val, by omega⟩)
      (fun j hj => hag ⟨j.val, by omega⟩ hj) hne⟩
  have hNotRP : ¬ IsRightPermutive (d + 1) Phi := by
    rintro ⟨_, hRP⟩
    apply cascade_not_rightPermutive m 1 hm (by omega) false
    refine ⟨by omega, fun u1 u2 hag hne => hRP
      (fun j => u1 ⟨j.val, by dsimp only [m]; omega⟩)
      (fun j => u2 ⟨j.val, by dsimp only [m]; omega⟩)
      (fun j hj => hag ⟨j.val, by dsimp only [m]; omega⟩ (by dsimp only [m]; omega)) ?_⟩
    have hidx : (⟨(⟨d + 1 - 1, by omega⟩ : Fin (d + 1)).val, by dsimp only [m]; omega⟩ :
        Fin ((m + 2) * 1 + 1)) = ⟨(m + 2) * 1 + 1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only [m]; omega)
    rwa [hidx]
  obtain ⟨hLeft, _⟩ := cascade_two_sided_inverse m 1 hm (by omega) false
  have hLeft' : ∀ (x : Int → Bool) (i : Int),
      PiB 1 Psi (PiB 1 Phi x) (i - ((d - 1 : Nat) : Int)) = x i := by
    intro x i; rw [hpiI, hpiF, ← hsh]; exact hLeft x i
  have hLB : ∀ (w' : Nat) (Theta : (Fin w' → Bool) → Bool) (sh' : Int),
      (∀ (x : Int → Bool) (i : Int), PiB 1 Theta (PiB 1 Phi x) (i - sh') = x i) →
      2 * d - 2 ≤ w' :=
    fun _ Theta sh' hL' => reversible_left_inverse_width_ge (by omega) Phi Psi hcast_msI _ hLeft'
      Theta sh' hL'
  have hLocI : OriginLocal (d - 1) (fun y i => PiB 1 Psi y (i - ((d - 1 : Nat) : Int))) := by
    intro y1 y2 hag
    have hfun : (fun j : Fin (2 * d - 2) =>
        y1 (((1 : Nat) : Int) * (0 - ((d - 1 : Nat) : Int)) + (j.val : Int))) =
        (fun j : Fin (2 * d - 2) =>
        y2 (((1 : Nat) : Int) * (0 - ((d - 1 : Nat) : Int)) + (j.val : Int))) :=
      funext fun j => hag _ (by omega) (by omega)
    exact congrArg Psi hfun
  have hLocM : OriginLocal d (PiB 1 Phi) := by
    intro x y hag
    have hfun : (fun j : Fin (d + 1) => x (((1 : Nat) : Int) * 0 + (j.val : Int))) =
        (fun j : Fin (d + 1) => y (((1 : Nat) : Int) * 0 + (j.val : Int))) :=
      funext fun j => hag _ (by omega) (by omega)
    exact congrArg Phi hfun
  obtain ⟨G, hSCG, hLocG, hFacG⟩ := reversible_is_local_factor d (d - 1) k
    (PiB 1 Phi) (fun y i => PiB 1 Psi y (i - ((d - 1 : Nat) : Int)))
    (piB_one_shiftCommutes Phi) hLocM
    (shifted_piB_shiftCommutes Psi _) hLocI
    (fun x => funext (hLeft' x))
  have hrad : d + k + (d - 1) = 2 * d - 1 + k := by omega
  rw [hrad] at hLocG
  exact ⟨Phi, Psi, hcast_msF, hcast_msI, hPhi_degUp, hPhi_degLow, hNotLP, hNotRP,
         hLeft', hLB, G, hSCG, hLocG, hFacG⟩

end Ruliology.CellularAutomata.Rule30AsymmetricReversibleFactors
