module

public import Ruliology.CellularAutomata.Rule30ConeNoiseStability

/-!
# Diode subcubes, subcube certificates, eastern-suffix insensitivity, and seed escape

Builds directly on `Rule30ConeNoiseStability` (`coneApex`, `pointSensitivity`, `wordBitFin`,
`flipCoord`, `countPow2`, `sumCoordsNat`, and `coneApex_east_or`) to establish four
universally quantified results on the finite Rule 30 light-cone function:

1. Exact subcube cardinality `2 ^ (L - codim L mask)` and the universal bound
   `pointSensitivity L f u <= codim L mask` for every certificate at `u`.
2. Explicit `2 ^ t`-element alternating diode monochromatic subcubes of `coneApex t` of
   codimension `t + 1` for every `t : Nat` and `b0 : Bool`.
3. Existence of an insensitive coordinate among `{2t - 2, 2t - 1, 2t}`,
   `pointSensitivity <= 2 * t`, and a `(2 * t)`-bit certificate for every `t >= 2` on all
   inputs where at least one of the four easternmost coordinates `2t - 3 .. 2t` is `true`
   (`15 / 16` of the hypercube).
4. The universal bridge `center t = coneApex t (singleCellSeed t)` for every `t : Nat` and
   escape of `singleCellSeed t` from the western alternating diode subcube for all `t >= 3`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ConeCertificates

set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30ConeNoiseStability

/-! ### 0. Bitwise Coordinate Helpers Over `Rule30ConeNoiseStability` -/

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

private theorem lastBit_append {k : Nat} (w : Fin (2 ^ k)) (b : Bool) :
    lastBit (appendBit w b) = b := by
  dsimp only [lastBit, appendBit]; cases b <;> simp <;> omega

private theorem edgeSrc_append {k : Nat} (w : Fin (2 ^ k)) (b : Bool) :
    edgeSrc (appendBit w b) = w := by
  apply Fin.ext; dsimp only [edgeSrc, appendBit]; cases b <;> simp <;> omega

private theorem append_src_last {k : Nat} (u : Fin (2 ^ (k + 1))) :
    appendBit (edgeSrc u) (lastBit u) = u := by
  apply Fin.ext
  have hdm := Nat.div_add_mod u.val 2
  by_cases hm : u.val % 2 = 1
  · simp only [appendBit, edgeSrc, lastBit, decide_eq_true hm, ↓reduceIte]; omega
  · simp only [appendBit, edgeSrc, lastBit, decide_eq_false hm, Bool.false_eq_true, ↓reduceIte]; omega

private theorem prepend_append_comm {k : Nat} (a : Bool) (w : Fin (2 ^ k)) (b : Bool) :
    prependBit a (appendBit w b) = appendBit (prependBit a w) b := by
  apply Fin.ext; dsimp only [prependBit, appendBit]
  rw [Nat.pow_succ]; cases a <;> cases b <;> simp <;> omega

private theorem headBit_append {k : Nat} (w : Fin (2 ^ (k + 1))) (b : Bool) :
    headBit (appendBit w b) = headBit w := by
  conv => lhs; rw [← prepend_head_dst w, ← prepend_append_comm, headBit_prepend]

private theorem edgeDst_append {k : Nat} (w : Fin (2 ^ (k + 1))) (b : Bool) :
    edgeDst (appendBit w b) = appendBit (edgeDst w) b := by
  conv => lhs; rw [← prepend_head_dst w, ← prepend_append_comm, edgeDst_prepend]

private theorem wordBitFin_flipCoord : forall {L : Nat} (j i : Fin L) (u : Fin (2 ^ L)),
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

private theorem ext_wordBitFin : forall {L : Nat} {u v : Fin (2 ^ L)},
    (forall j : Fin L, wordBitFin u j = wordBitFin v j) -> u = v
  | 0, u, v, _ => Fin.ext (by have := u.isLt; have := v.isLt; omega)
  | L + 1, u, v, hall => by
    rw [← prepend_head_dst u, ← prepend_head_dst v,
        show headBit u = headBit v from hall ⟨0, Nat.succ_pos L⟩,
        ext_wordBitFin (fun j => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]

private theorem wordBitFin_spatialStepWord : forall (k : Nat) (u : Fin (2 ^ (k + 2))) (i : Fin k),
    wordBitFin (spatialStepWord k u) i =
      rule (wordBitFin u ⟨i.val, by omega⟩) (wordBitFin u ⟨i.val + 1, by omega⟩) (wordBitFin u ⟨i.val + 2, by omega⟩)
  | 0, _, i => nomatch i
  | _ + 1, u, ⟨0, _⟩ => by
    dsimp only [spatialStepWord, wordBitFin]; rw [headBit_prepend]
  | k + 1, u, ⟨i' + 1, hi⟩ => by
    dsimp only [spatialStepWord, wordBitFin]; rw [edgeDst_prepend]
    exact wordBitFin_spatialStepWord k (edgeDst u) ⟨i', Nat.lt_of_succ_lt_succ hi⟩

/-! ### 1. Subcube Cardinality `2 ^ (L - codim)` & Universal Sensitivity-Certificate Bound -/

def codim (L : Nat) (mask : Fin L -> Bool) : Nat :=
  sumCoordsNat L (fun j => if mask j then 1 else 0)

def inSubcube : {L : Nat} -> (Fin L -> Bool) -> (Fin L -> Bool) -> Fin (2 ^ L) -> Bool
  | 0, _, _, _ => true
  | L + 1, mask, pat, u =>
    (!mask ⟨0, Nat.succ_pos L⟩ || (headBit u == pat ⟨0, Nat.succ_pos L⟩)) &&
    inSubcube (fun j => mask ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              (fun j => pat ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (edgeDst u)

def IsCertFor (L : Nat) (f : Fin (2 ^ L) -> Bool) (u : Fin (2 ^ L)) (mask : Fin L -> Bool) : Prop :=
  forall v : Fin (2 ^ L), (forall j : Fin L, mask j = true -> wordBitFin v j = wordBitFin u j) -> f v = f u

private theorem inSubcube_iff : forall {L : Nat} (mask pat : Fin L -> Bool) (u : Fin (2 ^ L)),
    inSubcube mask pat u = true ↔ (forall j : Fin L, mask j = true -> wordBitFin u j = pat j)
  | 0, _, _, _ => Iff.intro (fun _ j => nomatch j) (fun _ => rfl)
  | L + 1, mask, pat, u => by
    dsimp only [inSubcube]
    rw [Bool.and_eq_true, inSubcube_iff]
    constructor
    · rintro ⟨h0, hrest⟩ ⟨_ | j', hj⟩ hmj
      · dsimp only [wordBitFin]; rw [hmj] at h0; simp only [Bool.not_true, Bool.false_or] at h0; exact beq_iff_eq.mp h0
      · dsimp only [wordBitFin]; exact hrest ⟨j', Nat.lt_of_succ_lt_succ hj⟩ hmj
    · intro hall; refine ⟨?_, fun j hmj => hall ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ hmj⟩
      cases hm0 : mask ⟨0, Nat.succ_pos L⟩
      · rfl
      · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]; exact hall ⟨0, Nat.succ_pos L⟩ hm0

private theorem sumCoordsNat_le : forall (L : Nat) (g1 g2 : Fin L -> Nat),
    (forall j : Fin L, g1 j ≤ g2 j) -> sumCoordsNat L g1 ≤ sumCoordsNat L g2
  | 0, _, _, _ => Nat.le_refl 0
  | L + 1, g1, g2, h => by
    dsimp only [sumCoordsNat]
    have h0 := h ⟨0, Nat.succ_pos L⟩
    have hrest := sumCoordsNat_le L (fun j => g1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (fun j => g2 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    omega

private theorem codim_le : forall (L : Nat) (mask : Fin L -> Bool), codim L mask ≤ L
  | 0, _ => Nat.le_refl 0
  | L + 1, mask => by
    dsimp only [codim, sumCoordsNat]
    have ih := codim_le L (fun j => mask ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
    dsimp only [codim] at ih
    cases mask ⟨0, Nat.succ_pos L⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem countPow2_false : forall L : Nat, countPow2 L (fun _ => false) = 0
  | 0 => rfl
  | L + 1 => by dsimp only [countPow2]; rw [countPow2_false L]

private theorem countPow2_congr : forall {L : Nat} {p q : Fin (2 ^ L) -> Bool},
    (forall u, p u = q u) -> countPow2 L p = countPow2 L q
  | 0, p, q, h => by dsimp only [countPow2]; rw [h]
  | L + 1, p, q, h => by
    dsimp only [countPow2]
    rw [countPow2_congr (fun u => h (prependBit false u)), countPow2_congr (fun u => h (prependBit true u))]

/-- Exact subcube cardinality `countPow2 L (inSubcube mask pat) = 2 ^ (L - codim L mask)` and
universal bound `pointSensitivity L f u <= codim L mask` for every certificate `IsCertFor L f u mask`. -/
theorem subcube_cardinality_and_sensitivity_certificate_bound (L : Nat) (f : Fin (2 ^ L) -> Bool) :
    (forall mask pat : Fin L -> Bool,
      countPow2 L (inSubcube mask pat) = 2 ^ (L - codim L mask)) ∧
    (forall (u : Fin (2 ^ L)) (mask : Fin L -> Bool),
      IsCertFor L f u mask -> pointSensitivity L f u ≤ codim L mask) ∧
    (forall u : Fin (2 ^ L),
      IsCertFor L f u (fun _ => true) ∧ codim L (fun _ => true) = L) := by
  have hcard : forall (K : Nat) (mask pat : Fin K -> Bool),
      countPow2 K (inSubcube mask pat) = 2 ^ (K - codim K mask) := by
    intro K; induction K with
    | zero => intros; rfl
    | succ m ihm =>
      intro mask pat
      let mask' : Fin m -> Bool := fun j => mask ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      let pat' : Fin m -> Bool := fun j => pat ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      have hle := codim_le m mask'
      dsimp only [countPow2, codim, sumCoordsNat]
      change countPow2 m (fun w => inSubcube mask pat (prependBit false w)) +
             countPow2 m (fun w => inSubcube mask pat (prependBit true w)) =
             2 ^ (m + 1 - ((if mask ⟨0, Nat.succ_pos m⟩ then 1 else 0) + codim m mask'))
      have hbranch : forall b : Bool,
          countPow2 m (fun w => inSubcube mask pat (prependBit b w)) =
          if (!mask ⟨0, Nat.succ_pos m⟩ || (b == pat ⟨0, Nat.succ_pos m⟩)) then 2 ^ (m - codim m mask') else 0 := by
        intro b
        have hfun : forall w : Fin (2 ^ m), inSubcube mask pat (prependBit b w) =
            ((!mask ⟨0, Nat.succ_pos m⟩ || (b == pat ⟨0, Nat.succ_pos m⟩)) && inSubcube mask' pat' w) := by
          intro w; dsimp only [inSubcube]; rw [headBit_prepend, edgeDst_prepend]
        rw [countPow2_congr hfun]
        cases hc : (!mask ⟨0, Nat.succ_pos m⟩ || (b == pat ⟨0, Nat.succ_pos m⟩))
        · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact countPow2_false m
        · simp only [Bool.true_and, ↓reduceIte]; exact ihm mask' pat'
      rw [hbranch false, hbranch true]
      cases hm0 : mask ⟨0, Nat.succ_pos m⟩
      · simp only [Bool.not_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte]
        rw [show m + 1 - (0 + codim m mask') = (m - codim m mask') + 1 by omega, Nat.pow_succ]; omega
      · cases hp0 : pat ⟨0, Nat.succ_pos m⟩
        · change (if (!true || (false == false)) = true then 2 ^ (m - codim m mask') else 0) +
                 (if (!true || (true == false)) = true then 2 ^ (m - codim m mask') else 0) =
                 2 ^ (m + 1 - (1 + codim m mask'))
          simp only [Bool.not_true, Bool.false_or, beq_self_eq_true, ↓reduceIte]
          have htf : (true == false) = false := rfl
          rw [htf]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [show m + 1 - (1 + codim m mask') = m - codim m mask' by omega]
        · change (if (!true || (false == true)) = true then 2 ^ (m - codim m mask') else 0) +
                 (if (!true || (true == true)) = true then 2 ^ (m - codim m mask') else 0) =
                 2 ^ (m + 1 - (1 + codim m mask'))
          have hft : (false == true) = false := rfl
          rw [hft]; simp only [Bool.not_true, Bool.false_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [show m + 1 - (1 + codim m mask') = m - codim m mask' by omega]
  refine ⟨hcard L, fun u mask hcert => ?_, fun u => ⟨fun v hv => ?_, ?_⟩⟩
  · dsimp only [pointSensitivity, codim]
    refine sumCoordsNat_le L _ _ (fun j => ?_)
    by_cases hs : f (flipCoord j u) ≠ f u
    · have hmj : mask j = true := by
        cases hmk : mask j
        · exfalso; refine hs (hcert (flipCoord j u) (fun i hmi => ?_))
          have hne : i ≠ j := fun he => by rw [he, hmk] at hmi; nomatch hmi
          rw [wordBitFin_flipCoord j i u, ite_eq_right hne]
        · rfl
      rw [decide_eq_true hs, hmj]; exact Nat.le_refl 1
    · rw [decide_eq_false hs]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · rw [ext_wordBitFin (fun j => hv j rfl)]
  · clear f u; induction L with
    | zero => rfl
    | succ m ihm => change 1 + codim m (fun _ => true) = m + 1; rw [ihm]; omega

/-! ### 2. Alternating Diode Monochromatic Subcube (`All t : Nat`) -/

def diodeMask (t : Nat) (j : Fin (2 * t + 1)) : Bool :=
  decide (j.val ≤ t)

def diodePat (t : Nat) (b0 : Bool) (j : Fin (2 * t + 1)) : Bool :=
  if j.val = 0 then b0 else decide ((t - j.val) % 2 = 0)

private theorem spatialStepWord_preserves_diode : forall (t : Nat) (b0 : Bool) (u : Fin (2 ^ (2 * (t + 1) + 1))),
    inSubcube (diodeMask (t + 1)) (diodePat (t + 1) b0) u = true ->
    inSubcube (diodeMask t) (diodePat t (!b0)) (spatialStepWord (2 * t + 1) u) = true := by
  intro t b0 u hin
  have hu := (inSubcube_iff (diodeMask (t + 1)) (diodePat (t + 1) b0) u).mp hin
  have hbit_u : forall (v : Nat) (hv : v < 2 * (t + 1) + 1), v ≤ t + 1 ->
      wordBitFin u ⟨v, hv⟩ = (if v = 0 then b0 else decide ((t + 1 - v) % 2 = 0)) := by
    intro v hv hle
    exact hu ⟨v, hv⟩ (by dsimp only [diodeMask]; exact decide_eq_true hle)
  refine (inSubcube_iff (diodeMask t) (diodePat t (!b0)) _).mpr (fun i hi_mask => ?_)
  have hi_le : i.val ≤ t := of_decide_eq_true hi_mask
  rw [wordBitFin_spatialStepWord (2 * t + 1) u i]
  by_cases hi0 : i.val = 0
  · dsimp only [diodePat]; rw [ite_eq_left hi0]
    have hu0 : wordBitFin u ⟨i.val, by omega⟩ = b0 := by
      rw [hbit_u i.val (by omega) (by omega), ite_eq_left hi0]
    have hu1 : wordBitFin u ⟨i.val + 1, by omega⟩ = decide (t % 2 = 0) := by
      rw [hbit_u (i.val + 1) (by omega) (by omega), ite_eq_right (by omega), show t + 1 - (i.val + 1) = t by omega]
    by_cases ht0 : t = 0
    · subst ht0; simp only [Nat.zero_mod, decide_true] at hu1
      rw [hu0, hu1]; dsimp only [rule]; cases b0 <;> cases wordBitFin u ⟨i.val + 2, by omega⟩ <;> rfl
    · have hu2 : wordBitFin u ⟨i.val + 2, by omega⟩ = decide ((t - 1) % 2 = 0) := by
        rw [hbit_u (i.val + 2) (by omega) (by omega), ite_eq_right (by omega), show t + 1 - (i.val + 2) = t - 1 by omega]
      have hor : (decide (t % 2 = 0) || decide ((t - 1) % 2 = 0)) = true := by
        by_cases hp : t % 2 = 0
        · rw [decide_eq_true hp, Bool.true_or]
        · rw [decide_eq_true (by omega : (t - 1) % 2 = 0), Bool.or_true]
      rw [hu0, hu1, hu2]; dsimp only [rule]; rw [hor]; cases b0 <;> rfl
  · dsimp only [diodePat]; rw [ite_eq_right hi0]
    have hui : wordBitFin u ⟨i.val, by omega⟩ = decide ((t + 1 - i.val) % 2 = 0) := by
      rw [hbit_u i.val (by omega) (by omega), ite_eq_right hi0]
    have hui1 : wordBitFin u ⟨i.val + 1, by omega⟩ = decide ((t - i.val) % 2 = 0) := by
      rw [hbit_u (i.val + 1) (by omega) (by omega), ite_eq_right (by omega), show t + 1 - (i.val + 1) = t - i.val by omega]
    have hneg : (!decide ((t + 1 - i.val) % 2 = 0)) = decide ((t - i.val) % 2 = 0) := by
      by_cases hp : (t - i.val) % 2 = 0
      · rw [decide_eq_true hp, decide_eq_false (by omega : (t + 1 - i.val) % 2 ≠ 0)]; rfl
      · rw [decide_eq_false hp, decide_eq_true (by omega : (t + 1 - i.val) % 2 = 0)]; rfl
    have hrule_or : forall x y z : Bool, (y || z) = true -> rule x y z = (!x) := by
      intro x y z h; cases x <;> cases y <;> cases z <;> simp_all [rule]
    by_cases hit : i.val = t
    · have ht0 : decide ((t - i.val) % 2 = 0) = true := decide_eq_true (by omega)
      rw [hui, hui1, ht0, hrule_or _ _ _ (Bool.true_or _), hneg, ht0]
    · have hui2 : wordBitFin u ⟨i.val + 2, by omega⟩ = decide ((t - 1 - i.val) % 2 = 0) := by
        rw [hbit_u (i.val + 2) (by omega) (by omega), ite_eq_right (by omega), show t + 1 - (i.val + 2) = t - 1 - i.val by omega]
      have hor : (decide ((t - i.val) % 2 = 0) || decide ((t - 1 - i.val) % 2 = 0)) = true := by
        by_cases hp : (t - i.val) % 2 = 0
        · rw [decide_eq_true hp, Bool.true_or]
        · rw [decide_eq_true (by omega : (t - 1 - i.val) % 2 = 0), Bool.or_true]
      rw [hui, hui1, hui2, hrule_or _ _ _ hor, hneg]

private theorem coneApex_on_diode : forall (t : Nat) (b0 : Bool) (u : Fin (2 ^ (2 * t + 1))),
    inSubcube (diodeMask t) (diodePat t b0) u = true ->
    coneApex t u = xor b0 (decide (t % 2 = 1))
  | 0, b0, u, hin => by
    have hu := (inSubcube_iff (diodeMask 0) (diodePat 0 b0) u).mp hin ⟨0, by decide⟩ rfl
    dsimp only [coneApex, wordBitFin, diodePat, ↓reduceIte] at hu ⊢
    rw [hu]; simp
  | t + 1, b0, u, hin => by
    dsimp only [coneApex]
    rw [coneApex_on_diode t (!b0) (spatialStepWord (2 * t + 1) u) (spatialStepWord_preserves_diode t b0 u hin)]
    by_cases ht : t % 2 = 1
    · rw [decide_eq_true ht, decide_eq_false (by omega : (t + 1) % 2 ≠ 1)]; cases b0 <;> rfl
    · rw [decide_eq_false ht, decide_eq_true (by omega : (t + 1) % 2 = 1)]; cases b0 <;> rfl

/-- Alternating diode monochromatic subcube theorem: for every `t : Nat` and `b0 : Bool`,
`diodeMask t` has codimension `t + 1` (cardinality `2 ^ t` in `Fin (2 ^ (2 * t + 1))`), and
every `u` matching `(diodeMask t, diodePat t b0)` evaluates to `xor b0 (decide (t % 2 = 1))`
with `diodeMask t` as a `(t + 1)`-bit certificate. -/
theorem alternating_diode_monochromatic_subcube (t : Nat) (b0 : Bool) :
    codim (2 * t + 1) (diodeMask t) = t + 1 ∧
    countPow2 (2 * t + 1) (inSubcube (diodeMask t) (diodePat t b0)) = 2 ^ t ∧
    (forall u : Fin (2 ^ (2 * t + 1)), inSubcube (diodeMask t) (diodePat t b0) u = true ->
      coneApex t u = xor b0 (decide (t % 2 = 1)) ∧
      IsCertFor (2 * t + 1) (coneApex t) u (diodeMask t)) := by
  have hcod : codim (2 * t + 1) (diodeMask t) = t + 1 := by
    have hpre : forall (K B : Nat) (off : Nat), off ≤ B + 1 -> B + 1 ≤ off + K ->
        sumCoordsNat K (fun j : Fin K => if decide (off + j.val ≤ B) then 1 else 0) = B + 1 - off := by
      intro K; induction K with
      | zero => intros B off h1 h2; dsimp only [sumCoordsNat]; omega
      | succ m ihm =>
        intro B off h1 h2; dsimp only [sumCoordsNat]
        by_cases hle : off ≤ B
        · change (if decide (off + 0 ≤ B) then 1 else 0) + sumCoordsNat m (fun j : Fin m => if decide (off + (j.val + 1) ≤ B) then 1 else 0) = B + 1 - off
          rw [Nat.add_zero, decide_eq_true hle]; simp only [↓reduceIte]
          have hfn : (fun j : Fin m => if decide (off + (j.val + 1) ≤ B) then 1 else 0) =
              (fun j : Fin m => if decide ((off + 1) + j.val ≤ B) then 1 else 0) := by
            funext j; rw [show off + (j.val + 1) = (off + 1) + j.val by omega]
          rw [hfn, ihm B (off + 1) (by omega) (by omega)]; omega
        · have heq : off = B + 1 := by omega
          subst heq; rw [Nat.add_zero, decide_eq_false (by omega)]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hz : forall (r : Nat) (g : Fin r -> Nat), (forall j, g j = 0) -> sumCoordsNat r g = 0 := by
            intro r; induction r with | zero => intros; rfl | succ r' ihr => intro g hg; dsimp only [sumCoordsNat]; rw [hg ⟨0, Nat.succ_pos r'⟩, ihr _ (fun j => hg ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]
          rw [hz m _ (fun j => by rw [decide_eq_false (by omega)]; rfl)]; omega
    dsimp only [codim, diodeMask]
    have h0 := hpre (2 * t + 1) t 0 (by omega) (by omega)
    simpa using h0
  have hcnt : countPow2 (2 * t + 1) (inSubcube (diodeMask t) (diodePat t b0)) = 2 ^ t := by
    rw [(subcube_cardinality_and_sensitivity_certificate_bound (2 * t + 1) (coneApex t)).1, hcod,
        show 2 * t + 1 - (t + 1) = t by omega]
  refine ⟨hcod, hcnt, fun u hin => ⟨coneApex_on_diode t b0 u hin, fun v hv => ?_⟩⟩
  have hu_iff := (inSubcube_iff (diodeMask t) (diodePat t b0) u).mp hin
  have hv_in : inSubcube (diodeMask t) (diodePat t b0) v = true :=
    (inSubcube_iff (diodeMask t) (diodePat t b0) v).mpr (fun j hj => (hv j hj).trans (hu_iff j hj))
  rw [coneApex_on_diode t b0 v hv_in, coneApex_on_diode t b0 u hin]

/-! ### 3. Eastern-Suffix Insensitivity & Sub-Maximal Bounds (`All t >= 2`, `15 / 16` of Cube) -/

private theorem wordBitFin_append_last : forall (k : Nat) (w : Fin (2 ^ k)) (b : Bool),
    wordBitFin (appendBit w b) ⟨k, Nat.lt_succ_self k⟩ = b
  | 0, _, b => by dsimp only [wordBitFin, headBit, appendBit]; cases b <;> simp
  | k + 1, w, b => by
    conv => lhs; rw [← prepend_head_dst w, ← prepend_append_comm]
    dsimp only [wordBitFin]; rw [edgeDst_prepend]; exact wordBitFin_append_last k (edgeDst w) b

private theorem wordBitFin_append_init : forall (k : Nat) (w : Fin (2 ^ k)) (b : Bool) (j : Fin k),
    wordBitFin (appendBit w b) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = wordBitFin w j
  | 0, _, _, j => nomatch j
  | _ + 1, w, b, ⟨0, _⟩ => by dsimp only [wordBitFin]; exact headBit_append w b
  | k + 1, w, b, ⟨j' + 1, hj⟩ => by
    dsimp only [wordBitFin]; rw [edgeDst_append]
    exact wordBitFin_append_init k (edgeDst w) b ⟨j', Nat.lt_of_succ_lt_succ hj⟩

private theorem flipCoord_append_last : forall (k : Nat) (w : Fin (2 ^ k)) (b : Bool),
    flipCoord ⟨k, Nat.lt_succ_self k⟩ (appendBit w b) = appendBit w (!b)
  | 0, w, b => by
    apply Fin.ext; dsimp only [flipCoord, prependBit, headBit, edgeDst, appendBit]
    have hw := w.isLt; cases b <;> simp <;> omega
  | k + 1, w, b => by
    conv => lhs; rw [← prepend_head_dst w, ← prepend_append_comm]
    dsimp only [flipCoord]; rw [headBit_prepend, edgeDst_prepend, flipCoord_append_last k (edgeDst w) b,
      prepend_append_comm, prepend_head_dst]

private theorem flipCoord_append_init : forall (k : Nat) (w : Fin (2 ^ k)) (b : Bool) (j : Fin k),
    flipCoord ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ (appendBit w b) = appendBit (flipCoord j w) b
  | 0, _, _, j => nomatch j
  | _ + 1, w, b, ⟨0, _⟩ => by
    dsimp only [flipCoord]; rw [headBit_append, edgeDst_append, prepend_append_comm]
  | k + 1, w, b, ⟨j' + 1, hj⟩ => by
    dsimp only [flipCoord]; rw [headBit_append, edgeDst_append, flipCoord_append_init k (edgeDst w) b ⟨j', Nat.lt_of_succ_lt_succ hj⟩, prepend_append_comm]

private theorem spatialStepWord_append : forall (k : Nat) (w : Fin (2 ^ (k + 2))) (c : Bool),
    spatialStepWord (k + 1) (appendBit w c) =
      appendBit (spatialStepWord k w) (rule (lastBit (edgeSrc w)) (lastBit w) c)
  | 0, w, c => by
    -- `w : Fin 4`: check all 4 values of `w` and 2 of `c`!
    have h4 : forall (u : Fin (2 ^ 2)) (x : Bool),
        spatialStepWord 1 (appendBit u x) = appendBit (spatialStepWord 0 u) (rule (lastBit (edgeSrc u)) (lastBit u) x) := by decide
    exact h4 w c
  | k + 1, w, c => by
    have hsrc_prepend : forall {m : Nat} (a : Bool) (z : Fin (2 ^ (m + 1))),
        edgeSrc (prependBit a z) = prependBit a (edgeSrc z) := by
      intro m a z; conv => lhs; rw [← append_src_last z, prepend_append_comm, edgeSrc_append]
    have hlast_prepend : forall {m : Nat} (a : Bool) (z : Fin (2 ^ (m + 1))),
        lastBit (prependBit a z) = lastBit z := by
      intro m a z; conv => lhs; rw [← append_src_last z, prepend_append_comm, lastBit_append]
    let u1 := edgeDst (appendBit w c)
    let u2 := edgeDst u1
    change prependBit (rule (headBit (appendBit w c)) (headBit u1) (headBit u2)) (spatialStepWord (k + 1) u1) =
      appendBit (prependBit (rule (headBit w) (headBit (edgeDst w)) (headBit (edgeDst (edgeDst w)))) (spatialStepWord k (edgeDst w)))
        (rule (lastBit (edgeSrc w)) (lastBit w) c)
    dsimp only [u1, u2]
    rw [headBit_append, edgeDst_append, headBit_append, edgeDst_append, headBit_append,
        spatialStepWord_append k (edgeDst w) c, prepend_append_comm]
    congr 1
    conv => rhs; rw [← prepend_head_dst w]
    rw [hsrc_prepend, hlast_prepend, hlast_prepend]

private theorem cert_of_insensitive {L : Nat} {f : Fin (2 ^ L) -> Bool} {u : Fin (2 ^ L)} (j0 : Fin L)
    (hins : f (flipCoord j0 u) = f u) :
    pointSensitivity L f u ≤ L - 1 ∧
    IsCertFor L f u (fun i => !decide (i = j0)) ∧
    codim L (fun i => !decide (i = j0)) = L - 1 := by
  let mask : Fin L -> Bool := fun i => !decide (i = j0)
  have hcert : IsCertFor L f u mask := by
    intro v hv
    by_cases hbj : wordBitFin v j0 = wordBitFin u j0
    · have hvu : v = u := ext_wordBitFin (fun i => by
        by_cases hij : i = j0
        · rw [hij]; exact hbj
        · exact hv i (by dsimp only [mask]; rw [decide_eq_false hij]; rfl))
      rw [hvu]
    · have hv_fl : v = flipCoord j0 u := ext_wordBitFin (fun i => by
        rw [wordBitFin_flipCoord j0 i u]
        by_cases hij : i = j0
        · rw [hij, ite_eq_left rfl]
          rcases hv0 : wordBitFin v j0 with _ | _ <;> rcases hu0 : wordBitFin u j0 with _ | _ <;> simp_all
        · rw [ite_eq_right hij]; exact hv i (by dsimp only [mask]; rw [decide_eq_false hij]; rfl))
      rw [hv_fl]; exact hins
  have hcod : codim L mask = L - 1 := by
    have hex : forall (K : Nat) (k0 : Fin K), sumCoordsNat K (fun i : Fin K => if !decide (i = k0) then 1 else 0) = K - 1 := by
      intro K; induction K with
      | zero => intro k0; nomatch k0
      | succ m ihm =>
        rintro ⟨_ | k', hk⟩
        · dsimp only [sumCoordsNat]; simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have hall1 : forall r : Nat, sumCoordsNat r (fun _ => 1) = r := by
            intro r; induction r with | zero => rfl | succ r' ihr => dsimp only [sumCoordsNat]; rw [ihr]; omega
          have hfn : (fun j : Fin m => if !decide ((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 1)) = ⟨0, hk⟩) then 1 else 0) = (fun _ => 1) := by
            funext j; rw [decide_eq_false (fun h => by injection h; omega)]; rfl
          rw [hfn, hall1 m]; rfl
        · change (if !decide ((⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = ⟨k' + 1, hk⟩) then 1 else 0) +
                 sumCoordsNat m (fun j : Fin m => if !decide ((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 1)) = ⟨k' + 1, hk⟩) then 1 else 0) = m + 1 - 1
          rw [decide_eq_false (fun h => by injection h; omega)]; simp only [Bool.not_false, ↓reduceIte]
          have hfn : (fun j : Fin m => if !decide ((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 1)) = ⟨k' + 1, hk⟩) then 1 else 0) =
              (fun j : Fin m => if !decide (j = ⟨k', Nat.lt_of_succ_lt_succ hk⟩) then 1 else 0) := by
            funext j; have heq_b : decide ((⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (m + 1)) = ⟨k' + 1, hk⟩) = decide (j = ⟨k', Nat.lt_of_succ_lt_succ hk⟩) :=
              decide_eq_decide.mpr ⟨fun h => Fin.ext (by dsimp only; have hv := congrArg Fin.val h; dsimp only at hv; omega), fun h => Fin.ext (by dsimp only; have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩
            rw [heq_b]
          rw [hfn, ihm ⟨k', Nat.lt_of_succ_lt_succ hk⟩]; omega
    exact hex L j0
  have hsens := (subcube_cardinality_and_sensitivity_certificate_bound L f).2.1 u mask hcert
  rw [hcod] at hsens; exact ⟨hsens, hcert, hcod⟩

/-- Eastern-suffix insensitivity and sub-maximal sensitivity & certificate bounds: for every
`t >= 2` and every input `u : Fin (2 ^ (2 * t + 1))` where at least one of the four easternmost
coordinates `2t - 3, 2t - 2, 2t - 1, 2t` is `true` (`15 / 16` of the hypercube), at least one
of the three easternmost coordinates `{2t - 2, 2t - 1, 2t}` is insensitive at `u`, establishing
`pointSensitivity (2 * t + 1) (coneApex t) u <= 2 * t` and a `(2 * t)`-bit certificate. -/
theorem eastern_suffix_insensitivity_and_submaximal_bounds (t : Nat) (ht : 2 ≤ t)
    (u : Fin (2 ^ (2 * t + 1)))
    (hblack : wordBitFin u ⟨2 * t - 3, by omega⟩ = true ∨
              wordBitFin u ⟨2 * t - 2, by omega⟩ = true ∨
              wordBitFin u ⟨2 * t - 1, by omega⟩ = true ∨
              wordBitFin u ⟨2 * t, by omega⟩ = true) :
    (exists j : Fin (2 * t + 1), 2 * t - 2 ≤ j.val ∧ coneApex t (flipCoord j u) = coneApex t u) ∧
    pointSensitivity (2 * t + 1) (coneApex t) u ≤ 2 * t ∧
    (exists mask : Fin (2 * t + 1) -> Bool, IsCertFor (2 * t + 1) (coneApex t) u mask ∧ codim (2 * t + 1) mask = 2 * t) := by
  rcases t with _ | _ | m
  · omega
  · omega
  have hex_j : exists j : Fin (2 * (m + 2) + 1), 2 * (m + 2) - 2 ≤ j.val ∧ coneApex (m + 2) (flipCoord j u) = coneApex (m + 2) u := by
    -- Now `u : Fin (2 ^ (2 * (m + 2) + 1))` = `Fin (2 ^ ((2 * m + 4) + 1))` definitionally!
    let u4 : Fin (2 ^ (2 * m + 4)) := edgeSrc u; let e : Bool := lastBit u
    let u3 : Fin (2 ^ (2 * m + 3)) := edgeSrc u4; let d : Bool := lastBit u4
    let u2 : Fin (2 ^ (2 * m + 2)) := edgeSrc u3; let c : Bool := lastBit u3
    let u1 : Fin (2 ^ (2 * m + 1)) := edgeSrc u2; let a : Bool := lastBit u2
    let u0 : Fin (2 ^ (2 * m)) := edgeSrc u1; let x0 : Bool := lastBit u1
    have hu4 : u = appendBit u4 e := (append_src_last u).symm
    have hu3 : u4 = appendBit u3 d := (append_src_last u4).symm
    have hu2 : u3 = appendBit u2 c := (append_src_last u3).symm
    have hu1 : u2 = appendBit u1 a := (append_src_last u2).symm
    have hu0 : u1 = appendBit u0 x0 := (append_src_last u1).symm
    -- Identify the 4 eastern bits `a, c, d, e`:
    have hbit_e : wordBitFin u ⟨2 * (m + 2), by omega⟩ = e := by
      rw [hu4]; exact wordBitFin_append_last (2 * m + 4) u4 e
    have hbit_d : wordBitFin u ⟨2 * (m + 2) - 1, by omega⟩ = d := by
      rw [hu4]
      have h1 := wordBitFin_append_init (2 * m + 4) u4 e ⟨2 * m + 3, by omega⟩
      have heq_i : (⟨2 * (m + 2) - 1, by omega⟩ : Fin (2 * (m + 2) + 1)) = ⟨2 * m + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq_i, h1, hu3]; exact wordBitFin_append_last (2 * m + 3) u3 d
    have hbit_c : wordBitFin u ⟨2 * (m + 2) - 2, by omega⟩ = c := by
      rw [hu4]
      have h1 := wordBitFin_append_init (2 * m + 4) u4 e ⟨2 * m + 2, by omega⟩
      have heq_i : (⟨2 * (m + 2) - 2, by omega⟩ : Fin (2 * (m + 2) + 1)) = ⟨2 * m + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq_i, h1, hu3, wordBitFin_append_init (2 * m + 3) u3 d ⟨2 * m + 2, by omega⟩, hu2]
      exact wordBitFin_append_last (2 * m + 2) u2 c
    have hbit_a : wordBitFin u ⟨2 * (m + 2) - 3, by omega⟩ = a := by
      rw [hu4]
      have h1 := wordBitFin_append_init (2 * m + 4) u4 e ⟨2 * m + 1, by omega⟩
      have heq_i : (⟨2 * (m + 2) - 3, by omega⟩ : Fin (2 * (m + 2) + 1)) = ⟨2 * m + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq_i, h1, hu3, wordBitFin_append_init (2 * m + 3) u3 d ⟨2 * m + 1, by omega⟩,
          hu2, wordBitFin_append_init (2 * m + 2) u2 c ⟨2 * m + 1, by omega⟩, hu1]
      exact wordBitFin_append_last (2 * m + 1) u1 a
    rw [hbit_a, hbit_c, hbit_d, hbit_e] at hblack
    have hstep5 : forall (a' c' d' e' : Bool),
        coneApex (m + 2) (appendBit (appendBit (appendBit (appendBit (appendBit u0 x0) a') c') d') e') =
        coneApex (m + 1) (appendBit (appendBit (appendBit (spatialStepWord (2 * m) (appendBit (appendBit u0 x0) a')) (rule x0 a' c')) (rule a' c' d')) (rule c' d' e')) := by
      intro a' c' d' e'
      change coneApex (m + 1) (spatialStepWord ((2 * m + 2) + 1) (appendBit (appendBit (appendBit (appendBit (appendBit u0 x0) a') c') d') e')) = _
      rw [spatialStepWord_append (2 * m + 2), edgeSrc_append, lastBit_append, lastBit_append,
          spatialStepWord_append (2 * m + 1), edgeSrc_append, lastBit_append, lastBit_append,
          spatialStepWord_append (2 * m), edgeSrc_append, lastBit_append, lastBit_append]
    by_cases he : e = true
    · let jd : Fin (2 * (m + 2) + 1) := ⟨2 * m + 3, by omega⟩
      refine ⟨jd, by dsimp only [jd]; omega, ?_⟩
      have hfl : flipCoord jd u = appendBit (appendBit u3 (!d)) true := by
        rw [hu4, he]; dsimp only [jd]
        rw [flipCoord_append_init (2 * m + 4) u4 true ⟨2 * m + 3, by omega⟩, hu3, flipCoord_append_last (2 * m + 3) u3 d]
      have hu_rhs : u = appendBit (appendBit u3 d) true := by rw [hu4, hu3, he]
      rw [hfl]; conv => rhs; rw [hu_rhs]
      change coneApex ((m + 1) + 1) (appendBit (appendBit u3 (!d)) true) = coneApex ((m + 1) + 1) (appendBit (appendBit u3 d) true)
      rw [coneApex_east_or (m + 1) u3 (!d) true, coneApex_east_or (m + 1) u3 d true, Bool.or_true, Bool.or_true]
    · by_cases hd : d = true
      · let je : Fin (2 * (m + 2) + 1) := ⟨2 * m + 4, by omega⟩
        refine ⟨je, by dsimp only [je]; omega, ?_⟩
        have hfl : flipCoord je u = appendBit (appendBit u3 true) (!e) := by
          rw [hu4, hu3, hd]; exact flipCoord_append_last (2 * m + 4) (appendBit u3 true) e
        have hu_rhs : u = appendBit (appendBit u3 true) e := by rw [hu4, hu3, hd]
        rw [hfl]; conv => rhs; rw [hu_rhs]
        change coneApex ((m + 1) + 1) (appendBit (appendBit u3 true) (!e)) = coneApex ((m + 1) + 1) (appendBit (appendBit u3 true) e)
        rw [coneApex_east_or (m + 1) u3 true (!e), coneApex_east_or (m + 1) u3 true e, Bool.true_or, Bool.true_or]
      · have hd0 : d = false := Bool.eq_false_iff.mpr hd
        have he0 : e = false := Bool.eq_false_iff.mpr he
        by_cases ha : a = true
        · -- `a = true` (for BOTH `c = false` and `c = true`!): flip `jc = 2 * m + 2` (`c -> !c`)!
          let jc : Fin (2 * (m + 2) + 1) := ⟨2 * m + 2, by omega⟩
          refine ⟨jc, by dsimp only [jc]; omega, ?_⟩
          have hfl : flipCoord jc u = appendBit (appendBit (appendBit (appendBit (appendBit u0 x0) true) (!c)) false) false := by
            rw [hu4, he0, flipCoord_append_init (2 * m + 4) u4 false ⟨2 * m + 2, by omega⟩,
                hu3, hd0, flipCoord_append_init (2 * m + 3) u3 false ⟨2 * m + 2, by omega⟩,
                hu2, flipCoord_append_last (2 * m + 2) u2 c, hu1, ha, hu0]
          have hu_exp : u = appendBit (appendBit (appendBit (appendBit (appendBit u0 x0) true) c) false) false := by
            rw [hu4, he0, hu3, hd0, hu2, hu1, ha, hu0]
          rw [hfl]; conv => rhs; rw [hu_exp]
          rw [hstep5 true (!c) false false, hstep5 true c false false]
          have hr_x0 : rule x0 true (!c) = rule x0 true c := by cases x0 <;> cases c <;> rfl
          rw [hr_x0]
          let r_base := appendBit (spatialStepWord (2 * m) (appendBit (appendBit u0 x0) true)) (rule x0 true c)
          have hcL := coneApex_east_or m r_base (rule true (!c) false) (rule (!c) false false)
          have hcR := coneApex_east_or m r_base (rule true c false) (rule c false false)
          change coneApex (m + 1) (appendBit (appendBit r_base (rule true (!c) false)) (rule (!c) false false)) =
                 coneApex (m + 1) (appendBit (appendBit r_base (rule true c false)) (rule c false false))
          rw [hcL, hcR]
          have hor_c : (rule true (!c) false || rule (!c) false false) = (rule true c false || rule c false false) := by
            cases c <;> rfl
          rw [hor_c]
        · -- `a = false, d = false, e = false` -> `c = true`! Flip `je = 2 * m + 4` (`e : false -> true`)!
          have ha0 : a = false := Bool.eq_false_iff.mpr ha
          have hc1 : c = true := by
            rcases hblack with h | h | h | h
            · exact absurd h ha
            · exact h
            · exact absurd h hd
            · exact absurd h he
          let je : Fin (2 * (m + 2) + 1) := ⟨2 * m + 4, by omega⟩
          refine ⟨je, by dsimp only [je]; omega, ?_⟩
          have hfl : flipCoord je u = appendBit (appendBit (appendBit (appendBit (appendBit u0 x0) false) true) false) true := by
            rw [hu4, he0, hu3, hd0, hu2, hc1, hu1, ha0, hu0]; exact flipCoord_append_last (2 * m + 4) _ false
          have hu_exp : u = appendBit (appendBit (appendBit (appendBit (appendBit u0 x0) false) true) false) false := by
            rw [hu4, he0, hu3, hd0, hu2, hc1, hu1, ha0, hu0]
          rw [hfl]; conv => rhs; rw [hu_exp]
          rw [hstep5 false true false true, hstep5 false true false false]
          let r_base := appendBit (spatialStepWord (2 * m) (appendBit (appendBit u0 x0) false)) (rule x0 false true)
          have hcL := coneApex_east_or m r_base (rule false true false) (rule true false true)
          have hcR := coneApex_east_or m r_base (rule false true false) (rule true false false)
          change coneApex (m + 1) (appendBit (appendBit r_base (rule false true false)) (rule true false true)) =
                 coneApex (m + 1) (appendBit (appendBit r_base (rule false true false)) (rule true false false))
          rw [hcL, hcR]; rfl
  obtain ⟨j0, hj_lo, hj_ins⟩ := hex_j
  obtain ⟨hsens, hcert, hcod⟩ := cert_of_insensitive j0 hj_ins
  change (exists j : Fin (2 * (m + 2) + 1), _) ∧ pointSensitivity (2 * (m + 2) + 1) (coneApex (m + 2)) u ≤ 2 * (m + 2) ∧
    (exists mask : Fin (2 * (m + 2) + 1) -> Bool, IsCertFor (2 * (m + 2) + 1) (coneApex (m + 2)) u mask ∧ codim (2 * (m + 2) + 1) mask = 2 * (m + 2))
  exact ⟨⟨j0, hj_lo, hj_ins⟩, by omega, ⟨fun i => !decide (i = j0), hcert, by omega⟩⟩

/-! ### 4. Universal Seed Bridge `center t = coneApex t (singleCellSeed t)` & Diode Escape (`t >= 3`) -/

def singleCellSeed (t : Nat) : Fin (2 ^ (2 * t + 1)) :=
  ⟨2 ^ t, Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : t < 2 * t + 1)⟩

private theorem wordBitFin_zero : forall (M : Nat) (idx : Fin M), wordBitFin ⟨0, Nat.two_pow_pos M⟩ idx = false
  | 0, idx => nomatch idx
  | r + 1, ⟨0, _⟩ => by dsimp only [wordBitFin, headBit]; exact decide_eq_false (by have := Nat.two_pow_pos r; omega)
  | r + 1, ⟨i' + 1, hi⟩ => by
    dsimp only [wordBitFin, edgeDst]
    have h0 : (⟨0 % 2 ^ r, Nat.mod_lt _ (Nat.two_pow_pos r)⟩ : Fin (2 ^ r)) = ⟨0, Nat.two_pow_pos r⟩ := Fin.ext (Nat.zero_mod _)
    rw [h0]; exact wordBitFin_zero r ⟨i', Nat.lt_of_succ_lt_succ hi⟩

private theorem wordBitFin_two_pow : forall (L k : Nat) (hk : k < L) (j : Fin L),
    wordBitFin ⟨2 ^ (L - 1 - k), Nat.pow_lt_pow_right (by omega) (by omega)⟩ j = decide (j.val = k)
  | 0, _, hk, _ => by omega
  | L + 1, 0, _, ⟨0, _⟩ => by
    dsimp only [wordBitFin, headBit]; simp
  | L + 1, 0, _, ⟨j' + 1, hj⟩ => by
    dsimp only [wordBitFin, edgeDst]
    have h0 : (⟨2 ^ (L + 1 - 1 - 0) % 2 ^ L, Nat.mod_lt _ (Nat.two_pow_pos L)⟩ : Fin (2 ^ L)) = ⟨0, Nat.two_pow_pos L⟩ :=
      Fin.ext (by dsimp only; rw [show L + 1 - 1 - 0 = L by omega, Nat.mod_self])
    rw [h0, decide_eq_false (by omega)]
    exact wordBitFin_zero L ⟨j', Nat.lt_of_succ_lt_succ hj⟩
  | L + 1, k + 1, hk, ⟨0, _⟩ => by
    dsimp only [wordBitFin, headBit]
    have hlt : 2 ^ (L + 1 - 1 - (k + 1)) < 2 ^ L := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  | L + 1, k + 1, hk, ⟨j' + 1, hj⟩ => by
    dsimp only [wordBitFin, edgeDst]
    have hexp : L + 1 - 1 - (k + 1) = L - 1 - k := by omega
    have hlt : 2 ^ (L - 1 - k) < 2 ^ L := Nat.pow_lt_pow_right (by omega) (by omega)
    simp only [hexp, Nat.mod_eq_of_lt hlt]
    rw [wordBitFin_two_pow L k (by omega) ⟨j', Nat.lt_of_succ_lt_succ hj⟩]
    exact decide_eq_decide.mpr (by dsimp only; omega)

private theorem coneApex_matches_cell : forall (s k : Nat) (x0 : Int) (u : Fin (2 ^ (2 * s + 1))),
    (forall j : Fin (2 * s + 1), wordBitFin u j = cell k (x0 + (j.val : Int))) ->
    coneApex s u = cell (k + s) (x0 + (s : Int))
  | 0, k, x0, u, hu => by
    have h0 := hu ⟨0, by decide⟩
    dsimp only [coneApex, wordBitFin] at h0 ⊢
    rw [h0, Nat.add_zero]
  | s + 1, k, x0, u, hu => by
    dsimp only [coneApex]
    have hstep : forall i : Fin (2 * s + 1),
        wordBitFin (spatialStepWord (2 * s + 1) u) i = cell (k + 1) ((x0 + 1) + (i.val : Int)) := by
      intro i
      rw [wordBitFin_spatialStepWord (2 * s + 1) u i,
          hu ⟨i.val, by omega⟩, hu ⟨i.val + 1, by omega⟩, hu ⟨i.val + 2, by omega⟩]
      have e0 : x0 + (i.val : Int) = (x0 + 1 + (i.val : Int)) - 1 := by omega
      have e1 : x0 + (((i.val + 1 : Nat) : Int)) = x0 + 1 + (i.val : Int) := by omega
      have e2 : x0 + (((i.val + 2 : Nat) : Int)) = (x0 + 1 + (i.val : Int)) + 1 := by omega
      rw [e0, e1, e2]; rfl
    rw [coneApex_matches_cell s (k + 1) (x0 + 1) (spatialStepWord (2 * s + 1) u) hstep,
        show k + 1 + s = k + (s + 1) by omega]
    congr 1; omega

/-- Universal link `center t = coneApex t (singleCellSeed t)` for every `t : Nat` and escape of
`singleCellSeed t` from the western alternating diode subcube `(diodeMask t, diodePat t b0)`
for every `t >= 3` and `b0 : Bool`. -/
theorem single_cell_seed_diode_escape :
    (forall t : Nat, center t = coneApex t (singleCellSeed t)) ∧
    (forall (t : Nat) (b0 : Bool), 3 ≤ t ->
      inSubcube (diodeMask t) (diodePat t b0) (singleCellSeed t) = false) := by
  have hseed_bit : forall (k : Nat) (idx : Fin (2 * k + 1)), wordBitFin (singleCellSeed k) idx = decide (idx.val = k) := by
    intro k idx
    have hw := wordBitFin_two_pow (2 * k + 1) k (by omega) idx
    have hfin_eq : (⟨2 ^ (2 * k + 1 - 1 - k), Nat.pow_lt_pow_right (by omega) (by omega)⟩ : Fin (2 ^ (2 * k + 1))) = singleCellSeed k :=
      Fin.ext (by dsimp only [singleCellSeed]; rw [show 2 * k + 1 - 1 - k = k by omega])
    rwa [hfin_eq] at hw
  refine ⟨fun t => ?_, fun t b0 ht3 => ?_⟩
  · symm; dsimp only [center]
    rw [coneApex_matches_cell t 0 (-(t : Int)) (singleCellSeed t) (fun j => by
      rw [hseed_bit t j]
      by_cases hjt : j.val = t
      · rw [decide_eq_true hjt, hjt, show -(t : Int) + (t : Int) = 0 by omega]; rfl
      · rw [decide_eq_false hjt]
        have hne : (-(t : Int) + (j.val : Int)) ≠ 0 := by omega
        change false = decide ((-(t : Int) + (j.val : Int)) = 0)
        exact (decide_eq_false hne).symm)]
    rw [Nat.zero_add, show -(t : Int) + (t : Int) = 0 by omega]
  · refine Classical.byContradiction fun hne => ?_
    have hin : inSubcube (diodeMask t) (diodePat t b0) (singleCellSeed t) = true := by
      cases h : inSubcube (diodeMask t) (diodePat t b0) (singleCellSeed t) <;> simp_all
    let idx : Fin (2 * t + 1) := ⟨t - 2, by omega⟩
    have hm_idx : diodeMask t idx = true := decide_eq_true (by dsimp only [idx]; omega)
    have heq := (inSubcube_iff (diodeMask t) (diodePat t b0) (singleCellSeed t)).mp hin idx hm_idx
    have hlhs : wordBitFin (singleCellSeed t) idx = false := by
      rw [hseed_bit t idx]; exact decide_eq_false (by dsimp only [idx]; omega)
    have hrhs : diodePat t b0 idx = true := by
      dsimp only [diodePat, idx]
      rw [ite_eq_right (by omega)]; exact decide_eq_true (by omega)
    rw [hlhs, hrhs] at heq; nomatch heq

end Ruliology.CellularAutomata.Rule30ConeCertificates
