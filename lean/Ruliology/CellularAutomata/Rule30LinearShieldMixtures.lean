module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30BlackRuns
public import Ruliology.CellularAutomata.Rule30BlackRunBlocks
public import Ruliology.CellularAutomata.Rule30BorderCertificates

/-!
# Heterogeneous linear-gap shield mixtures in Rule 30

Establishes purely linear-gap (`~ 4.5 L + 50`) eastern light-cone sealing, spatial period transfer
(`m -> m + 1` on any column `m : Int`), and unconditional center period exclusion for arbitrary
multi-segment mixtures freely combining all-black shields (`1^r`) and Hamming-weight-2 ignition-white
shields (`0110000 ++ 0^s`) across unrestricted Boolean blocks `u_q` of arbitrary lengths:

1. Single arbitrary-block linear black-shield transfer and center exclusion (`linear_black_shield_arbitrary_block_transfer_and_exclusion`).
2. Single arbitrary-block linear Hamming-weight-2 ignition-white transfer and center exclusion (`linear_ignition_white_arbitrary_block_transfer_and_exclusion`).
3. Universal multi-segment heterogeneous period transfer `m -> m + 1` (`heterogeneous_linear_shield_mixture_transfers_period_east`).
4. Unconditional multi-segment heterogeneous center period exclusion (`no_heterogeneous_linear_shield_mixture_center`).
5. Uniform bounded-block (`u.length <= N`) linear-gap mixture exclusion without exponential warmup (`uniform_bounded_block_linear_mixture_exclusion`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LinearShieldMixtures
set_option autoImplicit false
set_option maxRecDepth 200000

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30BlackRuns (rowAt length_rowAt stepRow stepRow_rowAt black_shield)
open Ruliology.CellularAutomata.Rule30BlackRunBlocks (traceCol1 wbPattern length_wbPattern rowAt_wb)
open Ruliology.CellularAutomata.Rule30BorderCertificates (ignitionShieldWord two_black_ignition_infinite_shield)

/-! ### 1. Length-7 Ignition Entry (`0110000`) & General Column Helpers -/

def ign7 : List Bool := [false, true, true, false, false, false, false]

private theorem black_stays_colL (m : Int) (b n : Nat)
    (hc : forall i : Nat, i < n -> cell (b + i) m = false) (h1 : cell b (m + 1) = true) :
    forall i : Nat, i ≤ n -> cell (b + i) (m + 1) = true
  | 0, _ => by rw [Nat.add_zero]; exact h1
  | i + 1, hi => by
    have ih := black_stays_colL m b n hc h1 i (by omega)
    rw [show b + (i + 1) = (b + i) + 1 by omega]
    show rule (cell (b + i) (m + 1 - 1)) (cell (b + i) (m + 1)) (cell (b + i) (m + 1 + 1)) = true
    rw [show m + 1 - 1 = m by omega, hc i (by omega), ih]; rfl

private theorem getD_append_leftL {xs ys : List Bool} {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i false = xs.getD i false := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons _ rest ih =>
    cases i with
    | zero => rfl
    | succ i' => rw [List.length_cons] at hi; exact ih (by omega)

private theorem getD_append_rightL {xs ys : List Bool} {i : Nat} (hi : xs.length ≤ i) :
    (xs ++ ys).getD i false = ys.getD (i - xs.length) false := by
  induction xs generalizing i with
  | nil => rw [List.nil_append, List.length_nil, Nat.sub_zero]
  | cons a rest ih =>
    cases i with
    | zero => rw [List.length_cons] at hi; omega
    | succ i' =>
      rw [List.length_cons] at hi ⊢
      have hd : ((a :: rest) ++ ys).getD (i' + 1) false = (rest ++ ys).getD i' false := rfl
      rw [hd, ih (by omega), show (i' + 1) - (rest.length + 1) = i' - rest.length by omega]

private theorem getD_repL (b : Bool) : forall (k i : Nat), i < k -> (List.replicate k b).getD i false = b
  | 0, _, h => nomatch h
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, h => getD_repL b k i (by omega)

private theorem rowAt_takeL (t : Nat) : forall (k n : Nat) (p : Int), k ≤ n -> (rowAt t p n).take k = rowAt t p k
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => by omega
  | k + 1, n + 1, p, h => by dsimp only [rowAt, List.take]; rw [rowAt_takeL t k n (p + 1) (by omega)]

def colTraceAtL (m : Int) (e : Nat) : Nat -> List Bool
  | 0 => [cell e (m + 1)]
  | n + 1 => cell e (m + 1) :: colTraceAtL m (e + 1) n

private theorem colTraceAtL_getD (m : Int) : forall (n e s : Nat),
    s ≤ n -> (colTraceAtL m e n).getD s false = cell (e + s) (m + 1)
  | 0, e, s, h => by rw [show s = 0 by omega, Nat.add_zero]; rfl
  | _ + 1, e, 0, _ => by rw [Nat.add_zero]; rfl
  | n + 1, e, s + 1, h => by
    have hd : (cell e (m + 1) :: colTraceAtL m (e + 1) n).getD (s + 1) false = (colTraceAtL m (e + 1) n).getD s false := rfl
    dsimp only [colTraceAtL]; rw [hd, colTraceAtL_getD m n (e + 1) s (by omega), show e + 1 + s = e + (s + 1) by omega]

private theorem traceCol1_rowAt_colL (m : Int) : forall (ds : List Bool) (e : Nat),
    (forall i : Nat, i < ds.length -> cell (e + i) m = ds.getD i false) ->
    traceCol1 ds (rowAt e (m + 1) (ds.length + 1)) = colTraceAtL m e ds.length
  | [], _, _ => rfl
  | c :: cs, e, hdr => by
    dsimp only [traceCol1]; rw [List.length_cons]
    have hhd : (rowAt e (m + 1) (cs.length + 1 + 1)).headD false = cell e (m + 1) := rfl
    rw [hhd]
    have hc0 : cell e m = c := by simpa using hdr 0 (Nat.succ_pos _)
    have hsr : stepRow c (rowAt e (m + 1) (cs.length + 1 + 1)) = rowAt (e + 1) (m + 1) (cs.length + 1) := by
      have h := stepRow_rowAt e (cs.length + 1) (m + 1)
      rwa [show m + 1 - 1 = m by omega, hc0] at h
    have ih := traceCol1_rowAt_colL m cs (e + 1) (fun i hi => by
      have h := hdr (i + 1) (Nat.succ_lt_succ hi)
      rwa [show e + (i + 1) = e + 1 + i by omega] at h)
    rw [hsr, ih]; rfl

/-! ### 2. Heterogeneous `LinearShield` Primitives & Two-Segment Local East Determination -/

inductive LinearShield
  | black (r : Nat)
  | ignitionWhite (s : Nat)

def shieldWord : LinearShield -> List Bool
  | .black r => List.replicate r true
  | .ignitionWhite s => ign7 ++ List.replicate s false

def capLen : LinearShield -> Nat
  | .black _ => 9
  | .ignitionWhite _ => 7

def capWord : LinearShield -> List Bool
  | .black _ => List.replicate 9 true
  | .ignitionWhite _ => ign7

def shieldTailBit : LinearShield -> Bool
  | .black _ => false
  | .ignitionWhite _ => true

def segJ0 : LinearShield × List Bool -> Nat
  | (.black _, u) => (u.length + 11) / 2
  | (.ignitionWhite _, u) => (u.length + 10) / 2

def resetProfile : LinearShield -> Nat -> List Bool
  | .black _, j0 => wbPattern j0
  | .ignitionWhite _, j0 => true :: wbPattern j0

def ValidLinearSeg : LinearShield × List Bool -> Prop
  | (.black r, u) => 9 ≤ r ∧ 9 * ((u.length + 11) / 2) ≤ r
  | (.ignitionWhite s, u) => 9 * ((u.length + 10) / 2) ≤ s

def segWord (seg : LinearShield × List Bool) : List Bool :=
  shieldWord seg.1 ++ seg.2

def mixtureWord : List (LinearShield × List Bool) -> List Bool
  | [] => []
  | seg :: rest => segWord seg ++ mixtureWord rest

private theorem capWord_len_eq (sh : LinearShield) : (capWord sh).length = capLen sh := by
  cases sh <;> rfl

private theorem capLen_le_nine (sh : LinearShield) : capLen sh ≤ 9 := by
  cases sh <;> dsimp only [capLen] <;> omega

private theorem shieldWord_pos_and_cap {seg : LinearShield × List Bool} (hv : ValidLinearSeg seg) :
    7 ≤ (shieldWord seg.1).length ∧ capLen seg.1 ≤ (shieldWord seg.1).length ∧
    (forall i : Nat, i < capLen seg.1 -> (shieldWord seg.1).getD i false = (capWord seg.1).getD i false) := by
  rcases seg with ⟨sh, u⟩
  cases sh with
  | black r =>
    dsimp only [ValidLinearSeg, shieldWord, capLen, capWord] at hv ⊢
    rw [List.length_replicate]
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    rw [getD_repL true r i (by omega), getD_repL true 9 i hi]
  | ignitionWhite s =>
    dsimp only [ValidLinearSeg, shieldWord, capLen, capWord] at hv ⊢
    have h7 : ign7.length = 7 := rfl
    rw [List.length_append, h7, List.length_replicate]
    refine ⟨by omega, by omega, fun i hi => getD_append_leftL (by rw [h7]; exact hi)⟩

private theorem shield_tail_forces_col1 (m : Int) (e : Nat) {seg : LinearShield × List Bool}
    (hv : ValidLinearSeg seg)
    (hdr : forall i : Nat, i < (shieldWord seg.1).length -> cell (e + i) m = (shieldWord seg.1).getD i false)
    {loc : Nat} (hlo : capLen seg.1 ≤ loc) (hhi : loc < (shieldWord seg.1).length) :
    cell (e + loc) (m + 1) = shieldTailBit seg.1 := by
  rcases seg with ⟨sh, u⟩
  cases sh with
  | black r =>
    dsimp only [ValidLinearSeg, shieldWord, capLen, shieldTailBit] at hv hdr hlo hhi ⊢
    rw [List.length_replicate] at hdr hhi
    have hsh := (black_shield m 1 (e + loc - 9) (fun s hs => by
      have h := hdr (loc - 9 + s) (by omega)
      rw [getD_repL true r (loc - 9 + s) (by omega)] at h
      rwa [show e + (loc - 9 + s) = (e + loc - 9) + s by omega] at h) 1 (Nat.le_refl 1) (Nat.le_refl 1)).1
    rwa [show (e + loc - 9) + 9 * 1 = e + loc by omega, show m + 2 * ((1 : Nat) : Int) - 1 = m + 1 by omega] at hsh
  | ignitionWhite s =>
    dsimp only [ValidLinearSeg, shieldWord, capLen, shieldTailBit] at hv hdr hlo hhi ⊢
    have h7 : ign7.length = 7 := rfl
    rw [List.length_append, h7, List.length_replicate] at hdr hhi
    have hign : cell (e + 7) (m + 1) = true :=
      congrArg (fun xs => xs.headD false) (two_black_ignition_infinite_shield m e 0 (fun i hi => by
        have h := hdr i (by omega)
        have h0 : ignitionShieldWord 0 = ign7 := rfl
        rw [h0]; rwa [getD_append_leftL (by rw [h7]; exact hi)] at h))
    have hstays := black_stays_colL m (e + 7) s (fun i hi => by
      have h := hdr (7 + i) (by omega)
      rw [getD_append_rightL (by rw [h7]; omega), h7, show 7 + i - 7 = i by omega, getD_repL false s i hi] at h
      rwa [show e + (7 + i) = e + 7 + i by omega] at h) hign (loc - 7) (by omega)
    rwa [show e + 7 + (loc - 7) = e + loc by omega] at hstays

private theorem shield_end_reset_profile (m : Int) (e : Nat) {seg : LinearShield × List Bool}
    (hv : ValidLinearSeg seg)
    (hdr : forall i : Nat, i < (shieldWord seg.1).length -> cell (e + i) m = (shieldWord seg.1).getD i false) :
    seg.2.length + 10 ≤ (resetProfile seg.1 (segJ0 seg)).length ∧
    rowAt (e + (shieldWord seg.1).length) (m + 1) (resetProfile seg.1 (segJ0 seg)).length =
      resetProfile seg.1 (segJ0 seg) := by
  rcases seg with ⟨sh, u⟩
  cases sh with
  | black r =>
    dsimp only [ValidLinearSeg, shieldWord, resetProfile, segJ0] at hv hdr ⊢
    let j0 := (u.length + 11) / 2
    rw [List.length_replicate] at hdr ⊢
    rw [length_wbPattern]
    refine ⟨by omega, ?_⟩
    apply rowAt_wb; intro i hi1 hij
    have hsh := black_shield m j0 (e + r - 9 * j0) (fun s hs => by
      have h := hdr (r - 9 * j0 + s) (by dsimp only [j0] at hv ⊢; omega)
      rw [getD_repL true r _ (by dsimp only [j0] at hv ⊢; omega)] at h
      rwa [show e + (r - 9 * j0 + s) = (e + r - 9 * j0) + s by omega] at h) i hi1 hij
    rw [show (e + r - 9 * j0) + 9 * j0 = e + r by dsimp only [j0] at hv ⊢; omega] at hsh
    have e1 : m + 2 * (i : Int) - 1 = (m + 1) + 2 * (i : Int) - 2 := by omega
    have e2 : m + 2 * (i : Int) = (m + 1) + 2 * (i : Int) - 1 := by omega
    rw [← e1, ← e2]; exact hsh
  | ignitionWhite s =>
    dsimp only [ValidLinearSeg, shieldWord, resetProfile, segJ0] at hv hdr ⊢
    let j0 := (u.length + 10) / 2
    have h7 : ign7.length = 7 := rfl
    rw [List.length_append, h7, List.length_replicate] at hdr ⊢
    rw [List.length_cons, length_wbPattern]
    refine ⟨by omega, ?_⟩
    have hign : cell (e + 7) (m + 1) = true :=
      congrArg (fun xs => xs.headD false) (two_black_ignition_infinite_shield m e 0 (fun i hi => by
        have h := hdr i (by omega)
        have h0 : ignitionShieldWord 0 = ign7 := rfl
        rw [h0]; rwa [getD_append_leftL (by rw [h7]; exact hi)] at h))
    have hstays := black_stays_colL m (e + 7) s (fun i hi => by
      have h := hdr (7 + i) (by omega)
      rw [getD_append_rightL (by rw [h7]; omega), h7, show 7 + i - 7 = i by omega, getD_repL false s i hi] at h
      rwa [show e + (7 + i) = e + 7 + i by omega] at h) hign
    have hcol1 : cell (e + (7 + s)) (m + 1) = true := by
      have h := hstays s (Nat.le_refl s); rwa [show e + 7 + s = e + (7 + s) by omega] at h
    have hwb : rowAt (e + (7 + s)) (m + 2) (2 * j0) = wbPattern j0 := by
      apply rowAt_wb; intro i hi1 hij
      have hsh := black_shield (m + 1) j0 (e + 7 + s - 9 * j0) (fun s' hs' => by
        have h := hstays (s - 9 * j0 + s') (by dsimp only [j0] at hv ⊢; omega)
        rwa [show e + 7 + (s - 9 * j0 + s') = (e + 7 + s - 9 * j0) + s' by dsimp only [j0] at hv ⊢; omega] at h) i hi1 hij
      rw [show (e + 7 + s - 9 * j0) + 9 * j0 = e + (7 + s) by dsimp only [j0] at hv ⊢; omega] at hsh
      have e1 : (m + 1) + 2 * (i : Int) - 1 = (m + 2) + 2 * (i : Int) - 2 := by omega
      have e2 : (m + 1) + 2 * (i : Int) = (m + 2) + 2 * (i : Int) - 1 := by omega
      rw [← e1, ← e2]; exact hsh
    have hcons : rowAt (e + (7 + s)) (m + 1) (2 * j0 + 1) = cell (e + (7 + s)) (m + 1) :: rowAt (e + (7 + s)) (m + 1 + 1) (2 * j0) := rfl
    rw [hcons, hcol1, show m + 1 + 1 = m + 2 by omega, hwb]

def localEastVal (sp sc : LinearShield × List Bool) (loc : Nat) : Bool :=
  if loc < capLen sc.1 then
    let ds := sp.2 ++ capWord sc.1
    (traceCol1 ds ((resetProfile sp.1 (segJ0 sp)).take (ds.length + 1))).getD (sp.2.length + loc) false
  else if loc < (shieldWord sc.1).length then
    shieldTailBit sc.1
  else
    let d := loc - (shieldWord sc.1).length
    (traceCol1 sc.2 ((resetProfile sc.1 (segJ0 sc)).take (sc.2.length + 1))).getD d false

private theorem two_adj_segments_fix_col1 (m : Int) (E : Nat)
    {sp sc : LinearShield × List Bool} (hvp : ValidLinearSeg sp) (hvc : ValidLinearSeg sc)
    (hdr : forall i : Nat, i < (segWord sp ++ segWord sc).length ->
      cell (E + i) m = (segWord sp ++ segWord sc).getD i false)
    {loc : Nat} (hloc : loc < (segWord sc).length) :
    cell (E + (segWord sp).length + loc) (m + 1) = localEastVal sp sc loc := by
  have hsp_len : (segWord sp).length = (shieldWord sp.1).length + sp.2.length := by dsimp only [segWord]; rw [List.length_append]
  have hsc_len : (segWord sc).length = (shieldWord sc.1).length + sc.2.length := by dsimp only [segWord]; rw [List.length_append]
  have ⟨_, hcap_le_sc, hcap_get_sc⟩ := shieldWord_pos_and_cap hvc
  dsimp only [localEastVal]
  by_cases hc1 : loc < capLen sc.1
  · rw [ite_eq_left hc1]
    have hdr_shp : forall i : Nat, i < (shieldWord sp.1).length -> cell (E + i) m = (shieldWord sp.1).getD i false := by
      intro i hi
      have h := hdr i (by rw [List.length_append, hsp_len]; omega)
      rw [getD_append_leftL (by rw [hsp_len]; omega)] at h
      dsimp only [segWord] at h; rwa [getD_append_leftL hi] at h
    have ⟨hprof_ge, hprof_eq⟩ := shield_end_reset_profile m E hvp hdr_shp
    let ds := sp.2 ++ capWord sc.1
    have hds_len : ds.length = sp.2.length + capLen sc.1 := by dsimp only [ds]; rw [List.length_append, capWord_len_eq]
    have hcap9 := capLen_le_nine sc.1
    let e_u := E + (shieldWord sp.1).length
    have hdr_ds : forall i : Nat, i < ds.length -> cell (e_u + i) m = ds.getD i false := by
      intro i hi
      have h := hdr ((shieldWord sp.1).length + i) (by rw [List.length_append, hsp_len, hsc_len]; omega)
      rw [show E + ((shieldWord sp.1).length + i) = e_u + i by dsimp only [e_u]; omega] at h
      by_cases hiu : i < sp.2.length
      · rw [getD_append_leftL (by rw [hsp_len]; omega)] at h
        dsimp only [segWord] at h
        rw [getD_append_rightL (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
        rw [h]; dsimp only [ds]; exact (getD_append_leftL hiu).symm
      · rw [getD_append_rightL (by rw [hsp_len]; omega)] at h
        rw [hsp_len, show (shieldWord sp.1).length + i - ((shieldWord sp.1).length + sp.2.length) = i - sp.2.length by omega] at h
        dsimp only [segWord] at h
        rw [getD_append_leftL (by omega), hcap_get_sc (i - sp.2.length) (by omega)] at h
        rw [h]; dsimp only [ds]; exact (getD_append_rightL (by omega)).symm
    have hrow_ds : rowAt e_u (m + 1) (ds.length + 1) = (resetProfile sp.1 (segJ0 sp)).take (ds.length + 1) := by
      have htk := rowAt_takeL e_u (ds.length + 1) (resetProfile sp.1 (segJ0 sp)).length (m + 1) (by omega)
      dsimp only [e_u] at htk; rw [hprof_eq] at htk; exact htk.symm
    have htr := traceCol1_rowAt_colL m ds e_u hdr_ds
    rw [hrow_ds] at htr
    rw [htr, colTraceAtL_getD m ds.length e_u (sp.2.length + loc) (by omega)]
    exact congrArg (fun t => cell t (m + 1)) (by dsimp only [e_u]; omega)
  · rw [ite_eq_right hc1]
    let e_sc := E + (segWord sp).length
    have hdr_shc : forall i : Nat, i < (shieldWord sc.1).length -> cell (e_sc + i) m = (shieldWord sc.1).getD i false := by
      intro i hi
      have h := hdr ((segWord sp).length + i) (by rw [List.length_append, hsc_len]; omega)
      rw [show E + ((segWord sp).length + i) = e_sc + i by dsimp only [e_sc]; omega,
          getD_append_rightL (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
      dsimp only [segWord] at h; rwa [getD_append_leftL hi] at h
    by_cases hc2 : loc < (shieldWord sc.1).length
    · rw [ite_eq_left hc2]
      exact shield_tail_forces_col1 m e_sc hvc hdr_shc (by omega) hc2
    · rw [ite_eq_right hc2]
      have ⟨hprof_ge, hprof_eq⟩ := shield_end_reset_profile m e_sc hvc hdr_shc
      let e_uc := e_sc + (shieldWord sc.1).length
      let d := loc - (shieldWord sc.1).length
      have hd_lt : d < sc.2.length := by dsimp only [d]; omega
      have hdr_uc : forall i : Nat, i < sc.2.length -> cell (e_uc + i) m = sc.2.getD i false := by
        intro i hi
        have h := hdr ((segWord sp).length + ((shieldWord sc.1).length + i)) (by rw [List.length_append, hsc_len]; omega)
        rw [show E + ((segWord sp).length + ((shieldWord sc.1).length + i)) = e_uc + i by dsimp only [e_uc, e_sc]; omega,
            getD_append_rightL (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
        dsimp only [segWord] at h
        rwa [getD_append_rightL (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
      have hrow_uc : rowAt e_uc (m + 1) (sc.2.length + 1) = (resetProfile sc.1 (segJ0 sc)).take (sc.2.length + 1) := by
        have htk := rowAt_takeL e_uc (sc.2.length + 1) (resetProfile sc.1 (segJ0 sc)).length (m + 1) (by omega)
        dsimp only [e_uc] at htk; rw [hprof_eq] at htk; exact htk.symm
      have htr := traceCol1_rowAt_colL m sc.2 e_uc hdr_uc
      rw [hrow_uc] at htr
      rw [htr, colTraceAtL_getD m sc.2.length e_uc d (by omega)]
      exact congrArg (fun t => cell t (m + 1)) (by dsimp only [e_uc, e_sc, d]; omega)

/-! ### 3. Two-Copy `W ++ W` Structural Decomposition & Universal Multi-Segment Period Transfer -/

private theorem mixtureWord_append : forall (xs ys : List (LinearShield × List Bool)),
    mixtureWord (xs ++ ys) = mixtureWord xs ++ mixtureWord ys
  | [], _ => rfl
  | x :: xs, ys => by dsimp only [List.cons_append, mixtureWord]; rw [mixtureWord_append xs ys, List.append_assoc]

private theorem split_nonempty_last {α : Type} : forall (xs : List α), xs ≠ [] ->
    exists (init : List α) (last : α), xs = init ++ [last]
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨init, last, heq⟩ := split_nonempty_last (b :: rest) (by intro h; nomatch h)
    exact ⟨a :: init, last, by rw [List.cons_append, ← heq]⟩

private theorem decomp_with_prev (prev : LinearShield × List Bool)
    (hprev : ValidLinearSeg prev) :
    forall (xs : List (LinearShield × List Bool)),
      (forall s : LinearShield × List Bool, s ∈ xs -> ValidLinearSeg s) ->
      forall idx : Nat, idx < (mixtureWord xs).length ->
        exists (sp sc : LinearShield × List Bool) (base loc : Nat),
          ValidLinearSeg sp ∧ ValidLinearSeg sc ∧
          loc < (segWord sc).length ∧
          (segWord prev).length + idx = base + (segWord sp).length + loc ∧
          base + (segWord sp ++ segWord sc).length ≤ (segWord prev ++ mixtureWord xs).length ∧
          (forall i : Nat, i < (segWord sp ++ segWord sc).length ->
            (segWord prev ++ mixtureWord xs).getD (base + i) false = (segWord sp ++ segWord sc).getD i false)
  | [], _, idx, hlt => by dsimp only [mixtureWord] at hlt; nomatch hlt
  | cur :: rest, hxs, idx, hlt => by
    dsimp only [mixtureWord] at hlt ⊢
    rw [List.length_append] at hlt
    have hv_cur : ValidLinearSeg cur := hxs cur List.mem_cons_self
    have hv_rest : forall s, s ∈ rest -> ValidLinearSeg s := fun s hs => hxs s (List.mem_cons_of_mem _ hs)
    by_cases hcur : idx < (segWord cur).length
    · refine ⟨prev, cur, 0, idx, hprev, hv_cur, hcur, by omega, ?_, fun i hi => ?_⟩
      · rw [List.length_append, List.length_append, List.length_append]; omega
      · rw [Nat.zero_add, ← List.append_assoc]; exact getD_append_leftL hi
    · obtain ⟨sp, sc, base', loc, hvp, hvc, hloc, hpos, hle, hget⟩ :=
        decomp_with_prev cur hv_cur rest hv_rest (idx - (segWord cur).length) (by omega)
      refine ⟨sp, sc, (segWord prev).length + base', loc, hvp, hvc, hloc, by omega, ?_, fun i hi => ?_⟩
      · rw [List.length_append] at hle
        rw [List.length_append, List.length_append]; omega
      · rw [Nat.add_assoc, getD_append_rightL (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        exact hget i hi

private theorem mixtureWord_len_pos {segs : List (LinearShield × List Bool)}
    (hne : segs ≠ []) (hv : forall s, s ∈ segs -> ValidLinearSeg s) : 7 ≤ (mixtureWord segs).length := by
  cases segs with
  | nil => exact False.elim (hne rfl)
  | cons s0 rest =>
    dsimp only [mixtureWord, segWord]
    rw [List.length_append, List.length_append]
    have ⟨h7, _, _⟩ := shieldWord_pos_and_cap (hv s0 List.mem_cons_self)
    omega

private theorem periodic_mulL {f : Nat -> Bool} {T P : Nat} (hper : forall t : Nat, T ≤ t -> f (t + P) = f t) :
    forall (k t : Nat), T ≤ t -> f (t + k * P) = f t
  | 0, _, _ => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1, t, ht => by
    rw [show t + (k + 1) * P = (t + k * P) + P by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc],
        hper (t + k * P) (by omega), periodic_mulL hper k t ht]

/-- Universal heterogeneous linear-shield mixture period-transfer law
(`heterogeneous_linear_shield_mixture_transfers_period_east`): for every spatial column `m : Int`,
transient `T : Nat`, phase `t0 >= T`, and nonempty list `segs` of valid linear-shield segments
(`ValidLinearSeg`), if column `m` has period `P := (mixtureWord segs).length` from `T` onward and
matches `W := mixtureWord segs` starting at `t0`, then column `m + 1` has exact period `P` from
`t0 + P` onward (and in particular satisfies `EventuallyPeriodic (fun t => cell t (m + 1))`). -/
theorem heterogeneous_linear_shield_mixture_transfers_period_east
    (m : Int) (T t0 : Nat) (segs : List (LinearShield × List Bool))
    (hne : segs ≠ []) (hv : forall s, s ∈ segs -> ValidLinearSeg s) (ht0 : T ≤ t0)
    (hper : forall t : Nat, T ≤ t -> cell (t + (mixtureWord segs).length) m = cell t m)
    (hword : forall i : Nat, i < (mixtureWord segs).length -> cell (t0 + i) m = (mixtureWord segs).getD i false) :
    let P := (mixtureWord segs).length
    (forall t : Nat, t0 + P ≤ t -> cell (t + P) (m + 1) = cell t (m + 1)) ∧
    EventuallyPeriodic (fun t => cell t (m + 1)) := by
  dsimp only
  let W := mixtureWord segs
  let P := W.length
  have hP7 : 7 ≤ P := mixtureWord_len_pos hne hv
  have hP_pos : 0 < P := by omega
  have hperk := periodic_mulL (f := fun t => cell t m) hper
  have hW_pass : forall p idx : Nat, idx < P -> cell (t0 + p * P + idx) m = W.getD idx false := by
    intro p idx hidx
    have h := hperk p (t0 + idx) (by omega)
    rw [show (t0 + idx) + p * P = t0 + p * P + idx by omega] at h
    rw [h]; exact hword idx hidx
  have hW2 : forall p j : Nat, j < 2 * P -> cell (t0 + p * P + j) m = (W ++ W).getD j false := by
    intro p j hj
    by_cases hjP : j < P
    · rw [getD_append_leftL hjP]; exact hW_pass p j hjP
    · rw [getD_append_rightL (by omega)]
      have h := hW_pass (p + 1) (j - P) (by omega)
      rwa [show t0 + (p + 1) * P + (j - P) = t0 + p * P + j by rw [Nat.add_mul, Nat.one_mul]; omega] at h
  obtain ⟨initS, lastS, hsplit⟩ := split_nonempty_last segs hne
  have hv_last : ValidLinearSeg lastS := hv lastS (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self)
  have hW_init_last : W = mixtureWord initS ++ segWord lastS := by
    dsimp only [W]; rw [hsplit, mixtureWord_append]; dsimp only [mixtureWord]; rw [List.append_nil]
  have hW_len_split : (mixtureWord initS).length + (segWord lastS).length = P := by
    have hl := congrArg List.length hW_init_last; rw [List.length_append] at hl; exact hl.symm
  have hW2_eq : W ++ W = mixtureWord initS ++ (segWord lastS ++ W) := by
    rw [← List.append_assoc, ← hW_init_last]
  have hpass_inv : forall (p idx : Nat), idx < P ->
      cell ((t0 + P) + p * P + idx) (m + 1) = cell ((t0 + P) + idx) (m + 1) := by
    intro p idx hidx
    obtain ⟨sp, sc, base', loc, hvp, hvc, hloc, hpos, hle, hget⟩ :=
      decomp_with_prev lastS hv_last segs hv idx hidx
    let base := (mixtureWord initS).length + base'
    have hbase_le : base + (segWord sp ++ segWord sc).length ≤ 2 * P := by
      dsimp only [base, P, W] at hW_len_split ⊢
      rw [List.length_append, List.length_append] at hle
      rw [List.length_append]
      omega
    have hget_W2 : forall i : Nat, i < (segWord sp ++ segWord sc).length ->
        (W ++ W).getD (base + i) false = (segWord sp ++ segWord sc).getD i false := by
      intro i hi
      rw [hW2_eq]; dsimp only [base]
      rw [Nat.add_assoc, getD_append_rightL (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hget i hi
    have heval : forall q : Nat, cell ((t0 + P) + q * P + idx) (m + 1) = localEastVal sp sc loc := by
      intro q
      have hdr_q : forall i : Nat, i < (segWord sp ++ segWord sc).length ->
          cell ((t0 + q * P + base) + i) m = (segWord sp ++ segWord sc).getD i false := by
        intro i hi
        rw [show (t0 + q * P + base) + i = t0 + q * P + (base + i) by omega,
            hW2 q (base + i) (by omega), hget_W2 i hi]
      have hfix := two_adj_segments_fix_col1 m (t0 + q * P + base) hvp hvc hdr_q hloc
      have htime : (t0 + q * P + base) + (segWord sp).length + loc = (t0 + P) + q * P + idx := by
        dsimp only [base]; omega
      rwa [htime] at hfix
    have h0 := heval 0; rw [Nat.zero_mul, Nat.add_zero] at h0
    rw [heval p, h0]
  have hexact : forall t : Nat, t0 + P ≤ t -> cell (t + P) (m + 1) = cell t (m + 1) := by
    intro t ht
    have hdiv := Nat.div_add_mod (t - (t0 + P)) P; rw [Nat.mul_comm P ((t - (t0 + P)) / P)] at hdiv
    have hmod := Nat.mod_lt (t - (t0 + P)) hP_pos
    let q := (t - (t0 + P)) / P
    let rm := (t - (t0 + P)) % P
    have ht1 : t = (t0 + P) + q * P + rm := by dsimp only [q, rm]; omega
    have ht2 : t + P = (t0 + P) + (q + 1) * P + rm := by rw [Nat.add_mul, Nat.one_mul]; dsimp only [q, rm]; omega
    rw [ht2, hpass_inv (q + 1) rm hmod, ht1, hpass_inv q rm hmod]
  exact ⟨hexact, ⟨t0 + P, P, hP_pos, hexact⟩⟩

/-! ### 4 & 5. Center Exclusions: Multi-Segment Mixtures, Single Arbitrary Blocks, & Uniform Bounded-Block Corollary -/

/-- Unconditional center exclusion for heterogeneous linear-shield mixtures
(`no_heterogeneous_linear_shield_mixture_center`): for every nonempty list `segs` of valid
linear-shield segments, transient `T : Nat`, and phase `t0 >= T`, if `center` matches
`mixtureWord segs` starting at `t0`, then `center` cannot have period `(mixtureWord segs).length`
from `T` onward. -/
theorem no_heterogeneous_linear_shield_mixture_center
    (T t0 : Nat) (segs : List (LinearShield × List Bool))
    (hne : segs ≠ []) (hv : forall s, s ∈ segs -> ValidLinearSeg s) (ht0 : T ≤ t0)
    (hword : forall i : Nat, i < (mixtureWord segs).length -> center (t0 + i) = (mixtureWord segs).getD i false) :
    ¬ (forall t : Nat, T ≤ t -> center (t + (mixtureWord segs).length) = center t) := by
  intro hper
  have hP7 : 7 ≤ (mixtureWord segs).length := mixtureWord_len_pos hne hv
  have ⟨_, heast⟩ := heterogeneous_linear_shield_mixture_transfers_period_east 0 T t0 segs hne hv ht0 hper hword
  exact not_adjacent 0 ⟨T, (mixtureWord segs).length, by omega, hper⟩ heast

/-- Single arbitrary-block linear black-shield period transfer and center exclusion
(`linear_black_shield_arbitrary_block_transfer_and_exclusion`): for every unrestricted Boolean
block `u : List Bool` of arbitrary length and every black run `r >= max 9 (9 * ((u.length + 11) / 2))`,
repeating `replicate r true ++ u` on column `m : Int` transfers period `r + u.length` to column
`m + 1` from `t0 + (r + u.length)` onward, and is unconditionally excluded on `center`. -/
theorem linear_black_shield_arbitrary_block_transfer_and_exclusion
    (u : List Bool) (r : Nat) (hr9 : 9 ≤ r) (hr : 9 * ((u.length + 11) / 2) ≤ r) :
    (forall (m : Int) (T t0 : Nat), T ≤ t0 ->
      (forall t : Nat, T ≤ t -> cell (t + (r + u.length)) m = cell t m) ->
      (forall i : Nat, i < r + u.length -> cell (t0 + i) m = (List.replicate r true ++ u).getD i false) ->
      EventuallyPeriodic (fun t => cell t (m + 1))) ∧
    (forall (T t0 : Nat), T ≤ t0 ->
      (forall i : Nat, i < r + u.length -> center (t0 + i) = (List.replicate r true ++ u).getD i false) ->
      ¬ (forall t : Nat, T ≤ t -> center (t + (r + u.length)) = center t)) := by
  let segs : List (LinearShield × List Bool) := [(.black r, u)]
  have hne : segs ≠ [] := by intro h; nomatch h
  have hv : forall s, s ∈ segs -> ValidLinearSeg s := by
    intro s hs; dsimp only [segs] at hs; cases hs with
    | head => exact ⟨hr9, hr⟩
    | tail _ ht => nomatch ht
  have hmw : mixtureWord segs = List.replicate r true ++ u := by
    dsimp only [segs, mixtureWord, segWord, shieldWord]; rw [List.append_nil]
  have hlen : (mixtureWord segs).length = r + u.length := by
    rw [hmw, List.length_append, List.length_replicate]
  refine ⟨fun m T t0 ht0 hper hword => ?_, fun T t0 ht0 hword => ?_⟩
  · exact (heterogeneous_linear_shield_mixture_transfers_period_east m T t0 segs hne hv ht0
      (by rwa [hlen]) (by rwa [hlen, hmw])).2
  · intro hper
    exact no_heterogeneous_linear_shield_mixture_center T t0 segs hne hv ht0
      (by rwa [hlen, hmw]) (by rwa [hlen])

/-- Single arbitrary-block linear Hamming-weight-2 ignition-white period transfer and center
exclusion (`linear_ignition_white_arbitrary_block_transfer_and_exclusion`): for every unrestricted
Boolean block `u : List Bool` of arbitrary length and every white tail `s >= 9 * ((u.length + 10) / 2)`,
repeating `(ign7 ++ replicate s false) ++ u` (with only 2 black cells in the shield) on column
`m : Int` transfers periodicity to column `m + 1`, and is unconditionally excluded on `center`. -/
theorem linear_ignition_white_arbitrary_block_transfer_and_exclusion
    (u : List Bool) (s : Nat) (hs : 9 * ((u.length + 10) / 2) ≤ s) :
    (forall (m : Int) (T t0 : Nat), T ≤ t0 ->
      (forall t : Nat, T ≤ t -> cell (t + (7 + s + u.length)) m = cell t m) ->
      (forall i : Nat, i < 7 + s + u.length -> cell (t0 + i) m = ((ign7 ++ List.replicate s false) ++ u).getD i false) ->
      EventuallyPeriodic (fun t => cell t (m + 1))) ∧
    (forall (T t0 : Nat), T ≤ t0 ->
      (forall i : Nat, i < 7 + s + u.length -> center (t0 + i) = ((ign7 ++ List.replicate s false) ++ u).getD i false) ->
      ¬ (forall t : Nat, T ≤ t -> center (t + (7 + s + u.length)) = center t)) := by
  let segs : List (LinearShield × List Bool) := [(.ignitionWhite s, u)]
  have hne : segs ≠ [] := by intro h; nomatch h
  have hv : forall x, x ∈ segs -> ValidLinearSeg x := by
    intro x hx; dsimp only [segs] at hx; cases hx with
    | head => exact hs
    | tail _ ht => nomatch ht
  have hmw : mixtureWord segs = (ign7 ++ List.replicate s false) ++ u := by
    dsimp only [segs, mixtureWord, segWord, shieldWord]; rw [List.append_nil]
  have h7 : ign7.length = 7 := rfl
  have hlen : (mixtureWord segs).length = 7 + s + u.length := by
    rw [hmw, List.length_append, List.length_append, h7, List.length_replicate]
  refine ⟨fun m T t0 ht0 hper hword => ?_, fun T t0 ht0 hword => ?_⟩
  · exact (heterogeneous_linear_shield_mixture_transfers_period_east m T t0 segs hne hv ht0
      (by rwa [hlen]) (by rwa [hlen, hmw])).2
  · intro hper
    exact no_heterogeneous_linear_shield_mixture_center T t0 segs hne hv ht0
      (by rwa [hlen, hmw]) (by rwa [hlen])

def shieldGapParam : LinearShield -> Nat
  | .black r => r
  | .ignitionWhite s => s

/-- Uniform bounded-block linear-gap mixture exclusion (`uniform_bounded_block_linear_mixture_exclusion`):
for any block-length cap `N : Nat` and any nonempty list `segs` of `(sh, u)` where `u.length <= N`
and `shieldGapParam sh >= 9 * ((N + 11) / 2)` (linear in `N`, with no exponential warmup),
`center` cannot repeat `mixtureWord segs` from any transient `T : Nat` onward. -/
theorem uniform_bounded_block_linear_mixture_exclusion
    (N T t0 : Nat) (segs : List (LinearShield × List Bool))
    (hne : segs ≠ [])
    (hbd : forall seg, seg ∈ segs -> seg.2.length ≤ N ∧ 9 * ((N + 11) / 2) ≤ shieldGapParam seg.1)
    (ht0 : T ≤ t0)
    (hword : forall i : Nat, i < (mixtureWord segs).length -> center (t0 + i) = (mixtureWord segs).getD i false) :
    ¬ (forall t : Nat, T ≤ t -> center (t + (mixtureWord segs).length) = center t) := by
  refine no_heterogeneous_linear_shield_mixture_center T t0 segs hne (fun seg hmem => ?_) ht0 hword
  obtain ⟨hlen_le, hgap_ge⟩ := hbd seg hmem
  rcases seg with ⟨sh, u⟩
  cases sh with
  | black r =>
    dsimp only [shieldGapParam] at hgap_ge; dsimp only [ValidLinearSeg] at hlen_le ⊢
    exact ⟨by omega, by omega⟩
  | ignitionWhite s =>
    dsimp only [shieldGapParam] at hgap_ge; dsimp only [ValidLinearSeg] at hlen_le ⊢
    omega

end Ruliology.CellularAutomata.Rule30LinearShieldMixtures
