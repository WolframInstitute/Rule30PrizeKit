module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30BlackRuns
public import Ruliology.CellularAutomata.Rule30BlackRunBlocks

/-!
# Two-stage preimage pruning, white-run block certificates, and unconditional bounded-span period exclusion

Establishes the white-run counterpart to `Rule30BlackRunBlocks` and unconditionally excludes all
eventual center periods consisting of a white run `0^r` (`r >= 56`) and an active window of width `L <= 6`:

1. White-center column-1 black shield (`white_center_col1_black_shield`): column `1` black plus
   `9 * j` white center steps forces `rowAt (b + 9 * j) 1 (2 * j + 1) = true :: wbPattern j`.
2. Two-stage backward preimage pruning (`twoStageEmpty_excludes_all_zero_window`) excluding
   all-white eastern prefixes `List.replicate outLen false` after `0^{k_pre} ++ u`.
3. Universal white-run block exclusion (`no_white_run_block`) for any certified `WhiteBlockSpec`
   across every transient `T : Nat` and `r >= sp.rMin`.
4. Universally quantified white-run block exclusion (`no_white_run_all_32_blocks_up_to_six`):
   for every block `u : List Bool` with `1 <= u.length <= 6`, `u.getD 0 false = true`, and
   `u.getD (u.length - 1) false = true`, every transient `T : Nat`, `r >= 56`, and `t0 >= T`,
   `center` cannot have eventual period `r + u.length` starting with `0^r ++ u` at `t0`.
5. Cyclic-shift reduction (`no_periodic_center_with_active_span_le_six`): for every transient `T`,
   `r >= 56`, `L <= 6`, and `t0 >= T` with `center (t0 + i) = false` (`i < r`), `center` cannot
   have period `r + L` from `T` onward.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WhiteRunBlocks
set_option autoImplicit false
set_option maxRecDepth 200000

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30BlackRuns (rowAt length_rowAt stepRow stepRow_rowAt black_shield black_stays first_black front_moves periodic_blocks)
open Ruliology.CellularAutomata.Rule30BlackRunBlocks (traceCol1 colTrace colTrace_getD traceCol1_rowAt wbPattern length_wbPattern rowAt_split rowAt_wb)

/-! ### 1. White-Center Column-1 Black Shield -/

private theorem ite_true_wrb {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) : (if P then a else b) = a := by
  split
  · rfl
  · next hn => exact absurd h hn

private theorem ite_false_wrb {α : Type} {P : Prop} [Decidable P] (hn : ¬ P) (a b : α) : (if P then a else b) = b := by
  split
  · next h => exact absurd h hn
  · rfl

/-- White-center column-1 black shield: whenever column `1` is black at time `b` and the center
column `0` stays white for `9 * j` steps (`b .. b + 9 * j - 1`), column `1` remains black and
forces columns `1 .. 2 * j + 1` at time `b + 9 * j` to equal `true :: wbPattern j`. -/
theorem white_center_col1_black_shield (b j : Nat)
    (hc : forall i : Nat, i < 9 * j -> center (b + i) = false) (h1 : cell b 1 = true) :
    rowAt (b + 9 * j) 1 (2 * j + 1) = true :: wbPattern j := by
  have hstays : forall i : Nat, i ≤ 9 * j -> cell (b + i) 1 = true :=
    black_stays b (9 * j) hc h1
  have hcol1_end : cell (b + 9 * j) 1 = true := hstays (9 * j) (Nat.le_refl _)
  have hsh : forall i : Nat, 1 ≤ i -> i ≤ j ->
      cell (b + 9 * j) (2 + 2 * (i : Int) - 2) = false ∧ cell (b + 9 * j) (2 + 2 * (i : Int) - 1) = true := by
    intro i hi1 hij
    have h := black_shield 1 j b (fun s hs => hstays s (by omega)) i hi1 hij
    have e1 : (1 : Int) + 2 * (i : Int) - 1 = 2 + 2 * (i : Int) - 2 := by omega
    have e2 : (1 : Int) + 2 * (i : Int) = 2 + 2 * (i : Int) - 1 := by omega
    rw [← e1, ← e2]; exact h
  have hwb := rowAt_wb (b + 9 * j) 2 j hsh
  have hcons : rowAt (b + 9 * j) 1 (2 * j + 1) = cell (b + 9 * j) 1 :: rowAt (b + 9 * j) 2 (2 * j) := rfl
  rw [hcons, hcol1_end, hwb]

/-! ### 2. Two-Stage Backward Preimage Pruning & All-Zero Window Exclusion -/

def runDrv : List Bool -> List Bool -> List Bool
  | [], row => row
  | c :: cs, row => runDrv cs (stepRow c row)

def concatMapRows {α β : Type} (f : α -> List β) : List α -> List β
  | [] => []
  | x :: xs => f x ++ concatMapRows f xs

private theorem mem_concatMapRows {α β : Type} {f : α -> List β} {y : β} :
    forall {xs : List α}, (exists x : α, x ∈ xs ∧ y ∈ f x) -> y ∈ concatMapRows f xs
  | [], ⟨_, hx, _⟩ => nomatch hx
  | x :: xs, ⟨w, hw, hy⟩ => by
    dsimp only [concatMapRows]
    cases hw with
    | head => exact List.mem_append_left _ hy
    | tail _ hwt => exact List.mem_append_right _ (mem_concatMapRows ⟨w, hwt, hy⟩)

def preFirst (l_prev a_cur : Bool) : List Bool -> List (List Bool)
  | [] => [[]]
  | t0 :: rem =>
    let want := xor l_prev t0
    if a_cur then
      if want then
        (preFirst true false rem).map (false :: ·) ++ (preFirst true true rem).map (true :: ·)
      else []
    else
      (preFirst false want rem).map (want :: ·)

def preStep (c_left : Bool) (target : List Bool) : List (List Bool) :=
  (preFirst c_left false target).map (false :: ·) ++ (preFirst c_left true target).map (true :: ·)

def prePull : List Bool -> List (List Bool) -> List (List Bool)
  | [], targets => targets
  | c :: cs, targets => concatMapRows (preStep c) (prePull cs targets)

def dedupRows : List (List Bool) -> List (List Bool)
  | [] => []
  | x :: xs =>
    let rest := dedupRows xs
    if decide (x ∈ rest) then rest else x :: rest

def twoStageEmpty (u : List Bool) (k_pre outLen midW : Nat) : Bool :=
  let stage1 := prePull u [List.replicate outLen false]
  if k_pre == 0 then
    stage1.isEmpty
  else
    let stageMid := dedupRows (stage1.map (fun r => r.take midW))
    (prePull (List.replicate k_pre false) stageMid).isEmpty

private theorem mem_dedupRows {x : List Bool} : forall {ys : List (List Bool)}, x ∈ ys -> x ∈ dedupRows ys
  | [], hx => nomatch hx
  | y :: ys, hx => by
    dsimp only [dedupRows]
    cases hx with
    | head =>
      by_cases hm : x ∈ dedupRows ys
      · rw [decide_eq_true hm]; exact hm
      · rw [decide_eq_false hm]; exact List.mem_cons_self
    | tail _ hxt =>
      have ih := mem_dedupRows hxt
      by_cases hm : y ∈ dedupRows ys
      · rw [decide_eq_true hm]; exact ih
      · rw [decide_eq_false hm]; exact List.mem_cons_of_mem _ ih

private theorem length_stepRow (l : Bool) : forall (row : List Bool), 1 ≤ row.length -> (stepRow l row).length + 1 = row.length
  | [], h => nomatch h
  | [_], _ => rfl
  | a :: b :: rest, _ => by
    dsimp only [stepRow, List.length]
    have ih := length_stepRow a (b :: rest) (Nat.succ_pos _)
    dsimp only [List.length] at ih; omega

private theorem mem_preFirst : forall (target : List Bool) (l_prev a_cur : Bool) (rest : List Bool),
    rest.length = target.length -> stepRow l_prev (a_cur :: rest) = target -> rest ∈ preFirst l_prev a_cur target
  | [], _, _, [], _, _ => List.mem_cons_self
  | [], _, _, _ :: _, hlen, _ => by dsimp only [List.length] at hlen; omega
  | _ :: _, _, _, [], hlen, _ => by dsimp only [List.length] at hlen; omega
  | t0 :: rem, l_prev, a_cur, b :: rest', hlen, hstep => by
    dsimp only [stepRow] at hstep
    injection hstep with hhead htail
    dsimp only [List.length] at hlen
    have ih := mem_preFirst rem a_cur b rest' (by omega) htail
    dsimp only [preFirst]
    revert hhead ih
    cases l_prev <;> cases a_cur <;> cases b <;> cases t0 <;> intro hhead ih
    all_goals (dsimp only [rule, xor, Bool.or] at hhead; try contradiction)
    all_goals (dsimp only [xor]; try exact List.mem_map.mpr ⟨rest', ih, rfl⟩)
    all_goals (try exact List.mem_append_left _ (List.mem_map.mpr ⟨rest', ih, rfl⟩))
    all_goals (try exact List.mem_append_right _ (List.mem_map.mpr ⟨rest', ih, rfl⟩))

private theorem mem_preStep (c_left : Bool) (target row : List Bool)
    (hlen : row.length = target.length + 1) (hstep : stepRow c_left row = target) :
    row ∈ preStep c_left target := by
  cases row with
  | nil => dsimp only [List.length] at hlen; omega
  | cons a0 rest =>
    dsimp only [List.length] at hlen
    have hm := mem_preFirst target c_left a0 rest (by omega) hstep
    dsimp only [preStep]
    cases a0 with
    | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨rest, hm, rfl⟩)
    | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨rest, hm, rfl⟩)

private theorem mem_prePull : forall (ds : List Bool) (targets : List (List Bool)) (row : List Bool),
    ds.length + 1 ≤ row.length -> runDrv ds row ∈ targets -> row ∈ prePull ds targets
  | [], _, row, _, hmem => hmem
  | c :: cs, targets, row, hlen, hmem => by
    dsimp only [runDrv] at hmem
    dsimp only [List.length] at hlen
    have hsr_len := length_stepRow c row (by omega)
    have ih := mem_prePull cs targets (stepRow c row) (by omega) hmem
    exact mem_concatMapRows ⟨stepRow c row, ih, mem_preStep c (stepRow c row) row (by omega) rfl⟩

private theorem runDrv_rowAt : forall (ds : List Bool) (e n : Nat) (p : Int),
    (forall i : Nat, i < ds.length -> cell (e + i) (p - 1) = ds.getD i false) ->
    runDrv ds (rowAt e p (n + ds.length)) = rowAt (e + ds.length) p n
  | [], e, n, p, _ => by rw [List.length_nil, Nat.add_zero, Nat.add_zero]; rfl
  | c :: cs, e, n, p, hdr => by
    dsimp only [runDrv, List.length]
    have hc0 : cell e (p - 1) = c := by simpa using hdr 0 (Nat.succ_pos _)
    have h1 : n + (cs.length + 1) = (n + cs.length) + 1 := by omega
    rw [h1, ← hc0, stepRow_rowAt e (n + cs.length) p]
    have ih := runDrv_rowAt cs (e + 1) n p (fun i hi => by
      have h := hdr (i + 1) (Nat.succ_lt_succ hi)
      rwa [show e + (i + 1) = e + 1 + i by omega] at h)
    rwa [show e + 1 + cs.length = e + (cs.length + 1) by omega] at ih

private theorem rowAt_take (t : Nat) : forall (m n : Nat) (p : Int),
    m ≤ n -> (rowAt t p n).take m = rowAt t p m
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => by omega
  | m + 1, n + 1, p, h => by
    dsimp only [rowAt, List.take]
    rw [rowAt_take t m n (p + 1) (by omega)]

private theorem getD_replicate_false : forall (k i : Nat), i < k -> (List.replicate k false).getD i false = false
  | 0, _, h => nomatch h
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, h => getD_replicate_false k i (by omega)

private theorem not_mem_of_isEmpty {α : Type} {xs : List α} {x : α} (he : xs.isEmpty = true) (hm : x ∈ xs) : False := by
  cases xs with
  | nil => nomatch hm
  | cons _ _ => nomatch he

/-- Soundness of two-stage backward preimage pruning: if `twoStageEmpty u k_pre outLen midW = true`
with `1 <= outLen` and `k_pre = 0 ∨ (1 <= midW ∧ midW <= outLen + u.length)`, then after `k_pre`
white center steps followed by driver `u` starting at time `e`, columns `1 .. outLen` at
`e + k_pre + u.length` cannot all be white (`rowAt (e + k_pre + u.length) 1 outLen != List.replicate outLen false`). -/
theorem twoStageEmpty_excludes_all_zero_window (u : List Bool) (k_pre outLen midW e : Nat)
    (hout : 1 ≤ outLen) (hmid : k_pre = 0 ∨ (1 ≤ midW ∧ midW ≤ outLen + u.length))
    (hemp : twoStageEmpty u k_pre outLen midW = true)
    (hpre : forall i : Nat, i < k_pre -> center (e + i) = false)
    (hu : forall i : Nat, i < u.length -> center (e + k_pre + i) = u.getD i false) :
    rowAt (e + k_pre + u.length) 1 outLen ≠ List.replicate outLen false := by
  intro hall0
  let r_mid := rowAt (e + k_pre) 1 (outLen + u.length)
  have hrun_u : runDrv u r_mid = List.replicate outLen false := by
    have hr := runDrv_rowAt u (e + k_pre) outLen 1 (fun i hi => by
      rw [show (1 : Int) - 1 = 0 by rfl]; exact hu i hi)
    rwa [hall0] at hr
  have hmem1 : r_mid ∈ prePull u [List.replicate outLen false] :=
    mem_prePull u [List.replicate outLen false] r_mid (by dsimp only [r_mid]; rw [length_rowAt]; omega)
      (by rw [hrun_u]; exact List.mem_cons_self)
  dsimp only [twoStageEmpty] at hemp
  by_cases hk0 : k_pre = 0
  · subst hk0; exact not_mem_of_isEmpty hemp hmem1
  · have hbeq : (k_pre == 0) = false := by cases k_pre with | zero => exact absurd rfl hk0 | succ _ => rfl
    rw [hbeq] at hemp
    have ⟨hm1, hmw⟩ : 1 ≤ midW ∧ midW ≤ outLen + u.length := hmid.resolve_left hk0
    let stage1 := prePull u [List.replicate outLen false]
    let stageMid := dedupRows (stage1.map (fun r => r.take midW))
    have hmem_mid : rowAt (e + k_pre) 1 midW ∈ stageMid := by
      have htk : r_mid.take midW = rowAt (e + k_pre) 1 midW := rowAt_take (e + k_pre) midW (outLen + u.length) 1 hmw
      rw [← htk]; exact mem_dedupRows (List.mem_map.mpr ⟨r_mid, hmem1, rfl⟩)
    let r_start := rowAt e 1 (midW + k_pre)
    have hrun_pre : runDrv (List.replicate k_pre false) r_start = rowAt (e + k_pre) 1 midW := by
      have hr := runDrv_rowAt (List.replicate k_pre false) e midW 1 (fun i hi => by
        rw [List.length_replicate] at hi
        rw [show (1 : Int) - 1 = 0 by rfl, getD_replicate_false k_pre i hi]; exact hpre i hi)
      rwa [List.length_replicate] at hr
    have hmem2 : r_start ∈ prePull (List.replicate k_pre false) stageMid :=
      mem_prePull (List.replicate k_pre false) stageMid r_start
        (by dsimp only [r_start]; rw [length_rowAt, List.length_replicate]; omega)
        (by rw [hrun_pre]; exact hmem_mid)
    exact not_mem_of_isEmpty hemp hmem2

/-! ### 3. Universal White-Run Block Exclusion (`no_white_run_block`) -/

def allBoolLists : Nat -> List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBoolLists n).map (false :: ·) ++ (allBoolLists n).map (true :: ·)

private theorem mem_allBoolLists : forall {n : Nat} {xs : List Bool}, xs.length = n -> xs ∈ allBoolLists n
  | 0, [], _ => List.mem_cons_self
  | 0, _ :: _, h => by dsimp only [List.length] at h; omega
  | _ + 1, [], h => by dsimp only [List.length] at h; omega
  | n + 1, b :: xs, h => by
    dsimp only [List.length] at h
    have ih := mem_allBoolLists (by omega : xs.length = n)
    dsimp only [allBoolLists]
    cases b with
    | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨xs, ih, rfl⟩)
    | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨xs, ih, rfl⟩)

def firstTrueIdx : List Bool -> Option Nat
  | [] => none
  | true :: _ => some 0
  | false :: xs => match firstTrueIdx xs with
    | none => none
    | some k => some (k + 1)

private theorem firstTrueIdx_spec : forall (xs : List Bool) (k : Nat),
    firstTrueIdx xs = some k ->
    k < xs.length ∧ (forall i : Nat, i < k -> xs.getD i false = false) ∧ xs.getD k false = true
  | [], _, h => nomatch h
  | true :: xs, k, h => by
    dsimp only [firstTrueIdx] at h; injection h with hk; subst hk
    exact ⟨Nat.succ_pos _, fun _ hi => by omega, rfl⟩
  | false :: xs, k, h => by
    dsimp only [firstTrueIdx] at h
    cases hfx : firstTrueIdx xs with
    | none => rw [hfx] at h; nomatch h
    | some k' =>
      rw [hfx] at h; injection h with hk; subst hk
      obtain ⟨hlt, hprev, htrue⟩ := firstTrueIdx_spec xs k' hfx
      refine ⟨Nat.succ_lt_succ hlt, fun i hi => ?_, htrue⟩
      cases i with
      | zero => rfl
      | succ i' => exact hprev i' (by omega)

structure WhiteBlockSpec where
  u : List Bool
  k_pre : Nat
  outLen : Nat
  midW : Nat
  j0 : Nat
  rem : Nat
  ell_star : Nat

def WhiteBlockSpec.rMin (sp : WhiteBlockSpec) : Nat :=
  max sp.k_pre (max (sp.outLen - 1) sp.ell_star + 9 * sp.j0)

def whiteDetCheck (u : List Bool) (j0 rem ell_star : Nat) : Bool :=
  let pfx := true :: wbPattern j0
  let refTrace := traceCol1 u (pfx ++ List.replicate rem false)
  (allBoolLists rem).all (fun suf =>
    let row := pfx ++ suf
    (traceCol1 u row == refTrace) && (firstTrueIdx (runDrv u row) == some ell_star))

def checkWhiteSpec (sp : WhiteBlockSpec) : Bool :=
  let wDet := (2 * sp.j0 + 1) + sp.rem
  decide (1 ≤ sp.u.length) &&
  decide (1 ≤ sp.outLen) &&
  decide (sp.k_pre = 0 ∨ (1 ≤ sp.midW ∧ sp.midW ≤ sp.outLen + sp.u.length)) &&
  decide (sp.u.length + 1 ≤ wDet) &&
  decide (sp.ell_star + 1 + sp.u.length ≤ wDet) &&
  twoStageEmpty sp.u sp.k_pre sp.outLen sp.midW &&
  whiteDetCheck sp.u sp.j0 sp.rem sp.ell_star

private theorem stepRow_take : forall (w : Nat) (l : Bool) (row : List Bool),
    (stepRow l row).take w = stepRow l (row.take (w + 1))
  | 0, _, [] => rfl
  | 0, _, [_] => rfl
  | 0, _, _ :: _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | _ + 1, _, [_] => rfl
  | w + 1, l, a :: b :: rest => by
    dsimp only [stepRow, List.take]
    rw [stepRow_take w a (b :: rest)]; rfl

private theorem headD_take_succ (row : List Bool) (n : Nat) :
    (row.take (n + 1)).headD false = row.headD false := by
  cases row <;> rfl

private theorem traceCol1_take : forall (ds : List Bool) (row : List Bool),
    traceCol1 ds (row.take (ds.length + 1)) = traceCol1 ds row
  | [], row => by dsimp only [List.length, traceCol1]; rw [headD_take_succ row 0]
  | c :: cs, row => by
    dsimp only [List.length, traceCol1]
    rw [headD_take_succ row (cs.length + 1), ← stepRow_take (cs.length + 1) c row, traceCol1_take cs (stepRow c row)]

private theorem rowAt_getD_col (t : Nat) : forall (n i : Nat) (p : Int),
    i < n -> (rowAt t p n).getD i false = cell t (p + (i : Int))
  | 0, _, _, h => nomatch h
  | _ + 1, 0, p, _ => by dsimp only [rowAt, List.getD]; rw [Int.ofNat_zero, Int.add_zero]; rfl
  | n + 1, i + 1, p, h => by
    dsimp only [rowAt]
    have hd : (cell t p :: rowAt t (p + 1) n).getD (i + 1) false = (rowAt t (p + 1) n).getD i false := rfl
    rw [hd, rowAt_getD_col t n i (p + 1) (by omega)]
    exact congrArg (cell t) (by omega)

private theorem exists_true_of_rowAt_ne_rep : forall (n t : Nat) (p : Int),
    rowAt t p n ≠ List.replicate n false -> exists k : Nat, k < n ∧ cell t (p + (k : Int)) = true
  | 0, _, _, hne => absurd rfl hne
  | n + 1, t, p, hne => by
    dsimp only [rowAt, List.replicate] at hne
    cases hc : cell t p with
    | true => exact ⟨0, Nat.succ_pos n, by rw [Int.ofNat_zero, Int.add_zero]; exact hc⟩
    | false =>
      have hne' : rowAt t (p + 1) n ≠ List.replicate n false := fun heq => hne (by rw [hc, heq])
      obtain ⟨k, hkn, hck⟩ := exists_true_of_rowAt_ne_rep n t (p + 1) hne'
      exact ⟨k + 1, Nat.succ_lt_succ hkn, by rwa [show p + (((k + 1 : Nat) : Int)) = (p + 1) + (k : Int) by omega]⟩

private theorem periodic_mul_wrb {f : Nat -> Bool} {T Q : Nat} (hper : forall t : Nat, T ≤ t -> f (t + Q) = f t) :
    forall (k t : Nat), T ≤ t -> f (t + k * Q) = f t
  | 0, _, _ => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1, t, ht => by
    rw [show t + (k + 1) * Q = (t + k * Q) + Q by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc],
        hper (t + k * Q) (by omega), periodic_mul_wrb hper k t ht]

private theorem list_all_mem {α : Type} {p : α -> Bool} : forall {xs : List α} {x : α},
    xs.all p = true -> x ∈ xs -> p x = true
  | [], _, _, hx => nomatch hx
  | y :: ys, x, hall, hx => by
    dsimp only [List.all] at hall
    cases hp : p y with
    | false => rw [hp, Bool.false_and] at hall; nomatch hall
    | true =>
      rw [hp, Bool.true_and] at hall
      cases hx with
      | head => exact hp
      | tail _ hxt => exact list_all_mem hall hxt

/-- Universal white-run block exclusion (`no_white_run_block`): for any `sp : WhiteBlockSpec` with
`checkWhiteSpec sp = true`, every transient `T : Nat`, white-run length `r >= sp.rMin`, and
`t0 >= T`, `center` cannot have eventual period `r + sp.u.length` starting with `0^r ++ sp.u` at `t0`. -/
theorem no_white_run_block (sp : WhiteBlockSpec) (hcert : checkWhiteSpec sp = true)
    (T r t0 : Nat) (hr : sp.rMin ≤ r)
    (hper : forall t : Nat, T ≤ t -> center (t + (r + sp.u.length)) = center t)
    (ht0 : T ≤ t0)
    (hw : forall i : Nat, i < r -> center (t0 + i) = false)
    (hu : forall i : Nat, i < sp.u.length -> center (t0 + r + i) = sp.u.getD i false) : False := by
  simp only [checkWhiteSpec, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨hu_len, hout_len⟩, hmid_ok⟩, hu_wdet⟩, hell_wdet⟩, htrap⟩, hdet⟩
  dsimp only [WhiteBlockSpec.rMin] at hr
  have hk_le_r : sp.k_pre ≤ r := Nat.le_trans (Nat.le_max_left _ _) hr
  have hsh_le_r : max (sp.outLen - 1) sp.ell_star + 9 * sp.j0 ≤ r := Nat.le_trans (Nat.le_max_right _ _) hr
  let Q := r + sp.u.length
  have hQ_pos : 0 < Q := by dsimp only [Q]; omega
  have hperk := periodic_mul_wrb hper
  let A := t0 + Q
  have hdrvw : forall k i : Nat, i < r -> center (A + k * Q + i) = false := by
    intro k i hi
    have h1 := hperk (k + 1) (t0 + i) (by omega)
    rw [show (t0 + i) + (k + 1) * Q = A + k * Q + i by dsimp only [A]; rw [Nat.add_mul, Nat.one_mul]; omega] at h1
    rw [h1]; exact hw i hi
  have hdrvu : forall k i : Nat, i < sp.u.length -> center (A + k * Q + r + i) = sp.u.getD i false := by
    intro k i hi
    have h1 := hperk (k + 1) (t0 + r + i) (by omega)
    rw [show (t0 + r + i) + (k + 1) * Q = A + k * Q + r + i by dsimp only [A]; rw [Nat.add_mul, Nat.one_mul]; omega] at h1
    rw [h1]; exact hu i hi
  -- Step 1: After period 0 (`A .. A + Q`), first black cell `ell1` at `A + Q` satisfies `ell1 <= sp.outLen - 1`:
  obtain ⟨ell1, hell1_w, hell1_b⟩ := first_black (A + 1 * Q) (by dsimp only [A, Q]; omega)
  have hell1_le : ell1 ≤ sp.outLen - 1 := by
    have hne0 := twoStageEmpty_excludes_all_zero_window sp.u sp.k_pre sp.outLen sp.midW (A + 0 * Q + (r - sp.k_pre))
      hout_len hmid_ok htrap
      (fun i hi => by
        have h := hdrvw 0 (r - sp.k_pre + i) (by omega)
        rwa [show A + 0 * Q + (r - sp.k_pre + i) = A + 0 * Q + (r - sp.k_pre) + i by omega] at h)
      (fun i hi => by
        have h := hdrvu 0 i hi
        rwa [show A + 0 * Q + r + i = A + 0 * Q + (r - sp.k_pre) + sp.k_pre + i by omega] at h)
    rw [show A + 0 * Q + (r - sp.k_pre) + sp.k_pre + sp.u.length = A + 1 * Q by dsimp only [Q]; omega] at hne0
    obtain ⟨k0, hk0_lt, hk0_true⟩ := exists_true_of_rowAt_ne_rep sp.outLen (A + 1 * Q) 1 hne0
    apply Classical.byContradiction; intro hgt
    have hfalse := hell1_w (k0 + 1) (Nat.succ_pos _) (by omega)
    rw [show ((k0 + 1 : Nat) : Int) = 1 + (k0 : Int) by omega, hk0_true] at hfalse; nomatch hfalse
  -- Step 2: Single-period shield & lock step from any `k` whose first black cell `ell_k <= r - 9 * sp.j0`:
  let pfx := true :: wbPattern sp.j0
  let refTrace := traceCol1 sp.u (pfx ++ List.replicate sp.rem false)
  have h_lock_step : forall (k ell_k : Nat),
      (forall p : Nat, 1 ≤ p -> p ≤ ell_k -> cell (A + k * Q) (p : Int) = false) ->
      cell (A + k * Q) ((ell_k + 1 : Nat) : Int) = true ->
      ell_k ≤ r - 9 * sp.j0 ->
      (forall i : Nat, i < r -> cell (A + k * Q + i) 1 = decide (ell_k ≤ i)) ∧
      (forall s : Nat, s < sp.u.length -> cell (A + k * Q + r + s) 1 = refTrace.getD s false) ∧
      (forall p : Nat, 1 ≤ p -> p ≤ sp.ell_star -> cell (A + (k + 1) * Q) (p : Int) = false) ∧
      cell (A + (k + 1) * Q) ((sp.ell_star + 1 : Nat) : Int) = true := by
    intro k ell_k hwk hbk hell_le
    have hfm := front_moves (A + k * Q) ell_k r (hdrvw k) hwk hbk
    have hhit1 : cell (A + k * Q + ell_k) 1 = true := by
      have h := (hfm ell_k (by omega) (Nat.le_refl _)).2
      rwa [show ((ell_k - ell_k + 1 : Nat) : Int) = 1 by omega] at h
    have hstays_k : forall j : Nat, j ≤ r - ell_k -> cell (A + k * Q + ell_k + j) 1 = true :=
      black_stays (A + k * Q + ell_k) (r - ell_k) (fun j hj => by
        have h := hdrvw k (ell_k + j) (by omega)
        rwa [show A + k * Q + (ell_k + j) = A + k * Q + ell_k + j by omega] at h) hhit1
    have hcol1_white_phase : forall i : Nat, i < r -> cell (A + k * Q + i) 1 = decide (ell_k ≤ i) := by
      intro i hi
      by_cases hle : ell_k ≤ i
      · rw [decide_eq_true hle]
        have h := hstays_k (i - ell_k) (by omega)
        rwa [show A + k * Q + ell_k + (i - ell_k) = A + k * Q + i by omega] at h
      · rw [decide_eq_false hle]
        exact (hfm i (by omega) (by omega)).1 1 (Nat.le_refl 1) (by omega)
    have hsh_start : cell (A + k * Q + (r - 9 * sp.j0)) 1 = true := by
      have h := hstays_k (r - 9 * sp.j0 - ell_k) (by omega)
      rwa [show A + k * Q + ell_k + (r - 9 * sp.j0 - ell_k) = A + k * Q + (r - 9 * sp.j0) by omega] at h
    have hshield := white_center_col1_black_shield (A + k * Q + (r - 9 * sp.j0)) sp.j0
      (fun i hi => by
        have h := hdrvw k (r - 9 * sp.j0 + i) (by omega)
        rwa [show A + k * Q + (r - 9 * sp.j0 + i) = A + k * Q + (r - 9 * sp.j0) + i by omega] at h) hsh_start
    rw [show A + k * Q + (r - 9 * sp.j0) + 9 * sp.j0 = A + k * Q + r by omega] at hshield
    let wDet := (2 * sp.j0 + 1) + sp.rem
    let suf := rowAt (A + k * Q + r) (1 + ((2 * sp.j0 + 1 : Nat) : Int)) sp.rem
    have hrow_split : rowAt (A + k * Q + r) 1 wDet = pfx ++ suf := by
      dsimp only [wDet, pfx, suf]
      rw [rowAt_split (A + k * Q + r) (2 * sp.j0 + 1) sp.rem 1, hshield]
    have hsuf_mem : suf ∈ allBoolLists sp.rem := mem_allBoolLists (length_rowAt _ _ _)
    dsimp only [whiteDetCheck] at hdet
    have hdet_suf := list_all_mem hdet hsuf_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at hdet_suf
    rcases hdet_suf with ⟨htr_eq, hft_eq⟩
    have hu_trace : forall s : Nat, s < sp.u.length -> cell (A + k * Q + r + s) 1 = refTrace.getD s false := by
      intro s hs
      have hcr := traceCol1_rowAt sp.u (A + k * Q + r) (hdrvu k)
      have htk := rowAt_take (A + k * Q + r) (sp.u.length + 1) wDet 1 hu_wdet
      have htr_tk := traceCol1_take sp.u (pfx ++ suf)
      rw [← hrow_split, htk, hcr] at htr_tk
      have hget := colTrace_getD sp.u.length (A + k * Q + r) s (by omega)
      rw [← hget, htr_tk, hrow_split]; dsimp only [refTrace, pfx] at htr_eq ⊢; rw [htr_eq]
    have hout_row : runDrv sp.u (pfx ++ suf) = rowAt (A + (k + 1) * Q) 1 (wDet - sp.u.length) := by
      rw [← hrow_split, show wDet = (wDet - sp.u.length) + sp.u.length by omega,
          runDrv_rowAt sp.u (A + k * Q + r) (wDet - sp.u.length) 1 (fun i hi => by rw [show (1 : Int) - 1 = 0 by rfl]; exact hdrvu k i hi),
          show A + k * Q + r + sp.u.length = A + (k + 1) * Q by dsimp only [Q]; rw [Nat.add_mul, Nat.one_mul]; omega]; exact congrArg (rowAt (A + (k + 1) * Q) 1) (by omega)
    rw [hout_row] at hft_eq
    obtain ⟨_, hft_false, hft_true⟩ := firstTrueIdx_spec _ sp.ell_star hft_eq
    refine ⟨hcol1_white_phase, hu_trace, fun p hp1 hple => ?_, ?_⟩
    · have hg := rowAt_getD_col (A + (k + 1) * Q) (wDet - sp.u.length) (p - 1) 1 (by omega)
      rw [hft_false (p - 1) (by omega)] at hg
      rw [show 1 + (((p - 1 : Nat) : Int)) = (p : Int) by omega] at hg; exact hg.symm
    · have hg := rowAt_getD_col (A + (k + 1) * Q) (wDet - sp.u.length) sp.ell_star 1 (by omega)
      rw [hft_true] at hg
      rw [show 1 + (sp.ell_star : Int) = ((sp.ell_star + 1 : Nat) : Int) by omega] at hg; exact hg.symm
  -- Step 3: Period 1 lands on `ell_star` at `A + 2 * Q`, and all periods `2 + m` stay at `ell_star`:
  have hstep1 := h_lock_step 1 ell1 hell1_w hell1_b (by have := Nat.le_max_left (sp.outLen - 1) sp.ell_star; omega)
  have hell_star_le : sp.ell_star ≤ r - 9 * sp.j0 := by have := Nat.le_max_right (sp.outLen - 1) sp.ell_star; omega
  have h_all_m : forall m : Nat,
      (forall p : Nat, 1 ≤ p -> p ≤ sp.ell_star -> cell (A + (2 + m) * Q) (p : Int) = false) ∧
      cell (A + (2 + m) * Q) ((sp.ell_star + 1 : Nat) : Int) = true := by
    intro m; induction m with
    | zero => rw [Nat.add_zero]; exact ⟨hstep1.2.2.1, hstep1.2.2.2⟩
    | succ m' ihm =>
      have hnx := h_lock_step (2 + m') sp.ell_star ihm.1 ihm.2 hell_star_le
      rw [show 2 + (m' + 1) = (2 + m') + 1 by omega]
      exact ⟨hnx.2.2.1, hnx.2.2.2⟩
  let g_col1 : Nat -> Bool := fun i => if i < r then decide (sp.ell_star ≤ i) else refTrace.getD (i - r) false
  have hper_col1 := periodic_blocks (A + 2 * Q) Q hQ_pos g_col1 (fun m i hi => by
    have hm_lock := h_lock_step (2 + m) sp.ell_star (h_all_m m).1 (h_all_m m).2 hell_star_le
    have hidx : (A + 2 * Q) + m * Q + i = A + (2 + m) * Q + i := by rw [Nat.add_mul]; omega
    rw [hidx]; dsimp only [g_col1]
    by_cases hir : i < r
    · rw [ite_true_wrb hir]; exact hm_lock.1 i hir
    · rw [ite_false_wrb hir]
      have h := hm_lock.2.1 (i - r) (by dsimp only [Q] at hi; omega)
      rwa [show A + (2 + m) * Q + r + (i - r) = A + (2 + m) * Q + i by omega] at h)
  exact not_adjacent 0 ⟨T, Q, hQ_pos, hper⟩ hper_col1

/-! ### 4 & 5. Complete 32-Block Classification (`|u| <= 6`) & Bounded-Span Period Exclusion -/

def all32WhiteBlockSpecs : List WhiteBlockSpec := [
  ⟨[true], 5, 22, 21, 1, 1, 2⟩,
  ⟨[true, true], 1, 5, 7, 1, 0, 0⟩,
  ⟨[true, false, true], 2, 13, 8, 1, 2, 1⟩,
  ⟨[true, true, true], 6, 29, 24, 2, 3, 4⟩,
  ⟨[true, false, false, true], 0, 9, 0, 2, 2, 2⟩,
  ⟨[true, false, true, true], 0, 5, 0, 1, 3, 1⟩,
  ⟨[true, true, false, true], 1, 10, 8, 1, 3, 1⟩,
  ⟨[true, true, true, true], 1, 14, 8, 1, 2, 0⟩,
  ⟨[true, false, false, false, true], 1, 18, 8, 2, 3, 2⟩,
  ⟨[true, false, false, true, true], 0, 5, 0, 1, 3, 0⟩,
  ⟨[true, false, true, false, true], 2, 30, 26, 3, 5, 6⟩,
  ⟨[true, false, true, true, true], 0, 11, 0, 1, 4, 1⟩,
  ⟨[true, true, false, false, true], 0, 9, 0, 2, 4, 3⟩,
  ⟨[true, true, false, true, true], 0, 5, 0, 1, 4, 1⟩,
  ⟨[true, true, true, false, true], 3, 7, 8, 1, 3, 0⟩,
  ⟨[true, true, true, true, true], 2, 26, 11, 2, 2, 1⟩,
  ⟨[true, false, false, false, false, true], 3, 12, 8, 2, 4, 2⟩,
  ⟨[true, false, false, false, true, true], 0, 5, 0, 2, 2, 0⟩,
  ⟨[true, false, false, true, false, true], 0, 13, 0, 2, 3, 1⟩,
  ⟨[true, false, false, true, true, true], 0, 23, 0, 2, 5, 3⟩,
  ⟨[true, false, true, false, false, true], 0, 9, 0, 1, 5, 1⟩,
  ⟨[true, false, true, false, true, true], 0, 5, 0, 1, 4, 0⟩,
  ⟨[true, false, true, true, false, true], 0, 10, 0, 2, 4, 2⟩,
  ⟨[true, false, true, true, true, true], 0, 14, 0, 1, 5, 1⟩,
  ⟨[true, true, false, false, false, true], 3, 24, 12, 2, 3, 1⟩,
  ⟨[true, true, false, false, true, true], 0, 5, 0, 1, 4, 0⟩,
  ⟨[true, true, false, true, false, true], 2, 7, 8, 2, 5, 3⟩,
  ⟨[true, true, false, true, true, true], 0, 11, 0, 1, 5, 1⟩,
  ⟨[true, true, true, false, false, true], 0, 9, 0, 2, 2, 0⟩,
  ⟨[true, true, true, false, true, true], 0, 5, 0, 2, 4, 2⟩,
  ⟨[true, true, true, true, false, true], 3, 22, 10, 3, 4, 4⟩,
  ⟨[true, true, true, true, true, true], 2, 5, 8, 2, 3, 1⟩
]

private theorem all32_specs_verified : all32WhiteBlockSpecs.all checkWhiteSpec = true := by decide

private theorem all32_specs_rMin_le_56 : all32WhiteBlockSpecs.all (fun sp => decide (sp.rMin ≤ 56)) = true := by decide

def allOneBoundedBlocks6 : List (List Bool) :=
  [[true]] ++
  (allBoolLists 0).map (fun m => [true] ++ m ++ [true]) ++
  (allBoolLists 1).map (fun m => [true] ++ m ++ [true]) ++
  (allBoolLists 2).map (fun m => [true] ++ m ++ [true]) ++
  (allBoolLists 3).map (fun m => [true] ++ m ++ [true]) ++
  (allBoolLists 4).map (fun m => [true] ++ m ++ [true])

private theorem all_bounded6_in_specs :
    allOneBoundedBlocks6.all (fun u => decide (u ∈ all32WhiteBlockSpecs.map WhiteBlockSpec.u)) = true := by decide

private theorem split_last_true : forall (xs : List Bool),
    1 ≤ xs.length -> xs.getD (xs.length - 1) false = true -> xs = xs.take (xs.length - 1) ++ [true]
  | [], h, _ => nomatch h
  | [b], _, hlast => by dsimp only [List.length, Nat.sub_self, List.getD] at hlast; subst hlast; rfl
  | a :: b :: rest, _, hlast => by
    have hlen : (a :: b :: rest).length - 1 = (b :: rest).length := rfl
    have hgd : (a :: b :: rest).getD ((b :: rest).length) false = (b :: rest).getD ((b :: rest).length - 1) false := by
      dsimp only [List.length] at *; rfl
    rw [hlen] at hlast ⊢; rw [hgd] at hlast
    have ih := split_last_true (b :: rest) (Nat.succ_pos _) hlast
    have htk : (a :: b :: rest).take (b :: rest).length = a :: (b :: rest).take ((b :: rest).length - 1) := by
      dsimp only [List.length, List.take]; rfl
    rw [htk, List.cons_append, ← ih]

private theorem mem_allOneBoundedBlocks6 (u : List Bool)
    (h1 : 1 ≤ u.length) (h6 : u.length ≤ 6)
    (hfirst : u.getD 0 false = true) (hlast : u.getD (u.length - 1) false = true) :
    u ∈ allOneBoundedBlocks6 := by
  cases u with
  | nil => nomatch h1
  | cons b0 tail =>
    dsimp only [List.getD] at hfirst; subst hfirst
    cases tail with
    | nil => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))))
    | cons b1 rest =>
      have htl_last : (b1 :: rest).getD ((b1 :: rest).length - 1) false = true := by
        dsimp only [List.length] at hlast ⊢; exact hlast
      have hsp := split_last_true (b1 :: rest) (Nat.succ_pos _) htl_last
      let mid := (b1 :: rest).take ((b1 :: rest).length - 1)
      have hmid_len : mid.length = rest.length := by
        dsimp only [mid]; rw [List.length_take, List.length_cons]; omega
      have hrest_le : rest.length ≤ 4 := by rw [List.length_cons, List.length_cons] at h6; omega
      have hu_eq : (true :: b1 :: rest) = [true] ++ mid ++ [true] := by rw [hsp]; rfl
      rw [hu_eq]; dsimp only [allOneBoundedBlocks6]
      have hm : forall k : Nat, mid.length = k -> mid ∈ allBoolLists k := fun _ hk => mem_allBoolLists hk
      rcases (by omega : rest.length = 0 ∨ rest.length = 1 ∨ rest.length = 2 ∨ rest.length = 3 ∨ rest.length = 4) with h0 | h1' | h2 | h3 | h4
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨mid, hm 0 (hmid_len.trans h0), rfl⟩)))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨mid, hm 1 (hmid_len.trans h1'), rfl⟩))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨mid, hm 2 (hmid_len.trans h2), rfl⟩)))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨mid, hm 3 (hmid_len.trans h3), rfl⟩))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨mid, hm 4 (hmid_len.trans h4), rfl⟩)

/-- Universally quantified white-run block exclusion up to length 6
(`no_white_run_all_32_blocks_up_to_six`): for every block `u : List Bool` with
`1 <= u.length <= 6`, `u.getD 0 false = true`, and `u.getD (u.length - 1) false = true`,
every transient `T : Nat`, white-run length `r >= 56`, and `t0 >= T`, `center` cannot have
eventual period `r + u.length` starting with `0^r ++ u` at `t0`. -/
theorem no_white_run_all_32_blocks_up_to_six
    (u : List Bool) (T r t0 : Nat)
    (h1 : 1 ≤ u.length) (h6 : u.length ≤ 6)
    (hf : u.getD 0 false = true) (hl : u.getD (u.length - 1) false = true)
    (hr : 56 ≤ r) (ht0 : T ≤ t0)
    (hper : forall t : Nat, T ≤ t -> center (t + (r + u.length)) = center t)
    (hw : forall i : Nat, i < r -> center (t0 + i) = false)
    (hu : forall i : Nat, i < u.length -> center (t0 + r + i) = u.getD i false) : False := by
  have hmem6 := mem_allOneBoundedBlocks6 u h1 h6 hf hl
  have hin_map : u ∈ all32WhiteBlockSpecs.map WhiteBlockSpec.u :=
    of_decide_eq_true (list_all_mem (p := fun w => decide (w ∈ all32WhiteBlockSpecs.map WhiteBlockSpec.u)) all_bounded6_in_specs hmem6)
  obtain ⟨sp, hsp_mem, rfl⟩ := List.mem_map.mp hin_map
  have hcert := list_all_mem all32_specs_verified hsp_mem
  have hrmin := of_decide_eq_true (list_all_mem (p := fun w => decide (w.rMin ≤ 56)) all32_specs_rMin_le_56 hsp_mem)
  exact no_white_run_block sp hcert T r t0 (Nat.le_trans hrmin hr) hper ht0 hw hu

private def readSlice (f : Nat -> Bool) : Nat -> Nat -> List Bool
  | _, 0 => []
  | s, n + 1 => f s :: readSlice f (s + 1) n

private theorem readSlice_len (f : Nat -> Bool) : forall (s n : Nat), (readSlice f s n).length = n
  | _, 0 => rfl
  | s, n + 1 => by dsimp only [readSlice, List.length]; rw [readSlice_len f (s + 1) n]

private theorem readSlice_getD (f : Nat -> Bool) : forall (s n i : Nat),
    i < n -> (readSlice f s n).getD i false = f (s + i)
  | _, 0, _, h => nomatch h
  | s, _ + 1, 0, _ => by rw [Nat.add_zero]; rfl
  | s, n + 1, i + 1, h => by
    have hd : (f s :: readSlice f (s + 1) n).getD (i + 1) false = (readSlice f (s + 1) n).getD i false := rfl
    dsimp only [readSlice]; rw [hd, readSlice_getD f (s + 1) n i (by omega), show s + 1 + i = s + (i + 1) by omega]

private theorem first_and_last_true_in_window (g : Nat -> Bool) :
    forall L : Nat, (forall j : Nat, j < L -> g j = false) ∨
      (exists j1 j2 : Nat, j1 ≤ j2 ∧ j2 < L ∧ g j1 = true ∧ g j2 = true ∧
        (forall i : Nat, i < j1 -> g i = false) ∧
        (forall i : Nat, j2 < i -> i < L -> g i = false))
  | 0 => Or.inl (fun _ h => nomatch h)
  | L + 1 => by
    rcases first_and_last_true_in_window g L with hall0 | ⟨j1, j2, hj12, hj2L, hg1, hg2, hpre, hsuf⟩
    · cases hgL : g L with
      | false =>
        refine Or.inl (fun j hj => ?_)
        by_cases hjL : j = L
        · subst hjL; exact hgL
        · exact hall0 j (by omega)
      | true =>
        exact Or.inr ⟨L, L, Nat.le_refl L, Nat.lt_succ_self L, hgL, hgL, hall0, fun _ hi1 hi2 => by omega⟩
    · cases hgL : g L with
      | false =>
        refine Or.inr ⟨j1, j2, hj12, by omega, hg1, hg2, hpre, fun i hi1 hi2 => ?_⟩
        by_cases hiL : i = L
        · subst hiL; exact hgL
        · exact hsuf i hi1 (by omega)
      | true =>
        exact Or.inr ⟨j1, L, by omega, Nat.lt_succ_self L, hg1, hgL, hpre, fun _ hi1 hi2 => by omega⟩

/-- Unconditional bounded-span period exclusion (`no_periodic_center_with_active_span_le_six`):
for every transient `T : Nat`, white-run length `r >= 56`, remaining window width `L <= 6`, and
`t0 >= T`, if `center (t0 + i) = false` for all `i < r`, then `center` cannot have eventual
period `r + L` from `T` onward. -/
theorem no_periodic_center_with_active_span_le_six
    (T r L t0 : Nat) (hr : 56 ≤ r) (hL : L ≤ 6) (ht0 : T ≤ t0)
    (hw : forall i : Nat, i < r -> center (t0 + i) = false) :
    ¬ (forall t : Nat, T ≤ t -> center (t + (r + L)) = center t) := by
  intro hper
  let P := r + L
  have hP_pos : 0 < P := by dsimp only [P]; omega
  have hperk := periodic_mul_wrb hper
  rcases first_and_last_true_in_window (fun j => center (t0 + r + j)) L with hall0 | ⟨j1, j2, hj12, hj2L, hg1, hg2, hpre, hsuf⟩
  · -- Entire period `P = r + L` is `false`, contradicting `center_not_eventually_constant`:
    have hallP : forall m : Nat, m < P -> center (t0 + m) = false := by
      intro m hm
      by_cases hmr : m < r
      · exact hw m hmr
      · have h := hall0 (m - r) (by dsimp only [P] at hm; omega)
        rwa [show t0 + r + (m - r) = t0 + m by omega] at h
    refine center_not_eventually_constant ⟨t0, false, fun t ht => ?_⟩
    have hdiv := Nat.div_add_mod (t - t0) P; rw [Nat.mul_comm P ((t - t0) / P)] at hdiv
    have hmod_lt := Nat.mod_lt (t - t0) hP_pos
    let q := (t - t0) / P
    let rm := (t - t0) % P
    have ht_eq : t = (t0 + rm) + q * P := by dsimp only [q, rm]; omega
    rw [ht_eq, hperk q (t0 + rm) (by omega)]
    exact hallP rm hmod_lt
  · -- Active cluster `[j1, j2]` trims to `u_trim` in `all32WhiteBlockSpecs` with cyclic white gap `r_new >= r >= 56`:
    let L_trim := j2 - j1 + 1
    let u_trim := readSlice center (t0 + r + j1) L_trim
    have hu_len : u_trim.length = L_trim := readSlice_len center _ _
    have hu1 : 1 ≤ u_trim.length := by rw [hu_len]; dsimp only [L_trim]; omega
    have hu6 : u_trim.length ≤ 6 := by rw [hu_len]; dsimp only [L_trim]; omega
    have huf : u_trim.getD 0 false = true := by
      rw [readSlice_getD center (t0 + r + j1) L_trim 0 (by dsimp only [L_trim]; omega), Nat.add_zero]; exact hg1
    have hul : u_trim.getD (u_trim.length - 1) false = true := by
      rw [hu_len, readSlice_getD center (t0 + r + j1) L_trim (L_trim - 1) (by dsimp only [L_trim]; omega),
          show t0 + r + j1 + (L_trim - 1) = t0 + r + j2 by dsimp only [L_trim]; omega]
      exact hg2
    let t1 := t0 + r + j2 + 1
    let r_new := P - L_trim
    have hr_new : 56 ≤ r_new := by dsimp only [r_new, P, L_trim]; omega
    have hper_new : forall t : Nat, T ≤ t -> center (t + (r_new + u_trim.length)) = center t := by
      rw [hu_len, show r_new + L_trim = r + L by dsimp only [r_new, P, L_trim]; omega]; exact hper
    have hw_new : forall i : Nat, i < r_new -> center (t1 + i) = false := by
      intro i hi
      by_cases h1 : j2 + 1 + i < L
      · have h := hsuf (j2 + 1 + i) (by omega) h1
        rwa [show t0 + r + (j2 + 1 + i) = t1 + i by dsimp only [t1]; omega] at h
      · by_cases h2 : j2 + 1 + i < L + r
        · let k := (j2 + 1 + i) - L
          have h := hper (t0 + k) (by omega)
          rw [show (t0 + k) + (r + L) = t1 + i by dsimp only [t1, k]; omega] at h
          rw [h]; exact hw k (by omega)
        · let k := (j2 + 1 + i) - (L + r)
          have hk_lt : k < j1 := by dsimp only [k, r_new, P, L_trim] at *; omega
          have h := hper (t0 + r + k) (by omega)
          rw [show (t0 + r + k) + (r + L) = t1 + i by dsimp only [t1, k]; omega] at h
          rw [h]; exact hpre k hk_lt
    have hu_new : forall i : Nat, i < u_trim.length -> center (t1 + r_new + i) = u_trim.getD i false := by
      intro i hi
      rw [hu_len] at hi
      rw [readSlice_getD center (t0 + r + j1) L_trim i hi]
      have h := hper (t0 + r + j1 + i) (by omega)
      rwa [show (t0 + r + j1 + i) + (r + L) = t1 + r_new + i by dsimp only [t1, r_new, P, L_trim]; omega] at h
    exact no_white_run_all_32_blocks_up_to_six u_trim T r_new t1 hu1 hu6 huf hul hr_new (by dsimp only [t1]; omega) hper_new hw_new hu_new

end Ruliology.CellularAutomata.Rule30WhiteRunBlocks
