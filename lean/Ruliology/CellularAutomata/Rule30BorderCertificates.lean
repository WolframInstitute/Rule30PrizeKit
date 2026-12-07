module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30BlackRuns
public import Ruliology.CellularAutomata.Rule30BlackRunBlocks

/-!
# Certificate-driven border laws in Rule 30

Establishes decidable backward-preimage border-forcing certificates on arbitrary spatial columns
`m : Int`, sharp length-7 minimality, Hamming-weight-2 infinite eastern shields, and `1^r + L <= 6`
spatial period transfer and center exclusion (`r >= 45`):

1. Exact decidable eastern border-forcing law (`border_forcing_certificate_iff`).
2. Sharp length-7 column-1 border-forcing minimality (`shortest_border_forcer_seven`).
3. Hamming-weight-2 infinite eastern shield (`0110000 ++ 0^{9 * j}` -> `true :: wbPattern j`
   across `2 * j + 1` columns on any `m : Int`, `two_black_ignition_infinite_shield`).
4. Universal `1^r + L <= 6` spatial period-transfer law (`m -> m + 1` on any `m : Int` for
   `r >= 45`, `black_run_span_le_six_transfers_period_east`).
5. Unconditional `1^r + L <= 6` center period exclusion (`r >= 45`, all transients `T`,
   `no_periodic_center_black_run_span_le_six`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BorderCertificates
set_option autoImplicit false
set_option maxRecDepth 200000

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30BlackRuns (rowAt length_rowAt stepRow stepRow_rowAt black_shield)
open Ruliology.CellularAutomata.Rule30BlackRunBlocks (traceCol1 wbPattern length_wbPattern drv getD_drv_black rowAt_split rowAt_wb)

/-! ### 1. Exact & Truncated Backward-Preimage Border-Forcing Certificates on Any Column `m : Int` -/

def runDrvB : List Bool -> List Bool -> List Bool
  | [], row => row
  | c :: cs, row => runDrvB cs (stepRow c row)

def concatMapB {α β : Type} (f : α -> List β) : List α -> List β
  | [] => []
  | x :: xs => f x ++ concatMapB f xs

private theorem mem_concatMapB_iff {α β : Type} {f : α -> List β} {y : β} :
    forall {xs : List α}, y ∈ concatMapB f xs ↔ (exists x : α, x ∈ xs ∧ y ∈ f x)
  | [] => Iff.intro (fun h => nomatch h) (fun ⟨_, hx, _⟩ => nomatch hx)
  | x :: xs => by
    dsimp only [concatMapB]
    rw [List.mem_append, mem_concatMapB_iff]
    refine ⟨fun h => ?_, fun ⟨w, hw, hy⟩ => ?_⟩
    · rcases h with hy | ⟨w, hw, hy⟩
      · exact ⟨x, List.mem_cons_self, hy⟩
      · exact ⟨w, List.mem_cons_of_mem _ hw, hy⟩
    · cases hw with
      | head => exact Or.inl hy
      | tail _ hwt => exact Or.inr ⟨w, hwt, hy⟩

def preFirstB (l_prev a_cur : Bool) : List Bool -> List (List Bool)
  | [] => [[]]
  | t0 :: rem =>
    let want := xor l_prev t0
    if a_cur then
      if want then
        (preFirstB true false rem).map (false :: ·) ++ (preFirstB true true rem).map (true :: ·)
      else []
    else
      (preFirstB false want rem).map (want :: ·)

def preStepB (c_left : Bool) (target : List Bool) : List (List Bool) :=
  (preFirstB c_left false target).map (false :: ·) ++ (preFirstB c_left true target).map (true :: ·)

def prePullB : List Bool -> List (List Bool) -> List (List Bool)
  | [], targets => targets
  | c :: cs, targets => concatMapB (preStepB c) (prePullB cs targets)

def dedupRowsB : List (List Bool) -> List (List Bool)
  | [] => []
  | x :: xs =>
    let rest := dedupRowsB xs
    if decide (x ∈ rest) then rest else x :: rest

def prePullTruncB (wCap : Nat) : List Bool -> List (List Bool) -> List (List Bool)
  | [], targets => targets
  | c :: cs, targets =>
    let raw := concatMapB (preStepB c) (prePullTruncB wCap cs targets)
    dedupRowsB (raw.map (fun r => r.take wCap))

def allBoolListsB : Nat -> List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBoolListsB n).map (false :: ·) ++ (allBoolListsB n).map (true :: ·)

private theorem mem_allBoolListsB_iff : forall {n : Nat} {xs : List Bool}, xs ∈ allBoolListsB n ↔ xs.length = n
  | 0, [] => Iff.intro (fun _ => rfl) (fun _ => List.mem_cons_self)
  | 0, _ :: _ => Iff.intro (fun hm => by cases hm with | tail _ h => nomatch h) (fun h => by nomatch h)
  | _ + 1, [] => Iff.intro (fun hm => by
      dsimp only [allBoolListsB] at hm
      rcases List.mem_append.mp hm with h1 | h2
      · obtain ⟨_, _, he⟩ := List.mem_map.mp h1; nomatch he
      · obtain ⟨_, _, he⟩ := List.mem_map.mp h2; nomatch he)
    (fun h => by nomatch h)
  | n + 1, b :: xs => by
    dsimp only [allBoolListsB]; rw [List.length_cons, List.mem_append, List.mem_map, List.mem_map]
    refine ⟨fun h => ?_, fun hlen => ?_⟩
    · rcases h with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
      · injection he with _ hwx; subst hwx; rw [(mem_allBoolListsB_iff.mp hw)]
      · injection he with _ hwx; subst hwx; rw [(mem_allBoolListsB_iff.mp hw)]
    · have ih := mem_allBoolListsB_iff.mpr (by omega : xs.length = n)
      cases b with
      | false => exact Or.inl ⟨xs, ih, rfl⟩
      | true => exact Or.inr ⟨xs, ih, rfl⟩

def exactForceBit (drv : List Bool) (col : Nat) (b : Bool) : Bool :=
  let badTargets := (allBoolListsB (col - 1)).map (fun p => p ++ [!b])
  (prePullB drv badTargets).isEmpty

def truncForceBit (drv : List Bool) (wCap col : Nat) (b : Bool) : Bool :=
  let badTargets := (allBoolListsB (col - 1)).map (fun p => p ++ [!b])
  (prePullTruncB wCap drv badTargets).isEmpty

private theorem length_stepRowB (l : Bool) : forall (row : List Bool), 1 ≤ row.length -> (stepRow l row).length + 1 = row.length
  | [], h => nomatch h
  | [_], _ => rfl
  | a :: b :: rest, _ => by
    have ih := length_stepRowB a (b :: rest) (Nat.succ_pos _)
    show (stepRow a (b :: rest)).length + 1 + 1 = rest.length + 1 + 1
    exact congrArg (· + 1) ih

private theorem mem_preFirstB_iff : forall (target : List Bool) (l_prev a_cur : Bool) (rest : List Bool),
    rest ∈ preFirstB l_prev a_cur target ↔ (rest.length = target.length ∧ stepRow l_prev (a_cur :: rest) = target)
  | [], _, _, [] => Iff.intro (fun _ => ⟨rfl, rfl⟩) (fun _ => List.mem_cons_self)
  | [], _, _, _ :: _ => Iff.intro (fun hm => by cases hm with | tail _ h => nomatch h) (fun ⟨h, _⟩ => by nomatch h)
  | t0 :: rem, l_prev, a_cur, [] => Iff.intro (fun hm => by
      dsimp only [preFirstB] at hm
      cases a_cur <;> cases hwant : xor l_prev t0 <;> rw [hwant] at hm
      · obtain ⟨_, _, he⟩ := List.mem_map.mp hm; nomatch he
      · obtain ⟨_, _, he⟩ := List.mem_map.mp hm; nomatch he
      · nomatch hm
      · rcases List.mem_append.mp hm with h1 | h2
        · obtain ⟨_, _, he⟩ := List.mem_map.mp h1; nomatch he
        · obtain ⟨_, _, he⟩ := List.mem_map.mp h2; nomatch he)
    (fun ⟨h, _⟩ => by nomatch h)
  | t0 :: rem, l_prev, a_cur, b :: rest' => by
    dsimp only [preFirstB, stepRow]
    rw [List.length_cons, List.length_cons]
    cases a_cur with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [List.mem_map]
      refine ⟨fun ⟨w, hw, he⟩ => ?_, fun ⟨hlen, hstep⟩ => ?_⟩
      · injection he with hb hwe; rw [hwe] at hw
        obtain ⟨hl, hs⟩ := (mem_preFirstB_iff rem false (xor l_prev t0) rest').mp hw
        have hrule : rule l_prev false b = t0 := by rw [← hb]; cases l_prev <;> cases t0 <;> rfl
        exact ⟨by omega, by rw [hrule, ← hb, hs]⟩
      · injection hstep with hhead htail
        have hb : xor l_prev t0 = b := by revert hhead; cases l_prev <;> cases b <;> cases t0 <;> intro hh <;> first | rfl | nomatch hh
        rw [hb]
        exact ⟨rest', (mem_preFirstB_iff rem false b rest').mpr ⟨by omega, htail⟩, rfl⟩
    | true =>
      cases hwant : xor l_prev t0 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Iff.intro (fun hm => nomatch hm) (fun ⟨_, hstep⟩ => ?_)
        injection hstep with hhead _
        revert hhead hwant; cases l_prev <;> cases b <;> cases t0 <;> intro hh hw <;> dsimp only [rule, xor, Bool.or] at hh hw <;> contradiction
      | true =>
        simp only [↓reduceIte]; rw [List.mem_append, List.mem_map, List.mem_map]
        have hrule : rule l_prev true b = t0 := by revert hwant; cases l_prev <;> cases b <;> cases t0 <;> intro hw <;> first | rfl | nomatch hw
        refine ⟨fun hm => ?_, fun ⟨hlen, hstep⟩ => ?_⟩
        · rcases hm with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
          · injection he with hb hwe; rw [hwe] at hw
            obtain ⟨hl, hs⟩ := (mem_preFirstB_iff rem true false rest').mp hw
            exact ⟨by omega, by rw [hrule, ← hb, hs]⟩
          · injection he with hb hwe; rw [hwe] at hw
            obtain ⟨hl, hs⟩ := (mem_preFirstB_iff rem true true rest').mp hw
            exact ⟨by omega, by rw [hrule, ← hb, hs]⟩
        · injection hstep with _ htail
          have ih := (mem_preFirstB_iff rem true b rest').mpr ⟨by omega, htail⟩
          cases b with
          | false => exact Or.inl ⟨rest', ih, rfl⟩
          | true => exact Or.inr ⟨rest', ih, rfl⟩

private theorem mem_preStepB_iff (c_left : Bool) (target row : List Bool) :
    row ∈ preStepB c_left target ↔ (row.length = target.length + 1 ∧ stepRow c_left row = target) := by
  cases row with
  | nil =>
    dsimp only [preStepB]
    refine ⟨fun hm => ?_, fun ⟨h, _⟩ => by nomatch h⟩
    rcases List.mem_append.mp hm with h1 | h2
    · obtain ⟨_, _, he⟩ := List.mem_map.mp h1; nomatch he
    · obtain ⟨_, _, he⟩ := List.mem_map.mp h2; nomatch he
  | cons a0 rest =>
    dsimp only [preStepB]; rw [List.length_cons, List.mem_append, List.mem_map, List.mem_map]
    refine ⟨fun hm => ?_, fun ⟨hlen, hstep⟩ => ?_⟩
    · rcases hm with ⟨w, hw, he⟩ | ⟨w, hw, he⟩
      · injection he with ha0 hwe; subst ha0; rw [hwe] at hw
        obtain ⟨hl, hs⟩ := (mem_preFirstB_iff target c_left false rest).mp hw
        exact ⟨by omega, hs⟩
      · injection he with ha0 hwe; subst ha0; rw [hwe] at hw
        obtain ⟨hl, hs⟩ := (mem_preFirstB_iff target c_left true rest).mp hw
        exact ⟨by omega, hs⟩
    · have hm := (mem_preFirstB_iff target c_left a0 rest).mpr ⟨by omega, hstep⟩
      cases a0 with
      | false => exact Or.inl ⟨rest, hm, rfl⟩
      | true => exact Or.inr ⟨rest, hm, rfl⟩

private theorem mem_prePullB_iff : forall (ds : List Bool) (targets : List (List Bool)) (row : List Bool),
    row ∈ prePullB ds targets ↔ (exists t : List Bool, t ∈ targets ∧ row.length = t.length + ds.length ∧ runDrvB ds row = t)
  | [], targets, row => Iff.intro (fun hm => ⟨row, hm, by rw [List.length_nil, Nat.add_zero], rfl⟩)
    (fun ⟨t, ht, _, heq⟩ => by dsimp only [runDrvB] at heq; rw [heq]; exact ht)
  | c :: cs, targets, row => by
    dsimp only [prePullB, runDrvB]; rw [List.length_cons, mem_concatMapB_iff]
    refine ⟨fun ⟨mid, hmid, hstep⟩ => ?_, fun ⟨t, ht, hlen, hrun⟩ => ?_⟩
    · obtain ⟨hl_step, hs_eq⟩ := (mem_preStepB_iff c mid row).mp hstep
      obtain ⟨t, ht, hl_mid, hr_mid⟩ := (mem_prePullB_iff cs targets mid).mp hmid
      exact ⟨t, ht, by omega, by rw [hs_eq, hr_mid]⟩
    · have hsr_len : (stepRow c row).length = t.length + cs.length := by
        have := length_stepRowB c row (by omega); omega
      have hmid := (mem_prePullB_iff cs targets (stepRow c row)).mpr ⟨t, ht, hsr_len, hrun⟩
      exact ⟨stepRow c row, hmid, (mem_preStepB_iff c (stepRow c row) row).mpr ⟨by omega, rfl⟩⟩

private theorem runDrvB_rowAt : forall (ds : List Bool) (e n : Nat) (p : Int),
    (forall i : Nat, i < ds.length -> cell (e + i) (p - 1) = ds.getD i false) ->
    runDrvB ds (rowAt e p (n + ds.length)) = rowAt (e + ds.length) p n
  | [], e, n, p, _ => by rw [List.length_nil, Nat.add_zero, Nat.add_zero]; rfl
  | c :: cs, e, n, p, hdr => by
    dsimp only [runDrvB]; rw [List.length_cons]
    have hc0 : cell e (p - 1) = c := by simpa using hdr 0 (Nat.succ_pos _)
    rw [show n + (cs.length + 1) = (n + cs.length) + 1 by omega, ← hc0, stepRow_rowAt e (n + cs.length) p]
    have ih := runDrvB_rowAt cs (e + 1) n p (fun i hi => by
      have h := hdr (i + 1) (Nat.succ_lt_succ hi)
      rwa [show e + (i + 1) = e + 1 + i by omega] at h)
    rwa [show e + 1 + cs.length = e + (cs.length + 1) by omega] at ih

private theorem rowAt_getD_b (t : Nat) : forall (n i : Nat) (p : Int),
    i < n -> (rowAt t p n).getD i false = cell t (p + (i : Int))
  | 0, _, _, h => nomatch h
  | _ + 1, 0, p, _ => by dsimp only [rowAt, List.getD]; rw [Int.ofNat_zero, Int.add_zero]; rfl
  | n + 1, i + 1, p, h => by
    dsimp only [rowAt]
    have hd : (cell t p :: rowAt t (p + 1) n).getD (i + 1) false = (rowAt t (p + 1) n).getD i false := rfl
    rw [hd, rowAt_getD_b t n i (p + 1) (by omega)]
    exact congrArg (cell t) (by omega)

private theorem split_last_elem : forall (xs : List Bool),
    1 ≤ xs.length -> xs = xs.take (xs.length - 1) ++ [xs.getD (xs.length - 1) false]
  | [], h => nomatch h
  | [b], _ => rfl
  | a :: b :: rest, _ => by
    have hlen : (a :: b :: rest).length - 1 = (b :: rest).length := rfl
    have hgd : (a :: b :: rest).getD ((b :: rest).length) false = (b :: rest).getD ((b :: rest).length - 1) false := rfl
    have htk : (a :: b :: rest).take (b :: rest).length = a :: (b :: rest).take ((b :: rest).length - 1) := rfl
    rw [hlen, hgd, htk, List.cons_append, ← split_last_elem (b :: rest) (by rw [List.length_cons]; omega)]

private theorem length_runDrvB : forall (ds row : List Bool),
    ds.length ≤ row.length -> (runDrvB ds row).length + ds.length = row.length
  | [], row, _ => by rw [List.length_nil, Nat.add_zero]; rfl
  | c :: cs, row, hle => by
    dsimp only [runDrvB]; rw [List.length_cons] at hle ⊢
    have hsr := length_stepRowB c row (by omega)
    have ih := length_runDrvB cs (stepRow c row) (by omega)
    omega

private theorem getD_append_last (pfx : List Bool) (x : Bool) :
    (pfx ++ [x]).getD pfx.length false = x := by
  induction pfx with
  | nil => rfl
  | cons a rest ih => dsimp only [List.cons_append, List.length_cons, List.getD]; exact ih

private theorem isEmpty_eq_true_iff {α : Type} {xs : List α} : xs.isEmpty = true ↔ (forall x : α, x ∉ xs) := by
  cases xs with
  | nil => exact Iff.intro (fun _ _ h => nomatch h) (fun _ => rfl)
  | cons a _ => exact Iff.intro (fun h => nomatch h) (fun hall => False.elim (hall a List.mem_cons_self))

/-- Exact decidable certificate law for eastern border forcing (`border_forcing_certificate_iff`):
(1) for any driver `drv : List Bool`, offset `1 <= col`, and bit `b : Bool`, `exactForceBit drv col b = true`
iff every row `r0` of length `col + drv.length` satisfies `(runDrvB drv r0).getD (col - 1) false = b`;
and (2) whenever `exactForceBit drv col b = true`, any column `m : Int` displaying `drv` at times
`e .. e + drv.length - 1` unconditionally forces `cell (e + drv.length) (m + col) = b`. -/
theorem border_forcing_certificate_iff (drv : List Bool) (col : Nat) (b : Bool) (hcol : 1 ≤ col) :
    (exactForceBit drv col b = true ↔
      forall r0 : List Bool, r0.length = col + drv.length -> (runDrvB drv r0).getD (col - 1) false = b) ∧
    (exactForceBit drv col b = true -> forall (m : Int) (e : Nat),
      (forall i : Nat, i < drv.length -> cell (e + i) m = drv.getD i false) ->
      cell (e + drv.length) (m + (col : Int)) = b) := by
  have hiff : exactForceBit drv col b = true ↔
      forall r0 : List Bool, r0.length = col + drv.length -> (runDrvB drv r0).getD (col - 1) false = b := by
    dsimp only [exactForceBit]; rw [isEmpty_eq_true_iff]
    refine ⟨fun hnone r0 hrlen => ?_, fun hall r0 hmem => ?_⟩
    · let out := runDrvB drv r0
      have hout_len : out.length = col := by have := length_runDrvB drv r0 (by omega); dsimp only [out]; omega
      cases hbit : out.getD (col - 1) false with
      | false =>
        cases b with
        | false => rfl
        | true =>
          have hsp := split_last_elem out (by omega)
          rw [hout_len, hbit] at hsp
          let p := out.take (col - 1)
          have hp_len : p.length = col - 1 := by dsimp only [p]; rw [List.length_take, hout_len]; omega
          have hbad : out ∈ (allBoolListsB (col - 1)).map (fun q => q ++ [!true]) :=
            List.mem_map.mpr ⟨p, mem_allBoolListsB_iff.mpr hp_len, hsp.symm⟩
          exact False.elim (hnone r0 ((mem_prePullB_iff drv _ r0).mpr ⟨out, hbad, by rw [hout_len]; exact hrlen, rfl⟩))
      | true =>
        cases b with
        | true => rfl
        | false =>
          have hsp := split_last_elem out (by omega)
          rw [hout_len, hbit] at hsp
          let p := out.take (col - 1)
          have hp_len : p.length = col - 1 := by dsimp only [p]; rw [List.length_take, hout_len]; omega
          have hbad : out ∈ (allBoolListsB (col - 1)).map (fun q => q ++ [!false]) :=
            List.mem_map.mpr ⟨p, mem_allBoolListsB_iff.mpr hp_len, hsp.symm⟩
          exact False.elim (hnone r0 ((mem_prePullB_iff drv _ r0).mpr ⟨out, hbad, by rw [hout_len]; exact hrlen, rfl⟩))
    · obtain ⟨t, ht, hrlen, hrun⟩ := (mem_prePullB_iff drv _ r0).mp hmem
      obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp ht
      have hp_len : p.length = col - 1 := mem_allBoolListsB_iff.mp hp_mem
      have ht_len : (p ++ [!b]).length = col := by rw [List.length_append, hp_len, List.length_singleton]; omega
      have hgot := hall r0 (by rw [hrlen, ht_len])
      rw [hrun, ← hp_len, getD_append_last p (!b)] at hgot
      cases b <;> nomatch hgot
  refine ⟨hiff, fun hcert m e hdr => ?_⟩
  have hall := hiff.mp hcert
  let r0 := rowAt e (m + 1) (col + drv.length)
  have h1 := hall r0 (length_rowAt e (col + drv.length) (m + 1))
  have h2 := runDrvB_rowAt drv e col (m + 1) (fun i hi => by rw [show m + 1 - 1 = m by omega]; exact hdr i hi)
  dsimp only [r0] at h1
  rw [h2, rowAt_getD_b (e + drv.length) col (col - 1) (m + 1) (by omega),
      show m + 1 + (((col - 1 : Nat) : Int)) = m + (col : Int) by omega] at h1
  exact h1

/-! ### 2. Truncated Preimage Soundness, Length-7 Minimality, Leapfrog, & `(001)^8` Shields -/

private theorem mem_dedupRowsB {x : List Bool} : forall {ys : List (List Bool)}, x ∈ ys -> x ∈ dedupRowsB ys
  | [], hx => nomatch hx
  | y :: ys, hx => by
    dsimp only [dedupRowsB]
    cases hx with
    | head =>
      by_cases hm : x ∈ dedupRowsB ys
      · rw [decide_eq_true hm]; exact hm
      · rw [decide_eq_false hm]; exact List.mem_cons_self
    | tail _ hxt =>
      have ih := mem_dedupRowsB hxt
      by_cases hm : y ∈ dedupRowsB ys
      · rw [decide_eq_true hm]; exact ih
      · rw [decide_eq_false hm]; exact List.mem_cons_of_mem _ ih

private theorem stepRow_takeB : forall (w : Nat) (l : Bool) (row : List Bool),
    (stepRow l row).take w = stepRow l (row.take (w + 1))
  | 0, _, [] => rfl
  | 0, _, [_] => rfl
  | 0, _, _ :: _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | _ + 1, _, [_] => rfl
  | w + 1, l, a :: b :: rest => by
    dsimp only [stepRow, List.take]; rw [stepRow_takeB w a (b :: rest)]; rfl

private theorem take_take_eq : forall (a b : Nat) (xs : List Bool), (xs.take a).take b = xs.take (min b a)
  | 0, b, _ => by rw [show min b 0 = 0 by omega]; exact List.take_nil
  | _ + 1, 0, _ => by rw [show min 0 (_ + 1) = 0 by omega]; rfl
  | _ + 1, _ + 1, [] => by simp only [List.take_nil]
  | a + 1, b + 1, x :: xs => by
    have hmin : min (b + 1) (a + 1) = min b a + 1 := by omega
    rw [hmin]; dsimp only [List.take]; rw [take_take_eq a b xs]

private theorem prePullTruncB_invariant (wCap : Nat) (hw : 1 ≤ wCap) :
    forall (ds : List Bool) (targets : List (List Bool)) (curRow : List Bool),
      (forall tgt : List Bool, tgt ∈ targets -> 1 ≤ tgt.length ∧ tgt.length ≤ wCap) ->
      ds.length + wCap ≤ curRow.length ->
      (exists tgt : List Bool, tgt ∈ targets ∧ (runDrvB ds curRow).take tgt.length = tgt) ->
      (exists t : List Bool, t ∈ prePullTruncB wCap ds targets ∧ 1 ≤ t.length ∧ t.length ≤ wCap ∧ curRow.take t.length = t)
  | [], targets, curRow, hts, _, ⟨tgt, htgt, htk⟩ =>
    ⟨tgt, htgt, (hts tgt htgt).1, (hts tgt htgt).2, htk⟩
  | c :: cs, targets, curRow, hts, hlen, ⟨tgt, htgt, htk⟩ => by
    dsimp only [runDrvB] at htk; rw [List.length_cons] at hlen
    have hsr_len := length_stepRowB c curRow (by omega)
    obtain ⟨t, ht_mem, ht1, htw, ht_tk⟩ :=
      prePullTruncB_invariant wCap hw cs targets (stepRow c curRow) hts (by omega) ⟨tgt, htgt, htk⟩
    let p := curRow.take (t.length + 1)
    have hp_len : p.length = t.length + 1 := by dsimp only [p]; rw [List.length_take]; omega
    have hp_step : stepRow c p = t := by dsimp only [p]; rw [← stepRow_takeB t.length c curRow, ht_tk]
    have hp_in_raw : p ∈ concatMapB (preStepB c) (prePullTruncB wCap cs targets) :=
      mem_concatMapB_iff.mpr ⟨t, ht_mem, (mem_preStepB_iff c t p).mpr ⟨hp_len, hp_step⟩⟩
    let p' := p.take wCap
    have hp'_mem : p' ∈ prePullTruncB wCap (c :: cs) targets :=
      mem_dedupRowsB (List.mem_map.mpr ⟨p, hp_in_raw, rfl⟩)
    have hp'_len : p'.length = min wCap (t.length + 1) := by dsimp only [p']; rw [List.length_take, hp_len]
    have hp'_tk : curRow.take p'.length = p' := by
      rw [hp'_len]; dsimp only [p', p]; rw [take_take_eq (t.length + 1) wCap curRow]
    exact ⟨p', hp'_mem, by omega, by omega, hp'_tk⟩

private theorem truncForceBit_forces_east (drv : List Bool) (wCap col : Nat) (b : Bool)
    (hcol : 1 ≤ col) (hw : col ≤ wCap) (hcert : truncForceBit drv wCap col b = true)
    (m : Int) (e : Nat) (hdr : forall i : Nat, i < drv.length -> cell (e + i) m = drv.getD i false) :
    cell (e + drv.length) (m + (col : Int)) = b := by
  dsimp only [truncForceBit] at hcert; rw [isEmpty_eq_true_iff] at hcert
  apply Classical.byContradiction; intro hne
  have hcell_nb : cell (e + drv.length) (m + (col : Int)) = !b := by cases hc : cell (e + drv.length) (m + (col : Int)) <;> cases b <;> simp_all
  let curRow := rowAt e (m + 1) (wCap + drv.length)
  have hout : runDrvB drv curRow = rowAt (e + drv.length) (m + 1) wCap :=
    runDrvB_rowAt drv e wCap (m + 1) (fun i hi => by rw [show m + 1 - 1 = m by omega]; exact hdr i hi)
  let out_col := rowAt (e + drv.length) (m + 1) col
  have hsp := split_last_elem out_col (by dsimp only [out_col]; rw [length_rowAt]; omega)
  have hlast : out_col.getD (out_col.length - 1) false = !b := by
    dsimp only [out_col]; rw [length_rowAt, rowAt_getD_b _ col (col - 1) (m + 1) (by omega),
      show m + 1 + (((col - 1 : Nat) : Int)) = m + (col : Int) by omega]; exact hcell_nb
  rw [hlast] at hsp
  let pfx := out_col.take (out_col.length - 1)
  have hpfx_len : pfx.length = col - 1 := by dsimp only [pfx, out_col]; rw [List.length_take, length_rowAt]; omega
  let badTargets := (allBoolListsB (col - 1)).map (fun p => p ++ [!b])
  have hout_in_bad : out_col ∈ badTargets :=
    List.mem_map.mpr ⟨pfx, mem_allBoolListsB_iff.mpr hpfx_len, hsp.symm⟩
  have hts_len : forall tgt : List Bool, tgt ∈ badTargets -> 1 ≤ tgt.length ∧ tgt.length ≤ wCap := by
    intro tgt ht; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    have hpl := mem_allBoolListsB_iff.mp hp; rw [List.length_append, hpl, List.length_singleton]; exact ⟨by omega, by omega⟩
  have htk_out : (runDrvB drv curRow).take out_col.length = out_col := by
    rw [hout]; dsimp only [out_col]; rw [length_rowAt]
    have hrow_tk : forall (t : Nat) (k n : Nat) (q : Int), k ≤ n -> (rowAt t q n).take k = rowAt t q k := by
      intro t k; induction k with
      | zero => intro _ _ _; rfl
      | succ k' ih => intro n q hkn; cases n with | zero => omega | succ n' => dsimp only [rowAt, List.take]; rw [ih n' (q + 1) (by omega)]
    exact hrow_tk (e + drv.length) col wCap (m + 1) hw
  obtain ⟨t, ht_mem, _, _, _⟩ := prePullTruncB_invariant wCap (by omega) drv badTargets curRow hts_len
    (by dsimp only [curRow]; rw [length_rowAt]; omega) ⟨out_col, hout_in_bad, htk_out⟩
  exact hcert t ht_mem

def allNonemptyWordsUpTo6 : List (List Bool) :=
  allBoolListsB 1 ++ allBoolListsB 2 ++ allBoolListsB 3 ++ allBoolListsB 4 ++ allBoolListsB 5 ++ allBoolListsB 6

def repeatWord (w : List Bool) : Nat -> List Bool
  | 0 => []
  | k + 1 => w ++ repeatWord w k

private theorem no_forcer_len_le_6 :
    allNonemptyWordsUpTo6.all (fun drv => !exactForceBit drv 1 false && !exactForceBit drv 1 true) = true := by decide

private theorem seven_and_leapfrog_and_001_certs :
    exactForceBit [false, true, true, false, false, false, false] 1 true = true ∧
    exactForceBit [false, true, true, false, false, false, true] 1 false = true ∧
    exactForceBit [true, true, true, true, true, true, true, false, false] 2 false = true ∧
    exactForceBit [true, true, true, true, true, true, true, false, false] 1 false = false ∧
    exactForceBit [true, true, true, true, true, true, true, false, false] 1 true = false ∧
    truncForceBit (repeatWord [false, false, true] 8) 12 1 false = true := by decide

private theorem list_all_memB {α : Type} {p : α -> Bool} : forall {xs : List α} {x : α},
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
      | tail _ hxt => exact list_all_memB hall hxt

private theorem leapfrog_and_001_examples :
    (exactForceBit [true, true, true, true, true, true, true, false, false] 1 false = false ∧
     exactForceBit [true, true, true, true, true, true, true, false, false] 1 true = false ∧
     forall (m : Int) (e : Nat),
       (forall i : Nat, i < 9 -> cell (e + i) m = ([true, true, true, true, true, true, true, false, false]).getD i false) ->
       cell (e + 9) (m + 2) = false) ∧
    (forall (m : Int) (e : Nat),
      (forall i : Nat, i < 24 -> cell (e + i) m = (repeatWord [false, false, true] 8).getD i false) ->
      cell (e + 24) (m + 1) = false) := by
  obtain ⟨_, _, hleap2, hleap10, hleap11, hc001⟩ := seven_and_leapfrog_and_001_certs
  refine ⟨⟨hleap10, hleap11, fun m e hdr => ?_⟩, fun m e hdr => ?_⟩
  · exact (border_forcing_certificate_iff [true, true, true, true, true, true, true, false, false] 2 false (by decide)).2 hleap2 m e hdr
  · have hlen24 : (repeatWord [false, false, true] 8).length = 24 := rfl
    have hf := truncForceBit_forces_east (repeatWord [false, false, true] 8) 12 1 false (by decide) (by decide) hc001 m e
      (by rw [hlen24]; exact hdr)
    rwa [hlen24] at hf

/-- Sharp length-7 border-forcing minimality (`shortest_border_forcer_seven`): (1) no border word
`drv` of length `1 <= drv.length <= 6` forces column `1` (`exactForceBit drv 1 b = false`); and
(2) at length `7`, `[false, true, true, false, false, false, b]` forces `cell (e + 7) (m + 1) = !b`
on every column `m : Int`. -/
theorem shortest_border_forcer_seven :
    (forall (drv : List Bool) (b : Bool), 1 ≤ drv.length -> drv.length ≤ 6 -> exactForceBit drv 1 b = false) ∧
    (forall (b : Bool) (m : Int) (e : Nat),
      (forall i : Nat, i < 7 -> cell (e + i) m = ([false, true, true, false, false, false, b]).getD i false) ->
      cell (e + 7) (m + 1) = !b) := by
  obtain ⟨hc70, hc71, _, _, _, _⟩ := seven_and_leapfrog_and_001_certs
  refine ⟨fun drv b h1 h6 => ?_, fun b m e hdr => ?_⟩
  · have hmem : drv ∈ allNonemptyWordsUpTo6 := by
      dsimp only [allNonemptyWordsUpTo6]
      rcases (by omega : drv.length = 1 ∨ drv.length = 2 ∨ drv.length = 3 ∨ drv.length = 4 ∨ drv.length = 5 ∨ drv.length = 6) with l1 | l2 | l3 | l4 | l5 | l6
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (mem_allBoolListsB_iff.mpr l1)))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_allBoolListsB_iff.mpr l2)))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_allBoolListsB_iff.mpr l3))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (mem_allBoolListsB_iff.mpr l4)))
      · exact List.mem_append_left _ (List.mem_append_right _ (mem_allBoolListsB_iff.mpr l5))
      · exact List.mem_append_right _ (mem_allBoolListsB_iff.mpr l6)
    have hall := list_all_memB (p := fun d => !exactForceBit d 1 false && !exactForceBit d 1 true) no_forcer_len_le_6 hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hall
    cases b with | false => exact hall.1 | true => exact hall.2
  · cases b with
    | false => exact (border_forcing_certificate_iff [false, true, true, false, false, false, false] 1 true (by decide)).2 hc70 m e hdr
    | true => exact (border_forcing_certificate_iff [false, true, true, false, false, false, true] 1 false (by decide)).2 hc71 m e hdr

/-! ### 3. Hamming-Weight-2 Ignition Infinite Eastern Shield (`0110000 ++ 0^{9 * j}`) -/

private theorem black_stays_col (m : Int) (b n : Nat)
    (hc : forall i : Nat, i < n -> cell (b + i) m = false) (h1 : cell b (m + 1) = true) :
    forall i : Nat, i ≤ n -> cell (b + i) (m + 1) = true
  | 0, _ => by rw [Nat.add_zero]; exact h1
  | i + 1, hi => by
    have ih := black_stays_col m b n hc h1 i (by omega)
    rw [show b + (i + 1) = (b + i) + 1 by omega]
    show rule (cell (b + i) (m + 1 - 1)) (cell (b + i) (m + 1)) (cell (b + i) (m + 1 + 1)) = true
    rw [show m + 1 - 1 = m by omega, hc i (by omega), ih]; rfl

def ignitionShieldWord (j : Nat) : List Bool :=
  [false, true, true, false, false, false, false] ++ List.replicate (9 * j) false

private theorem getD_append_leftB {xs ys : List Bool} {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i false = xs.getD i false := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i' => rw [List.length_cons] at hi; exact ih (by omega)

private theorem getD_append_rightB {xs ys : List Bool} {i : Nat} (hi : xs.length ≤ i) :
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

private theorem getD_rep_falseB : forall (k i : Nat), i < k -> (List.replicate k false).getD i false = false
  | 0, _, h => nomatch h
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, h => getD_rep_falseB k i (by omega)

/-- Hamming-weight-2 infinite eastern shield (`two_black_ignition_infinite_shield`): for every
spatial column `m : Int`, start time `e : Nat`, and shield half-width `j : Nat`, if column `m`
displays `ignitionShieldWord j` (`[false, true, true, false, false, false, false] ++ replicate (9 * j) false`,
containing only 2 black cells regardless of `j`), then at time `e + 7 + 9 * j` columns
`m + 1 .. m + 2 * j + 1` equal `true :: wbPattern j`. -/
theorem two_black_ignition_infinite_shield (m : Int) (e j : Nat)
    (hdr : forall i : Nat, i < 7 + 9 * j -> cell (e + i) m = (ignitionShieldWord j).getD i false) :
    rowAt (e + 7 + 9 * j) (m + 1) (2 * j + 1) = true :: wbPattern j := by
  have hign : cell (e + 7) (m + 1) = true :=
    shortest_border_forcer_seven.2 false m e (fun i hi => by
      have h := hdr i (by omega)
      dsimp only [ignitionShieldWord] at h
      rwa [getD_append_leftB (hi : i < ([false, true, true, false, false, false, false]).length)] at h)
  have hwhite_tail : forall s : Nat, s < 9 * j -> cell (e + 7 + s) m = false := by
    intro s hs
    have h := hdr (7 + s) (by omega)
    rw [show e + (7 + s) = e + 7 + s by omega] at h
    dsimp only [ignitionShieldWord] at h
    have hlen7 : ([false, true, true, false, false, false, false] : List Bool).length = 7 := rfl
    rw [getD_append_rightB (by rw [hlen7]; omega), hlen7, show 7 + s - 7 = s by omega, getD_rep_falseB (9 * j) s hs] at h
    exact h
  have hstays := black_stays_col m (e + 7) (9 * j) hwhite_tail hign
  have hcol1_end : cell (e + 7 + 9 * j) (m + 1) = true := hstays (9 * j) (Nat.le_refl _)
  have hsh : forall i : Nat, 1 ≤ i -> i ≤ j ->
      cell (e + 7 + 9 * j) ((m + 2) + 2 * (i : Int) - 2) = false ∧
      cell (e + 7 + 9 * j) ((m + 2) + 2 * (i : Int) - 1) = true := by
    intro i hi1 hij
    have h := black_shield (m + 1) j (e + 7) (fun s hs => hstays s (by omega)) i hi1 hij
    have e1 : (m + 1) + 2 * (i : Int) - 1 = (m + 2) + 2 * (i : Int) - 2 := by omega
    have e2 : (m + 1) + 2 * (i : Int) = (m + 2) + 2 * (i : Int) - 1 := by omega
    rw [← e1, ← e2]; exact h
  have hwb := rowAt_wb (e + 7 + 9 * j) (m + 2) j hsh
  have hcons : rowAt (e + 7 + 9 * j) (m + 1) (2 * j + 1) = cell (e + 7 + 9 * j) (m + 1) :: rowAt (e + 7 + 9 * j) (m + 1 + 1) (2 * j) := rfl
  rw [hcons, hcol1_end, show m + 1 + 1 = m + 2 by omega, hwb]

/-! ### 4 & 5. Universal `1^r + L <= 6` Spatial Period-Transfer Law & Center Exclusion (`r >= 45`) -/

def detCheckB (u : List Bool) (j0 : Nat) : Bool :=
  let rem := u.length + 10 - 2 * j0
  let ref := traceCol1 (drv u) (wbPattern j0 ++ List.replicate rem false)
  decide (2 * j0 ≤ u.length + 10) &&
  (allBoolListsB rem).all (fun tail => traceCol1 (drv u) (wbPattern j0 ++ tail) == ref)

def colTraceAt (m : Int) (e : Nat) : Nat -> List Bool
  | 0 => [cell e (m + 1)]
  | n + 1 => cell e (m + 1) :: colTraceAt m (e + 1) n

private theorem colTraceAt_getD (m : Int) : forall (n e s : Nat),
    s ≤ n -> (colTraceAt m e n).getD s false = cell (e + s) (m + 1)
  | 0, e, s, h => by rw [show s = 0 by omega, Nat.add_zero]; rfl
  | _ + 1, e, 0, _ => by rw [Nat.add_zero]; rfl
  | n + 1, e, s + 1, h => by
    have hd : (cell e (m + 1) :: colTraceAt m (e + 1) n).getD (s + 1) false = (colTraceAt m (e + 1) n).getD s false := rfl
    dsimp only [colTraceAt]; rw [hd, colTraceAt_getD m n (e + 1) s (by omega), show e + 1 + s = e + (s + 1) by omega]

private theorem headD_rowAt_col (e n : Nat) (p : Int) :
    (rowAt e p (n + 1)).headD false = cell e p := rfl

private theorem traceCol1_rowAt_col (m : Int) : forall (ds : List Bool) (e : Nat),
    (forall i : Nat, i < ds.length -> cell (e + i) m = ds.getD i false) ->
    traceCol1 ds (rowAt e (m + 1) (ds.length + 1)) = colTraceAt m e ds.length
  | [], _, _ => rfl
  | c :: cs, e, hdr => by
    dsimp only [traceCol1]; rw [List.length_cons, headD_rowAt_col e (cs.length + 1) (m + 1)]
    have hc0 : cell e m = c := by simpa using hdr 0 (Nat.succ_pos _)
    have hsr : stepRow c (rowAt e (m + 1) (cs.length + 1 + 1)) = rowAt (e + 1) (m + 1) (cs.length + 1) := by
      have h := stepRow_rowAt e (cs.length + 1) (m + 1)
      rwa [show m + 1 - 1 = m by omega, hc0] at h
    have ih := traceCol1_rowAt_col m cs (e + 1) (fun i hi => by
      have h := hdr (i + 1) (Nat.succ_lt_succ hi)
      rwa [show e + (i + 1) = e + 1 + i by omega] at h)
    rw [hsr, ih]; rfl

private theorem periodic_mulB {f : Nat -> Bool} {T P : Nat} (hper : forall t : Nat, T ≤ t -> f (t + P) = f t) :
    forall (k t : Nat), T ≤ t -> f (t + k * P) = f t
  | 0, _, _ => by rw [Nat.zero_mul, Nat.add_zero]
  | k + 1, t, ht => by
    rw [show t + (k + 1) * P = (t + k * P) + P by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc],
        hper (t + k * P) (by omega), periodic_mulB hper k t ht]

private theorem periodic_blocks_col (m : Int) (B P : Nat) (hP : 0 < P) (g : Nat -> Bool)
    (hg : forall k s : Nat, s < P -> cell (B + k * P + s) (m + 1) = g s) :
    EventuallyPeriodic (fun t => cell t (m + 1)) := by
  refine ⟨B, P, hP, fun t ht => ?_⟩
  have hdiv := Nat.div_add_mod (t - B) P; rw [Nat.mul_comm P ((t - B) / P)] at hdiv
  have hmod := Nat.mod_lt (t - B) hP
  let q := (t - B) / P
  let rm := (t - B) % P
  have ht1 : t = B + q * P + rm := by dsimp only [q, rm]; omega
  have ht2 : t + P = B + (q + 1) * P + rm := by rw [Nat.add_mul, Nat.one_mul]; dsimp only [q, rm]; omega
  show cell (t + P) (m + 1) = cell t (m + 1); rw [ht2, hg (q + 1) rm hmod, ht1, hg q rm hmod]

private theorem black_run_block_transfers_period (m : Int) (u : List Bool) (j0 : Nat)
    (hdet : detCheckB u j0 = true)
    (T r t1 : Nat) (hper : forall t : Nat, T ≤ t -> cell (t + (r + u.length)) m = cell t m)
    (ht1 : T ≤ t1) (hr9 : 9 ≤ r) (hrj : 9 * j0 ≤ r)
    (hrun : forall s : Nat, s < r -> cell (t1 + s) m = true)
    (hu : forall i : Nat, i < u.length -> cell (t1 + r + i) m = u.getD i false) :
    EventuallyPeriodic (fun t => cell t (m + 1)) := by
  simp only [detCheckB, Bool.and_eq_true, decide_eq_true_eq] at hdet
  rcases hdet with ⟨hj0_le, hall_det⟩
  let P := r + u.length
  have hP : 0 < P := by dsimp only [P]; omega
  have hperk := periodic_mulB (f := fun t => cell t m) hper
  have hblack : forall k s : Nat, s < r -> cell (t1 + k * P + s) m = true := by
    intro k s hs; have h := hperk k (t1 + s) (by omega)
    rw [show (t1 + s) + k * P = t1 + k * P + s by omega] at h; rw [h]; exact hrun s hs
  have hublock : forall k i : Nat, i < u.length -> cell (t1 + r + k * P + i) m = u.getD i false := by
    intro k i hi; have h := hperk k (t1 + r + i) (by omega)
    rw [show (t1 + r + i) + k * P = t1 + r + k * P + i by omega] at h; rw [h]; exact hu i hi
  have hdrv_len : (drv u).length = u.length + 9 := by dsimp only [drv]; rw [List.length_append, List.length_replicate]
  have hdrv : forall k i : Nat, i < (drv u).length -> cell (t1 + r + k * P + i) m = (drv u).getD i false := by
    intro k i hi; rw [hdrv_len] at hi
    by_cases hiu : i < u.length
    · rw [hublock k i hiu]; dsimp only [drv]; rw [getD_append_leftB hiu]
    · have hb := hblack (k + 1) (i - u.length) (by omega)
      rw [show t1 + (k + 1) * P + (i - u.length) = t1 + r + k * P + i by dsimp only [P]; rw [Nat.add_mul, Nat.one_mul]; omega] at hb
      rw [hb, getD_drv_black u i (by omega) hi]
  have hrow_wb : forall k : Nat, rowAt (t1 + r + k * P) (m + 1) (2 * j0) = wbPattern j0 := by
    intro k; apply rowAt_wb; intro i hi1 hij
    have hsh := black_shield m j0 (t1 + k * P + (r - 9 * j0)) (fun s hs => by
      have h := hblack k (r - 9 * j0 + s) (by omega)
      rwa [show t1 + k * P + (r - 9 * j0 + s) = t1 + k * P + (r - 9 * j0) + s by omega] at h) i hi1 hij
    rw [show t1 + k * P + (r - 9 * j0) + 9 * j0 = t1 + r + k * P by omega] at hsh
    have e1 : m + 2 * (i : Int) - 1 = (m + 1) + 2 * (i : Int) - 2 := by omega
    have e2 : m + 2 * (i : Int) = (m + 1) + 2 * (i : Int) - 1 := by omega
    rw [← e1, ← e2]; exact hsh
  let rem := u.length + 10 - 2 * j0
  let refTr := traceCol1 (drv u) (wbPattern j0 ++ List.replicate rem false)
  have htrace : forall k : Nat, colTraceAt m (t1 + r + k * P) (drv u).length = refTr := by
    intro k
    rw [← traceCol1_rowAt_col m (drv u) (t1 + r + k * P) (hdrv k)]
    have hlen : (drv u).length + 1 = 2 * j0 + rem := by dsimp only [rem]; omega
    rw [hlen, rowAt_split (t1 + r + k * P) (2 * j0) rem (m + 1), hrow_wb k]
    let tail := rowAt (t1 + r + k * P) ((m + 1) + ((2 * j0 : Nat) : Int)) rem
    have hmem : tail ∈ allBoolListsB rem := mem_allBoolListsB_iff.mpr (length_rowAt _ rem _)
    have heq := list_all_memB hall_det hmem
    simp only [beq_iff_eq] at heq; exact heq
  let g_east : Nat -> Bool := fun s => if s ≤ (drv u).length then refTr.getD s false else false
  refine periodic_blocks_col m (t1 + r) P hP g_east (fun k s hs => ?_)
  rw [show (t1 + r) + k * P + s = t1 + r + k * P + s by omega]
  dsimp only [g_east]
  by_cases hs_le : s ≤ (drv u).length
  · have hite : (if s ≤ (drv u).length then refTr.getD s false else false) = refTr.getD s false := by
      split
      · rfl
      · next hn => exact absurd hs_le hn
    rw [hite, ← colTraceAt_getD m (drv u).length (t1 + r + k * P) s hs_le, htrace k]
  · have hite : (if s ≤ (drv u).length then refTr.getD s false else false) = false := by
      split
      · next h => exact absurd h hs_le
      · rfl
    rw [hite]
    have hsh1 := black_shield m 1 (t1 + r + k * P + s - 9) (fun s' hs' => by
      have hb := hblack (k + 1) (s - u.length - 9 + s') (by dsimp only [P] at hs; omega)
      rwa [show t1 + (k + 1) * P + (s - u.length - 9 + s') = (t1 + r + k * P + s - 9) + s' by
            dsimp only [P]; rw [Nat.add_mul, Nat.one_mul]; omega] at hb) 1 (Nat.le_refl 1) (Nat.le_refl 1)
    have h1 := hsh1.1
    rwa [show (t1 + r + k * P + s - 9) + 9 * 1 = t1 + r + k * P + s by omega,
         show m + 2 * ((1 : Nat) : Int) - 1 = m + 1 by omega] at h1

def blackSpecsChunk1 : List (List Bool × Nat) := [
  ([false], 5),
  ([false, false], 5),
  ([false, false, false], 5),
  ([false, true, false], 5),
  ([false, false, false, false], 5),
  ([false, false, true, false], 5),
  ([false, true, false, false], 5),
  ([false, true, true, false], 5)
]
def blackSpecsChunk2 : List (List Bool × Nat) := [
  ([false, false, false, false, false], 5),
  ([false, false, false, true, false], 5),
  ([false, false, true, false, false], 5),
  ([false, false, true, true, false], 5),
  ([false, true, false, false, false], 5),
  ([false, true, false, true, false], 5),
  ([false, true, true, false, false], 5),
  ([false, true, true, true, false], 5)
]
def blackSpecsChunk3 : List (List Bool × Nat) := [
  ([false, false, false, false, false, false], 5),
  ([false, false, false, false, true, false], 5),
  ([false, false, false, true, false, false], 5),
  ([false, false, false, true, true, false], 5),
  ([false, false, true, false, false, false], 5),
  ([false, false, true, false, true, false], 5),
  ([false, false, true, true, false, false], 5),
  ([false, false, true, true, true, false], 5)
]
def blackSpecsChunk4 : List (List Bool × Nat) := [
  ([false, true, false, false, false, false], 5),
  ([false, true, false, false, true, false], 5),
  ([false, true, false, true, false, false], 5),
  ([false, true, false, true, true, false], 5),
  ([false, true, true, false, false, false], 5),
  ([false, true, true, false, true, false], 5),
  ([false, true, true, true, false, false], 5),
  ([false, true, true, true, true, false], 5)
]
def all32BlackSpecs : List (List Bool × Nat) :=
  blackSpecsChunk1 ++ blackSpecsChunk2 ++ blackSpecsChunk3 ++ blackSpecsChunk4

def allZeroBoundedBlocks6 : List (List Bool) :=
  [[false]] ++
  (allBoolListsB 0).map (fun d => [false] ++ d ++ [false]) ++
  (allBoolListsB 1).map (fun d => [false] ++ d ++ [false]) ++
  (allBoolListsB 2).map (fun d => [false] ++ d ++ [false]) ++
  (allBoolListsB 3).map (fun d => [false] ++ d ++ [false]) ++
  (allBoolListsB 4).map (fun d => [false] ++ d ++ [false])

private theorem all_appendB {α : Type} (p : α -> Bool) : forall (xs ys : List α),
    (xs ++ ys).all p = (xs.all p && ys.all p)
  | [], _ => rfl
  | x :: xs, ys => by dsimp only [List.cons_append, List.all]; rw [all_appendB p xs ys, Bool.and_assoc]

private theorem black_chunk1_ok : blackSpecsChunk1.all (fun p => detCheckB p.1 p.2 && decide (9 * p.2 ≤ 45)) = true := by decide
private theorem black_chunk2_ok : blackSpecsChunk2.all (fun p => detCheckB p.1 p.2 && decide (9 * p.2 ≤ 45)) = true := by decide
private theorem black_chunk3_ok : blackSpecsChunk3.all (fun p => detCheckB p.1 p.2 && decide (9 * p.2 ≤ 45)) = true := by decide
private theorem black_chunk4_ok : blackSpecsChunk4.all (fun p => detCheckB p.1 p.2 && decide (9 * p.2 ≤ 45)) = true := by decide
private theorem all32_black_verified :
    all32BlackSpecs.all (fun p => detCheckB p.1 p.2 && decide (9 * p.2 ≤ 45)) = true := by
  dsimp only [all32BlackSpecs]
  rw [all_appendB, all_appendB, all_appendB, black_chunk1_ok, black_chunk2_ok, black_chunk3_ok, black_chunk4_ok]; rfl

private theorem all_zero6_covered :
    allZeroBoundedBlocks6.all (fun u => decide (u ∈ all32BlackSpecs.map Prod.fst)) = true := by decide

private theorem mem_allZeroBoundedBlocks6 (u : List Bool)
    (h1 : 1 ≤ u.length) (h6 : u.length ≤ 6)
    (hfirst : u.getD 0 false = false) (hlast : u.getD (u.length - 1) false = false) :
    u ∈ allZeroBoundedBlocks6 := by
  cases u with
  | nil => nomatch h1
  | cons b0 tail =>
    dsimp only [List.getD] at hfirst; subst hfirst
    cases tail with
    | nil => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))))
    | cons b1 rest =>
      have hsp := split_last_elem (b1 :: rest) (by rw [List.length_cons]; omega)
      have htl_last : (b1 :: rest).getD ((b1 :: rest).length - 1) false = false := by
        rw [List.length_cons] at hlast; exact hlast
      rw [htl_last] at hsp
      let mid := (b1 :: rest).take ((b1 :: rest).length - 1)
      have hmid_len : mid.length = rest.length := by dsimp only [mid]; rw [List.length_take, List.length_cons]; omega
      have hrest_le : rest.length ≤ 4 := by rw [List.length_cons, List.length_cons] at h6; omega
      have hu_eq : (false :: b1 :: rest) = [false] ++ mid ++ [false] := congrArg (false :: ·) hsp
      rw [hu_eq]; dsimp only [allZeroBoundedBlocks6]
      have hm : forall k : Nat, mid.length = k -> mid ∈ allBoolListsB k := fun _ hk => mem_allBoolListsB_iff.mpr hk
      rcases (by omega : rest.length = 0 ∨ rest.length = 1 ∨ rest.length = 2 ∨ rest.length = 3 ∨ rest.length = 4) with l0 | l1 | l2 | l3 | l4
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨mid, hm 0 (hmid_len.trans l0), rfl⟩)))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨mid, hm 1 (hmid_len.trans l1), rfl⟩))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨mid, hm 2 (hmid_len.trans l2), rfl⟩)))
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨mid, hm 3 (hmid_len.trans l3), rfl⟩))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨mid, hm 4 (hmid_len.trans l4), rfl⟩)

private def readSliceB (f : Nat -> Bool) : Nat -> Nat -> List Bool
  | _, 0 => []
  | s, n + 1 => f s :: readSliceB f (s + 1) n

private theorem readSliceB_len (f : Nat -> Bool) : forall (s n : Nat), (readSliceB f s n).length = n
  | _, 0 => rfl
  | s, n + 1 => by dsimp only [readSliceB]; rw [List.length_cons, readSliceB_len f (s + 1) n]

private theorem readSliceB_getD (f : Nat -> Bool) : forall (s n i : Nat),
    i < n -> (readSliceB f s n).getD i false = f (s + i)
  | _, 0, _, h => nomatch h
  | s, _ + 1, 0, _ => by rw [Nat.add_zero]; rfl
  | s, n + 1, i + 1, h => by
    have hd : (f s :: readSliceB f (s + 1) n).getD (i + 1) false = (readSliceB f (s + 1) n).getD i false := rfl
    dsimp only [readSliceB]; rw [hd, readSliceB_getD f (s + 1) n i (by omega), show s + 1 + i = s + (i + 1) by omega]

private theorem first_and_last_false_in_window (g : Nat -> Bool) :
    forall L : Nat, (forall j : Nat, j < L -> g j = true) ∨
      (exists j1 j2 : Nat, j1 ≤ j2 ∧ j2 < L ∧ g j1 = false ∧ g j2 = false ∧
        (forall i : Nat, i < j1 -> g i = true) ∧
        (forall i : Nat, j2 < i -> i < L -> g i = true))
  | 0 => Or.inl (fun _ h => nomatch h)
  | L + 1 => by
    rcases first_and_last_false_in_window g L with hall1 | ⟨j1, j2, hj12, hj2L, hg1, hg2, hpre, hsuf⟩
    · cases hgL : g L with
      | true =>
        refine Or.inl (fun j hj => ?_)
        by_cases hjL : j = L
        · subst hjL; exact hgL
        · exact hall1 j (by omega)
      | false =>
        exact Or.inr ⟨L, L, Nat.le_refl L, Nat.lt_succ_self L, hgL, hgL, hall1, fun _ hi1 hi2 => by omega⟩
    · cases hgL : g L with
      | true =>
        refine Or.inr ⟨j1, j2, hj12, by omega, hg1, hg2, hpre, fun i hi1 hi2 => ?_⟩
        by_cases hiL : i = L
        · subst hiL; exact hgL
        · exact hsuf i hi1 (by omega)
      | false =>
        exact Or.inr ⟨j1, L, by omega, Nat.lt_succ_self L, hg1, hgL, hpre, fun _ hi1 hi2 => by omega⟩

/-- Universal `1^r + L <= 6` spatial period-transfer border law (`black_run_span_le_six_transfers_period_east`):
for every spatial column `m : Int`, transient `T : Nat`, black-run length `r >= 45`, remaining
window width `L <= 6`, and `t0 >= T`, if `cell (t0 + i) m = true` (`i < r`) and column `m` has
eventual period `r + L` from `T` onward, then column `m + 1` is also eventually periodic. -/
theorem black_run_span_le_six_transfers_period_east
    (m : Int) (T r L t0 : Nat) (hr : 45 ≤ r) (hL : L ≤ 6) (ht0 : T ≤ t0)
    (hblack : forall i : Nat, i < r -> cell (t0 + i) m = true)
    (hper : forall t : Nat, T ≤ t -> cell (t + (r + L)) m = cell t m) :
    EventuallyPeriodic (fun t => cell t (m + 1)) := by
  let P := r + L
  have hP_pos : 0 < P := by dsimp only [P]; omega
  have hperk := periodic_mulB (f := fun t => cell t m) hper
  rcases first_and_last_false_in_window (fun j => cell (t0 + r + j) m) L with hall1 | ⟨j1, j2, hj12, hj2L, hg1, hg2, hpre, hsuf⟩
  · -- Entire period `P = r + L` is `true`, so `black_shield m 1` forces `cell t (m + 1) = false` for all `t >= t0 + 9`:
    have hallP : forall s : Nat, s < P -> cell (t0 + s) m = true := by
      intro s hs
      by_cases hsr : s < r
      · exact hblack s hsr
      · have h := hall1 (s - r) (by dsimp only [P] at hs; omega)
        rwa [show t0 + r + (s - r) = t0 + s by omega] at h
    have hall_true : forall t : Nat, t0 ≤ t -> cell t m = true := by
      intro t ht
      have hdiv := Nat.div_add_mod (t - t0) P; rw [Nat.mul_comm P ((t - t0) / P)] at hdiv
      have hmod := Nat.mod_lt (t - t0) hP_pos
      let q := (t - t0) / P
      let rm := (t - t0) % P
      have hteq : t = (t0 + rm) + q * P := by dsimp only [q, rm]; omega
      rw [hteq, hperk q (t0 + rm) (by omega)]; exact hallP rm hmod
    have hconst_false : forall t : Nat, t0 + 9 ≤ t -> cell t (m + 1) = false := by
      intro t ht
      have hsh := (black_shield m 1 (t - 9) (fun s hs => hall_true (t - 9 + s) (by omega)) 1 (Nat.le_refl 1) (Nat.le_refl 1)).1
      rwa [show (t - 9) + 9 * 1 = t by omega, show m + 2 * ((1 : Nat) : Int) - 1 = m + 1 by omega] at hsh
    exact ⟨t0 + 9, 1, Nat.succ_pos 0, fun t ht => by dsimp only; rw [hconst_false (t + 1) (by omega), hconst_false t ht]⟩
  · -- Non-all-black window `[j1, j2]` trims to `u_trim` in `all32BlackSpecs` with cyclic black run `r_new >= r >= 45`:
    let L_trim := j2 - j1 + 1
    let u_trim := readSliceB (fun t => cell t m) (t0 + r + j1) L_trim
    have hu_len : u_trim.length = L_trim := readSliceB_len _ _ _
    have hu1 : 1 ≤ u_trim.length := by rw [hu_len]; dsimp only [L_trim]; omega
    have hu6 : u_trim.length ≤ 6 := by rw [hu_len]; dsimp only [L_trim]; omega
    have huf : u_trim.getD 0 false = false := by
      rw [readSliceB_getD _ (t0 + r + j1) L_trim 0 (by dsimp only [L_trim]; omega), Nat.add_zero]; exact hg1
    have hul : u_trim.getD (u_trim.length - 1) false = false := by
      rw [hu_len, readSliceB_getD _ (t0 + r + j1) L_trim (L_trim - 1) (by dsimp only [L_trim]; omega),
          show t0 + r + j1 + (L_trim - 1) = t0 + r + j2 by dsimp only [L_trim]; omega]; exact hg2
    have hmem0 := mem_allZeroBoundedBlocks6 u_trim hu1 hu6 huf hul
    have hin_map : u_trim ∈ all32BlackSpecs.map Prod.fst :=
      of_decide_eq_true (list_all_memB (p := fun w => decide (w ∈ all32BlackSpecs.map Prod.fst)) all_zero6_covered hmem0)
    obtain ⟨⟨u_sp, j0⟩, hsp_mem, rfl⟩ := List.mem_map.mp hin_map
    have hcert := list_all_memB (p := fun p => detCheckB p.1 p.2 && decide (9 * p.2 ≤ 45)) all32_black_verified hsp_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
    let t1 := t0 + r + j2 + 1
    let r_new := P - L_trim
    have hr_new : 45 ≤ r_new := by dsimp only [r_new, P, L_trim]; omega
    have hper_new : forall t : Nat, T ≤ t -> cell (t + (r_new + u_trim.length)) m = cell t m := by
      rw [hu_len, show r_new + L_trim = r + L by dsimp only [r_new, P, L_trim]; omega]; exact hper
    have hrun_new : forall i : Nat, i < r_new -> cell (t1 + i) m = true := by
      intro i hi
      by_cases h1 : j2 + 1 + i < L
      · have h := hsuf (j2 + 1 + i) (by omega) h1
        rwa [show t0 + r + (j2 + 1 + i) = t1 + i by dsimp only [t1]; omega] at h
      · by_cases h2 : j2 + 1 + i < L + r
        · let k := (j2 + 1 + i) - L
          have h := hper (t0 + k) (by omega)
          rw [show (t0 + k) + (r + L) = t1 + i by dsimp only [t1, k]; omega] at h
          rw [h]; exact hblack k (by omega)
        · let k := (j2 + 1 + i) - (L + r)
          have hk_lt : k < j1 := by dsimp only [k, r_new, P, L_trim] at *; omega
          have h := hper (t0 + r + k) (by omega)
          rw [show (t0 + r + k) + (r + L) = t1 + i by dsimp only [t1, k]; omega] at h
          rw [h]; exact hpre k hk_lt
    have hu_new : forall i : Nat, i < u_trim.length -> cell (t1 + r_new + i) m = u_trim.getD i false := by
      intro i hi
      have hi' : i < L_trim := by rwa [hu_len] at hi
      have hrd : u_trim.getD i false = cell (t0 + r + j1 + i) m := readSliceB_getD (fun t => cell t m) (t0 + r + j1) L_trim i hi'
      rw [hrd]
      have h := hper (t0 + r + j1 + i) (by omega)
      rwa [show (t0 + r + j1 + i) + (r + L) = t1 + r_new + i by dsimp only [t1, r_new, P, L_trim]; omega] at h
    exact black_run_block_transfers_period m u_trim j0 hcert.1 T r_new t1 hper_new
      (by dsimp only [t1]; omega) (by omega) (Nat.le_trans hcert.2 hr_new) hrun_new hu_new

/-- Unconditional black-run bounded-span period exclusion (`no_periodic_center_black_run_span_le_six`):
for every transient `T : Nat`, black-run length `r >= 45`, remaining window width `L <= 6`, and
`t0 >= T`, if `center (t0 + i) = true` for all `i < r`, then `center` cannot have eventual
period `r + L` from `T` onward. -/
theorem no_periodic_center_black_run_span_le_six
    (T r L t0 : Nat) (hr : 45 ≤ r) (hL : L ≤ 6) (ht0 : T ≤ t0)
    (hblack : forall i : Nat, i < r -> center (t0 + i) = true) :
    ¬ (forall t : Nat, T ≤ t -> center (t + (r + L)) = center t) := by
  intro hper
  have heast := black_run_span_le_six_transfers_period_east 0 T r L t0 hr hL ht0 hblack hper
  exact not_adjacent 0 ⟨T, r + L, by omega, hper⟩ heast

end Ruliology.CellularAutomata.Rule30BorderCertificates
