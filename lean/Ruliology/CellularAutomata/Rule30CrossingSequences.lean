module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# One-tape crossing sequences for Rule 30: cut conservation, Hennie splicing, and fooling-set bounds

This module develops Hennie crossing-sequence theory for deterministic one-tape Turing machines
(`Rule30Problem3.Machine`) and applies it across binary dyadic cuts of the input:

- `sum_crossings_le_steps`: across any `NoDup` list of cuts `bs`, total crossing count is bounded
  by `exactSteps t c` (and hence by `t`).
- `hennie_cut_and_paste_and_step_conservation`: two halting runs from `head <= b` with identical
  `crossingSeq` share the same halting side, splice onto `spliceCfg b c1 c2 true` and
  `spliceCfg b c2 c1 true` within `t1 + t2` steps, and conserve exact step sum.
- `init_prefix_agree_and_dyadic_splice`: inputs `>= 2 ^ (b + 1)` congruent mod `2 ^ (b + 1)` agree
  on `i <= b`, and `M.init (u1 + 2 ^ (b + 1) * v2)` equals the cut-`b` splice of `(u1, v1)` and `(u2, v2)`.
- `fooling_set_crossing_lower_bound`: any dyadic fooling set `pairs` across cut `b` whose runs
  cross `b` at most `L` times satisfies `pairs.length <= 2 * geomSum (M.q + 1) L`.
- `problem1_every_cut_residue_crossed_and_cut_product`: under `Problem1`, every residue block
  `[M_base, M_base + 2 ^ (b + 1))` (`M_base >= 2 ^ (b + 1)`) crosses cut `b`, and `bs.length`
  distinct cuts each crossed `L` times force `bs.length * L <= t`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30CrossingSequences
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3
/-! ### 0. Finite Combinatorial Helpers & Subset Pigeonhole -/

def sumNat : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumNat xs

def NoDup {α : Type} : List α -> Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDup xs

private theorem filter_neq_length_lt {α : Type} [DecidableEq α] :
    forall (xs : List α) (a : α), a ∈ xs ->
      (xs.filter (fun z => !(decide (z = a)))).length + 1 ≤ xs.length
  | [], _, h => nomatch h
  | x :: xs, a, h => by
    by_cases hxa : x = a
    · subst hxa
      simp only [List.filter, decide_true, Bool.not_true]
      have hle : (xs.filter (fun z => !decide (z = x))).length ≤ xs.length := List.length_filter_le _ _
      dsimp only [List.length]; omega
    · simp only [List.filter, decide_eq_false hxa, Bool.not_false]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hxa
      · have ih := filter_neq_length_lt xs a hmem
        dsimp only [List.length] at ih ⊢; omega

private theorem noDup_subset_length_le {α : Type} [DecidableEq α] :
    forall (us vs : List α), NoDup us -> (forall u, u ∈ us -> u ∈ vs) -> us.length ≤ vs.length
  | [], _, _, _ => Nat.zero_le _
  | a :: us, vs, ⟨hna, hnd⟩, hsub => by
    have ha : a ∈ vs := hsub a List.mem_cons_self
    have hsub' : forall u, u ∈ us -> u ∈ vs.filter (fun z => !decide (z = a)) := by
      intro u hu
      have huv : u ∈ vs := hsub u (List.mem_cons_of_mem a hu)
      have hne : u ≠ a := fun heq => hna (heq ▸ hu)
      exact List.mem_filter.mpr ⟨huv, by simp [hne]⟩
    have ih := noDup_subset_length_le us (vs.filter (fun z => !decide (z = a))) hnd hsub'
    have hlt := filter_neq_length_lt vs a ha
    dsimp only [List.length]; omega

private theorem noDup_map_of_inj_on {α β : Type} (f : α -> β) :
    forall {xs : List α}, NoDup xs ->
      (forall x y, x ∈ xs -> y ∈ xs -> f x = f y -> x = y) -> NoDup (xs.map f)
  | [], _, _ => trivial
  | x :: xs, ⟨hnx, hnd⟩, hinj => by
    refine ⟨?_, noDup_map_of_inj_on f hnd (fun a b ha hb => hinj a b (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    have hyx : y = x := hinj y x (List.mem_cons_of_mem x hy) List.mem_cons_self hfy
    exact hnx (hyx ▸ hy)

private theorem sumNat_add_map {α : Type} (f g : α -> Nat) :
    forall xs : List α, sumNat (xs.map f) + sumNat (xs.map g) = sumNat (xs.map (fun x => f x + g x))
  | [] => rfl
  | x :: xs => by simp only [List.map, sumNat, ← sumNat_add_map f g xs]; omega

private theorem sumNat_le_map {α : Type} (f g : α -> Nat) :
    forall {xs : List α}, (forall x, x ∈ xs -> f x ≤ g x) -> sumNat (xs.map f) ≤ sumNat (xs.map g)
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
    have h0 := h x List.mem_cons_self
    have ih := sumNat_le_map f g (fun z hz => h z (List.mem_cons_of_mem x hz))
    dsimp only [List.map, sumNat]; omega

private theorem sumNat_const {α : Type} (c : Nat) :
    forall xs : List α, sumNat (xs.map (fun _ => c)) = c * xs.length
  | [] => by simp [sumNat]
  | _ :: xs => by simp only [List.map, List.length, sumNat, sumNat_const c xs, Nat.mul_succ]; omega

theorem noDup_filter {α : Type} (q : α → Bool) : ∀ {l : List α}, NoDup l → NoDup (l.filter q)
  | [], _ => trivial
  | x :: xs, ⟨hx, hxs⟩ => by
    simp only [List.filter_cons]
    split
    · exact ⟨fun h => hx (List.mem_filter.1 h).1, noDup_filter q hxs⟩
    · exact noDup_filter q hxs

/-- Over a list, the entries above `L` contribute at least `L + 1` each. -/
theorem succ_mul_long_le_sumNat {α : Type} (g : α → Nat) (L : Nat) : ∀ l : List α,
    (L + 1) * (l.length - (l.filter fun p => decide (g p ≤ L)).length) ≤ sumNat (l.map g)
  | [] => by simp [sumNat]
  | x :: xs => by
    have ih := succ_mul_long_le_sumNat g L xs
    have hle := List.length_filter_le (fun p => decide (g p ≤ L)) xs
    simp only [List.filter_cons, List.map_cons, sumNat, List.length_cons]
    by_cases hx : g x ≤ L
    · simp only [decide_eq_true hx, ↓reduceIte, List.length_cons]
      rw [show xs.length + 1 - ((xs.filter fun p => decide (g p ≤ L)).length + 1) =
        xs.length - (xs.filter fun p => decide (g p ≤ L)).length by omega]; omega
    · simp only [decide_eq_false hx, Bool.false_eq_true, ↓reduceIte]
      rw [show xs.length + 1 - (xs.filter fun p => decide (g p ≤ L)).length =
        (xs.length - (xs.filter fun p => decide (g p ≤ L)).length) + 1 by omega, Nat.mul_add,
        Nat.mul_one]; omega

/-! ### 1. Forward Runner, Crossing Sequences, & Cut-Crossing Conservation -/

def runCfg {M : Machine} : Nat -> Cfg M -> Bool ⊕ Cfg M
  | 0, c => .inr c
  | t + 1, c =>
    match c.step with
    | .inl out => .inl out
    | .inr c' => runCfg t c'

def runSteps {M : Machine} : Nat -> Cfg M -> Option (Cfg M)
  | 0, c => some c
  | k + 1, c =>
    match c.step with
    | .inl _ => none
    | .inr c' => runSteps k c'

def exactSteps {M : Machine} : Nat -> Cfg M -> Nat
  | 0, _ => 0
  | t + 1, c =>
    match c.step with
    | .inl _ => 1
    | .inr c' => 1 + exactSteps t c'

def stepCrosses (b : Int) (h1 h2 : Int) : Bool :=
  decide ((h1 ≤ b ∧ b < h2) ∨ (b < h1 ∧ h2 ≤ b))

def crossingSeq {M : Machine} (b : Int) : Nat -> Cfg M -> List (Fin (M.q + 1))
  | 0, _ => []
  | t + 1, c =>
    match c.step with
    | .inl _ => []
    | .inr c' =>
      if stepCrosses b c.head c'.head then c'.state :: crossingSeq b t c'
      else crossingSeq b t c'

def lastActiveWest {M : Machine} (b : Int) : Nat -> Cfg M -> Bool
  | 0, c => decide (c.head ≤ b)
  | t + 1, c =>
    match c.step with
    | .inl _ => decide (c.head ≤ b)
    | .inr c' => lastActiveWest b t c'

private theorem runCfg_step_snoc {M : Machine} : forall (t : Nat) (c : Cfg M),
  runCfg (t + 1) c = (match runCfg t c with | .inl b => .inl b | .inr c' => runCfg 1 c')
  | 0, _ => rfl
  | t + 1, c => by
    dsimp only [runCfg]
    cases c.step with
    | inl b => rfl
    | inr c' => exact runCfg_step_snoc t c'

theorem run_eq_runCfg (M : Machine) (n : Nat) : forall t : Nat, M.run n t = runCfg t (M.init n)
  | 0 => rfl
  | t + 1 => by
    rw [Machine.run, run_eq_runCfg M n t, runCfg_step_snoc t (M.init n)]
    cases hrc : runCfg t (M.init n) with
    | inl b => rfl
    | inr c' => dsimp only [runCfg]; cases c'.step <;> rfl

private theorem halted_pos {M : Machine} {t : Nat} {c : Cfg M} {out : Bool}
    (h : runCfg t c = .inl out) : 1 ≤ t := by
  cases t with
  | zero => nomatch h
  | succ _ => omega

private theorem halted_pad {M : Machine} (b : Int) :
    forall {t : Nat} {c : Cfg M} {out : Bool}, runCfg t c = .inl out -> forall k : Nat,
      runCfg (t + k) c = .inl out ∧
      exactSteps (t + k) c = exactSteps t c ∧
      crossingSeq b (t + k) c = crossingSeq b t c ∧
      lastActiveWest b (t + k) c = lastActiveWest b t c
  | 0, _, _, h, _ => nomatch h
  | t + 1, c, out, h, k => by
    rw [show (t + 1) + k = (t + k) + 1 by omega]
    dsimp only [runCfg, exactSteps, crossingSeq, lastActiveWest] at h ⊢
    cases hs : c.step with
    | inl b0 =>
      rw [hs] at h; dsimp only at h ⊢
      exact ⟨h, rfl, rfl, rfl⟩
    | inr c' =>
      rw [hs] at h; dsimp only at h ⊢
      obtain ⟨h1, h2, h3, h4⟩ := halted_pad b h k
      exact ⟨h1, by rw [h2], by rw [h3], h4⟩

private theorem step_head_move_eq {M : Machine} {c c' : Cfg M} (hs : c.step = .inr c') :
    exists d : Move, c'.head = d.apply c.head := by
  dsimp only [Cfg.step] at hs
  cases hδ : M.δ c.state (c.tape c.head) with
  | inl _ => rw [hδ] at hs; nomatch hs
  | inr pad =>
    rcases pad with ⟨p, a, d⟩
    rw [hδ] at hs; injection hs with hc'
    exact ⟨d, by rw [← hc']⟩

private theorem stepCrosses_unique {b1 b2 h : Int} (d : Move)
    (h1 : stepCrosses b1 h (d.apply h) = true) (h2 : stepCrosses b2 h (d.apply h) = true) : b1 = b2 := by
  dsimp only [stepCrosses] at h1 h2
  rw [decide_eq_true_eq] at h1
  rw [decide_eq_true_eq] at h2
  cases d <;> dsimp only [Move.apply] at h1 h2 <;> omega

private theorem sum_stepCrosses_le_one (h : Int) (d : Move) :
    forall {bs : List Int}, NoDup bs ->
      sumNat (bs.map (fun b => if stepCrosses b h (d.apply h) then 1 else 0)) ≤ 1
  | [], _ => by simp [sumNat]
  | b0 :: bs, ⟨hnb, hnd⟩ => by
    dsimp only [List.map, sumNat]
    cases hc0 : stepCrosses b0 h (d.apply h)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact sum_stepCrosses_le_one h d hnd
    · simp only [↓reduceIte]
      have hzero : bs.map (fun b => if stepCrosses b h (d.apply h) then 1 else 0) = bs.map (fun _ => 0) := by
        apply List.map_congr_left; intro b hb
        cases hcb : stepCrosses b h (d.apply h)
        · rfl
        · exact absurd (stepCrosses_unique d hcb hc0 ▸ hb) hnb
      rw [hzero, sumNat_const, Nat.zero_mul]; omega

private theorem exactSteps_le {M : Machine} : forall (t : Nat) (c : Cfg M), exactSteps t c ≤ t
  | 0, _ => Nat.le_refl 0
  | t + 1, c => by
    dsimp only [exactSteps]
    cases c.step with
    | inl _ => dsimp only; omega
    | inr c' => have ih := exactSteps_le t c'; dsimp only; omega

/-- Cut-crossing conservation: across any `NoDup` list of tape cuts `bs`, the sum of crossing
counts over `t` steps from any configuration `c` is bounded by `exactSteps t c` (and hence by `t`). -/
theorem sum_crossings_le_steps {M : Machine} (bs : List Int) (hnd : NoDup bs) :
    forall (t : Nat) (c : Cfg M),
      sumNat (bs.map (fun b => (crossingSeq b t c).length)) ≤ exactSteps t c ∧
      exactSteps t c ≤ t
  | 0, c => by
    refine ⟨?_, Nat.le_refl 0⟩
    have hz : bs.map (fun b => (crossingSeq b 0 c).length) = bs.map (fun _ => 0) := rfl
    rw [hz, sumNat_const, Nat.zero_mul]; exact Nat.le_refl 0
  | t + 1, c => by
    refine ⟨?_, exactSteps_le (t + 1) c⟩
    dsimp only [crossingSeq, exactSteps]
    cases hs : c.step with
    | inl _ =>
      have hz : bs.map (fun b => ([] : List (Fin (M.q + 1))).length) = bs.map (fun _ => 0) := rfl
      rw [hz, sumNat_const, Nat.zero_mul]; dsimp only; omega
    | inr c' =>
      obtain ⟨d, hd⟩ := step_head_move_eq hs
      have ih := (sum_crossings_le_steps bs hnd t c').1
      have hsplit : bs.map (fun b => (if stepCrosses b c.head c'.head then c'.state :: crossingSeq b t c' else crossingSeq b t c').length) =
          bs.map (fun b => (if stepCrosses b c.head (d.apply c.head) then 1 else 0) + (crossingSeq b t c').length) := by
        apply List.map_congr_left; intro b _
        rw [hd]; cases stepCrosses b c.head (d.apply c.head) <;> simp <;> omega
      dsimp only
      change sumNat _ ≤ 1 + exactSteps t c'
      rw [hsplit, ← sumNat_add_map]
      have h1 := sum_stepCrosses_le_one c.head d hnd
      omega

/-! ### 2. Hennie Cut-and-Paste Splicing & Step-Time Conservation -/

def spliceTape {α : Type} (b : Int) (tW tE : Int -> α) (i : Int) : α :=
  if i ≤ b then tW i else tE i

def spliceCfg {M : Machine} (b : Int) (cW cE : Cfg M) (westActive : Bool) : Cfg M :=
  if westActive then
    { state := cW.state, head := cW.head, tape := spliceTape b cW.tape cE.tape }
  else
    { state := cE.state, head := cE.head, tape := spliceTape b cW.tape cE.tape }

private theorem runSteps_chain {M : Machine} (b : Int) :
    forall (k : Nat) (c0 c1 : Cfg M), runSteps k c0 = some c1 -> forall rem : Nat,
      runCfg (k + rem) c0 = runCfg rem c1 ∧
      exactSteps (k + rem) c0 = k + exactSteps rem c1 ∧
      crossingSeq b (k + rem) c0 = crossingSeq b k c0 ++ crossingSeq b rem c1 ∧
      (1 ≤ rem -> lastActiveWest b (k + rem) c0 = lastActiveWest b rem c1)
  | 0, c0, c1, hs, rem => by
    injection hs with heq; subst heq
    simp [Nat.zero_add, crossingSeq]
  | k + 1, c0, c1, hs, rem => by
    dsimp only [runSteps] at hs
    rw [show (k + 1) + rem = (k + rem) + 1 by omega]
    dsimp only [runCfg, exactSteps, crossingSeq, lastActiveWest]
    cases hst : c0.step with
    | inl _ => rw [hst] at hs; nomatch hs
    | inr c' =>
      rw [hst] at hs
      change runSteps k c' = some c1 at hs
      obtain ⟨h1, h2, h3, h4⟩ := runSteps_chain b k c' c1 hs rem
      refine ⟨h1, by change 1 + exactSteps (k + rem) c' = _; omega, ?_, h4⟩
      change (if stepCrosses b c0.head c'.head then c'.state :: crossingSeq b (k + rem) c' else crossingSeq b (k + rem) c') =
        (if stepCrosses b c0.head c'.head then c'.state :: crossingSeq b k c' else crossingSeq b k c') ++ crossingSeq b rem c1
      by_cases hsc : stepCrosses b c0.head c'.head = true <;> simp [hsc, h3]

private theorem west_excursion {M : Machine} (b : Int) :
    forall (t : Nat) (c : Cfg M) {out : Bool},
      c.head ≤ b -> runCfg t c = .inl out ->
      ((crossingSeq b t c = [] ∧ lastActiveWest b t c = true ∧
        forall tE : Int -> Fin (M.s + 3),
          let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b c.tape tE }
          runCfg t csp = .inl out ∧
          exactSteps t csp = exactSteps t c ∧
          crossingSeq b t csp = [] ∧
          lastActiveWest b t csp = true) ∨
       (exists (q1 : Fin (M.q + 1)) (cs' : List (Fin (M.q + 1))) (k : Nat) (c1 : Cfg M),
          1 ≤ k ∧ k < t ∧
          crossingSeq b t c = q1 :: cs' ∧
          c1.state = q1 ∧ c1.head = b + 1 ∧
          (forall i : Int, b < i -> c1.tape i = c.tape i) ∧
          runCfg (t - k) c1 = .inl out ∧
          exactSteps t c = k + exactSteps (t - k) c1 ∧
          crossingSeq b (t - k) c1 = cs' ∧
          lastActiveWest b (t - k) c1 = lastActiveWest b t c ∧
          forall tE : Int -> Fin (M.s + 3),
            let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b c.tape tE }
            let csp1 : Cfg M := { state := q1, head := b + 1, tape := spliceTape b c1.tape tE }
            runSteps k csp = some csp1 ∧ crossingSeq b k csp = [q1]))
  | 0, _, _, _, h => nomatch h
  | t + 1, c, out, hle, hrun => by
    dsimp only [runCfg] at hrun
    have htape_at_head : forall tE : Int -> Fin (M.s + 3), (spliceTape b c.tape tE) c.head = c.tape c.head := by
      intro tE; dsimp only [spliceTape]; exact ite_eq_left hle
    dsimp only [Cfg.step] at hrun
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl b0 =>
      rw [hδ] at hrun; dsimp only at hrun; injection hrun with hb0; subst b0
      left
      have hc_step : c.step = .inl out := by dsimp only [Cfg.step]; rw [hδ]
      refine ⟨by simp [crossingSeq, hc_step], by simp [lastActiveWest, hc_step, hle], fun tE => ?_⟩
      let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b c.tape tE }
      have hsp_step : csp.step = .inl out := by
        dsimp only [csp, Cfg.step]; rw [htape_at_head tE, hδ]
      simp [runCfg, exactSteps, crossingSeq, lastActiveWest, hc_step, hsp_step, csp, hle]
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hrun; dsimp only at hrun
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      have hc_step : c.step = .inr c' := by dsimp only [Cfg.step]; rw [hδ]
      have hsp_step : forall tE : Int -> Fin (M.s + 3),
          ({ state := c.state, head := c.head, tape := spliceTape b c.tape tE : Cfg M }).step =
          .inr { state := p, head := d.apply c.head, tape := spliceTape b c'.tape tE } := by
        intro tE; dsimp only [Cfg.step]; rw [htape_at_head tE, hδ]; change Sum.inr _ = Sum.inr _
        congr 1; congr 1; funext i; dsimp only [spliceTape, c']
        by_cases hi : i ≤ b
        · rw [ite_eq_left hi, ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right (by omega : ¬ (i = c.head))]
      have h_east_unchanged : forall i : Int, b < i -> c'.tape i = c.tape i := by
        intro i hi; dsimp only [c']; exact ite_eq_right (by omega : ¬ (i = c.head))
      by_cases hnext : c'.head ≤ b
      · have hnc : stepCrosses b c.head c'.head = false := by
          simp only [stepCrosses, decide_eq_false_iff_not]; omega
        rcases west_excursion b t c' hnext hrun with ⟨hcs0, hlw0, hsp0⟩ | ⟨q1, cs', k, c1, hk1, hkt, hcs1, hq1, hh1, he1, hr1, hex1, hc1, hlw1, hsp1⟩
        · left
          refine ⟨by simp [crossingSeq, hc_step, hnc, hcs0], by simp [lastActiveWest, hc_step, hlw0], fun tE => ?_⟩
          obtain ⟨sr, se, sc, sl⟩ := hsp0 tE
          have hst := hsp_step tE
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [runCfg]; rw [hst]; exact sr
          · dsimp only [exactSteps]; rw [hc_step, hst]; dsimp only [c'] at se ⊢; rw [se]
          · dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hnc sc ⊢; rw [ite_eq_right (by rw [hnc]; decide), sc]
          · dsimp only [lastActiveWest]; rw [hst]; exact sl
        · right
          refine ⟨q1, cs', k + 1, c1, by omega, by omega, ?_, hq1, hh1, fun i hi => (he1 i hi).trans (h_east_unchanged i hi), ?_, ?_, ?_, ?_, fun tE => ?_⟩
          · simp [crossingSeq, hc_step, hnc, hcs1]
          · simpa [show (t + 1) - (k + 1) = t - k by omega] using hr1
          · dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show (t + 1) - (k + 1) = t - k by omega, hex1]; omega
          · simpa [show (t + 1) - (k + 1) = t - k by omega] using hc1
          · dsimp only [lastActiveWest]; rw [hc_step]; dsimp only; rw [show (t + 1) - (k + 1) = t - k by omega]; exact hlw1
          · obtain ⟨hrs, hcs_k⟩ := hsp1 tE
            have hst := hsp_step tE
            refine ⟨by dsimp only [runSteps]; rw [hst]; exact hrs, ?_⟩
            dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hnc hcs_k ⊢; rw [ite_eq_right (by rw [hnc]; decide), hcs_k]
      · have hcr_eq : c.head = b ∧ c'.head = b + 1 := by
          dsimp only [c'] at hnext ⊢; cases d <;> simp only [Move.apply] at hnext ⊢ <;> omega
        have hcr : stepCrosses b c.head c'.head = true := by
          simp only [stepCrosses, decide_eq_true_eq]; omega
        have ht_pos : 1 ≤ t := halted_pos hrun
        right
        refine ⟨p, crossingSeq b t c', 1, c', Nat.le_refl 1, by omega, ?_, rfl, hcr_eq.2, h_east_unchanged, ?_, ?_, ?_, ?_, fun tE => ?_⟩
        · simp [crossingSeq, hc_step, hcr]; rfl
        · simpa [show (t + 1) - 1 = t by omega] using hrun
        · dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show (t + 1) - 1 = t by omega]
        · simp [show (t + 1) - 1 = t by omega]
        · dsimp only [lastActiveWest]; rw [hc_step]; dsimp only; rw [show (t + 1) - 1 = t by omega]
        · have hst := hsp_step tE
          refine ⟨by dsimp only [runSteps]; rw [hst]; dsimp only [c']; rw [← hcr_eq.2], ?_⟩
          dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hcr ⊢
          rw [ite_eq_left hcr]

private theorem east_excursion {M : Machine} (b : Int) :
    forall (t : Nat) (c : Cfg M) {out : Bool},
      b < c.head -> runCfg t c = .inl out ->
      ((crossingSeq b t c = [] ∧ lastActiveWest b t c = false ∧
        forall tW : Int -> Fin (M.s + 3),
          let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b tW c.tape }
          runCfg t csp = .inl out ∧
          exactSteps t csp = exactSteps t c ∧
          crossingSeq b t csp = [] ∧
          lastActiveWest b t csp = false) ∨
       (exists (q1 : Fin (M.q + 1)) (cs' : List (Fin (M.q + 1))) (k : Nat) (c1 : Cfg M),
          1 ≤ k ∧ k < t ∧
          crossingSeq b t c = q1 :: cs' ∧
          c1.state = q1 ∧ c1.head = b ∧
          (forall i : Int, i ≤ b -> c1.tape i = c.tape i) ∧
          runCfg (t - k) c1 = .inl out ∧
          exactSteps t c = k + exactSteps (t - k) c1 ∧
          crossingSeq b (t - k) c1 = cs' ∧
          lastActiveWest b (t - k) c1 = lastActiveWest b t c ∧
          forall tW : Int -> Fin (M.s + 3),
            let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b tW c.tape }
            let csp1 : Cfg M := { state := q1, head := b, tape := spliceTape b tW c1.tape }
            runSteps k csp = some csp1 ∧ crossingSeq b k csp = [q1]))
  | 0, _, _, _, h => nomatch h
  | t + 1, c, out, hgt, hrun => by
    dsimp only [runCfg] at hrun
    have hnot_le : ¬ (c.head ≤ b) := by omega
    have htape_at_head : forall tW : Int -> Fin (M.s + 3), (spliceTape b tW c.tape) c.head = c.tape c.head := by
      intro tW; dsimp only [spliceTape]; exact ite_eq_right hnot_le
    dsimp only [Cfg.step] at hrun
    cases hδ : M.δ c.state (c.tape c.head) with
    | inl b0 =>
      rw [hδ] at hrun; dsimp only at hrun; injection hrun with hb0; subst b0
      left
      have hc_step : c.step = .inl out := by dsimp only [Cfg.step]; rw [hδ]
      refine ⟨by simp [crossingSeq, hc_step], by simp [lastActiveWest, hc_step, hnot_le], fun tW => ?_⟩
      let csp : Cfg M := { state := c.state, head := c.head, tape := spliceTape b tW c.tape }
      have hsp_step : csp.step = .inl out := by
        dsimp only [csp, Cfg.step]; rw [htape_at_head tW, hδ]
      simp [runCfg, exactSteps, crossingSeq, lastActiveWest, hc_step, hsp_step, csp, hnot_le]
    | inr pad =>
      rcases pad with ⟨p, a, d⟩
      rw [hδ] at hrun; dsimp only at hrun
      let c' : Cfg M := ⟨p, d.apply c.head, fun i => if i = c.head then a else c.tape i⟩
      have hc_step : c.step = .inr c' := by dsimp only [Cfg.step]; rw [hδ]
      have hsp_step : forall tW : Int -> Fin (M.s + 3),
          ({ state := c.state, head := c.head, tape := spliceTape b tW c.tape : Cfg M }).step =
          .inr { state := p, head := d.apply c.head, tape := spliceTape b tW c'.tape } := by
        intro tW; dsimp only [Cfg.step]; rw [htape_at_head tW, hδ]; change Sum.inr _ = Sum.inr _
        congr 1; congr 1; funext i; dsimp only [spliceTape, c']
        by_cases hi : i ≤ b
        · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_right (by omega : ¬ (i = c.head))]
        · rw [ite_eq_right hi, ite_eq_right hi]
      have h_west_unchanged : forall i : Int, i ≤ b -> c'.tape i = c.tape i := by
        intro i hi; dsimp only [c']; exact ite_eq_right (by omega : ¬ (i = c.head))
      by_cases hnext : b < c'.head
      · have hnc : stepCrosses b c.head c'.head = false := by
          simp only [stepCrosses, decide_eq_false_iff_not]; omega
        rcases east_excursion b t c' hnext hrun with ⟨hcs0, hlw0, hsp0⟩ | ⟨q1, cs', k, c1, hk1, hkt, hcs1, hq1, hh1, hw1, hr1, hex1, hc1, hlw1, hsp1⟩
        · left
          refine ⟨by simp [crossingSeq, hc_step, hnc, hcs0], by simp [lastActiveWest, hc_step, hlw0], fun tW => ?_⟩
          obtain ⟨sr, se, sc, sl⟩ := hsp0 tW
          have hst := hsp_step tW
          refine ⟨?_, ?_, ?_, ?_⟩
          · dsimp only [runCfg]; rw [hst]; exact sr
          · dsimp only [exactSteps]; rw [hc_step, hst]; dsimp only [c'] at se ⊢; rw [se]
          · dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hnc sc ⊢; rw [ite_eq_right (by rw [hnc]; decide), sc]
          · dsimp only [lastActiveWest]; rw [hst]; exact sl
        · right
          refine ⟨q1, cs', k + 1, c1, by omega, by omega, ?_, hq1, hh1, fun i hi => (hw1 i hi).trans (h_west_unchanged i hi), ?_, ?_, ?_, ?_, fun tW => ?_⟩
          · simp [crossingSeq, hc_step, hnc, hcs1]
          · simpa [show (t + 1) - (k + 1) = t - k by omega] using hr1
          · dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show (t + 1) - (k + 1) = t - k by omega, hex1]; omega
          · simpa [show (t + 1) - (k + 1) = t - k by omega] using hc1
          · dsimp only [lastActiveWest]; rw [hc_step]; dsimp only; rw [show (t + 1) - (k + 1) = t - k by omega]; exact hlw1
          · obtain ⟨hrs, hcs_k⟩ := hsp1 tW
            have hst := hsp_step tW
            refine ⟨by dsimp only [runSteps]; rw [hst]; exact hrs, ?_⟩
            dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hnc hcs_k ⊢; rw [ite_eq_right (by rw [hnc]; decide), hcs_k]
      · have hcr_eq : c.head = b + 1 ∧ c'.head = b := by
          dsimp only [c'] at hnext ⊢; cases d <;> simp only [Move.apply] at hnext ⊢ <;> omega
        have hcr : stepCrosses b c.head c'.head = true := by
          simp only [stepCrosses, decide_eq_true_eq]; omega
        have ht_pos : 1 ≤ t := halted_pos hrun
        right
        refine ⟨p, crossingSeq b t c', 1, c', Nat.le_refl 1, by omega, ?_, rfl, hcr_eq.2, h_west_unchanged, ?_, ?_, ?_, ?_, fun tW => ?_⟩
        · simp [crossingSeq, hc_step, hcr]; rfl
        · simpa [show (t + 1) - 1 = t by omega] using hrun
        · dsimp only [exactSteps]; rw [hc_step]; dsimp only; rw [show (t + 1) - 1 = t by omega]
        · simp [show (t + 1) - 1 = t by omega]
        · dsimp only [lastActiveWest]; rw [hc_step]; dsimp only; rw [show (t + 1) - 1 = t by omega]
        · have hst := hsp_step tW
          refine ⟨by dsimp only [runSteps]; rw [hst]; dsimp only [c']; rw [← hcr_eq.2], ?_⟩
          dsimp only [crossingSeq]; rw [hst]; dsimp only [c'] at hcr ⊢
          rw [ite_eq_left hcr]

private theorem splice_induction {M : Machine} (b : Int) :
    forall (cs : List (Fin (M.q + 1))) (westPhase : Bool)
      (c1 c2 : Cfg M) (t1 t2 : Nat) (out1 out2 : Bool),
      (if westPhase then c1.head ≤ b ∧ c2.head ≤ b else b < c1.head ∧ b < c2.head) ->
      runCfg t1 c1 = .inl out1 -> runCfg t2 c2 = .inl out2 ->
      crossingSeq b t1 c1 = cs -> crossingSeq b t2 c2 = cs ->
      (let hw := lastActiveWest b t1 c1
       lastActiveWest b t2 c2 = hw ∧
       runCfg (t1 + t2) (spliceCfg b c1 c2 westPhase) = .inl (if hw then out1 else out2) ∧
       runCfg (t1 + t2) (spliceCfg b c2 c1 westPhase) = .inl (if hw then out2 else out1) ∧
       crossingSeq b (t1 + t2) (spliceCfg b c1 c2 westPhase) = cs ∧
       lastActiveWest b (t1 + t2) (spliceCfg b c1 c2 westPhase) = hw ∧
       exactSteps (t1 + t2) (spliceCfg b c1 c2 westPhase) +
         exactSteps (t1 + t2) (spliceCfg b c2 c1 westPhase) =
         exactSteps t1 c1 + exactSteps t2 c2)
  | [], true, c1, c2, t1, t2, out1, out2, hheads, hr1, hr2, hcs1, hcs2 => by
    rcases west_excursion b t1 c1 hheads.1 hr1 with ⟨_, hlw1, hsp1⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
    · rcases west_excursion b t2 c2 hheads.2 hr2 with ⟨_, hlw2, hsp2⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
      · obtain ⟨sr12, se12, sc12, sl12⟩ := hsp1 c2.tape
        obtain ⟨sr21, se21, _, _⟩ := hsp2 c1.tape
        obtain ⟨pr12, pe12, pc12, pl12⟩ := halted_pad b sr12 t2
        obtain ⟨pr21, pe21, _, _⟩ := halted_pad b sr21 t1
        have heq_t : t2 + t1 = t1 + t2 := by omega
        rw [heq_t] at pr21 pe21
        dsimp only [spliceCfg]
        rw [hlw1, hlw2]
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [↓reduceIte] using pr12
        · simpa only [↓reduceIte] using pr21
        · simpa only [↓reduceIte] using pc12.trans sc12
        · simpa only [↓reduceIte] using pl12.trans sl12
        · simp only [↓reduceIte]; rw [pe12, se12, pe21, se21]
      · rw [hcs2] at hbad; nomatch hbad
    · rw [hcs1] at hbad; nomatch hbad
  | [], false, c1, c2, t1, t2, out1, out2, hheads, hr1, hr2, hcs1, hcs2 => by
    rcases east_excursion b t1 c1 hheads.1 hr1 with ⟨_, hlw1, hsp1⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
    · rcases east_excursion b t2 c2 hheads.2 hr2 with ⟨_, hlw2, hsp2⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
      · obtain ⟨sr21, se21, _, _⟩ := hsp1 c2.tape
        obtain ⟨sr12, se12, sc12, sl12⟩ := hsp2 c1.tape
        obtain ⟨pr12, pe12, pc12, pl12⟩ := halted_pad b sr12 t1
        obtain ⟨pr21, pe21, _, _⟩ := halted_pad b sr21 t2
        have heq_t : t2 + t1 = t1 + t2 := by omega
        rw [heq_t] at pr12 pe12 pc12 pl12
        dsimp only [spliceCfg]
        rw [hlw1, hlw2]
        refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
        · simpa only [Bool.false_eq_true, ↓reduceIte] using pr12
        · simpa only [Bool.false_eq_true, ↓reduceIte] using pr21
        · simpa only [Bool.false_eq_true, ↓reduceIte] using pc12.trans sc12
        · simpa only [Bool.false_eq_true, ↓reduceIte] using pl12.trans sl12
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [pe12, se12, pe21, se21]; omega
      · rw [hcs2] at hbad; nomatch hbad
    · rw [hcs1] at hbad; nomatch hbad
  | q :: cs, true, c1, c2, t1, t2, out1, out2, hheads, hr1, hr2, hcs1, hcs2 => by
    rcases west_excursion b t1 c1 hheads.1 hr1 with ⟨hbad, _⟩ | ⟨q1, cs1', k1, c1', hk1, hkt1, hqcs1, hq1, hh1, he1, hr1', hex1, hc1', hlw1', hsp1⟩
    · rw [hcs1] at hbad; nomatch hbad
    · rcases west_excursion b t2 c2 hheads.2 hr2 with ⟨hbad, _⟩ | ⟨q2, cs2', k2, c2', hk2, hkt2, hqcs2, hq2, hh2, he2, hr2', hex2, hc2', hlw2', hsp2⟩
      · rw [hcs2] at hbad; nomatch hbad
      · rw [hcs1] at hqcs1; injection hqcs1 with hqq1 hcs_eq1; subst hqq1; subst hcs_eq1
        rw [hcs2] at hqcs2; injection hqcs2 with hqq2 hcs_eq2; subst hqq2; subst hcs_eq2
        have htape12 : spliceTape b c1'.tape c2.tape = spliceTape b c1'.tape c2'.tape := by
          funext i; dsimp only [spliceTape]
          by_cases hi : i ≤ b
          · rw [ite_eq_left hi, ite_eq_left hi]
          · rw [ite_eq_right hi, ite_eq_right hi, he2 i (by omega)]
        have htape21 : spliceTape b c2'.tape c1.tape = spliceTape b c2'.tape c1'.tape := by
          funext i; dsimp only [spliceTape]
          by_cases hi : i ≤ b
          · rw [ite_eq_left hi, ite_eq_left hi]
          · rw [ite_eq_right hi, ite_eq_right hi, he1 i (by omega)]
        obtain ⟨hrs12, hck12⟩ := hsp1 c2.tape
        obtain ⟨hrs21, hck21⟩ := hsp2 c1.tape
        have hmid12 : ({ state := q, head := b + 1, tape := spliceTape b c1'.tape c2.tape : Cfg M }) =
            spliceCfg b c1' c2' false := by
          simp only [spliceCfg, Bool.false_eq_true, ↓reduceIte, hq2, hh2, htape12]
        have hmid21 : ({ state := q, head := b + 1, tape := spliceTape b c2'.tape c1.tape : Cfg M }) =
            spliceCfg b c2' c1' false := by
          simp only [spliceCfg, Bool.false_eq_true, ↓reduceIte, hq1, hh1, htape21]
        have hsp_true12 : spliceCfg b c1 c2 true = { state := c1.state, head := c1.head, tape := spliceTape b c1.tape c2.tape } := by
          simp only [spliceCfg, ↓reduceIte]
        have hsp_true21 : spliceCfg b c2 c1 true = { state := c2.state, head := c2.head, tape := spliceTape b c2.tape c1.tape } := by
          simp only [spliceCfg, ↓reduceIte]
        rw [hmid12, ← hsp_true12] at hrs12; rw [← hsp_true12] at hck12
        rw [hmid21, ← hsp_true21] at hrs21
        have ih := splice_induction b cs false c1' c2' (t1 - k1) (t2 - k2) out1 out2
          (by simp [hh1, hh2]; omega) hr1' hr2' hc1' hc2'
        obtain ⟨ih_lw, ih_r12, ih_r21, ih_cs12, ih_lw12, ih_ex⟩ := ih
        have hrem_pos : 1 ≤ (t1 - k1) + (t2 - k2) := by omega
        obtain ⟨cr12, ce12, cc12, cl12⟩ := runSteps_chain b k1 (spliceCfg b c1 c2 true) (spliceCfg b c1' c2' false) hrs12 ((t1 - k1) + (t2 - k2))
        obtain ⟨cr21, ce21, _, _⟩ := runSteps_chain b k2 (spliceCfg b c2 c1 true) (spliceCfg b c2' c1' false) hrs21 ((t1 - k1) + (t2 - k2))
        have hr12_mid : runCfg (k1 + ((t1 - k1) + (t2 - k2))) (spliceCfg b c1 c2 true) = .inl (if lastActiveWest b (t1 - k1) c1' then out1 else out2) :=
          cr12.trans ih_r12
        have hr21_mid : runCfg (k2 + ((t1 - k1) + (t2 - k2))) (spliceCfg b c2 c1 true) = .inl (if lastActiveWest b (t1 - k1) c1' then out2 else out1) :=
          cr21.trans ih_r21
        obtain ⟨pr12, pe12, pc12, pl12⟩ := halted_pad b hr12_mid k2
        obtain ⟨pr21, pe21, _, _⟩ := halted_pad b hr21_mid k1
        have ht_eq1 : k1 + ((t1 - k1) + (t2 - k2)) + k2 = t1 + t2 := by omega
        have ht_eq2 : k2 + ((t1 - k1) + (t2 - k2)) + k1 = t1 + t2 := by omega
        rw [ht_eq1] at pr12 pe12 pc12 pl12; rw [ht_eq2] at pr21 pe21
        rw [← hlw1', ← hlw2']
        refine ⟨ih_lw, pr12, pr21, ?_, ?_, ?_⟩
        · rw [pc12, cc12, hck12, ih_cs12]; rfl
        · rw [pl12, cl12 hrem_pos, ih_lw12]
        · rw [pe12, ce12, pe21, ce21, hex1, hex2]; omega
  | q :: cs, false, c1, c2, t1, t2, out1, out2, hheads, hr1, hr2, hcs1, hcs2 => by
    rcases east_excursion b t1 c1 hheads.1 hr1 with ⟨hbad, _⟩ | ⟨q1, cs1', k1, c1', hk1, hkt1, hqcs1, hq1, hh1, hw1, hr1', hex1, hc1', hlw1', hsp1⟩
    · rw [hcs1] at hbad; nomatch hbad
    · rcases east_excursion b t2 c2 hheads.2 hr2 with ⟨hbad, _⟩ | ⟨q2, cs2', k2, c2', hk2, hkt2, hqcs2, hq2, hh2, hw2, hr2', hex2, hc2', hlw2', hsp2⟩
      · rw [hcs2] at hbad; nomatch hbad
      · rw [hcs1] at hqcs1; injection hqcs1 with hqq1 hcs_eq1; subst hqq1; subst hcs_eq1
        rw [hcs2] at hqcs2; injection hqcs2 with hqq2 hcs_eq2; subst hqq2; subst hcs_eq2
        have htape12 : spliceTape b c1.tape c2'.tape = spliceTape b c1'.tape c2'.tape := by
          funext i; dsimp only [spliceTape]
          by_cases hi : i ≤ b
          · rw [ite_eq_left hi, ite_eq_left hi, hw1 i hi]
          · rw [ite_eq_right hi, ite_eq_right hi]
        have htape21 : spliceTape b c2.tape c1'.tape = spliceTape b c2'.tape c1'.tape := by
          funext i; dsimp only [spliceTape]
          by_cases hi : i ≤ b
          · rw [ite_eq_left hi, ite_eq_left hi, hw2 i hi]
          · rw [ite_eq_right hi, ite_eq_right hi]
        obtain ⟨hrs21, hck21⟩ := hsp1 c2.tape
        obtain ⟨hrs12, hck12⟩ := hsp2 c1.tape
        have hmid12 : ({ state := q, head := b, tape := spliceTape b c1.tape c2'.tape : Cfg M }) =
            spliceCfg b c1' c2' true := by
          simp only [spliceCfg, ↓reduceIte, hq1, hh1, htape12]
        have hmid21 : ({ state := q, head := b, tape := spliceTape b c2.tape c1'.tape : Cfg M }) =
            spliceCfg b c2' c1' true := by
          simp only [spliceCfg, ↓reduceIte, hq2, hh2, htape21]
        have hsp_false12 : spliceCfg b c1 c2 false = { state := c2.state, head := c2.head, tape := spliceTape b c1.tape c2.tape } := by
          simp only [spliceCfg, Bool.false_eq_true, ↓reduceIte]
        have hsp_false21 : spliceCfg b c2 c1 false = { state := c1.state, head := c1.head, tape := spliceTape b c2.tape c1.tape } := by
          simp only [spliceCfg, Bool.false_eq_true, ↓reduceIte]
        rw [hmid12, ← hsp_false12] at hrs12; rw [← hsp_false12] at hck12
        rw [hmid21, ← hsp_false21] at hrs21
        have ih := splice_induction b cs true c1' c2' (t1 - k1) (t2 - k2) out1 out2
          (by simp [hh1, hh2]) hr1' hr2' hc1' hc2'
        obtain ⟨ih_lw, ih_r12, ih_r21, ih_cs12, ih_lw12, ih_ex⟩ := ih
        have hrem_pos : 1 ≤ (t1 - k1) + (t2 - k2) := by omega
        obtain ⟨cr12, ce12, cc12, cl12⟩ := runSteps_chain b k2 (spliceCfg b c1 c2 false) (spliceCfg b c1' c2' true) hrs12 ((t1 - k1) + (t2 - k2))
        obtain ⟨cr21, ce21, _, _⟩ := runSteps_chain b k1 (spliceCfg b c2 c1 false) (spliceCfg b c2' c1' true) hrs21 ((t1 - k1) + (t2 - k2))
        have hr12_mid : runCfg (k2 + ((t1 - k1) + (t2 - k2))) (spliceCfg b c1 c2 false) = .inl (if lastActiveWest b (t1 - k1) c1' then out1 else out2) :=
          cr12.trans ih_r12
        have hr21_mid : runCfg (k1 + ((t1 - k1) + (t2 - k2))) (spliceCfg b c2 c1 false) = .inl (if lastActiveWest b (t1 - k1) c1' then out2 else out1) :=
          cr21.trans ih_r21
        obtain ⟨pr12, pe12, pc12, pl12⟩ := halted_pad b hr12_mid k1
        obtain ⟨pr21, pe21, _, _⟩ := halted_pad b hr21_mid k2
        have ht_eq1 : k2 + ((t1 - k1) + (t2 - k2)) + k1 = t1 + t2 := by omega
        have ht_eq2 : k1 + ((t1 - k1) + (t2 - k2)) + k2 = t1 + t2 := by omega
        rw [ht_eq1] at pr12 pe12 pc12 pl12; rw [ht_eq2] at pr21 pe21
        rw [← hlw1', ← hlw2']
        refine ⟨ih_lw, pr12, pr21, ?_, ?_, ?_⟩
        · rw [pc12, cc12, hck12, ih_cs12]; rfl
        · rw [pl12, cl12 hrem_pos, ih_lw12]
        · rw [pe12, ce12, pe21, ce21, hex1, hex2]; omega

/-- Hennie cut-and-paste splicing and exact step conservation: any two halting runs from
configurations `c1, c2` starting at or west of `b` with identical crossing sequence `cs` at `b`
have the same halting side `hw`, splice cleanly onto `spliceCfg b c1 c2 true` and `spliceCfg b c2 c1 true`
within `t1 + t2` steps, and satisfy `exactSteps(splice12) + exactSteps(splice21) = exactSteps(c1) + exactSteps(c2)`. -/
theorem hennie_cut_and_paste_and_step_conservation {M : Machine} (b : Int)
    (c1 c2 : Cfg M) (t1 t2 : Nat) (out1 out2 : Bool)
    (h1 : c1.head ≤ b) (h2 : c2.head ≤ b)
    (hr1 : runCfg t1 c1 = .inl out1) (hr2 : runCfg t2 c2 = .inl out2)
    (hcs : crossingSeq b t1 c1 = crossingSeq b t2 c2) :
    let hw := lastActiveWest b t1 c1
    lastActiveWest b t2 c2 = hw ∧
    runCfg (t1 + t2) (spliceCfg b c1 c2 true) = .inl (if hw then out1 else out2) ∧
    runCfg (t1 + t2) (spliceCfg b c2 c1 true) = .inl (if hw then out2 else out1) ∧
    crossingSeq b (t1 + t2) (spliceCfg b c1 c2 true) = crossingSeq b t1 c1 ∧
    lastActiveWest b (t1 + t2) (spliceCfg b c1 c2 true) = hw ∧
    exactSteps (t1 + t2) (spliceCfg b c1 c2 true) +
      exactSteps (t1 + t2) (spliceCfg b c2 c1 true) =
      exactSteps t1 c1 + exactSteps t2 c2 :=
  splice_induction b (crossingSeq b t1 c1) true c1 c2 t1 t2 out1 out2 ⟨h1, h2⟩ hr1 hr2 rfl hcs.symm

/-! ### 3. Binary Dyadic Splice & Prefix Agreement on `Machine.init` -/

private theorem testBit_add_two_pow : forall (k u v i : Nat), u < 2 ^ k ->
    (u + 2 ^ k * v).testBit i = (if i < k then u.testBit i else v.testBit (i - k))
  | 0, u, v, i, hu => by
    have hu0 : u = 0 := by simp at hu; omega
    subst hu0; simp
  | k + 1, u, v, 0, hu => by
    have hev : 2 ^ (k + 1) * v = 2 * (2 ^ k * v) := by
      calc 2 ^ (k + 1) * v = (2 ^ k * 2) * v := by rw [Nat.pow_succ]
      _ = (2 * 2 ^ k) * v := by rw [Nat.mul_comm (2 ^ k) 2]
      _ = 2 * (2 ^ k * v) := by rw [Nat.mul_assoc]
    rw [Nat.pow_succ] at hu
    rw [hev]; simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.testBit_zero]
    have hmod : (u + 2 * (2 ^ k * v)) % 2 = u % 2 := by omega
    rw [hmod]
  | k + 1, u, v, i + 1, hu => by
    have hev : 2 ^ (k + 1) * v = 2 * (2 ^ k * v) := by
      calc 2 ^ (k + 1) * v = (2 ^ k * 2) * v := by rw [Nat.pow_succ]
      _ = (2 * 2 ^ k) * v := by rw [Nat.mul_comm (2 ^ k) 2]
      _ = 2 * (2 ^ k * v) := by rw [Nat.mul_assoc]
    rw [Nat.pow_succ] at hu
    rw [hev, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (u + 2 * (2 ^ k * v)) / 2 = u / 2 + 2 ^ k * v := by omega
    have hu' : u / 2 < 2 ^ k := by omega
    rw [hdiv, testBit_add_two_pow k (u / 2) v i hu']
    by_cases hik : i < k
    · rw [ite_eq_left hik, ite_eq_left (by omega : i + 1 < k + 1)]
    · rw [ite_eq_right hik, ite_eq_right (by omega : ¬ (i + 1 < k + 1)),
          show (i + 1) - (k + 1) = i - k by omega]

private theorem testBit_eq_of_mod_two_pow {n1 n2 k i : Nat} (hi : i < k)
    (hmod : n1 % 2 ^ k = n2 % 2 ^ k) : n1.testBit i = n2.testBit i := by
  have hd1 : n1 = n1 % 2 ^ k + 2 ^ k * (n1 / 2 ^ k) := (Nat.mod_add_div n1 (2 ^ k)).symm
  have hd2 : n2 = n2 % 2 ^ k + 2 ^ k * (n2 / 2 ^ k) := (Nat.mod_add_div n2 (2 ^ k)).symm
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hlt1 : n1 % 2 ^ k < 2 ^ k := Nat.mod_lt n1 hpos
  have hlt2 : n2 % 2 ^ k < 2 ^ k := Nat.mod_lt n2 hpos
  conv => lhs; rw [hd1]
  conv => rhs; rw [hd2]
  rw [testBit_add_two_pow k _ _ i hlt1, testBit_add_two_pow k _ _ i hlt2,
      ite_eq_left hi, ite_eq_left hi, hmod]

private theorem two_pow_le_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [Nat.pow_succ]; omega

/-- Binary prefix agreement and exact dyadic splice identity on `Machine.init`: any `n1, n2 >= 2 ^ (b + 1)`
congruent mod `2 ^ (b + 1)` agree across all cells `i <= b`, and for all `u1, u2 < 2 ^ (b + 1)` and `v1, v2 >= 1`,
`M.init (u1 + 2 ^ (b + 1) * v2)` equals `spliceCfg (b : Int) (M.init (u1 + 2 ^ (b + 1) * v1)) (M.init (u2 + 2 ^ (b + 1) * v2)) true`. -/
theorem init_prefix_agree_and_dyadic_splice (M : Machine) (b : Nat) :
    (forall {n1 n2 : Nat}, 2 ^ (b + 1) ≤ n1 -> 2 ^ (b + 1) ≤ n2 ->
      n1 % 2 ^ (b + 1) = n2 % 2 ^ (b + 1) ->
      forall i : Int, i ≤ (b : Int) -> (M.init n1).tape i = (M.init n2).tape i) ∧
    (forall {u1 u2 v1 v2 : Nat}, u1 < 2 ^ (b + 1) -> u2 < 2 ^ (b + 1) -> 1 ≤ v1 -> 1 ≤ v2 ->
      M.init (u1 + 2 ^ (b + 1) * v2) =
        spliceCfg (b : Int) (M.init (u1 + 2 ^ (b + 1) * v1)) (M.init (u2 + 2 ^ (b + 1) * v2)) true) := by
  have hpref : forall {n1 n2 : Nat}, 2 ^ (b + 1) ≤ n1 -> 2 ^ (b + 1) ≤ n2 ->
      n1 % 2 ^ (b + 1) = n2 % 2 ^ (b + 1) ->
      forall i : Int, i ≤ (b : Int) -> (M.init n1).tape i = (M.init n2).tape i := by
    intro n1 n2 hn1 hn2 hmod i hi
    dsimp only [Machine.init]
    by_cases hi0 : 0 ≤ i
    · have hit : i.toNat < b + 1 := by omega
      have hp_le : 2 ^ i.toNat ≤ 2 ^ (b + 1) := two_pow_mono_aux hit
      have hc1 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n1 := ⟨hi0, Nat.le_trans hp_le hn1⟩
      have hc2 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n2 := ⟨hi0, Nat.le_trans hp_le hn2⟩
      rw [ite_eq_left hc1, ite_eq_left hc2, testBit_eq_of_mod_two_pow hit hmod]
    · have hc1 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n1) := fun h => hi0 h.1
      have hc2 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ n2) := fun h => hi0 h.1
      rw [ite_eq_right hc1, ite_eq_right hc2]
  refine ⟨hpref, ?_⟩
  intro u1 u2 v1 v2 hu1 hu2 hv1 hv2
  dsimp only [spliceCfg, ↓reduceIte, Machine.init]
  congr 1; funext i; dsimp only [spliceTape]
  by_cases hi : i ≤ (b : Int)
  · rw [ite_eq_left hi]
    have hge_s : 2 ^ (b + 1) ≤ u1 + 2 ^ (b + 1) * v2 := by
      have hm : 2 ^ (b + 1) * 1 ≤ 2 ^ (b + 1) * v2 := Nat.mul_le_mul_left _ hv2; omega
    have hge_1 : 2 ^ (b + 1) ≤ u1 + 2 ^ (b + 1) * v1 := by
      have hm : 2 ^ (b + 1) * 1 ≤ 2 ^ (b + 1) * v1 := Nat.mul_le_mul_left _ hv1; omega
    have hmod : (u1 + 2 ^ (b + 1) * v2) % 2 ^ (b + 1) = (u1 + 2 ^ (b + 1) * v1) % 2 ^ (b + 1) := by
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
    exact hpref hge_s hge_1 hmod i hi
  · rw [ite_eq_right hi]
    have hi0 : 0 ≤ i := by omega
    have hit : b + 1 ≤ i.toNat := by omega
    have hsplit_pow : 2 ^ i.toNat = 2 ^ (b + 1) * 2 ^ (i.toNat - (b + 1)) := by
      rw [← Nat.pow_add, show (b + 1) + (i.toNat - (b + 1)) = i.toNat by omega]
    have hbound_iff : forall {u : Nat}, u < 2 ^ (b + 1) ->
        (2 ^ i.toNat ≤ u + 2 ^ (b + 1) * v2 ↔ 2 ^ (i.toNat - (b + 1)) ≤ v2) := by
      intro u hu; rw [hsplit_pow]; constructor
      · intro hle
        refine Classical.byContradiction fun hlt => ?_
        have hv_le : v2 + 1 ≤ 2 ^ (i.toNat - (b + 1)) := by omega
        have hm := Nat.mul_le_mul_left (2 ^ (b + 1)) hv_le
        rw [Nat.mul_add, Nat.mul_one] at hm; omega
      · intro hv_ge
        have hm := Nat.mul_le_mul_left (2 ^ (b + 1)) hv_ge; omega
    by_cases hv_big : 2 ^ (i.toNat - (b + 1)) ≤ v2
    · have hc1 : 0 ≤ i ∧ 2 ^ i.toNat ≤ u1 + 2 ^ (b + 1) * v2 := ⟨hi0, (hbound_iff hu1).mpr hv_big⟩
      have hc2 : 0 ≤ i ∧ 2 ^ i.toNat ≤ u2 + 2 ^ (b + 1) * v2 := ⟨hi0, (hbound_iff hu2).mpr hv_big⟩
      rw [ite_eq_left hc1, ite_eq_left hc2,
          testBit_add_two_pow (b + 1) u1 v2 i.toNat hu1,
          testBit_add_two_pow (b + 1) u2 v2 i.toNat hu2]
      simp only [ite_eq_right (by omega : ¬ (i.toNat < b + 1))]
    · have hc1 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ u1 + 2 ^ (b + 1) * v2) := fun h => hv_big ((hbound_iff hu1).mp h.2)
      have hc2 : ¬ (0 ≤ i ∧ 2 ^ i.toNat ≤ u2 + 2 ^ (b + 1) * v2) := fun h => hv_big ((hbound_iff hu2).mp h.2)
      rw [ite_eq_right hc1, ite_eq_right hc2]
where
  two_pow_mono_aux {a c : Nat} (h : a < c) : 2 ^ a ≤ 2 ^ c := two_pow_le_mono (Nat.le_of_lt h)

/-! ### 4. Fooling-Set Crossing-Sequence Lower Bound -/

def geomSum (R : Nat) : Nat -> Nat
  | 0 => 1
  | L + 1 => geomSum R L + R ^ (L + 1)

def allFin : (N : Nat) -> List (Fin N)
  | 0 => []
  | N + 1 => ⟨0, Nat.succ_pos N⟩ :: (allFin N).map (fun x => ⟨x.val + 1, by omega⟩)

def prependAll {α : Type} : List α -> List (List α) -> List (List α)
  | [], _ => []
  | a :: as, ws => ws.map (a :: ·) ++ prependAll as ws

def allStateWords (M : Machine) : Nat -> List (List (Fin (M.q + 1)))
  | 0 => [[]]
  | k + 1 => prependAll (allFin (M.q + 1)) (allStateWords M k)

def allStateWordsUpTo (M : Machine) : Nat -> List (List (Fin (M.q + 1)))
  | 0 => allStateWords M 0
  | L + 1 => allStateWordsUpTo M L ++ allStateWords M (L + 1)

def IsDyadicFoolingSet (f : Nat -> Bool) (b : Nat) (pairs : List (Nat × Nat)) : Prop :=
  NoDup pairs ∧
  (forall p, p ∈ pairs -> p.1 < 2 ^ (b + 1) ∧ 1 ≤ p.2) ∧
  (forall p1 p2, p1 ∈ pairs -> p2 ∈ pairs -> p1 ≠ p2 ->
    f (p1.1 + 2 ^ (b + 1) * p1.2) = f (p2.1 + 2 ^ (b + 1) * p2.2) ->
      f (p1.1 + 2 ^ (b + 1) * p2.2) ≠ f (p1.1 + 2 ^ (b + 1) * p1.2) ∨
      f (p2.1 + 2 ^ (b + 1) * p1.2) ≠ f (p2.1 + 2 ^ (b + 1) * p2.2))

private theorem allFin_length : forall N : Nat, (allFin N).length = N
  | 0 => rfl
  | N + 1 => by simp [allFin, allFin_length N]

private theorem mem_allFin : forall (N : Nat) (x : Fin N), x ∈ allFin N
  | 0, ⟨_, h⟩ => nomatch h
  | N + 1, ⟨0, _⟩ => List.mem_cons_self
  | N + 1, ⟨v + 1, hv⟩ => by
    dsimp only [allFin]
    refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨v, by omega⟩, mem_allFin N _, rfl⟩)

private theorem prependAll_length {α : Type} : forall (as : List α) (ws : List (List α)),
    (prependAll as ws).length = as.length * ws.length
  | [], _ => by simp [prependAll]
  | _ :: as, ws => by
    simp only [prependAll, List.length_append, List.length_map, prependAll_length as ws, List.length]
    rw [Nat.succ_mul]; omega

private theorem mem_prependAll {α : Type} {a : α} {w : List α} :
    forall {as : List α} {ws : List (List α)}, a ∈ as -> w ∈ ws -> (a :: w) ∈ prependAll as ws
  | [], _, ha, _ => nomatch ha
  | x :: as, ws, ha, hw => by
    dsimp only [prependAll]
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
    · exact List.mem_append_right _ (mem_prependAll hmem hw)

private theorem allStateWords_spec (M : Machine) : forall k : Nat,
    (allStateWords M k).length = (M.q + 1) ^ k ∧
    forall w : List (Fin (M.q + 1)), w.length = k -> w ∈ allStateWords M k
  | 0 => ⟨rfl, fun w hw => by cases w with | nil => exact List.mem_cons_self | cons _ _ => simp at hw⟩
  | k + 1 => by
    obtain ⟨hlen, hmem⟩ := allStateWords_spec M k
    refine ⟨?_, ?_⟩
    · dsimp only [allStateWords]; rw [prependAll_length, allFin_length, hlen, Nat.pow_succ, Nat.mul_comm]
    · intro w hw; cases w with
      | nil => simp at hw
      | cons q ws =>
        dsimp only [allStateWords]
        exact mem_prependAll (mem_allFin (M.q + 1) q) (hmem ws (by simp at hw; exact hw))

private theorem allStateWordsUpTo_spec (M : Machine) : forall L : Nat,
    (allStateWordsUpTo M L).length = geomSum (M.q + 1) L ∧
    forall w : List (Fin (M.q + 1)), w.length ≤ L -> w ∈ allStateWordsUpTo M L
  | 0 => by
    obtain ⟨hlen, hmem⟩ := allStateWords_spec M 0
    exact ⟨hlen, fun w hw => hmem w (by omega)⟩
  | L + 1 => by
    obtain ⟨ih_len, ih_mem⟩ := allStateWordsUpTo_spec M L
    obtain ⟨k_len, k_mem⟩ := allStateWords_spec M (L + 1)
    refine ⟨by dsimp only [allStateWordsUpTo, geomSum]; rw [List.length_append, ih_len, k_len], ?_⟩
    intro w hw; dsimp only [allStateWordsUpTo]
    by_cases hle : w.length ≤ L
    · exact List.mem_append_left _ (ih_mem w hle)
    · exact List.mem_append_right _ (k_mem w (by omega))

/-- Fooling-set crossing-sequence lower bound: on any dyadic fooling set `pairs` across cut `b`,
paired `(crossingSeq, f)` profiles are pairwise distinct, so bounding all crossing sequences on
`pairs` by length `L` forces `pairs.length <= 2 * geomSum (M.q + 1) L`. -/
theorem fooling_set_crossing_lower_bound {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat}
    (hcomp : Computes M f T) (b : Nat) (pairs : List (Nat × Nat)) (L : Nat)
    (hfool : IsDyadicFoolingSet f b pairs)
    (hlen : forall p, p ∈ pairs ->
      (crossingSeq (b : Int) (T (p.1 + 2 ^ (b + 1) * p.2)) (M.init (p.1 + 2 ^ (b + 1) * p.2))).length ≤ L) :
    pairs.length ≤ 2 * geomSum (M.q + 1) L := by
  rcases hfool with ⟨hnd, hdom, hrect⟩
  let prof (p : Nat × Nat) : List (Fin (M.q + 1)) × Bool :=
    let n := p.1 + 2 ^ (b + 1) * p.2
    (crossingSeq (b : Int) (T n) (M.init n), f n)
  have hinj : forall p1 p2, p1 ∈ pairs -> p2 ∈ pairs -> prof p1 = prof p2 -> p1 = p2 := by
    intro p1 p2 hp1 hp2 heq
    refine Classical.byContradiction fun hne => ?_
    injection heq with hcs hf_eq
    obtain ⟨hu1, hv1⟩ := hdom p1 hp1
    obtain ⟨hu2, hv2⟩ := hdom p2 hp2
    let n11 := p1.1 + 2 ^ (b + 1) * p1.2
    let n22 := p2.1 + 2 ^ (b + 1) * p2.2
    let n12 := p1.1 + 2 ^ (b + 1) * p2.2
    let n21 := p2.1 + 2 ^ (b + 1) * p1.2
    have hr1 : runCfg (T n11) (M.init n11) = .inl (f n11) := (run_eq_runCfg M n11 (T n11)).symm.trans (hcomp n11)
    have hr2 : runCfg (T n22) (M.init n22) = .inl (f n22) := (run_eq_runCfg M n22 (T n22)).symm.trans (hcomp n22)
    have hhead1 : (M.init n11).head ≤ (b : Int) := by dsimp only [Machine.init]; omega
    have hhead2 : (M.init n22).head ≤ (b : Int) := by dsimp only [Machine.init]; omega
    obtain ⟨_, hsp12, hsp21, _, _, _⟩ := hennie_cut_and_paste_and_step_conservation (b : Int)
      (M.init n11) (M.init n22) (T n11) (T n22) (f n11) (f n22) hhead1 hhead2 hr1 hr2 hcs
    have hinit12 := (init_prefix_agree_and_dyadic_splice M b).2 hu1 hu2 hv1 hv2
    have hinit21 := (init_prefix_agree_and_dyadic_splice M b).2 hu2 hu1 hv2 hv1
    rw [← hinit12, ← run_eq_runCfg M n12, ← hf_eq] at hsp12
    rw [← hinit21, ← run_eq_runCfg M n21, ← hf_eq] at hsp21
    have hout12 : (if lastActiveWest (b : Int) (T n11) (M.init n11) then f n11 else f n11) = f n11 := by
      cases lastActiveWest (b : Int) (T n11) (M.init n11) <;> rfl
    rw [hout12] at hsp12 hsp21
    have hf12 : f n12 = f n11 := run_halted_unique (hcomp n12) hsp12
    have hf21 : f n21 = f n22 := (run_halted_unique (hcomp n21) hsp21).trans hf_eq
    rcases hrect p1 p2 hp1 hp2 hne hf_eq with hbad1 | hbad2
    · exact hbad1 hf12
    · exact hbad2 hf21
  have hnd_prof : NoDup (pairs.map prof) := noDup_map_of_inj_on prof hnd hinj
  obtain ⟨u_len, u_mem⟩ := allStateWordsUpTo_spec M L
  let univ : List (List (Fin (M.q + 1)) × Bool) :=
    (allStateWordsUpTo M L).map (·, false) ++ (allStateWordsUpTo M L).map (·, true)
  have hsub : forall q, q ∈ pairs.map prof -> q ∈ univ := by
    intro q hq; rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
    have hw_mem := u_mem _ (hlen p hp)
    dsimp only [prof, univ]
    cases f (p.1 + 2 ^ (b + 1) * p.2)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hw_mem, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hw_mem, rfl⟩)
  have hle := noDup_subset_length_le (pairs.map prof) univ hnd_prof hsub
  simp only [List.length_map, univ, List.length_append, u_len] at hle
  omega

/-! ### 5. Residue Crossing Activity under `Problem1` & Cut-Crossing Product Bound -/

private theorem uncrossed_agrees_on_congruent {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat}
    (hcomp : Computes M f T) (b : Nat) {n1 n2 : Nat}
    (hn1 : 2 ^ (b + 1) ≤ n1) (hn2 : 2 ^ (b + 1) ≤ n2)
    (hmod : n1 % 2 ^ (b + 1) = n2 % 2 ^ (b + 1))
    (hunc : crossingSeq (b : Int) (T n1) (M.init n1) = []) : f n2 = f n1 := by
  have hr1 : runCfg (T n1) (M.init n1) = .inl (f n1) := (run_eq_runCfg M n1 (T n1)).symm.trans (hcomp n1)
  have hh1 : (M.init n1).head ≤ (b : Int) := by dsimp only [Machine.init]; omega
  rcases west_excursion (b : Int) (T n1) (M.init n1) hh1 hr1 with ⟨_, _, hsp⟩ | ⟨_, _, _, _, _, _, hbad, _⟩
  · obtain ⟨sr, _, _, _⟩ := hsp (M.init n2).tape
    have htape_eq : spliceTape (b : Int) (M.init n1).tape (M.init n2).tape = (M.init n2).tape := by
      funext i; dsimp only [spliceTape]
      by_cases hi : i ≤ (b : Int)
      · rw [ite_eq_left hi]; exact (init_prefix_agree_and_dyadic_splice M b).1 hn1 hn2 hmod i hi
      · rw [ite_eq_right hi]
    have hcfg_eq : ({ state := (M.init n1).state, head := (M.init n1).head, tape := spliceTape (b : Int) (M.init n1).tape (M.init n2).tape : Cfg M }) =
        M.init n2 := by
      rw [htape_eq]; rfl
    rw [hcfg_eq, ← run_eq_runCfg M n2] at sr
    exact run_halted_unique (hcomp n2) sr
  · rw [hunc] at hbad; nomatch hbad

/-- Residue-block cut activity under `Problem1` and multi-cut crossing-product lower bound:
if every input in `[M_base, M_base + 2 ^ (b + 1))` avoids crossing cut `b`, `f` is periodic with
period `2 ^ (b + 1)` from `M_base` onward; hence under `Problem1` every residue block on `center`
crosses every cut `b : Nat`, and `bs.length` distinct cuts each crossed `L` times force `bs.length * L <= t`. -/
theorem problem1_every_cut_residue_crossed_and_cut_product :
    (forall {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat},
      Computes M f T -> forall (b M_base : Nat), 2 ^ (b + 1) ≤ M_base ->
      (forall r : Nat, M_base ≤ r -> r < M_base + 2 ^ (b + 1) ->
        crossingSeq (b : Int) (T r) (M.init r) = []) ->
      forall n : Nat, M_base ≤ n -> f (n + 2 ^ (b + 1)) = f n) ∧
    (Problem1 -> forall {M : Machine} {T : Nat -> Nat},
      Computes M center T -> forall (b M_base : Nat), 2 ^ (b + 1) ≤ M_base ->
      exists r : Nat, M_base ≤ r ∧ r < M_base + 2 ^ (b + 1) ∧
        crossingSeq (b : Int) (T r) (M.init r) ≠ []) ∧
    (forall {M : Machine} (bs : List Int) (L t : Nat) (c : Cfg M),
      NoDup bs -> (forall b, b ∈ bs -> L ≤ (crossingSeq b t c).length) ->
      bs.length * L ≤ t) := by
  have hper : forall {M : Machine} {f : Nat -> Bool} {T : Nat -> Nat},
      Computes M f T -> forall (b M_base : Nat), 2 ^ (b + 1) ≤ M_base ->
      (forall r : Nat, M_base ≤ r -> r < M_base + 2 ^ (b + 1) ->
        crossingSeq (b : Int) (T r) (M.init r) = []) ->
      forall n : Nat, M_base ≤ n -> f (n + 2 ^ (b + 1)) = f n := by
    intro M f T hcomp b M_base hM hall n hn
    let P := 2 ^ (b + 1)
    have hP : 0 < P := Nat.two_pow_pos (b + 1)
    let r := M_base + (n - M_base) % P
    have hr_lo : M_base ≤ r := by dsimp only [r]; omega
    have hr_hi : r < M_base + P := by
      have hlt : (n - M_base) % P < P := Nat.mod_lt _ hP
      dsimp only [r]; omega
    have hmod_rn : r % P = n % P := by
      have hdecomp : n = M_base + ((n - M_base) % P + P * ((n - M_base) / P)) := by
        have hm := (Nat.mod_add_div (n - M_base) P).symm; omega
      conv => rhs; rw [hdecomp]
      have hassoc : M_base + ((n - M_base) % P + P * ((n - M_base) / P)) = r + P * ((n - M_base) / P) := by
        dsimp only [r]; omega
      rw [hassoc, Nat.add_mul_mod_self_left]
    have hmod_rnp : r % P = (n + P) % P := by
      rw [hmod_rn, show n + P = n + P * 1 by omega, Nat.add_mul_mod_self_left]
    have hunc := hall r hr_lo hr_hi
    have eq1 := uncrossed_agrees_on_congruent hcomp b (by omega) (by omega) hmod_rn hunc
    have eq2 := uncrossed_agrees_on_congruent hcomp b (by omega) (by omega) hmod_rnp hunc
    exact eq2.trans eq1.symm
  refine ⟨hper, ?_, ?_⟩
  · intro hP1 M T hcomp b M_base hM
    refine Classical.byContradiction fun hnone => ?_
    have hall : forall r : Nat, M_base ≤ r -> r < M_base + 2 ^ (b + 1) ->
        crossingSeq (b : Int) (T r) (M.init r) = [] := by
      intro r h1 h2
      refine Classical.byContradiction fun hne => hnone ⟨r, h1, h2, hne⟩
    have hp := hper hcomp b M_base hM hall
    exact hP1 ⟨M_base, 2 ^ (b + 1), Nat.two_pow_pos (b + 1), hp⟩
  · intro M bs L t c hnd hge
    obtain ⟨hsum, hex⟩ := sum_crossings_le_steps bs hnd t c
    have hlow : sumNat (bs.map (fun _ => L)) ≤ sumNat (bs.map (fun b => (crossingSeq b t c).length)) :=
      sumNat_le_map _ _ hge
    rw [sumNat_const, Nat.mul_comm] at hlow
    omega

end Ruliology.CellularAutomata.Rule30CrossingSequences
