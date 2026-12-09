module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Problem3

/-!
# One-tape Hartmanis-Stearns block speedup and unit-slope Problem 3 collapse

Constructs an explicit symbolic Turing-machine compiler and one-tape block-compression speedup
machine on the kit's `Rule30Problem3.Machine` model, proving linear and monomial slope collapse
and reducing `Problem3` to excluding unit-slope (`n + 1`) and arbitrary fractional-slope
(`m * T n <= n`) deciders.

## Headlines

1. `symMachine_compilation_exact_step_simulation`: compiles any symbolic Turing machine over a
   finite state type (`Fintype` / `DecidableEq`) to a kit `Rule30Problem3.Machine` that halts at
   the exact same step with the identical Boolean output.
2. `one_tape_block_speedup_machine`: given `Computes M f T`, `speedupMachine M f b K0` computes `f`
   within `7 * (T n / (b + 2) + 1) + (2 * (b + 2) + 4) * (bitLenLs n + 1)^2 + 2 * K0 + 2` steps,
   and within `bitLenLs n + 1` steps on all inputs `n < 2 ^ K0`.
3. `linear_time_unit_and_fractional_slope_equivalences`: for any predicate `f : Nat -> Bool`,
   computability in time `C * (n + 1)` for some `C` is equivalent to time `n + 1`, to time
   `n / m + bitLenLs n + 1` for every `m > 0`, and to eventual fractional time `m * T n <= n` for
   every `m > 0`.
4. `higher_degree_monomial_slope_collapse`: for every degree `d >= 1` and predicate `f`,
   computability within `C * (n + 1)^d` steps collapses to `(n + 1)^d` steps and arbitrary
   fractional leading coefficients.
5. `problem3_unit_slope_and_quantifier_equivalences`: `Problem3` holds if and only if no machine
   computes `center` within `n + 1` steps, and if and only if for every (equivalently, some) `m > 0`
   no machine computes `center` with `m * T n <= n` eventually.

## How the proofs work

- **Super-symbol packing and finite prefix table.** Below `2 ^ K0`, `speedupMachine M f b K0` reads
  the LSB-first binary bits of `n` into its finite control in at most `bitLenLs n + 1` steps and
  outputs `f n` directly from a lookup table. For `n >= 2 ^ K0`, it compresses the binary input
  tape in place into super-cells of width `w = b + 2`, where each super-symbol packs `w` adjacent
  cells of `M` over alphabet `Fin (M.s + 3)` together with blank-extension markers.
- **Three-block look-ahead (`7` macro-steps per `b + 2` simulated steps).** In each simulation
  phase, the macro-head visits the active super-cell and its immediate left and right neighbors
  (`3` super-cells covering `3 * (b + 2)` cells of `M`), loading that 3-block neighborhood and the
  internal offset `0 <= off < b + 2` into finite control. Because `M`'s head starts inside the
  middle block and moves at most one cell per micro-step, `b + 2` consecutive transitions of `M`
  stay inside the 3-block window and are evaluated pure-functionally in one state transition;
  writing back the three updated super-symbols and repositioning to the next active super-cell
  takes `7` one-tape head steps per `b + 2` simulated steps of `M`.
- **Why one tape suffices.** Classical Hartmanis-Stearns speedup on an `m`-symbol string requires a
  second tape because compressing `m` cells in place on one tape costs `Theta(m^2)` steps. In
  `Rule30Problem3`, however, runtime `T n` is measured against the integer `n` while the initial
  tape stores its binary expansion of length `bitLenLs n = O(log n)`. Consequently, the quadratic
  one-tape packing pass costs `(2 * (b + 2) + 4) * (bitLenLs n + 1)^2 = O((log n)^2) = o(n)` steps,
  which is absorbed once `n >= 2 ^ K0`, allowing a single tape to compress any `C * (n + 1)` bound
  down to `n / m` eventually and `n + 1` globally.

## Relation to the kit and scope

`Rule30Problem3Equivalences.problem3_eventual_affine_and_envelope_equivalences` shows by envelope
arithmetic that `Problem3` excludes eventual affine bounds `A * n + B` for arbitrary constants
`A, B`, without constructing a faster machine or reducing the slope `A`. This module supplies the
explicit one-tape speedup construction bringing any linear slope down to `1` (and `1 / m`
eventually), while stating the exact `forall m, exists M` vs `exists M, forall m` quantifier gap
relative to `Problem3Verbal` without claiming to collapse it. `Problem3` itself remains open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LinearSpeedup
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Problem3

/-! ### 1. Finite State Retractions (`FinCode`), Typed Symbolic Machines (`SymMachine`), & Exact Step Compilation -/

def runCfgLs {M : Machine} : Nat -> Cfg M -> Bool ⊕ Cfg M
  | 0, c => .inr c
  | t + 1, c => match c.step with
    | .inl b => .inl b
    | .inr c' => runCfgLs t c'

private theorem runCfgLs_step_end {M : Machine} : forall (t : Nat) (c : Cfg M),
    (match runCfgLs t c with | .inl b => .inl b | .inr c' => c'.step) = runCfgLs (t + 1) c
  | 0, c => by dsimp only [runCfgLs]; cases c.step <;> rfl
  | t + 1, c => by dsimp only [runCfgLs]; cases c.step with | inl _ => rfl | inr c' => exact runCfgLs_step_end t c'

private theorem run_eq_runCfgLs (M : Machine) (n : Nat) : forall t : Nat, M.run n t = runCfgLs t (M.init n)
  | 0 => rfl
  | t + 1 => by dsimp only [Machine.run]; rw [run_eq_runCfgLs M n t]; exact runCfgLs_step_end t (M.init n)

structure FinCode (Q : Type) where
  card : Nat
  enc : Q -> Fin (card + 1)
  dec : Fin (card + 1) -> Q
  dec_enc : forall x : Q, dec (enc x) = x

def fcUnit : FinCode Unit where
  card := 0
  enc _ := ⟨0, Nat.succ_pos 0⟩
  dec _ := ()
  dec_enc x := by cases x; rfl

def fcBool : FinCode Bool where
  card := 1
  enc b := if b then ⟨1, by decide⟩ else ⟨0, by decide⟩
  dec i := decide (i.val = 1)
  dec_enc b := by cases b <;> rfl

def fcFin (K : Nat) : FinCode (Fin (K + 1)) where
  card := K
  enc x := x
  dec x := x
  dec_enc _ := rfl

def fcSum {A B : Type} (fa : FinCode A) (fb : FinCode B) : FinCode (A ⊕ B) where
  card := fa.card + fb.card + 1
  enc s := match s with
    | .inl a => ⟨(fa.enc a).val, by have := (fa.enc a).isLt; omega⟩
    | .inr b => ⟨(fa.card + 1) + (fb.enc b).val, by have := (fb.enc b).isLt; omega⟩
  dec i := if h : i.val < fa.card + 1 then .inl (fa.dec ⟨i.val, h⟩)
           else .inr (fb.dec ⟨i.val - (fa.card + 1), by have := i.isLt; omega⟩)
  dec_enc s := by
    cases s with
    | inl a =>
      dsimp only
      rw [dite_eq_left (fa.enc a).isLt]
      exact congrArg Sum.inl (fa.dec_enc a)
    | inr b =>
      dsimp only
      have hnlt : ¬ ((fa.card + 1) + (fb.enc b).val < fa.card + 1) := by omega
      rw [dite_eq_right hnlt]
      have hfin : (⟨(fa.card + 1) + (fb.enc b).val - (fa.card + 1), by have := (fb.enc b).isLt; omega⟩ : Fin (fb.card + 1)) = fb.enc b := by
        apply Fin.ext; dsimp only; omega
      rw [hfin, fb.dec_enc b]

private theorem div_mod_pair_ls (M : Nat) (hM : 0 < M) : forall (a b : Nat), b < M ->
    (b + M * a) / M = a ∧ (b + M * a) % M = b
  | 0, b, hb => by rw [Nat.mul_zero, Nat.add_zero]; exact ⟨Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb⟩
  | a + 1, b, hb => by
    have ⟨ihd, ihm⟩ := div_mod_pair_ls M hM a b hb
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨by rw [Nat.add_div_right _ hM, ihd], by rw [Nat.add_mod_right, ihm]⟩

def fcProd {A B : Type} (fa : FinCode A) (fb : FinCode B) : FinCode (A × B) where
  card := (fa.card + 1) * (fb.card + 1) - 1
  enc p := ⟨(fb.enc p.2).val + (fb.card + 1) * (fa.enc p.1).val, by
    have ha : (fa.enc p.1).val + 1 ≤ fa.card + 1 := (fa.enc p.1).isLt
    have hb : (fb.enc p.2).val < fb.card + 1 := (fb.enc p.2).isLt
    have hm := Nat.mul_le_mul_left (fb.card + 1) ha
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (fb.card + 1) (fa.card + 1)] at hm
    have hpos : 1 ≤ (fa.card + 1) * (fb.card + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega⟩
  dec i := (
    fa.dec ⟨i.val / (fb.card + 1), by
      have hi := i.isLt
      have hpos : 1 ≤ (fa.card + 1) * (fb.card + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hi' : i.val < (fa.card + 1) * (fb.card + 1) := by omega
      apply Classical.byContradiction; intro hge
      have hmul := Nat.mul_le_mul_left (fb.card + 1) (show fa.card + 1 ≤ i.val / (fb.card + 1) by omega)
      have hle := Nat.mul_div_le i.val (fb.card + 1)
      rw [Nat.mul_comm (fb.card + 1) (fa.card + 1)] at hmul; omega⟩,
    fb.dec ⟨i.val % (fb.card + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
  dec_enc p := by
    rcases p with ⟨a, b⟩; dsimp only
    have ⟨hd, hm⟩ := div_mod_pair_ls (fb.card + 1) (Nat.succ_pos _) (fa.enc a).val (fb.enc b).val (fb.enc b).isLt
    have hfa : (⟨((fb.enc b).val + (fb.card + 1) * (fa.enc a).val) / (fb.card + 1), by rw [hd]; exact (fa.enc a).isLt⟩ : Fin (fa.card + 1)) = fa.enc a := by
      apply Fin.ext; exact hd
    have hfb : (⟨((fb.enc b).val + (fb.card + 1) * (fa.enc a).val) % (fb.card + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (fb.card + 1)) = fb.enc b := by
      apply Fin.ext; exact hm
    rw [hfa, hfb, fa.dec_enc a, fb.dec_enc b]

def fcOption {A : Type} (fa : FinCode A) : FinCode (Option A) where
  card := (fcSum fcUnit fa).card
  enc o := (fcSum fcUnit fa).enc (match o with | none => .inl () | some a => .inr a)
  dec i := match (fcSum fcUnit fa).dec i with | .inl _ => none | .inr a => some a
  dec_enc o := by cases o <;> simp [(fcSum fcUnit fa).dec_enc]

def fcVec (S : Nat) : (B : Nat) -> FinCode (Fin B -> Fin (S + 1))
  | 0 => {
      card := 0
      enc := fun _ => ⟨0, Nat.succ_pos 0⟩
      dec := fun _ i => nomatch i.isLt
      dec_enc := fun f => by funext i; exact nomatch i.isLt }
  | B + 1 =>
    let fp := fcProd (fcFin S) (fcVec S B)
    { card := fp.card
      enc := fun f => fp.enc (f ⟨0, Nat.succ_pos B⟩, fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      dec := fun k idx =>
        let p := fp.dec k
        if h0 : idx.val = 0 then p.1 else p.2 ⟨idx.val - 1, by have := idx.isLt; omega⟩
      dec_enc := fun f => by
        funext ⟨v, hv⟩; dsimp only [fp]; rw [ (fcProd (fcFin S) (fcVec S B)).dec_enc ]
        cases v with
        | zero => rw [dite_eq_left rfl]
        | succ v' =>
          rw [dite_eq_right (by omega)]; dsimp only
          exact congrArg f (by apply Fin.ext; dsimp only; omega) }

structure SymCfg (Q : Type) (s : Nat) where
  state : Q
  head : Int
  tape : Int -> Fin (s + 3)

structure SymMachine (Q : Type) (s : Nat) where
  q0 : Q
  step : Q -> Fin (s + 3) -> Bool ⊕ (Q × Fin (s + 3) × Move)

def initTapeLs (s n : Nat) : Int -> Fin (s + 3) :=
  ({ q := 0, s := s, δ := fun _ _ => .inl false } : Machine).init n |>.tape

private theorem machine_init_tape_eq_ls (M : Machine) (n : Nat) : (M.init n).tape = initTapeLs M.s n := rfl

def SymMachine.init {Q : Type} {s : Nat} (SM : SymMachine Q s) (n : Nat) : SymCfg Q s :=
  { state := SM.q0, head := 0, tape := initTapeLs s n }

def SymMachine.stepCfg {Q : Type} {s : Nat} (SM : SymMachine Q s) (c : SymCfg Q s) : Bool ⊕ SymCfg Q s :=
  match SM.step c.state (c.tape c.head) with
  | .inl b => .inl b
  | .inr (q', a', mv) => .inr { state := q', head := mv.apply c.head, tape := fun i => if i = c.head then a' else c.tape i }

def SymMachine.runSym {Q : Type} {s : Nat} (SM : SymMachine Q s) : Nat -> SymCfg Q s -> Bool ⊕ SymCfg Q s
  | 0, c => .inr c
  | t + 1, c => match SM.stepCfg c with
    | .inl b => .inl b
    | .inr c' => SM.runSym t c'

private theorem runSym_add {Q : Type} {s : Nat} (SM : SymMachine Q s) :
    forall (t1 t2 : Nat) (c : SymCfg Q s),
      SM.runSym (t1 + t2) c = (match SM.runSym t1 c with | .inl b => .inl b | .inr c1 => SM.runSym t2 c1)
  | 0, t2, c => by rw [Nat.zero_add]; rfl
  | t1 + 1, t2, c => by
    rw [Nat.succ_add]; dsimp only [SymMachine.runSym]
    cases SM.stepCfg c with
    | inl _ => rfl
    | inr c' => exact runSym_add SM t1 t2 c'

private theorem runSym_mono_inl {Q : Type} {s : Nat} (SM : SymMachine Q s) :
    forall {t1 t2 : Nat} {c : SymCfg Q s} {b : Bool}, t1 ≤ t2 -> SM.runSym t1 c = .inl b -> SM.runSym t2 c = .inl b := by
  intro t1 t2 c b hle h1
  rw [show t2 = t1 + (t2 - t1) by omega, runSym_add, h1]

def swap0Fin {K : Nat} (p0 i : Fin (K + 1)) : Fin (K + 1) :=
  if i = ⟨0, Nat.succ_pos K⟩ then p0
  else if i = p0 then ⟨0, Nat.succ_pos K⟩
  else i

private theorem swap0Fin_zero {K : Nat} (p0 : Fin (K + 1)) : swap0Fin p0 ⟨0, Nat.succ_pos K⟩ = p0 := by
  unfold swap0Fin; exact ite_eq_left rfl

private theorem swap0Fin_self {K : Nat} (p0 : Fin (K + 1)) : swap0Fin p0 p0 = ⟨0, Nat.succ_pos K⟩ := by
  unfold swap0Fin
  by_cases h0 : p0 = ⟨0, Nat.succ_pos K⟩
  · rw [ite_eq_left h0]; exact h0
  · rw [ite_eq_right h0, ite_eq_left rfl]

private theorem swap0Fin_invol {K : Nat} (p0 i : Fin (K + 1)) : swap0Fin p0 (swap0Fin p0 i) = i := by
  by_cases hi0 : i = ⟨0, Nat.succ_pos K⟩
  · subst hi0; rw [swap0Fin_zero, swap0Fin_self]
  · by_cases hip : i = p0
    · subst hip; rw [swap0Fin_self, swap0Fin_zero]
    · have h1 : swap0Fin p0 i = i := by unfold swap0Fin; rw [ite_eq_right hi0, ite_eq_right hip]
      rw [h1, h1]

def compileSymMachine {Q : Type} {s : Nat} (SM : SymMachine Q s) (FC : FinCode Q) : Machine where
  q := FC.card
  s := s
  δ i a := match SM.step (FC.dec (swap0Fin (FC.enc SM.q0) i)) a with
    | .inl b => .inl b
    | .inr (q', a', mv) => .inr (swap0Fin (FC.enc SM.q0) (FC.enc q'), a', mv)

private def mapSymCfg {Q : Type} {s : Nat} (SM : SymMachine Q s) (FC : FinCode Q) (c : SymCfg Q s) :
    Cfg (compileSymMachine SM FC) :=
  { state := swap0Fin (FC.enc SM.q0) (FC.enc c.state), head := c.head, tape := c.tape }

private theorem runCfg_mapSymCfg {Q : Type} {s : Nat} (SM : SymMachine Q s) (FC : FinCode Q) :
    forall (t : Nat) (c : SymCfg Q s),
      runCfgLs t (mapSymCfg SM FC c) = (match SM.runSym t c with | .inl b => .inl b | .inr c' => .inr (mapSymCfg SM FC c'))
  | 0, _ => rfl
  | t + 1, c => by
    dsimp only [runCfgLs, SymMachine.runSym]
    have hstep : (mapSymCfg SM FC c).step =
        (match SM.stepCfg c with | .inl b => .inl b | .inr c' => .inr (mapSymCfg SM FC c')) := by
      unfold Cfg.step SymMachine.stepCfg mapSymCfg compileSymMachine; dsimp only
      rw [swap0Fin_invol, FC.dec_enc]
      cases SM.step c.state (c.tape c.head) with
      | inl _ => rfl
      | inr tr => rcases tr with ⟨q', a', mv⟩; rfl
    rw [hstep]
    cases SM.stepCfg c with
    | inl _ => rfl
    | inr c' => exact runCfg_mapSymCfg SM FC t c'

/-- Exact 1-for-1 step and halting compilation of any typed symbolic one-tape machine
`SM : SymMachine Q s` over a finite state type `Q` (`FinCode Q`) into `Rule30Problem3.Machine`
(`symMachine_compilation_exact_step_simulation`). -/
theorem symMachine_compilation_exact_step_simulation {Q : Type} {s : Nat}
    (SM : SymMachine Q s) (FC : FinCode Q) (n t : Nat) (b : Bool) :
    (SM.runSym t (SM.init n) = .inl b ↔ (compileSymMachine SM FC).run n t = .inl b) ∧
    (forall T : Nat -> Nat, (forall m : Nat, SM.runSym (T m) (SM.init m) = .inl (center m)) ->
      Computes (compileSymMachine SM FC) center T) := by
  have hinit_all : forall m : Nat, (compileSymMachine SM FC).init m = mapSymCfg SM FC (SM.init m) := fun m => by
    cases h1 : (compileSymMachine SM FC).init m; cases h2 : mapSymCfg SM FC (SM.init m)
    have hs : ((compileSymMachine SM FC).init m).state = (mapSymCfg SM FC (SM.init m)).state := (swap0Fin_self (FC.enc SM.q0)).symm
    have hh : ((compileSymMachine SM FC).init m).head = (mapSymCfg SM FC (SM.init m)).head := rfl
    have ht : ((compileSymMachine SM FC).init m).tape = (mapSymCfg SM FC (SM.init m)).tape := rfl
    rw [h1, h2] at hs hh ht; dsimp only at hs hh ht; subst hs; subst hh; subst ht; rfl
  have hiff : SM.runSym t (SM.init n) = .inl b ↔ (compileSymMachine SM FC).run n t = .inl b := by
    rw [run_eq_runCfgLs, hinit_all n, runCfg_mapSymCfg]
    cases SM.runSym t (SM.init n) with
    | inl b' =>
      dsimp only
      exact Iff.intro (fun h => by injection h with hb; subst hb; rfl) (fun h => by injection h with hb; subst hb; rfl)
    | inr _ => dsimp only; exact Iff.intro (fun h => nomatch h) (fun h => nomatch h)
  refine ⟨hiff, fun T hT m => ?_⟩
  rw [run_eq_runCfgLs, hinit_all m, runCfg_mapSymCfg, hT m]

/-! ### 2. `3 * B`-Cell Local Window `B`-Step Macro-Simulator (`macroEvalB`) & Exact Soundness -/

abbrev BlkLs (M : Machine) (B : Nat) : Type := Fin B -> Fin (M.s + 3)
abbrev Win3Ls (M : Machine) (B : Nat) : Type := Fin (3 * B) -> Fin (M.s + 3)

def assembleWin3 {M : Machine} {B : Nat} (bL bM bR : BlkLs M B) : Win3Ls M B :=
  fun idx =>
    if h1 : idx.val < B then bL ⟨idx.val, h1⟩
    else if h2 : idx.val < 2 * B then bM ⟨idx.val - B, by omega⟩
    else bR ⟨idx.val - 2 * B, by have := idx.isLt; omega⟩

def sliceBlk0 {M : Machine} {B : Nat} (w : Win3Ls M B) : BlkLs M B :=
  fun r => w ⟨r.val, by have := r.isLt; omega⟩

def sliceBlk1 {M : Machine} {B : Nat} (w : Win3Ls M B) : BlkLs M B :=
  fun r => w ⟨B + r.val, by have := r.isLt; omega⟩

def sliceBlk2 {M : Machine} {B : Nat} (w : Win3Ls M B) : BlkLs M B :=
  fun r => w ⟨2 * B + r.val, by have := r.isLt; omega⟩

private theorem assemble_slices_eq {M : Machine} {B : Nat} (w : Win3Ls M B) :
    assembleWin3 (sliceBlk0 w) (sliceBlk1 w) (sliceBlk2 w) = w := by
  funext ⟨i, hi⟩; unfold assembleWin3 sliceBlk0 sliceBlk1 sliceBlk2
  by_cases h1 : i < B
  · rw [dite_eq_left h1]
  · rw [dite_eq_right h1]
    by_cases h2 : i < 2 * B
    · rw [dite_eq_left h2]; exact congrArg w (by apply Fin.ext; dsimp only; omega)
    · rw [dite_eq_right h2]; exact congrArg w (by apply Fin.ext; dsimp only; omega)

def moveOffsetNat (mv : Move) (pos : Nat) : Nat :=
  match mv with
  | .left => pos - 1
  | .stay => pos
  | .right => pos + 1

private theorem moveOffsetNat_int (mv : Move) (base : Int) (pos : Nat) (hpos : 1 ≤ pos) :
    mv.apply (base + (pos : Int)) = base + ((moveOffsetNat mv pos : Nat) : Int) := by
  cases mv <;> dsimp only [Move.apply, moveOffsetNat] <;> omega

def macroLoopLs (M : Machine) (B : Nat) :
    Nat -> Fin (M.q + 1) -> Nat -> Win3Ls M B -> Bool ⊕ (Fin (M.q + 1) × Nat × Win3Ls M B)
  | 0, q, pos, w => .inr (q, pos, w)
  | k + 1, q, pos, w =>
    if hlt : pos < 3 * B then
      match M.δ q (w ⟨pos, hlt⟩) with
      | .inl b => .inl b
      | .inr (q', a', mv) =>
        let w' : Win3Ls M B := fun idx => if idx.val = pos then a' else w idx
        macroLoopLs M B k q' (moveOffsetNat mv pos) w'
    else .inr (q, pos, w)

private theorem cfg_eq_ls {M : Machine} {c1 c2 : Cfg M}
    (h1 : c1.state = c2.state) (h2 : c1.head = c2.head) (h3 : c1.tape = c2.tape) : c1 = c2 := by
  cases c1; cases c2; dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

theorem macroLoopLs_sound (M : Machine) (B : Nat) (base : Int) :
    forall (k : Nat) (q : Fin (M.q + 1)) (pos : Nat) (w : Win3Ls M B) (c : Cfg M),
      k ≤ pos -> pos + k < 3 * B ->
      c.state = q -> c.head = base + (pos : Int) ->
      (forall idx : Fin (3 * B), c.tape (base + (idx.val : Int)) = w idx) ->
      (match macroLoopLs M B k q pos w with
       | .inl b => runCfgLs k c = .inl b
       | .inr (q', pos', w') =>
         pos' < 3 * B ∧
         exists c' : Cfg M, runCfgLs k c = .inr c' ∧
           c'.state = q' ∧ c'.head = base + (pos' : Int) ∧
           (forall idx : Fin (3 * B), c'.tape (base + (idx.val : Int)) = w' idx) ∧
           (forall x : Int, (x < base ∨ base + ((3 * B : Nat) : Int) ≤ x) -> c'.tape x = c.tape x))
  | 0, q, pos, w, c, _, hhi, hq, hh, htp => by
    dsimp only [macroLoopLs, runCfgLs]
    exact ⟨by omega, c, rfl, hq, hh, htp, fun _ _ => rfl⟩
  | k + 1, q, pos, w, c, hlo, hhi, hq, hh, htp => by
    have hlt : pos < 3 * B := by omega
    have hpos1 : 1 ≤ pos := by omega
    dsimp only [macroLoopLs, runCfgLs]; rw [dite_eq_left hlt]
    have hread : c.tape c.head = w ⟨pos, hlt⟩ := by rw [hh]; exact htp ⟨pos, hlt⟩
    unfold Cfg.step; rw [hq, hread]
    cases hδ : M.δ q (w ⟨pos, hlt⟩) with
    | inl b => rfl
    | inr tr =>
      rcases tr with ⟨q1, a1, mv⟩; dsimp only
      let c1 : Cfg M := { state := q1, head := mv.apply c.head, tape := fun x => if x = c.head then a1 else c.tape x }
      let w1 : Win3Ls M B := fun idx => if idx.val = pos then a1 else w idx
      have hlo1 : k ≤ moveOffsetNat mv pos := by cases mv <;> dsimp only [moveOffsetNat] <;> omega
      have hhi1 : moveOffsetNat mv pos + k < 3 * B := by cases mv <;> dsimp only [moveOffsetNat] <;> omega
      have hh1 : c1.head = base + ((moveOffsetNat mv pos : Nat) : Int) := by
        dsimp only [c1]; rw [hh]; exact moveOffsetNat_int mv base pos hpos1
      have htp1 : forall idx : Fin (3 * B), c1.tape (base + (idx.val : Int)) = w1 idx := by
        intro idx; dsimp only [c1, w1]; rw [hh]
        by_cases heq : idx.val = pos
        · rw [ite_eq_left (by omega), ite_eq_left heq]
        · rw [ite_eq_right (by omega), ite_eq_right heq]; exact htp idx
      have ih := macroLoopLs_sound M B base k q1 (moveOffsetNat mv pos) w1 c1 hlo1 hhi1 rfl hh1 htp1
      cases hml : macroLoopLs M B k q1 (moveOffsetNat mv pos) w1 with
      | inl b => rw [hml] at ih; exact ih
      | inr res =>
        rcases res with ⟨q', pos', w'⟩; rw [hml] at ih
        obtain ⟨hp_lt, c', hrc', hq', hh', htp', hout'⟩ := ih
        refine ⟨hp_lt, c', hrc', hq', hh', htp', fun x hx => ?_⟩
        rw [hout' x hx]; dsimp only [c1]; rw [ite_eq_right (by rw [hh]; omega)]

/-! ### 2b. Binary Input Tape Characterization & Prefix Accumulator (`bitLenLs`, `prefixValLs`) -/

def bitLenLs (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

private theorem succ_le_two_pow_ls : forall k : Nat, k + 1 ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by have ih := succ_le_two_pow_ls k; rw [Nat.pow_succ]; omega

theorem lt_two_pow_bitLenLs (n : Nat) : n < 2 ^ bitLenLs n := by
  unfold bitLenLs
  by_cases h : n = 0
  · subst h; decide
  · rw [ite_eq_right h]; exact Nat.lt_log2_self

theorem two_pow_le_of_lt_bitLenLs {n k : Nat} (hk : k < bitLenLs n) : 2 ^ k ≤ n := by
  unfold bitLenLs at hk
  by_cases h : n = 0
  · subst h; rw [ite_eq_left rfl] at hk; omega
  · rw [ite_eq_right h] at hk
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (show k ≤ n.log2 by omega)) (Nat.log2_self_le h)

theorem bitLenLs_le_self (n : Nat) : bitLenLs n ≤ n := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have hpos : 1 ≤ bitLenLs n := by unfold bitLenLs; rw [ite_eq_right h0]; omega
    have h1 : bitLenLs n ≤ 2 ^ (bitLenLs n - 1) := by
      have hs := succ_le_two_pow_ls (bitLenLs n - 1); omega
    exact Nat.le_trans h1 (two_pow_le_of_lt_bitLenLs (by omega))

def prefixValLs (n : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => prefixValLs n k + (if n.testBit k then 2 ^ k else 0)

theorem prefixValLs_eq_mod (n : Nat) : forall k : Nat, prefixValLs n k = n % (2 ^ k)
  | 0 => by dsimp only [prefixValLs]; rw [Nat.pow_zero, Nat.mod_one]
  | k + 1 => by
    dsimp only [prefixValLs]; rw [prefixValLs_eq_mod n k]
    let P := 2 ^ k
    have hP : 0 < P := Nat.pow_pos (by decide)
    have hd1 := Nat.div_add_mod n P
    have hd2 := Nat.div_add_mod (n / P) 2
    have hm1 : n % P < P := Nat.mod_lt n hP
    have hm2 : (n / P) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hdecomp : (n % P + P * ((n / P) % 2)) + (2 * P) * ((n / P) / 2) = n := by
      calc (n % P + P * ((n / P) % 2)) + (2 * P) * ((n / P) / 2)
          = P * (2 * ((n / P) / 2) + (n / P) % 2) + n % P := by
            rw [Nat.mul_add, ← Nat.mul_assoc P 2 _, Nat.mul_comm P 2]; omega
        _ = P * (n / P) + n % P := by rw [hd2]
        _ = n := hd1
    have hrem_lt : n % P + P * ((n / P) % 2) < 2 * P := by
      rcases (by omega : (n / P) % 2 = 0 ∨ (n / P) % 2 = 1) with h0 | h1
      · rw [h0, Nat.mul_zero]; omega
      · rw [h1, Nat.mul_one]; omega
    have hmod2 : n % (2 * P) = n % P + P * ((n / P) % 2) := by
      have h := (div_mod_pair_ls (2 * P) (by omega) ((n / P) / 2) (n % P + P * ((n / P) % 2)) hrem_lt).2
      rwa [hdecomp] at h
    have hpow : 2 ^ (k + 1) = 2 * P := by dsimp only [P]; rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, hmod2]
    have htb : n.testBit k = ((n / P) % 2 != 0) := by
      dsimp only [P]; unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, Nat.and_comm 1 _, Nat.and_one_is_mod]
    rw [htb]
    rcases (by omega : (n / P) % 2 = 0 ∨ (n / P) % 2 = 1) with h0 | h1
    · rw [h0]; simp [P]
    · rw [h1]; simp [P]

theorem initTapeLs_neg (s n : Nat) (x : Int) (hx : x < 0) : initTapeLs s n x = ⟨0, by omega⟩ := by
  unfold initTapeLs Machine.init; dsimp only; exact ite_eq_right (by omega)

theorem initTapeLs_of_lt_pow (s n k : Nat) (h : n < 2 ^ k) : initTapeLs s n (k : Int) = ⟨0, by omega⟩ := by
  unfold initTapeLs Machine.init; dsimp only
  have htk : (k : Int).toNat = k := rfl
  exact ite_eq_right (by rw [htk]; omega)

theorem initTapeLs_of_pow_le (s n k : Nat) (h : 2 ^ k ≤ n) :
    initTapeLs s n (k : Int) = (if n.testBit k = true then ⟨2, by omega⟩ else ⟨1, by omega⟩) := by
  unfold initTapeLs Machine.init; dsimp only
  have htk : (k : Int).toNat = k := rfl
  have hcond : 0 ≤ (k : Int) ∧ 2 ^ (k : Int).toNat ≤ n := ⟨Int.natCast_nonneg k, by rw [htk]; exact h⟩
  rw [ite_eq_left hcond]
  cases htb : n.testBit k <;> simp [htk, htb]

/-! ### 3. 3-Phase Symbolic Speedup Machine (`PrefixScan` + `PackPhase` + `MacroPhase`, Headline 2) -/

private theorem runCfgLs_add {M : Machine} : forall (t1 t2 : Nat) (c : Cfg M),
    runCfgLs (t1 + t2) c = (match runCfgLs t1 c with | .inl b => .inl b | .inr c1 => runCfgLs t2 c1)
  | 0, t2, c => by rw [Nat.zero_add]; rfl
  | t1 + 1, t2, c => by
    rw [Nat.succ_add]; dsimp only [runCfgLs]
    cases c.step with
    | inl _ => rfl
    | inr c' => exact runCfgLs_add t1 t2 c'

private theorem symCfg_eq {Q : Type} {s : Nat} {c1 c2 : SymCfg Q s}
    (h1 : c1.state = c2.state) (h2 : c1.head = c2.head) (h3 : c1.tape = c2.tape) : c1 = c2 := by
  cases c1; cases c2; dsimp only at h1 h2 h3; subst h1; subst h2; subst h3; rfl

private theorem updTape_self {α : Type} (tp : Int -> α) (x : Int) :
    (fun i => if i = x then tp x else tp i) = tp := by
  funext i; by_cases h : i = x
  · rw [ite_eq_left h, h]
  · rw [ite_eq_right h]

def superS (M : Machine) (b : Nat) : Nat := (fcVec (M.s + 2) (b + 2)).card + 1

def zeroBlkLs (M : Machine) (B : Nat) : BlkLs M B := fun _ => ⟨0, by omega⟩

def packSym (M : Machine) (b : Nat) (blk : BlkLs M (b + 2)) : Fin (superS M b + 3) :=
  let code := (fcVec (M.s + 2) (b + 2)).enc blk
  ⟨3 + code.val, by have := code.isLt; dsimp only [superS]; omega⟩

def decodeSuperSym (M : Machine) (b : Nat) (a : Fin (superS M b + 3)) : BlkLs M (b + 2) :=
  if h : 3 ≤ a.val then
    (fcVec (M.s + 2) (b + 2)).dec ⟨a.val - 3, by have := a.isLt; dsimp only [superS] at *; omega⟩
  else zeroBlkLs M (b + 2)

private theorem decode_packSym (M : Machine) (b : Nat) (blk : BlkLs M (b + 2)) :
    decodeSuperSym M b (packSym M b blk) = blk := by
  unfold decodeSuperSym packSym; dsimp only
  rw [dite_eq_left (by omega)]
  have hfin : (⟨3 + ((fcVec (M.s + 2) (b + 2)).enc blk).val - 3, by have := ((fcVec (M.s + 2) (b + 2)).enc blk).isLt; omega⟩ : Fin ((fcVec (M.s + 2) (b + 2)).card + 1)) =
      (fcVec (M.s + 2) (b + 2)).enc blk := by apply Fin.ext; dsimp only; omega
  rw [hfin, (fcVec (M.s + 2) (b + 2)).dec_enc]

private theorem decode_zero_sym (M : Machine) (b : Nat) {h0 : 0 < superS M b + 3} :
    decodeSuperSym M b ⟨0, h0⟩ = zeroBlkLs M (b + 2) := by
  unfold decodeSuperSym; apply dite_eq_right; dsimp only; omega

private theorem packSym_ge_three (M : Machine) (b : Nat) (blk : BlkLs M (b + 2)) :
    3 ≤ (packSym M b blk).val := by unfold packSym; dsimp only; omega

def rawToOrigLs (M : Machine) {s' : Nat} (a : Fin (s' + 3)) : Fin (M.s + 3) :=
  if a.val = 1 then ⟨1, by omega⟩ else if a.val = 2 then ⟨2, by omega⟩ else ⟨0, by omega⟩

private theorem rawToOrig_initTape (M : Machine) (s' n : Nat) (x : Int) :
    rawToOrigLs M (initTapeLs s' n x) = initTapeLs M.s n x := by
  by_cases hx : x < 0
  · rw [initTapeLs_neg _ _ x hx, initTapeLs_neg _ _ x hx]; rfl
  · have hx_eq : (x.toNat : Int) = x := by omega
    rw [← hx_eq]
    by_cases hp : 2 ^ x.toNat ≤ n
    · rw [initTapeLs_of_pow_le _ _ _ hp, initTapeLs_of_pow_le _ _ _ hp]
      cases n.testBit x.toNat <;> rfl
    · have hlt : n < 2 ^ x.toNat := by omega
      rw [initTapeLs_of_lt_pow _ _ _ hlt, initTapeLs_of_lt_pow _ _ _ hlt]; rfl

def setBlkLs {M : Machine} {B : Nat} (blk : BlkLs M B) (r : Fin B) (v : Fin (M.s + 3)) : BlkLs M B :=
  fun idx => if idx = r then v else blk idx

inductive SpeedStateLs (M : Machine) (b K0 : Nat) where
  | prefScan (k : Fin (K0 + 1)) (acc : Fin ((2 ^ K0 - 1) + 1))
  | prefBack (rem : Fin (K0 + 1))
  | packSeek
  | packRead (r : Fin (b + 2)) (tup : BlkLs M (b + 2))
  | packPeek (tup : BlkLs M (b + 2))
  | packBack (tup : BlkLs M (b + 2)) (more : Bool)
  | packWrite (tup : BlkLs M (b + 2)) (more : Bool)
  | packRewind
  | packStep0
  | macroStart (q : Fin (M.q + 1)) (r : Fin (b + 2))
  | macroReadL (q : Fin (M.q + 1)) (r : Fin (b + 2)) (bM : BlkLs M (b + 2))
  | macroPassM (q : Fin (M.q + 1)) (r : Fin (b + 2)) (bL bM : BlkLs M (b + 2))
  | macroEvalR (q : Fin (M.q + 1)) (r : Fin (b + 2)) (bL bM : BlkLs M (b + 2))
  | macroWriteM (q : Fin (M.q + 1)) (dJ : Fin 3) (r : Fin (b + 2)) (bL' bM' : BlkLs M (b + 2))
  | macroWriteL (q : Fin (M.q + 1)) (dJ : Fin 3) (r : Fin (b + 2)) (bL' : BlkLs M (b + 2))
  | macroPadStay (q : Fin (M.q + 1)) (r : Fin (b + 2))
  | macroStepR (q : Fin (M.q + 1)) (r : Fin (b + 2))

abbrev SpeedPayload (M : Machine) (b K0 : Nat) : Type :=
  Fin 17 × (Fin (K0 + 1) × (Fin ((2 ^ K0 - 1) + 1) × (Fin (M.q + 1) × (Fin 3 × (Fin (b + 2) × (Bool × (BlkLs M (b + 2) × BlkLs M (b + 2))))))))

def toSpeedPayload {M : Machine} {b K0 : Nat} (st : SpeedStateLs M b K0) : SpeedPayload M b K0 :=
  let k0 : Fin (K0 + 1) := ⟨0, Nat.succ_pos K0⟩
  let a0 : Fin ((2 ^ K0 - 1) + 1) := ⟨0, Nat.succ_pos _⟩
  let q0 : Fin (M.q + 1) := ⟨0, Nat.succ_pos M.q⟩
  let d0 : Fin 3 := ⟨0, by decide⟩
  let r0 : Fin (b + 2) := ⟨0, by omega⟩
  let zB : BlkLs M (b + 2) := zeroBlkLs M (b + 2)
  match st with
  | .prefScan k acc => (⟨0, by decide⟩, (k, (acc, (q0, (d0, (r0, (false, (zB, zB))))))))
  | .prefBack rem => (⟨1, by decide⟩, (rem, (a0, (q0, (d0, (r0, (false, (zB, zB))))))))
  | .packSeek => (⟨2, by decide⟩, (k0, (a0, (q0, (d0, (r0, (false, (zB, zB))))))))
  | .packRead r tup => (⟨3, by decide⟩, (k0, (a0, (q0, (d0, (r, (false, (tup, zB))))))))
  | .packPeek tup => (⟨4, by decide⟩, (k0, (a0, (q0, (d0, (r0, (false, (tup, zB))))))))
  | .packBack tup more => (⟨5, by decide⟩, (k0, (a0, (q0, (d0, (r0, (more, (tup, zB))))))))
  | .packWrite tup more => (⟨6, by decide⟩, (k0, (a0, (q0, (d0, (r0, (more, (tup, zB))))))))
  | .packRewind => (⟨7, by decide⟩, (k0, (a0, (q0, (d0, (r0, (false, (zB, zB))))))))
  | .packStep0 => (⟨8, by decide⟩, (k0, (a0, (q0, (d0, (r0, (false, (zB, zB))))))))
  | .macroStart q r => (⟨9, by decide⟩, (k0, (a0, (q, (d0, (r, (false, (zB, zB))))))))
  | .macroReadL q r bM => (⟨10, by decide⟩, (k0, (a0, (q, (d0, (r, (false, (bM, zB))))))))
  | .macroPassM q r bL bM => (⟨11, by decide⟩, (k0, (a0, (q, (d0, (r, (false, (bL, bM))))))))
  | .macroEvalR q r bL bM => (⟨12, by decide⟩, (k0, (a0, (q, (d0, (r, (false, (bL, bM))))))))
  | .macroWriteM q dJ r bL' bM' => (⟨13, by decide⟩, (k0, (a0, (q, (dJ, (r, (false, (bL', bM'))))))))
  | .macroWriteL q dJ r bL' => (⟨14, by decide⟩, (k0, (a0, (q, (dJ, (r, (false, (bL', zB))))))))
  | .macroPadStay q r => (⟨15, by decide⟩, (k0, (a0, (q, (d0, (r, (false, (zB, zB))))))))
  | .macroStepR q r => (⟨16, by decide⟩, (k0, (a0, (q, (d0, (r, (false, (zB, zB))))))))

def ofSpeedPayload {M : Machine} {b K0 : Nat} (p : SpeedPayload M b K0) : SpeedStateLs M b K0 :=
  match p with
  | (tag, (k, (acc, (q, (dJ, (r, (more, (b1, b2)))))))) =>
    match tag.val with
    | 0 => .prefScan k acc
    | 1 => .prefBack k
    | 2 => .packSeek
    | 3 => .packRead r b1
    | 4 => .packPeek b1
    | 5 => .packBack b1 more
    | 6 => .packWrite b1 more
    | 7 => .packRewind
    | 8 => .packStep0
    | 9 => .macroStart q r
    | 10 => .macroReadL q r b1
    | 11 => .macroPassM q r b1 b2
    | 12 => .macroEvalR q r b1 b2
    | 13 => .macroWriteM q dJ r b1 b2
    | 14 => .macroWriteL q dJ r b1
    | 15 => .macroPadStay q r
    | _ => .macroStepR q r

def fcSpeedStateLs (M : Machine) (b K0 : Nat) : FinCode (SpeedStateLs M b K0) :=
  let fcK := fcVec (M.s + 2) (b + 2)
  let fcPay : FinCode (SpeedPayload M b K0) :=
    fcProd (fcFin 16) (fcProd (fcFin K0) (fcProd (fcFin (2 ^ K0 - 1))
      (fcProd (fcFin M.q) (fcProd (fcFin 2) (fcProd (fcFin (b + 1)) (fcProd fcBool (fcProd fcK fcK)))))))
  { card := fcPay.card
    enc := fun st => fcPay.enc (toSpeedPayload st)
    dec := fun i => ofSpeedPayload (fcPay.dec i)
    dec_enc := fun st => by rw [fcPay.dec_enc]; cases st <;> rfl }

def speedSymStep (M : Machine) (f : Nat -> Bool) (b K0 : Nat) :
    SpeedStateLs M b K0 -> Fin (superS M b + 3) -> Bool ⊕ (SpeedStateLs M b K0 × Fin (superS M b + 3) × Move)
  | .prefScan k acc, sym =>
    if sym.val = 0 then .inl (f acc.val)
    else
      let bitAdd := if sym.val = 2 then 2 ^ k.val else 0
      if hk : k.val + 1 < K0 + 1 then
        let acc' : Fin ((2 ^ K0 - 1) + 1) := ⟨(acc.val + bitAdd) % ((2 ^ K0 - 1) + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩
        .inr (.prefScan ⟨k.val + 1, hk⟩ acc', sym, .right)
      else
        .inr (.prefBack ⟨K0, Nat.lt_succ_self K0⟩, sym, .left)
  | .prefBack rem, sym =>
    if h0 : rem.val = 0 then .inr (.packSeek, packSym M b (zeroBlkLs M (b + 2)), .right)
    else .inr (.prefBack ⟨rem.val - 1, by have := rem.isLt; omega⟩, sym, .left)
  | .packSeek, sym =>
    if sym.val = 0 then .inr (.packSeek, sym, .right)
    else
      let t1 := setBlkLs (zeroBlkLs M (b + 2)) ⟨0, by omega⟩ (rawToOrigLs M sym)
      .inr (.packRead ⟨1, by omega⟩ t1, ⟨0, by omega⟩, .right)
  | .packRead r tup, sym =>
    let tup' := setBlkLs tup r (rawToOrigLs M sym)
    if hr : r.val + 1 < b + 2 then .inr (.packRead ⟨r.val + 1, hr⟩ tup', ⟨0, by omega⟩, .right)
    else .inr (.packPeek tup', ⟨0, by omega⟩, .right)
  | .packPeek tup, sym => .inr (.packBack tup (decide (sym.val ≠ 0)), sym, .left)
  | .packBack tup more, sym =>
    if sym.val < 3 then .inr (.packBack tup more, sym, .left)
    else .inr (.packWrite tup more, sym, .right)
  | .packWrite tup more, _ =>
    if more then .inr (.packSeek, packSym M b tup, .right)
    else .inr (.packRewind, packSym M b tup, .left)
  | .packRewind, sym =>
    if 3 ≤ sym.val then .inr (.packRewind, sym, .left)
    else .inr (.packStep0, sym, .right)
  | .packStep0, sym => .inr (.macroStart ⟨0, Nat.succ_pos M.q⟩ ⟨0, by omega⟩, sym, .right)
  | .macroStart q r, sym => .inr (.macroReadL q r (decodeSuperSym M b sym), sym, .left)
  | .macroReadL q r bM, sym => .inr (.macroPassM q r (decodeSuperSym M b sym) bM, sym, .right)
  | .macroPassM q r bL bM, sym => .inr (.macroEvalR q r bL bM, sym, .right)
  | .macroEvalR q r bL bM, sym =>
    let bR := decodeSuperSym M b sym
    match macroLoopLs M (b + 2) (b + 2) q ((b + 2) + r.val) (assembleWin3 bL bM bR) with
    | .inl ans => .inl ans
    | .inr (q', pos', w') =>
      let dJ : Fin 3 := ⟨(pos' / (b + 2)) % 3, Nat.mod_lt _ (by decide)⟩
      let r' : Fin (b + 2) := ⟨pos' % (b + 2), Nat.mod_lt _ (by omega)⟩
      .inr (.macroWriteM q' dJ r' (sliceBlk0 w') (sliceBlk1 w'), packSym M b (sliceBlk2 w'), .left)
  | .macroWriteM q' dJ r' bL' bM', _ => .inr (.macroWriteL q' dJ r' bL', packSym M b bM', .left)
  | .macroWriteL q' dJ r' bL', _ =>
    if dJ.val = 0 then .inr (.macroPadStay q' r', packSym M b bL', .stay)
    else if dJ.val = 1 then .inr (.macroPadStay q' r', packSym M b bL', .right)
    else .inr (.macroStepR q' r', packSym M b bL', .right)
  | .macroPadStay q' r', sym => .inr (.macroStart q' r', sym, .stay)
  | .macroStepR q' r', sym => .inr (.macroStart q' r', sym, .right)

def speedSymMachine (M : Machine) (f : Nat -> Bool) (b K0 : Nat) : SymMachine (SpeedStateLs M b K0) (superS M b) where
  q0 := .prefScan ⟨0, Nat.succ_pos K0⟩ ⟨0, Nat.succ_pos (2 ^ K0 - 1)⟩
  step := speedSymStep M f b K0

def origInitBlk (M : Machine) (B n J : Nat) : BlkLs M B :=
  fun r => initTapeLs M.s n ((B * J + r.val : Nat) : Int)

def packedStageTape (M : Machine) (b n J : Nat) : Int -> Fin (superS M b + 3) :=
  fun x =>
    if x < -1 then ⟨0, by omega⟩
    else if x = -1 then packSym M b (zeroBlkLs M (b + 2))
    else if x < (J : Int) then packSym M b (origInitBlk M (b + 2) n x.toNat)
    else if x < (((b + 2) * J : Nat) : Int) then ⟨0, by omega⟩
    else initTapeLs (superS M b) n x

def chunkMidTape (M : Machine) (b n J r : Nat) : Int -> Fin (superS M b + 3) :=
  fun x =>
    if x < -1 then ⟨0, by omega⟩
    else if x = -1 then packSym M b (zeroBlkLs M (b + 2))
    else if x < (J : Int) then packSym M b (origInitBlk M (b + 2) n x.toNat)
    else if x < (((b + 2) * J + r : Nat) : Int) then ⟨0, by omega⟩
    else initTapeLs (superS M b) n x

/-! #### Phase 1 Proof (`PrefixScan`) -/

private theorem phase1_scan_reach (M : Machine) (f : Nat -> Bool) (b K0 n : Nat) :
    forall (j : Nat) (hjK : j ≤ K0), (forall i : Nat, i < j -> 2 ^ i ≤ n) ->
      exists hacc : prefixValLs n j < (2 ^ K0 - 1) + 1,
        (speedSymMachine M f b K0).runSym j ((speedSymMachine M f b K0).init n) =
          .inr { state := .prefScan ⟨j, Nat.lt_succ_of_le hjK⟩ ⟨prefixValLs n j, hacc⟩,
                 head := (j : Int), tape := initTapeLs (superS M b) n }
  | 0, _, _ => ⟨Nat.succ_pos _, rfl⟩
  | j + 1, hjK, hall => by
    obtain ⟨hacc0, ih⟩ := phase1_scan_reach M f b K0 n j (by omega) (fun i hi => hall i (by omega))
    have hpow_j : 2 ^ j ≤ n := hall j (Nat.lt_succ_self j)
    have h2K0 : (2 ^ K0 - 1) + 1 = 2 ^ K0 := by have : 1 ≤ 2 ^ K0 := Nat.pow_pos (by decide); omega
    have hacc1 : prefixValLs n (j + 1) < (2 ^ K0 - 1) + 1 := by
      rw [prefixValLs_eq_mod, h2K0]
      exact Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) hjK)
    refine ⟨hacc1, ?_⟩
    have hadd := runSym_add (speedSymMachine M f b K0) j 1 ((speedSymMachine M f b K0).init n)
    rw [ih] at hadd; dsimp only at hadd; rw [hadd]
    dsimp only [SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
    have htp := initTapeLs_of_pow_le (superS M b) n j hpow_j
    have hnz : (initTapeLs (superS M b) n (j : Int)).val ≠ 0 := by rw [htp]; cases n.testBit j <;> simp
    rw [ite_eq_right hnz, dite_eq_left (show j + 1 < K0 + 1 by omega)]; dsimp only [Move.apply]
    apply congrArg Sum.inr; apply symCfg_eq
    · dsimp only
      have hbit : (if (initTapeLs (superS M b) n (j : Int)).val = 2 then 2 ^ j else 0) = (if n.testBit j then 2 ^ j else 0) := by
        rw [htp]; cases n.testBit j <;> simp
      have hmod_id : (prefixValLs n j + (if (initTapeLs (superS M b) n (j : Int)).val = 2 then 2 ^ j else 0)) % ((2 ^ K0 - 1) + 1) = prefixValLs n (j + 1) := by
        rw [hbit]; exact Nat.mod_eq_of_lt hacc1
      congr 1; apply Fin.ext; exact hmod_id
    · dsimp only; omega
    · exact updTape_self _ _

private theorem phase1_fast_halt_bitLen (M : Machine) (f : Nat -> Bool) (b K0 n : Nat) (hlt : n < 2 ^ K0) :
    (speedSymMachine M f b K0).runSym (bitLenLs n + 1) ((speedSymMachine M f b K0).init n) = .inl (f n) := by
  let m := bitLenLs n
  have hmK : m ≤ K0 := by
    apply Classical.byContradiction; intro hgt
    have := two_pow_le_of_lt_bitLenLs (show K0 < m by omega); omega
  obtain ⟨hacc, hreach⟩ := phase1_scan_reach M f b K0 n m hmK (fun i hi => two_pow_le_of_lt_bitLenLs hi)
  have hadd := runSym_add (speedSymMachine M f b K0) m 1 ((speedSymMachine M f b K0).init n)
  rw [hreach] at hadd; dsimp only at hadd; change (speedSymMachine M f b K0).runSym (m + 1) _ = _; rw [hadd]
  dsimp only [SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
  have hz : (initTapeLs (superS M b) n (m : Int)).val = 0 := by
    rw [initTapeLs_of_lt_pow (superS M b) n m (lt_two_pow_bitLenLs n)]
  rw [ite_eq_left hz]; dsimp only
  have hpv : prefixValLs n m = n := by rw [prefixValLs_eq_mod]; exact Nat.mod_eq_of_lt (lt_two_pow_bitLenLs n)
  exact congrArg (fun v => Sum.inl (f v)) hpv

private theorem phase1_to_pack (M : Machine) (f : Nat -> Bool) (b K0 n : Nat) (hge : 2 ^ K0 ≤ n) :
    (speedSymMachine M f b K0).runSym (2 * K0 + 2) ((speedSymMachine M f b K0).init n) =
      .inr { state := .packSeek, head := 0, tape := packedStageTape M b n 0 } := by
  let SM := speedSymMachine M f b K0
  obtain ⟨_, hreach⟩ := phase1_scan_reach M f b K0 n K0 (Nat.le_refl K0) (fun i hi =>
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : i ≤ K0)) hge)
  have hstepK : SM.runSym (K0 + 1) (SM.init n) =
      .inr { state := .prefBack ⟨K0, Nat.lt_succ_self K0⟩, head := (K0 : Int) - 1, tape := initTapeLs (superS M b) n } := by
    have hadd := runSym_add SM K0 1 (SM.init n); rw [hreach] at hadd; dsimp only at hadd; rw [hadd]
    dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
    have htp := initTapeLs_of_pow_le (superS M b) n K0 hge
    have hnz : (initTapeLs (superS M b) n (K0 : Int)).val ≠ 0 := by rw [htp]; cases n.testBit K0 <;> simp
    rw [ite_eq_right hnz, dite_eq_right (by omega)]; dsimp only [Move.apply]; rw [updTape_self]
  have hback : forall (d : Nat) (hd : d ≤ K0),
      SM.runSym d { state := .prefBack ⟨K0, Nat.lt_succ_self K0⟩, head := (K0 : Int) - 1, tape := initTapeLs (superS M b) n } =
      .inr { state := .prefBack ⟨K0 - d, by omega⟩, head := ((K0 - d : Nat) : Int) - 1, tape := initTapeLs (superS M b) n } := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d' ih =>
      intro hd
      have hadd := runSym_add SM d' 1 { state := .prefBack ⟨K0, Nat.lt_succ_self K0⟩, head := (K0 : Int) - 1, tape := initTapeLs (superS M b) n }
      rw [ih (by omega)] at hadd; dsimp only at hadd; rw [hadd]
      dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
      rw [dite_eq_right (by omega)]; dsimp only [Move.apply]
      apply congrArg Sum.inr; apply symCfg_eq
      · rfl
      · dsimp only; omega
      · exact updTape_self _ _
  have hreach_neg1 : SM.runSym (2 * K0 + 1) (SM.init n) =
      .inr { state := .prefBack ⟨0, Nat.succ_pos K0⟩, head := -1, tape := initTapeLs (superS M b) n } := by
    have hadd := runSym_add SM (K0 + 1) K0 (SM.init n)
    rw [hstepK] at hadd; dsimp only at hadd; rw [show 2 * K0 + 1 = (K0 + 1) + K0 by omega, hadd, hback K0 (Nat.le_refl K0)]
    apply congrArg Sum.inr; apply symCfg_eq
    · dsimp only; congr 1; apply Fin.ext; dsimp only; omega
    · dsimp only; omega
    · rfl
  have hadd2 := runSym_add SM (2 * K0 + 1) 1 (SM.init n)
  rw [hreach_neg1] at hadd2; dsimp only at hadd2; rw [show 2 * K0 + 2 = (2 * K0 + 1) + 1 by omega, hadd2]
  dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
  rw [dite_eq_left rfl]; dsimp only [Move.apply]
  apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· rfl)
  dsimp only; funext x; unfold packedStageTape
  by_cases hx_lt : x < -1
  · rw [ite_eq_right (by omega), ite_eq_left hx_lt, initTapeLs_neg _ _ x (by omega)]
  · rw [ite_eq_right hx_lt]
    by_cases hx_eq : x = -1
    · rw [ite_eq_left hx_eq, ite_eq_left hx_eq]
    · rw [ite_eq_right hx_eq, ite_eq_right hx_eq, ite_eq_right (by omega), ite_eq_right (by omega)]

/-! #### Phase 2 Proof (`PackPhase`) -/

private theorem pack_chunk_step (M : Machine) (f : Nat -> Bool) (b K0 n J : Nat)
    (hBJ : (b + 2) * J < bitLenLs n) :
    (speedSymMachine M f b K0).runSym ((2 * (b + 2) - 2) * J + (2 * (b + 2) + 3))
      { state := .packSeek, head := (J : Int), tape := packedStageTape M b n J } =
    (if (b + 2) * (J + 1) < bitLenLs n then
      .inr { state := .packSeek, head := ((J + 1 : Nat) : Int), tape := packedStageTape M b n (J + 1) }
     else
      .inr { state := .packRewind, head := (J : Int) - 1, tape := packedStageTape M b n (J + 1) }) := by
  let SM := speedSymMachine M f b K0
  have hBJ_eq : J + (b + 1) * J = (b + 2) * J := by
    calc J + (b + 1) * J = 1 * J + (b + 1) * J := by rw [Nat.one_mul]
      _ = (1 + (b + 1)) * J := (Nat.add_mul _ _ _).symm
      _ = (b + 2) * J := by congr 1; omega
  have hseek : forall (d : Nat), d ≤ (b + 1) * J ->
      SM.runSym d { state := .packSeek, head := (J : Int), tape := packedStageTape M b n J } =
      .inr { state := .packSeek, head := ((J + d : Nat) : Int), tape := packedStageTape M b n J } := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d' ih =>
      intro hd
      have hadd := runSym_add SM d' 1 { state := .packSeek, head := (J : Int), tape := packedStageTape M b n J }
      rw [ih (by omega)] at hadd; dsimp only at hadd; rw [hadd]
      dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
      have hlt_BJ : J + d' < (b + 2) * J := by omega
      have hval0 : packedStageTape M b n J ((J + d' : Nat) : Int) = ⟨0, by omega⟩ := by
        unfold packedStageTape; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have hval0_v : (packedStageTape M b n J ((J + d' : Nat) : Int)).val = 0 := by rw [hval0]
      rw [ite_eq_left hval0_v]; dsimp only [Move.apply]
      apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only; omega); (· exact updTape_self _ _)
  let t_init1 := setBlkLs (zeroBlkLs M (b + 2)) ⟨0, by omega⟩ (origInitBlk M (b + 2) n J ⟨0, by omega⟩)
  have hread0 : SM.runSym ((b + 1) * J + 1) { state := .packSeek, head := (J : Int), tape := packedStageTape M b n J } =
      .inr { state := .packRead ⟨1, by omega⟩ t_init1, head := (((b + 2) * J + 1 : Nat) : Int), tape := chunkMidTape M b n J 1 } := by
    have hadd := runSym_add SM ((b + 1) * J) 1 { state := .packSeek, head := (J : Int), tape := packedStageTape M b n J }
    rw [hseek ((b + 1) * J) (Nat.le_refl _), hBJ_eq] at hadd; dsimp only at hadd; rw [hadd]
    dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
    have hcell : packedStageTape M b n J (((b + 2) * J : Nat) : Int) = initTapeLs (superS M b) n (((b + 2) * J : Nat) : Int) := by
      unfold packedStageTape; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hpow_BJ : 2 ^ ((b + 2) * J) ≤ n := two_pow_le_of_lt_bitLenLs hBJ
    have hnz : (packedStageTape M b n J (((b + 2) * J : Nat) : Int)).val ≠ 0 := by
      rw [hcell, initTapeLs_of_pow_le _ n ((b + 2) * J) hpow_BJ]; cases n.testBit ((b + 2) * J) <;> simp
    rw [ite_eq_right hnz]; dsimp only [Move.apply]
    have hraw0 : rawToOrigLs M (packedStageTape M b n J (((b + 2) * J : Nat) : Int)) = origInitBlk M (b + 2) n J ⟨0, by omega⟩ := by
      rw [hcell, rawToOrig_initTape]; rfl
    apply congrArg Sum.inr; apply symCfg_eq
    · dsimp only; rw [hraw0]
    · rfl
    · dsimp only; funext x; unfold packedStageTape chunkMidTape
      by_cases hxeq : x = (((b + 2) * J : Nat) : Int)
      · subst hxeq; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · rw [ite_eq_right hxeq]
        by_cases h1 : x < -1; (· rw [ite_eq_left h1, ite_eq_left h1]); (· rw [ite_eq_right h1, ite_eq_right h1]; by_cases h2 : x = -1; (· rw [ite_eq_left h2, ite_eq_left h2]); (· rw [ite_eq_right h2, ite_eq_right h2]; by_cases h3 : x < (J : Int); (· rw [ite_eq_left h3, ite_eq_left h3]); (· rw [ite_eq_right h3, ite_eq_right h3]; by_cases h4 : x < (((b + 2) * J : Nat) : Int); (· rw [ite_eq_left h4, ite_eq_left (by omega)]); (· rw [ite_eq_right h4, ite_eq_right (by omega)]))))
  have hread_rest : forall (k : Nat) (hk : 1 ≤ k ∧ k < b + 2) (tup : BlkLs M (b + 2)),
      (forall idx : Fin (b + 2), idx.val < k -> tup idx = origInitBlk M (b + 2) n J idx) ->
      SM.runSym ((b + 2) - k)
        { state := .packRead ⟨k, hk.2⟩ tup, head := (((b + 2) * J + k : Nat) : Int), tape := chunkMidTape M b n J k } =
      .inr { state := .packPeek (origInitBlk M (b + 2) n J), head := (((b + 2) * (J + 1) : Nat) : Int), tape := chunkMidTape M b n J (b + 2) } := by
    intro k; induction hrem : (b + 2) - k generalizing k with
    | zero => intro hk; omega
    | succ rem ih =>
      intro hk tup htup
      have hcell : chunkMidTape M b n J k (((b + 2) * J + k : Nat) : Int) = initTapeLs (superS M b) n (((b + 2) * J + k : Nat) : Int) := by
        unfold chunkMidTape; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hrawk : rawToOrigLs M (chunkMidTape M b n J k (((b + 2) * J + k : Nat) : Int)) = origInitBlk M (b + 2) n J ⟨k, hk.2⟩ := by
        rw [hcell, rawToOrig_initTape]; rfl
      have htp_next : (fun x => if x = (((b + 2) * J + k : Nat) : Int) then (⟨0, by omega⟩ : Fin (superS M b + 3)) else chunkMidTape M b n J k x) = chunkMidTape M b n J (k + 1) := by
        funext x; unfold chunkMidTape
        by_cases hxeq : x = (((b + 2) * J + k : Nat) : Int)
        · subst hxeq; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right hxeq]
          by_cases h1 : x < -1; (· rw [ite_eq_left h1, ite_eq_left h1]); (· rw [ite_eq_right h1, ite_eq_right h1]; by_cases h2 : x = -1; (· rw [ite_eq_left h2, ite_eq_left h2]); (· rw [ite_eq_right h2, ite_eq_right h2]; by_cases h3 : x < (J : Int); (· rw [ite_eq_left h3, ite_eq_left h3]); (· rw [ite_eq_right h3, ite_eq_right h3]; by_cases h4 : x < (((b + 2) * J + k : Nat) : Int); (· rw [ite_eq_left h4, ite_eq_left (by omega)]); (· rw [ite_eq_right h4, ite_eq_right (by omega)]))))
      have htup' : forall idx : Fin (b + 2), idx.val < k + 1 -> setBlkLs tup ⟨k, hk.2⟩ (origInitBlk M (b + 2) n J ⟨k, hk.2⟩) idx = origInitBlk M (b + 2) n J idx := by
        intro idx hidx; unfold setBlkLs
        by_cases he : idx = ⟨k, hk.2⟩
        · rw [ite_eq_left he, he]
        · have hne_v : idx.val ≠ k := fun hv => he (Fin.ext hv)
          rw [ite_eq_right he]; exact htup idx (by omega)
      by_cases hk1 : k + 1 < b + 2
      · rw [show rem + 1 = 1 + rem by omega, runSym_add SM 1 rem]
        dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
        rw [hrawk, dite_eq_left hk1]; dsimp only [Move.apply]; rw [htp_next]
        rw [show (((b + 2) * J + k : Nat) : Int) + 1 = (((b + 2) * J + (k + 1) : Nat) : Int) by omega]
        exact ih (k + 1) (by omega) ⟨by omega, hk1⟩ _ htup'
      · have hrem0 : rem = 0 := by omega
        subst hrem0; dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
        rw [hrawk, dite_eq_right hk1]; dsimp only [Move.apply]; rw [htp_next]
        have htup_full : setBlkLs tup ⟨k, hk.2⟩ (origInitBlk M (b + 2) n J ⟨k, hk.2⟩) = origInitBlk M (b + 2) n J := by
          funext idx; exact htup' idx (by have := idx.isLt; omega)
        have hkB : k + 1 = b + 2 := by omega
        apply congrArg Sum.inr; apply symCfg_eq
        · dsimp only; rw [htup_full]
        · dsimp only; rw [Nat.mul_add, Nat.mul_one]; omega
        · dsimp only; rw [hkB]
  have ht1_inv : forall idx : Fin (b + 2), idx.val < 1 -> t_init1 idx = origInitBlk M (b + 2) n J idx := by
    intro ⟨iv, ihv⟩ h0; dsimp only at h0; have hiv0 : iv = 0 := by omega
    subst hiv0; dsimp only [t_init1]; unfold setBlkLs; exact ite_eq_left rfl
  let more := decide ((b + 2) * (J + 1) < bitLenLs n)
  have hBJ1_pos : 1 ≤ (b + 2) * (J + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hJ_le_BJ1 : J ≤ (b + 2) * (J + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; have := Nat.le_mul_of_pos_left J (show 0 < b + 2 by omega); omega
  have hpeek : SM.runSym 1
      { state := .packPeek (origInitBlk M (b + 2) n J), head := (((b + 2) * (J + 1) : Nat) : Int), tape := chunkMidTape M b n J (b + 2) } =
      .inr { state := .packBack (origInitBlk M (b + 2) n J) more,
             head := (((b + 2) * (J + 1) - 1 : Nat) : Int), tape := chunkMidTape M b n J (b + 2) } := by
    dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, Move.apply]
    have hcell : chunkMidTape M b n J (b + 2) (((b + 2) * (J + 1) : Nat) : Int) = initTapeLs (superS M b) n (((b + 2) * (J + 1) : Nat) : Int) := by
      unfold chunkMidTape; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by rw [Nat.mul_add, Nat.mul_one]; omega)]
    have hdec_eq : decide ((chunkMidTape M b n J (b + 2) (((b + 2) * (J + 1) : Nat) : Int)).val ≠ 0) = more := by
      rw [hcell]; dsimp only [more]
      by_cases hlt_next : (b + 2) * (J + 1) < bitLenLs n
      · rw [decide_eq_true hlt_next, initTapeLs_of_pow_le _ n _ (two_pow_le_of_lt_bitLenLs hlt_next)]
        cases n.testBit ((b + 2) * (J + 1)) <;> simp
      · rw [decide_eq_false hlt_next]
        have hge_pow : n < 2 ^ ((b + 2) * (J + 1)) :=
          Nat.lt_of_lt_of_le (lt_two_pow_bitLenLs n) (Nat.pow_le_pow_right (by decide) (by omega))
        rw [initTapeLs_of_lt_pow _ n _ hge_pow]; simp
    apply congrArg Sum.inr; apply symCfg_eq; (· dsimp only; rw [hdec_eq]); (· dsimp only; omega); (· exact updTape_self _ _)
  let distBack := (b + 2) * (J + 1) - J
  have hback : forall (d : Nat), d ≤ distBack ->
      SM.runSym d
        { state := .packBack (origInitBlk M (b + 2) n J) more,
          head := (((b + 2) * (J + 1) - 1 : Nat) : Int), tape := chunkMidTape M b n J (b + 2) } =
      .inr { state := .packBack (origInitBlk M (b + 2) n J) more,
             head := (((b + 2) * (J + 1) : Nat) : Int) - 1 - (d : Int), tape := chunkMidTape M b n J (b + 2) } := by
    intro d; induction d with
    | zero => intro _; apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only; omega); (· rfl)
    | succ d' ih =>
      intro hd
      have hadd := runSym_add SM d' 1 { state := .packBack (origInitBlk M (b + 2) n J) more, head := (((b + 2) * (J + 1) - 1 : Nat) : Int), tape := chunkMidTape M b n J (b + 2) }
      rw [ih (by omega)] at hadd; dsimp only at hadd; rw [hadd]
      dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
      let pos := (((b + 2) * (J + 1) : Nat) : Int) - 1 - (d' : Int)
      have hpos_bounds : (J : Int) ≤ pos ∧ pos < (((b + 2) * J + (b + 2) : Nat) : Int) := by
        have hmul1 : (b + 2) * (J + 1) = (b + 2) * J + (b + 2) := by rw [Nat.mul_add, Nat.mul_one]
        dsimp only [pos, distBack] at *; omega
      have hpos_Zero : chunkMidTape M b n J (b + 2) pos = ⟨0, by omega⟩ := by
        unfold chunkMidTape
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hpos_bounds.2]
      have hlt3 : (chunkMidTape M b n J (b + 2) pos).val < 3 := by rw [hpos_Zero]; simp
      rw [ite_eq_left hlt3]; dsimp only [Move.apply]
      apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only [pos]; omega); (· exact updTape_self _ _)
  have hturnJ : SM.runSym (distBack + 1)
      { state := .packBack (origInitBlk M (b + 2) n J) more,
        head := (((b + 2) * (J + 1) - 1 : Nat) : Int), tape := chunkMidTape M b n J (b + 2) } =
      .inr { state := .packWrite (origInitBlk M (b + 2) n J) more,
             head := (J : Int), tape := chunkMidTape M b n J (b + 2) } := by
    have hadd := runSym_add SM distBack 1 { state := .packBack (origInitBlk M (b + 2) n J) more, head := (((b + 2) * (J + 1) - 1 : Nat) : Int), tape := chunkMidTape M b n J (b + 2) }
    rw [hback distBack (Nat.le_refl _)] at hadd; dsimp only at hadd; rw [hadd]
    have hhd : (((b + 2) * (J + 1) : Nat) : Int) - 1 - (distBack : Int) = (J : Int) - 1 := by dsimp only [distBack]; omega
    rw [hhd]; dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
    have hge3 : ¬ ((chunkMidTape M b n J (b + 2) ((J : Int) - 1)).val < 3) := by
      unfold chunkMidTape
      by_cases hJ0 : J = 0
      · subst hJ0; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        have := packSym_ge_three M b (zeroBlkLs M (b + 2)); omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        have := packSym_ge_three M b (origInitBlk M (b + 2) n ((J : Int) - 1).toNat); omega
    rw [ite_eq_right hge3]; dsimp only [Move.apply]
    apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only; omega); (· exact updTape_self _ _)
  have hwriteJ : (fun x => if x = (J : Int) then packSym M b (origInitBlk M (b + 2) n J) else chunkMidTape M b n J (b + 2) x) =
      packedStageTape M b n (J + 1) := by
    funext x; unfold chunkMidTape packedStageTape
    have heqB : (b + 2) * J + (b + 2) = (b + 2) * (J + 1) := by rw [Nat.mul_add, Nat.mul_one]
    rw [heqB]
    by_cases hxeq : x = (J : Int)
    · subst hxeq; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; rfl
    · rw [ite_eq_right hxeq]
      by_cases h1 : x < -1; (· rw [ite_eq_left h1, ite_eq_left h1]); (· rw [ite_eq_right h1, ite_eq_right h1]; by_cases h2 : x = -1; (· rw [ite_eq_left h2, ite_eq_left h2]); (· rw [ite_eq_right h2, ite_eq_right h2]; by_cases h3 : x < (J : Int); (· rw [ite_eq_left h3, ite_eq_left (by omega)]); (· rw [ite_eq_right h3, ite_eq_right (show ¬ (x < ((J + 1 : Nat) : Int)) by omega)])))
  have htot_eq : (2 * (b + 2) - 2) * J + (2 * (b + 2) + 3) = (((b + 1) * J + 1) + (b + 1)) + 1 + (distBack + 1) + 1 := by
    have h1 : (b + 2) * (J + 1) = (b + 2) * J + (b + 2) := by rw [Nat.mul_add, Nat.mul_one]
    have hbj : (b + 1) * J + J = (b + 2) * J := by rw [Nat.add_comm, hBJ_eq]
    have h2b : (2 * (b + 2) - 2) * J = (b + 1) * J + (b + 1) * J := by
      rw [show 2 * (b + 2) - 2 = (b + 1) + (b + 1) by omega, Nat.add_mul]
    dsimp only [distBack]; rw [h1, h2b]; omega
  rw [htot_eq, runSym_add SM _ 1, runSym_add SM _ (distBack + 1), runSym_add SM _ 1, runSym_add SM ((b + 1) * J + 1) (b + 1)]
  rw [hread0]; dsimp only
  have hrr := hread_rest 1 ⟨Nat.le_refl 1, by omega⟩ t_init1 ht1_inv
  rw [show (b + 2) - 1 = b + 1 by omega] at hrr
  rw [hrr]; dsimp only; rw [hpeek]; dsimp only; rw [hturnJ]; dsimp only
  dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, Move.apply, more]
  by_cases hlt_n : (b + 2) * (J + 1) < bitLenLs n
  · rw [ite_eq_left hlt_n, decide_eq_true hlt_n, ite_eq_left rfl]; dsimp only [Move.apply]; rw [hwriteJ]; rfl
  · rw [ite_eq_right hlt_n, decide_eq_false hlt_n, ite_eq_right (by decide)]; dsimp only [Move.apply]; rw [hwriteJ]

private theorem pack_rewind_to_macro (M : Machine) (f : Nat -> Bool) (b K0 n J : Nat) :
    (speedSymMachine M f b K0).runSym (J + 3)
      { state := .packRewind, head := (J : Int) - 1, tape := packedStageTape M b n (J + 1) } =
    .inr { state := .macroStart ⟨0, Nat.succ_pos M.q⟩ ⟨0, by omega⟩,
           head := 0, tape := packedStageTape M b n (J + 1) } := by
  let SM := speedSymMachine M f b K0
  have hrew : forall (d : Nat), d ≤ J + 1 ->
      SM.runSym d { state := .packRewind, head := (J : Int) - 1, tape := packedStageTape M b n (J + 1) } =
      .inr { state := .packRewind, head := (J : Int) - 1 - (d : Int), tape := packedStageTape M b n (J + 1) } := by
    intro d; induction d with
    | zero => intro _; apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only; omega); (· rfl)
    | succ d' ih =>
      intro hd
      have hadd := runSym_add SM d' 1 { state := .packRewind, head := (J : Int) - 1, tape := packedStageTape M b n (J + 1) }
      rw [ih (by omega)] at hadd; dsimp only at hadd; rw [hadd]
      dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
      let pos := (J : Int) - 1 - (d' : Int)
      have hge3 : 3 ≤ (packedStageTape M b n (J + 1) pos).val := by
        unfold packedStageTape
        by_cases hp1 : pos = -1
        · rw [ite_eq_right (by omega), ite_eq_left hp1]; exact packSym_ge_three M b _
        · rw [ite_eq_right (by dsimp only [pos] at *; omega), ite_eq_right hp1, ite_eq_left (by dsimp only [pos] at *; omega)]
          exact packSym_ge_three M b _
      rw [ite_eq_left hge3]; dsimp only [Move.apply]
      apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only [pos]; omega); (· exact updTape_self _ _)
  have hm2 : SM.runSym 1 { state := .packRewind, head := -2, tape := packedStageTape M b n (J + 1) } =
      .inr { state := .packStep0, head := -1, tape := packedStageTape M b n (J + 1) } := by
    dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
    have hneg2 : (packedStageTape M b n (J + 1) (-2)).val = 0 := by unfold packedStageTape; rw [ite_eq_left (by omega)]
    rw [ite_eq_right (by rw [hneg2]; omega)]; dsimp only [Move.apply]
    apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· rfl); (· exact updTape_self _ _)
  have hm1 : SM.runSym 1 { state := .packStep0, head := -1, tape := packedStageTape M b n (J + 1) } =
      .inr { state := .macroStart ⟨0, Nat.succ_pos M.q⟩ ⟨0, by omega⟩, head := 0, tape := packedStageTape M b n (J + 1) } := by
    dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, Move.apply]
    apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· rfl); (· exact updTape_self _ _)
  rw [show J + 3 = (J + 1) + 1 + 1 by omega, runSym_add SM _ 1, runSym_add SM (J + 1) 1, hrew (J + 1) (Nat.le_refl _)]
  dsimp only; rw [show (J : Int) - 1 - ((J + 1 : Nat) : Int) = -2 by omega, hm2]; dsimp only; exact hm1

/-! #### Phase 3 Proof (`MacroPhase`) & Headline 2 (`one_tape_block_speedup_machine`) -/

def SuperDecodes (M : Machine) (b : Nat) (stape : Int -> Fin (superS M b + 3)) (otape : Int -> Fin (M.s + 3)) : Prop :=
  forall (X : Int) (r : Fin (b + 2)), decodeSuperSym M b (stape X) r = otape (((b + 2 : Nat) : Int) * X + (r.val : Int))

private theorem packedStageTape_decodes_init (M : Machine) (b n J : Nat) (hcov : bitLenLs n ≤ (b + 2) * J) :
    SuperDecodes M b (packedStageTape M b n J) (initTapeLs M.s n) := by
  intro X r; unfold packedStageTape
  by_cases h1 : X < -1
  · rw [ite_eq_left h1, decode_zero_sym, initTapeLs_neg]
    · rfl
    · have : ((b + 2 : Nat) : Int) * X ≤ ((b + 2 : Nat) : Int) * (-2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hr := r.isLt; omega
  · rw [ite_eq_right h1]
    by_cases h2 : X = -1
    · subst h2; rw [ite_eq_left rfl, decode_packSym, initTapeLs_neg]; (· rfl); (· have := r.isLt; omega)
    · rw [ite_eq_right h2]
      by_cases h3 : X < (J : Int)
      · rw [ite_eq_left h3, decode_packSym]; unfold origInitBlk
        have hX_eq : (X.toNat : Int) = X := by omega
        congr 1; rw [Int.natCast_add, Int.natCast_mul, hX_eq]
      · rw [ite_eq_right h3]
        have hX_ge : J ≤ X.toNat ∧ (X.toNat : Int) = X := ⟨by omega, by omega⟩
        have hidx_ge : bitLenLs n ≤ (b + 2) * X.toNat + r.val := by
          have hmulJ := Nat.mul_le_mul_left (b + 2) hX_ge.1; omega
        have hpow_gt : n < 2 ^ ((b + 2) * X.toNat + r.val) :=
          Nat.lt_of_lt_of_le (lt_two_pow_bitLenLs n) (Nat.pow_le_pow_right (by decide) hidx_ge)
        have hrhs : initTapeLs M.s n (((b + 2 : Nat) : Int) * X + (r.val : Int)) = ⟨0, by omega⟩ := by
          have harg : ((b + 2 : Nat) : Int) * X + (r.val : Int) = (((b + 2) * X.toNat + r.val : Nat) : Int) := by
            rw [Int.natCast_add ((b + 2) * X.toNat) r.val, Int.natCast_mul (b + 2) X.toNat, hX_ge.2]
          rw [harg]; exact initTapeLs_of_lt_pow M.s n _ hpow_gt
        rw [hrhs]
        by_cases h4 : X < (((b + 2) * J : Nat) : Int)
        · rw [ite_eq_left h4, decode_zero_sym]; rfl
        · rw [ite_eq_right h4]
          have hX_pow : n < 2 ^ X.toNat := by
            have hXJ : bitLenLs n ≤ X.toNat := by
              have : (b + 2) * J ≤ X.toNat := by omega
              omega
            exact Nat.lt_of_lt_of_le (lt_two_pow_bitLenLs n) (Nat.pow_le_pow_right (by decide) hXJ)
          have hlhs0 : initTapeLs (superS M b) n X = ⟨0, by omega⟩ := by
            rw [← hX_ge.2]; exact initTapeLs_of_lt_pow _ n X.toNat hX_pow
          rw [hlhs0, decode_zero_sym]; rfl

private theorem macro_one_cycle (M : Machine) (f : Nat -> Bool) (b K0 : Nat)
    (cs : SymCfg (SpeedStateLs M b K0) (superS M b)) (co : Cfg M) (J : Int) (r : Fin (b + 2))
    (hst : cs.state = .macroStart co.state r)
    (hhd : cs.head = J)
    (hco_hd : co.head = ((b + 2 : Nat) : Int) * J + (r.val : Int))
    (hdec : SuperDecodes M b cs.tape co.tape) :
    let bL := decodeSuperSym M b (cs.tape (J - 1))
    let bM := decodeSuperSym M b (cs.tape J)
    let bR := decodeSuperSym M b (cs.tape (J + 1))
    (match macroLoopLs M (b + 2) (b + 2) co.state ((b + 2) + r.val) (assembleWin3 bL bM bR) with
     | .inl ans => runCfgLs (b + 2) co = .inl ans ∧ (speedSymMachine M f b K0).runSym 4 cs = .inl ans
     | .inr _ =>
       exists (cs' : SymCfg (SpeedStateLs M b K0) (superS M b)) (co' : Cfg M) (J' : Int) (r' : Fin (b + 2)),
         runCfgLs (b + 2) co = .inr co' ∧
         (speedSymMachine M f b K0).runSym 7 cs = .inr cs' ∧
         cs'.state = .macroStart co'.state r' ∧
         cs'.head = J' ∧ co'.head = ((b + 2 : Nat) : Int) * J' + (r'.val : Int) ∧
         SuperDecodes M b cs'.tape co'.tape) := by
  dsimp only
  let SM := speedSymMachine M f b K0
  let bL := decodeSuperSym M b (cs.tape (J - 1))
  let bM := decodeSuperSym M b (cs.tape J)
  let bR := decodeSuperSym M b (cs.tape (J + 1))
  let w := assembleWin3 bL bM bR
  let base : Int := ((b + 2 : Nat) : Int) * (J - 1)
  have hwin_eq : forall idx : Fin (3 * (b + 2)), co.tape (base + (idx.val : Int)) = w idx := by
    intro idx; dsimp only [w]; unfold assembleWin3
    by_cases h1 : idx.val < b + 2
    · rw [dite_eq_left h1]; dsimp only [bL]; rw [hdec (J - 1) ⟨idx.val, h1⟩]
    · rw [dite_eq_right h1]
      by_cases h2 : idx.val < 2 * (b + 2)
      · rw [dite_eq_left h2]; dsimp only [bM]; rw [hdec J ⟨idx.val - (b + 2), by omega⟩]; congr 1
        dsimp only [base]; rw [Int.mul_sub, Int.mul_one]; omega
      · rw [dite_eq_right h2]; dsimp only [bR]; rw [hdec (J + 1) ⟨idx.val - 2 * (b + 2), by have := idx.isLt; omega⟩]; congr 1
        dsimp only [base]; rw [Int.mul_sub, Int.mul_add, Int.mul_one]; omega
  have hco_base : co.head = base + (((b + 2) + r.val : Nat) : Int) := by
    rw [hco_hd]; dsimp only [base]; rw [Int.mul_sub, Int.mul_one]; omega
  have hsound := macroLoopLs_sound M (b + 2) base (b + 2) co.state ((b + 2) + r.val) w co (by omega) (by have := r.isLt; omega) rfl hco_base hwin_eq
  have hs3 : SM.runSym 3 cs = .inr
      { state := .macroEvalR co.state r bL bM, head := J + 1, tape := cs.tape } := by
    have hs1 : SM.runSym 1 cs = .inr { state := .macroReadL co.state r bM, head := J - 1, tape := cs.tape } := by
      cases cs with | mk st hd tp =>
      dsimp only at hst hhd bM; subst hst; subst hhd
      dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, Move.apply]
      apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· rfl); (· exact updTape_self _ _)
    have hs2 : SM.runSym 2 cs = .inr { state := .macroPassM co.state r bL bM, head := J, tape := cs.tape } := by
      rw [show (2 : Nat) = 1 + 1 by rfl, runSym_add SM 1 1, hs1]
      dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, Move.apply]
      apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only; omega); (· exact updTape_self _ _)
    rw [show (3 : Nat) = 2 + 1 by rfl, runSym_add SM 2 1, hs2]
    dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, Move.apply]
    apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· rfl); (· exact updTape_self _ _)
  cases hml : macroLoopLs M (b + 2) (b + 2) co.state ((b + 2) + r.val) w with
  | inl ans =>
    rw [hml] at hsound
    refine ⟨hsound, ?_⟩
    rw [show (4 : Nat) = 3 + 1 by rfl, runSym_add SM 3 1, hs3]
    dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, bR, w] at hml ⊢
    rw [hml]
  | inr res =>
    rcases res with ⟨q', pos', w'⟩; rw [hml] at hsound
    obtain ⟨hp_lt, co', hrco', hq', hh', htp', hout'⟩ := hsound
    have hdJ_lt : pos' / (b + 2) < 3 := by
      apply Classical.byContradiction; intro hge3
      have hm := Nat.mul_le_mul_left (b + 2) (show 3 ≤ pos' / (b + 2) by omega)
      have hle := Nat.mul_div_le pos' (b + 2); rw [Nat.mul_comm (b + 2) 3] at hm; omega
    let dJ_val := pos' / (b + 2)
    let r' : Fin (b + 2) := ⟨pos' % (b + 2), Nat.mod_lt _ (by omega)⟩
    let J' : Int := J - 1 + (dJ_val : Int)
    let tp_new : Int -> Fin (superS M b + 3) := fun x =>
      if x = J - 1 then packSym M b (sliceBlk0 w')
      else if x = J then packSym M b (sliceBlk1 w')
      else if x = J + 1 then packSym M b (sliceBlk2 w')
      else cs.tape x
    refine ⟨{ state := .macroStart q' r', head := J', tape := tp_new }, co', J', r', hrco', ?_, ?_, rfl, ?_, ?_⟩
    · let dJ_fin : Fin 3 := ⟨(pos' / (b + 2)) % 3, Nat.mod_lt _ (by decide)⟩
      let tp4 : Int -> Fin (superS M b + 3) := fun i => if i = J + 1 then packSym M b (sliceBlk2 w') else cs.tape i
      let tp5 : Int -> Fin (superS M b + 3) := fun i => if i = J then packSym M b (sliceBlk1 w') else tp4 i
      have hs4 : SM.runSym 4 cs = .inr { state := .macroWriteM q' dJ_fin r' (sliceBlk0 w') (sliceBlk1 w'), head := J, tape := tp4 } := by
        rw [show (4 : Nat) = 3 + 1 by rfl, runSym_add SM 3 1, hs3]
        dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, bR, w] at hml ⊢
        rw [hml]; dsimp only [Move.apply]
        apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only; omega); (· rfl)
      have hs5 : SM.runSym 5 cs = .inr { state := .macroWriteL q' dJ_fin r' (sliceBlk0 w'), head := J - 1, tape := tp5 } := by
        rw [show (5 : Nat) = 4 + 1 by rfl, runSym_add SM 4 1, hs4]
        rfl
      have hdJv : dJ_fin.val = dJ_val := Nat.mod_eq_of_lt hdJ_lt
      rcases (by omega : dJ_val = 0 ∨ dJ_val = 1 ∨ dJ_val = 2) with hd0 | hd1 | hd2
      · have hs6 : SM.runSym 6 cs = .inr { state := .macroPadStay q' r', head := J - 1, tape := tp_new } := by
          rw [show (6 : Nat) = 5 + 1 by rfl, runSym_add SM 5 1, hs5]
          dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
          rw [ite_eq_left (by rw [hdJv]; exact hd0)]; rfl
        rw [show (7 : Nat) = 6 + 1 by rfl, runSym_add SM 6 1, hs6]
        dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, Move.apply]
        apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only [J']; rw [hd0]; omega); (· exact updTape_self _ _)
      · have hs6 : SM.runSym 6 cs = .inr { state := .macroPadStay q' r', head := J, tape := tp_new } := by
          rw [show (6 : Nat) = 5 + 1 by rfl, runSym_add SM 5 1, hs5]
          dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
          rw [ite_eq_right (by rw [hdJv]; omega), ite_eq_left (by rw [hdJv]; exact hd1)]; dsimp only [Move.apply]
          apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only; omega); (· rfl)
        rw [show (7 : Nat) = 6 + 1 by rfl, runSym_add SM 6 1, hs6]
        dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, Move.apply]
        apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only [J']; rw [hd1]; omega); (· exact updTape_self _ _)
      · have hs6 : SM.runSym 6 cs = .inr { state := .macroStepR q' r', head := J, tape := tp_new } := by
          rw [show (6 : Nat) = 5 + 1 by rfl, runSym_add SM 5 1, hs5]
          dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep]
          rw [ite_eq_right (by rw [hdJv]; omega), ite_eq_right (by rw [hdJv]; omega)]; dsimp only [Move.apply]
          apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only; omega); (· rfl)
        rw [show (7 : Nat) = 6 + 1 by rfl, runSym_add SM 6 1, hs6]
        dsimp only [SM, SymMachine.runSym, SymMachine.stepCfg, speedSymMachine, speedSymStep, Move.apply]
        apply congrArg Sum.inr; apply symCfg_eq; (· rfl); (· dsimp only [J']; rw [hd2]; omega); (· exact updTape_self _ _)
    · rw [hq']
    · rw [hh']; dsimp only [base, J', dJ_val, r']
      have hdm := Nat.div_add_mod pos' (b + 2)
      have hcast : (pos' : Int) = ((b + 2 : Nat) : Int) * ((pos' / (b + 2) : Nat) : Int) + ((pos' % (b + 2) : Nat) : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_add, hdm]
      rw [hcast, Int.mul_add]; omega
    · intro X rx; dsimp only [tp_new]
      by_cases hX0 : X = J - 1
      · subst hX0; rw [ite_eq_left rfl, decode_packSym]; unfold sliceBlk0
        rw [← htp' ⟨rx.val, by have := rx.isLt; omega⟩]
      · rw [ite_eq_right hX0]
        by_cases hX1 : X = J
        · subst hX1; rw [ite_eq_left rfl, decode_packSym]; unfold sliceBlk1
          rw [← htp' ⟨(b + 2) + rx.val, by have := rx.isLt; omega⟩]; congr 1
          dsimp only [base]; rw [Int.mul_sub, Int.mul_one]; omega
        · rw [ite_eq_right hX1]
          by_cases hX2 : X = J + 1
          · subst hX2; rw [ite_eq_left rfl, decode_packSym]; unfold sliceBlk2
            rw [← htp' ⟨2 * (b + 2) + rx.val, by have := rx.isLt; omega⟩]; congr 1
            dsimp only [base]; rw [Int.mul_sub, Int.mul_add, Int.mul_one]; omega
          · rw [ite_eq_right hX2, hdec X rx, hout']
            have hr_lt := rx.isLt
            by_cases hltL : X < J - 1
            · left
              have h1 : ((b + 2 : Nat) : Int) * X ≤ ((b + 2 : Nat) : Int) * (J - 2) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              rw [Int.mul_sub] at h1; dsimp only [base]; rw [Int.mul_sub, Int.mul_one]
              have h2 : ((b + 2 : Nat) : Int) * 2 = 2 * ((b + 2 : Nat) : Int) := Int.mul_comm _ 2
              rw [h2] at h1; omega
            · right
              have h1 : ((b + 2 : Nat) : Int) * (J + 2) ≤ ((b + 2 : Nat) : Int) * X := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
              rw [Int.mul_add] at h1; dsimp only [base]; rw [Int.mul_sub, Int.mul_one]
              have h2 : ((b + 2 : Nat) : Int) * 2 = 2 * ((b + 2 : Nat) : Int) := Int.mul_comm _ 2
              rw [h2] at h1; omega

private theorem macro_multi_cycles (M : Machine) (f : Nat -> Bool) (b K0 : Nat) :
    forall (m : Nat) (cs : SymCfg (SpeedStateLs M b K0) (superS M b)) (co : Cfg M) (J : Int) (r : Fin (b + 2)) (ans : Bool),
      cs.state = .macroStart co.state r -> cs.head = J ->
      co.head = ((b + 2 : Nat) : Int) * J + (r.val : Int) -> SuperDecodes M b cs.tape co.tape ->
      runCfgLs (m * (b + 2)) co = .inl ans ->
      (speedSymMachine M f b K0).runSym (7 * m) cs = .inl ans
  | 0, _, _, _, _, _, _, _, _, _, h0 => by rw [Nat.zero_mul] at h0; nomatch h0
  | m + 1, cs, co, J, r, ans, hst, hhd, hco_hd, hdec, hrun => by
    have hcyc := macro_one_cycle M f b K0 cs co J r hst hhd hco_hd hdec
    dsimp only at hcyc
    rw [Nat.succ_mul, Nat.add_comm _ (b + 2), runCfgLs_add] at hrun
    cases hml : macroLoopLs M (b + 2) (b + 2) co.state ((b + 2) + r.val)
        (assembleWin3 (decodeSuperSym M b (cs.tape (J - 1))) (decodeSuperSym M b (cs.tape J)) (decodeSuperSym M b (cs.tape (J + 1)))) with
    | inl ans' =>
      rw [hml] at hcyc; obtain ⟨hB_inl, hs4⟩ := hcyc
      rw [hB_inl] at hrun; dsimp only at hrun; injection hrun with heq; subst heq
      exact runSym_mono_inl _ (by omega : 4 ≤ 7 * (m + 1)) hs4
    | inr res =>
      rcases res with ⟨q', pos', w'⟩; rw [hml] at hcyc
      obtain ⟨cs', co', J', r', hB_inr, hs7, hst', hhd', hco_hd', hdec'⟩ := hcyc
      rw [hB_inr] at hrun; dsimp only at hrun
      rw [show 7 * (m + 1) = 7 + 7 * m by omega, runSym_add, hs7]; dsimp only
      exact macro_multi_cycles M f b K0 m cs' co' J' r' ans hst' hhd' hco_hd' hdec' hrun

def speedupMachine (M : Machine) (f : Nat -> Bool) (b K0 : Nat) : Machine :=
  compileSymMachine (speedSymMachine M f b K0) (fcSpeedStateLs M b K0)

/-- General one-tape Hartmanis-Stearns `(b + 2)`-block speedup compiler with dyadic prefix
fast-path `n < 2 ^ K0` (`one_tape_block_speedup_machine`). -/
theorem one_tape_block_speedup_machine (M : Machine) (f : Nat -> Bool) (T : Nat -> Nat)
    (hM : Computes M f T) (b K0 : Nat) :
    let MB := speedupMachine M f b K0
    (forall n : Nat, n < 2 ^ K0 -> MB.run n (bitLenLs n + 1) = .inl (f n) ∧ MB.run n (n + 1) = .inl (f n)) ∧
    (forall n : Nat,
      MB.run n (7 * (T n / (b + 2) + 1) + (2 * (b + 2) + 4) * (bitLenLs n + 1) * (bitLenLs n + 1) + (2 * K0 + 2)) = .inl (f n)) := by
  dsimp only
  let SM := speedSymMachine M f b K0
  let FC := fcSpeedStateLs M b K0
  refine ⟨fun n hlt => ?_, fun n => ?_⟩
  · have hbl := phase1_fast_halt_bitLen M f b K0 n hlt
    have hn1 := runSym_mono_inl SM (Nat.add_le_add_right (bitLenLs_le_self n) 1) hbl
    exact ⟨(symMachine_compilation_exact_step_simulation SM FC n _ (f n)).1.mp hbl,
           (symMachine_compilation_exact_step_simulation SM FC n _ (f n)).1.mp hn1⟩
  · apply (symMachine_compilation_exact_step_simulation SM FC n _ (f n)).1.mp
    by_cases hlt : n < 2 ^ K0
    · have hbl := phase1_fast_halt_bitLen M f b K0 n hlt
      have hle_tot : bitLenLs n + 1 ≤ 7 * (T n / (b + 2) + 1) + (2 * (b + 2) + 4) * (bitLenLs n + 1) * (bitLenLs n + 1) + (2 * K0 + 2) := by
        have : 1 * (bitLenLs n + 1) ≤ ((2 * (b + 2) + 4) * (bitLenLs n + 1)) * (bitLenLs n + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (Nat.succ_pos _))
        omega
      exact runSym_mono_inl SM hle_tot hbl
    · have hge : 2 ^ K0 ≤ n := Nat.le_of_not_lt hlt
      have hn1 : 1 ≤ n := Nat.le_trans (Nat.pow_pos (by decide)) hge
      let m := bitLenLs n
      have hm1 : 1 ≤ m := by dsimp only [m]; unfold bitLenLs; rw [ite_eq_right (by omega)]; omega
      have hp1 := phase1_to_pack M f b K0 n hge
      let J_last := (m - 1) / (b + 2)
      have hcov_last : m ≤ (b + 2) * (J_last + 1) := by
        have hdiv := Nat.div_add_mod (m - 1) (b + 2)
        have hmod := Nat.mod_lt (m - 1) (show 0 < b + 2 by omega)
        rw [Nat.mul_add, Nat.mul_one]; dsimp only [J_last]; omega
      have hBJ_last : (b + 2) * J_last < m := by
        have hle := Nat.mul_div_le (m - 1) (b + 2); dsimp only [J_last]; omega
      have hpack_iter : forall (j : Nat), j ≤ J_last ->
          exists sj : Nat, sj ≤ j * ((2 * (b + 2) + 3) * (m + 1)) ∧
            SM.runSym sj { state := .packSeek, head := 0, tape := packedStageTape M b n 0 } =
            .inr { state := .packSeek, head := (j : Int), tape := packedStageTape M b n j } := by
        intro j; induction j with
        | zero => intro _; exact ⟨0, Nat.zero_le _, rfl⟩
        | succ j' ih =>
          intro hj; obtain ⟨sj', hsj', hrj'⟩ := ih (by omega)
          have hlt_j1 : (b + 2) * (j' + 1) < m := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (b + 2) hj) hBJ_last
          have hlt_j0 : (b + 2) * j' < m := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (b + 2) (by omega)) hlt_j1
          have hch := pack_chunk_step M f b K0 n j' hlt_j0
          rw [ite_eq_left hlt_j1] at hch
          let stp := (2 * (b + 2) - 2) * j' + (2 * (b + 2) + 3)
          have hstp_le : stp ≤ (2 * (b + 2) + 3) * (m + 1) := by
            have hj_m : j' ≤ m := by have := Nat.le_mul_of_pos_left j' (show 0 < b + 2 by omega); omega
            have h1 : (2 * (b + 2) - 2) * j' ≤ (2 * (b + 2) + 3) * m := Nat.mul_le_mul (by omega) hj_m
            rw [Nat.mul_add, Nat.mul_one]; dsimp only [stp]; omega
          refine ⟨sj' + stp, ?_, ?_⟩
          · rw [Nat.succ_mul]; omega
          · rw [runSym_add SM sj' stp, hrj']; exact hch
      obtain ⟨s_pre, hs_pre, hr_pre⟩ := hpack_iter J_last (Nat.le_refl _)
      have hch_last := pack_chunk_step M f b K0 n J_last hBJ_last
      rw [ite_eq_right (by omega : ¬ ((b + 2) * (J_last + 1) < m))] at hch_last
      have hrew := pack_rewind_to_macro M f b K0 n J_last
      let s_pack := s_pre + ((2 * (b + 2) - 2) * J_last + (2 * (b + 2) + 3)) + (J_last + 3)
      have hr_pack : SM.runSym s_pack { state := .packSeek, head := 0, tape := packedStageTape M b n 0 } =
          .inr { state := .macroStart ⟨0, Nat.succ_pos M.q⟩ ⟨0, by omega⟩,
                 head := 0, tape := packedStageTape M b n (J_last + 1) } := by
        dsimp only [s_pack]; rw [runSym_add, runSym_add, hr_pre]; dsimp only; rw [hch_last]; exact hrew
      have hs_pack_le : s_pack ≤ (2 * (b + 2) + 4) * (m + 1) * (m + 1) := by
        have hJ_le_m : J_last ≤ m - 1 := Nat.div_le_self (m - 1) (b + 2)
        have h1 : s_pre ≤ (m - 1) * ((2 * (b + 2) + 3) * (m + 1)) := Nat.le_trans hs_pre (Nat.mul_le_mul_right _ hJ_le_m)
        have h2 : ((2 * (b + 2) - 2) * J_last + (2 * (b + 2) + 3)) + (J_last + 3) ≤ 2 * ((2 * (b + 2) + 3) * (m + 1)) + (m + 1) * (m + 1) := by
          have ha : (2 * (b + 2) - 2) * J_last ≤ (2 * (b + 2) + 3) * m := Nat.mul_le_mul (by omega) (by omega)
          have hb : J_last + 3 ≤ (2 * (b + 2) + 3) * 1 + m := by omega
          have hm_le_p : m ≤ (2 * (b + 2) + 3) * m := Nat.le_mul_of_pos_left m (by omega)
          have h2x := Nat.two_mul ((2 * (b + 2) + 3) * (m + 1)); rw [h2x, Nat.mul_succ (2 * (b + 2) + 3) m]; omega
        have h3 : (m - 1 + 2) * ((2 * (b + 2) + 3) * (m + 1)) + (m + 1) * (m + 1) =
            (2 * (b + 2) + 4) * (m + 1) * (m + 1) := by
          rw [show m - 1 + 2 = m + 1 by omega]
          calc (m + 1) * ((2 * (b + 2) + 3) * (m + 1)) + (m + 1) * (m + 1)
              = (2 * (b + 2) + 3) * ((m + 1) * (m + 1)) + 1 * ((m + 1) * (m + 1)) := by
                rw [← Nat.mul_assoc (m + 1) (2 * (b + 2) + 3) (m + 1), Nat.mul_comm (m + 1) (2 * (b + 2) + 3), Nat.mul_assoc, Nat.one_mul]
            _ = (2 * (b + 2) + 4) * ((m + 1) * (m + 1)) := by rw [← Nat.add_mul]
            _ = (2 * (b + 2) + 4) * (m + 1) * (m + 1) := (Nat.mul_assoc _ _ _).symm
        have hsum : (m - 1) * ((2 * (b + 2) + 3) * (m + 1)) + 2 * ((2 * (b + 2) + 3) * (m + 1)) = (m - 1 + 2) * ((2 * (b + 2) + 3) * (m + 1)) := (Nat.add_mul _ _ _).symm
        dsimp only [s_pack]; omega
      let numCyc := T n / (b + 2) + 1
      have hT_le : T n ≤ numCyc * (b + 2) := by
        have hdiv := Nat.div_add_mod (T n) (b + 2)
        have hmod := Nat.mod_lt (T n) (show 0 < b + 2 by omega)
        dsimp only [numCyc]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (b + 2)]; omega
      have horig_halt : runCfgLs (numCyc * (b + 2)) (M.init n) = .inl (f n) := by
        have hTn := hM n; rw [run_eq_runCfgLs] at hTn
        rw [show numCyc * (b + 2) = T n + (numCyc * (b + 2) - T n) by omega, runCfgLs_add, hTn]
      have hdec0 : SuperDecodes M b (packedStageTape M b n (J_last + 1)) (M.init n).tape :=
        packedStageTape_decodes_init M b n (J_last + 1) hcov_last
      have hmac := macro_multi_cycles M f b K0 numCyc
        { state := .macroStart ⟨0, Nat.succ_pos M.q⟩ ⟨0, by omega⟩, head := 0, tape := packedStageTape M b n (J_last + 1) }
        (M.init n) 0 ⟨0, by omega⟩ (f n) rfl rfl (by change (0 : Int) = ((b + 2 : Nat) : Int) * 0 + 0; omega) hdec0 horig_halt
      have hexact : SM.runSym ((2 * K0 + 2) + s_pack + 7 * numCyc) (SM.init n) = .inl (f n) := by
        rw [runSym_add, runSym_add, hp1]; dsimp only; rw [hr_pack]; exact hmac
      exact runSym_mono_inl SM (by dsimp only [m, numCyc] at hs_pack_le ⊢; omega) hexact

/-! ### 4. Asymptotic Bit-Length Overhead & Slope-Collapse Equivalences (Headlines 3, 4, & 5) -/

private theorem cubic_step_ls (x : Nat) (hx : 7 ≤ x) :
    (x + 1) * (x + 1) * (x + 1) ≤ 2 * (x * x * x) := by
  have h2 : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by
    rw [Nat.mul_succ, Nat.succ_mul]; omega
  have h3 : (x + 1) * (x + 1) * (x + 1) = x * x * x + 3 * (x * x) + 3 * x + 1 := by
    rw [Nat.mul_succ ((x + 1) * (x + 1)) x, h2, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have h2xx : (2 * x) * x = 2 * (x * x) := Nat.mul_assoc 2 x x
    rw [h2xx]; omega
  have hlin : 3 * x + 1 ≤ x * x := by
    have h4x : 4 * x ≤ x * x := by
      rw [Nat.mul_comm 4 x]; exact Nat.mul_le_mul_left x (by omega)
    omega
  have hquad : 4 * (x * x) ≤ x * x * x := by
    rw [Nat.mul_comm 4 (x * x)]; exact Nat.mul_le_mul_left (x * x) (by omega)
  rw [h3, Nat.two_mul (x * x * x)]; omega

private theorem cubic_le_two_pow_ls : forall d : Nat,
    (16 + d + 2) * (16 + d + 2) * (16 + d + 2) ≤ 2 ^ (16 + d)
  | 0 => by
    have h1 : (16 + 0 + 2) * (16 + 0 + 2) * (16 + 0 + 2) = 5832 := rfl
    have h2 : 2 ^ (16 + 0) = 65536 := rfl
    omega
  | d + 1 => by
    have ih := cubic_le_two_pow_ls d
    have hstep := cubic_step_ls (16 + d + 2) (by omega)
    have heq1 : 16 + (d + 1) + 2 = (16 + d + 2) + 1 := by omega
    have heq2 : 2 ^ (16 + (d + 1)) = 2 * 2 ^ (16 + d) := by
      rw [show 16 + (d + 1) = (16 + d) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [heq1, heq2]
    exact Nat.le_trans hstep (Nat.mul_le_mul_left 2 ih)

private theorem quad_bitLenLs_threshold (M_fac P_fac : Nat) :
    exists K0 : Nat, 1 ≤ K0 ∧ forall n : Nat, 2 ^ K0 ≤ n ->
      M_fac * (P_fac * (bitLenLs n + 1) * (bitLenLs n + 1) + (2 * K0 + 9)) ≤ n := by
  let K0 := max 17 (2 * M_fac * (P_fac + 10) + 2)
  refine ⟨K0, by dsimp only [K0]; omega, fun n hge => ?_⟩
  let m := bitLenLs n
  have hKm : K0 < m := by
    apply Classical.byContradiction; intro hle
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ K0 by omega)
    have hlt := lt_two_pow_bitLenLs n; dsimp only [m] at *; omega
  have hm18 : 18 ≤ m := by dsimp only [K0] at hKm; omega
  have hcub : (m + 1) * ((m + 1) * (m + 1)) ≤ n := by
    have hc := cubic_le_two_pow_ls (m - 17)
    rw [show 16 + (m - 17) + 2 = m + 1 by omega, show 16 + (m - 17) = m - 1 by omega, Nat.mul_assoc] at hc
    exact Nat.le_trans hc (two_pow_le_of_lt_bitLenLs (show m - 1 < bitLenLs n by dsimp only [m] at *; omega))
  have h2K9 : 2 * K0 + 9 ≤ 3 * ((m + 1) * (m + 1)) := by
    have h1 : 2 * K0 + 9 ≤ 3 * (m + 1) := by omega
    have h2 : 3 * (m + 1) ≤ 3 * ((m + 1) * (m + 1)) := Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left (m + 1) (by omega))
    omega
  have hin : P_fac * (m + 1) * (m + 1) + (2 * K0 + 9) ≤ (P_fac + 3) * ((m + 1) * (m + 1)) := by
    rw [Nat.add_mul P_fac 3 ((m + 1) * (m + 1)), Nat.mul_assoc P_fac (m + 1) (m + 1)]; omega
  have hfac : M_fac * (P_fac + 3) ≤ m + 1 := by
    have hle1 : M_fac * (P_fac + 3) ≤ M_fac * (P_fac + 10) := Nat.mul_le_mul_left M_fac (by omega)
    have hle2 : 2 * (M_fac * (P_fac + 10)) + 2 ≤ K0 := by
      rw [← Nat.mul_assoc 2 M_fac _]; exact Nat.le_max_right 17 _
    omega
  calc M_fac * (P_fac * (m + 1) * (m + 1) + (2 * K0 + 9))
      ≤ M_fac * ((P_fac + 3) * ((m + 1) * (m + 1))) := Nat.mul_le_mul_left M_fac hin
    _ = (M_fac * (P_fac + 3)) * ((m + 1) * (m + 1)) := (Nat.mul_assoc _ _ _).symm
    _ ≤ (m + 1) * ((m + 1) * (m + 1)) := Nat.mul_le_mul_right _ hfac
    _ ≤ n := hcub

private theorem div_scale_bound_ls (C m X : Nat) :
    (14 * m) * ((C * X) / (14 * C * m + 2)) ≤ X := by
  by_cases hC0 : C = 0
  · subst hC0; rw [Nat.zero_mul, Nat.zero_div, Nat.mul_zero]; exact Nat.zero_le X
  · let B := 14 * C * m + 2
    let Q := (C * X) / B
    have h1 : B * Q ≤ C * X := Nat.mul_div_le (C * X) B
    have h2 : C * ((14 * m) * Q) ≤ B * Q := by
      have heq : C * ((14 * m) * Q) = (14 * C * m) * Q := by
        rw [← Nat.mul_assoc C (14 * m) Q, ← Nat.mul_assoc C 14 m, Nat.mul_comm C 14]
      rw [heq]; exact Nat.mul_le_mul_right Q (by dsimp only [B]; omega)
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans h2 h1) (by omega)

private theorem run_mono_ls {M : Machine} {n t1 t2 : Nat} {ans : Bool} (hle : t1 ≤ t2)
    (h1 : M.run n t1 = .inl ans) : M.run n t2 = .inl ans := by
  rw [run_eq_runCfgLs] at h1 ⊢
  rw [show t2 = t1 + (t2 - t1) by omega, runCfgLs_add, h1]

private theorem linear_speedup_core_ls {f : Nat -> Bool} {M : Machine} {C : Nat}
    (hM : Computes M f (fun n => C * (n + 1))) (m : Nat) (hm : 0 < m) :
    exists (MB : Machine) (K0 : Nat),
      (forall n : Nat, n < 2 ^ K0 -> MB.run n (bitLenLs n + 1) = .inl (f n) ∧ MB.run n (n + 1) = .inl (f n)) ∧
      (exists T : Nat -> Nat, Computes MB f T ∧ forall n : Nat, 2 ^ K0 ≤ n -> m * T n ≤ n) := by
  let b := 14 * C * (3 * m)
  obtain ⟨K0, hK1, hK0⟩ := quad_bitLenLs_threshold (3 * m) (2 * (b + 2) + 4)
  let MB := speedupMachine M f b K0
  have hsp := one_tape_block_speedup_machine M f (fun n => C * (n + 1)) hM b K0
  dsimp only at hsp
  let T_full := fun n => 7 * ((C * (n + 1)) / (b + 2) + 1) + (2 * (b + 2) + 4) * (bitLenLs n + 1) * (bitLenLs n + 1) + (2 * K0 + 2)
  refine ⟨MB, K0, hsp.1, T_full, hsp.2, fun n hge => ?_⟩
  have _ := hm
  have hn2 : 2 ≤ n := Nat.le_trans (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hK1; omega) hge
  have hdiv := div_scale_bound_ls C (3 * m) (n + 1)
  change (14 * (3 * m)) * ((C * (n + 1)) / (b + 2)) ≤ n + 1 at hdiv
  have hQ : 6 * (m * (7 * ((C * (n + 1)) / (b + 2)))) ≤ n + 1 := by
    have heq : 6 * (m * (7 * ((C * (n + 1)) / (b + 2)))) = (14 * (3 * m)) * ((C * (n + 1)) / (b + 2)) := by
      calc 6 * (m * (7 * ((C * (n + 1)) / (b + 2))))
          = (6 * (m * 7)) * ((C * (n + 1)) / (b + 2)) := by rw [← Nat.mul_assoc 6 m _, ← Nat.mul_assoc (6 * m) 7 _, Nat.mul_assoc 6 m 7]
        _ = (14 * (3 * m)) * ((C * (n + 1)) / (b + 2)) := by congr 1; omega
    rw [heq]; exact hdiv
  have hov : 3 * (m * ((2 * (b + 2) + 4) * (bitLenLs n + 1) * (bitLenLs n + 1) + (2 * K0 + 9))) ≤ n := by
    have h0 := hK0 n hge; rwa [Nat.mul_assoc 3 m _] at h0
  have hsplit_T : m * T_full n = m * (7 * ((C * (n + 1)) / (b + 2))) + m * ((2 * (b + 2) + 4) * (bitLenLs n + 1) * (bitLenLs n + 1) + (2 * K0 + 9)) := by
    dsimp only [T_full]
    have hin : 7 * ((C * (n + 1)) / (b + 2) + 1) + (2 * (b + 2) + 4) * (bitLenLs n + 1) * (bitLenLs n + 1) + (2 * K0 + 2) =
        7 * ((C * (n + 1)) / (b + 2)) + ((2 * (b + 2) + 4) * (bitLenLs n + 1) * (bitLenLs n + 1) + (2 * K0 + 9)) := by omega
    rw [hin, Nat.mul_add m _ _]
  rw [hsplit_T]; omega

/-- Universal linear-time slope collapse (`linear_time_unit_and_fractional_slope_equivalences`):
for every `f : Nat -> Bool`, arbitrary linear-time computability `C * (n + 1)` is equivalent to
unit-slope computability `n + 1` (`C = 1`), to arbitrary global fractional slope
`n / m + bitLenLs n + 1`, and to eventual fractional slope `m * T n <= n`. -/
theorem linear_time_unit_and_fractional_slope_equivalences (f : Nat -> Bool) :
    ((exists (M : Machine) (C : Nat), Computes M f (fun n => C * (n + 1))) ↔
      (exists M : Machine, Computes M f (fun n => n + 1))) ∧
    ((exists (M : Machine) (C : Nat), Computes M f (fun n => C * (n + 1))) ↔
      (forall m : Nat, 0 < m -> exists M : Machine, Computes M f (fun n => n / m + bitLenLs n + 1))) ∧
    ((exists (M : Machine) (C : Nat), Computes M f (fun n => C * (n + 1))) ↔
      (forall m : Nat, 0 < m -> exists (M : Machine) (T : Nat -> Nat), Computes M f T ∧
        exists N : Nat, forall n : Nat, N ≤ n -> m * T n ≤ n)) := by
  refine ⟨Iff.intro (fun ⟨M, C, hM⟩ => ?_) (fun ⟨M, hM⟩ => ⟨M, 1, fun n => by dsimp only; rw [Nat.one_mul]; exact hM n⟩),
          Iff.intro (fun ⟨M, C, hM⟩ m hm => ?_) (fun hall => ?_),
          Iff.intro (fun ⟨M, C, hM⟩ m hm => ?_) (fun hall => ?_)⟩
  · obtain ⟨MB, K0, hfast, T, hT, hlarge⟩ := linear_speedup_core_ls hM 1 (by decide)
    refine ⟨MB, fun n => ?_⟩
    by_cases hlt : n < 2 ^ K0
    · exact (hfast n hlt).2
    · have hle1 := hlarge n (Nat.le_of_not_lt hlt); rw [Nat.one_mul] at hle1
      exact run_mono_ls (by omega : T n ≤ n + 1) (hT n)
  · obtain ⟨MB, K0, hfast, T, hT, hlarge⟩ := linear_speedup_core_ls hM m hm
    refine ⟨MB, fun n => ?_⟩
    by_cases hlt : n < 2 ^ K0
    · exact run_mono_ls (by have := Nat.zero_le (n / m); omega : bitLenLs n + 1 ≤ n / m + bitLenLs n + 1) (hfast n hlt).1
    · have hle_m := hlarge n (Nat.le_of_not_lt hlt)
      have hdiv_le : T n ≤ n / m := by
        apply Classical.byContradiction; intro hgt
        have h1 : m * (n / m + 1) ≤ m * T n := Nat.mul_le_mul_left m (by omega)
        have hdm := Nat.div_add_mod n m; have hmod := Nat.mod_lt n hm
        rw [Nat.mul_succ m (n / m)] at h1; omega
      exact run_mono_ls (by omega : T n ≤ n / m + bitLenLs n + 1) (hT n)
  · obtain ⟨M, hM⟩ := hall 1 (by decide)
    refine ⟨M, 2, hM.mono (fun n => ?_)⟩
    have := bitLenLs_le_self n; rw [Nat.div_one]; omega
  · obtain ⟨MB, K0, _, T, hT, hlarge⟩ := linear_speedup_core_ls hM m hm
    exact ⟨MB, T, hT, 2 ^ K0, hlarge⟩
  · obtain ⟨M, T, hT, N, hN⟩ := hall 1 (by decide)
    let C := partialSum T N + 1
    refine ⟨M, C, hT.mono (fun n => ?_)⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn; rw [Nat.one_mul] at h1
      have hc1 : 1 * (n + 1) ≤ C * (n + 1) := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
      omega
    · have hps := le_partialSum T (show n < N by omega)
      have hc1 : C * 1 ≤ C * (n + 1) := Nat.mul_le_mul_left C (by omega)
      dsimp only [C] at hc1 ⊢; omega

/-- Constant-free unit-slope collapse of `Problem3` and exact quantifier-order characterizations
contrasting `Problem3` against `Problem3Verbal` (`problem3_unit_slope_and_quantifier_equivalences`). -/
theorem problem3_unit_slope_and_quantifier_equivalences :
    (Problem3 ↔ ¬ exists M : Machine, Computes M center (fun n => n + 1)) ∧
    (Problem3 ↔ forall m : Nat, 0 < m -> ¬ exists M : Machine,
      Computes M center (fun n => n / m + bitLenLs n + 1)) ∧
    (Problem3 ↔ forall m : Nat, 0 < m -> ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧ exists N : Nat, forall n : Nat, N ≤ n -> m * T n ≤ n) ∧
    (Problem3 ↔ exists m : Nat, 0 < m ∧ ¬ exists (M : Machine) (T : Nat -> Nat),
      Computes M center T ∧ exists N : Nat, forall n : Nat, N ≤ n -> m * T n ≤ n) := by
  have ⟨heq1, heq2, heq3⟩ := linear_time_unit_and_fractional_slope_equivalences center
  unfold Problem3
  have h_any_m_to_lin : forall {m : Nat}, 0 < m ->
      (exists (M : Machine) (T : Nat -> Nat), Computes M center T ∧ exists N : Nat, forall n : Nat, N ≤ n -> m * T n ≤ n) ->
      exists (M : Machine) (C : Nat), Computes M center (fun n => C * (n + 1)) := by
    intro m hm ⟨M, T, hT, N, hN⟩
    let C := partialSum T N + 1
    refine ⟨M, C, hT.mono (fun n => ?_)⟩
    by_cases hn : N ≤ n
    · have h1 := hN n hn
      have hle_mT : 1 * T n ≤ m * T n := Nat.mul_le_mul_right _ hm
      have hc1 : 1 * (n + 1) ≤ C * (n + 1) := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
      omega
    · have hps := le_partialSum T (show n < N by omega)
      have hc1 : C * 1 ≤ C * (n + 1) := Nat.mul_le_mul_left C (by omega)
      dsimp only [C] at hc1 ⊢; omega
  have h_frac_m_to_lin : forall {m : Nat}, 0 < m ->
      (exists M : Machine, Computes M center (fun n => n / m + bitLenLs n + 1)) ->
      exists (M : Machine) (C : Nat), Computes M center (fun n => C * (n + 1)) := by
    intro m _ ⟨M, hM⟩
    refine ⟨M, 2, hM.mono (fun n => ?_)⟩
    have h1 := Nat.div_le_self n m; have h2 := bitLenLs_le_self n; omega
  refine ⟨Iff.intro (fun hnp h1 => hnp (heq1.mpr h1)) (fun hn1 hp => hn1 (heq1.mp hp)),
          Iff.intro (fun hnp m hm hex => hnp (h_frac_m_to_lin hm hex)) (fun hall hp => hall 1 (by decide) (heq2.mp hp 1 (by decide))),
          Iff.intro (fun hnp m hm hex => hnp (h_any_m_to_lin hm hex)) (fun hall hp => hall 1 (by decide) (heq3.mp hp 1 (by decide))),
          Iff.intro (fun hnp => ⟨1, by decide, fun hex => hnp (h_any_m_to_lin (by decide) hex)⟩) (fun ⟨m, hm, hnm⟩ hp => hnm (heq3.mp hp m hm))⟩

private theorem self_le_pow_pos_ls (x : Nat) : forall d : Nat, 1 ≤ d -> x ≤ x ^ d
  | 0, h => by omega
  | 1, _ => by rw [Nat.pow_one]; exact Nat.le_refl x
  | d + 2, _ => by
    have ih := self_le_pow_pos_ls x (d + 1) (by omega)
    by_cases hx0 : x = 0
    · subst hx0; exact Nat.zero_le _
    · rw [Nat.pow_succ]
      exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (by omega))

/-- Higher-degree monomial slope collapse (`higher_degree_monomial_slope_collapse`): for every
`f : Nat -> Bool` and every degree `d >= 1`, `C * (n + 1)^d` computability collapses to unit
coefficient `(n + 1)^d` (`C = 1`). -/
theorem higher_degree_monomial_slope_collapse :
    (forall (f : Nat -> Bool) (d : Nat), 1 ≤ d ->
      ((exists (M : Machine) (C : Nat), Computes M f (fun n => C * (n + 1) ^ d)) ↔
        (exists M : Machine, Computes M f (fun n => (n + 1) ^ d)))) ∧
    (forall d : Nat, 1 ≤ d ->
      ((¬ exists (M : Machine) (C : Nat), Computes M center (fun n => C * (n + 1) ^ d)) ↔
        (¬ exists M : Machine, Computes M center (fun n => (n + 1) ^ d)))) := by
  have hgen : forall (f : Nat -> Bool) (d : Nat), 1 ≤ d ->
      ((exists (M : Machine) (C : Nat), Computes M f (fun n => C * (n + 1) ^ d)) ↔
        (exists M : Machine, Computes M f (fun n => (n + 1) ^ d))) := by
    intro f d hd
    refine Iff.intro (fun ⟨M, C, hM⟩ => ?_) (fun ⟨M, hM⟩ => ⟨M, 1, fun n => by dsimp only; rw [Nat.one_mul]; exact hM n⟩)
    let b := 14 * C * 3
    obtain ⟨K0, hK1, hK0⟩ := quad_bitLenLs_threshold 3 (2 * (b + 2) + 4)
    let MB := speedupMachine M f b K0
    have hsp := one_tape_block_speedup_machine M f (fun n => C * (n + 1) ^ d) hM b K0
    dsimp only at hsp
    refine ⟨MB, fun n => ?_⟩
    have hnd : n + 1 ≤ (n + 1) ^ d := self_le_pow_pos_ls (n + 1) d hd
    by_cases hlt : n < 2 ^ K0
    · exact run_mono_ls hnd (hsp.1 n hlt).2
    · have hge := Nat.le_of_not_lt hlt
      have hn2 : 2 ≤ n := Nat.le_trans (by have := Nat.pow_le_pow_right (by decide : 0 < 2) hK1; omega) hge
      have hdiv := div_scale_bound_ls C 3 ((n + 1) ^ d)
      change (14 * 3) * ((C * (n + 1) ^ d) / (b + 2)) ≤ (n + 1) ^ d at hdiv
      have hQ : 6 * (7 * ((C * (n + 1) ^ d) / (b + 2))) ≤ (n + 1) ^ d := by rwa [← Nat.mul_assoc 6 7 _]
      have hov := hK0 n hge
      have hle_d : 7 * ((C * (n + 1) ^ d) / (b + 2) + 1) + (2 * (b + 2) + 4) * (bitLenLs n + 1) * (bitLenLs n + 1) + (2 * K0 + 2) ≤ (n + 1) ^ d := by omega
      exact run_mono_ls hle_d (hsp.2 n)
  refine ⟨hgen, fun d hd => ?_⟩
  have h := hgen center d hd
  exact Iff.intro (fun h1 h2 => h1 (h.mpr h2)) (fun h1 h2 => h1 (h.mp h2))

end Ruliology.CellularAutomata.Rule30LinearSpeedup
