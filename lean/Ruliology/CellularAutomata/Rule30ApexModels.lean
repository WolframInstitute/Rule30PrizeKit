module

public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightCone

@[expose] public section

/-!
# Rule 30 Light-Cone Apex: Nondeterministic, Parity, Two-Way Crossing Bounds, and Breaking the White-Suffix Barrier

In the row-as-input light-cone apex model of `R30-20261126-544d72`, `R30-20261128-a7bb4f`,
`R30-20261217-6bdc22`, and `R30-20261218-b6659a`, a machine reads an odd-length initial row `w`
of length `2t + 1` and outputs the single cell `apex w` left after `t` steps of Rule 30 on the
shrinking light-cone triangle.

We establish four sets of unconditional results in pure core Lean 4.35.0 (zero Mathlib imports,
standard axioms only, no `sorry`, `axiom`, `native_decide`, `decide +native`, or `bv_decide`):

1. **Eastern sensitivity (`apex_flip_last_iff`, `g0_rightmost_true_even`):** For even-length `w`,
   the discrete eastern derivative `delta w := xor (apex (w ++ [false])) (apex (w ++ [true]))`
   equals `true` (`InG0 w`) iff every odd-indexed suffix `w.drop (2 * j + 1)` has apex `false`.
   In particular, the rightmost `true` cell of any `InG0` row sits at an even index.
2. **Unified triangular difference-matrix engine (`nfa_confa_product_ge`, `nfa_states_sq_ge`,
   `ufa_and_xor_nfa_states_ge`, `two_way_crossing_states_ge`):** Any `M`-order triangular
   apex-difference family at cut `k` and horizon `N` forces:
   - `M ≤ S` states for every 1-way left-to-right DFA,
   - `M ≤ S1 * S0` for any NFA / co-NFA pair recognizing `apex` and `!apex`, and hence
     `M ≤ S * (S + 1)` for every single NFA via first-bit self-duality (`complementNFA`),
   - `M ≤ S` for every unambiguous NFA (`UFA`) and every parity NFA (`XorNFA`) via core-Lean
     Gaussian elimination over `F2`,
   - `M ≤ T.leaves` for every two-way deterministic communication protocol tree `T`, and hence
     `M ≤ 2 * (S + 1) ^ c` for every two-way DFA making at most `c` crossings across the cut.
3. **White-suffix rank cap and unconditional all-`N` bounds (`white_suffix_f2_rank_cap`,
   `apex_machine_bounds_all_N`):** Any white-suffix probe family at even cut `2 * r ≤ 2 * N` has
   `F2` rank capped at `N - r + 1`. An explicit `lift00` backward-preimage family attains order
   `M = (N + 1) / 2` for every `N : Nat`, yielding the first unconditional all-`N` NFA, UFA,
   parity-NFA, and two-way crossing/communication lower bounds for the Rule 30 light-cone apex.
4. **Right-corner activation identity matrix shattering the white-suffix cap
   (`right_corner_identity_matrix`, `even_zero_shatters_white_cap_128`):** Pairing even-zero `G0`
   prefixes with distinct clearing suffixes produces an exact `M × M` identity eastern-derivative
   matrix. At `r = 7`, `N = 19` (odd row length `≤ 39`, cut `14`), a kernel-verified 128-element
   family yields an exact `128 × 128` identity matrix, shattering the white-suffix cap
   `N - r + 1 = 13` by nearly 10x and forcing `128 ≤ S` for DFAs/UFAs/parity-NFAs, `128 ≤ T.leaves`
   for two-way protocols, and `11 ≤ S` for general NFAs.
-/

namespace Ruliology.CellularAutomata.Rule30ApexModels

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Realization
open Ruliology.CellularAutomata.Rule30LightCone

/-! ## 1. Finite-Row Apex, Eastern Sensitivity (`InG0`), and Backward `lift00` -/

/-- One shrinking Rule 30 step on a finite row list. -/
def stepRow : List Bool → List Bool
  | a :: b :: c :: rest => rule a b c :: stepRow (b :: c :: rest)
  | _ => []

/-- Iterate `stepRow` exactly `t` times and read the first cell. -/
def apexN : Nat → List Bool → Bool
  | 0, w => w.headD false
  | t + 1, w => apexN t (stepRow w)

/-- Light-cone apex of a finite row `w`: evolve `w.length / 2` steps and read the top cell. -/
def apex (w : List Bool) : Bool := apexN (w.length / 2) w

/-- Discrete eastern derivative of an even-length row `w`. -/
def delta (w : List Bool) : Bool := xor (apex (w ++ [false])) (apex (w ++ [true]))

/-- `InG0 w` holds when flipping the appended rightmost bit flips the light-cone apex. -/
def InG0 (w : List Bool) : Prop := delta w = true

theorem length_stepRow : ∀ w : List Bool, (stepRow w).length = w.length - 2
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: b :: c :: rest => by
    simp only [stepRow, List.length_cons]
    have ih := length_stepRow (b :: c :: rest)
    simp only [List.length_cons] at ih
    omega

theorem getD_stepRow : ∀ (w : List Bool) (i : Nat), i + 2 < w.length →
    (stepRow w).getD i false =
      rule (w.getD i false) (w.getD (i + 1) false) (w.getD (i + 2) false)
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | [_, _], _, hi => by simp only [List.length_cons, List.length_nil] at hi; omega
  | _ :: _ :: _ :: _, 0, _ => rfl
  | _ :: b :: c :: rest, i + 1, hi => by
    simp only [stepRow, List.getD_cons_succ]
    exact getD_stepRow (b :: c :: rest) i (by simp only [List.length_cons] at hi ⊢; omega)

theorem apexN_eq_evol : ∀ (t : Nat) (x : Int → Bool) (p : Int) (w : List Bool),
    w.length = 2 * t + 1 →
    (∀ i : Nat, i < 2 * t + 1 → w.getD i false = x (p - t + i)) →
    apexN t w = evol x t p
  | 0, x, p, w, hlen, hag => by
    cases w with
    | nil => simp at hlen
    | cons a rest =>
      have h0 := hag 0 (by omega)
      simpa [apexN, evol] using h0
  | t + 1, x, p, w, hlen, hag => by
    have hstepLen : (stepRow w).length = 2 * t + 1 := by
      rw [length_stepRow, hlen]; omega
    have hstepAg : ∀ i : Nat, i < 2 * t + 1 →
        (stepRow w).getD i false = evol x 1 (p - t + i) := by
      intro i hi
      rw [getD_stepRow w i (by omega)]
      have e0 := hag i (by omega)
      have e1 := hag (i + 1) (by omega)
      have e2 := hag (i + 2) (by omega)
      rw [e0, e1, e2]
      have harg0 : x (p - ((t + 1 : Nat) : Int) + (i : Int)) = x (p - (t : Int) + (i : Int) - 1) :=
        congrArg x (by omega)
      have harg1 : x (p - ((t + 1 : Nat) : Int) + ((i + 1 : Nat) : Int)) = x (p - (t : Int) + (i : Int)) :=
        congrArg x (by omega)
      have harg2 : x (p - ((t + 1 : Nat) : Int) + ((i + 2 : Nat) : Int)) = x (p - (t : Int) + (i : Int) + 1) :=
        congrArg x (by omega)
      rw [harg0, harg1, harg2]
      rfl
    have ih := apexN_eq_evol t (evol x 1) p (stepRow w) hstepLen hstepAg
    have hrest : ∀ (s : Nat) (q : Int), evol (evol x 1) s q = evol x (s + 1) q := by
      intro s
      induction s with
      | zero => intro _; rfl
      | succ s ihs =>
        intro q
        change rule (evol (evol x 1) s (q - 1)) (evol (evol x 1) s q)
                    (evol (evol x 1) s (q + 1)) =
               rule (evol x (s + 1) (q - 1)) (evol x (s + 1) q) (evol x (s + 1) (q + 1))
        rw [ihs, ihs, ihs]
    simpa [apexN, hrest] using ih

theorem apex_eq_evol (t : Nat) (w : List Bool) (hw : w.length = 2 * t + 1) :
    apex w = evol (fun q => w.getD q.toNat false) t (t : Int) := by
  unfold apex
  rw [show w.length / 2 = t by omega]
  apply apexN_eq_evol t _ (t : Int) w hw
  intro i _
  have : ((t : Int) - (t : Int) + (i : Int)).toNat = i := by omega
  rw [this]

/-- Tie finite-row `apex` to the official kit definition `Rule30Jen.cell t 0`. -/
theorem apex_eq_cell (t : Nat) :
    apex (List.replicate t false ++ true :: List.replicate t false) = cell t 0 := by
  have hw : (List.replicate t false ++ true :: List.replicate t false).length = 2 * t + 1 := by
    simp; omega
  rw [apex_eq_evol t _ hw]
  have hev : evol (fun q => (List.replicate t false ++ true :: List.replicate t false).getD q.toNat false) t (t : Int) =
      evol (fun q => decide (q = (t : Int))) t (t : Int) := by
    apply evol_window
    intro q h1 h2
    by_cases hlt : q.toNat < t
    · have hne : q ≠ (t : Int) := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hlt]),
          List.getElem?_replicate]
      simp [hlt, hne]
    · by_cases heq : q.toNat = t
      · have hqt : q = (t : Int) := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [heq])]
        simp [hqt]
      · have hne : q ≠ (t : Int) := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
        have hlen : (List.replicate t false).length = t := by simp
        rw [hlen]
        cases hsub : q.toNat - t with
        | zero => omega
        | succ k =>
          simp [show k < t by omega, hne]
  rw [hev]
  have hsh : ∀ (s : Nat) (p : Int), evol (fun q => decide (q = (t : Int))) s p = cell s (p - t) := by
    intro s
    induction s with
    | zero => intro p; simp [evol, cell]; constructor <;> intro h <;> omega
    | succ s ihs =>
      intro p
      change rule (evol _ s (p - 1)) (evol _ s p) (evol _ s (p + 1)) =
             rule (cell s (p - t - 1)) (cell s (p - t)) (cell s (p - t + 1))
      rw [ihs, ihs, ihs]
      have h1 : p - 1 - (t : Int) = p - (t : Int) - 1 := by omega
      have h2 : p + 1 - (t : Int) = p - (t : Int) + 1 := by omega
      rw [h1, h2]
  simpa using hsh t (t : Int)

theorem stepRow_flip_head : ∀ (a : Bool) (u : List Bool),
    stepRow ((!a) :: u) =
      match stepRow (a :: u) with
      | [] => []
      | h :: t => (!h) :: t
  | _, [] => rfl
  | _, [_] => rfl
  | _, _ :: _ :: _ => by
    simp only [stepRow, rule_flip_left]

theorem apexN_flip_head : ∀ (t : Nat) (a : Bool) (u : List Bool), u.length = 2 * t →
    apexN t ((!a) :: u) = !apexN t (a :: u)
  | 0, _, u, hu => by
    cases u with
    | nil => rfl
    | cons _ _ => simp at hu
  | t + 1, a, u, hu => by
    simp only [apexN, stepRow_flip_head]
    have hlen : (stepRow (a :: u)).length = 2 * t + 1 := by
      rw [length_stepRow]; simp [hu]; omega
    cases hs : stepRow (a :: u) with
    | nil => rw [hs] at hlen; simp at hlen
    | cons h rest =>
      rw [hs] at hlen
      simp only [List.length_cons] at hlen
      exact apexN_flip_head t h rest (by omega)

/-- **Leftmost permutivity of `apex`:** flipping the first bit of any odd-length row flips its apex. -/
theorem apex_flip_head (a : Bool) (u : List Bool) (hu : u.length % 2 = 0) :
    apex ((!a) :: u) = !apex (a :: u) := by
  unfold apex
  have hlen1 : ((!a) :: u).length / 2 = u.length / 2 := by simp; omega
  have hlen2 : (a :: u).length / 2 = u.length / 2 := by simp; omega
  rw [hlen1, hlen2]
  exact apexN_flip_head (u.length / 2) a u (by omega)

theorem apexN_replicate_false : ∀ (t : Nat), apexN t (List.replicate (2 * t + 1) false) = false
  | 0 => rfl
  | t + 1 => by
    rw [apexN_eq_evol (t + 1) (fun _ => false) 0 _ (by simp) (by
      intro i hi
      simp [List.getD_eq_getElem?_getD, hi])]
    exact evol_const_false (t + 1) 0

theorem apex_replicate_false (t : Nat) : apex (List.replicate (2 * t + 1) false) = false := by
  unfold apex
  have : (List.replicate (2 * t + 1) false).length / 2 = t := by simp; omega
  rw [this]
  exact apexN_replicate_false t

theorem xor_eq_true_iff_eq_not (a b : Bool) : xor a b = true ↔ b = !a := by
  cases a <;> cases b <;> decide

theorem xor_eq_false_iff_eq (a b : Bool) : xor a b = false ↔ b = a := by
  cases a <;> cases b <;> decide

theorem delta_eq_true_iff (w : List Bool) :
    delta w = true ↔ apex (w ++ [true]) = !apex (w ++ [false]) :=
  xor_eq_true_iff_eq_not _ _

/-- **Eastern sensitivity characterization (`apex_flip_last_iff`):** for any even-length row `w`
of length `2 * t`, `delta w = true` (`InG0 w`) iff every odd-indexed suffix `w.drop (2 * j + 1)`
(`j < t`) has apex `false`. -/
theorem apex_flip_last_iff (t : Nat) (w : List Bool) (hw : w.length = 2 * t) :
    delta w = true ↔ ∀ j : Nat, j < t → apex (w.drop (2 * j + 1)) = false := by
  let xf : Int → Bool := fun q => (w ++ [false]).getD q.toNat false
  let xt : Int → Bool := fun q => (w ++ [true]).getD q.toNat false
  have hlenf : (w ++ [false]).length = 2 * t + 1 := by simp [hw]
  have hlent : (w ++ [true]).length = 2 * t + 1 := by simp [hw]
  have hapf : apex (w ++ [false]) = evol xf t (t : Int) := apex_eq_evol t (w ++ [false]) hlenf
  have hapt : apex (w ++ [true]) = evol xt t (t : Int) := apex_eq_evol t (w ++ [true]) hlent
  rw [delta_eq_true_iff, hapf, hapt]
  have hag : ∀ q : Int, (t : Int) - t ≤ q → q < (t : Int) + t → xt q = xf q := by
    intro q _ h2
    have hq : q.toNat < w.length := by omega
    show (w ++ [true]).getD q.toNat false = (w ++ [false]).getD q.toNat false
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hq]
  have hflip : xt ((t : Int) + t) = !xf ((t : Int) + t) := by
    have hidx : ((t : Int) + t).toNat = w.length := by omega
    show (w ++ [true]).getD ((t : Int) + t).toNat false =
         !(w ++ [false]).getD ((t : Int) + t).toNat false
    rw [hidx]
    simp [List.getD_eq_getElem?_getD]
  rw [evol_flip_rightmost_iff t (t : Int) hag hflip]
  have hsub : ∀ s : Nat, s < t →
      evol xf s ((t : Int) + t - 1 - s) = apex (w.drop (2 * (t - 1 - s) + 1)) := by
    intro s hs
    have hdLen : (w.drop (2 * (t - 1 - s) + 1)).length = 2 * s + 1 := by
      simp [hw]; omega
    unfold apex
    rw [show (w.drop (2 * (t - 1 - s) + 1)).length / 2 = s by omega]
    symm
    apply apexN_eq_evol s xf ((t : Int) + t - 1 - s) _ hdLen
    intro i hi
    have hidx : 2 * (t - 1 - s) + 1 + i < w.length := by omega
    have hq : ((t : Int) + t - 1 - s - s + i).toNat = 2 * (t - 1 - s) + 1 + i := by omega
    show (w.drop (2 * (t - 1 - s) + 1)).getD i false =
         (w ++ [false]).getD ((t : Int) + t - 1 - s - s + i).toNat false
    rw [hq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_drop, List.getElem?_append_left hidx]
  constructor
  · intro hall j hj
    have hs : t - 1 - j < t := by omega
    have h := hall (t - 1 - j) hs
    rw [hsub (t - 1 - j) hs] at h
    simpa [show t - 1 - (t - 1 - j) = j by omega] using h
  · intro hall s hs
    rw [hsub s hs]
    exact hall (t - 1 - s) (by omega)

/-- **Even rightmost-black law for `InG0`:** in any even-length row `w` satisfying `InG0 w`, no odd
index `2 * j + 1` can be the rightmost `true` entry of `w`. -/
theorem g0_rightmost_true_even (t : Nat) (w : List Bool) (hw : w.length = 2 * t)
    (hg : InG0 w) (j : Nat) (hj : j < t)
    (htail : ∀ i : Nat, 2 * j + 1 < i → i < 2 * t → w.getD i false = false) :
    w.getD (2 * j + 1) false = false := by
  have hzero : apex (w.drop (2 * j + 1)) = false :=
    (apex_flip_last_iff t w hw).mp hg j hj
  have hd : w.drop (2 * j + 1) =
      w.getD (2 * j + 1) false :: List.replicate (2 * (t - 1 - j)) false := by
    apply list_eq_of_length_eq_of_getD (b := 2 * (t - 1 - j) + 1)
    · simp [hw]; omega
    · simp
    · intro i hi
      cases i with
      | zero =>
        simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      | succ k =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
        have := htail (2 * j + 1 + (k + 1)) (by omega) (by omega)
        simpa [List.getD_eq_getElem?_getD, show k < 2 * (t - 1 - j) by omega] using this
  rw [hd] at hzero
  cases hb : w.getD (2 * j + 1) false with
  | false => rfl
  | true =>
    rw [hb] at hzero
    have hf := apex_flip_head false (List.replicate (2 * (t - 1 - j)) false) (by simp)
    change apex (true :: List.replicate (2 * (t - 1 - j)) false) =
           !apex (false :: List.replicate (2 * (t - 1 - j)) false) at hf
    have hz : apex (false :: List.replicate (2 * (t - 1 - j)) false) = false := by
      have : false :: List.replicate (2 * (t - 1 - j)) false =
             List.replicate (2 * (t - 1 - j) + 1) false :=
        List.replicate_succ.symm
      rw [this]
      exact apex_replicate_false (t - 1 - j)
    rw [hz] at hf
    rw [hf] at hzero
    cases hzero

/-- Unique Rule 30 preimage of `w` ending in `[a, b]`. -/
def liftPair (a b : Bool) : List Bool → List Bool
  | [] => [a, b]
  | x :: rest =>
    match liftPair a b rest with
    | y :: z :: tail => xor x (y || z) :: y :: z :: tail
    | _ => [a, b]

/-- Unique Rule 30 preimage of `w` ending in `[false, false]`. -/
def lift00 : List Bool → List Bool := liftPair false false

theorem length_liftPair (a b : Bool) : ∀ w : List Bool, (liftPair a b w).length = w.length + 2
  | [] => rfl
  | _ :: rest => by
    have ih := length_liftPair a b rest
    simp only [liftPair]
    cases hl : liftPair a b rest with
    | nil => rw [hl] at ih; simp at ih
    | cons y ys =>
      cases ys with
      | nil => rw [hl] at ih; simp at ih
      | cons z tail =>
        rw [hl] at ih
        simp only [List.length_cons] at ih ⊢
        omega

theorem length_lift00 (w : List Bool) : (lift00 w).length = w.length + 2 :=
  length_liftPair false false w

theorem liftPair_eq_cons_cons (a b : Bool) (w : List Bool) :
    ∃ y z tail, liftPair a b w = y :: z :: tail := by
  have hlen := length_liftPair a b w
  cases hl : liftPair a b w with
  | nil => rw [hl] at hlen; simp at hlen
  | cons y ys =>
    cases ys with
    | nil => rw [hl] at hlen; simp at hlen
    | cons z tail => exact ⟨y, z, tail, rfl⟩

theorem stepRow_liftPair_append (a b c : Bool) : ∀ w : List Bool,
    stepRow (liftPair a b w ++ [c]) = w ++ [rule a b c]
  | [] => rfl
  | x :: rest => by
    obtain ⟨y, z, tail, hl⟩ := liftPair_eq_cons_cons a b rest
    have ih := stepRow_liftPair_append a b c rest
    rw [hl] at ih
    simp only [liftPair, hl, List.cons_append, stepRow]
    have hhead : rule (xor x (y || z)) y z = x := by
      unfold rule; cases x <;> cases y <;> cases z <;> rfl
    rw [hhead]
    exact congrArg (List.cons x) ih

theorem stepRow_lift00_append (c : Bool) (w : List Bool) :
    stepRow (lift00 w ++ [c]) = w ++ [c] := by
  have h := stepRow_liftPair_append false false c w
  have hr : rule false false c = c := by cases c <;> rfl
  rwa [hr] at h

theorem stepRow_lift00 (w : List Bool) : stepRow (lift00 w) = w := by
  induction w with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨y, z, tail, hl⟩ := liftPair_eq_cons_cons false false rest
    change stepRow (liftPair false false (x :: rest)) = x :: rest
    change stepRow (liftPair false false rest) = rest at ih
    rw [hl] at ih
    simp only [liftPair, hl, stepRow]
    have hhead : rule (xor x (y || z)) y z = x := by
      unfold rule; cases x <;> cases y <;> cases z <;> rfl
    rw [hhead]
    exact congrArg (List.cons x) ih

theorem apex_lift00_append (c : Bool) (w : List Bool) (hw : w.length % 2 = 0) :
    apex (lift00 w ++ [c]) = apex (w ++ [c]) := by
  unfold apex
  have hlen1 : (lift00 w ++ [c]).length / 2 = w.length / 2 + 1 := by
    simp [length_lift00]; omega
  have hlen2 : (w ++ [c]).length / 2 = w.length / 2 := by
    simp; omega
  rw [hlen1, hlen2, apexN, stepRow_lift00_append]

/-- **`lift00` invariance of the eastern derivative:** `delta (lift00 w) = delta w`. -/
theorem delta_lift00 (w : List Bool) (hw : w.length % 2 = 0) :
    delta (lift00 w) = delta w := by
  unfold delta
  rw [apex_lift00_append false w hw, apex_lift00_append true w hw]

/-- Iterate `lift00` `m` times. -/
def iterLift00 : Nat → List Bool → List Bool
  | 0, w => w
  | m + 1, w => lift00 (iterLift00 m w)

/-- Iterate `stepRow` `k` times. -/
def iterStepRow : Nat → List Bool → List Bool
  | 0, w => w
  | k + 1, w => stepRow (iterStepRow k w)

theorem iterLift00_add (j k : Nat) (w : List Bool) :
    iterLift00 (j + k) w = iterLift00 j (iterLift00 k w) := by
  induction j with
  | zero => simp [iterLift00]
  | succ j ih => rw [Nat.succ_add, iterLift00, ih, iterLift00]

theorem iterLift00_comm (k : Nat) (w : List Bool) :
    iterLift00 k (lift00 w) = lift00 (iterLift00 k w) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iterLift00, ih]

theorem length_lift00_iter (w : List Bool) :
    ∀ m : Nat, (iterLift00 m w).length = w.length + 2 * m
  | 0 => by simp [iterLift00]
  | m + 1 => by
    rw [iterLift00, length_lift00, length_lift00_iter w m]
    omega

theorem length_stepRow_iter (w : List Bool) :
    ∀ k : Nat, (iterStepRow k w).length = w.length - 2 * k
  | 0 => by simp [iterStepRow]
  | k + 1 => by
    rw [iterStepRow, length_stepRow, length_stepRow_iter w k]
    omega

theorem delta_lift00_iter (w : List Bool) (hw : w.length % 2 = 0) :
    ∀ j : Nat, delta (iterLift00 j w) = delta w
  | 0 => rfl
  | j + 1 => by
    rw [iterLift00, delta_lift00 _ (by rw [length_lift00_iter]; omega)]
    exact delta_lift00_iter w hw j

theorem lift00_append_two_false : ∀ w : List Bool,
    lift00 (w ++ [false, false]) = lift00 w ++ [false, false]
  | [] => rfl
  | x :: rest => by
    have ih := lift00_append_two_false rest
    obtain ⟨y, z, tail, hl⟩ := liftPair_eq_cons_cons false false rest
    change liftPair false false (x :: (rest ++ [false, false])) =
           liftPair false false (x :: rest) ++ [false, false]
    change liftPair false false (rest ++ [false, false]) =
           liftPair false false rest ++ [false, false] at ih
    rw [hl] at ih
    simp only [liftPair, ih, hl, List.cons_append]

theorem replicate_add_local {α : Type} (n m : Nat) (a : α) :
    List.replicate (n + m) a = List.replicate n a ++ List.replicate m a := by
  induction n with
  | zero => simp [List.replicate]
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

theorem lift00_append_rep_false (k : Nat) (w : List Bool) :
    lift00 (w ++ List.replicate (2 * k) false) = lift00 w ++ List.replicate (2 * k) false := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, replicate_add_local, ← List.append_assoc]
    have h2 : List.replicate 2 false = [false, false] := rfl
    rw [h2, lift00_append_two_false, ih, List.append_assoc]

theorem lift00_iter_append_rep_false (j k : Nat) (w : List Bool) :
    iterLift00 j (w ++ List.replicate (2 * k) false) =
      iterLift00 j w ++ List.replicate (2 * k) false := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterLift00, ih, lift00_append_rep_false, ← iterLift00]

theorem getD_stepRow_iter : ∀ (k : Nat) (w : List Bool) (i : Nat),
    i + 2 * k < w.length →
    (iterStepRow k w).getD i false =
      apexN k ((w.drop i).take (2 * k + 1))
  | 0, w, i, hi => by
    simp only [iterStepRow, apexN]
    cases hd : w.drop i with
    | nil =>
      have := congrArg List.length hd
      simp at this; omega
    | cons a rest =>
      have h0 : (w.drop i).getD 0 false = a := by simp [hd]
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero] at h0
      simpa [List.getD_eq_getElem?_getD] using h0
  | k + 1, w, i, hi => by
    rw [iterStepRow]
    have hlen : (iterStepRow k w).length = w.length - 2 * k := length_stepRow_iter w k
    rw [getD_stepRow _ i (by omega)]
    rw [getD_stepRow_iter k w i (by omega),
        getD_stepRow_iter k w (i + 1) (by omega),
        getD_stepRow_iter k w (i + 2) (by omega)]
    have hl : ((w.drop i).take (2 * (k + 1) + 1)).length = 2 * (k + 1) + 1 := by simp; omega
    let x : Int → Bool := fun q => w.getD q.toNat false
    have hside : ∀ (d : Nat), d ≤ 2 →
        apexN k ((w.drop (i + d)).take (2 * k + 1)) = evol x k ((i + d + k : Nat) : Int) := by
      intro d hd
      apply apexN_eq_evol k x ((i + d + k : Nat) : Int)
      · simp; omega
      · intro r hr
        have hidx : r < 2 * k + 1 := hr
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx, List.getElem?_drop]
        have hq : (((i + d + k : Nat) : Int) - (k : Int) + (r : Int)).toNat = i + d + r := by omega
        dsimp only [x]
        rw [hq, List.getD_eq_getElem?_getD]
    have h0 := hside 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, hside 1 (by omega), hside 2 (by omega)]
    have htop := apexN_eq_evol (k + 1) x ((i + k + 1 : Nat) : Int)
      ((w.drop i).take (2 * (k + 1) + 1)) hl (by
        intro r hr
        rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hr, List.getElem?_drop]
        have hq : (((i + k + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) + (r : Int)).toNat = i + r := by omega
        dsimp only [x]
        rw [hq, List.getD_eq_getElem?_getD])
    rw [htop]
    have harg0 : evol x k ((i + k : Nat) : Int) = evol x k (((i + k + 1 : Nat) : Int) - 1) :=
      congrArg (evol x k) (by omega)
    have harg1 : evol x k ((i + 1 + k : Nat) : Int) = evol x k ((i + k + 1 : Nat) : Int) :=
      congrArg (evol x k) (by omega)
    have harg2 : evol x k ((i + 2 + k : Nat) : Int) = evol x k (((i + k + 1 : Nat) : Int) + 1) :=
      congrArg (evol x k) (by omega)
    rw [harg0, harg1, harg2]
    rfl

theorem stepRow_iter_lift00_iter : ∀ (k : Nat) (w : List Bool),
    iterStepRow k (iterLift00 k w) = w
  | 0, _ => rfl
  | k + 1, w => by
    simp only [iterStepRow, iterLift00]
    rw [← iterLift00_comm k w, stepRow_iter_lift00_iter k (lift00 w), stepRow_lift00]

/-! ## 2. Core-Lean Combinatorics & `F2` Triangular Rank Lemma -/

theorem list_append_cancel_right {α : Type} : ∀ (l₁ l₂ r : List α), l₁ ++ r = l₂ ++ r → l₁ = l₂
  | _, _, [], h => by simpa using h
  | l₁, l₂, a :: r, h => by
    have : (l₁ ++ [a]) ++ r = (l₂ ++ [a]) ++ r := by simpa [List.append_assoc] using h
    have h1 := list_append_cancel_right (l₁ ++ [a]) (l₂ ++ [a]) r this
    have hrev := congrArg List.reverse h1
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
               List.cons.injEq] at hrev
    simpa using congrArg List.reverse hrev.2

/-- Self-contained pigeonhole lemma on `Fin`: an injection `Fin M → Fin S` forces `M ≤ S`. -/
theorem fin_le_of_inj : ∀ {M S : Nat} (f : Fin M → Fin S),
    (∀ i j, f i = f j → i = j) → M ≤ S
  | 0, _, _, _ => Nat.zero_le _
  | _ + 1, 0, f, _ => Fin.elim0 (f ⟨0, by omega⟩)
  | M + 1, S + 1, f, hinj => by
    let last : Fin (M + 1) := ⟨M, by omega⟩
    let g : Fin M → Fin S := fun i =>
      let y := f ⟨i.val, by omega⟩
      let p := f last
      if hlt : y.val < p.val then ⟨y.val, by omega⟩
      else ⟨y.val - 1, by
        have hne : y ≠ p := fun heq => by
          have := hinj ⟨i.val, by omega⟩ last heq
          have : i.val = M := congrArg Fin.val this
          omega
        have : y.val ≠ p.val := fun heq => hne (Fin.ext heq)
        omega⟩
    have hginj : ∀ i j : Fin M, g i = g j → i = j := by
      intro i j hij
      have hv : (g i).val = (g j).val := congrArg Fin.val hij
      simp only [g] at hv
      have hi : i.val < M := i.isLt
      have hj : j.val < M := j.isLt
      have hne_i : (f ⟨i.val, by omega⟩).val ≠ (f last).val := fun h => by
        have h1 := hinj ⟨i.val, by omega⟩ last (Fin.ext h)
        have h2 : i.val = M := congrArg Fin.val h1
        omega
      have hne_j : (f ⟨j.val, by omega⟩).val ≠ (f last).val := fun h => by
        have h1 := hinj ⟨j.val, by omega⟩ last (Fin.ext h)
        have h2 : j.val = M := congrArg Fin.val h1
        omega
      have hfval : (f ⟨i.val, by omega⟩).val = (f ⟨j.val, by omega⟩).val := by
        split at hv <;> split at hv <;> dsimp only at hv <;> omega
      have hfeq := hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.ext hfval)
      exact Fin.ext (by exact congrArg (fun x : Fin (M + 1) => x.val) hfeq)
    exact Nat.succ_le_succ (fin_le_of_inj g hginj)

/-- XOR of a Boolean family over `Fin n`. -/
def finXor : ∀ (n : Nat), (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (f ⟨0, by omega⟩) (finXor n (fun i => f ⟨i.val + 1, by omega⟩))

theorem finXor_congr : ∀ {n : Nat} {f g : Fin n → Bool},
    (∀ i, f i = g i) → finXor n f = finXor n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finXor, h ⟨0, by omega⟩]
    rw [finXor_congr (fun i => h ⟨i.val + 1, by omega⟩)]

theorem finXor_false : ∀ (n : Nat), finXor n (fun _ => false) = false
  | 0 => rfl
  | n + 1 => by simp only [finXor, finXor_false n]; rfl

theorem finXor_xor : ∀ (n : Nat) (f g : Fin n → Bool),
    finXor n (fun i => xor (f i) (g i)) = xor (finXor n f) (finXor n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [finXor, finXor_xor n]
    cases f ⟨0, by omega⟩ <;> cases g ⟨0, by omega⟩ <;>
      cases finXor n (fun i => f ⟨i.val + 1, by omega⟩) <;>
      cases finXor n (fun i => g ⟨i.val + 1, by omega⟩) <;> rfl

theorem finXor_and_left : ∀ (n : Nat) (c : Bool) (f : Fin n → Bool),
    finXor n (fun i => c && f i) = (c && finXor n f)
  | 0, c, _ => by cases c <;> rfl
  | n + 1, c, f => by
    simp only [finXor, finXor_and_left n]
    cases c <;> cases f ⟨0, by omega⟩ <;> cases finXor n (fun i => f ⟨i.val + 1, by omega⟩) <;> rfl

theorem finXor_and_right : ∀ (n : Nat) (f : Fin n → Bool) (c : Bool),
    finXor n (fun i => f i && c) = (finXor n f && c)
  | 0, _, c => by cases c <;> rfl
  | n + 1, f, c => by
    simp only [finXor, finXor_and_right n]
    cases c <;> cases f ⟨0, by omega⟩ <;> cases finXor n (fun i => f ⟨i.val + 1, by omega⟩) <;> rfl

theorem finXor_swap : ∀ (m n : Nat) (f : Fin m → Fin n → Bool),
    finXor m (fun i => finXor n (fun j => f i j)) =
      finXor n (fun j => finXor m (fun i => f i j))
  | 0, n, _ => by simp [finXor, finXor_false]
  | m + 1, n, f => by
    simp only [finXor, finXor_swap m n]
    exact (finXor_xor n _ _).symm

theorem finXor_exists_true : ∀ {n : Nat} {f : Fin n → Bool},
    finXor n f = true → ∃ i : Fin n, f i = true
  | 0, _, h => by simp [finXor] at h
  | n + 1, f, h => by
    simp only [finXor] at h
    cases hf0 : f ⟨0, by omega⟩ with
    | true => exact ⟨⟨0, by omega⟩, hf0⟩
    | false =>
      rw [hf0, Bool.false_xor] at h
      obtain ⟨i, hi⟩ := finXor_exists_true h
      exact ⟨⟨i.val + 1, by omega⟩, hi⟩

/-- Skipping index `p` inside `Fin (n + 1)`. -/
def finSkip {n : Nat} (p : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem finXor_split : ∀ {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Bool),
    finXor (n + 1) f = xor (f p) (finXor n (fun i => f (finSkip p i)))
  | 0, p, f => by
    have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hp
    simp [finXor]
  | n + 1, p, f => by
    by_cases hp0 : p.val = 0
    · have hp : p = ⟨0, Nat.zero_lt_succ (n + 1)⟩ := Fin.ext hp0
      subst hp
      simp only [finXor]
      congr 1
    · let p' : Fin (n + 1) := ⟨p.val - 1, by omega⟩
      have ih := finXor_split p' (fun j : Fin (n + 1) => f ⟨j.val + 1, by omega⟩)
      have hhead : f p = f ⟨p'.val + 1, by omega⟩ := by
        congr 1; exact Fin.ext (by simp [p']; omega)
      have hskip : ∀ i : Fin n,
          f (finSkip p ⟨i.val + 1, by omega⟩) =
          f ⟨(finSkip p' i).val + 1, by omega⟩ := by
        intro i
        congr 1
        unfold finSkip
        by_cases hlt : i.val < p'.val
        · have : i.val + 1 < p.val := by simp [p'] at hlt; omega
          simp [hlt, this]
        · have : ¬ (i.val + 1 < p.val) := by simp [p'] at hlt; omega
          simp [hlt, this]
      have hskip0 : finSkip p ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        unfold finSkip
        have : 0 < p.val := by omega
        simp [this]
      calc finXor (n + 2) f
          = xor (f ⟨0, by omega⟩) (finXor (n + 1) (fun j => f ⟨j.val + 1, by omega⟩)) := rfl
        _ = xor (f ⟨0, by omega⟩)
                (xor (f p) (finXor n (fun i => f ⟨(finSkip p' i).val + 1, by omega⟩))) := by
            rw [ih, ← hhead]
        _ = xor (f p)
                (xor (f ⟨0, by omega⟩) (finXor n (fun i => f (finSkip p ⟨i.val + 1, by omega⟩)))) := by
            rw [← finXor_congr hskip]
            cases f ⟨0, by omega⟩ <;> cases f p <;>
              cases finXor n (fun i => f (finSkip p ⟨i.val + 1, by omega⟩)) <;> rfl
        _ = xor (f p) (finXor (n + 1) (fun i => f (finSkip p i))) := by
            simp only [finXor, hskip0]

theorem finXor_pick_eq {n : Nat} (p : Fin (n + 1)) (f : Fin (n + 1) → Bool) :
    finXor (n + 1) (fun i => f i && decide (i = p)) = f p := by
  rw [finXor_split p]
  have hzero : finXor n (fun i => f (finSkip p i) && decide (finSkip p i = p)) = false := by
    rw [← finXor_false n]
    apply finXor_congr
    intro i
    have hne : finSkip p i ≠ p := by
      unfold finSkip
      intro heq
      have hv := congrArg Fin.val heq
      split at hv <;> dsimp only at hv <;> have := i.isLt <;> omega
    simp [hne]
  rw [hzero]
  simp

/-- **Core-Lean `F2` triangular rank lower bound (`f2_factor_triangular_le`):** if an `M × M`
lower-triangular Boolean matrix with `true` diagonal factors over `F2` through dimension `S`,
then `M ≤ S`. -/
theorem f2_factor_triangular_le : ∀ {M S : Nat}
    (P : Fin M → Fin S → Bool) (Q : Fin S → Fin M → Bool),
    (∀ i : Fin M, finXor S (fun s => P i s && Q s i) = true) →
    (∀ i j : Fin M, i.val < j.val → finXor S (fun s => P i s && Q s j) = false) →
    M ≤ S
  | 0, _, _, _, _, _ => Nat.zero_le _
  | _ + 1, 0, _, _, hdiag, _ => by
    have h0 := hdiag ⟨0, by omega⟩
    simp [finXor] at h0
  | M + 1, S + 1, P, Q, hdiag, habove => by
    obtain ⟨sStar, hsTrue⟩ := finXor_exists_true (hdiag ⟨0, by omega⟩)
    rw [Bool.and_eq_true] at hsTrue
    obtain ⟨hP0, _⟩ := hsTrue
    have hQelim : ∀ j : Fin M,
        Q sStar ⟨j.val + 1, by omega⟩ =
          finXor S (fun s => P ⟨0, by omega⟩ (finSkip sStar s) &&
            Q (finSkip sStar s) ⟨j.val + 1, by omega⟩) := by
      intro j
      have h0 := habove ⟨0, Nat.zero_lt_succ M⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.zero_lt_succ j.val)
      rw [finXor_split sStar, hP0, Bool.true_and] at h0
      exact ((xor_eq_false_iff_eq _ _).mp h0).symm
    let P' : Fin M → Fin S → Bool := fun i s =>
      xor (P ⟨i.val + 1, by omega⟩ (finSkip sStar s))
          (P ⟨i.val + 1, by omega⟩ sStar && P ⟨0, by omega⟩ (finSkip sStar s))
    let Q' : Fin S → Fin M → Bool := fun s j => Q (finSkip sStar s) ⟨j.val + 1, by omega⟩
    have hfactor : ∀ i j : Fin M,
        finXor S (fun s => P' i s && Q' s j) =
          finXor (S + 1) (fun s => P ⟨i.val + 1, by omega⟩ s && Q s ⟨j.val + 1, by omega⟩) := by
      intro i j
      rw [finXor_split sStar, hQelim j]
      rw [← finXor_and_left S (P ⟨i.val + 1, by omega⟩ sStar)]
      rw [← finXor_xor]
      apply finXor_congr
      intro s
      simp only [P', Q']
      cases P ⟨i.val + 1, by omega⟩ (finSkip sStar s) <;>
        cases P ⟨i.val + 1, by omega⟩ sStar <;>
        cases P ⟨0, by omega⟩ (finSkip sStar s) <;>
        cases Q (finSkip sStar s) ⟨j.val + 1, by omega⟩ <;> rfl
    exact Nat.succ_le_succ (f2_factor_triangular_le P' Q'
      (fun i => by rw [hfactor]; exact hdiag ⟨i.val + 1, by omega⟩)
      (fun i j hij => by rw [hfactor]; exact habove ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hij)))

/-- **Triangular apex-difference family** at prefix cut `k` and row horizon `2 * N + 1`. -/
structure TriangularApexFamily (M k N : Nat) where
  L : Fin M → List Bool
  R0 : Fin M → List Bool
  R1 : Fin M → List Bool
  lenL : ∀ i, (L i).length = k
  odd0 : ∀ j, (k + (R0 j).length) % 2 = 1
  odd1 : ∀ j, (k + (R1 j).length) % 2 = 1
  bnd0 : ∀ j, k + (R0 j).length ≤ 2 * N + 1
  bnd1 : ∀ j, k + (R1 j).length ≤ 2 * N + 1
  diag : ∀ i, xor (apex (L i ++ R1 i)) (apex (L i ++ R0 i)) = true
  above : ∀ i j : Fin M, i.val < j.val →
    xor (apex (L i ++ R1 j)) (apex (L i ++ R0 j)) = false

/-- Build a lower-triangular family from an upper-triangular one by reversing indices. -/
def TriangularApexFamily.ofUpper {M k N : Nat}
    (L R0 R1 : Fin M → List Bool)
    (lenL : ∀ i, (L i).length = k)
    (odd0 : ∀ j, (k + (R0 j).length) % 2 = 1)
    (odd1 : ∀ j, (k + (R1 j).length) % 2 = 1)
    (bnd0 : ∀ j, k + (R0 j).length ≤ 2 * N + 1)
    (bnd1 : ∀ j, k + (R1 j).length ≤ 2 * N + 1)
    (diag : ∀ i, xor (apex (L i ++ R1 i)) (apex (L i ++ R0 i)) = true)
    (below : ∀ i j : Fin M, j.val < i.val →
      xor (apex (L i ++ R1 j)) (apex (L i ++ R0 j)) = false) :
    TriangularApexFamily M k N where
  L := fun i => L ⟨M - 1 - i.val, by omega⟩
  R0 := fun j => R0 ⟨M - 1 - j.val, by omega⟩
  R1 := fun j => R1 ⟨M - 1 - j.val, by omega⟩
  lenL := fun _ => lenL _
  odd0 := fun _ => odd0 _
  odd1 := fun _ => odd1 _
  bnd0 := fun _ => bnd0 _
  bnd1 := fun _ => bnd1 _
  diag := fun _ => diag _
  above := fun i j hij => below ⟨M - 1 - i.val, by omega⟩ ⟨M - 1 - j.val, by omega⟩ (by dsimp only; have := i.isLt; have := j.isLt; omega)

/-- Build a triangular family from an identity eastern-derivative matrix. -/
def TriangularApexFamily.ofIdentity {M r N : Nat}
    (L S : Fin M → List Bool)
    (lenL : ∀ i, (L i).length = 2 * r)
    (evenS : ∀ j, (S j).length % 2 = 0)
    (bndS : ∀ j, 2 * r + (S j).length ≤ 2 * N)
    (ident : ∀ i j : Fin M, delta (L i ++ S j) = decide (i = j)) :
    TriangularApexFamily M (2 * r) N where
  L := L
  R0 := fun j => S j ++ [false]
  R1 := fun j => S j ++ [true]
  lenL := lenL
  odd0 := fun j => by simp; have := evenS j; omega
  odd1 := fun j => by simp; have := evenS j; omega
  bnd0 := fun j => by simp; have := bndS j; omega
  bnd1 := fun j => by simp; have := bndS j; omega
  diag := fun i => by
    have h := ident i i
    unfold delta at h
    rw [Bool.xor_comm]
    simpa [List.append_assoc] using h
  above := fun i j hij => by
    have hne : i ≠ j := fun heq => by have := congrArg Fin.val heq; omega
    have h := ident i j
    unfold delta at h
    rw [Bool.xor_comm]
    simpa [List.append_assoc, hne] using h

/-! ## 3. Machine Models: DFA, NFA, UFA, Parity-NFA, Communication Trees, and 2DFA -/

/-- A 1-way left-to-right deterministic finite automaton with `S` states. -/
structure DFA (S : Nat) where
  start : Fin S
  step : Fin S → Bool → Fin S
  accept : Fin S → Bool

def DFA.run {S : Nat} (A : DFA S) : Fin S → List Bool → Fin S
  | q, [] => q
  | q, b :: bs => A.run (A.step q b) bs

def DFA.eval {S : Nat} (A : DFA S) (w : List Bool) : Bool :=
  A.accept (A.run A.start w)

def DFA.CorrectUpTo {S : Nat} (A : DFA S) (N : Nat) : Prop :=
  ∀ w : List Bool, w.length % 2 = 1 → w.length ≤ 2 * N + 1 → A.eval w = apex w

theorem DFA.run_append {S : Nat} (A : DFA S) : ∀ (q : Fin S) (u v : List Bool),
    A.run q (u ++ v) = A.run (A.run q u) v
  | _, [], _ => rfl
  | q, b :: bs, v => A.run_append (A.step q b) bs v

/-- **DFA lower bound from any triangular family (`dfa_states_ge_of_triangular`).** -/
theorem dfa_states_ge_of_triangular {M k N S : Nat}
    (F : TriangularApexFamily M k N) (A : DFA S) (hA : A.CorrectUpTo N) : M ≤ S := by
  let f : Fin M → Fin S := fun i => A.run A.start (F.L i)
  apply fin_le_of_inj f
  intro i j hij
  have hcontra : ∀ a b : Fin M, a.val < b.val → f a = f b → False := by
    intro a b hab heq
    have h0a := hA (F.L a ++ F.R0 b) (by rw [List.length_append, F.lenL]; exact F.odd0 b)
      (by rw [List.length_append, F.lenL]; exact F.bnd0 b)
    have h1a := hA (F.L a ++ F.R1 b) (by rw [List.length_append, F.lenL]; exact F.odd1 b)
      (by rw [List.length_append, F.lenL]; exact F.bnd1 b)
    have h0b := hA (F.L b ++ F.R0 b) (by rw [List.length_append, F.lenL]; exact F.odd0 b)
      (by rw [List.length_append, F.lenL]; exact F.bnd0 b)
    have h1b := hA (F.L b ++ F.R1 b) (by rw [List.length_append, F.lenL]; exact F.odd1 b)
      (by rw [List.length_append, F.lenL]; exact F.bnd1 b)
    have e0 : apex (F.L a ++ F.R0 b) = apex (F.L b ++ F.R0 b) := by
      rw [← h0a, ← h0b]; simp only [DFA.eval, DFA.run_append]
      exact congrArg (fun q => A.accept (A.run q (F.R0 b))) heq
    have e1 : apex (F.L a ++ F.R1 b) = apex (F.L b ++ F.R1 b) := by
      rw [← h1a, ← h1b]; simp only [DFA.eval, DFA.run_append]
      exact congrArg (fun q => A.accept (A.run q (F.R1 b))) heq
    have hd := F.diag b
    rw [← e1, ← e0, F.above a b hab] at hd
    cases hd
  by_cases hlt : i.val < j.val
  · exact False.elim (hcontra i j hlt hij)
  · by_cases hgt : j.val < i.val
    · exact False.elim (hcontra j i hgt hij.symm)
    · exact Fin.ext (by omega)

/-- A 1-way left-to-right nondeterministic finite automaton with `S` states. -/
structure NFA (S : Nat) where
  init : Fin S → Bool
  step : Fin S → Bool → Fin S → Bool
  accept : Fin S → Bool

/-- Reachability relation for an `NFA`. -/
inductive NFA.Reach {S : Nat} (A : NFA S) : Fin S → List Bool → Fin S → Prop
  | nil (q : Fin S) : A.Reach q [] q
  | cons {q q' q'' : Fin S} {b : Bool} {bs : List Bool}
      (hs : A.step q b q' = true) (hr : A.Reach q' bs q'') : A.Reach q (b :: bs) q''

theorem NFA.reach_append_iff {S : Nat} (A : NFA S) (q q'' : Fin S) :
    ∀ (u v : List Bool), A.Reach q (u ++ v) q'' ↔ ∃ q', A.Reach q u q' ∧ A.Reach q' v q''
  | [], _ => by
    constructor
    · intro h; exact ⟨q, .nil q, h⟩
    · rintro ⟨_, h1, h2⟩; cases h1; exact h2
  | _ :: bs, v => by
    constructor
    · intro h
      cases h with
      | cons hs hr =>
        obtain ⟨qm, h1, h2⟩ := (A.reach_append_iff _ q'' bs v).mp hr
        exact ⟨qm, .cons hs h1, h2⟩
    · rintro ⟨qm, h1, h2⟩
      cases h1 with
      | cons hs hr =>
        exact .cons hs ((A.reach_append_iff _ q'' bs v).mpr ⟨qm, hr, h2⟩)

def NFA.Accepts {S : Nat} (A : NFA S) (w : List Bool) : Prop :=
  ∃ q q', A.init q = true ∧ A.Reach q w q' ∧ A.accept q' = true

def NFA.RecognizesUpTo {S : Nat} (A : NFA S) (target : Bool) (N : Nat) : Prop :=
  ∀ w : List Bool, w.length % 2 = 1 → w.length ≤ 2 * N + 1 → (A.Accepts w ↔ apex w = target)

/-- **NFA × co-NFA cut-splicing lower bound (`nfa_confa_product_ge`):** if `N1` recognizes
`apex = true` and `N0` recognizes `apex = false` on all odd rows of length `≤ 2 * N + 1`, then
any `M`-order triangular family forces `M ≤ S1 * S0`. -/
theorem nfa_confa_product_ge {M k N S1 S0 : Nat}
    (F : TriangularApexFamily M k N)
    (N1 : NFA S1) (hN1 : N1.RecognizesUpTo true N)
    (N0 : NFA S0) (hN0 : N0.RecognizesUpTo false N) : M ≤ S1 * S0 := by
  have hpos : ∀ i : Fin M, ∃ (Rpos Rneg : List Bool),
      ((Rpos = F.R1 i ∧ Rneg = F.R0 i) ∨ (Rpos = F.R0 i ∧ Rneg = F.R1 i)) ∧
      (k + Rpos.length) % 2 = 1 ∧ k + Rpos.length ≤ 2 * N + 1 ∧
      (k + Rneg.length) % 2 = 1 ∧ k + Rneg.length ≤ 2 * N + 1 ∧
      apex (F.L i ++ Rpos) = true ∧ apex (F.L i ++ Rneg) = false := by
    intro i
    have hd := F.diag i
    cases h1 : apex (F.L i ++ F.R1 i) <;> cases h0 : apex (F.L i ++ F.R0 i)
    · rw [h1, h0] at hd; cases hd
    · exact ⟨F.R0 i, F.R1 i, Or.inr ⟨rfl, rfl⟩, F.odd0 i, F.bnd0 i, F.odd1 i, F.bnd1 i, h0, h1⟩
    · exact ⟨F.R1 i, F.R0 i, Or.inl ⟨rfl, rfl⟩, F.odd1 i, F.bnd1 i, F.odd0 i, F.bnd0 i, h1, h0⟩
    · rw [h1, h0] at hd; cases hd
  have hcut : ∀ i : Fin M, ∃ p : Fin (S1 * S0),
      ∃ q1 : Fin S1, ∃ q0 : Fin S0,
        p.val = q1.val * S0 + q0.val ∧
        (∃ s1, N1.init s1 = true ∧ N1.Reach s1 (F.L i) q1) ∧
        (∃ s0, N0.init s0 = true ∧ N0.Reach s0 (F.L i) q0) ∧
        (∃ Rpos Rneg,
          ((Rpos = F.R1 i ∧ Rneg = F.R0 i) ∨ (Rpos = F.R0 i ∧ Rneg = F.R1 i)) ∧
          (∃ t1, N1.Reach q1 Rpos t1 ∧ N1.accept t1 = true) ∧
          (∃ t0, N0.Reach q0 Rneg t0 ∧ N0.accept t0 = true)) := by
    intro i
    obtain ⟨Rpos, Rneg, hpair, ho1, hb1, ho0, hb0, hap1, hap0⟩ := hpos i
    have ha1 := (hN1 (F.L i ++ Rpos) (by rw [List.length_append, F.lenL]; exact ho1)
      (by rw [List.length_append, F.lenL]; exact hb1)).mpr hap1
    have ha0 := (hN0 (F.L i ++ Rneg) (by rw [List.length_append, F.lenL]; exact ho0)
      (by rw [List.length_append, F.lenL]; exact hb0)).mpr hap0
    obtain ⟨s1, t1, hi1, hr1, hac1⟩ := ha1
    obtain ⟨s0, t0, hi0, hr0, hac0⟩ := ha0
    obtain ⟨q1, hr1L, hr1R⟩ := (N1.reach_append_iff s1 t1 (F.L i) Rpos).mp hr1
    obtain ⟨q0, hr0L, hr0R⟩ := (N0.reach_append_iff s0 t0 (F.L i) Rneg).mp hr0
    have hlt : q1.val * S0 + q0.val < S1 * S0 := by
      have : (q1.val + 1) * S0 ≤ S1 * S0 := Nat.mul_le_mul_right S0 (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    exact ⟨⟨q1.val * S0 + q0.val, hlt⟩, q1, q0, rfl,
      ⟨s1, hi1, hr1L⟩, ⟨s0, hi0, hr0L⟩,
      ⟨Rpos, Rneg, hpair, ⟨t1, hr1R, hac1⟩, ⟨t0, hr0R, hac0⟩⟩⟩
  let code : Fin M → Fin (S1 * S0) := fun i => Classical.choose (hcut i)
  apply fin_le_of_inj code
  intro i j hij
  have hsplice : ∀ a b : Fin M, a.val < b.val → code a = code b → False := by
    intro a b hab heq
    obtain ⟨q1a, q0a, hva, ⟨s1a, his1a, hr1La⟩, ⟨s0a, his0a, hr0La⟩, _⟩ :=
      Classical.choose_spec (hcut a)
    obtain ⟨q1b, q0b, hvb, _, _, ⟨Rpos, Rneg, hpair, ⟨t1b, hr1Rb, hac1b⟩, ⟨t0b, hr0Rb, hac0b⟩⟩⟩ :=
      Classical.choose_spec (hcut b)
    have hcodeVal : q1a.val * S0 + q0a.val = q1b.val * S0 + q0b.val := by
      have := congrArg Fin.val heq
      rw [hva, hvb] at this
      exact this
    have hS0pos : 0 < S0 := by omega
    have hq0eq : q0a = q0b := by
      apply Fin.ext
      have hm := congrArg (fun x => x % S0) hcodeVal
      rw [Nat.mul_comm q1a.val S0, Nat.mul_comm q1b.val S0,
          Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt q0a.isLt, Nat.mod_eq_of_lt q0b.isLt] at hm
      exact hm
    have hq1eq : q1a = q1b := by
      apply Fin.ext
      have hsub : q1a.val * S0 = q1b.val * S0 := by
        have := congrArg Fin.val hq0eq; omega
      exact Nat.eq_of_mul_eq_mul_right hS0pos hsub
    subst hq1eq
    subst hq0eq
    have hacc1 : N1.Accepts (F.L a ++ Rpos) :=
      ⟨s1a, t1b, his1a, (N1.reach_append_iff _ _ _ _).mpr ⟨q1a, hr1La, hr1Rb⟩, hac1b⟩
    have hacc0 : N0.Accepts (F.L a ++ Rneg) :=
      ⟨s0a, t0b, his0a, (N0.reach_append_iff _ _ _ _).mpr ⟨q0a, hr0La, hr0Rb⟩, hac0b⟩
    have hne : apex (F.L a ++ Rpos) = true ∧ apex (F.L a ++ Rneg) = false := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨(hN1 _ (by rw [List.length_append, F.lenL]; exact F.odd1 b)
                     (by rw [List.length_append, F.lenL]; exact F.bnd1 b)).mp hacc1,
               (hN0 _ (by rw [List.length_append, F.lenL]; exact F.odd0 b)
                     (by rw [List.length_append, F.lenL]; exact F.bnd0 b)).mp hacc0⟩
      · exact ⟨(hN1 _ (by rw [List.length_append, F.lenL]; exact F.odd0 b)
                     (by rw [List.length_append, F.lenL]; exact F.bnd0 b)).mp hacc1,
               (hN0 _ (by rw [List.length_append, F.lenL]; exact F.odd1 b)
                     (by rw [List.length_append, F.lenL]; exact F.bnd1 b)).mp hacc0⟩
    have hup := F.above a b hab
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hne.1, hne.2] at hup; cases hup
    · rw [hne.2, hne.1] at hup; cases hup
  by_cases hlt : i.val < j.val
  · exact False.elim (hsplice i j hlt hij)
  · by_cases hgt : j.val < i.val
    · exact False.elim (hsplice j i hgt hij.symm)
    · exact Fin.ext (by omega)

/-- Existential quantification over `Fin n`. -/
def finAny : ∀ (n : Nat), (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f ⟨0, by omega⟩ || finAny n (fun i => f ⟨i.val + 1, by omega⟩)

theorem finAny_eq_true_iff : ∀ {n : Nat} {f : Fin n → Bool},
    finAny n f = true ↔ ∃ i : Fin n, f i = true
  | 0, _ => by simp [finAny]
  | n + 1, f => by
    simp only [finAny, Bool.or_eq_true, finAny_eq_true_iff]
    constructor
    · rintro (h0 | ⟨i, hi⟩)
      · exact ⟨⟨0, by omega⟩, h0⟩
      · exact ⟨⟨i.val + 1, by omega⟩, hi⟩
    · rintro ⟨i, hi⟩
      cases iv : i.val with
      | zero => left; have : i = ⟨0, by omega⟩ := Fin.ext iv; rwa [← this]
      | succ k =>
        right
        refine ⟨⟨k, by omega⟩, ?_⟩
        have : i = ⟨k + 1, by omega⟩ := Fin.ext iv
        rwa [← this]

/-- Exact `(S + 1)`-state complement NFA via leftmost permutivity (`apex_flip_head`). -/
def complementNFA {S : Nat} (A : NFA S) : NFA (S + 1) where
  init := fun q => decide (q.val = 0)
  step := fun q b q' =>
    if hq : q.val = 0 then
      if hq' : q'.val = 0 then false
      else finAny S (fun s => A.init s && A.step s (!b) ⟨q'.val - 1, by have := q'.isLt; omega⟩)
    else
      if hq' : q'.val = 0 then false
      else A.step ⟨q.val - 1, by have := q.isLt; omega⟩ b ⟨q'.val - 1, by have := q'.isLt; omega⟩
  accept := fun q =>
    if hq : q.val = 0 then false
    else A.accept ⟨q.val - 1, by have := q.isLt; omega⟩

theorem complementNFA_reach_to_A {S : Nat} (A : NFA S) {u v : Fin (S + 1)} {w : List Bool}
    (hr : (complementNFA A).Reach u w v) :
    ∀ (q q' : Fin S), u.val = q.val + 1 → v.val = q'.val + 1 → A.Reach q w q' := by
  induction hr with
  | nil u =>
    intro q q' hu hv
    have hqq' : q = q' := Fin.ext (by omega)
    subst hqq'
    exact .nil q
  | @cons u um v b bs hs _ ih =>
    intro q q' hu hv
    have hu_ne : u.val ≠ 0 := by omega
    have hum_ne : um.val ≠ 0 := by
      intro hz
      dsimp only [complementNFA] at hs
      rw [dite_eq_right hu_ne, dite_eq_left hz] at hs
      cases hs
    let qm : Fin S := ⟨um.val - 1, by have := um.isLt; omega⟩
    have hs' : A.step q b qm = true := by
      dsimp only [complementNFA] at hs
      rw [dite_eq_right hu_ne, dite_eq_right hum_ne] at hs
      have huq : (⟨u.val - 1, by have := u.isLt; omega⟩ : Fin S) = q := Fin.ext (by dsimp only; omega)
      rwa [huq] at hs
    exact .cons hs' (ih qm q' (by dsimp only [qm]; omega) hv)

theorem A_reach_to_complementNFA {S : Nat} (A : NFA S) {q q' : Fin S} {w : List Bool}
    (hr : A.Reach q w q') :
    (complementNFA A).Reach ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩ w
      ⟨q'.val + 1, Nat.succ_lt_succ q'.isLt⟩ := by
  induction hr with
  | nil q => exact .nil _
  | @cons q qm q' b bs hs _ ih =>
    refine .cons (q' := ⟨qm.val + 1, Nat.succ_lt_succ qm.isLt⟩) ?_ ih
    dsimp only [complementNFA]
    rw [dite_eq_right (Nat.succ_ne_zero q.val), dite_eq_right (Nat.succ_ne_zero qm.val)]
    exact hs

/-- **First-bit self-duality (`nfa_complement_of_flip_head`):** from any `S`-state NFA recognizing
`apex = true` on odd rows of length `≤ 2 * N + 1`, `complementNFA` recognizes `apex = false` on
the exact same domain using `S + 1` states. -/
theorem nfa_complement_of_flip_head {S N : Nat} (A : NFA S) (hA : A.RecognizesUpTo true N) :
    (complementNFA A).RecognizesUpTo false N := by
  intro w hodd hbnd
  cases w with
  | nil => simp at hodd
  | cons b bs =>
    have hbse : bs.length % 2 = 0 := by simp at hodd; omega
    have hflip_odd : ((!b) :: bs).length % 2 = 1 := by simp; omega
    have hflip_bnd : ((!b) :: bs).length ≤ 2 * N + 1 := by simpa using hbnd
    have hdual : apex (b :: bs) = false ↔ apex ((!b) :: bs) = true := by
      rw [apex_flip_head b bs hbse]
      cases apex (b :: bs) <;> decide
    rw [hdual, ← hA ((!b) :: bs) hflip_odd hflip_bnd]
    constructor
    · rintro ⟨s0, t0, hi0, hr0, hac0⟩
      have hs0_val : s0.val = 0 := by
        dsimp only [complementNFA] at hi0
        exact of_decide_eq_true hi0
      cases hr0 with
      | cons hstep hrrest =>
        rename_i qm
        have hqm_ne : qm.val ≠ 0 := by
          intro hz
          dsimp only [complementNFA] at hstep
          rw [dite_eq_left hs0_val, dite_eq_left hz] at hstep
          cases hstep
        have ht0_ne : t0.val ≠ 0 := by
          intro hz
          dsimp only [complementNFA] at hac0
          rw [dite_eq_left hz] at hac0
          cases hac0
        let qmS : Fin S := ⟨qm.val - 1, by have := qm.isLt; omega⟩
        let t0S : Fin S := ⟨t0.val - 1, by have := t0.isLt; omega⟩
        have hstep' : finAny S (fun s => A.init s && A.step s (!b) qmS) = true := by
          dsimp only [complementNFA] at hstep
          rwa [dite_eq_left hs0_val, dite_eq_right hqm_ne] at hstep
        obtain ⟨s, hs⟩ := finAny_eq_true_iff.mp hstep'
        rw [Bool.and_eq_true] at hs
        have hrA : A.Reach qmS bs t0S :=
          complementNFA_reach_to_A A hrrest qmS t0S (by dsimp only [qmS]; omega) (by dsimp only [t0S]; omega)
        have hacA : A.accept t0S = true := by
          dsimp only [complementNFA] at hac0
          rwa [dite_eq_right ht0_ne] at hac0
        exact ⟨s, t0S, hs.1, .cons hs.2 hrA, hacA⟩
    · rintro ⟨s, t, his, hr, hac⟩
      cases hr with
      | cons hstep hrrest =>
        rename_i qm
        refine ⟨⟨0, Nat.zero_lt_succ S⟩, ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩,
          by dsimp only [complementNFA]; rfl, ?_,
          by dsimp only [complementNFA]; rw [dite_eq_right (Nat.succ_ne_zero t.val)]; exact hac⟩
        refine .cons (q' := ⟨qm.val + 1, Nat.succ_lt_succ qm.isLt⟩) ?_
          (A_reach_to_complementNFA A hrrest)
        dsimp only [complementNFA]
        rw [dite_eq_left rfl, dite_eq_right (Nat.succ_ne_zero qm.val)]
        exact finAny_eq_true_iff.mpr ⟨s, by simp [his, hstep]⟩

/-- **General NFA quadratic lower bound (`nfa_states_sq_ge`):** every `S`-state NFA recognizing
`apex` on odd rows of length `≤ 2 * N + 1` satisfies `M ≤ S * (S + 1)`. -/
theorem nfa_states_sq_ge {M k N S : Nat}
    (F : TriangularApexFamily M k N) (A : NFA S) (hA : A.RecognizesUpTo true N) :
    M ≤ S * (S + 1) :=
  nfa_confa_product_ge F A hA (complementNFA A) (nfa_complement_of_flip_head A hA)

/-- A 1-way left-to-right parity NFA (`XorNFA`) with `S` states over `F2`. -/
structure XorNFA (S : Nat) where
  init : Fin S → Bool
  step : Fin S → Bool → Fin S → Bool
  accept : Fin S → Bool

def XorNFA.vecStep {S : Nat} (A : XorNFA S) (v : Fin S → Bool) (b : Bool) : Fin S → Bool :=
  fun q' => finXor S (fun q => v q && A.step q b q')

def XorNFA.vecRun {S : Nat} (A : XorNFA S) : (Fin S → Bool) → List Bool → (Fin S → Bool)
  | v, [] => v
  | v, b :: bs => A.vecRun (A.vecStep v b) bs

def XorNFA.eval {S : Nat} (A : XorNFA S) (w : List Bool) : Bool :=
  finXor S (fun q => A.vecRun A.init w q && A.accept q)

def XorNFA.CorrectUpTo {S : Nat} (A : XorNFA S) (N : Nat) : Prop :=
  ∀ w : List Bool, w.length % 2 = 1 → w.length ≤ 2 * N + 1 → A.eval w = apex w

theorem XorNFA.vecRun_append {S : Nat} (A : XorNFA S) :
    ∀ (v : Fin S → Bool) (u r : List Bool), A.vecRun v (u ++ r) = A.vecRun (A.vecRun v u) r
  | _, [], _ => rfl
  | v, b :: bs, r => A.vecRun_append (A.vecStep v b) bs r

def XorNFA.suffixVec {S : Nat} (A : XorNFA S) : List Bool → Fin S → Bool
  | [], q => A.accept q
  | b :: bs, q => finXor S (fun q' => A.step q b q' && A.suffixVec bs q')

theorem XorNFA.dot_vecRun_eq_suffixVec {S : Nat} (A : XorNFA S) :
    ∀ (r : List Bool) (v : Fin S → Bool),
      finXor S (fun q => A.vecRun v r q && A.accept q) =
        finXor S (fun q => v q && A.suffixVec r q)
  | [], _ => rfl
  | b :: bs, v => by
    simp only [XorNFA.vecRun, XorNFA.suffixVec]
    rw [A.dot_vecRun_eq_suffixVec bs (A.vecStep v b)]
    simp only [XorNFA.vecStep]
    calc finXor S (fun q' => finXor S (fun q => v q && A.step q b q') && A.suffixVec bs q')
        = finXor S (fun q' => finXor S (fun q => v q && A.step q b q' && A.suffixVec bs q')) := by
          apply finXor_congr; intro q'; exact (finXor_and_right S _ _).symm
      _ = finXor S (fun q => finXor S (fun q' => v q && (A.step q b q' && A.suffixVec bs q'))) := by
          rw [finXor_swap]
          apply finXor_congr; intro q; apply finXor_congr; intro q'; exact Bool.and_assoc _ _ _
      _ = finXor S (fun q => v q && finXor S (fun q' => A.step q b q' && A.suffixVec bs q')) := by
          apply finXor_congr; intro q; exact finXor_and_left S _ _

/-- **Parity-NFA lower bound (`xor_nfa_states_ge`):** any `S`-state `XorNFA` computing `apex`
on odd rows of length `≤ 2 * N + 1` satisfies `M ≤ S`. -/
theorem xor_nfa_states_ge {M k N S : Nat}
    (F : TriangularApexFamily M k N) (A : XorNFA S) (hA : A.CorrectUpTo N) : M ≤ S := by
  let P : Fin M → Fin S → Bool := fun i s => A.vecRun A.init (F.L i) s
  let Q : Fin S → Fin M → Bool := fun s j => xor (A.suffixVec (F.R1 j) s) (A.suffixVec (F.R0 j) s)
  have hprod : ∀ i j : Fin M,
      finXor S (fun s => P i s && Q s j) =
        xor (apex (F.L i ++ F.R1 j)) (apex (F.L i ++ F.R0 j)) := by
    intro i j
    have h1 := hA (F.L i ++ F.R1 j) (by rw [List.length_append, F.lenL]; exact F.odd1 j)
      (by rw [List.length_append, F.lenL]; exact F.bnd1 j)
    have h0 := hA (F.L i ++ F.R0 j) (by rw [List.length_append, F.lenL]; exact F.odd0 j)
      (by rw [List.length_append, F.lenL]; exact F.bnd0 j)
    rw [← h1, ← h0]
    simp only [XorNFA.eval, XorNFA.vecRun_append, A.dot_vecRun_eq_suffixVec]
    rw [← finXor_xor]
    apply finXor_congr
    intro s
    simp only [P, Q]
    cases A.vecRun A.init (F.L i) s <;> cases A.suffixVec (F.R1 j) s <;>
      cases A.suffixVec (F.R0 j) s <;> rfl
  exact f2_factor_triangular_le P Q
    (fun i => by rw [hprod]; exact F.diag i)
    (fun i j hij => by rw [hprod]; exact F.above i j hij)

/-- Number of accepting runs of an `NFA` starting from state `q` on word `w`. -/
def NFA.acceptCountFrom {S : Nat} (A : NFA S) (q : Fin S) : List Bool → Nat
  | [] => if A.accept q then 1 else 0
  | b :: bs => (List.finRange S).foldl (fun acc q' =>
      if A.step q b q' then acc + A.acceptCountFrom q' bs else acc) 0

/-- Total number of accepting runs of an `NFA` on word `w`. -/
def NFA.acceptCount {S : Nat} (A : NFA S) (w : List Bool) : Nat :=
  (List.finRange S).foldl (fun acc q =>
    if A.init q then acc + A.acceptCountFrom q w else acc) 0

/-- Unambiguous NFA (UFA): an `NFA` with at most one accepting run on every odd row `≤ 2 * N + 1`. -/
structure UFA (S N : Nat) extends NFA S where
  unambig : ∀ w : List Bool, w.length % 2 = 1 → w.length ≤ 2 * N + 1 →
    toNFA.acceptCount w ≤ 1

def finSum : ∀ (n : Nat), (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, by omega⟩ + finSum n (fun i => f ⟨i.val + 1, by omega⟩)

theorem odd_finSum_eq_finXor : ∀ (n : Nat) (f : Fin n → Nat),
    decide (finSum n f % 2 = 1) = finXor n (fun i => decide (f i % 2 = 1))
  | 0, _ => rfl
  | n + 1, f => by
    simp only [finSum, finXor, ← odd_finSum_eq_finXor n]
    let a := f ⟨0, Nat.zero_lt_succ n⟩
    let b := finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    change decide ((a + b) % 2 = 1) = xor (decide (a % 2 = 1)) (decide (b % 2 = 1))
    rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 = 1 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 = 1 := by omega
      simp [ha, hb, hab]
    · have hab : (a + b) % 2 = 0 := by omega
      simp [ha, hb, hab]

theorem foldl_add_eq_sum {α : Type} (l : List α) (g : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a _ ih =>
    simp only [List.foldl_cons]
    rw [ih (init + g a), ih (0 + g a)]
    omega

theorem foldl_finRange_eq_finSum : ∀ (n : Nat) (g : Fin n → Nat),
    (List.finRange n).foldl (fun acc x => acc + g x) 0 = finSum n g
  | 0, _ => rfl
  | n + 1, g => by
    simp only [List.finRange_succ, List.foldl_cons, Nat.zero_add, finSum]
    rw [foldl_add_eq_sum]
    congr 1
    rw [List.foldl_map]
    exact foldl_finRange_eq_finSum n (fun i => g i.succ)

theorem foldl_ite_eq_finSum (n : Nat) (p : Fin n → Bool) (g : Fin n → Nat) :
    (List.finRange n).foldl (fun acc x => if p x then acc + g x else acc) 0 =
      finSum n (fun x => if p x then g x else 0) := by
  have heq : (fun (acc : Nat) (x : Fin n) => if p x then acc + g x else acc) =
             (fun (acc : Nat) (x : Fin n) => acc + (if p x then g x else 0)) := by
    funext acc x; cases p x <;> simp
  rw [heq]
  exact foldl_finRange_eq_finSum n _

theorem NFA.suffixVec_eq_odd_count {S : Nat} (A : NFA S) :
    ∀ (w : List Bool) (q : Fin S),
      XorNFA.suffixVec ⟨A.init, A.step, A.accept⟩ w q =
        decide (A.acceptCountFrom q w % 2 = 1)
  | [], q => by cases ha : A.accept q <;> simp [XorNFA.suffixVec, NFA.acceptCountFrom, ha]
  | b :: bs, q => by
    simp only [XorNFA.suffixVec, NFA.acceptCountFrom, foldl_ite_eq_finSum, odd_finSum_eq_finXor]
    apply finXor_congr
    intro q'
    rw [A.suffixVec_eq_odd_count bs q']
    cases A.step q b q' <;> simp

theorem NFA.acceptCount_pos_iff_accepts {S : Nat} (A : NFA S) (w : List Bool) :
    0 < A.acceptCount w ↔ A.Accepts w := by
  have hfin : ∀ (n : Nat) (f : Fin n → Nat), 0 < finSum n f ↔ ∃ i : Fin n, 0 < f i := by
    intro n f
    induction n with
    | zero => simp [finSum]
    | succ n ih =>
      simp only [finSum]
      constructor
      · intro h
        let a := f ⟨0, Nat.zero_lt_succ n⟩
        let b := finSum n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        change 0 < a + b at h
        by_cases h0 : 0 < a
        · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
        · have hb : 0 < b := by omega
          obtain ⟨i, hi⟩ := (ih _).mp hb
          exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩
      · rintro ⟨i, hi⟩
        cases iv : i.val with
        | zero =>
          have : i = ⟨0, by omega⟩ := Fin.ext iv
          rw [this] at hi; omega
        | succ k =>
          have : 0 < finSum n (fun j => f ⟨j.val + 1, by omega⟩) :=
            (ih _).mpr ⟨⟨k, by omega⟩, by have heq : i = ⟨k + 1, by omega⟩ := Fin.ext iv; rwa [← heq]⟩
          omega
  have hfrom : ∀ (u : List Bool) (q : Fin S), 0 < A.acceptCountFrom q u ↔ ∃ t, A.Reach q u t ∧ A.accept t = true := by
    intro u
    induction u with
    | nil =>
      intro q
      simp only [NFA.acceptCountFrom]
      constructor
      · intro h; cases ha : A.accept q
        · rw [ha] at h; simp at h
        · exact ⟨q, .nil q, ha⟩
      · rintro ⟨t, hr, ha⟩; cases hr; simp [ha]
    | cons b bs ih =>
      intro q
      simp only [NFA.acceptCountFrom, foldl_ite_eq_finSum, hfin]
      constructor
      · rintro ⟨q', hq'⟩
        cases hs : A.step q b q'
        · rw [hs] at hq'; simp at hq'
        · rw [hs] at hq'; simp at hq'
          obtain ⟨t, hr, ha⟩ := (ih q').mp hq'
          exact ⟨t, .cons hs hr, ha⟩
      · rintro ⟨t, hr, ha⟩
        cases hr with
        | cons hs hr' =>
          rename_i q'
          exact ⟨q', by simp [hs]; exact (ih q').mpr ⟨t, hr', ha⟩⟩
  simp only [NFA.acceptCount, foldl_ite_eq_finSum, hfin, NFA.Accepts]
  constructor
  · rintro ⟨q, hq⟩
    cases hi : A.init q
    · rw [hi] at hq; simp at hq
    · rw [hi] at hq; simp at hq
      obtain ⟨t, hr, ha⟩ := (hfrom w q).mp hq
      exact ⟨q, t, hi, hr, ha⟩
  · rintro ⟨q, t, hi, hr, ha⟩
    exact ⟨q, by simp [hi]; exact (hfrom w q).mpr ⟨t, hr, ha⟩⟩

/-- **UFA and parity-NFA lower bound (`ufa_and_xor_nfa_states_ge`):** both `UFA` and `XorNFA`
computing `apex` on odd rows of length `≤ 2 * N + 1` require at least `M` states. -/
theorem ufa_and_xor_nfa_states_ge {M k N : Nat} (F : TriangularApexFamily M k N) :
    (∀ S (A : XorNFA S), A.CorrectUpTo N → M ≤ S) ∧
    (∀ S (U : UFA S N), U.toNFA.RecognizesUpTo true N → M ≤ S) := by
  refine ⟨fun S A hA => xor_nfa_states_ge F A hA, fun S U hU => ?_⟩
  let X : XorNFA S := ⟨U.init, U.step, U.accept⟩
  apply xor_nfa_states_ge F X
  intro w hodd hbnd
  have heval : X.eval w = decide (U.toNFA.acceptCount w % 2 = 1) := by
    unfold XorNFA.eval
    rw [X.dot_vecRun_eq_suffixVec w X.init]
    simp only [NFA.acceptCount, foldl_ite_eq_finSum, odd_finSum_eq_finXor]
    apply finXor_congr
    intro q
    rw [U.toNFA.suffixVec_eq_odd_count w q]
    simp only [X]
    cases U.init q <;> simp
  rw [heval]
  have hle1 := U.unambig w hodd hbnd
  have hpos := U.toNFA.acceptCount_pos_iff_accepts w
  rw [hU w hodd hbnd] at hpos
  cases hap : apex w
  · rw [hap] at hpos
    simp at hpos
    have hc0 : U.toNFA.acceptCount w = 0 := by omega
    simp [hc0]
  · rw [hap] at hpos
    simp at hpos
    have hc1 : U.toNFA.acceptCount w = 1 := by omega
    simp [hc1]

/-- A deterministic two-way communication protocol tree between Alice (`α`) and Bob (`β`). -/
inductive CommTree (α β : Type)
  | leaf (ans : Bool)
  | askLeft (f : α → Bool) (t0 t1 : CommTree α β)
  | askRight (g : β → Bool) (t0 t1 : CommTree α β)

def CommTree.eval {α β : Type} : CommTree α β → α → β → Bool
  | .leaf b, _, _ => b
  | .askLeft f t0 t1, a, b => if f a then t1.eval a b else t0.eval a b
  | .askRight g t0 t1, a, b => if g b then t1.eval a b else t0.eval a b

def CommTree.leaves {α β : Type} : CommTree α β → Nat
  | .leaf _ => 1
  | .askLeft _ t0 t1 => t0.leaves + t1.leaves
  | .askRight _ t0 t1 => t0.leaves + t1.leaves

def CommTree.depth {α β : Type} : CommTree α β → Nat
  | .leaf _ => 0
  | .askLeft _ t0 t1 => 1 + max t0.depth t1.depth
  | .askRight _ t0 t1 => 1 + max t0.depth t1.depth

theorem CommTree.leaves_le_two_pow_depth {α β : Type} : ∀ (T : CommTree α β),
    T.leaves ≤ 2 ^ T.depth
  | .leaf _ => by simp [CommTree.leaves, CommTree.depth]
  | .askLeft _ t0 t1 => by
    simp only [CommTree.leaves, CommTree.depth, Nat.pow_add, Nat.pow_one]
    have h0 : t0.leaves ≤ 2 ^ max t0.depth t1.depth :=
      Nat.le_trans t0.leaves_le_two_pow_depth (Nat.pow_le_pow_right (by decide) (Nat.le_max_left t0.depth t1.depth))
    have h1 : t1.leaves ≤ 2 ^ max t0.depth t1.depth :=
      Nat.le_trans t1.leaves_le_two_pow_depth (Nat.pow_le_pow_right (by decide) (Nat.le_max_right t0.depth t1.depth))
    omega
  | .askRight _ t0 t1 => by
    simp only [CommTree.leaves, CommTree.depth, Nat.pow_add, Nat.pow_one]
    have h0 : t0.leaves ≤ 2 ^ max t0.depth t1.depth :=
      Nat.le_trans t0.leaves_le_two_pow_depth (Nat.pow_le_pow_right (by decide) (Nat.le_max_left t0.depth t1.depth))
    have h1 : t1.leaves ≤ 2 ^ max t0.depth t1.depth :=
      Nat.le_trans t1.leaves_le_two_pow_depth (Nat.pow_le_pow_right (by decide) (Nat.le_max_right t0.depth t1.depth))
    omega

theorem finXor_cast {n1 n2 : Nat} (h : n1 = n2) (f : Fin n1 → Bool) :
    finXor n1 f = finXor n2 (fun i => f ⟨i.val, by omega⟩) := by
  subst h; rfl

theorem finXor_add (n m : Nat) (f : Fin (n + m) → Bool) :
    finXor (n + m) f = xor (finXor n (fun i => f ⟨i.val, by omega⟩))
                           (finXor m (fun j => f ⟨n + j.val, by omega⟩)) := by
  induction n with
  | zero =>
    simp only [finXor, Bool.false_xor]
    rw [finXor_cast (Nat.zero_add m) f]
    apply finXor_congr
    intro j
    congr 1; exact Fin.ext (by dsimp only; omega)
  | succ n ih =>
    have heq : n + 1 + m = (n + m) + 1 := by omega
    rw [finXor_cast heq f]
    simp only [finXor]
    rw [ih (fun i => f ⟨i.val + 1, by omega⟩)]
    have hR : finXor m (fun j => f ⟨n + j.val + 1, by omega⟩) =
              finXor m (fun j => f ⟨n + 1 + j.val, by omega⟩) := by
      apply finXor_congr; intro j; congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hR]
    cases f ⟨0, by omega⟩ <;>
      cases finXor n (fun i => f ⟨i.val + 1, by omega⟩) <;>
      cases finXor m (fun j => f ⟨n + 1 + j.val, by omega⟩) <;> rfl

/-- Every communication protocol tree of leaf count `L` factors over `F2` through dimension `L`. -/
theorem commTree_f2_factor {α β : Type} : ∀ (T : CommTree α β),
    ∃ (U : α → Fin T.leaves → Bool) (V : Fin T.leaves → β → Bool),
      ∀ a b, T.eval a b = finXor T.leaves (fun l => U a l && V l b)
  | .leaf ans =>
    ⟨fun _ _ => true, fun _ _ => ans, fun _ _ => by simp [CommTree.eval, CommTree.leaves, finXor]⟩
  | .askLeft f t0 t1 => by
    obtain ⟨U0, V0, h0⟩ := commTree_f2_factor t0
    obtain ⟨U1, V1, h1⟩ := commTree_f2_factor t1
    let U : α → Fin (t0.leaves + t1.leaves) → Bool := fun a l =>
      if h : l.val < t0.leaves then !f a && U0 a ⟨l.val, h⟩
      else f a && U1 a ⟨l.val - t0.leaves, by omega⟩
    let V : Fin (t0.leaves + t1.leaves) → β → Bool := fun l b =>
      if h : l.val < t0.leaves then V0 ⟨l.val, h⟩ b
      else V1 ⟨l.val - t0.leaves, by omega⟩ b
    refine ⟨U, V, fun a b => ?_⟩
    simp only [CommTree.eval, CommTree.leaves]
    rw [finXor_add t0.leaves t1.leaves]
    have hL : finXor t0.leaves (fun i => U a ⟨i.val, by omega⟩ && V ⟨i.val, by omega⟩ b) =
        (!f a && t0.eval a b) := by
      rw [h0 a b, ← finXor_and_left]
      apply finXor_congr; intro i
      simp only [U, V, i.isLt, ↓reduceDIte]
      exact Bool.and_assoc _ _ _
    have hR : finXor t1.leaves (fun j => U a ⟨t0.leaves + j.val, by omega⟩ && V ⟨t0.leaves + j.val, by omega⟩ b) =
        (f a && t1.eval a b) := by
      rw [h1 a b, ← finXor_and_left]
      apply finXor_congr; intro j
      have hnl : ¬ (t0.leaves + j.val < t0.leaves) := by omega
      simp only [U, V, hnl, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact Bool.and_assoc _ _ _
    rw [hL, hR]
    cases f a <;> simp
  | .askRight g t0 t1 => by
    obtain ⟨U0, V0, h0⟩ := commTree_f2_factor t0
    obtain ⟨U1, V1, h1⟩ := commTree_f2_factor t1
    let U : α → Fin (t0.leaves + t1.leaves) → Bool := fun a l =>
      if h : l.val < t0.leaves then U0 a ⟨l.val, h⟩
      else U1 a ⟨l.val - t0.leaves, by omega⟩
    let V : Fin (t0.leaves + t1.leaves) → β → Bool := fun l b =>
      if h : l.val < t0.leaves then !g b && V0 ⟨l.val, h⟩ b
      else g b && V1 ⟨l.val - t0.leaves, by omega⟩ b
    refine ⟨U, V, fun a b => ?_⟩
    simp only [CommTree.eval, CommTree.leaves]
    rw [finXor_add t0.leaves t1.leaves]
    have hL : finXor t0.leaves (fun i => U a ⟨i.val, by omega⟩ && V ⟨i.val, by omega⟩ b) =
        (!g b && t0.eval a b) := by
      rw [h0 a b, ← finXor_and_left]
      apply finXor_congr; intro i
      simp only [U, V, i.isLt, ↓reduceDIte]
      cases U0 a i <;> cases g b <;> cases V0 i b <;> rfl
    have hR : finXor t1.leaves (fun j => U a ⟨t0.leaves + j.val, by omega⟩ && V ⟨t0.leaves + j.val, by omega⟩ b) =
        (g b && t1.eval a b) := by
      rw [h1 a b, ← finXor_and_left]
      apply finXor_congr; intro j
      have hnl : ¬ (t0.leaves + j.val < t0.leaves) := by omega
      simp only [U, V, hnl, ↓reduceDIte, Nat.add_sub_cancel_left]
      cases U1 a j <;> cases g b <;> cases V1 j b <;> rfl
    rw [hL, hR]
    cases g b <;> simp

/-- **Two-way deterministic communication lower bound (`comm_tree_leaves_ge`).** -/
theorem comm_tree_leaves_ge {M k N : Nat}
    (F : TriangularApexFamily M k N) (T : CommTree (Fin M) (Fin M × Bool))
    (hT : ∀ i j : Fin M,
      T.eval i (j, false) = apex (F.L i ++ F.R0 j) ∧
      T.eval i (j, true) = apex (F.L i ++ F.R1 j)) :
    M ≤ T.leaves ∧ M ≤ 2 ^ T.depth := by
  obtain ⟨U, V, hUV⟩ := commTree_f2_factor T
  let Q : Fin T.leaves → Fin M → Bool := fun l j => xor (V l (j, true)) (V l (j, false))
  have hprod : ∀ i j : Fin M,
      finXor T.leaves (fun l => U i l && Q l j) =
        xor (apex (F.L i ++ F.R1 j)) (apex (F.L i ++ F.R0 j)) := by
    intro i j
    rw [← (hT i j).2, ← (hT i j).1, hUV, hUV, ← finXor_xor]
    apply finXor_congr; intro l
    simp only [Q]
    cases U i l <;> cases V l (j, true) <;> cases V l (j, false) <;> rfl
  have hM : M ≤ T.leaves := f2_factor_triangular_le U Q
    (fun i => by rw [hprod]; exact F.diag i)
    (fun i j hij => by rw [hprod]; exact F.above i j hij)
  exact ⟨hM, Nat.le_trans hM T.leaves_le_two_pow_depth⟩

/-- A deterministic two-way finite automaton (2DFA) with `S` states and endmarkers (`none`). -/
structure TwoWayDFA (S : Nat) where
  start : Fin S
  δ : Fin S → Option Bool → Bool ⊕ (Fin S × Bool)

/-- Read tape cell `pos` on input `w` padded with endmarkers at `0` and `w.length + 1`. -/
def tapeSym (w : List Bool) (pos : Nat) : Option Bool :=
  if pos = 0 then none
  else if h : pos - 1 < w.length then some w[pos - 1]
  else none

/-- Run a `TwoWayDFA` on `w = L ++ R` tracking crossings across cut `k = L.length`. -/
def TwoWayDFA.runCut {S : Nat} (A : TwoWayDFA S) (k : Nat) (w : List Bool) :
    Nat → Fin S → Nat → Nat → Option Bool
  | 0, _, _, _ => none
  | fuel + 1, q, pos, budget =>
    match A.δ q (tapeSym w pos) with
    | .inl b => some b
    | .inr (q', moveRight) =>
      let nextPos := if moveRight then min (pos + 1) (w.length + 1) else pos - 1
      let crossed := decide ((pos ≤ k ∧ k < nextPos) ∨ (k < pos ∧ nextPos ≤ k))
      if crossed then
        match budget with
        | 0 => none
        | b + 1 => A.runCut k w fuel q' nextPos b
      else
        A.runCut k w fuel q' nextPos budget

/-- Execute locally inside the left half (`0 .. k`) until halting or crossing right into `k + 1`. -/
def TwoWayDFA.localLeft {S : Nat} (A : TwoWayDFA S) (L : List Bool) :
    Nat → Fin S → Nat → Bool ⊕ Fin S
  | 0, _, _ => .inl false
  | fuel + 1, q, pos =>
    let sym : Option Bool :=
      if pos = 0 then none
      else if h : pos - 1 < L.length then some L[pos - 1]
      else none
    match A.δ q sym with
    | .inl b => .inl b
    | .inr (q', moveRight) =>
      if moveRight then
        if pos = L.length then .inr q'
        else A.localLeft L fuel q' (pos + 1)
      else
        A.localLeft L fuel q' (pos - 1)

/-- Execute locally inside the right half (`k + 1 .. k + |R| + 1`) until halting or crossing left into `k`. -/
def TwoWayDFA.localRight {S : Nat} (A : TwoWayDFA S) (R : List Bool) :
    Nat → Fin S → Nat → Bool ⊕ Fin S
  | 0, _, _ => .inl false
  | fuel + 1, q, offset =>
    let sym : Option Bool :=
      if h : offset < R.length then some R[offset] else none
    match A.δ q sym with
    | .inl b => .inl b
    | .inr (q', moveRight) =>
      if moveRight then
        A.localRight R fuel q' (min (offset + 1) R.length)
      else
        if offset = 0 then .inr q'
        else A.localRight R fuel q' (offset - 1)

theorem tapeSym_append_left (L R : List Bool) (pos : Nat) (hpos : pos ≤ L.length) :
    tapeSym (L ++ R) pos =
      if pos = 0 then none
      else if h : pos - 1 < L.length then some L[pos - 1]
      else none := by
  unfold tapeSym
  by_cases h0 : pos = 0
  · simp [h0]
  · have hlt : pos - 1 < L.length := by omega
    have hlt2 : pos - 1 < (L ++ R).length := by simp; omega
    simp only [h0, ↓reduceIte, hlt, hlt2, ↓reduceDIte]
    exact congrArg some (List.getElem_append_left hlt)

theorem tapeSym_append_right (L R : List Bool) (offset : Nat) :
    tapeSym (L ++ R) (L.length + 1 + offset) =
      if h : offset < R.length then some R[offset] else none := by
  unfold tapeSym
  have hne : L.length + 1 + offset ≠ 0 := by omega
  have hge : L.length ≤ L.length + 1 + offset - 1 := by omega
  simp only [hne, ↓reduceIte]
  by_cases hlt : offset < R.length
  · have hlt2 : L.length + 1 + offset - 1 < (L ++ R).length := by simp; omega
    simp only [hlt, hlt2, ↓reduceDIte]
    rw [List.getElem_append_right hge]
    congr 2; omega
  · have hnlt : ¬ (L.length + 1 + offset - 1 < (L ++ R).length) := by simp; omega
    simp only [hlt, hnlt, ↓reduceDIte]

theorem runCut_localLeft {S : Nat} (A : TwoWayDFA S) (L R : List Bool) :
    ∀ (fuel : Nat) (q : Fin S) (pos budget : Nat), pos ≤ L.length →
      ∀ (b : Bool),
      A.runCut L.length (L ++ R) fuel q pos budget = some b →
      match A.localLeft L fuel q pos with
      | .inl b' => b' = b
      | .inr q' => ∃ (fuel' : Nat) (b0 : Nat),
          budget = b0 + 1 ∧ fuel' ≤ fuel ∧
          A.runCut L.length (L ++ R) fuel' q' (L.length + 1) b0 = some b
  | 0, _, _, _, _, _, h => by simp [TwoWayDFA.runCut] at h
  | fuel + 1, q, pos, budget, hpos, b, hrun => by
    simp only [TwoWayDFA.runCut, TwoWayDFA.localLeft, ← tapeSym_append_left L R pos hpos] at hrun ⊢
    cases hδ : A.δ q (tapeSym (L ++ R) pos) with
    | inl ans =>
      rw [hδ] at hrun; simp at hrun; exact hrun
    | inr pair =>
      obtain ⟨q', mr⟩ := pair
      rw [hδ] at hrun; dsimp only at hrun ⊢
      cases mr with
      | true =>
        simp only [↓reduceIte] at hrun ⊢
        have hmin : min (pos + 1) ((L ++ R).length + 1) = pos + 1 := by simp; omega
        rw [hmin] at hrun
        by_cases heq : pos = L.length
        · simp only [heq, ↓reduceIte] at hrun ⊢
          have hcross : decide ((L.length ≤ L.length ∧ L.length < L.length + 1) ∨
              (L.length < L.length ∧ L.length + 1 ≤ L.length)) = true := by simp
          rw [hcross] at hrun
          cases budget with
          | zero => simp at hrun
          | succ b0 => exact ⟨fuel, b0, rfl, Nat.le_succ _, hrun⟩
        · simp only [heq, ↓reduceIte] at hrun ⊢
          have hncross : decide ((pos ≤ L.length ∧ L.length < pos + 1) ∨
              (L.length < pos ∧ pos + 1 ≤ L.length)) = false := by simp; omega
          rw [hncross] at hrun
          have hstep := runCut_localLeft A L R fuel q' (pos + 1) budget (by omega) b hrun
          cases hl : A.localLeft L fuel q' (pos + 1) with
          | inl ans => rw [hl] at hstep; exact hstep
          | inr q'' =>
            rw [hl] at hstep
            obtain ⟨f', b0', hb', hf', hr'⟩ := hstep
            exact ⟨f', b0', hb', by omega, hr'⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        have hncross : decide ((pos ≤ L.length ∧ L.length < pos - 1) ∨
            (L.length < pos ∧ pos - 1 ≤ L.length)) = false := by simp; omega
        rw [hncross] at hrun
        have hstep := runCut_localLeft A L R fuel q' (pos - 1) budget (by omega) b hrun
        cases hl : A.localLeft L fuel q' (pos - 1) with
        | inl ans => rw [hl] at hstep; exact hstep
        | inr q'' =>
          rw [hl] at hstep
          obtain ⟨f', b0', hb', hf', hr'⟩ := hstep
          exact ⟨f', b0', hb', by omega, hr'⟩

theorem runCut_localRight {S : Nat} (A : TwoWayDFA S) (L R : List Bool) :
    ∀ (fuel : Nat) (q : Fin S) (offset budget : Nat), offset ≤ R.length →
      ∀ (b : Bool),
      A.runCut L.length (L ++ R) fuel q (L.length + 1 + offset) budget = some b →
      match A.localRight R fuel q offset with
      | .inl b' => b' = b
      | .inr q' => ∃ (fuel' : Nat) (b0 : Nat),
          budget = b0 + 1 ∧ fuel' ≤ fuel ∧
          A.runCut L.length (L ++ R) fuel' q' L.length b0 = some b
  | 0, _, _, _, _, _, h => by simp [TwoWayDFA.runCut] at h
  | fuel + 1, q, offset, budget, hoff, b, hrun => by
    simp only [TwoWayDFA.runCut, TwoWayDFA.localRight, ← tapeSym_append_right L R offset] at hrun ⊢
    cases hδ : A.δ q (tapeSym (L ++ R) (L.length + 1 + offset)) with
    | inl ans =>
      rw [hδ] at hrun; simp at hrun; exact hrun
    | inr pair =>
      obtain ⟨q', mr⟩ := pair
      rw [hδ] at hrun; dsimp only at hrun ⊢
      cases mr with
      | true =>
        simp only [↓reduceIte] at hrun ⊢
        have hmin : min (L.length + 1 + offset + 1) ((L ++ R).length + 1) =
            L.length + 1 + min (offset + 1) R.length := by simp; omega
        rw [hmin] at hrun
        have hncross : decide ((L.length + 1 + offset ≤ L.length ∧ L.length < L.length + 1 + min (offset + 1) R.length) ∨
            (L.length < L.length + 1 + offset ∧ L.length + 1 + min (offset + 1) R.length ≤ L.length)) = false := by
          simp; omega
        rw [hncross] at hrun
        have hstep := runCut_localRight A L R fuel q' (min (offset + 1) R.length) budget (by omega) b hrun
        cases hr : A.localRight R fuel q' (min (offset + 1) R.length) with
        | inl ans => rw [hr] at hstep; exact hstep
        | inr q'' =>
          rw [hr] at hstep
          obtain ⟨f', b0', hb', hf', hr'⟩ := hstep
          exact ⟨f', b0', hb', by omega, hr'⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        by_cases h0 : offset = 0
        · simp only [h0, ↓reduceIte, Nat.add_zero] at hrun ⊢
          have hsub : L.length + 1 - 1 = L.length := by omega
          rw [hsub] at hrun
          have hcross : decide ((L.length + 1 ≤ L.length ∧ L.length < L.length) ∨
              (L.length < L.length + 1 ∧ L.length ≤ L.length)) = true := by simp
          rw [hcross] at hrun
          cases budget with
          | zero => simp at hrun
          | succ b0 => exact ⟨fuel, b0, rfl, Nat.le_succ _, hrun⟩
        · simp only [h0, ↓reduceIte] at hrun ⊢
          have hsub : L.length + 1 + offset - 1 = L.length + 1 + (offset - 1) := by omega
          rw [hsub] at hrun
          have hncross : decide ((L.length + 1 + offset ≤ L.length ∧ L.length < L.length + 1 + (offset - 1)) ∨
              (L.length < L.length + 1 + offset ∧ L.length + 1 + (offset - 1) ≤ L.length)) = false := by
            simp; omega
          rw [hncross] at hrun
          have hstep := runCut_localRight A L R fuel q' (offset - 1) budget (by omega) b hrun
          cases hr : A.localRight R fuel q' (offset - 1) with
          | inl ans => rw [hr] at hstep; exact hstep
          | inr q'' =>
            rw [hr] at hstep
            obtain ⟨f', b0', hb', hf', hr'⟩ := hstep
            exact ⟨f', b0', hb', by omega, hr'⟩

def branchLeft {α β : Type} : ∀ (S : Nat), (α → Option (Fin S)) →
    (α → Bool) → (Fin S → CommTree α β) → CommTree α β
  | 0, _, haltAns, _ => .askLeft haltAns (.leaf false) (.leaf true)
  | S + 1, crossQ, haltAns, sub =>
    .askLeft (fun a => crossQ a == some ⟨0, Nat.zero_lt_succ S⟩)
      (branchLeft S
        (fun a => match crossQ a with
          | none => none
          | some q => if h0 : q.val = 0 then none else some ⟨q.val - 1, by have := q.isLt; omega⟩)
        haltAns
        (fun q => sub ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩))
      (sub ⟨0, Nat.zero_lt_succ S⟩)

theorem eval_branchLeft {α β : Type} : ∀ (S : Nat) (crossQ : α → Option (Fin S))
    (haltAns : α → Bool) (sub : Fin S → CommTree α β) (a : α) (b : β),
    (branchLeft S crossQ haltAns sub).eval a b =
      match crossQ a with
      | none => haltAns a
      | some q => (sub q).eval a b
  | 0, crossQ, haltAns, _, a, _ => by
    cases h : crossQ a with
    | none => simp [branchLeft, CommTree.eval]
    | some q => exact Fin.elim0 q
  | S + 1, crossQ, haltAns, sub, a, b => by
    simp only [branchLeft, CommTree.eval]
    cases h : crossQ a with
    | none =>
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
      simpa [h] using eval_branchLeft S
        (fun a => match crossQ a with
          | none => none
          | some q => if h0 : q.val = 0 then none else some ⟨q.val - 1, by have := q.isLt; omega⟩)
        haltAns (fun q => sub ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩) a b
    | some q =>
      by_cases h0 : q.val = 0
      · have hq0 : q = ⟨0, Nat.zero_lt_succ S⟩ := Fin.ext h0
        subst hq0
        simp
      · have hne : (some q == some (⟨0, Nat.zero_lt_succ S⟩ : Fin (S + 1))) = false := by
          simp [Fin.ext_iff, h0]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have ih := eval_branchLeft S
          (fun a => match crossQ a with
            | none => none
            | some q => if h0 : q.val = 0 then none else some ⟨q.val - 1, by have := q.isLt; omega⟩)
          haltAns (fun q => sub ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩) a b
        rw [ih]
        have hqeq : (⟨q.val - 1 + 1, by have := q.isLt; omega⟩ : Fin (S + 1)) = q := Fin.ext (by dsimp only; omega)
        simp [h, h0, hqeq]

theorem leaves_branchLeft {α β : Type} : ∀ (S : Nat) (crossQ : α → Option (Fin S))
    (haltAns : α → Bool) (sub : Fin S → CommTree α β) (K : Nat),
    (∀ q, (sub q).leaves ≤ K) →
    (branchLeft S crossQ haltAns sub).leaves ≤ S * K + 2
  | 0, _, _, _, _, _ => by simp [branchLeft, CommTree.leaves]
  | S + 1, crossQ, haltAns, sub, K, hK => by
    simp only [branchLeft, CommTree.leaves]
    have ih := leaves_branchLeft S
      (fun a => match crossQ a with
        | none => none
        | some q => if h0 : q.val = 0 then none else some ⟨q.val - 1, by have := q.isLt; omega⟩)
      haltAns (fun q => sub ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩) K (fun _ => hK _)
    have h0 := hK ⟨0, Nat.zero_lt_succ S⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

def branchRight {α β : Type} : ∀ (S : Nat), (β → Option (Fin S)) →
    (β → Bool) → (Fin S → CommTree α β) → CommTree α β
  | 0, _, haltAns, _ => .askRight haltAns (.leaf false) (.leaf true)
  | S + 1, crossQ, haltAns, sub =>
    .askRight (fun b => crossQ b == some ⟨0, Nat.zero_lt_succ S⟩)
      (branchRight S
        (fun b => match crossQ b with
          | none => none
          | some q => if h0 : q.val = 0 then none else some ⟨q.val - 1, by have := q.isLt; omega⟩)
        haltAns
        (fun q => sub ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩))
      (sub ⟨0, Nat.zero_lt_succ S⟩)

theorem eval_branchRight {α β : Type} : ∀ (S : Nat) (crossQ : β → Option (Fin S))
    (haltAns : β → Bool) (sub : Fin S → CommTree α β) (a : α) (b : β),
    (branchRight S crossQ haltAns sub).eval a b =
      match crossQ b with
      | none => haltAns b
      | some q => (sub q).eval a b
  | 0, crossQ, haltAns, _, _, b => by
    cases h : crossQ b with
    | none => simp [branchRight, CommTree.eval]
    | some q => exact Fin.elim0 q
  | S + 1, crossQ, haltAns, sub, a, b => by
    simp only [branchRight, CommTree.eval]
    cases h : crossQ b with
    | none =>
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
      simpa [h] using eval_branchRight S
        (fun b => match crossQ b with
          | none => none
          | some q => if h0 : q.val = 0 then none else some ⟨q.val - 1, by have := q.isLt; omega⟩)
        haltAns (fun q => sub ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩) a b
    | some q =>
      by_cases h0 : q.val = 0
      · have hq0 : q = ⟨0, Nat.zero_lt_succ S⟩ := Fin.ext h0
        subst hq0
        simp
      · have hne : (some q == some (⟨0, Nat.zero_lt_succ S⟩ : Fin (S + 1))) = false := by
          simp [Fin.ext_iff, h0]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have ih := eval_branchRight S
          (fun b => match crossQ b with
            | none => none
            | some q => if h0 : q.val = 0 then none else some ⟨q.val - 1, by have := q.isLt; omega⟩)
          haltAns (fun q => sub ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩) a b
        rw [ih]
        have hqeq : (⟨q.val - 1 + 1, by have := q.isLt; omega⟩ : Fin (S + 1)) = q := Fin.ext (by dsimp only; omega)
        simp [h, h0, hqeq]

theorem leaves_branchRight {α β : Type} : ∀ (S : Nat) (crossQ : β → Option (Fin S))
    (haltAns : β → Bool) (sub : Fin S → CommTree α β) (K : Nat),
    (∀ q, (sub q).leaves ≤ K) →
    (branchRight S crossQ haltAns sub).leaves ≤ S * K + 2
  | 0, _, _, _, _, _ => by simp [branchRight, CommTree.leaves]
  | S + 1, crossQ, haltAns, sub, K, hK => by
    simp only [branchRight, CommTree.leaves]
    have ih := leaves_branchRight S
      (fun b => match crossQ b with
        | none => none
        | some q => if h0 : q.val = 0 then none else some ⟨q.val - 1, by have := q.isLt; omega⟩)
      haltAns (fun q => sub ⟨q.val + 1, Nat.succ_lt_succ q.isLt⟩) K (fun _ => hK _)
    have h0 := hK ⟨0, Nat.zero_lt_succ S⟩
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem runCut_fuel_mono {S : Nat} (A : TwoWayDFA S) (k : Nat) (w : List Bool) :
    ∀ (f₁ f₂ : Nat) (q : Fin S) (pos budget : Nat) (b : Bool),
      f₁ ≤ f₂ → A.runCut k w f₁ q pos budget = some b →
      A.runCut k w f₂ q pos budget = some b
  | 0, _, _, _, _, _, _, h => by simp [TwoWayDFA.runCut] at h
  | _ + 1, 0, _, _, _, _, hle, _ => by omega
  | f₁ + 1, f₂ + 1, q, pos, budget, b, hle, hrun => by
    simp only [TwoWayDFA.runCut] at hrun ⊢
    cases hδ : A.δ q (tapeSym w pos) with
    | inl ans => rw [hδ] at hrun; exact hrun
    | inr pair =>
      obtain ⟨q', mr⟩ := pair
      rw [hδ] at hrun; dsimp only at hrun ⊢
      let nextPos := if mr then min (pos + 1) (w.length + 1) else pos - 1
      let crossed := decide ((pos ≤ k ∧ k < nextPos) ∨ (k < pos ∧ nextPos ≤ k))
      by_cases hc : crossed = true
      · simp only [nextPos, crossed, hc, ↓reduceIte] at hrun ⊢
        cases budget with
        | zero => simp at hrun
        | succ b0 => exact runCut_fuel_mono A k w f₁ f₂ q' nextPos b0 b (by omega) hrun
      · have hcf : crossed = false := by revert hc; cases crossed <;> decide
        simp only [nextPos, crossed, hcf, Bool.false_eq_true, ↓reduceIte] at hrun ⊢
        exact runCut_fuel_mono A k w f₁ f₂ q' nextPos budget b (by omega) hrun

/-- Simultaneous left/right crossing-sequence simulation of a `TwoWayDFA`. -/
theorem twoWay_sim_both {M k N S : Nat}
    (F : TriangularApexFamily M k N) (A : TwoWayDFA S) (fuel : Nat) :
    ∀ (c : Nat),
      (∀ (q : Fin S) (pos : Nat), pos ≤ k →
        ∃ T : CommTree (Fin M) (Fin M × Bool),
          T.leaves ≤ 2 * (S + 1) ^ c ∧
          ∀ (i j : Fin M) (sb : Bool) (b : Bool),
            A.runCut k (F.L i ++ if sb then F.R1 j else F.R0 j) fuel q pos c = some b →
            T.eval i (j, sb) = b) ∧
      (∀ (q : Fin S),
        ∃ T : CommTree (Fin M) (Fin M × Bool),
          T.leaves ≤ 2 * (S + 1) ^ c ∧
          ∀ (i j : Fin M) (sb : Bool) (b : Bool),
            A.runCut k (F.L i ++ if sb then F.R1 j else F.R0 j) fuel q (k + 1) c = some b →
            T.eval i (j, sb) = b)
  | 0 => by
    constructor
    · intro q pos hpos
      refine ⟨.askLeft (fun i => match A.localLeft (F.L i) fuel q pos with | .inl b => b | .inr _ => false)
          (.leaf false) (.leaf true), by simp [CommTree.leaves], ?_⟩
      intro i j sb b hrun
      have hstep := runCut_localLeft A (F.L i) (if sb then F.R1 j else F.R0 j)
        fuel q pos 0 (by rw [F.lenL]; exact hpos) b (by rwa [F.lenL])
      dsimp only [CommTree.eval]
      have hite : ∀ x : Bool, (if x = true then true else false) = x := fun x => by cases x <;> rfl
      rw [hite]
      cases hl : A.localLeft (F.L i) fuel q pos with
      | inl b' => rw [hl] at hstep; exact hstep
      | inr _ => rw [hl] at hstep; obtain ⟨_, _, hbud, _, _⟩ := hstep; cases hbud
    · intro q
      refine ⟨.askRight (fun p => match A.localRight (if p.2 then F.R1 p.1 else F.R0 p.1) fuel q 0 with
          | .inl b => b | .inr _ => false) (.leaf false) (.leaf true), by simp [CommTree.leaves], ?_⟩
      intro i j sb b hrun
      have hstep := runCut_localRight A (F.L i) (if sb then F.R1 j else F.R0 j)
        fuel q 0 0 (Nat.zero_le _) b (by rwa [F.lenL, Nat.add_zero])
      dsimp only [CommTree.eval]
      have hite : ∀ x : Bool, (if x = true then true else false) = x := fun x => by cases x <;> rfl
      rw [hite]
      cases hr : A.localRight (if sb then F.R1 j else F.R0 j) fuel q 0 with
      | inl b' => rw [hr] at hstep; exact hstep
      | inr _ => rw [hr] at hstep; obtain ⟨_, _, hbud, _, _⟩ := hstep; cases hbud
  | c + 1 => by
    obtain ⟨ihL, ihR⟩ := twoWay_sim_both F A fuel c
    have hpow : S * (2 * (S + 1) ^ c) + 2 ≤ 2 * (S + 1) ^ (c + 1) := by
      have h1 : 1 ≤ (S + 1) ^ c := Nat.one_le_pow c (S + 1) (by omega)
      rw [Nat.pow_succ, Nat.mul_comm ((S + 1) ^ c) (S + 1), Nat.mul_left_comm 2 (S + 1) _,
          Nat.add_mul, Nat.one_mul]
      omega
    constructor
    · intro q pos hpos
      let sub : Fin S → CommTree (Fin M) (Fin M × Bool) := fun q' => Classical.choose (ihR q')
      let T := branchLeft S
        (fun i => match A.localLeft (F.L i) fuel q pos with | .inl _ => none | .inr q' => some q')
        (fun i => match A.localLeft (F.L i) fuel q pos with | .inl b => b | .inr _ => false)
        sub
      refine ⟨T, Nat.le_trans (leaves_branchLeft S _ _ sub _ (fun q' => (Classical.choose_spec (ihR q')).1)) hpow, ?_⟩
      intro i j sb b hrun
      have hstep := runCut_localLeft A (F.L i) (if sb then F.R1 j else F.R0 j)
        fuel q pos (c + 1) (by rw [F.lenL]; exact hpos) b (by rwa [F.lenL])
      simp only [T, eval_branchLeft]
      cases hl : A.localLeft (F.L i) fuel q pos with
      | inl _ => rw [hl] at hstep; exact hstep
      | inr q' =>
        rw [hl] at hstep
        obtain ⟨fuel', b0, hbud, hfl, hrec⟩ := hstep
        have hb0 : b0 = c := by omega
        rw [hb0] at hrec
        have hmono := runCut_fuel_mono A k (F.L i ++ if sb then F.R1 j else F.R0 j)
          fuel' fuel q' (k + 1) c b hfl (by rwa [F.lenL] at hrec)
        exact (Classical.choose_spec (ihR q')).2 i j sb b hmono
    · intro q
      let sub : Fin S → CommTree (Fin M) (Fin M × Bool) := fun q' => Classical.choose (ihL q' k (Nat.le_refl k))
      let T := branchRight S
        (fun p => match A.localRight (if p.2 then F.R1 p.1 else F.R0 p.1) fuel q 0 with
          | .inl _ => none | .inr q' => some q')
        (fun p => match A.localRight (if p.2 then F.R1 p.1 else F.R0 p.1) fuel q 0 with
          | .inl b => b | .inr _ => false)
        sub
      refine ⟨T, Nat.le_trans (leaves_branchRight S _ _ sub _ (fun q' => (Classical.choose_spec (ihL q' k (Nat.le_refl k))).1)) hpow, ?_⟩
      intro i j sb b hrun
      have hstep := runCut_localRight A (F.L i) (if sb then F.R1 j else F.R0 j)
        fuel q 0 (c + 1) (Nat.zero_le _) b (by rwa [F.lenL, Nat.add_zero])
      simp only [T, eval_branchRight]
      cases hr : A.localRight (if sb then F.R1 j else F.R0 j) fuel q 0 with
      | inl _ => rw [hr] at hstep; exact hstep
      | inr q' =>
        rw [hr] at hstep
        obtain ⟨fuel', b0, hbud, hfl, hrec⟩ := hstep
        have hb0 : b0 = c := by omega
        rw [hb0] at hrec
        have hmono := runCut_fuel_mono A k (F.L i ++ if sb then F.R1 j else F.R0 j)
          fuel' fuel q' k c b hfl (by rwa [F.lenL] at hrec)
        exact (Classical.choose_spec (ihL q' k (Nat.le_refl k))).2 i j sb b hmono

/-- **Hennie bounded-crossing two-way DFA lower bound (`two_way_crossing_states_ge`):** if a
`TwoWayDFA S` computes `apex` within `fuel` steps making at most `c` crossings across cut `k`
on all inputs of a triangular family `F`, then `M ≤ 2 * (S + 1) ^ c`. -/
theorem two_way_crossing_states_ge {M k N S c fuel : Nat}
    (F : TriangularApexFamily M k N) (A : TwoWayDFA S)
    (hcorrect : ∀ i j : Fin M,
      A.runCut k (F.L i ++ F.R0 j) fuel A.start 1 c = some (apex (F.L i ++ F.R0 j)) ∧
      A.runCut k (F.L i ++ F.R1 j) fuel A.start 1 c = some (apex (F.L i ++ F.R1 j)))
    (hk : 1 ≤ k) : M ≤ 2 * (S + 1) ^ c := by
  obtain ⟨T, hleaves, hTeval⟩ := (twoWay_sim_both F A fuel c).1 A.start 1 hk
  have hM : M ≤ T.leaves := (comm_tree_leaves_ge F T (fun i j =>
    ⟨hTeval i j false _ (hcorrect i j).1, hTeval i j true _ (hcorrect i j).2⟩)).1
  exact Nat.le_trans hM hleaves

/-! ## 4. White-Suffix `F2`-Rank Cap and Unconditional All-`N` Bounds via `lift00` -/

/-- **White-suffix `F2`-rank cap (`white_suffix_f2_rank_cap`):** at even cut `2 * r ≤ 2 * N`,
any triangular apex-difference family using only all-white suffixes `0^(2d+1)` (`d ≤ N - r`)
satisfies `M ≤ N - r + 1`. -/
theorem white_suffix_f2_rank_cap {M r N : Nat} (_hrN : r ≤ N)
    (F : TriangularApexFamily M (2 * r) N)
    (hR0 : ∀ j, ∃ d ≤ N - r, F.R0 j = List.replicate (2 * d + 1) false)
    (hR1 : ∀ j, ∃ d ≤ N - r, F.R1 j = List.replicate (2 * d + 1) false) :
    M ≤ N - r + 1 := by
  let D := N - r
  let d0 : Fin M → Fin (D + 1) := fun j => ⟨Classical.choose (hR0 j), by have := (Classical.choose_spec (hR0 j)).1; omega⟩
  let d1 : Fin M → Fin (D + 1) := fun j => ⟨Classical.choose (hR1 j), by have := (Classical.choose_spec (hR1 j)).1; omega⟩
  let P : Fin M → Fin (D + 1) → Bool := fun i d => apex (F.L i ++ List.replicate (2 * d.val + 1) false)
  let Q : Fin (D + 1) → Fin M → Bool := fun d j => xor (decide (d = d1 j)) (decide (d = d0 j))
  have hprod : ∀ i j : Fin M,
      finXor (D + 1) (fun d => P i d && Q d j) =
        xor (apex (F.L i ++ F.R1 j)) (apex (F.L i ++ F.R0 j)) := by
    intro i j
    have hspec1 := (Classical.choose_spec (hR1 j)).2
    have hspec0 := (Classical.choose_spec (hR0 j)).2
    have h1 : finXor (D + 1) (fun d => P i d && decide (d = d1 j)) = apex (F.L i ++ F.R1 j) := by
      rw [finXor_pick_eq (d1 j)]
      simp only [P, d1]
      rw [← hspec1]
    have h0 : finXor (D + 1) (fun d => P i d && decide (d = d0 j)) = apex (F.L i ++ F.R0 j) := by
      rw [finXor_pick_eq (d0 j)]
      simp only [P, d0]
      rw [← hspec0]
    rw [← h1, ← h0, ← finXor_xor]
    apply finXor_congr; intro d
    simp only [Q]
    cases P i d <;> cases decide (d = d1 j) <;> cases decide (d = d0 j) <;> rfl
  exact f2_factor_triangular_le P Q
    (fun i => by rw [hprod]; exact F.diag i)
    (fun i j hij => by rw [hprod]; exact F.above i j hij)

/-- **White-corridor eastern-derivative cap (`white_corridor_f2_rank_cap`):** at even cut
`2 * r ≤ 2 * N`, any triangular family probing `delta (L i ++ 0^(2d))` (`d ≤ N - r`) also
satisfies `M ≤ N - r + 1`. -/
theorem white_corridor_f2_rank_cap {M r N : Nat} (_hrN : r ≤ N)
    (F : TriangularApexFamily M (2 * r) N)
    (hprob : ∀ j, ∃ d ≤ N - r,
      F.R0 j = List.replicate (2 * d) false ++ [false] ∧
      F.R1 j = List.replicate (2 * d) false ++ [true]) :
    M ≤ N - r + 1 := by
  let D := N - r
  let dj : Fin M → Fin (D + 1) := fun j => ⟨Classical.choose (hprob j), by have := (Classical.choose_spec (hprob j)).1; omega⟩
  let P : Fin M → Fin (D + 1) → Bool := fun i d => delta (F.L i ++ List.replicate (2 * d.val) false)
  let Q : Fin (D + 1) → Fin M → Bool := fun d j => decide (d = dj j)
  have hprod : ∀ i j : Fin M,
      finXor (D + 1) (fun d => P i d && Q d j) =
        xor (apex (F.L i ++ F.R1 j)) (apex (F.L i ++ F.R0 j)) := by
    intro i j
    obtain ⟨_, h0, h1⟩ := Classical.choose_spec (hprob j)
    rw [finXor_pick_eq (dj j)]
    dsimp only [P, dj]
    have hstep : xor (apex (F.L i ++ (List.replicate (2 * Classical.choose (hprob j)) false ++ [true])))
                     (apex (F.L i ++ (List.replicate (2 * Classical.choose (hprob j)) false ++ [false]))) =
                 xor (apex (F.L i ++ F.R1 j)) (apex (F.L i ++ F.R0 j)) := by
      have ha1 := congrArg (fun u => apex (F.L i ++ u)) h1.symm
      have ha0 := congrArg (fun u => apex (F.L i ++ u)) h0.symm
      rw [ha1, ha0]
    rw [← hstep]
    unfold delta
    simp only [List.append_assoc]
    exact Bool.xor_comm _ _
  exact f2_factor_triangular_le P Q
    (fun i => by rw [hprod]; exact F.diag i)
    (fun i j hij => by rw [hprod]; exact F.above i j hij)

theorem apex_ones_even_false : ∀ (s : Nat),
    apex (List.replicate (2 * s) true ++ [false]) = false
  | 0 => rfl
  | s + 1 => by
    have hstep : stepRow (List.replicate (2 * (s + 1)) true ++ [false]) =
        List.replicate (2 * s + 1) false := by
      have haux : ∀ n : Nat, stepRow (List.replicate (n + 2) true ++ [false]) =
          List.replicate (n + 1) false := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [show n + 1 + 2 = (n + 2) + 1 by omega, List.replicate_succ, List.cons_append]
          rw [show List.replicate (n + 2) true ++ [false] =
              true :: true :: (List.replicate n true ++ [false]) by
              rw [show n + 2 = n + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]; rfl]
          simp only [stepRow, show rule true true true = false from rfl]
          rw [show true :: true :: (List.replicate n true ++ [false]) =
              List.replicate (n + 2) true ++ [false] by
              rw [show n + 2 = n + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]; rfl]
          rw [ih]
          exact List.replicate_succ.symm
      rw [show 2 * (s + 1) = (2 * s) + 2 by omega]
      exact haux (2 * s)
    unfold apex
    have hlen : (List.replicate (2 * (s + 1)) true ++ [false]).length / 2 = s + 1 := by
      simp; omega
    rw [hlen, apexN, hstep]
    exact apexN_replicate_false s

theorem delta_ones_false (r : Nat) (hr : 1 ≤ r) :
    delta (List.replicate (2 * r - 1) true ++ [false]) = true := by
  have hwLen : (List.replicate (2 * r - 1) true ++ [false]).length = 2 * r := by simp; omega
  rw [apex_flip_last_iff r _ hwLen]
  intro j hj
  have hdrop : (List.replicate (2 * r - 1) true ++ [false]).drop (2 * j + 1) =
      List.replicate (2 * (r - 1 - j)) true ++ [false] := by
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
    congr 2; omega
  rw [hdrop]
  exact apex_ones_even_false (r - 1 - j)

/-- The canonical seed `U0 r := 1^(2r-1) 0` for the all-`N` `lift00` triangular family. -/
def seedU (r : Nat) : List Bool := List.replicate (2 * r - 1) true ++ [false]

theorem length_seedU (r : Nat) (hr : 1 ≤ r) : (seedU r).length = 2 * r := by
  unfold seedU; simp; omega

theorem seedU_eq_take_append (r : Nat) (hr : 1 ≤ r) :
    ∀ m : Nat, ∃ L : List Bool, L.length = 2 * r ∧
      iterLift00 m (seedU r) = L ++ List.replicate (2 * m) false := by
  intro m
  induction m with
  | zero => exact ⟨seedU r, length_seedU r hr, by simp [iterLift00]⟩
  | succ m ih =>
    obtain ⟨L, hlen, heq⟩ := ih
    rw [iterLift00, heq, lift00_append_rep_false m L]
    have hL1 : (lift00 L).length = 2 * r + 2 := by rw [length_lift00, hlen]
    refine ⟨(lift00 L).take (2 * r), by simp [hL1], ?_⟩
    have htail : (lift00 L).drop (2 * r) = [false, false] := by
      have hlast : ∀ (a b : Bool) (w : List Bool), ∃ p, liftPair a b w = p ++ [a, b] := by
        intro a b w
        induction w with
        | nil => exact ⟨[], rfl⟩
        | cons x rest ihr =>
          obtain ⟨p, hp⟩ := ihr
          obtain ⟨y, z, tail, hl⟩ := liftPair_eq_cons_cons a b rest
          simp only [liftPair, hl]
          rw [hl] at hp
          exact ⟨xor x (y || z) :: p, by simp [hp]⟩
      obtain ⟨p, hp⟩ := hlast false false L
      change lift00 L = p ++ [false, false] at hp
      have hplen : p.length = 2 * r := by
        have := congrArg List.length hp
        simp [hL1] at this; omega
      rw [hp, List.drop_append_of_le_length (by omega)]
      simp [hplen]
    have hsplit : lift00 L = (lift00 L).take (2 * r) ++ [false, false] := by
      have hs := (List.take_append_drop (2 * r) (lift00 L)).symm
      rwa [htail] at hs
    calc lift00 L ++ List.replicate (2 * m) false
        = ((lift00 L).take (2 * r) ++ [false, false]) ++ List.replicate (2 * m) false := by rw [← hsplit]
      _ = (lift00 L).take (2 * r) ++ ([false, false] ++ List.replicate (2 * m) false) := List.append_assoc _ _ _
      _ = (lift00 L).take (2 * r) ++ List.replicate (2 * (m + 1)) false := rfl

/-- Prefix `L_m = (iterLift00 m (seedU r)).take (2 * r)` of length `2 * r`. -/
def liftPrefix (r m : Nat) : List Bool := (iterLift00 m (seedU r)).take (2 * r)

theorem liftPrefix_spec (r : Nat) (hr : 1 ≤ r) (m : Nat) :
    (liftPrefix r m).length = 2 * r ∧
    iterLift00 m (seedU r) = liftPrefix r m ++ List.replicate (2 * m) false := by
  obtain ⟨L, hlen, heq⟩ := seedU_eq_take_append r hr m
  have htake : liftPrefix r m = L := by
    unfold liftPrefix
    rw [heq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [htake]
  exact ⟨hlen, heq⟩

theorem liftPrefix_delta_diag (r : Nat) (hr : 1 ≤ r) (m : Nat) :
    delta (liftPrefix r m ++ List.replicate (2 * m) false) = true := by
  rw [← (liftPrefix_spec r hr m).2, delta_lift00_iter _ (by rw [length_seedU r hr]; omega)]
  exact delta_ones_false r hr

theorem liftPrefix_delta_off (r : Nat) (hr : 1 ≤ r) (m j : Nat) (hjm : j < m) (hmr : m < r) :
    delta (liftPrefix r m ++ List.replicate (2 * j) false) = false := by
  let k := m - j
  have hk1 : 1 ≤ k := by omega
  have hkr : k < r := by omega
  have heq1 := (liftPrefix_spec r hr m).2
  have heq2 : iterLift00 m (seedU r) =
      iterLift00 j (iterLift00 k (seedU r)) := by
    rw [← iterLift00_add, show j + k = m by omega]
  rw [heq2, (liftPrefix_spec r hr k).2, lift00_iter_append_rep_false j k] at heq1
  rw [show 2 * m = 2 * j + 2 * k by omega, replicate_add_local, ← List.append_assoc] at heq1
  have hiter : liftPrefix r m ++ List.replicate (2 * j) false =
      iterLift00 j (liftPrefix r k) :=
    list_append_cancel_right _ _ _ heq1.symm
  rw [hiter, delta_lift00_iter _ (by rw [(liftPrefix_spec r hr k).1]; omega)]
  cases hd : delta (liftPrefix r k) with
  | false => rfl
  | true =>
    exfalso
    have hjidx : r - 1 - k < r := by omega
    have hzero : apex ((liftPrefix r k).drop (2 * (r - 1 - k) + 1)) = false :=
      (apex_flip_last_iff r (liftPrefix r k) (liftPrefix_spec r hr k).1).mp hd (r - 1 - k) hjidx
    have hdLen : ((liftPrefix r k).drop (2 * (r - 1 - k) + 1)).length = 2 * k + 1 := by
      simp [(liftPrefix_spec r hr k).1]; omega
    have htake : ((iterLift00 k (seedU r)).drop (2 * (r - 1 - k) + 1)).take (2 * k + 1) =
        (liftPrefix r k).drop (2 * (r - 1 - k) + 1) := by
      rw [(liftPrefix_spec r hr k).2, List.drop_append_of_le_length (by rw [(liftPrefix_spec r hr k).1]; omega),
          List.take_append_of_le_length (by simp [(liftPrefix_spec r hr k).1]; omega)]
      exact List.take_of_length_le (by omega)
    have hval := getD_stepRow_iter k (iterLift00 k (seedU r)) (2 * (r - 1 - k) + 1)
      (by rw [length_lift00_iter, length_seedU r hr]; omega)
    rw [stepRow_iter_lift00_iter, htake] at hval
    have hap : apex ((liftPrefix r k).drop (2 * (r - 1 - k) + 1)) =
        (seedU r).getD (2 * (r - 1 - k) + 1) false := by
      unfold apex
      rw [show ((liftPrefix r k).drop (2 * (r - 1 - k) + 1)).length / 2 = k by omega]
      exact hval.symm
    have htrue : (seedU r).getD (2 * (r - 1 - k) + 1) false = true := by
      unfold seedU
      have hidx : 2 * (r - 1 - k) + 1 < 2 * r - 1 := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hidx])]
      simp [hidx]
    rw [htrue] at hap
    rw [hap] at hzero
    cases hzero

/-- **Explicit all-`N` white-corridor triangular family of order `(N + 1) / 2`.** -/
def allNWhiteTriangular (N : Nat) :
    TriangularApexFamily ((N + 1) / 2) (2 * (N / 2 + 1)) N :=
  let r := N / 2 + 1
  let M := (N + 1) / 2
  TriangularApexFamily.ofUpper
    (L := fun m => liftPrefix r m.val)
    (R0 := fun j => List.replicate (2 * j.val) false ++ [false])
    (R1 := fun j => List.replicate (2 * j.val) false ++ [true])
    (lenL := fun m => (liftPrefix_spec r (by omega) m.val).1)
    (odd0 := fun j => by simp)
    (odd1 := fun j => by simp)
    (bnd0 := fun j => by simp; omega)
    (bnd1 := fun j => by simp; omega)
    (diag := fun i => by
      have h := liftPrefix_delta_diag r (by omega) i.val
      unfold delta at h
      rw [Bool.xor_comm]
      simpa [List.append_assoc] using h)
    (below := fun i j hji => by
      have h := liftPrefix_delta_off r (by omega) i.val j.val hji (by omega)
      unfold delta at h
      rw [Bool.xor_comm]
      simpa [List.append_assoc] using h)

/-- **Unconditional all-`N` machine lower bounds (`apex_machine_bounds_all_N`):** for every
horizon `N : Nat`, the `((N + 1) / 2)`-order `lift00` family yields lower bounds on DFAs,
general NFAs, UFAs, parity-NFAs, two-way communication trees, and bounded-crossing two-way DFAs,
and rules out regular NFAs, UFAs, and parity-NFAs for `apex`. -/
theorem apex_machine_bounds_all_N :
    (∀ N S (A : DFA S), A.CorrectUpTo N → (N + 1) / 2 ≤ S) ∧
    (∀ N S (A : NFA S), A.RecognizesUpTo true N → (N + 1) / 2 ≤ S * (S + 1)) ∧
    (∀ N S (A : XorNFA S), A.CorrectUpTo N → (N + 1) / 2 ≤ S) ∧
    (∀ N S (U : UFA S N), U.toNFA.RecognizesUpTo true N → (N + 1) / 2 ≤ S) ∧
    (∀ N (T : CommTree (Fin ((N + 1) / 2)) (Fin ((N + 1) / 2) × Bool)),
      (∀ i j,
        T.eval i (j, false) = apex ((allNWhiteTriangular N).L i ++ (allNWhiteTriangular N).R0 j) ∧
        T.eval i (j, true) = apex ((allNWhiteTriangular N).L i ++ (allNWhiteTriangular N).R1 j)) →
      (N + 1) / 2 ≤ T.leaves ∧ (N + 1) / 2 ≤ 2 ^ T.depth) ∧
    (∀ N S c fuel (A : TwoWayDFA S),
      (∀ i j,
        A.runCut (2 * (N / 2 + 1)) ((allNWhiteTriangular N).L i ++ (allNWhiteTriangular N).R0 j) fuel A.start 1 c =
          some (apex ((allNWhiteTriangular N).L i ++ (allNWhiteTriangular N).R0 j)) ∧
        A.runCut (2 * (N / 2 + 1)) ((allNWhiteTriangular N).L i ++ (allNWhiteTriangular N).R1 j) fuel A.start 1 c =
          some (apex ((allNWhiteTriangular N).L i ++ (allNWhiteTriangular N).R1 j))) →
      (N + 1) / 2 ≤ 2 * (S + 1) ^ c) ∧
    (¬ ∃ (S : Nat) (A : NFA S), ∀ N, A.RecognizesUpTo true N) ∧
    (¬ ∃ (S : Nat) (A : XorNFA S), ∀ N, A.CorrectUpTo N) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N S A hA; exact dfa_states_ge_of_triangular (allNWhiteTriangular N) A hA
  · intro N S A hA; exact nfa_states_sq_ge (allNWhiteTriangular N) A hA
  · intro N S A hA; exact (ufa_and_xor_nfa_states_ge (allNWhiteTriangular N)).1 S A hA
  · intro N S U hU; exact (ufa_and_xor_nfa_states_ge (allNWhiteTriangular N)).2 S U hU
  · intro N T hT; exact comm_tree_leaves_ge (allNWhiteTriangular N) T hT
  · intro N S c fuel A hA
    exact two_way_crossing_states_ge (allNWhiteTriangular N) A hA (by omega)
  · rintro ⟨S, A, hA⟩
    have h := nfa_states_sq_ge (allNWhiteTriangular (2 * (S * (S + 1)) + 1)) A (hA _)
    omega
  · rintro ⟨S, A, hA⟩
    have h := (ufa_and_xor_nfa_states_ge (allNWhiteTriangular (2 * S + 1))).1 S A (hA _)
    omega

/-! ## 5. Right-Corner Activation Identity Matrix & Breaking the White-Suffix Cap -/

/-- **Right-corner activation identity-matrix theorem (`right_corner_identity_matrix`):**
if `(L i, S i)` satisfy `InG0 (L i ++ S i)` and every distinct pair `L i, L j` has an odd
rightmost differing index `2 * q + 1 < 2 * r`, then `delta (L i ++ S j) = decide (i = j)`. -/
theorem right_corner_identity_matrix {M r : Nat}
    (L S : Fin M → List Bool)
    (lenL : ∀ i, (L i).length = 2 * r)
    (evenS : ∀ j, (S j).length % 2 = 0)
    (g0 : ∀ i, InG0 (L i ++ S i))
    (oddDiff : ∀ i j : Fin M, i ≠ j → ∃ q : Nat, q < r ∧
      (L i).getD (2 * q + 1) false ≠ (L j).getD (2 * q + 1) false ∧
      ∀ p : Nat, 2 * q + 1 < p → p < 2 * r → (L i).getD p false = (L j).getD p false) :
    ∀ i j : Fin M, delta (L i ++ S j) = decide (i = j) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [decide_true]
    exact g0 i
  · simp only [hij, decide_false]
    obtain ⟨q, hqr, hne, htail⟩ := oddDiff i j hij
    let t := r + (S j).length / 2
    have hlen_ji : (L j ++ S j).length = 2 * t := by
      rw [List.length_append, lenL j]; have := evenS j; omega
    have hlen_ij : (L i ++ S j).length = 2 * t := by
      rw [List.length_append, lenL i]; have := evenS j; omega
    have hq_t : q < t := by omega
    have hzero : apex ((L j ++ S j).drop (2 * q + 1)) = false :=
      (apex_flip_last_iff t (L j ++ S j) hlen_ji).mp (g0 j) q hq_t
    have hdrop_eq : ∃ (a : Bool) (u : List Bool), u.length % 2 = 0 ∧
        (L j ++ S j).drop (2 * q + 1) = a :: u ∧
        (L i ++ S j).drop (2 * q + 1) = (!a) :: u := by
      have hdL : (L j ++ S j).drop (2 * q + 1) =
          (L j).getD (2 * q + 1) false :: ((L j).drop (2 * q + 2) ++ S j) := by
        rw [List.drop_append_of_le_length (by rw [lenL j]; omega)]
        cases hcj : (L j).drop (2 * q + 1) with
        | nil =>
          have := congrArg List.length hcj; simp [lenL j] at this; omega
        | cons x xs =>
          have hx : x = (L j).getD (2 * q + 1) false := by
            have := congrArg (fun l => l.getD 0 false) hcj
            simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this.symm
          have hxs : xs = (L j).drop (2 * q + 2) := by
            have := congrArg List.tail hcj
            simpa [List.tail_drop] using this.symm
          subst hx; subst hxs; rfl
      have hdLi : (L i ++ S j).drop (2 * q + 1) =
          (L i).getD (2 * q + 1) false :: ((L i).drop (2 * q + 2) ++ S j) := by
        rw [List.drop_append_of_le_length (by rw [lenL i]; omega)]
        cases hci : (L i).drop (2 * q + 1) with
        | nil =>
          have := congrArg List.length hci; simp [lenL i] at this; omega
        | cons x xs =>
          have hx : x = (L i).getD (2 * q + 1) false := by
            have := congrArg (fun l => l.getD 0 false) hci
            simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using this.symm
          have hxs : xs = (L i).drop (2 * q + 2) := by
            have := congrArg List.tail hci
            simpa [List.tail_drop] using this.symm
          subst hx; subst hxs; rfl
      have htailEq : (L j).drop (2 * q + 2) = (L i).drop (2 * q + 2) := by
        apply list_eq_of_length_eq_of_getD (b := 2 * r - (2 * q + 2))
        · simp [lenL j]
        · simp [lenL i]
        · intro k hk
          have h := htail (2 * q + 2 + k) (by omega) (by omega)
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using h.symm
      have hflip : (L i).getD (2 * q + 1) false = !(L j).getD (2 * q + 1) false := by
        revert hne
        cases (L i).getD (2 * q + 1) false <;> cases (L j).getD (2 * q + 1) false <;> decide
      refine ⟨(L j).getD (2 * q + 1) false, (L j).drop (2 * q + 2) ++ S j, ?_, hdL, ?_⟩
      · rw [List.length_append, List.length_drop, lenL j]; have := evenS j; omega
      · rw [hdLi, hflip, htailEq]
    obtain ⟨a, u, hue, hdj, hdi⟩ := hdrop_eq
    have hone : apex ((L i ++ S j).drop (2 * q + 1)) = true := by
      rw [hdi, apex_flip_head a u hue, ← hdj, hzero]; rfl
    cases hd : delta (L i ++ S j) with
    | false => rfl
    | true =>
      have hf := (apex_flip_last_iff t (L i ++ S j) hlen_ij).mp hd q hq_t
      rw [hone] at hf
      cases hf

/-- Canonical constructor for `InG0` rows parameterized by their `d` even-indexed bits. -/
def makeG0 : List Bool → List Bool
  | [] => []
  | a :: ev =>
    let w := makeG0 ev
    a :: apex (false :: w) :: w

theorem length_makeG0 : ∀ ev : List Bool, (makeG0 ev).length = 2 * ev.length
  | [] => rfl
  | _ :: ev => by
    simp only [makeG0, List.length_cons]
    have ih := length_makeG0 ev
    omega

theorem makeG0_inG0 : ∀ ev : List Bool, InG0 (makeG0 ev)
  | [] => by unfold InG0 delta; rfl
  | a :: ev => by
    unfold InG0
    rw [apex_flip_last_iff (ev.length + 1) (makeG0 (a :: ev)) (by rw [length_makeG0]; simp)]
    intro j hj
    cases j with
    | zero =>
      dsimp only [makeG0, Nat.mul_zero, Nat.zero_add, List.drop]
      cases hb : apex (false :: makeG0 ev) with
      | false => exact hb
      | true =>
        change apex ((!false) :: makeG0 ev) = false
        rw [apex_flip_head false (makeG0 ev) (by rw [length_makeG0]; omega), hb]; rfl
    | succ j' =>
      have hdrop : (makeG0 (a :: ev)).drop (2 * (j' + 1) + 1) = (makeG0 ev).drop (2 * j' + 1) := by
        simp [makeG0, show 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 by omega]
      rw [hdrop]
      exact (apex_flip_last_iff ev.length (makeG0 ev) (length_makeG0 ev)).mp
        (makeG0_inG0 ev) j' (by omega)

theorem makeG0_even_bit : ∀ (ev : List Bool) (k : Nat), k < ev.length →
    (makeG0 ev).getD (2 * k) false = ev.getD k false
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => rfl
  | _ :: ev, k + 1, hk => by
    have ih := makeG0_even_bit ev k (by simp at hk; omega)
    simpa [makeG0, show 2 * (k + 1) = 2 * k + 1 + 1 by omega] using ih

theorem makeG0_append_split : ∀ (ev1 ev2 : List Bool),
    ∃ P : List Bool, P.length = 2 * ev1.length ∧ makeG0 (ev1 ++ ev2) = P ++ makeG0 ev2
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: ev1, ev2 => by
    obtain ⟨P, hlen, heq⟩ := makeG0_append_split ev1 ev2
    refine ⟨a :: apex (false :: (P ++ makeG0 ev2)) :: P, by simp [hlen]; omega, ?_⟩
    simp [makeG0, heq]

/-- Every pair of distinct lists of equal length that are both `false` at all even indices
differs at some odd rightmost index. -/
theorem exists_odd_rightmost_diff (r : Nat) (u v : List Bool)
    (hu : u.length = 2 * r) (hv : v.length = 2 * r)
    (heu : ∀ k < r, u.getD (2 * k) false = false)
    (hev : ∀ k < r, v.getD (2 * k) false = false)
    (hne : u ≠ v) :
    ∃ q : Nat, q < r ∧
      u.getD (2 * q + 1) false ≠ v.getD (2 * q + 1) false ∧
      ∀ p : Nat, 2 * q + 1 < p → p < 2 * r → u.getD p false = v.getD p false := by
  have hmax : ∀ n : Nat, n ≤ 2 * r →
      (∃ i < n, u.getD i false ≠ v.getD i false) →
      ∃ p < n, u.getD p false ≠ v.getD p false ∧
        ∀ m, p < m → m < n → u.getD m false = v.getD m false := by
    intro n
    induction n with
    | zero => intro _ ⟨i, hi, _⟩; omega
    | succ n ih =>
      intro hn hex
      by_cases hlast : u.getD n false = v.getD n false
      · have hex' : ∃ i < n, u.getD i false ≠ v.getD i false := by
          obtain ⟨i, hi, hne_i⟩ := hex
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
          · exact ⟨i, hlt, hne_i⟩
          · exact absurd hlast hne_i
        obtain ⟨p, hp, hnep, hall⟩ := ih (by omega) hex'
        refine ⟨p, by omega, hnep, fun m hpm hmn => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hmn) with hlt | rfl
        · exact hall m hpm hlt
        · exact hlast
      · exact ⟨n, by omega, hlast, fun m h1 h2 => by omega⟩
  have hex : ∃ i < 2 * r, u.getD i false ≠ v.getD i false := by
    by_cases h : ∃ i < 2 * r, u.getD i false ≠ v.getD i false
    · exact h
    · exfalso; apply hne
      apply list_eq_of_length_eq_of_getD hu hv
      intro i hi
      by_cases he : u.getD i false = v.getD i false
      · exact he
      · exact absurd ⟨i, hi, he⟩ h
  obtain ⟨p, hpr, hnep, hall⟩ := hmax (2 * r) (Nat.le_refl _) hex
  have hodd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exfalso
      have hk : p / 2 < r := by omega
      have hpe : p = 2 * (p / 2) := by omega
      rw [hpe, heu _ hk, hev _ hk] at hnep
      exact hnep rfl
    · exact h1
  refine ⟨p / 2, by omega, ?_, ?_⟩
  · have : 2 * (p / 2) + 1 = p := by omega
    rwa [this]
  · intro m h1 h2
    exact hall m (by omega) h2

/-! ### Packed `Nat` Accelerator for Kernel-Checked `G0` Witnesses -/

/-- One Rule 30 step on a packed LSB-first `Nat` bitmask. -/
def stepNat (n : Nat) : Nat := n ^^^ ((n >>> 1) ||| (n >>> 2))

/-- Fast `apexN` on a packed LSB-first `Nat` bitmask. -/
def apexNat (n : Nat) : Nat → Bool
  | 0 => n.testBit 0
  | t + 1 => apexNat (stepNat n) t

/-- Pack a `List Bool` into an LSB-first `Nat`. -/
def bitsOfList : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsOfList bs

/-- Unpack `d` bits of `m` into a `List Bool` (LSB first). -/
def listOfBits : Nat → Nat → List Bool
  | 0, _ => []
  | d + 1, m => m.testBit 0 :: listOfBits d (m >>> 1)

theorem testBit_bitsOfList : ∀ (w : List Bool) (i : Nat),
    (bitsOfList w).testBit i = w.getD i false
  | [], _ => by simp [bitsOfList]
  | b :: bs, 0 => by
    simp only [bitsOfList, List.getD_cons_zero]
    cases b <;> simp [Nat.testBit_zero]
  | b :: bs, i + 1 => by
    simp only [bitsOfList, List.getD_cons_succ, Nat.testBit_succ]
    have hdiv : ((if b then 1 else 0) + 2 * bitsOfList bs) / 2 = bitsOfList bs := by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [hdiv]
    exact testBit_bitsOfList bs i

theorem testBit_stepNat (n i : Nat) :
    (stepNat n).testBit i = rule (n.testBit i) (n.testBit (i + 1)) (n.testBit (i + 2)) := by
  unfold stepNat rule
  simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_comm]

theorem apexNat_eq_apexN : ∀ (t n : Nat) (w : List Bool),
    w.length = 2 * t + 1 →
    (∀ i < 2 * t + 1, n.testBit i = w.getD i false) →
    apexNat n t = apexN t w
  | 0, n, w, hw, hag => by
    cases w with
    | nil => simp at hw
    | cons a _ => simpa [apexNat, apexN] using hag 0 (by omega)
  | t + 1, n, w, hw, hag => by
    simp only [apexNat, apexN]
    apply apexNat_eq_apexN t (stepNat n) (stepRow w) (by rw [length_stepRow, hw]; omega)
    intro i hi
    rw [testBit_stepNat, getD_stepRow w i (by omega),
        hag i (by omega), hag (i + 1) (by omega), hag (i + 2) (by omega)]

/-- Fast packed-`Nat` version of `makeG0 (listOfBits d m)`. -/
def makeG0Nat : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, m =>
    let w := makeG0Nat d (m >>> 1)
    let b := apexNat (w <<< 1) d
    (if m.testBit 0 then 1 else 0) + 2 * ((if b then 1 else 0) + 2 * w)

theorem makeG0Nat_eq_bitsOfList : ∀ (d m : Nat),
    makeG0Nat d m = bitsOfList (makeG0 (listOfBits d m))
  | 0, _ => rfl
  | d + 1, m => by
    simp only [makeG0Nat, listOfBits, makeG0]
    have ih := makeG0Nat_eq_bitsOfList d (m >>> 1)
    rw [ih]
    have hb : apexNat (bitsOfList (makeG0 (listOfBits d (m >>> 1))) <<< 1) d =
        apex (false :: makeG0 (listOfBits d (m >>> 1))) := by
      have hlen : (makeG0 (listOfBits d (m >>> 1))).length = 2 * d := by
        rw [length_makeG0]
        have : ∀ k x, (listOfBits k x).length = k := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ihk => intro x; simp [listOfBits, ihk]
        rw [this]
      unfold apex
      rw [show (false :: makeG0 (listOfBits d (m >>> 1))).length / 2 = d by simp [hlen]; omega]
      apply apexNat_eq_apexN d _ _ (by simp [hlen])
      intro i _
      cases i with
      | zero => simp
      | succ k =>
        simp only [Nat.testBit_shiftLeft, show 1 ≤ k + 1 by omega, decide_true, Bool.true_and,
                   Nat.add_sub_cancel, List.getD_cons_succ]
        exact testBit_bitsOfList _ k
    rw [hb]
    rfl

/-- Extract the `r` odd-indexed bits `(w.testBit 1, ..., w.testBit (2r-1))` into a `Nat`. -/
def oddMaskNat : Nat → Nat → Nat
  | 0, _ => 0
  | r + 1, w => (if w.testBit 1 then 1 else 0) + 2 * oddMaskNat r (w >>> 2)

theorem testBit_oddMaskNat : ∀ (r w q : Nat), q < r →
    (oddMaskNat r w).testBit q = w.testBit (2 * q + 1)
  | 0, _, _, hq => by omega
  | r + 1, w, 0, _ => by
    simp only [oddMaskNat]
    cases w.testBit 1 <;> simp [Nat.testBit_zero]
  | r + 1, w, q + 1, hq => by
    have hdiv : ((if w.testBit 1 then 1 else 0) + 2 * oddMaskNat r (w >>> 2)) / 2 =
        oddMaskNat r (w >>> 2) := by
      cases w.testBit 1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    dsimp only [oddMaskNat]
    rw [Nat.testBit_succ, hdiv, testBit_oddMaskNat r (w >>> 2) q (by omega), Nat.testBit_shiftRight]
    congr 1; omega

/-- 128 shortest even-bit witnesses `(d, m)` with `d ≤ 12` producing all `128` 7-bit odd masks. -/
def witnesses128 : List (Nat × Nat) := [
  (0, 0), (8, 3), (8, 5), (7, 52), (7, 86), (8, 13), (8, 104), (10, 501),
  (8, 21), (7, 87), (11, 85), (6, 13), (4, 4), (7, 12), (11, 1002), (9, 217),
  (11, 5), (6, 62), (7, 20), (8, 29), (7, 69), (7, 22), (5, 17), (8, 4),
  (5, 8), (4, 14), (8, 68), (8, 24), (7, 13), (9, 95), (6, 7), (7, 11),
  (5, 13), (6, 41), (8, 49), (2, 1), (5, 5), (6, 1), (6, 17), (10, 127),
  (8, 41), (8, 138), (7, 125), (3, 5), (5, 14), (5, 9), (8, 14), (7, 29),
  (9, 85), (6, 16), (5, 28), (9, 51), (7, 21), (9, 29), (4, 2), (10, 5),
  (9, 63), (7, 117), (7, 23), (10, 190), (9, 15), (7, 14), (8, 22), (9, 11),
  (1, 1), (6, 26), (6, 43), (11, 18), (7, 127), (11, 72), (3, 2), (9, 17),
  (5, 31), (6, 10), (6, 11), (7, 2), (3, 7), (7, 34), (11, 89), (9, 147),
  (9, 82), (9, 84), (11, 134), (9, 22), (7, 119), (8, 250), (4, 7), (7, 7),
  (8, 170), (6, 28), (10, 38), (3, 1), (9, 55), (9, 28), (7, 30), (8, 58),
  (10, 299), (10, 9), (10, 83), (5, 3), (6, 14), (8, 112), (9, 211), (10, 102),
  (8, 42), (8, 11), (10, 31), (8, 122), (10, 41), (2, 3), (8, 47), (6, 15),
  (9, 59), (6, 59), (5, 7), (11, 43), (12, 28), (7, 61), (3, 3), (8, 106),
  (10, 30), (6, 3), (8, 15), (7, 53), (10, 254), (7, 37), (10, 3), (11, 61)
]

def checkWitness (k : Nat) : Bool :=
  let (d, m) := witnesses128.getD k (0, 0)
  d ≤ 12 && oddMaskNat 7 (makeG0Nat (7 + d) (m <<< 7)) == k

theorem witnesses128_len : witnesses128.length = 128 := by decide +kernel

theorem witnesses128_chunk0 : (List.range' 0 32).all checkWitness = true := by decide +kernel
theorem witnesses128_chunk1 : (List.range' 32 32).all checkWitness = true := by decide +kernel
theorem witnesses128_chunk2 : (List.range' 64 32).all checkWitness = true := by decide +kernel
theorem witnesses128_chunk3 : (List.range' 96 32).all checkWitness = true := by decide +kernel

theorem witnesses128_ok (k : Nat) (hk : k < 128) : checkWitness k = true := by
  by_cases h1 : k < 32
  · exact List.all_eq_true.mp witnesses128_chunk0 k (List.mem_range'.mpr ⟨k, h1, by omega⟩)
  · by_cases h2 : k < 64
    · exact List.all_eq_true.mp witnesses128_chunk1 k (List.mem_range'.mpr ⟨k - 32, by omega, by omega⟩)
    · by_cases h3 : k < 96
      · exact List.all_eq_true.mp witnesses128_chunk2 k (List.mem_range'.mpr ⟨k - 64, by omega, by omega⟩)
      · exact List.all_eq_true.mp witnesses128_chunk3 k (List.mem_range'.mpr ⟨k - 96, by omega, by omega⟩)

/-- Clearing suffix `S128 i` of even length `≤ 24` (`d ≤ 12`) in `InG0`. -/
def S128 (i : Fin 128) : List Bool :=
  makeG0 (listOfBits (witnesses128.getD i.val (0, 0)).1 (witnesses128.getD i.val (0, 0)).2)

/-- Even-zero prefix `L128 i` of length `14` (`r = 7`) clearing `S128 i` into `InG0`. -/
def L128 (i : Fin 128) : List Bool :=
  (makeG0 (List.replicate 7 false ++
    listOfBits (witnesses128.getD i.val (0, 0)).1 (witnesses128.getD i.val (0, 0)).2)).take 14

theorem listOfBits_len (d m : Nat) : (listOfBits d m).length = d := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih => simp [listOfBits, ih]

theorem listOfBits_shift_zero (r d m : Nat) :
    listOfBits (r + d) (m <<< r) = List.replicate r false ++ listOfBits d m := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show r + 1 + d = (r + d) + 1 by omega, listOfBits, List.replicate_succ, List.cons_append]
    have h0 : (m <<< (r + 1)).testBit 0 = false := by
      simp
    have hsh : (m <<< (r + 1)) >>> 1 = m <<< r := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      by_cases h : r ≤ i
      · have h1 : r + 1 ≤ 1 + i := by omega
        have h2 : 1 + i - (r + 1) = i - r := by omega
        simp [h, h1, h2]
      · have h1 : ¬ (r + 1 ≤ 1 + i) := by omega
        simp [h, h1]
    rw [h0, hsh, ih]

theorem L128_append_S128 (i : Fin 128) :
    L128 i ++ S128 i = makeG0 (List.replicate 7 false ++ listOfBits (witnesses128.getD i.val (0, 0)).1 (witnesses128.getD i.val (0, 0)).2) := by
  obtain ⟨P, hlen, heq⟩ := makeG0_append_split (List.replicate 7 false)
    (listOfBits (witnesses128.getD i.val (0, 0)).1 (witnesses128.getD i.val (0, 0)).2)
  have h14 : P.length = 14 := by simp [hlen]
  unfold L128 S128
  rw [heq, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem L128_len (i : Fin 128) : (L128 i).length = 14 := by
  obtain ⟨P, hlen, heq⟩ := makeG0_append_split (List.replicate 7 false)
    (listOfBits (witnesses128.getD i.val (0, 0)).1 (witnesses128.getD i.val (0, 0)).2)
  unfold L128
  rw [heq, List.length_take]
  have hge14 : 14 ≤ (P ++ makeG0 (listOfBits (witnesses128.getD i.val (0, 0)).1 (witnesses128.getD i.val (0, 0)).2)).length := by
    rw [List.length_append, hlen]; simp
  omega

theorem S128_len_and_even (i : Fin 128) : (S128 i).length % 2 = 0 ∧ (S128 i).length ≤ 24 := by
  have hok := witnesses128_ok i.val i.isLt
  unfold checkWitness at hok
  rw [Bool.and_eq_true] at hok
  have hd : (witnesses128.getD i.val (0, 0)).1 ≤ 12 := by simpa using hok.1
  unfold S128
  rw [length_makeG0, listOfBits_len]
  omega

theorem L128_even_false (i : Fin 128) (k : Nat) (hk : k < 7) :
    (L128 i).getD (2 * k) false = false := by
  have h := L128_append_S128 i
  have hget : (L128 i).getD (2 * k) false = (L128 i ++ S128 i).getD (2 * k) false := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [L128_len]; omega)]
  rw [hget, h, makeG0_even_bit _ k (by simp; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_replicate]
  simp [hk]

theorem L128_oddMask (i : Fin 128) : oddMaskNat 7 (bitsOfList (L128 i)) = i.val := by
  have hok := witnesses128_ok i.val i.isLt
  unfold checkWitness at hok
  rw [Bool.and_eq_true] at hok
  have hm : oddMaskNat 7 (makeG0Nat (7 + (witnesses128.getD i.val (0, 0)).1)
      ((witnesses128.getD i.val (0, 0)).2 <<< 7)) = i.val := by
    simpa using hok.2
  rw [makeG0Nat_eq_bitsOfList, listOfBits_shift_zero, ← L128_append_S128 i] at hm
  rw [← hm]
  apply Nat.eq_of_testBit_eq
  intro q
  by_cases hq : q < 7
  · rw [testBit_oddMaskNat 7 _ q hq, testBit_oddMaskNat 7 _ q hq,
        testBit_bitsOfList, testBit_bitsOfList,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [L128_len]; omega)]
  · have hge : ∀ (r q w : Nat), r ≤ q → (oddMaskNat r w).testBit q = false := by
      intro r
      induction r with
      | zero => intro _ _ _; simp [oddMaskNat]
      | succ r ihr =>
        intro q w hle
        cases q with
        | zero => omega
        | succ q' =>
          have hdiv : ((if w.testBit 1 then 1 else 0) + 2 * oddMaskNat r (w >>> 2)) / 2 =
              oddMaskNat r (w >>> 2) := by
            cases w.testBit 1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          dsimp only [oddMaskNat]
          rw [Nat.testBit_succ, hdiv]
          exact ihr q' (w >>> 2) (by omega)
    rw [hge 7 q _ (by omega), hge 7 q _ (by omega)]

/-- Exact `128 × 128` identity eastern-derivative matrix at cut `14`, horizon `N = 19`. -/
theorem delta128_identity (i j : Fin 128) : delta (L128 i ++ S128 j) = decide (i = j) := by
  apply right_corner_identity_matrix (r := 7) L128 S128 L128_len (fun a => (S128_len_and_even a).1)
  · intro a
    rw [L128_append_S128 a]
    exact makeG0_inG0 _
  · intro a b hab
    have hne : L128 a ≠ L128 b := by
      intro heq
      have := congrArg (fun l => oddMaskNat 7 (bitsOfList l)) heq
      rw [L128_oddMask a, L128_oddMask b] at this
      exact hab (Fin.ext this)
    exact exists_odd_rightmost_diff 7 (L128 a) (L128 b)
      (L128_len a) (L128_len b) (L128_even_false a) (L128_even_false b) hne

/-- The `128 × 128` identity triangular family at `r = 7` (cut `14`) and `N = 19` (length `≤ 39`). -/
def family128 : TriangularApexFamily 128 14 19 :=
  TriangularApexFamily.ofIdentity (r := 7) L128 S128 L128_len
    (fun j => (S128_len_and_even j).1)
    (fun j => by have := (S128_len_and_even j).2; omega)
    delta128_identity

/-- **Breaking the white-suffix barrier (`even_zero_shatters_white_cap_128`):** at cut `2r = 14`
and horizon `N = 19` (odd row length `≤ 39`), the white-suffix `F2`-rank cap is `N - r + 1 = 13`,
yet `family128` produces an exact `128 × 128` identity eastern-derivative matrix (`13 < 128`),
forcing `128 ≤ S` for DFAs/UFAs/parity-NFAs, `128 ≤ T.leaves` (`7 ≤ T.depth`) for two-way
communication protocols, and `11 ≤ S` for general NFAs. -/
theorem even_zero_shatters_white_cap_128 :
    (∀ i j : Fin 128, delta (L128 i ++ S128 j) = decide (i = j)) ∧
    (19 - 7 + 1 < 128) ∧
    (∀ S (A : DFA S), A.CorrectUpTo 19 → 128 ≤ S) ∧
    (∀ S (A : XorNFA S), A.CorrectUpTo 19 → 128 ≤ S) ∧
    (∀ S (U : UFA S 19), U.toNFA.RecognizesUpTo true 19 → 128 ≤ S) ∧
    (∀ S (A : NFA S), A.RecognizesUpTo true 19 → 11 ≤ S) ∧
    (∀ (T : CommTree (Fin 128) (Fin 128 × Bool)),
      (∀ i j,
        T.eval i (j, false) = apex (family128.L i ++ family128.R0 j) ∧
        T.eval i (j, true) = apex (family128.L i ++ family128.R1 j)) →
      128 ≤ T.leaves ∧ 7 ≤ T.depth) := by
  refine ⟨delta128_identity, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · intro S A hA; exact dfa_states_ge_of_triangular family128 A hA
  · intro S A hA; exact (ufa_and_xor_nfa_states_ge family128).1 S A hA
  · intro S U hU; exact (ufa_and_xor_nfa_states_ge family128).2 S U hU
  · intro S A hA
    have h := nfa_states_sq_ge family128 A hA
    by_cases hle : S ≤ 10
    · have : S * (S + 1) ≤ 10 * 11 := Nat.mul_le_mul hle (by omega)
      omega
    · omega
  · intro T hT
    obtain ⟨hL, hD⟩ := comm_tree_leaves_ge family128 T hT
    refine ⟨hL, ?_⟩
    by_cases hlt : T.depth ≤ 6
    · have : 2 ^ T.depth ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hlt
      omega
    · omega

end Ruliology.CellularAutomata.Rule30ApexModels
