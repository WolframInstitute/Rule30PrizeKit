module

public import Ruliology.CellularAutomata.Rule30DualSectionArithmetic
public import Ruliology.CellularAutomata.Rule30ClockBirthDemodulation
public import Ruliology.CellularAutomata.Rule30Diagonals

/-!
# Homogeneous normalized-section cascade on `Rule30ClockBirthDemodulation.march`

Connects the moving right-edge Rule 30 map `Rule30ClockBirthDemodulation.march`
to the positive automaton-group section dynamics of
`Rule30AutomatonGroupFractal` (via `Rule30DualSectionArithmetic.advance` and
`Rule30AutomatonGroupFractal.genOfPair`):

- Each layer `j` of the staggered coordinate chart `chart x j` tracks the
  adjacent pair `(march^[j] x (2*j+1), march^[j] x (2*j+2))`, which acts as the
  two-bit carry pair updated by `advance (genOfPair upstream.2 upstream.1)`
  (`chart_conjugates`).
- `row_bit_difference`, `flat_bijective`, `chart_agreement_iff`,
  `chart_surjective`: `chart` is a triangular, bijective coordinate change with
  unit diagonal coefficient at every iterate.
- `cascadeRun_chart`, `slanted_readout`, `center_odd`, `center_even`: iterating
  `cascadeStep` from the all-false carry sequence reads the singleton
  right-moving diagonals `R (2*j+1) (s+j)` and `R (2*j+2) (s+j)` and every odd
  and even `Rule30Prize.center` cell.

Partial structural result; no prize problem is claimed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30StaggeredCascade

set_option autoImplicit false

open Rule30Diagonals (R R_zero R_one_succ R_step center_eq_R)
open Rule30AutomatonGroupFractal (State genOfPair)
open Rule30ClockBirthDemodulation (march)
open Rule30DualSectionArithmetic (advance)

abbrev Tape := Nat → Bool
abbrev Carries := Nat → Bool × Bool

/-- Iterates of `Rule30ClockBirthDemodulation.march`. -/
def marchIter (x : Tape) : Nat → Tape
  | 0 => x
  | t + 1 => march (marchIter x t)

private theorem marchIter_shift (x : Tape) (t : Nat) : marchIter (march x) t = marchIter x (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change march (marchIter (march x) t) = march (marchIter x (t + 1))
    rw [ih]

/-- Staggered carry chart reading pairs `(2j+1, 2j+2)` at iterate `j`. -/
def chart (x : Tape) (j : Nat) : Bool × Bool :=
  (marchIter x j (2 * j + 1), marchIter x j (2 * j + 2))

/-- Homogeneous section-carry cascade driven by `Rule30AutomatonGroupFractal.genOfPair`. -/
def cascadeStep (s : Carries) : Carries
  | 0 => advance .c (s 0).1 (s 0).2
  | j + 1 =>
      let upstream := cascadeStep s j
      advance (genOfPair upstream.2 upstream.1) (s (j + 1)).1 (s (j + 1)).2

private theorem advance_genOfPair (p q u v : Bool) :
    advance (genOfPair v u) p q = (p ^^ (u || v), q ^^ (p || v)) := by
  cases u <;> cases v <;> rfl

/-- Exact conjugacy between `Rule30ClockBirthDemodulation.march` on odd-edged
tapes and `cascadeStep` on carries. -/
theorem chart_conjugates (x : Tape) (odd : x 0 = true) :
    chart (march x) = cascadeStep (chart x) := by
  funext j
  induction j with
  | zero =>
    simp [chart, marchIter, march, cascadeStep, advance,
      Rule30AutomatonGroupFractal.swaps, Rule30DualSectionArithmetic.heavy, odd]
  | succ j ih =>
    rw [cascadeStep, ← ih, advance_genOfPair]
    simp only [chart, marchIter_shift]
    change (march (marchIter x (j + 1)) (2 * (j + 1) + 1),
            march (marchIter x (j + 1)) (2 * (j + 1) + 2)) = _
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
        show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega]
    simp only [march]
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega,
        show 2 * j + 2 + 1 = 2 * j + 1 + 2 by omega]
    rw [Bool.or_comm (marchIter x (j + 1) (2 * j + 2)) (marchIter x (j + 1) (2 * j + 1))]

private theorem xor_cancel_right : ∀ a b : Bool, ((a ^^ b) ^^ b) = a := by decide
private theorem xor_eq_false : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
private theorem xor_both : ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c)) = (a ^^ b) := by decide
private theorem xor_swap : ∀ a b c d : Bool,
    (a ^^ b) = (c ^^ d) → (a ^^ c) = (b ^^ d) := by decide
private theorem xor_cancel_offset : ∀ a b : Bool, (a ^^ (b ^^ a)) = b := by decide

/-- The diagonal coefficient of every iterate is one: the same perturbation
of the top bit persists under equal lower inputs. -/
theorem row_bit_difference (t i : Nat) (x y : Tape)
    (agreement : ∀ k < i, x k = y k) :
    (marchIter x t i ^^ marchIter y t i) = (x i ^^ y i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have lower (k : Nat) (hk : k < i) : marchIter x t k = marchIter y t k := by
      have h := ih k (fun j hj => agreement j (by omega))
      rw [agreement k hk] at h
      exact xor_eq_false _ _ (h.trans (by cases y k <;> rfl))
    have top := ih i agreement
    cases i with
    | zero => exact top
    | succ i =>
      cases i with
      | zero =>
        change ((marchIter x t 1 ^^ marchIter x t 0) ^^ (marchIter y t 1 ^^ marchIter y t 0)) = _
        rw [lower 0 (by omega), xor_both]
        exact top
      | succ i =>
        change ((marchIter x t (i + 2) ^^ (marchIter x t (i + 1) || marchIter x t i)) ^^
          (marchIter y t (i + 2) ^^ (marchIter y t (i + 1) || marchIter y t i))) = _
        rw [lower i (by omega), lower (i + 1) (by omega), xor_both]
        exact top

/-- The chart's flattened bit zero is the fixed edge. Bits `2j+1` and `2j+2`
are the pair at layer `j`. -/
def flat (x : Tape) (i : Nat) : Bool := marchIter x ((i - 1) / 2) i

theorem flat_odd (x : Tape) (j : Nat) : flat x (2 * j + 1) = (chart x j).1 := by
  simp only [flat, chart]
  rw [show (2 * j + 1 - 1) / 2 = j by omega]

theorem flat_even (x : Tape) (j : Nat) : flat x (2 * j + 2) = (chart x j).2 := by
  simp only [flat, chart]
  rw [show (2 * j + 2 - 1) / 2 = j by omega]

def offset (x : Tape) (i : Nat) : Bool := flat x i ^^ x i

private theorem offset_eq {x y : Tape} {i : Nat} (agreement : ∀ k < i, x k = y k) :
    offset x i = offset y i := by
  have diff := row_bit_difference ((i - 1) / 2) i x y agreement
  change (flat x i ^^ flat y i) = (x i ^^ y i) at diff
  exact xor_swap _ _ _ _ diff

def decode (y : Tape) (i : Nat) : Bool :=
  y i ^^ offset (fun j => if _h : j < i then decode y j else false) i
termination_by i

theorem flat_decode (y : Tape) : flat (decode y) = y := by
  funext i
  have agreed : offset (fun j => if j < i then decode y j else false) i =
      offset (decode y) i := offset_eq (fun j hj => ite_eq_left hj)
  have formula : decode y i = (y i ^^ offset (decode y) i) := by
    exact (decode.eq_1 y i).trans (congrArg (fun o => y i ^^ o) agreed)
  have cancel : (decode y i ^^ offset (decode y) i) = flat (decode y) i := by
    exact xor_cancel_offset _ _
  calc
    flat (decode y) i = (decode y i ^^ offset (decode y) i) := cancel.symm
    _ = y i := by rw [formula, xor_cancel_right]

theorem flat_agreement_iff (x y : Tape) (n : Nat) :
    (∀ i < n, flat x i = flat y i) ↔ (∀ i < n, x i = y i) := by
  constructor
  · intro same i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have diff := row_bit_difference ((i - 1) / 2) i x y (fun j hj => ih j hj (by omega))
      change (flat x i ^^ flat y i) = (x i ^^ y i) at diff
      rw [same i hi] at diff
      exact xor_eq_false _ _ (diff.symm.trans (by cases flat y i <;> rfl))
  · intro same i hi
    have diff := row_bit_difference ((i - 1) / 2) i x y (fun j hj => same j (by omega))
    change (flat x i ^^ flat y i) = (x i ^^ y i) at diff
    rw [same i hi] at diff
    exact xor_eq_false _ _ (diff.trans (by cases y i <;> rfl))

theorem flat_bijective : (∀ x y, flat x = flat y → x = y) ∧ (∀ y, ∃ x, flat x = y) := by
  refine ⟨?_, fun y => ⟨decode y, flat_decode y⟩⟩
  intro x y heq
  funext i
  exact (flat_agreement_iff x y (i + 1)).mp (fun j _ => congrFun heq j) i (by omega)

/-- Each finite layer prefix is a bijective code of the same number of
right-edge bits, once the leading black bit is fixed. -/
theorem chart_agreement_iff (x y : Tape) (hx : x 0 = true) (hy : y 0 = true) (k : Nat) :
    (∀ j < k, chart x j = chart y j) ↔ (∀ i < 2 * k + 1, x i = y i) := by
  rw [← flat_agreement_iff]
  constructor
  · intro eq i hi
    by_cases zero : i = 0
    · subst i
      simpa [flat, marchIter] using hx.trans hy.symm
    · by_cases odd : i % 2 = 1
      · have idx : i = 2 * ((i - 1) / 2) + 1 := by omega
        have pair := eq ((i - 1) / 2) (by omega)
        calc
          flat x i = (chart x ((i - 1) / 2)).1 :=
            (congrArg (flat x) idx).trans (flat_odd x _)
          _ = (chart y ((i - 1) / 2)).1 := congrArg Prod.fst pair
          _ = flat y i :=
            ((congrArg (flat y) idx).trans (flat_odd y _)).symm
      · have idx : i = 2 * ((i - 2) / 2) + 2 := by omega
        have pair := eq ((i - 2) / 2) (by omega)
        calc
          flat x i = (chart x ((i - 2) / 2)).2 :=
            (congrArg (flat x) idx).trans (flat_even x _)
          _ = (chart y ((i - 2) / 2)).2 := congrArg Prod.snd pair
          _ = flat y i :=
            ((congrArg (flat y) idx).trans (flat_even y _)).symm
  · intro eq j hj
    apply Prod.ext
    · rw [← flat_odd, ← flat_odd]
      exact eq (2 * j + 1) (by omega)
    · rw [← flat_even, ← flat_even]
      exact eq (2 * j + 2) (by omega)

theorem chart_surjective (s : Carries) : ∃ x, x 0 = true ∧ chart x = s := by
  let target : Tape := fun i =>
    if i = 0 then true else if i % 2 = 1 then (s ((i - 1) / 2)).1 else (s ((i - 2) / 2)).2
  have inv := flat_decode target
  refine ⟨decode target, ?_, ?_⟩
  · have zero := congrFun inv 0
    change decode target 0 = target 0 at zero
    exact zero
  · funext j
    apply Prod.ext
    · rw [← flat_odd, inv]
      change target (2 * j + 1) = _
      simp [target, show (2 * j + 1) % 2 = 1 by omega]
    · rw [← flat_even, inv]
      change target (2 * j + 2) = _
      simp [target]

/-- Singleton initial right-edge tape (black at depth 0, white beyond). -/
def singletonTape : Tape := fun i => i == 0

private theorem singletonTape_marchIter (t : Nat) : marchIter singletonTape t = fun j => R j t := by
  induction t with
  | zero =>
    funext j
    cases j with
    | zero => rfl
    | succ j =>
      simp [marchIter, singletonTape, R, Rule30Jen.cell]
      omega
  | succ t ih =>
    rw [marchIter, ih]
    funext j
    cases j with
    | zero => simp [march, R_zero]
    | succ j =>
      cases j with
      | zero =>
        change (R 1 t ^^ R 0 t) = R 1 (t + 1)
        rw [R_zero, R_one_succ]
        cases R 1 t <;> rfl
      | succ j =>
        change (R (j + 2) t ^^ (R (j + 1) t || R j t)) = R (j + 2) (t + 1)
        rw [R_step]

private theorem singletonTape_support (t i : Nat) (outside : 2 * t < i) :
    marchIter singletonTape t i = false := by
  induction t generalizing i with
  | zero => simp [marchIter, singletonTape, show i ≠ 0 by omega]
  | succ t ih =>
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    simp [marchIter, march, ih j (by omega), ih (j + 1) (by omega), ih (j + 2) (by omega)]

/-- Iterated section-carry cascade starting from the all-false carry sequence. -/
def cascadeRun : Nat → Carries
  | 0 => fun _ => (false, false)
  | t + 1 => cascadeStep (cascadeRun t)

theorem cascadeRun_chart (t : Nat) : cascadeRun t = chart (marchIter singletonTape t) := by
  induction t with
  | zero =>
    funext j
    simp [cascadeRun, marchIter, chart, singletonTape_support j (2 * j + 1) (by omega),
      singletonTape_support j (2 * j + 2) (by omega)]
  | succ t ih =>
    rw [cascadeRun, ih, marchIter, chart_conjugates]
    rw [singletonTape_marchIter]
    exact R_zero t

private theorem marchIter_add (x : Tape) (s t : Nat) :
    marchIter (marchIter x s) t = marchIter x (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [marchIter, ih, Nat.add_succ, marchIter]

theorem slanted_readout (s j : Nat) :
    cascadeRun s j = (R (2 * j + 1) (s + j), R (2 * j + 2) (s + j)) := by
  rw [cascadeRun_chart]
  unfold chart
  rw [marchIter_add, singletonTape_marchIter]

theorem center_odd (j : Nat) : (cascadeRun (j + 1) j).1 = Rule30Prize.center (2 * j + 1) := by
  rw [slanted_readout]
  change R (2 * j + 1) (j + 1 + j) = Rule30Jen.cell (2 * j + 1) 0
  rw [show j + 1 + j = 2 * j + 1 by omega, center_eq_R]

theorem center_even (j : Nat) : (cascadeRun (j + 2) j).2 = Rule30Prize.center (2 * j + 2) := by
  rw [slanted_readout]
  change R (2 * j + 2) (j + 2 + j) = Rule30Jen.cell (2 * j + 2) 0
  rw [show j + 2 + j = 2 * j + 2 by omega, center_eq_R]

end Ruliology.CellularAutomata.Rule30StaggeredCascade
