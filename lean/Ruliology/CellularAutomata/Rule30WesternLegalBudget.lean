module

public import Std
public import Ruliology.CellularAutomata.Rule30WesternGateBudget

@[expose] public section

/-!
# Rule 30: the legal gate language caps the late west at rate `√1.303 ≈ 1.1415` per cell

`Rule30WesternGateBudget` reads the late western words of an eventually alternating singleton from one
parity bit and the site-`1` cells at white ticks. After the uniform-entry deadline those cells form a
word of `Rule30WesternReferences.GapBudget.Legal`, read from the automaton's start state
(`SeedBudget.late`). This file counts the legal words.

* `legalFrom`, `legal_prefix`: the finite words accepted by the `GapBudget` automaton from a state; every
  prefix of a `Legal` row is accepted from the start state.
* `weight`, `weight_check`: integer weights `v ≥ 27918` on the thirty states with
  `1000 * (A v) ≤ 1303 * v` componentwise, `A` the transition matrix, checked by the kernel. Hence
  `legal_count_le`: at most `v q / 27918 * 1.303^m` words of length `m` are accepted from `q`; from the
  start state the constant is `277332 / 27918 < 10`. (The spectral radius of `A`, computed numerically
  and not proved here, is `1.30297…`, so the rate `1.303` is close to optimal.)
* `late_count_le_legal`: under eventual alternation, from the deadline `T + 70` on, at most
  `(2 * 277332 / 27918) * 1.303^((n+1)/2) < 20 * 1.303^((n+1)/2)` distinct western words of length `n` occur, rate `√1.303 ≈ 1.1415` per
  cell, against `√2` in `Rule30WesternGateBudget.late_count_le_gate` and `2` for all words.
* `no_alternation_of_legal_dense`: exceeding this bound for some `n` after every age cutoff excludes an
  eventually alternating centre.

The hypothesis of the criterion is not proved here. None of these statements settles a prize problem.
-/

namespace Ruliology.CellularAutomata.Rule30WesternLegalBudget

open Ruliology.CellularAutomata Rule30Jen
open Rule30WesternForkBudget Rule30WesternGrowthBudget Rule30WesternGateBudget
open Rule30WesternReferences

local notation "west" => Rule30WesternReferences.Recurrent.west
local notation "AltCenter" => Ruliology.CellularAutomata.Rule30AlternatingArrivals.AltCenter
local notation "State" => Rule30WesternReferences.GapBudget.State
local notation "allowed" => Rule30WesternReferences.GapBudget.allowed
local notation "move" => Rule30WesternReferences.GapBudget.move

/-! ## Words accepted by the gap automaton -/

/-- The word is accepted by the `GapBudget` automaton started at `q`. -/
def legalFrom : State → List Bool → Bool
  | _, [] => true
  | q, b :: w => allowed q b && legalFrom (move q b) w

theorem legal_prefix (g : Nat → Bool) (h : GapBudget.Legal g) :
    ∀ m i, legalFrom (GapBudget.walk g i) ((List.range m).map (fun j => g (i+j))) = true := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih =>
    intro i
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have e : ((fun j => g (i+j)) ∘ Nat.succ) = fun j => g (i+1+j) := by
      funext j; simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega
    rw [e]
    simp only [legalFrom, Nat.add_zero, h i, Bool.true_and]
    exact ih (i+1)

/-- The number of words of length `m` accepted from `q`. -/
noncomputable def count (q : State) (m : Nat) : Nat := mass (build (legalFrom q) m)

theorem mass_build_and (c : Bool) (p : List Bool → Bool) (m : Nat) :
    mass (build (fun w => c && p w) m) = if c then mass (build p m) else 0 := by
  cases c with
  | true => simp
  | false => simpa using mass_build_eq_zero (p := fun _ => false) (n := m) (fun _ _ => rfl)

theorem count_zero (q : State) : count q 0 = 1 := by
  simp [count, build, legalFrom, mass]

theorem count_succ (q : State) (m : Nat) :
    count q (m+1) = (if allowed q false then count (move q false) m else 0) +
      (if allowed q true then count (move q true) m else 0) := by
  unfold count
  simp only [build, mass]
  rw [← mass_build_and, ← mass_build_and]
  rfl

/-! ## Kernel-checked weights -/

def weights : List Nat :=
  [277332, 246841, 207112, 155344, 87892, 114520, 149217, 102937, 83177, 80459,
   91490, 119209, 63837, 83177, 80459, 50948, 66382, 86494, 61751, 80459,
   27918, 36375, 47393, 61751, 80459, 104835, 136597, 86494, 61751, 80459]

def index (q : State) : Nat := q.1.val * 5 + q.2.val

def weight (q : State) : Nat := weights.getD (index q) 0

def state (i : Nat) : State := (⟨i / 5 % 6, Nat.mod_lt _ (by decide)⟩, ⟨i % 5, Nat.mod_lt _ (by decide)⟩)

theorem state_index (q : State) : state (index q) = q := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := q
  simp only [state, index, Prod.mk.injEq, Fin.mk.injEq]
  constructor <;> omega

/-- One step of the transition matrix, weighted. -/
def push (q : State) : Nat :=
  (if allowed q false then weight (move q false) else 0) +
    (if allowed q true then weight (move q true) else 0)

def check : Bool :=
  (List.range 30).all (fun i => decide (27918 ≤ weight (state i)) &&
    decide (1000 * push (state i) ≤ 1303 * weight (state i)))

theorem check_true : check = true := by decide +kernel

theorem weight_check (q : State) : 27918 ≤ weight q ∧ 1000 * push q ≤ 1303 * weight q := by
  have h := List.all_eq_true.mp check_true (index q) (List.mem_range.mpr (by
    obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := q; simp only [index]; omega))
  rw [state_index] at h
  simpa using h

/-- At most `weight q / 27918 * 1.303^m` words of length `m` are accepted from `q`. -/
theorem legal_count_le (m : Nat) : ∀ q, 27918 * 1000^m * count q m ≤ weight q * 1303^m := by
  induction m with
  | zero => intro q; simpa [count_zero] using (weight_check q).1
  | succ m ih =>
    intro q
    have bound (b : Bool) :
        27918 * 1000^m * (if allowed q b then count (move q b) m else 0) ≤
          (if allowed q b then weight (move q b) else 0) * 1303^m := by
      cases allowed q b
      · simp
      · simpa using ih (move q b)
    have h0 := bound false
    have h1 := bound true
    have w := (weight_check q).2
    unfold push at w
    rw [count_succ, Nat.pow_succ, Nat.pow_succ, ← Nat.mul_assoc 27918]
    generalize (if allowed q false then count (move q false) m else 0) = s0 at h0 ⊢
    generalize (if allowed q true then count (move q true) m else 0) = s1 at h1 ⊢
    generalize (if allowed q false then weight (move q false) else 0) = w0 at h0 w
    generalize (if allowed q true then weight (move q true) else 0) = w1 at h1 w
    generalize 27918 * 1000^m = X at h0 h1 ⊢
    generalize 1303^m = Y at h0 h1 ⊢
    calc X * 1000 * (s0 + s1) = 1000 * (X * s0 + X * s1) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm X 1000, Nat.mul_assoc, Nat.mul_assoc]
      _ ≤ 1000 * (w0 * Y + w1 * Y) := Nat.mul_le_mul_left _ (Nat.add_le_add h0 h1)
      _ = (1000 * (w0 + w1)) * Y := by rw [Nat.mul_assoc, Nat.add_mul]
      _ ≤ (1303 * weight q) * Y := Nat.mul_le_mul_right _ w
      _ = weight q * (Y * 1303) := by rw [Nat.mul_comm 1303, Nat.mul_assoc, Nat.mul_comm 1303]

/-! ## The seed -/

/-- Accepted codes: any parity bit, then a word accepted from the start state. -/
def legalCode : List Bool → Bool
  | [] => false
  | _ :: w => legalFrom (0, 0) w

theorem code_legal {T t n : Nat} (alt : AltCenter T) (ht : T+70 ≤ t) :
    legalCode (code T n t) = true := by
  obtain ⟨e, _, alte, leg⟩ := SeedBudget.late alt ht
  have off : e.val = offset T t := by
    have a := alte e.val
    simp only [shift, Nat.mod_eq_of_lt e.isLt, ne_eq, not_true_eq_false, decide_false] at a
    rw [centre_of_alt alt (by omega)] at a
    have b : (t + e.val - T) % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (t + e.val - T) with h | h
      · simp [h] at a
      · exact h
    have := e.isLt
    unfold offset; split <;> omega
  have p := legal_prefix _ leg ((n+1)/2) 0
  have e2 : (fun j => GapBudget.gate (shift cell t) e (0+j)) =
      fun i => cell (t + offset T t + 2*i) 1 := by
    funext j
    simp only [GapBudget.gate, shift]
    congr 1
    omega
  rw [e2] at p
  exact p

/-- Under eventual alternation, from the deadline on, at most `(2 * 277332 / 27918) * 1.303^((n+1)/2)`
western words of length `n` occur: rate `√1.303 ≈ 1.1415` per cell. -/
theorem late_count_le_legal {T A : Nat} (alt : AltCenter T) (hA : T+70 ≤ A) (n : Nat) :
    27918 * 1000^((n+1)/2) * lateCount A n ≤ 2 * 277332 * 1303^((n+1)/2) := by
  classical
  obtain ⟨L, nd, len, mem⟩ := lateCount_spec A n
  rw [← len]
  let age : List Bool → Nat := fun w =>
    if h : late A w = true then Classical.choose (late_iff.mp h) else 0
  have age_spec (w : List Bool) (h : late A w = true) :
      age w ≥ A ∧ ∀ j < w.length, w[j]? = some (west (age w) j) := by
    have := Classical.choose_spec (late_iff.mp h)
    simp only [age, h, ↓reduceDIte]
    exact this
  let m := (n+1)/2
  let K := (traces (build legalCode (m+1))).map Prod.fst
  have hK : K.length = count (0, 0) m + count (0, 0) m := by
    simp only [K, List.length_map, ← mass_traces, build, mass]
    rfl
  have inj : L.length ≤ K.length := by
    refine length_le_of_inj (fun w => code T n (age w)) L K nd ?_ ?_
    · intro x hx y hy e
      obtain ⟨lx, nx⟩ := mem x |>.mp hx
      obtain ⟨ly, ny⟩ := mem y |>.mp hy
      obtain ⟨ax, sx⟩ := age_spec x lx
      obtain ⟨ay, sy⟩ := age_spec y ly
      have w := west_of_code alt (by omega) (by omega) e
      apply List.ext_getElem?
      intro j
      by_cases hj : j < n
      · rw [sx j (by omega), sy j (by omega), w j hj]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · intro x hx
      obtain ⟨lx, _⟩ := mem x |>.mp hx
      obtain ⟨ax, _⟩ := age_spec x lx
      refine (words_exact _ _ _).mpr ⟨code_legal alt (by omega), ?_⟩
      rw [code_length, Nat.add_comm]
  have c := legal_count_le m (0, 0)
  have w0 : weight (0, 0) = 277332 := by decide
  rw [w0] at c
  calc 27918 * 1000^m * L.length ≤ 27918 * 1000^m * K.length := Nat.mul_le_mul_left _ inj
    _ = 2 * (27918 * 1000^m * count (0, 0) m) := by rw [hK, Nat.mul_add, Nat.two_mul]
    _ ≤ 2 * (277332 * 1303^m) := Nat.mul_le_mul_left _ c
    _ = 2 * 277332 * 1303^m := by rw [Nat.mul_assoc]

/-- More than `(2 * 277332 / 27918) * 1.303^((n+1)/2)` late western words of length `n`, for some `n` after
every age cutoff, exclude an eventually alternating centre. -/
theorem no_alternation_of_legal_dense
    (h : ∀ A, ∃ n, 2 * 277332 * 1303^((n+1)/2) < 27918 * 1000^((n+1)/2) * lateCount A n) :
    ¬ ∃ T, AltCenter T := by
  rintro ⟨T, alt⟩
  obtain ⟨n, hn⟩ := h (T+70)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hn (late_count_le_legal alt (Nat.le_refl _) n))

end Ruliology.CellularAutomata.Rule30WesternLegalBudget
