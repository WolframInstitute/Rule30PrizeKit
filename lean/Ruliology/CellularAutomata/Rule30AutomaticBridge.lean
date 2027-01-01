module

public import Ruliology.CellularAutomata.Rule30AutomaticColumns

/-!
# Eventually periodic sequences have a finite radix kernel

`Rule30AutomaticColumns.center_scan` turns two columns of finite base-`2` kernel into a machine
that computes the centre column in `bitLen n + 1` steps. The hypothesis there is about
automaticity; this module supplies the classical direction that connects it to the prize's
statements: an eventually periodic sequence is `b`-automatic, hence has a finite base-`b` kernel,
for every `b ≥ 2`.

* `eventuallyPeriodic_hasFiniteRadixKernel`: `EventuallyPeriodic f → HasFiniteRadixKernel b hb f`.
* `not_eventuallyPeriodic_of_not_hasFiniteRadixKernel`: the contrapositive.
* `problem1_of_not_hasFiniteRadixKernel`: for `center`, no finite base-`b` kernel for some
  `b ≥ 2` gives `Problem1`.
* `twoAutomaticColumns_iff`: two automatic columns, the right one at or east of column `c`, exist
  exactly when the columns `c - 1` and `c` are automatic. For `c = 0` this simplifies the hypothesis
  of `center_scan`.

It does not settle Problem 1, and the converse fails: `IsAutomatic` does not imply
`EventuallyPeriodic` (Thue-Morse, `Rule30TwoKernelCartier`). A finite binary kernel for `center`
would be compatible with Problem 1; only the failure of one is decisive.

Construction: below `T` the state is the time itself, and from `T` on it is the phase
`T + n % P`. The digit map `n ↦ n * b + d` then acts on the finite set `Fin (T + P)`, and the
output reads `f` on the head of the phase and `j ↦ f (j + T * P)` on its tail.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AutomaticBridge

open Ruliology.CellularAutomata Rule30Jen Rule30Prize
open Rule30AutomaticColumns
open Rule30UniversalRadixAutomaticity
open Rule30Problem3
open Rule30TwoKernelCartier

/-! ### Periodicity lemmas -/

/-- A sequence periodic with period `P` from `T` on is constant along `m ↦ m + q * P`. -/
theorem periodic_add_mul {f : Nat → Bool} {T P : Nat} (hper : ∀ t, T ≤ t → f (t + P) = f t)
    {m : Nat} (hm : T ≤ m) : ∀ q : Nat, f (m + q * P) = f m
  | 0 => by simp
  | q + 1 => by
    rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), periodic_add_mul hper hm q]

/-- Two times at or beyond `T` with the same residue modulo `P` carry the same value. -/
theorem eq_of_mod_eq {f : Nat → Bool} {T P : Nat} (hper : ∀ t, T ≤ t → f (t + P) = f t)
    {m m' : Nat} (hm : T ≤ m) (hm' : T ≤ m') (hmod : m % P = m' % P) : f m = f m' := by
  rcases Nat.le_total m m' with hle | hle
  · obtain ⟨q, hq⟩ : ∃ q, m' = m + q * P := by
      have hd : P ∣ m' - m := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm)
      obtain ⟨q, hq⟩ := hd
      exact ⟨q, by rw [Nat.mul_comm] at hq; omega⟩
    rw [hq, periodic_add_mul hper hm q]
  · obtain ⟨q, hq⟩ : ∃ q, m = m' + q * P := by
      have hd : P ∣ m - m' := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
      obtain ⟨q, hq⟩ := hd
      exact ⟨q, by rw [Nat.mul_comm] at hq; omega⟩
    rw [hq, periodic_add_mul hper hm' q]

/-- The residue of `n * b + d` modulo `P` depends only on the residue of `n`. -/
theorem mul_add_mod (n b d P : Nat) : (n * b + d) % P = (b * (n % P) + d) % P := by
  rw [Nat.mul_comm n b, Nat.add_mod (b * n) d P, Nat.add_mod (b * (n % P)) d P,
    Nat.mul_mod_mod b n P]

/-! ### The finite state set -/

/-- The phase of time `n`: the time itself below `T`, and `T + n % P` from `T` on. -/
def phase (T P n : Nat) : Nat := if n < T then n else T + n % P

theorem phase_lt {T P n : Nat} (hP : 0 < P) : phase T P n < T + P := by
  unfold phase
  by_cases h : n < T
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; have := Nat.mod_lt n hP; omega

theorem phase_of_lt {T P n : Nat} (h : n < T) : phase T P n = n := by
  unfold phase
  rw [ite_eq_left h]

theorem phase_of_le {T P n : Nat} (h : T ≤ n) : phase T P n = T + n % P := by
  unfold phase
  rw [ite_eq_right (by omega)]

/-- The digit transition on phases, as a natural number. -/
def phaseStep (T P b : Nat) (a d : Nat) : Nat :=
  if a < T then phase T P (a * b + d) else T + (b * (a - T) + d) % P

theorem phaseStep_lt {T P b : Nat} (hP : 0 < P) (a d : Nat) : phaseStep T P b a d < T + P := by
  unfold phaseStep
  by_cases h : a < T
  · rw [ite_eq_left h]; exact phase_lt hP
  · rw [ite_eq_right h]; have := Nat.mod_lt (b * (a - T) + d) hP; omega

/-- The digit transition on phases, as a map of the finite state set. -/
def phaseChild (T P b : Nat) (hP : 0 < P) (a : Fin (T + P)) (d : Nat) : Fin (T + P) :=
  ⟨phaseStep T P b (a : Nat) d, phaseStep_lt hP (a : Nat) d⟩

/-- The digit map commutes with the phase. -/
theorem phaseStep_spec {T P b : Nat} (hb : 2 ≤ b) (_hP : 0 < P) (n d : Nat) :
    phaseStep T P b (phase T P n) d = phase T P (n * b + d) := by
  unfold phaseStep
  by_cases hn : n < T
  · rw [phase_of_lt hn, ite_eq_left hn]
  · have hT : T ≤ n := Nat.le_of_not_lt hn
    have hp : phase T P n = T + n % P := phase_of_le hT
    have hbig : T ≤ n * b + d := by
      have h1 : n * 2 ≤ n * b := Nat.mul_le_mul_left n hb
      omega
    rw [hp, ite_eq_right (by omega), phase_of_le hbig]
    congr 1
    rw [show T + n % P - T = n % P by omega, mul_add_mod n b d P]

/-- The digit map commutes with the phase, on the finite state set. -/
theorem phaseChild_spec {T P b : Nat} (hb : 2 ≤ b) (hP : 0 < P) (n d : Nat) :
    (⟨phase T P (n * b + d), phase_lt hP⟩ : Fin (T + P)) =
      phaseChild T P b hP ⟨phase T P n, phase_lt hP⟩ d := by
  apply Fin.ext
  exact (phaseStep_spec hb hP n d).symm

/-- The output read off a phase: `f` itself below `T`, and the `T * P` shift from `T` on. -/
def phaseOut (T P : Nat) (f : Nat → Bool) (a : Nat) : Bool :=
  if a < T then f a else f (a - T + T * P)

/-- An eventually periodic sequence is automatic in the kit's `Word` sense. -/
theorem eventuallyPeriodic_automatic {b : Nat} (hb : 2 ≤ b) {f : Nat → Bool}
    (h : EventuallyPeriodic f) : Automatic b f := by
  obtain ⟨T, P, hP, hper⟩ := h
  have hTP : 0 < T + P := by omega
  let u : Word b (Fin (T + P)) :=
    ⟨fun n => ⟨phase T P n, phase_lt hP⟩, fun d a => phaseChild T P b hP a d,
      fun n d _ => phaseChild_spec hb hP n d⟩
  refine ⟨Fin (T + P), ⟨⟨0, hTP⟩, List.finRange _, List.mem_finRange⟩, u,
    fun a => phaseOut T P f (a : Nat), fun n => ?_⟩
  show f n = phaseOut T P f (phase T P n)
  by_cases hn : n < T
  · unfold phaseOut
    rw [phase_of_lt hn, ite_eq_left hn]
  · have hT : T ≤ n := Nat.le_of_not_lt hn
    have hle : T ≤ n % P + T * P :=
      Nat.le_trans (Nat.le_mul_of_pos_right T hP) (Nat.le_add_left (T * P) (n % P))
    have hmod : n % P = (n % P + T * P) % P := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
    have hshift : f n = f (n % P + T * P) := eq_of_mod_eq hper hT hle hmod
    unfold phaseOut
    rw [phase_of_le hT, ite_eq_right (by omega)]
    have hsub : T + n % P - T = n % P := by omega
    rw [hsub]
    exact hshift

/-- **Every eventually periodic sequence has a finite base-`b` kernel**, `b ≥ 2`. -/
theorem eventuallyPeriodic_hasFiniteRadixKernel {b : Nat} (hb : 2 ≤ b) {f : Nat → Bool}
    (h : EventuallyPeriodic f) : HasFiniteRadixKernel b hb f :=
  (kernel_iff hb).mpr (eventuallyPeriodic_automatic hb h)

/-- **Contrapositive.** A sequence with no finite base-`b` kernel is not eventually periodic. -/
theorem not_eventuallyPeriodic_of_not_hasFiniteRadixKernel {b : Nat} (hb : 2 ≤ b)
    {f : Nat → Bool} (h : ¬ HasFiniteRadixKernel b hb f) : ¬ EventuallyPeriodic f :=
  fun hep => h (eventuallyPeriodic_hasFiniteRadixKernel hb hep)

/-- **The centre column.** No finite base-`b` kernel (`b ≥ 2`) for `center` gives `Problem1`. -/
theorem problem1_of_not_hasFiniteRadixKernel {b : Nat} (hb : 2 ≤ b)
    (h : ¬ HasFiniteRadixKernel b hb center) : Problem1 :=
  not_eventuallyPeriodic_of_not_hasFiniteRadixKernel hb h

/-! ### Two automatic columns -/

/-- **Two automatic columns and a pair of neighbors.** Let `X` be any evolution of Rule 30, `b ≥ 2`
and `c` a column. Some two columns `i < j` with `c ≤ j` have a finite base-`b` kernel exactly when
the columns `c - 1` and `c` have one: such a pair passes the kernel to every column up to `j`
(`Rule30AutomaticColumns.columns`). For the single black cell, `b = 2` and `c = 0` the left side is
the hypothesis of `Rule30AutomaticColumns.center_scan`. -/
theorem twoAutomaticColumns_iff {X : Nat → Int → Bool} (evol : Evolves X) {b : Nat} (hb : 2 ≤ b)
    (c : Int) :
    (∃ i j : Int, i < j ∧ c ≤ j ∧ HasFiniteRadixKernel b hb (fun t => X t i) ∧
        HasFiniteRadixKernel b hb (fun t => X t j)) ↔
      HasFiniteRadixKernel b hb (fun t => X t (c - 1)) ∧ HasFiniteRadixKernel b hb (fun t => X t c) := by
  constructor
  · rintro ⟨i, j, ij, reach, hi, hj⟩
    exact ⟨columns evol hb ij (by omega) hi hj, columns evol hb ij reach hi hj⟩
  · rintro ⟨h1, h0⟩
    exact ⟨c - 1, c, by omega, Int.le_refl c, h1, h0⟩

end Ruliology.CellularAutomata.Rule30AutomaticBridge
