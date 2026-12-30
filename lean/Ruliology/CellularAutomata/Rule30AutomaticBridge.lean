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
* `problem1_of_not_hasFiniteRadixKernel`: for `center`, no finite binary kernel gives `Problem1`.

It does not settle Problem 1, and the converse fails: `IsAutomatic` does not imply
`EventuallyPeriodic` (Thue-Morse, `Rule30TwoKernelCartier`). A finite binary kernel for `center`
would be compatible with Problem 1; only the failure of one is decisive.

The second half turns a finite binary kernel into a machine, and gives the hierarchy consequence in
the literal form of Problem 3. The hierarchy itself is already in the kit, in the stronger
`n^o(1)` form: `Rule30Problem3Bounds.problem1_of_problem3Robust` proves `Problem3Robust → Problem1`,
whose classical contrapositive is "an eventually periodic centre refutes `Problem3Robust`", and it
proves it directly from the periodicity through `lsbPeriodicMachine`. The route here reaches the
same machine through the automaticity bridge; it stops at the literal `Problem3` because the
`n^o(1)` form needs `Rule30Problem3Bounds.exists_bitLen_succ_pow_le`, and that module does not
build in a 2 GB sandbox (`Rule30BlackRuns` is killed with exit 137). None of this is progress on
Problem 1 or Problem 3.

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

/-- **Contrapositive.** A sequence with no finite binary kernel is not eventually periodic. -/
theorem not_eventuallyPeriodic_of_not_hasFiniteRadixKernel {f : Nat → Bool}
    (h : ¬ HasFiniteRadixKernel 2 (by decide) f) : ¬ EventuallyPeriodic f :=
  fun hep => h (eventuallyPeriodic_hasFiniteRadixKernel (by decide) hep)

/-- **The centre column.** No finite binary kernel for `center` gives `Problem1`. -/
theorem problem1_of_not_hasFiniteRadixKernel
    (h : ¬ HasFiniteRadixKernel 2 (by decide) center) : Problem1 :=
  not_eventuallyPeriodic_of_not_hasFiniteRadixKernel h

/-- The same statement spelled out: no finite binary kernel for `center` means the centre column
is not eventually periodic. -/
theorem center_not_eventually_periodic_of_not_hasFiniteRadixKernel
    (h : ¬ HasFiniteRadixKernel 2 (by decide) center) : ¬ EventuallyPeriodic center :=
  problem1_of_not_hasFiniteRadixKernel h


/-! ### A machine from a binary kernel, and the hierarchy consequence -/

/-- `bitLen n ≤ n`: the binary length never exceeds the number itself. -/
theorem bitLen_le_self (n : Nat) : bitLen n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [bitLen]
    | m + 1 =>
      have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := by rw [bitLen]
      have h := ih ((m + 1) / 2) (by omega)
      omega

/-- **A finite binary kernel gives a three-symbol one-tape machine in `bitLen n + 1` steps.**
This is the composition that makes the hypothesis of `center_scan` bite: the Cobham-Cartier
equivalence turns the kernel into an LSB automaton, and the kit's compiler turns that into a
machine. -/
theorem computes_of_hasFiniteRadixKernel {f : Nat → Bool}
    (h : HasFiniteRadixKernel 2 (by decide) f) :
    ∃ M : Machine, M.s = 0 ∧ Computes M f (fun n => bitLen n + 1) := by
  have hcl : HasFiniteCartierClosure f := cartier_of_binary_kernel h
  obtain ⟨A, hA⟩ := (cobham_lsb_automatic_iff_finite_two_kernel f).1.mpr hcl
  refine ⟨lsbAutoMachine A, rfl, fun n => ?_⟩
  rw [← hA n]
  exact (lsb_automaton_turing_compiler_and_strict_separation.1 A) n

/-- The centre column's machine, from periodicity, through the bridge. -/
theorem exists_computes_center_of_eventuallyPeriodic (h : EventuallyPeriodic center) :
    ∃ M : Machine, M.s = 0 ∧ Computes M center (fun n => bitLen n + 1) :=
  computes_of_hasFiniteRadixKernel (eventuallyPeriodic_hasFiniteRadixKernel (by decide) h)

/-- **The hierarchy, in the literal form of Problem 3.** An eventually periodic centre column
would be computed by a three-symbol one-tape machine in `bitLen n + 1 ≤ n + 1` steps, so `Problem3`
(no machine in `C * (n + 1)` steps) would fail.

This is the contrapositive of the kit's `Rule30Problem3Bounds.problem1_of_problem3Robust`, which
states the same implication in the stronger `n^o(1)` form and proves it directly from the
periodicity. The content added here is only the route: the machine is built through the
automaticity bridge rather than from the period. It is not progress on Problem 3, and it is not
progress on Problem 1. -/
theorem not_problem3_of_eventuallyPeriodic (h : EventuallyPeriodic center) : ¬ Problem3 := by
  obtain ⟨M, _hs, hcomp⟩ := exists_computes_center_of_eventuallyPeriodic h
  intro h3
  refine h3 ⟨M, 1, hcomp.mono (fun n => ?_)⟩
  have := bitLen_le_self n
  omega

/-- Problem 1's negation refutes Problem 3, in the literal form. The `n^o(1)` form of the same
statement is `Rule30Problem3Bounds.problem1_of_problem3Robust`. -/
theorem not_problem3_of_not_problem1 (h : ¬ Problem1) : ¬ Problem3 :=
  not_problem3_of_eventuallyPeriodic (Classical.byContradiction h)

end Ruliology.CellularAutomata.Rule30AutomaticBridge
