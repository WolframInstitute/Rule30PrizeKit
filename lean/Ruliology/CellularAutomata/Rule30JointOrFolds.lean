module

public import Ruliology.CellularAutomata.Rule30UnbalancedMirror

/-!
# Four OR folds beside a repeating column never repeat together

Let column `i` of a configuration with a leftmost black cell be eventually periodic, with any period. The right side is arbitrary. For
every `b ≥ 2` at least one of the four ORs of a cell at `i - b` or `i - b + 1` with a cell at `i + b` or `i + b - 1` is not eventually
periodic (`four_ors`).

For the XOR of a mirrored pair, `Rule30MirrorPairs.mirror_discrepancy` shows for the single black cell that the distances 1 to 4 do not
repeat together, with no condition on the column. An OR hides the right cell where the left cell is black.

**Proof.** For every clock there are late ticks `u`, `v` of equal phase with equal cells `i - n, …, i + n`, but different cells `i + n`
one tick later (`crossing`): otherwise this strip would run on its own and become periodic, against Jen's theorem. Take `n = b - 1` and
the common period of the four ORs. The cells `i + b` differ and the cells `i + b - 1` are white. So the ORs need black cells at
`i - b + 1` and, as the OR of `i - b` and `i + b - 1` shows the cell `i - b`, also at `i - b`. Then the rule makes the cell
`i - b + 1` white at the next tick, and its OR with `i + b - 1` shows the difference.

**Limits.** No repeating column is excluded, and it stays open which of the four does not repeat.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30JointOrFolds
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30UnbalancedMirror

/-- Finitely many eventually periodic sequences have a common period. -/
theorem common : ∀ L : List (Nat → Bool), (∀ f ∈ L, EventuallyPeriodic f) →
    ∃ T q, 0 < q ∧ ∀ f ∈ L, ∀ t, T ≤ t → f (t + q) = f t
  | [], _ => ⟨0, 1, by decide, fun _ h => by cases h⟩
  | g :: L, h => by
    obtain ⟨T, p, hp, a⟩ := h g (by simp)
    obtain ⟨S, q, hq, b⟩ := common L fun f m => h f (by simp [m])
    refine ⟨max T S, p * q, Nat.mul_pos hp hq, fun f m t ht => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · rw [Nat.mul_comm]; exact periodic_mul a q t (by omega)
    · exact periodic_mul (b f m) p t (by omega)

/-- Ticks of equal phase have equal values. -/
theorem same_phase {f : Nat → Bool} {T q u v : Nat} (h : ∀ t, T ≤ t → f (t + q) = f t) (hu : T ≤ u) (hv : T ≤ v) (m : u % q = v % q) :
    f u = f v := by
  have up : ∀ {a b}, T ≤ a → a ≤ b → a % q = b % q → f b = f a := fun {a b} ha hab e => by
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e.symm)
    rw [show b = a + c * q by rw [Nat.mul_comm]; omega]
    exact periodic_mul h c a ha
  rcases Nat.le_total u v with l | l
  · exact (up hu l m).symm
  · exact up hv l m.symm

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **Crossings.** Beside an eventually periodic column and for every clock `q` there are late ticks of equal phase with equal cells
`i - n, …, i + n` and different cells `i + n` one tick later. -/
theorem crossing (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (n : Nat) (hn : 1 ≤ n) (T q : Nat) (hq : 0 < q) :
    ∃ u v, T ≤ u ∧ T ≤ v ∧ u % q = v % q ∧ (∀ p, i - n ≤ p → p ≤ i + n → evol x u p = evol x v p) ∧
      evol x (u + 1) (i + n) ≠ evol x (v + 1) (i + n) := by
  refine Classical.byContradiction fun no => ?_
  have next : ∀ u v, T ≤ u → T ≤ v → u % q = v % q → (∀ p, i - n ≤ p → p ≤ i + n → evol x u p = evol x v p) →
      evol x (u + 1) (i + n) = evol x (v + 1) (i + n) := fun u v hu hv m e =>
    Classical.byContradiction fun d => no ⟨u, v, hu, hv, m, e, d⟩
  obtain ⟨S, P, hP, per⟩ := hc
  obtain ⟨N, hN⟩ : ∃ N, N = max S T := ⟨_, rfl⟩
  have hPq : 0 < P * q := Nat.mul_pos hP hq
  obtain ⟨j, k, hjk, -, he⟩ := Rule30Jen.pigeonhole (2 * n)
    (fun m => (List.range (2 * n)).map fun r : Nat => evol x (N + m * (P * q)) (i - n + 1 + r)) (fun m => by simp)
  obtain ⟨u, hu⟩ : ∃ u, u = N + j * (P * q) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = (k - j) * (P * q) := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ Nat.mul_pos (by omega) hPq
  have huL : N + k * (P * q) = u + L := by rw [hu, hL, Nat.add_assoc, ← Nat.add_mul]; congr 2; omega
  have hNu : N ≤ u := hu ▸ Nat.le_add_right _ _
  have column : ∀ t, N ≤ t → evol x (t + L) i = evol x t i := fun t ht => by
    have := periodic_mul (f := fun t => evol x t i) per ((k - j) * q) t (by omega)
    rwa [show (k - j) * q * P = L by rw [hL, Nat.mul_assoc, Nat.mul_comm q P]] at this
  have phase : ∀ t, (t + L) % q = t % q := fun t => by
    rw [hL, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
  have closed : ∀ t, N ≤ t → (∀ p, i - n < p → p ≤ i + n → evol x (t + L) p = evol x t p) →
      ∀ p, i - n ≤ p → p ≤ i + n → evol x (t + L) p = evol x t p := fun t ht strip p h1 h2 => by
    by_cases e : p = i - n
    · subst e
      exact peel n (fun r => by rw [show t + L + r = t + r + L by omega]; exact column _ (by omega)) strip
    · exact strip p (by omega) h2
  have all : ∀ r, ∀ p, i - n < p → p ≤ i + n → evol x (u + r + L) p = evol x (u + r) p := fun r => by
    induction r with
    | zero =>
      intro p h1 h2
      have := congrArg (fun l => l.getD (p - (i - n + 1)).toNat false) he
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show (p - (i - n + 1)).toNat < 2 * n by omega),
        Option.map_some, Option.getD_some] at this
      rw [show i - (n : Int) + 1 + (((p - (i - n + 1)).toNat : Nat) : Int) = p by omega, huL, ← hu] at this
      exact this.symm
    | succ r ih =>
      have w := closed (u + r) (by omega) ih
      intro p h1 h2
      rw [show u + (r + 1) + L = u + r + L + 1 by omega, show u + (r + 1) = u + r + 1 by omega]
      by_cases e : p = i + n
      · subst e; exact next _ _ (by omega) (by omega) (phase _) w
      · show rule (evol x (u + r + L) (p - 1)) (evol x (u + r + L) p) (evol x (u + r + L) (p + 1)) =
          rule (evol x (u + r) (p - 1)) (evol x (u + r) p) (evol x (u + r) (p + 1))
        rw [w (p - 1) (by omega) (by omega), w p (by omega) (by omega), w (p + 1) (by omega) (by omega)]
  refine not_adjacent hlo hzero i ⟨S, P, hP, per⟩ ⟨u, L, hL0, fun t ht => ?_⟩
  have := all (t - u) (i + 1) (by omega) (by omega)
  rwa [show u + (t - u) = t by omega] at this

/-- **Four ORs.** Beside an eventually periodic column, for `b ≥ 2`, the ORs of a cell at `i - b` or `i - b + 1` with a cell at
`i + b` or `i + b - 1` are not all eventually periodic. -/
theorem four_ors (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (b : Nat) (hb : 2 ≤ b) :
    ¬ ((EventuallyPeriodic fun t => evol x t (i - b) || evol x t (i + b)) ∧
      (EventuallyPeriodic fun t => evol x t (i - b + 1) || evol x t (i + b)) ∧
      (EventuallyPeriodic fun t => evol x t (i - b) || evol x t (i + b - 1)) ∧
      EventuallyPeriodic fun t => evol x t (i - b + 1) || evol x t (i + b - 1)) := by
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨T, q, hq, h⟩ := common _ (List.forall_mem_cons.mpr ⟨h1, List.forall_mem_cons.mpr ⟨h2, List.forall_mem_cons.mpr
    ⟨h3, List.forall_mem_cons.mpr ⟨h4, List.forall_mem_nil _⟩⟩⟩⟩)
  simp only [List.forall_mem_cons] at h
  obtain ⟨u, v, hu, hv, m, e, d⟩ := crossing hlo hzero i hc (b - 1) (by omega) T q hq
  have a1 := same_phase (f := fun t => evol x t (i - b) || evol x t (i + b)) h.1 hu hv m
  have a2 := same_phase (f := fun t => evol x t (i - b + 1) || evol x t (i + b)) h.2.1 hu hv m
  have a3 := same_phase (f := fun t => evol x t (i - b) || evol x t (i + b - 1)) h.2.2.1 hu hv m
  have a4 := same_phase (f := fun t => evol x t (i - b + 1) || evol x t (i + b - 1)) h.2.2.2.1 (u := u + 1) (v := v + 1)
    (by omega) (by omega) (by rw [Nat.add_mod, m, ← Nat.add_mod])
  have step : ∀ t p, evol x (t + 1) p = rule (evol x t (p - 1)) (evol x t p) (evol x t (p + 1)) := fun _ _ => rfl
  rw [show i + ((b - 1 : Nat) : Int) = i + b - 1 by omega] at d e
  rw [step u (i - b + 1), step v (i - b + 1)] at a4
  rw [step u (i + b - 1), step v (i + b - 1)] at a4 d
  rw [show i - (b : Int) + 1 - 1 = i - b by omega, show i + (b : Int) - 1 + 1 = i + b by omega] at a4
  rw [show i + (b : Int) - 1 + 1 = i + b by omega] at d
  rw [e (i - b + 1) (by omega) (by omega)] at a2 a4
  rw [e (i + b - 1) (by omega) (by omega)] at a3 a4 d
  rw [e (i - b + 1 + 1) (by omega) (by omega), e (i + b - 1 - 1) (by omega) (by omega)] at a4
  rw [e (i + b - 1 - 1) (by omega) (by omega)] at d
  revert a1 a2 a3 a4 d
  generalize evol x u (i - b) = z; generalize evol x v (i - b) = z'
  generalize evol x u (i + b) = r; generalize evol x v (i + b) = r'
  generalize evol x v (i - b + 1) = c; generalize evol x v (i - b + 1 + 1) = y
  generalize evol x v (i + b - 1) = s; generalize evol x v (i + b - 1 - 1) = k
  revert z z' r r' c y s k
  decide

end
end Ruliology.CellularAutomata.Rule30JointOrFolds
