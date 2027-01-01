module

public import Ruliology.CellularAutomata.Rule30DelayedFolds

/-!
# Combined columns with an unbounded memory

`Rule30DelayedFolds` compares combined columns that use a fixed number of earlier rows. Here they may use all earlier rows since the start, through
a machine with finitely many states: it reads a strip of cells at every tick, for example to count black cells modulo `m`. All rows have
a leftmost black cell.

* `not_both_periodic`: let `G` be the XOR of the cell `r` with any function of the state, of the strip `l, …, r` one tick earlier and of the
  inner cells of the same row, and let `H` be the same for the cell `l`, `l < r`. Then `G` and `H` are not both eventually periodic.
* `not_periodic`: beside one combined column that repeats, for example one column `i`, no such `G` is eventually periodic.
* `total_not_periodic`: so beside an eventually periodic column `i` the XOR of the cell `i + b` with all earlier cells of the column `i - b` is
  not eventually periodic, for every `b ≥ 1`.
* `never_returns`: the machine may have infinitely many states. If `G` and `H` are both eventually periodic, then from some tick on the
  machine and the strip never return to an earlier state at equal phase.
* `clock`: this does happen. A machine that counts the ticks, with a suitable function of its state, gives a constant column.

**Proof.** If the machine and the strip return, they run on in the same way, and the left edge excludes this
(`Rule30DelayedFolds.no_return`). With finitely many states they return.

**Limits.** As in `Rule30DelayedFolds` two columns have to repeat, and the proof uses left permutivity and the leftmost black cell only.
No center is excluded. Beside an eventually periodic column no memory makes `G` simpler than the column `r`: the phase, the state, the cells
between the two columns and `G` decide the column `r`, and the same with the column `r` decides `G`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MachineFolds
open Rule30Jen Rule30Realization Rule30FiniteConfigs Rule30DelayedFolds

/-- The run of a machine with the states `S`: it starts in `s₀` and reads the row of every tick. -/
def run {S : Type} (F : S → (Int → Bool) → S) (s₀ : S) (x : Int → Bool) : Nat → S
  | 0 => s₀
  | t + 1 => F (run F s₀ x t) (evol x (t + 1))

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **No state returns.** Let a strip `l, …, r`, `l < r`, together with any further state `σ` decide its own next step from tick `T` on, at equal
phase. Then the strip and `σ` are never the same at two ticks of equal phase. The number of states is not bounded. -/
theorem state_ne {l r : Int} (hlr : l < r) {S : Type} (σ : Nat → S) (T q : Nat)
    (step : ∀ u v, T ≤ u → T ≤ v → u % q = v % q → σ u = σ v → (∀ p, l ≤ p → p ≤ r → evol x u p = evol x v p) →
      σ (u + 1) = σ (v + 1) ∧ ∀ p, l ≤ p → p ≤ r → evol x (u + 1) p = evol x (v + 1) p)
    {u v : Nat} (hu : T ≤ u) (huv : u < v) (m : u % q = v % q) (hw : ∀ p, l ≤ p → p ≤ r → evol x u p = evol x v p) : σ u ≠ σ v := by
  intro hs
  have all : ∀ e, σ (u + e) = σ (v + e) ∧ ∀ p, l ≤ p → p ≤ r → evol x (u + e) p = evol x (v + e) p := fun e => by
    induction e with
    | zero => exact ⟨hs, hw⟩
    | succ e ih => exact step (u + e) (v + e) (by omega) (by omega) (by rw [Nat.add_mod, m, ← Nat.add_mod]) ih.1 ih.2
  exact no_return hlo hzero hlr (k := 0) (m := (l - lo + v).toNat + (lo - l).toNat) huv (by omega) (by omega)
    (fun j hj p h1 h2 => (all j).2 p h1 h2) (fun e _ _ _ => (all (e + 1)).2 r (by omega) (Int.le_refl r))
    fun e _ _ _ => (all (e + 1)).2 l (Int.le_refl l) (by omega)

/-- With finitely many states a strip does not run on its own. -/
theorem finite_state {l r : Int} (hlr : l < r) {S : Type} {N : Nat} (code : S → Fin N)
    (inj : ∀ s s', code s = code s' → s = s') (σ : Nat → S) (T : Nat) {q : Nat} (hq : 0 < q)
    (step : ∀ u v, T ≤ u → T ≤ v → u % q = v % q → σ u = σ v → (∀ p, l ≤ p → p ≤ r → evol x u p = evol x v p) →
      σ (u + 1) = σ (v + 1) ∧ ∀ p, l ≤ p → p ≤ r → evol x (u + 1) p = evol x (v + 1) p) : False := by
  obtain ⟨w, hw⟩ : ∃ w : Nat, w = (r - l + 1).toNat := ⟨_, rfl⟩
  obtain ⟨a, c, hac, -, e⟩ := pigeonhole (N + w)
    (fun m => ((List.range N).map fun e => decide ((code (σ (T + m * q))).val = e)) ++ (List.range w).map fun e : Nat => evol x (T + m * q) (l + e))
    fun m => by simp
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  have m : (T + a * q) % q = (T + c * q) % q := by rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  refine state_ne hlo hzero hlr σ T q step (Nat.le_add_right _ _) (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hac hq) T) m
    (fun p h1 h2 => ?_) ?_
  · have := List.map_inj_left.mp e2 (p - l).toNat (List.mem_range.mpr (by omega))
    rwa [show l + ((p - l).toNat : Int) = p by omega] at this
  · have := List.map_inj_left.mp e1 (code (σ (T + a * q))).val (List.mem_range.mpr (code (σ (T + a * q))).isLt)
    exact inj _ _ (Fin.ext (of_decide_eq_true (this.symm.trans (decide_eq_true rfl))).symm)

section Machine
variable {l r : Int} {S : Type} (F : S → (Int → Bool) → S) (s₀ : S)
  (hF : ∀ s (y z : Int → Bool), (∀ p, l ≤ p → p ≤ r → y p = z p) → F s y = F s z)
  (g h : S → (Int → Bool) → (Int → Bool) → Bool)
  (hg : ∀ s (y z y' z' : Int → Bool), (∀ p, l ≤ p → p ≤ r → y p = z p) → (∀ p, l < p → p < r → y' p = z' p) → g s y y' = g s z z')
include hF hg

omit hlo hzero in
/-- The machine and the strip decide their next step, if `G` and `H` are eventually periodic. -/
theorem step_both
    (hh : ∀ s (y z y' z' : Int → Bool), (∀ p, l ≤ p → p ≤ r → y p = z p) → (∀ p, l < p → p ≤ r → y' p = z' p) → h s y y' = h s z z')
    {T q T' q' : Nat} (G : ∀ t, T ≤ t → (fun t => xor (g (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) r)) (t + q) = (fun t => xor (g (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) r)) t)
    (H : ∀ t, T' ≤ t → (fun t => xor (h (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) l)) (t + q') = (fun t => xor (h (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) l)) t) :
    ∀ u v, max T T' ≤ u → max T T' ≤ v → u % (q * q') = v % (q * q') → run F s₀ x u = run F s₀ x v →
      (∀ p, l ≤ p → p ≤ r → evol x u p = evol x v p) →
      run F s₀ x (u + 1) = run F s₀ x (v + 1) ∧ ∀ p, l ≤ p → p ≤ r → evol x (u + 1) p = evol x (v + 1) p := by
  intro u v hu hv m s e
  have inner : ∀ p, l < p → p < r → evol x (u + 1) p = evol x (v + 1) p := fun p h1 h2 => by
    show rule (evol x u (p - 1)) (evol x u p) (evol x u (p + 1)) = rule (evol x v (p - 1)) (evol x v p) (evol x v (p + 1))
    rw [e (p - 1) (by omega) (by omega), e p (by omega) (by omega), e (p + 1) (by omega) (by omega)]
  have R : ∀ p, l < p → p ≤ r → evol x (u + 1) p = evol x (v + 1) p := fun p h1 h2 => by
    by_cases c : p = r
    · rw [c]
      have E := Rule30AutomaticBridge.eq_of_mod_eq (f := fun t => xor (g (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) r)) G (show T ≤ u by omega) (show T ≤ v by omega)
        (by rw [← Nat.mod_mul_right_mod u q q', m, Nat.mod_mul_right_mod])
      simp only [s, hg _ _ _ _ _ e inner] at E
      exact Bool.xor_right_inj.mp E
    · exact inner p h1 (by omega)
  have L : ∀ p, l ≤ p → p ≤ r → evol x (u + 1) p = evol x (v + 1) p := fun p h1 h2 => by
    by_cases c : p = l
    · rw [c]
      have E := Rule30AutomaticBridge.eq_of_mod_eq (f := fun t => xor (h (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) l)) H (show T' ≤ u by omega) (show T' ≤ v by omega)
        (by rw [← Nat.mod_mul_left_mod u q q', m, Nat.mod_mul_left_mod])
      simp only [s, hh _ _ _ _ _ e R] at E
      exact Bool.xor_right_inj.mp E
    · exact R p (by omega) h2
  refine ⟨?_, L⟩
  show F (run F s₀ x u) _ = F (run F s₀ x v) _
  rw [s]; exact hF _ _ _ L

omit hlo hzero in
/-- The same if `G` and the XOR of the cell `a` with a function of the cells `a + 1, …, b` are eventually periodic. -/
theorem step_beside {a b : Int} (hab : a ≤ b) (hr : b < r) (hl : l = a + b - r) {f : (Int → Bool) → Bool}
    (hf : ∀ y z : Int → Bool, (∀ p, a < p → p ≤ b → y p = z p) → f y = f z)
    {T q T' q' : Nat} (G : ∀ t, T ≤ t → (fun t => xor (g (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) r)) (t + q) = (fun t => xor (g (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) r)) t)
    (H : ∀ t, T' ≤ t → xor (evol x (t + q') a) (f (evol x (t + q'))) = xor (evol x t a) (f (evol x t))) :
    ∀ u v, max T T' ≤ u → max T T' ≤ v → u % (q * q') = v % (q * q') → run F s₀ x u = run F s₀ x v →
      (∀ p, l ≤ p → p ≤ r → evol x u p = evol x v p) →
      run F s₀ x (u + 1) = run F s₀ x (v + 1) ∧ ∀ p, l ≤ p → p ≤ r → evol x (u + 1) p = evol x (v + 1) p := by
  intro u v hu hv m s e
  have inner : ∀ p, l < p → p < r → evol x (u + 1) p = evol x (v + 1) p := fun p h1 h2 => by
    show rule (evol x u (p - 1)) (evol x u p) (evol x u (p + 1)) = rule (evol x v (p - 1)) (evol x v p) (evol x v (p + 1))
    rw [e (p - 1) (by omega) (by omega), e p (by omega) (by omega), e (p + 1) (by omega) (by omega)]
  have R : ∀ p, l < p → p ≤ r → evol x (u + 1) p = evol x (v + 1) p := fun p h1 h2 => by
    by_cases c : p = r
    · rw [c]
      have E := Rule30AutomaticBridge.eq_of_mod_eq (f := fun t => xor (g (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) r)) G (show T ≤ u by omega) (show T ≤ v by omega)
        (by rw [← Nat.mod_mul_right_mod u q q', m, Nat.mod_mul_right_mod])
      simp only [s, hg _ _ _ _ _ e inner] at E
      exact Bool.xor_right_inj.mp E
    · exact inner p h1 (by omega)
  have m' : u % q' = v % q' := by rw [← Nat.mod_mul_left_mod u q q', m, Nat.mod_mul_left_mod]
  have L : ∀ p, l ≤ p → p ≤ r → evol x (u + 1) p = evol x (v + 1) p := fun p h1 h2 =>
    region (u := u + 1) (v := v + 1) (k := 0) hab hr hf
      (fun j => Rule30AutomaticBridge.eq_of_mod_eq (f := fun t => xor (evol x t a) (f (evol x t))) H (by omega) (by omega)
        (by rw [Nat.add_assoc, Nat.add_assoc, Nat.add_mod, m', ← Nat.add_mod]))
      (fun j hj p h1 h2 => by obtain rfl : j = 0 := by omega
                              exact R p (by omega) h2) 0 p h2 (by omega) (by omega)
  refine ⟨?_, L⟩
  show F (run F s₀ x u) _ = F (run F s₀ x v) _
  rw [s]; exact hF _ _ _ L

/-- **Two ends with a memory.** A machine reads the strip `l, …, r`, `l < r`, at every tick since the start. Let `G` be the XOR of the cell `r`
with any function of the state, the strip one tick earlier and the inner cells of the same row, and `H` the same for the cell `l`, also with
the cell `r` of the same row. If the machine has finitely many states, `G` and `H` are not both eventually periodic. -/
theorem not_both_periodic (hlr : l < r)
    (hh : ∀ s (y z y' z' : Int → Bool), (∀ p, l ≤ p → p ≤ r → y p = z p) → (∀ p, l < p → p ≤ r → y' p = z' p) → h s y y' = h s z z')
    {N : Nat} (code : S → Fin N) (inj : ∀ s s', code s = code s' → s = s') :
    ¬ (EventuallyPeriodic (fun t => xor (g (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) r)) ∧
      EventuallyPeriodic fun t => xor (h (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) l)) := by
  rintro ⟨⟨T, q, hq, G⟩, T', q', hq', H⟩
  exact finite_state hlo hzero hlr code inj (run F s₀ x) (max T T') (Nat.mul_pos hq hq') (step_both F s₀ hF g h hg hh G H)

/-- **No way back.** The same for a machine with any number of states. If `G` and `H` are both eventually periodic, then from some tick on
the machine and the strip are never in the same state at two ticks of equal phase. -/
theorem never_returns (hlr : l < r)
    (hh : ∀ s (y z y' z' : Int → Bool), (∀ p, l ≤ p → p ≤ r → y p = z p) → (∀ p, l < p → p ≤ r → y' p = z' p) → h s y y' = h s z z')
    (G : EventuallyPeriodic fun t => xor (g (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) r))
    (H : EventuallyPeriodic fun t => xor (h (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) l)) :
    ∃ T q, 0 < q ∧ ∀ u v, T ≤ u → u < v → u % q = v % q → (∀ p, l ≤ p → p ≤ r → evol x u p = evol x v p) →
      run F s₀ x u ≠ run F s₀ x v := by
  obtain ⟨T, q, hq, G⟩ := G
  obtain ⟨T', q', hq', H⟩ := H
  exact ⟨max T T', q * q', Nat.mul_pos hq hq', fun u v hu huv m e =>
    state_ne hlo hzero hlr (run F s₀ x) (max T T') (q * q') (step_both F s₀ hF g h hg hh G H) hu huv m e⟩

/-- **Beside one repeating combination.** Let `a ≤ b < r` and let the XOR of the cell `a` with a function of the cells `a + 1, …, b` be eventually
periodic, for example one column (`a = b`). A machine with finitely many states reads the strip `l, …, r`, `l = a + b - r`, at every tick since
the start. Then the XOR of the cell `r` with any function of the state, the strip one tick earlier and the inner cells of the same row is not
eventually periodic. -/
theorem not_periodic {a b : Int} (hab : a ≤ b) (hr : b < r) (hl : l = a + b - r) {f : (Int → Bool) → Bool}
    (hf : ∀ y z : Int → Bool, (∀ p, a < p → p ≤ b → y p = z p) → f y = f z)
    (hc : EventuallyPeriodic fun t => xor (evol x t a) (f (evol x t))) {N : Nat} (code : S → Fin N)
    (inj : ∀ s s', code s = code s' → s = s') :
    ¬ EventuallyPeriodic fun t => xor (g (run F s₀ x t) (evol x t) (evol x (t + 1))) (evol x (t + 1) r) := by
  rintro ⟨T, q, hq, G⟩
  obtain ⟨T', q', hq', H⟩ := hc
  exact finite_state hlo hzero (show l < r by omega) code inj (run F s₀ x) (max T T') (Nat.mul_pos hq hq')
    (step_beside F s₀ hF g hg hab hr hl hf G H)

end Machine

/-- The XOR of the cell `c` over all ticks up to `t`. -/
def total (x : Int → Bool) (c : Int) : Nat → Bool
  | 0 => x c
  | t + 1 => xor (total x c t) (evol x (t + 1) c)

/-- **A fold with all earlier cells.** Beside an eventually periodic column `i` the XOR of the cell `i + b` with all earlier cells of the column
`i - b` is not eventually periodic, for every `b ≥ 1`. -/
theorem total_not_periodic (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) {b : Nat} (hb : 1 ≤ b) :
    ¬ EventuallyPeriodic fun t => xor (total x (i - b) t) (evol x (t + 1) (i + b)) := by
  have e : ∀ t, run (fun s y => xor s (y (i - b))) (x (i - b)) x t = total x (i - b) t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (fun s => xor s (evol x (t + 1) (i - b))) ih
  have := not_periodic hlo hzero (l := i - b) (r := i + b) (fun s y => xor s (y (i - b))) (x (i - b))
    (fun s y z h => by show xor s _ = xor s _; rw [h (i - b) (by omega) (by omega)]) (fun s _ _ => s) (fun _ _ _ _ _ _ _ => rfl)
    (a := i) (b := i) (by omega) (by omega) (by omega) (f := fun _ => false) (fun _ _ _ => rfl) (by simpa using hc)
    (N := 2) (fun s => if s then 1 else 0) (by decide)
  simpa only [e] using this

end

/-- **A clock is enough.** With infinitely many states the statement is false: the machine that counts the ticks and a suitable function of its
state give a constant column, in every cell `c` of every row `x`. -/
theorem clock (x : Int → Bool) (c : Int) : ∃ g : Nat → Bool, ∀ t, xor (g (run (fun s _ => s + 1) 0 x t)) (evol x (t + 1) c) = false := by
  refine ⟨fun s => evol x (s + 1) c, fun t => ?_⟩
  have : run (fun s _ => s + 1) 0 x t = t := by
    induction t with
    | zero => rfl
    | succ t ih => exact congrArg (· + 1) ih
  rw [this, Bool.xor_self]

end Ruliology.CellularAutomata.Rule30MachineFolds
