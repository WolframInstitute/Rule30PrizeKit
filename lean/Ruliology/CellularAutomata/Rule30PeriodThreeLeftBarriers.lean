module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30PeriodThreeEntry
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryBarriers

/-!
# Finite-abstraction ranking barriers for both period-3 left statements

`no_finite_abstract_ranking_of_periodic_trace`: for every periodic driver `c` and every trace `τ`
of column `-1` with a common period `B`, no ranking through a finite abstraction of left-half
configurations decreases across `B`-step blocks on finitely supported starts that follow `τ`
for `n + 1` blocks. Finite starts following any prescribed column `-1` word exist by left
permutivity (`Rule30DrivenLeft.exists_prefix`).

* `011`: the left part of the period-3 ether realizes the trace `(0, 0, 1)^∞` for ever under the
  driver `010` (`ether_realizes`). Its free readings are white, so it satisfies the pattern of
  `C3w w011`, the gate words of `Left011` and the column-`1` words of `C3r011` at every time.
  `no_finite_abstract_ranking_C3w011`, `no_finite_abstract_ranking_Left011`.
* `001`: the trace `(0, g_m, 1)` with `g = (00111)^∞` satisfies the pattern of `C3s001`, the gate
  words of `Left001` and the column-`1` words of `C3g001` at every time, aligned with the phases
  used in `Left001`. `no_finite_abstract_ranking_Left001`, `no_finite_abstract_ranking_C3g001`.
* `no_finite_abstract_ranking_period_three` states both at a common block length.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeLeftBarriers

open Rule30EtherThree Rule30DrivenLeft Rule30PeriodThreeEntry

theorem L_nonneg (c : Nat → Bool) (s : Int → Bool) (t : Nat) {p : Int} (hp : ¬ p < 0) :
    L c s t p = c t := by
  cases t <;> simp [L, hp]

theorem periodic_mul (c : Nat → Bool) (B : Nat) (hc : ∀ k, c (B + k) = c k) :
    ∀ j k, c (B * j + k) = c k := by
  intro j
  induction j with
  | zero => intro k; simp
  | succ j ih =>
    intro k
    rw [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, hc, ih]

theorem periodic_fun (c : Nat → Bool) (B : Nat) (hc : ∀ k, c (B + k) = c k) (j : Nat) :
    (fun k => c (B * j + k)) = c :=
  funext (periodic_mul c B hc j)

theorem trace_shift (c : Nat → Bool) (B : Nat) (hc : ∀ k, c (B + k) = c k) (s : Int → Bool)
    (j k : Nat) : L c (L c s (B * j)) k (-1) = L c s (B * j + k) (-1) := by
  rw [L_add c s (B * j) k (-1) (by omega), periodic_fun c B hc j]

theorem block_step (c : Nat → Bool) (B : Nat) (hc : ∀ k, c (B + k) = c k) (s : Int → Bool)
    (j : Nat) : L c (L c s (B * j)) B = L c s (B * (j + 1)) := by
  funext p
  by_cases hp : p ≤ 0
  · rw [Nat.mul_succ, L_add c s (B * j) B p hp, periodic_fun c B hc j]
  · rw [L_nonneg c _ B (by omega), L_nonneg c s _ (by omega)]
    have h1 := periodic_mul c B hc 1 0
    have h2 := periodic_mul c B hc (j + 1) 0
    rw [Nat.mul_one, Nat.add_zero] at h1
    rw [Nat.add_zero] at h2
    rw [h1, h2]

/-- **Periodic-trace lasso barrier.** -/
theorem no_finite_abstract_ranking_of_periodic_trace (c τ : Nat → Bool) (B : Nat)
    (hc : ∀ k, c (B + k) = c k) (hτ : ∀ k, τ (B + k) = τ k)
    {A : Type} (Ls : List A) (α : (Int → Bool) → A) (hα : ∀ s, α s ∈ Ls) (rank : A → Nat)
    (n : Nat) :
    ¬ ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
      (∀ k, k < B * (n + 1) → L c s k (-1) = τ k) →
      rank (α (L c s B)) < rank (α s) := by
  intro h
  obtain ⟨s0, hsupp, hpre⟩ := exists_prefix (c := c) τ (B * (Ls.length + (n + 1)))
  let z : Nat → Int → Bool := fun j => L c s0 (B * j)
  have hfin : ∀ j, ∃ M : Nat, ∀ p : Int, p < -(M : Int) → z j p = false := fun j =>
    ⟨B * (Ls.length + (n + 1)) + B * j, L_eq_false_of_lt c s0 _ hsupp (B * j)⟩
  have htr : ∀ j, j ≤ Ls.length → ∀ k, k < B * (n + 1) → L c (z j) k (-1) = τ k := by
    intro j hj k hk
    have hlt : B * j + k < B * (Ls.length + (n + 1)) := by
      rw [Nat.mul_add]
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left B hj) hk
    show L c (L c s0 (B * j)) k (-1) = τ k
    rw [trace_shift c B hc s0 j k, hpre _ hlt]
    exact periodic_mul τ B hτ j k
  have hdec : ∀ j, j ≤ Ls.length → rank (α (z (j + 1))) < rank (α (z j)) := by
    intro j hj
    have e : L c (z j) B = z (j + 1) := block_step c B hc s0 j
    rw [← e]
    exact h (z j) (hfin j) (htr j hj)
  obtain ⟨m, m', hlt, hle, heq⟩ :=
    Rule30ZeroBoundaryBarriers.pigeonhole_gen Ls (fun j => α (z j)) fun j => hα _
  have chain : ∀ k, m + k + 1 ≤ m' → rank (α (z (m + k + 1))) < rank (α (z m)) := by
    intro k
    induction k with
    | zero => intro _; exact hdec m (by omega)
    | succ k ih =>
      intro hk
      exact Nat.lt_trans (hdec (m + k + 1) (by omega)) (ih (by omega))
  have hc' := chain (m' - m - 1) (by omega)
  rw [show m + (m' - m - 1) + 1 = m' by omega] at hc'
  exact Nat.lt_irrefl _ (heq ▸ hc')

theorem zero_readings_avoid (words : List (List Bool))
    (hw : ∀ v ∈ words, ¬ ∀ i, i < v.length → false = !v.getD i false) (u : Nat → Bool) (k : Nat)
    (hu : ∀ i, u (k + 3 * i) = false) (v : List Bool) (hv : v ∈ words) :
    ¬ ∀ i, i < v.length → u (k + 3 * i) = !v.getD i false :=
  fun hall => hw v hv fun i hi => (hu i).symm.trans (hall i hi)

/-! ### The word `011` -/

/-- Column `-1` of the period-3 ether beside a `011` column: `(0, 0, 1)` at phases `(0, 1, 2)`. -/
def etherTrace (k : Nat) : Bool := decide (k % 3 = 2)

theorem etherTrace_add (B k : Nat) (hB : B % 3 = 0) : etherTrace (B + k) = etherTrace k := by
  unfold etherTrace
  rw [show (B + k) % 3 = k % 3 by omega]

theorem driver011_add (B k : Nat) (hB : B % 3 = 0) :
    wordAt3 (effWord3 w011) (B + k) = wordAt3 (effWord3 w011) k := by
  unfold wordAt3
  rw [show (B + k) % 3 = k % 3 by omega]

/-- **The ether realizes the trace for ever** under the effective boundary `010` of `011`. -/
theorem ether_realizes (k : Nat) :
    L (fun k => wordAt3 (effWord3 w011) k) etherLeft k (-1) = etherTrace k := by
  rw [etherLeft_evolves k (-1) (by omega)]
  have e1 : ((-1 + 2 : Int) % 12).toNat = 1 := by decide
  rw [e1]
  have hk : ether3 1 k = ether3 1 (k % 3) := ether3_congr rfl (by omega)
  rw [hk]
  unfold etherTrace
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> decide

theorem etherTrace_fits (k : Nat) : fits3 (colPattern3 w011) (k % 3) (etherTrace k) = true := by
  rw [fits3_011]
  unfold etherTrace
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [h]

theorem etherTrace_free (k : Nat) (hk : k % 3 = 0) (i : Nat) : etherTrace (k + 3 * i) = false := by
  unfold etherTrace
  simp
  omega

theorem words011_white : ∀ v ∈ words011, ¬ ∀ i, i < v.length → false = !v.getD i false := by
  decide

theorem col1Forbidden011_white :
    ∀ v ∈ Rule30PeriodThreeLanguage.col1Forbidden011, ¬ ∀ i, i < v.length → false = !v.getD i false := by
  decide

/-- The trace satisfies the gate-word condition of `Left011` from time `0`. -/
theorem etherTrace_Left011_free : Free words011 0 etherTrace 0 :=
  fun k _ hk v hv => zero_readings_avoid words011 words011_white etherTrace k (etherTrace_free k hk) v hv

/-- The trace satisfies the column-`1` condition of `C3r011` at every phase-`0` time. -/
theorem etherTrace_C3r011 (k : Nat) (hk : k % 3 = 0) :
    ∀ pat ∈ Rule30PeriodThreeLanguage.col1Forbidden011,
      ¬ ∀ i, i < pat.length → etherTrace (k + 3 * i) = !pat.getD i false :=
  fun pat hp => zero_readings_avoid _ col1Forbidden011_white etherTrace k (etherTrace_free k hk) pat hp

/-- `Left011` and `C3r011` up to time `H`: column `-1` fits `(*, 0, 1)`, and no word of
`words011` or `col1Forbidden011` is spelled in complement by free readings that end before `H`. -/
def Left011Upto (s : Int → Bool) (H : Nat) : Prop :=
  (∀ k, k < H →
    fits3 (colPattern3 w011) (k % 3) (L (fun k => wordAt3 (effWord3 w011) k) s k (-1)) = true) ∧
  (∀ k, k % 3 = 0 → ∀ v ∈ words011, k + 3 * v.length ≤ H + 2 →
    ¬ ∀ i, i < v.length → L (fun k => wordAt3 (effWord3 w011) k) s (k + 3 * i) (-1) = !v.getD i false) ∧
  (∀ k, k % 3 = 0 → ∀ v ∈ Rule30PeriodThreeLanguage.col1Forbidden011, k + 3 * v.length ≤ H + 2 →
    ¬ ∀ i, i < v.length → L (fun k => wordAt3 (effWord3 w011) k) s (k + 3 * i) (-1) = !v.getD i false)

theorem left011Upto_of_trace (s : Int → Bool) (H : Nat)
    (htr : ∀ k, k < H → L (fun k => wordAt3 (effWord3 w011) k) s k (-1) = etherTrace k) :
    Left011Upto s H := by
  refine ⟨fun k hk => ?_, fun k hk v hv hlen hall => ?_, fun k hk v hv hlen hall => ?_⟩
  · rw [htr k hk]; exact etherTrace_fits k
  · refine words011_white v hv fun i hi => ?_
    have e := hall i hi
    rw [htr (k + 3 * i) (by omega), etherTrace_free k hk i] at e
    exact e
  · refine col1Forbidden011_white v hv fun i hi => ?_
    have e := hall i hi
    rw [htr (k + 3 * i) (by omega), etherTrace_free k hk i] at e
    exact e

/-- **`B3` for `011` (trace form).** -/
theorem no_finite_abstract_ranking_C3w011 {A : Type} (Ls : List A) (α : (Int → Bool) → A)
    (hα : ∀ s, α s ∈ Ls) (rank : A → Nat) (B n : Nat) (hB : B % 3 = 0) :
    ¬ ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
      (∀ k, k < B * (n + 1) → L (fun k => wordAt3 (effWord3 w011) k) s k (-1) = etherTrace k) →
      rank (α (L (fun k => wordAt3 (effWord3 w011) k) s B)) < rank (α s) :=
  no_finite_abstract_ranking_of_periodic_trace _ etherTrace B (fun k => driver011_add B k hB)
    (fun k => etherTrace_add B k hB) Ls α hα rank n

/-- **`B3` for `Left011` and `C3r011`.** -/
theorem no_finite_abstract_ranking_Left011 {A : Type} (Ls : List A) (α : (Int → Bool) → A)
    (hα : ∀ s, α s ∈ Ls) (rank : A → Nat) (B n : Nat) (hB : B % 3 = 0) :
    ¬ ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
      Left011Upto s (B * (n + 1)) →
      rank (α (L (fun k => wordAt3 (effWord3 w011) k) s B)) < rank (α s) :=
  fun h => no_finite_abstract_ranking_C3w011 Ls α hα rank B n hB fun s hs htr =>
    h s hs (left011Upto_of_trace s _ htr)

/-- **`B3` for `C3w0 w011`.** -/
theorem no_finite_abstract_ranking_C3w0_011 {A : Type} (Ls : List A) (α : (Int → Bool) → A)
    (hα : ∀ s, α s ∈ Ls) (rank : A → Nat) (B n : Nat) (hB : B % 3 = 0) :
    ¬ ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
      (∀ k, k < B * (n + 1) →
        fits3 (colPattern3 w011) (k % 3) (L (fun k => wordAt3 (effWord3 w011) k) s k (-1)) = true) →
      rank (α (L (fun k => wordAt3 (effWord3 w011) k) s B)) < rank (α s) :=
  fun h => no_finite_abstract_ranking_Left011 Ls α hα rank B n hB fun s hs hl => h s hs hl.1

/-! ### The word `001`, in the phases of `Left001` -/

/-- The free readings `(00111)^∞`. -/
def gateFree (m : Nat) : Bool := decide (2 ≤ m % 5)

/-- Column `-1` equal to `(0, g_m, 1)` at the phases `(0, 1, 2)` of `C3s001` and `Left001`. -/
def gateTrace (k : Nat) : Bool :=
  if k % 3 = 0 then false else if k % 3 = 1 then gateFree (k / 3) else true

theorem gateTrace_add (B k : Nat) (hB : B % 15 = 0) : gateTrace (B + k) = gateTrace k := by
  unfold gateTrace gateFree
  rw [show (B + k) % 3 = k % 3 by omega, show (B + k) / 3 % 5 = k / 3 % 5 by omega]

theorem gateTrace_fits (k : Nat) :
    fits3 Rule30EtherThree.colPattern001s (k % 3) (gateTrace k) = true := by
  rw [Rule30EtherThree.fits3_001s]
  unfold gateTrace
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [h]

theorem gateFree_avoids_mod5 :
    ∀ r : Fin 5, ∀ v ∈ words001, ¬ ∀ i, i < v.length → gateFree (r.val + i) = !v.getD i false := by
  decide

theorem gateFree_avoids (m : Nat) (v : List Bool) (hv : v ∈ words001) :
    ¬ ∀ i, i < v.length → gateFree (m + i) = !v.getD i false := by
  intro hall
  refine gateFree_avoids_mod5 ⟨m % 5, Nat.mod_lt _ (by decide)⟩ v hv fun i hi => ?_
  have e := hall i hi
  unfold gateFree at e ⊢
  rw [show (m % 5 + i) % 5 = (m + i) % 5 by omega]
  exact e

theorem gateTrace_reading (k : Nat) (hk : k % 3 = 1) (i : Nat) :
    gateTrace (k + 3 * i) = gateFree (k / 3 + i) := by
  unfold gateTrace
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show (k + 3 * i) / 3 = k / 3 + i by omega]

/-- The trace satisfies the gate-word condition of `Left001` from time `0`. -/
theorem gateTrace_Left001_free : Free words001 1 gateTrace 0 := by
  intro k _ hk v hv hall
  refine gateFree_avoids (k / 3) v hv fun i hi => ?_
  rw [← gateTrace_reading k hk i]
  exact hall i hi

/-- `Left001` up to time `H`, in the phases of `Left001`. -/
def Left001Upto (s : Int → Bool) (H : Nat) : Prop :=
  (∀ k, k < H →
    fits3 Rule30EtherThree.colPattern001s (k % 3) (L (fun _ => false) s k (-1)) = true) ∧
  (∀ k, k % 3 = 1 → ∀ v ∈ words001, k + 3 * v.length ≤ H + 2 →
    ¬ ∀ i, i < v.length → L (fun _ => false) s (k + 3 * i) (-1) = !v.getD i false)

theorem left001Upto_of_trace (s : Int → Bool) (H : Nat)
    (htr : ∀ k, k < H → L (fun _ => false) s k (-1) = gateTrace k) : Left001Upto s H := by
  refine ⟨fun k hk => ?_, fun k hk v hv hlen hall => ?_⟩
  · rw [htr k hk]; exact gateTrace_fits k
  · refine gateFree_avoids (k / 3) v hv fun i hi => ?_
    have e := hall i hi
    rw [htr (k + 3 * i) (by omega), gateTrace_reading k hk i] at e
    exact e

/-- **`B3` for `001` in the phases of `Left001` (trace form).** -/
theorem no_finite_abstract_ranking_gate001 {A : Type} (Ls : List A) (α : (Int → Bool) → A)
    (hα : ∀ s, α s ∈ Ls) (rank : A → Nat) (B n : Nat) (hB : B % 15 = 0) :
    ¬ ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
      (∀ k, k < B * (n + 1) → L (fun _ => false) s k (-1) = gateTrace k) →
      rank (α (L (fun _ => false) s B)) < rank (α s) :=
  no_finite_abstract_ranking_of_periodic_trace _ gateTrace B (fun _ => rfl)
    (fun k => gateTrace_add B k hB) Ls α hα rank n

/-- **`B3` for `Left001` and `C3s001`.** -/
theorem no_finite_abstract_ranking_Left001 {A : Type} (Ls : List A) (α : (Int → Bool) → A)
    (hα : ∀ s, α s ∈ Ls) (rank : A → Nat) (B n : Nat) (hB : B % 15 = 0) :
    ¬ ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
      Left001Upto s (B * (n + 1)) →
      rank (α (L (fun _ => false) s B)) < rank (α s) :=
  fun h => no_finite_abstract_ranking_gate001 Ls α hα rank B n hB fun s hs htr =>
    h s hs (left001Upto_of_trace s _ htr)

theorem gateFree_avoids_col1_mod5 :
    ∀ r : Fin 5, ∀ v ∈ Rule30PeriodThreeLanguage.col1Forbidden001,
      ¬ ∀ i, i < v.length → gateFree (r.val + i) = !v.getD i false := by
  decide

theorem gateFree_avoids_col1 (m : Nat) (v : List Bool)
    (hv : v ∈ Rule30PeriodThreeLanguage.col1Forbidden001) :
    ¬ ∀ i, i < v.length → gateFree (m + i) = !v.getD i false := by
  intro hall
  refine gateFree_avoids_col1_mod5 ⟨m % 5, Nat.mod_lt _ (by decide)⟩ v hv fun i hi => ?_
  have e := hall i hi
  unfold gateFree at e ⊢
  rw [show (m % 5 + i) % 5 = (m + i) % 5 by omega]
  exact e

/-- `C3g001` up to time `H`. -/
def C3g001Upto (s : Int → Bool) (H : Nat) : Prop :=
  ∀ k, k < H →
    fits3 Rule30EtherThree.colPattern001s (k % 3) (L (fun _ => false) s k (-1)) = true ∧
    (k % 3 = 1 → ∀ pat ∈ Rule30PeriodThreeLanguage.col1Forbidden001, k + 3 * pat.length ≤ H + 2 →
      ¬ ∀ i, i < pat.length → L (fun _ => false) s (k + 3 * i) (-1) = !pat.getD i false)

theorem c3g001Upto_of_trace (s : Int → Bool) (H : Nat)
    (htr : ∀ k, k < H → L (fun _ => false) s k (-1) = gateTrace k) : C3g001Upto s H := by
  intro k hk
  refine ⟨by rw [htr k hk]; exact gateTrace_fits k, fun hk3 pat hp hlen hall => ?_⟩
  refine gateFree_avoids_col1 (k / 3) pat hp fun i hi => ?_
  have e := hall i hi
  rw [htr (k + 3 * i) (by omega), gateTrace_reading k hk3 i] at e
  exact e

/-- **`B3` for `C3g001`.** -/
theorem no_finite_abstract_ranking_C3g001 {A : Type} (Ls : List A) (α : (Int → Bool) → A)
    (hα : ∀ s, α s ∈ Ls) (rank : A → Nat) (B n : Nat) (hB : B % 15 = 0) :
    ¬ ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
      C3g001Upto s (B * (n + 1)) →
      rank (α (L (fun _ => false) s B)) < rank (α s) :=
  fun h => no_finite_abstract_ranking_gate001 Ls α hα rank B n hB fun s hs htr =>
    h s hs (c3g001Upto_of_trace s _ htr)

/-- **Both period-3 left statements at once**, at any block length divisible by `15`. -/
theorem no_finite_abstract_ranking_period_three {A : Type} (Ls : List A) (α : (Int → Bool) → A)
    (hα : ∀ s, α s ∈ Ls) (rank : A → Nat) (B n : Nat) (hB : B % 15 = 0) :
    (¬ ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
      Left001Upto s (B * (n + 1)) →
      rank (α (L (fun _ => false) s B)) < rank (α s)) ∧
    (¬ ∀ s : Int → Bool, (∃ M : Nat, ∀ p : Int, p < -(M : Int) → s p = false) →
      Left011Upto s (B * (n + 1)) →
      rank (α (L (fun k => wordAt3 (effWord3 w011) k) s B)) < rank (α s)) :=
  ⟨no_finite_abstract_ranking_Left001 Ls α hα rank B n hB,
   no_finite_abstract_ranking_Left011 Ls α hα rank B n (by omega)⟩

end Ruliology.CellularAutomata.Rule30PeriodThreeLeftBarriers
