module

public import Rule30Equivalents.Circuits
public import Rule30Equivalents.ProblemThree

@[expose] public section

/-!
# Circuits for `2`-Automatic Sequences and One-Tape Turing Machine Simulation

* **Automatic sequences in linear size (`automatic_circuit_bound`):** every `2`-automatic sequence
  `f` with `2`-kernel of size `m` is computed on `k`-bit inputs (`k ≥ 1`) by a straight-line
  program `Circuits.Prog` with `3 * m * k + 3` binary gates, reading digits from most to least
  significant with one `3`-gate multiplexer per kernel state (`Carries`, `linear_circuit`).
  Consequently, a single `k ≥ 1` requiring more than `3 * m * k + 3` gates excludes any `2`-kernel
  for `c` of size `≤ m` (`center_not_isAutomatic_card_le_of_circuit_lower_bound`), and superlinear
  circuit complexity (`s(k) ≠ O(k)`) implies `Rule30Prize.Problem1`
  (`problem1_of_superlinear_circuits`).
* **Bounded-window machine simulation (`stepProgN_gate_bound`):** simulates `T(n) ≤ T_max` steps of
  a one-tape Turing machine `M` on `n < 2 ^ k` via `Carries` in at most
  `simGateConst M * (T_max + k + 1) ^ 2` binary gates (`step_carries`, `stepN_carries`,
  `init_carries`, `accept_computes`).
* **Exponential circuit lower bounds imply `Problem3Robust` (`problem3Robust_of_exp_circuits`):**
  if for some `d ≥ 1` and infinitely many `k`, no `Prog` with at most `2 ^ (k / d)` gates computes
  `x ↦ c (index k x)` (which holds at `d = 2` for almost every initial configuration,
  `ae_exp_circuits_trace`), then no one-tape Turing machine computes `c(n)` in time `n^{o(1)}`
  (`not_decidesBin_subpoly_of_exp_circuits`, `Rule30Problem3.Problem3Robust`).
-/

namespace Rule30Equivalents.MachineToCircuit

open Rule30Equivalents Circuits OneTapeGap ProblemThree Automatic Filter Ruliology.CellularAutomata
open scoped Classical

/-! ### `Carries` combinators for straight-line programs -/

/-- The 0-gate `Prog` on `k` inputs. -/
def emptyProg (k : ℕ) : Prog k 0 := ()

/-- Some wire of `P` carries `f`. -/
def Carries {k s : ℕ} (P : Prog k s) (f : (Fin k → Bool) → Bool) : Prop :=
  ∃ u, ∀ x, P.wire x u = f x

theorem carries_eq {k s : ℕ} {P : Prog k s} {f g : (Fin k → Bool) → Bool}
    (hf : Carries P f) (h : ∀ x, g x = f x) : Carries P g := by
  rwa [show g = f from funext h]

theorem carries_input {k : ℕ} (i : Fin k) : ∀ {s : ℕ} (P : Prog k s), Carries P fun x => x i
  | 0, _ => ⟨⟨i.1, by omega⟩, fun _ => rfl⟩
  | s + 1, P => by
    obtain ⟨u, hu⟩ := carries_input i P.1
    exact ⟨⟨u, by omega⟩, fun x => by simp [Prog.wire, hu]⟩

/-- Append one binary gate to `P`: all previously carried functions remain carried, and the new
program computes `x ↦ op (f x) (g x)` on its final wire. -/
theorem gate {k s : ℕ} {P : Prog k s} {f g : (Fin k → Bool) → Bool} (op : Bool → Bool → Bool)
    (hf : Carries P f) (hg : Carries P g) :
    ∃ Q : Prog k (s + 1), (∀ h, Carries P h → Carries Q h) ∧
      Q.Computes fun x => op (f x) (g x) := by
  obtain ⟨u, hu⟩ := hf; obtain ⟨v, hv⟩ := hg
  refine ⟨(P, op, u, v), fun h ⟨w, hw⟩ => ⟨⟨w, by omega⟩, fun x => by simp [Prog.wire, hw]⟩,
    fun x => ?_⟩
  simp [Prog.wire, hu, hv]

theorem carries_of_computes {k s : ℕ} {P : Prog k (s + 1)} {f : (Fin k → Bool) → Bool}
    (h : P.Computes f) : Carries P f := ⟨_, h⟩

theorem carries_cast {k s s' : ℕ} (h : s = s') (P : Prog k s) :
    ∃ Q : Prog k s', ∀ f, Carries P f → Carries Q f := by
  subst h; exact ⟨P, fun _ hf => hf⟩

/-- Two gates carry both constant functions `true` and `false` (for `k ≥ 1`). -/
theorem carries_consts {k : ℕ} (hk : 0 < k) :
    ∃ P : Prog k 2, Carries P (fun _ => true) ∧ Carries P (fun _ => false) := by
  let P₀ : Prog k 0 := emptyProg k
  obtain ⟨P₁, _, ht⟩ := gate (fun _ _ => true) (carries_input ⟨0, hk⟩ P₀) (carries_input ⟨0, hk⟩ P₀)
  obtain ⟨P₂, o₂, hf⟩ := gate (fun _ _ => false) (carries_of_computes ht) (carries_of_computes ht)
  exact ⟨P₂, o₂ _ (carries_of_computes ht), carries_of_computes hf⟩

theorem carries_const_bool {k s : ℕ} {P : Prog k s}
    (ht : Carries P (fun _ => true)) (hf : Carries P (fun _ => false)) (b : Bool) :
    Carries P (fun _ => b) := by
  cases b
  · exact hf
  · exact ht

/-- Three gates carry `x ↦ if c x then f x else g x`. -/
theorem mux {k s : ℕ} {P : Prog k s} {c f g : (Fin k → Bool) → Bool}
    (hc : Carries P c) (hf : Carries P f) (hg : Carries P g) :
    ∃ Q : Prog k (s + 3), (∀ h, Carries P h → Carries Q h) ∧
      Carries Q fun x => if c x then f x else g x := by
  obtain ⟨Q₁, o₁, n₁⟩ := gate (fun a b => a && b) hc hf
  obtain ⟨Q₂, o₂, n₂⟩ := gate (fun a b => !a && b) (o₁ _ hc) (o₁ _ hg)
  obtain ⟨Q₃, o₃, n₃⟩ := gate (fun a b => a || b) (o₂ _ (carries_of_computes n₁))
    (carries_of_computes n₂)
  refine ⟨Q₃, fun h hh => o₃ _ (o₂ _ (o₁ _ hh)), ?_⟩
  refine carries_eq (carries_of_computes n₃) fun x => ?_
  cases c x <;> simp

/-- Disjunction of `n` carried functions in `n` gates, starting from a carried `false`. -/
theorem carries_or_fin {k : ℕ} (n : ℕ) :
    ∀ {s : ℕ} {P : Prog k s} {F : Fin n → (Fin k → Bool) → Bool},
      Carries P (fun _ => false) → (∀ i, Carries P (F i)) →
      ∃ Q : Prog k (s + n), (∀ h, Carries P h → Carries Q h) ∧
        Carries Q (fun x => decide (∃ i : Fin n, F i x = true)) := by
  induction n with
  | zero =>
    intro s P F h0 _
    refine ⟨P, fun _ h => h, ?_⟩
    simpa using h0
  | succ n ih =>
    intro s P F h0 hF
    obtain ⟨Q, o, hQ⟩ := ih (P := P) (F := fun i => F i.castSucc) h0 (fun i => hF i.castSucc)
    obtain ⟨R, o', hR⟩ := gate (· || ·) hQ (o _ (hF (Fin.last n)))
    refine ⟨R, fun h hh => o' _ (o _ hh), ?_⟩
    refine carries_eq (carries_of_computes hR) fun x => ?_
    have hex : (∃ i : Fin (n + 1), F i x = true) ↔
        (∃ i : Fin n, F i.castSucc x = true) ∨ F (Fin.last n) x = true := by
      constructor
      · rintro ⟨i, hi⟩
        by_cases hlast : i = Fin.last n
        · exact Or.inr (hlast ▸ hi)
        · exact Or.inl ⟨⟨i.1, Nat.lt_of_le_of_ne (Fin.le_last i) (fun h => hlast (Fin.ext h))⟩, hi⟩
      · rintro (⟨j, hj⟩ | hlast)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last n, hlast⟩
    by_cases h1 : ∃ i : Fin n, F i.castSucc x = true <;> cases h2 : F (Fin.last n) x <;>
      simp [hex, h1, h2]

/-- Disjunction over a `Fintype α` in `Fintype.card α` gates. -/
theorem carries_or_fintype {k s : ℕ} {α : Type*} [Fintype α] {P : Prog k s}
    {F : α → (Fin k → Bool) → Bool}
    (h0 : Carries P (fun _ => false)) (hF : ∀ a, Carries P (F a)) :
    ∃ Q : Prog k (s + Fintype.card α), (∀ h, Carries P h → Carries Q h) ∧
      Carries Q (fun x => decide (∃ a : α, F a x = true)) := by
  let e := Fintype.equivFin α
  obtain ⟨Q, o, hQ⟩ := carries_or_fin (Fintype.card α) h0 (F := fun i => F (e.symm i))
    (fun i => hF (e.symm i))
  refine ⟨Q, o, carries_eq hQ fun x => ?_⟩
  simp only [decide_eq_decide]
  exact ⟨fun ⟨a, ha⟩ => ⟨e a, by simpa using ha⟩, fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩⟩

/-- Apply a `c`-gate builder across every `i : Fin m`, costing `c * m` gates total. -/
theorem carries_family {k c : ℕ} (m : ℕ) :
    ∀ {s : ℕ} {P : Prog k s} {G : Fin m → (Fin k → Bool) → Bool},
      (∀ {s' : ℕ} {Q : Prog k s'}, (∀ h, Carries P h → Carries Q h) →
        ∀ i : Fin m, ∃ R : Prog k (s' + c), (∀ h, Carries Q h → Carries R h) ∧ Carries R (G i)) →
      ∃ Q : Prog k (s + c * m), (∀ h, Carries P h → Carries Q h) ∧ ∀ i : Fin m, Carries Q (G i) := by
  induction m with
  | zero =>
    intro s P G _
    exact ⟨P, fun _ h => h, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro s P G build
    obtain ⟨Q, oQ, hQ⟩ := ih (P := P) (G := fun i => G i.castSucc)
      (fun o i => build o i.castSucc)
    obtain ⟨R, oR, hR⟩ := build oQ (Fin.last m)
    obtain ⟨S, oS⟩ := carries_cast (by ring : s + c * m + c = s + c * (m + 1)) R
    refine ⟨S, fun h hh => oS _ (oR _ (oQ _ hh)), fun i => ?_⟩
    rcases Fin.lastCases (motive := fun i => Carries S (G i))
      (oS _ hR) (fun j => oS _ (oR _ (hQ j))) i with hi
    exact hi

/-- Apply a `c`-gate builder across every `a : α` (`[Fintype α]`), costing `c * Fintype.card α` gates. -/
theorem carries_fintype_family {k c s : ℕ} {α : Type*} [Fintype α] {P : Prog k s}
    {G : α → (Fin k → Bool) → Bool}
    (build : ∀ {s' : ℕ} {Q : Prog k s'}, (∀ h, Carries P h → Carries Q h) →
      ∀ a : α, ∃ R : Prog k (s' + c), (∀ h, Carries Q h → Carries R h) ∧ Carries R (G a)) :
    ∃ Q : Prog k (s + c * Fintype.card α), (∀ h, Carries P h → Carries Q h) ∧
      ∀ a : α, Carries Q (G a) := by
  let e := Fintype.equivFin α
  obtain ⟨Q, o, hQ⟩ := carries_family (c := c) (Fintype.card α) (P := P)
    (G := fun i => G (e.symm i)) (fun o' i => build o' (e.symm i))
  refine ⟨Q, o, fun a => ?_⟩
  simpa using hQ (e a)

/-! ### Binary numeral bit extraction for `Circuits.index` -/

theorem sum_two_pow_lt (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sum_filter_lt_pow_lt {k : ℕ} (x : Fin k → Bool) (i : ℕ) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i),
      (if x m then 1 else 0) * 2 ^ m.1) < 2 ^ i := by
  calc (∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i),
        (if x m then 1 else 0) * 2 ^ m.1)
      ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i), 2 ^ m.1 := by
        refine Finset.sum_le_sum fun m _ => ?_; cases x m <;> simp
    _ = ∑ t ∈ (Finset.univ.filter (fun m : Fin k => m.1 < i)).image Fin.val, 2 ^ t := by
        rw [Finset.sum_image (fun a _ b _ hab => Fin.ext hab)]
    _ ≤ ∑ t ∈ Finset.range i, 2 ^ t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨m, hm, rfl⟩
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
    _ < 2 ^ i := sum_two_pow_lt i

/-- Bit `i` of `(index k x : ℕ)` equals `x i` for every `i : Fin k`. -/
theorem testBit_index (k : ℕ) (x : Fin k → Bool) (i : Fin k) :
    (index k x : ℕ).testBit i.1 = x i := by
  have hsplit : (index k x : ℕ) =
      (∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i.1),
        (if x m then 1 else 0) * 2 ^ m.1) +
      ((if x i then 1 else 0) * 2 ^ i.1 +
       2 ^ (i.1 + 1) * ∑ m ∈ Finset.univ.filter (fun m : Fin k => i.1 < m.1),
        (if x m then 1 else 0) * 2 ^ (m.1 - (i.1 + 1))) := by
    rw [index_apply]
    have huniv : (Finset.univ : Finset (Fin k)) =
        Finset.univ.filter (fun m : Fin k => m.1 < i.1) ∪
        ({i} ∪ Finset.univ.filter (fun m : Fin k => i.1 < m.1)) := by
      ext m
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
        true_and, true_iff]
      rcases lt_trichotomy m.1 i.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr h)
    have hdisj1 : Disjoint (Finset.univ.filter (fun m : Fin k => m.1 < i.1))
        ({i} ∪ Finset.univ.filter (fun m : Fin k => i.1 < m.1)) := by
      simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_singleton]
      rintro m hlt (rfl | hgt) <;> omega
    have hdisj2 : Disjoint ({i} : Finset (Fin k))
        (Finset.univ.filter (fun m : Fin k => i.1 < m.1)) := by simp
    conv_lhs => rw [huniv]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hexp : m.1 = (i.1 + 1) + (m.1 - (i.1 + 1)) := by omega
    conv_lhs => rw [hexp, pow_add]
    ring
  have hlow_lt := sum_filter_lt_pow_lt x i.1
  rw [Nat.testBit_eq_decide_div_mod_eq, hsplit]
  set low := ∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i.1),
      (if x m then 1 else 0) * 2 ^ m.1
  set hi_sum := ∑ m ∈ Finset.univ.filter (fun m : Fin k => i.1 < m.1),
      (if x m then 1 else 0) * 2 ^ (m.1 - (i.1 + 1))
  have hpos : 0 < 2 ^ i.1 := by positivity
  have hrew : low + ((if x i then 1 else 0) * 2 ^ i.1 + 2 ^ (i.1 + 1) * hi_sum) =
      low + ((if x i then 1 else 0) + 2 * hi_sum) * 2 ^ i.1 := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlow_lt, Nat.zero_add]
  cases x i <;> simp [Nat.add_mul_mod_self_left]

/-- Suffix-OR characterization of `i < (index k x).size`. -/
theorem lt_size_index_iff (k : ℕ) (x : Fin k → Bool) (i : Fin k) :
    i.1 < (index k x : ℕ).size ↔ ∃ m : Fin k, i.1 ≤ m.1 ∧ x m = true := by
  rw [Nat.lt_size]
  constructor
  · intro hle
    by_contra hno
    have hno' : ∀ m : Fin k, i.1 ≤ m.1 → x m = false := by
      intro m him
      cases hxm : x m
      · rfl
      · exact False.elim (hno ⟨m, him, hxm⟩)
    have hsub : (index k x : ℕ) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin k => m.1 < i.1),
          (if x m then 1 else 0) * 2 ^ m.1 := by
      rw [index_apply]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro m _ hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm
      simp [hno' m hm]
    have hlt := sum_filter_lt_pow_lt x i.1
    omega
  · rintro ⟨m, him, hxm⟩
    rw [index_apply]
    have hterm : 2 ^ m.1 ≤ ∑ t : Fin k, (if x t then 1 else 0) * 2 ^ (t : ℕ) := by
      have hsingle := Finset.single_le_sum
        (f := fun t : Fin k => (if x t then 1 else 0) * 2 ^ (t : ℕ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)
      simpa [hxm] using hsingle
    exact (Nat.pow_le_pow_right (by omega) him).trans hterm

/-! ### Linear-size circuits for `2`-automatic sequences (`3 m k + 3` gates) -/

/-- One input digit across `m` kernel functions costs `3 * n` gates for the first `n` functions. -/
theorem layer {k s m : ℕ} {P : Prog k s} {c : (Fin k → Bool) → Bool}
    {V : Fin m → (Fin k → Bool) → Bool}
    (a b : Fin m → Fin m) (hc : Carries P c) (hV : ∀ g, Carries P (V g)) :
    ∀ n, ∃ Q : Prog k (s + 3 * n), (∀ h, Carries P h → Carries Q h) ∧
      ∀ g : Fin m, (g : ℕ) < n → Carries Q fun x => if c x then V (a g) x else V (b g) x
  | 0 => ⟨P, fun _ h => h, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨Q, o, q⟩ := layer a b hc hV n
    by_cases hn : n < m
    · obtain ⟨R, o', r⟩ := mux (o _ hc) (o _ (hV (a ⟨n, hn⟩))) (o _ (hV (b ⟨n, hn⟩)))
      refine ⟨R, fun h hh => o' _ (o _ hh), fun g hg => ?_⟩
      by_cases e : (g : ℕ) = n
      · obtain rfl : g = ⟨n, hn⟩ := Fin.ext e
        exact r
      · exact o' _ (q g (by omega))
    · obtain ⟨R, o', -⟩ := mux (o _ hc) (o _ hc) (o _ hc)
      exact ⟨R, fun h hh => o' _ (o _ hh), fun g _ => o' _ (q g (by omega))⟩

/-- If `val : Fin m → ℕ → Bool` satisfies `val g (2 * n + b.toNat) = val (step g b) n`, then on
`k ≥ 1` binary digits `3 * m * k + 3` gates compute `x ↦ val g (N x)`. -/
theorem linear_circuit {k m : ℕ} (hk : 0 < k) (val : Fin m → ℕ → Bool)
    (step : Fin m → Bool → Fin m)
    (hstep : ∀ g n b, val g (2 * n + b.toNat) = val (step g b) n)
    (N : (Fin k → Bool) → ℕ) (hN : ∀ x, N x < 2 ^ k)
    (bit : ∀ x (i : Fin k), (N x).testBit i = x i) (g : Fin m) :
    ∃ P : Prog k (2 + 3 * m * k + 1), P.Computes fun x => val g (N x) := by
  have all : ∀ j, j ≤ k → ∃ P : Prog k (2 + 3 * m * j),
      ∀ g, Carries P fun x => val g (N x / 2 ^ (k - j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨P₂, ht, hf⟩ := carries_consts (k := k) hk
      refine ⟨P₂, fun g => ?_⟩
      have e : ∀ x, N x / 2 ^ (k - 0) = 0 := fun x => Nat.div_eq_of_lt (hN x)
      simp only [e]
      exact carries_const_bool ht hf (val g 0)
    | succ j ih =>
      intro hj
      obtain ⟨P, hP⟩ := ih (by omega)
      obtain ⟨Q, -, q⟩ := layer (fun g => step g true) (fun g => step g false)
        (carries_input ⟨k - (j + 1), by omega⟩ P) hP m
      have sz : 2 + 3 * m * j + 3 * m = 2 + 3 * m * (j + 1) := by rw [Nat.mul_succ]; omega
      refine sz ▸ ⟨Q, fun g => ?_⟩
      refine carries_eq (q g g.isLt) fun x => ?_
      have hb := bit x ⟨k - (j + 1), by omega⟩
      have hp : 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 := by
        rw [← Nat.pow_succ]; congr 1; omega
      have hd : N x / 2 ^ (k - (j + 1)) =
          2 * (N x / 2 ^ (k - j)) + (x ⟨k - (j + 1), by omega⟩).toNat := by
        rw [← hb, hp, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
        have := Nat.mod_two_eq_zero_or_one (N x / 2 ^ (k - (j + 1)))
        rcases this with h | h <;> simp [h] <;> omega
      rw [hd, hstep]
      cases x ⟨k - (j + 1), by omega⟩ <;> rfl
  obtain ⟨P, hP⟩ := all k (Nat.le_refl k)
  obtain ⟨Q, -, h⟩ := gate (fun a _ => a) (hP g) (hP g)
  exact ⟨Q, by simpa using h⟩

/-- Every `2`-automatic sequence `f` is computed on `k`-bit inputs (`k ≥ 1`) by a straight-line
program with `3 * Nat.card (kernel 2 f) * k + 3` binary gates. -/
theorem automatic_circuit_bound {f : ℕ → Bool} (hf : IsAutomatic 2 f) {k : ℕ} (hk : 0 < k) :
    ∃ P : Prog k (2 + 3 * Nat.card (kernel 2 f) * k + 1),
      P.Computes (fun x => f (index k x)) := by
  have hfin : (kernel 2 f).Finite := hf
  let _ : Fintype (kernel 2 f) := hfin.fintype
  let e : ↥(kernel 2 f) ≃ Fin (Nat.card (kernel 2 f)) :=
    (Fintype.equivFin (kernel 2 f)).trans (Equiv.cast (congrArg Fin Nat.card_eq_fintype_card.symm))
  let stepFn : Fin (Nat.card (kernel 2 f)) → Bool → Fin (Nat.card (kernel 2 f)) :=
    fun g b => e ⟨fun n => (e.symm g).1 (2 * n + b.toNat),
      mem_kernel_step (e.symm g).2 (by cases b <;> decide)⟩
  have hstep : ∀ g n b, (e.symm g).1 (2 * n + b.toNat) = (e.symm (stepFn g b)).1 n := by
    intro g n b
    dsimp only [stepFn]
    rw [Equiv.symm_apply_apply]
  let g₀ : Fin (Nat.card (kernel 2 f)) := e ⟨f, self_mem_kernel 2 f⟩
  have hg₀ : (e.symm g₀).1 = f := by
    dsimp only [g₀]
    rw [Equiv.symm_apply_apply]
  obtain ⟨P, hP⟩ := linear_circuit hk (fun g => (e.symm g).1) stepFn hstep
    (fun x => (index k x : ℕ)) (fun x => (index k x).isLt) (fun x i => testBit_index k x i) g₀
  rw [hg₀] at hP
  exact ⟨P, hP⟩

/-- If for some `k ≥ 1` no `Prog` with at most `3 * m * k + 3` gates computes `x ↦ f (index k x)`,
then `f` cannot be `2`-automatic with `2`-kernel of size at most `m`. -/
theorem not_isAutomatic_card_le_of_circuit_lower_bound {f : ℕ → Bool} (m : ℕ)
    {k : ℕ} (hk : 0 < k)
    (h : ∀ s : ℕ, s + 1 ≤ 3 * m * k + 3 →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun x => f (index k x))) :
    ¬ (IsAutomatic 2 f ∧ Nat.card (kernel 2 f) ≤ m) := by
  rintro ⟨hf, hle⟩
  obtain ⟨P, hP⟩ := automatic_circuit_bound hf hk
  have hsz : (2 + 3 * Nat.card (kernel 2 f) * k) + 1 ≤ 3 * m * k + 3 := by
    have : Nat.card (kernel 2 f) * k ≤ m * k := Nat.mul_le_mul_right k hle
    linarith
  exact h (2 + 3 * Nat.card (kernel 2 f) * k) hsz P hP

/-- Specialization to the Rule 30 center column `c`: a single `k ≥ 1` where `x ↦ c (index k x)`
requires more than `3 * m * k + 3` gates excludes any `2`-kernel for `c` of size at most `m`. -/
theorem center_not_isAutomatic_card_le_of_circuit_lower_bound (m : ℕ)
    {k : ℕ} (hk : 0 < k)
    (h : ∀ s : ℕ, s + 1 ≤ 3 * m * k + 3 →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun x => c (index k x))) :
    ¬ (IsAutomatic 2 c ∧ Nat.card (kernel 2 c) ≤ m) :=
  not_isAutomatic_card_le_of_circuit_lower_bound m hk h

/-- Superlinear circuit complexity (`s(k) ≠ O(k)`, stated with quantifier order
`∀ C : ℕ, ∃ᶠ k in atTop`) excludes `2`-automaticity. -/
theorem not_isAutomatic_of_superlinear_circuits {f : ℕ → Bool}
    (h : ∀ C : ℕ, ∃ᶠ k in atTop, ∀ s : ℕ, s + 1 ≤ C * k →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun x => f (index k x))) :
    ¬ IsAutomatic 2 f := by
  intro hf
  set m := Nat.card (kernel 2 f)
  obtain ⟨k, hk_hard, hk⟩ :=
    (h (3 * m + 3)).and_eventually (eventually_ge_atTop 1) |>.exists
  refine not_isAutomatic_card_le_of_circuit_lower_bound m hk ?_ ⟨hf, le_rfl⟩
  intro s hs
  exact hk_hard s (hs.trans (by nlinarith))

/-- Superlinear circuit complexity of `x ↦ c (index k x)` implies `Rule30Prize.Problem1`. -/
theorem problem1_of_superlinear_circuits
    (h : ∀ C : ℕ, ∃ᶠ k in atTop, ∀ s : ℕ, s + 1 ≤ C * k →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun x => c (index k x))) :
    Rule30Prize.Problem1 :=
  problem1_of_not_automatic le_rfl (not_isAutomatic_of_superlinear_circuits h)

/-! ### Bounded-window Turing machine simulation via `Carries` -/

theorem step_iter_h_bound (M : Machine) (c : Cfg M) :
    ∀ t : ℕ, c.h - t ≤ (step^[t] c).h ∧ (step^[t] c).h ≤ c.h + t
  | 0 => by simp
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := step_iter_h_bound M c t
    have hs := step_h (step^[t] c)
    omega

/-- `P` carries the one-hot encoding of `x ↦ c x` on the tape window `[lo, lo + W)`, together with
both Boolean constants, and `c x` is blank outside `[lo, lo + W)`. -/
structure CfgCarried (M : TM) {k s : ℕ} (P : Prog k s) (lo : ℤ) (W : ℕ)
    (c : (Fin k → Bool) → Cfg M.toMachine) : Prop where
  carries_true : Carries P (fun _ => true)
  carries_false : Carries P (fun _ => false)
  q_carried : ∀ q : M.Q, Carries P (fun x => decide ((c x).q = q))
  h_carried : ∀ j : Fin W, Carries P (fun x => decide ((c x).h = lo + j.1))
  tape_carried : ∀ (j : Fin W) (a : M.Γ),
    Carries P (fun x => decide ((c x).tape (lo + j.1) = a))
  outside_blank : ∀ x (p : ℤ), (p < lo ∨ lo + W ≤ p) → (c x).tape p = M.blank

theorem CfgCarried.cast {M : TM} {k s s' : ℕ} (hsz : s = s') {P : Prog k s}
    {lo : ℤ} {W : ℕ} {c : (Fin k → Bool) → Cfg M.toMachine}
    (h : CfgCarried M P lo W c) :
    ∃ Q : Prog k s', CfgCarried M Q lo W c := by
  subst hsz; exact ⟨P, h⟩

/-- Gate cost of one unrolled machine step on a window of width `W`. -/
def stepGates (M : TM) (W : ℕ) : ℕ :=
  let nQ := Fintype.card M.Q
  let nΓ := Fintype.card M.Γ
  (2 * W) * nΓ + 1 * (nQ * nΓ) + nQ + nQ * nΓ * nQ + nQ * nΓ * nΓ +
    (nQ * nΓ) * 3 + 5 * W + 1 * W + 3 * (W * nΓ)

/-- One step of `M` preserves `CfgCarried` at the cost of `stepGates M W` gates whenever `c x`'s
head lies in `[lo, lo + W)` for every input `x`. -/
theorem step_carries (M : TM) {k s : ℕ} {P : Prog k s} (lo : ℤ) (W : ℕ)
    (c : (Fin k → Bool) → Cfg M.toMachine)
    (hcw : CfgCarried M P lo W c)
    (hc : ∀ x, lo ≤ (c x).h ∧ (c x).h < lo + W) :
    ∃ Q : Prog k (s + stepGates M W),
      CfgCarried M Q lo W (fun x => step (c x)) := by
  -- 1. Scanned symbol: `sym a x = decide ((c x).tape (c x).h = a)` in `(2 * W) * |Γ|` gates.
  obtain ⟨P₁, o₁, hsym⟩ := carries_fintype_family (c := 2 * W) (α := M.Γ) (P := P)
    (G := fun a x => decide ((c x).tape (c x).h = a))
    (fun {s'} {Q} oQ a => by
      obtain ⟨Q₁, oQ₁, hhit⟩ := carries_family (c := 1) W (P := Q)
        (G := fun j x => (decide ((c x).h = lo + j.1) && decide ((c x).tape (lo + j.1) = a)))
        (fun o' j => by
          obtain ⟨R, oR, hR⟩ := gate (· && ·)
            (o' _ (oQ _ (hcw.h_carried j))) (o' _ (oQ _ (hcw.tape_carried j a)))
          exact ⟨R, oR, carries_of_computes hR⟩)
      obtain ⟨Q₂, oQ₂, hor⟩ := carries_or_fin W (P := Q₁)
        (oQ₁ _ (oQ _ hcw.carries_false)) hhit
      obtain ⟨Q₃, oQ₃⟩ := carries_cast (by ring : s' + 1 * W + W = s' + 2 * W) Q₂
      refine ⟨Q₃, fun f hf => oQ₃ _ (oQ₂ _ (oQ₁ _ hf)), carries_eq (oQ₃ _ hor) fun x => ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, decide_eq_decide]
      constructor
      · intro ha
        have hcx := hc x
        refine ⟨⟨((c x).h - lo).toNat, by omega⟩, ?_, ?_⟩
        · dsimp; omega
        · rw [show lo + (((c x).h - lo).toNat : ℤ) = (c x).h by omega]; exact ha
      · rintro ⟨j, hj, ha⟩
        rwa [hj])
  -- 2. State-symbol pairs: `pair (q, a)` in `1 * (|Q| * |Γ|)` gates.
  have hcard_prod : Fintype.card (M.Q × M.Γ) = Fintype.card M.Q * Fintype.card M.Γ :=
    Fintype.card_prod M.Q M.Γ
  obtain ⟨P₂_raw, o₂_raw, hpair_raw⟩ := carries_fintype_family (c := 1) (α := M.Q × M.Γ) (P := P₁)
    (G := fun p x => (decide ((c x).q = p.1) && decide ((c x).tape (c x).h = p.2)))
    (fun oQ p => by
      obtain ⟨R, oR, hR⟩ := gate (· && ·)
        (oQ _ (o₁ _ (hcw.q_carried p.1))) (oQ _ (hsym p.2))
      exact ⟨R, oR, carries_of_computes hR⟩)
  obtain ⟨P₂, o₂_cast⟩ := carries_cast (by rw [hcard_prod]) P₂_raw
  have o₂ : ∀ f, Carries P₁ f → Carries P₂ f := fun f hf => o₂_cast _ (o₂_raw _ hf)
  have hpair : ∀ p : M.Q × M.Γ,
      Carries P₂ (fun x => (decide ((c x).q = p.1) && decide ((c x).tape (c x).h = p.2))) :=
    fun p => o₂_cast _ (hpair_raw p)
  have hpair_iff : ∀ {β : Type} (fn : M.Q → M.Γ → β) (v : β) (x : Fin k → Bool),
      fn (c x).q ((c x).tape (c x).h) = v ↔
      ∃ p : M.Q × M.Γ,
        (if fn p.1 p.2 = v then
          (decide ((c x).q = p.1) && decide ((c x).tape (c x).h = p.2))
        else false) = true := by
    intro β fn v x
    constructor
    · intro hv; exact ⟨((c x).q, (c x).tape (c x).h), by simp [hv]⟩
    · rintro ⟨⟨q, a⟩, hp⟩
      by_cases hv : fn q a = v
      · simp only [hv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hp
        rw [hp.1, hp.2]; exact hv
      · simp [hv] at hp
  have hfalse₂ : Carries P₂ (fun _ => false) := o₂ _ (o₁ _ hcw.carries_false)
  -- 3. `active`: `x ↦ !M.halt (c x).q` in `|Q|` gates.
  obtain ⟨P₃, o₃, hact_raw⟩ := carries_or_fintype (α := M.Q) (P := P₂) hfalse₂
    (F := fun q x => if !M.halt q then decide ((c x).q = q) else false)
    (fun q => by
      by_cases hh : (!M.halt q) = true
      · simpa [hh] using o₂ _ (o₁ _ (hcw.q_carried q))
      · simpa [hh] using hfalse₂)
  have hact : Carries P₃ (fun x => !M.halt (c x).q) := by
    refine carries_eq hact_raw fun x => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · intro hh; exact ⟨(c x).q, by simp [hh]⟩
    · rintro ⟨q, hq⟩
      by_cases hh : (!M.halt q) = true
      · simp only [hh, ↓reduceIte, decide_eq_true_eq] at hq; rwa [hq]
      · simp [hh] at hq
  have hfalse₃ : Carries P₃ (fun _ => false) := o₃ _ hfalse₂
  -- 4. Next state `q' q1` in `(|Q| * |Γ|) * |Q|` gates.
  let nextQ (q : M.Q) (a : M.Γ) : M.Q := if M.halt q then q else (M.δ q a).1
  obtain ⟨P₄, o₄, hq'⟩ := carries_fintype_family (c := Fintype.card M.Q * Fintype.card M.Γ)
    (α := M.Q) (P := P₃)
    (G := fun q1 x => decide ((step (c x)).q = q1))
    (fun {s'} {Q} oQ q1 => by
      obtain ⟨R_raw, oR_raw, hR_raw⟩ := carries_or_fintype (α := M.Q × M.Γ) (P := Q)
        (oQ _ hfalse₃)
        (F := fun p x => if nextQ p.1 p.2 = q1 then
            (decide ((c x).q = p.1) && decide ((c x).tape (c x).h = p.2))
          else false)
        (fun p => by
          by_cases hp : nextQ p.1 p.2 = q1
          · simpa [hp] using oQ _ (o₃ _ (hpair p))
          · simpa [hp] using oQ _ hfalse₃)
      obtain ⟨R, oR⟩ := carries_cast (by rw [hcard_prod]) R_raw
      refine ⟨R, fun f hf => oR _ (oR_raw _ hf), carries_eq (oR _ hR_raw) fun x => ?_⟩
      simp only [decide_eq_decide]
      have hsq : (step (c x)).q = nextQ (c x).q ((c x).tape (c x).h) := by
        dsimp only [step, nextQ]; split_ifs <;> rfl
      rw [hsq]
      exact hpair_iff nextQ q1 x)
  have hfalse₄ : Carries P₄ (fun _ => false) := o₄ _ hfalse₃
  -- 5. Written symbol `writeSym a1` in `(|Q| * |Γ|) * |Γ|` gates.
  let nextSym (q : M.Q) (a : M.Γ) : M.Γ := (M.δ q a).2.1
  obtain ⟨P₅, o₅, hwSym⟩ := carries_fintype_family (c := Fintype.card M.Q * Fintype.card M.Γ)
    (α := M.Γ) (P := P₄)
    (G := fun a1 x => decide (nextSym (c x).q ((c x).tape (c x).h) = a1))
    (fun {s'} {Q} oQ a1 => by
      obtain ⟨R_raw, oR_raw, hR_raw⟩ := carries_or_fintype (α := M.Q × M.Γ) (P := Q)
        (oQ _ hfalse₄)
        (F := fun p x => if nextSym p.1 p.2 = a1 then
            (decide ((c x).q = p.1) && decide ((c x).tape (c x).h = p.2))
          else false)
        (fun p => by
          by_cases hp : nextSym p.1 p.2 = a1
          · simpa [hp] using oQ _ (o₄ _ (o₃ _ (hpair p)))
          · simpa [hp] using oQ _ hfalse₄)
      obtain ⟨R, oR⟩ := carries_cast (by rw [hcard_prod]) R_raw
      refine ⟨R, fun f hf => oR _ (oR_raw _ hf), carries_eq (oR _ hR_raw) fun x => ?_⟩
      simp only [decide_eq_decide]
      exact hpair_iff nextSym a1 x)
  have hfalse₅ : Carries P₅ (fun _ => false) := o₅ _ hfalse₄
  -- 6. Effective head move `mv i` (`0 = left, 1 = stay, 2 = right`) in `(nQ * nΓ) * 3` gates.
  let nextMv (q : M.Q) (a : M.Γ) : Move := if M.halt q then Move.stay else (M.δ q a).2.2
  let mvOfFin : Fin 3 → Move
    | ⟨0, _⟩ => Move.left
    | ⟨1, _⟩ => Move.stay
    | _ => Move.right
  obtain ⟨P₆, o₆, hmv⟩ := carries_family (c := Fintype.card M.Q * Fintype.card M.Γ) 3 (P := P₅)
    (G := fun i x => decide (nextMv (c x).q ((c x).tape (c x).h) = mvOfFin i))
    (fun {s'} {Q} oQ i => by
      obtain ⟨R_raw, oR_raw, hR_raw⟩ := carries_or_fintype (α := M.Q × M.Γ) (P := Q)
        (oQ _ hfalse₅)
        (F := fun p x => if nextMv p.1 p.2 = mvOfFin i then
            (decide ((c x).q = p.1) && decide ((c x).tape (c x).h = p.2))
          else false)
        (fun p => by
          by_cases hp : nextMv p.1 p.2 = mvOfFin i
          · simpa [hp] using oQ _ (o₅ _ (o₄ _ (o₃ _ (hpair p))))
          · simpa [hp] using oQ _ hfalse₅)
      obtain ⟨R, oR⟩ := carries_cast (by rw [hcard_prod]) R_raw
      refine ⟨R, fun f hf => oR _ (oR_raw _ hf), carries_eq (oR _ hR_raw) fun x => ?_⟩
      simp only [decide_eq_decide]
      exact hpair_iff nextMv (mvOfFin i) x)
  have cL : Carries P₆ (fun x => decide (nextMv (c x).q ((c x).tape (c x).h) = Move.left)) :=
    hmv ⟨0, by omega⟩
  have cS : Carries P₆ (fun x => decide (nextMv (c x).q ((c x).tape (c x).h) = Move.stay)) :=
    hmv ⟨1, by omega⟩
  have cR : Carries P₆ (fun x => decide (nextMv (c x).q ((c x).tape (c x).h) = Move.right)) :=
    hmv ⟨2, by omega⟩
  have hfalse₆ : Carries P₆ (fun _ => false) := o₆ _ hfalse₅
  have hh₆ : ∀ j : Fin W, Carries P₆ (fun x => decide ((c x).h = lo + j.1)) :=
    fun j => o₆ _ (o₅ _ (o₄ _ (o₃ _ (o₂ _ (o₁ _ (hcw.h_carried j))))))
  -- 7. Next head position `h' j` in `5 * W` gates.
  obtain ⟨P₇, o₇, hh'⟩ := carries_family (c := 5) W (P := P₆)
    (G := fun j x => decide ((step (c x)).h = lo + j.1))
    (fun {s'} {Q} oQ j => by
      have hprevL : Carries Q (fun x => if _ : j.1 + 1 < W then
          decide ((c x).h = lo + (j.1 + 1 : ℕ)) else false) := by
        by_cases hj : j.1 + 1 < W
        · simpa [hj] using oQ _ (hh₆ ⟨j.1 + 1, hj⟩)
        · simpa [hj] using oQ _ hfalse₆
      have hprevR : Carries Q (fun x => if _ : 0 < j.1 then
          decide ((c x).h = lo + (j.1 - 1 : ℕ)) else false) := by
        by_cases hj : 0 < j.1
        · simpa [hj] using oQ _ (hh₆ ⟨j.1 - 1, by omega⟩)
        · simpa [hj] using oQ _ hfalse₆
      obtain ⟨Q₁, oQ₁, gL⟩ := gate (· && ·) (oQ _ cL) hprevL
      obtain ⟨Q₂, oQ₂, gS⟩ := gate (· && ·) (oQ₁ _ (oQ _ cS)) (oQ₁ _ (oQ _ (hh₆ j)))
      obtain ⟨Q₃, oQ₃, gR⟩ := gate (· && ·) (oQ₂ _ (oQ₁ _ (oQ _ cR))) (oQ₂ _ (oQ₁ _ hprevR))
      obtain ⟨Q₄, oQ₄, gLS⟩ := gate (· || ·) (oQ₃ _ (oQ₂ _ (carries_of_computes gL)))
        (oQ₃ _ (carries_of_computes gS))
      obtain ⟨Q₅, oQ₅, gLSR⟩ := gate (· || ·) (carries_of_computes gLS)
        (oQ₄ _ (carries_of_computes gR))
      obtain ⟨Q_out, oQ_out⟩ := carries_cast (by omega : s' + 1 + 1 + 1 + 1 + 1 = s' + 5) Q₅
      refine ⟨Q_out, fun f hf => oQ_out _ (oQ₅ _ (oQ₄ _ (oQ₃ _ (oQ₂ _ (oQ₁ _ hf))))),
        carries_eq (oQ_out _ (carries_of_computes gLSR)) fun x => ?_⟩
      have hcx := hc x
      have hjlt := j.isLt
      have hstep_h : (step (c x)).h = (c x).h + (nextMv (c x).q ((c x).tape (c x).h)).shift := by
        dsimp only [step, nextMv]
        split_ifs <;> simp [Move.shift]
      rw [Bool.eq_iff_iff]
      cases hmv_x : nextMv (c x).q ((c x).tape (c x).h)
      · by_cases hj : j.1 + 1 < W <;> simp [hstep_h, hmv_x, Move.shift, hj] <;> omega
      · simp [hstep_h, hmv_x, Move.shift]
      · by_cases hj : 0 < j.1 <;> simp [hstep_h, hmv_x, Move.shift, hj] <;> omega)
  -- 8. Write mask `writeAt j x = (!M.halt (c x).q && decide ((c x).h = lo + j.1))` in `1 * W` gates.
  have hact₇ : Carries P₇ (fun x => !M.halt (c x).q) := o₇ _ (o₆ _ (o₅ _ (o₄ _ hact)))
  obtain ⟨P₈, o₈, hwAt⟩ := carries_family (c := 1) W (P := P₇)
    (G := fun j x => (!M.halt (c x).q && decide ((c x).h = lo + j.1)))
    (fun oQ j => by
      obtain ⟨R, oR, hR⟩ := gate (· && ·) (oQ _ hact₇) (oQ _ (o₇ _ (hh₆ j)))
      exact ⟨R, oR, carries_of_computes hR⟩)
  -- 9. Updated tape `tape' (j, a)` via `mux` in `3 * (W * |Γ|)` gates.
  have hcard_WΓ : Fintype.card (Fin W × M.Γ) = W * Fintype.card M.Γ := by
    rw [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨P₉_raw, o₉_raw, htape'_raw⟩ := carries_fintype_family (c := 3) (α := Fin W × M.Γ) (P := P₈)
    (G := fun ja x => decide ((step (c x)).tape (lo + ja.1.1) = ja.2))
    (fun {s'} {Q} oQ ja => by
      obtain ⟨R, oR, hR⟩ := mux
        (oQ _ (hwAt ja.1))
        (oQ _ (o₈ _ (o₇ _ (o₆ _ (hwSym ja.2)))))
        (oQ _ (o₈ _ (o₇ _ (o₆ _ (o₅ _ (o₄ _ (o₃ _ (o₂ _ (o₁ _ (hcw.tape_carried ja.1 ja.2))))))))))
      refine ⟨R, oR, carries_eq hR fun x => ?_⟩
      dsimp only [step, nextSym]
      by_cases hh : M.halt (c x).q = true
      · simp [hh]
      · have hh' : M.halt (c x).q = false := Bool.eq_false_iff.mpr hh
        by_cases hj : (c x).h = lo + ja.1.1
        · simp [hh', hj, Function.update_self]
        · simp [hh', hj, Function.update_of_ne (Ne.symm hj)])
  obtain ⟨P₉, o₉_cast⟩ := carries_cast (s' := s + stepGates M W) (by
    rw [hcard_WΓ]; dsimp only [stepGates]; ring) P₉_raw
  have o_all : ∀ f, Carries P f → Carries P₉ f :=
    fun f hf => o₉_cast _ (o₉_raw _ (o₈ _ (o₇ _ (o₆ _ (o₅ _ (o₄ _ (o₃ _ (o₂ _ (o₁ _ hf)))))))))
  refine ⟨P₉, o_all _ hcw.carries_true, o_all _ hcw.carries_false,
    fun q => o₉_cast _ (o₉_raw _ (o₈ _ (o₇ _ (o₆ _ (o₅ _ (hq' q)))))),
    fun j => o₉_cast _ (o₉_raw _ (o₈ _ (hh' j))),
    fun j a => o₉_cast _ (htape'_raw (j, a)),
    fun x p hp => ?_⟩
  have hcx := hc x
  have hne : p ≠ (c x).h := by omega
  rw [step_tape_of_ne (c x) hne]
  exact hcw.outside_blank x p hp

/-- `t` folds of `step_carries` on `[-(T_max : ℤ), -(T_max : ℤ) + (2 * T_max + k + 1))`. -/
theorem stepN_carries (M : TM) (T_max : ℕ) {k s : ℕ} {P : Prog k s}
    (c₀ : (Fin k → Bool) → Cfg M.toMachine)
    (hhead : ∀ x, (c₀ x).h = 0)
    (h₀ : CfgCarried M P (-(T_max : ℤ)) (2 * T_max + k + 1) c₀) :
    ∀ t ≤ T_max, ∃ Q : Prog k (s + t * stepGates M (2 * T_max + k + 1)),
      CfgCarried M Q (-(T_max : ℤ)) (2 * T_max + k + 1) (fun x => step^[t] (c₀ x)) := by
  intro t
  induction t with
  | zero =>
    intro _
    simpa only [Function.iterate_zero, id] using
      h₀.cast (by simp : s = s + 0 * stepGates M (2 * T_max + k + 1))
  | succ t ih =>
    intro ht
    obtain ⟨Q, hQ⟩ := ih (by omega)
    have hc : ∀ x, -(T_max : ℤ) ≤ (step^[t] (c₀ x)).h ∧
        (step^[t] (c₀ x)).h < -(T_max : ℤ) + (2 * T_max + k + 1 : ℕ) := by
      intro x
      have hbd := step_iter_h_bound M.toMachine (c₀ x) t
      have hh0 := hhead x
      omega
    obtain ⟨R, hR⟩ := step_carries M (-(T_max : ℤ)) (2 * T_max + k + 1) _ hQ hc
    have hR' : CfgCarried M R (-(T_max : ℤ)) (2 * T_max + k + 1)
        (fun x => step^[t + 1] (c₀ x)) := by
      simpa only [Function.iterate_succ_apply'] using hR
    exact hR'.cast (by ring)

theorem size_index_le (k : ℕ) (x : Fin k → Bool) : (index k x : ℕ).size ≤ k :=
  Nat.size_le.mpr (index k x).isLt

theorem initW_binWord_tape_out (M : TM) (zero : M.Γ) (k : ℕ) (x : Fin k → Bool)
    (p : ℤ) (hp : p < 0 ∨ (k : ℤ) ≤ p) :
    (initW M.toMachine id (binWord M.toMachine zero (index k x))).tape p = M.blank := by
  have hsize : (index k x : ℕ).size ≤ k := size_index_le k x
  have hlen : (binWord M.toMachine zero (index k x)).length = (index k x : ℕ).size := by
    simp [binWord]
  simp only [initW]
  rw [dite_eq_right_of_eq_false (eq_false (by omega))]

theorem initW_binWord_tape_in (M : TM) (zero : M.Γ) (k : ℕ) (x : Fin k → Bool)
    (i : Fin k) :
    (initW M.toMachine id (binWord M.toMachine zero (index k x))).tape (i.1 : ℤ) =
      if i.1 < (index k x : ℕ).size then
        (if x i then M.one else zero)
      else M.blank := by
  have hlen : (binWord M.toMachine zero (index k x)).length = (index k x : ℕ).size := by
    simp [binWord]
  by_cases hi : i.1 < (index k x : ℕ).size
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hi)]
    simp only [initW]
    rw [dite_eq_left_of_eq_true (eq_true ⟨Nat.cast_nonneg i.1, by omega⟩)]
    simp only [binWord, id, List.getElem_map, List.getElem_range, Int.toNat_natCast]
    rw [testBit_index k x i]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hi)]
    simp only [initW]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]

/-- Gate count of the initial configuration circuit: `2 + k² + 6 k |Γ|`. -/
def initGates (M : TM) (k : ℕ) : ℕ :=
  2 + k * k + 6 * (k * Fintype.card M.Γ)

/-- Initial circuit carrying `x ↦ initW M.toMachine id (binWord M.toMachine zero (index k x))`
on `[-(T_max : ℤ), -(T_max : ℤ) + (2 * T_max + k + 1))` via the suffix-OR over `x`. -/
theorem init_carries (M : TM) (zero : M.Γ) (T_max k : ℕ) (hk : 0 < k) :
    ∃ P : Prog k (initGates M k),
      CfgCarried M P (-(T_max : ℤ)) (2 * T_max + k + 1)
        (fun x => initW M.toMachine id (binWord M.toMachine zero (index k x))) := by
  obtain ⟨P₀, ht₀, hf₀⟩ := carries_consts (k := k) hk
  -- 1. Suffix-OR `inBounds i`: `x ↦ decide (i.1 < (index k x : ℕ).size)` in `k * k` gates.
  obtain ⟨P₁, o₁, hinB⟩ := carries_family (c := k) k (P := P₀)
    (G := fun i x => decide (i.1 < (index k x : ℕ).size))
    (fun {s'} {Q} oQ i => by
      obtain ⟨R, oR, hR⟩ := carries_or_fin k (P := Q) (oQ _ hf₀)
        (F := fun m x => if i.1 ≤ m.1 then x m else false)
        (fun m => by
          by_cases him : i.1 ≤ m.1
          · simpa [him] using carries_input m Q
          · simpa [him] using oQ _ hf₀)
      refine ⟨R, oR, carries_eq hR fun x => ?_⟩
      simp only [decide_eq_decide, lt_size_index_iff]
      constructor
      · rintro ⟨m, him, hxm⟩; exact ⟨m, by simp [him, hxm]⟩
      · rintro ⟨m, hm⟩
        by_cases him : i.1 ≤ m.1
        · simp only [him, ↓reduceIte] at hm; exact ⟨m, him, hm⟩
        · simp [him] at hm)
  -- 2. Input cell symbols `(i, a) : Fin k × M.Γ` via two multiplexers (`6` gates each).
  have hcard_kΓ : Fintype.card (Fin k × M.Γ) = k * Fintype.card M.Γ := by
    rw [Fintype.card_prod, Fintype.card_fin]
  obtain ⟨P₂_raw, o₂_raw, hcell_raw⟩ := carries_fintype_family (c := 6) (α := Fin k × M.Γ) (P := P₁)
    (G := fun ia x =>
      decide ((initW M.toMachine id (binWord M.toMachine zero (index k x))).tape (ia.1.1 : ℤ) = ia.2))
    (fun {s'} {Q} oQ ia => by
      have htQ : Carries Q (fun _ => true) := oQ _ (o₁ _ ht₀)
      have hfQ : Carries Q (fun _ => false) := oQ _ (o₁ _ hf₀)
      obtain ⟨R₁, oR₁, hbit⟩ := mux (carries_input ia.1 Q)
        (carries_const_bool htQ hfQ (decide (M.one = ia.2)))
        (carries_const_bool htQ hfQ (decide (zero = ia.2)))
      obtain ⟨R₂, oR₂, hfull⟩ := mux (oR₁ _ (oQ _ (hinB ia.1))) hbit
        (oR₁ _ (carries_const_bool htQ hfQ (decide (M.blank = ia.2))))
      obtain ⟨R₃, oR₃⟩ := carries_cast (by omega : s' + 3 + 3 = s' + 6) R₂
      refine ⟨R₃, fun f hf => oR₃ _ (oR₂ _ (oR₁ _ hf)), carries_eq (oR₃ _ hfull) fun x => ?_⟩
      rw [initW_binWord_tape_in]
      by_cases hi : ia.1.1 < (index k x : ℕ).size <;> cases x ia.1 <;> simp [hi])
  obtain ⟨P₂, o₂⟩ := carries_cast (by rw [hcard_kΓ]; rfl : _ = initGates M k) P₂_raw
  have ht₂ : Carries P₂ (fun _ => true) := o₂ _ (o₂_raw _ (o₁ _ ht₀))
  have hf₂ : Carries P₂ (fun _ => false) := o₂ _ (o₂_raw _ (o₁ _ hf₀))
  refine ⟨P₂, ht₂, hf₂,
    fun q => carries_const_bool ht₂ hf₂ (decide (M.start = q)),
    fun j => carries_const_bool ht₂ hf₂ (decide ((0 : ℤ) = -(T_max : ℤ) + j.1)),
    fun j a => ?_,
    fun x p hp => initW_binWord_tape_out M zero k x p (by omega)⟩
  by_cases hj : T_max ≤ j.1 ∧ j.1 < T_max + k
  · let i : Fin k := ⟨j.1 - T_max, by omega⟩
    refine carries_eq (o₂ _ (hcell_raw (i, a))) fun x => ?_
    have heq : -(T_max : ℤ) + (j.1 : ℤ) = (i.1 : ℤ) := by dsimp [i]; omega
    rw [heq]
  · refine carries_eq (carries_const_bool ht₂ hf₂ (decide (M.blank = a))) fun x => ?_
    rw [initW_binWord_tape_out M zero k x _ (by omega)]

/-- Terminal accepting-state disjunction (`|Q| + 1` gates), placing `M.accept ((c x).q)` on the
final wire so `Q.Computes` holds. -/
theorem accept_computes (M : TM) {k s : ℕ} {P : Prog k s} {lo : ℤ} {W : ℕ}
    {c : (Fin k → Bool) → Cfg M.toMachine} (hcw : CfgCarried M P lo W c) :
    ∃ Q : Prog k ((s + Fintype.card M.Q) + 1),
      Q.Computes (fun x => M.accept (c x).q) := by
  obtain ⟨Q₁, _, hor⟩ := carries_or_fintype (α := M.Q) (P := P) hcw.carries_false
    (F := fun q x => if M.accept q then decide ((c x).q = q) else false)
    (fun q => by
      by_cases ha : M.accept q = true
      · simpa [ha] using hcw.q_carried q
      · simpa [ha] using hcw.carries_false)
  have hacc : Carries Q₁ (fun x => M.accept (c x).q) := by
    refine carries_eq hor fun x => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · intro h; exact ⟨(c x).q, by simp [h]⟩
    · rintro ⟨q, hq⟩
      by_cases ha : M.accept q = true
      · simp only [ha, ↓reduceIte, decide_eq_true_eq] at hq; rwa [hq]
      · simp [ha] at hq
  obtain ⟨Q₂, -, hcomp⟩ := gate (fun a _ => a) hacc hacc
  exact ⟨Q₂, by simpa using hcomp⟩

/-- Machine-only constant bounding the gate count of `T_max`-step circuit simulation. -/
def simGateConst (M : TM) : ℕ :=
  let nQ := Fintype.card M.Q
  let nΓ := Fintype.card M.Γ
  16 + 2 * nQ + 16 * nΓ + nQ * nΓ * (nQ + nΓ + 4)

/-- If `M` decides `f` from binary digits in time `T`, and `T n ≤ T_max` for all `n < 2 ^ k`
(`k ≥ 1`), then some circuit `P : Prog k (s + 1)` of size
`s + 1 ≤ simGateConst M * (T_max + k + 1) ^ 2` computes `x ↦ f (index k x)`. -/
theorem stepProgN_gate_bound (M : TM) (zero : M.Γ) (f : ℕ → Bool) (T : ℕ → ℕ)
    (hM : DecidesBinInTime M.toMachine zero f T)
    {k : ℕ} (hk : 0 < k) (T_max : ℕ) (hT : ∀ n < 2 ^ k, T n ≤ T_max) :
    ∃ s : ℕ, s + 1 ≤ simGateConst M * (T_max + k + 1) ^ 2 ∧
      ∃ P : Prog k (s + 1), P.Computes (fun x => f (index k x)) := by
  obtain ⟨P₀, h₀⟩ := init_carries M zero T_max k hk
  obtain ⟨P₁, h₁⟩ := stepN_carries M T_max _ (fun _ => rfl) h₀ T_max le_rfl
  obtain ⟨P₂, h₂⟩ := accept_computes M h₁
  refine ⟨initGates M k + T_max * stepGates M (2 * T_max + k + 1) + Fintype.card M.Q, ?_, P₂,
    fun x => ?_⟩
  · set nQ := Fintype.card M.Q
    set nΓ := Fintype.card M.Γ
    set X := T_max + k + 1
    set W := 2 * T_max + k + 1
    set A := nQ * nΓ * (nQ + nΓ + 4)
    have hX1 : 1 ≤ X := by omega
    have hX2 : 1 ≤ X ^ 2 := by nlinarith
    have hkX : k ≤ X := by omega
    have hTX : T_max ≤ X := by omega
    have hWX : W ≤ 2 * X := by omega
    have hinit : initGates M k ≤ (3 + 6 * nΓ) * X ^ 2 := by
      have hk2 : k * k ≤ X ^ 2 := by nlinarith
      have hk1 : k ≤ X ^ 2 := le_trans hkX (by nlinarith)
      have hkn : k * nΓ ≤ X ^ 2 * nΓ := Nat.mul_le_mul_right nΓ hk1
      dsimp only [initGates, nΓ]
      linarith
    have hstep_eq : stepGates M W = nQ + A + (5 * nΓ + 6) * W := by
      dsimp only [stepGates, nQ, nΓ, A]; ring
    have hstep_le : stepGates M W ≤ (12 + nQ + 10 * nΓ + A) * X := by
      rw [hstep_eq]
      have h1 : nQ + A ≤ (nQ + A) * X := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : (5 * nΓ + 6) * W ≤ (5 * nΓ + 6) * (2 * X) := Nat.mul_le_mul_left _ hWX
      linarith
    have hT_step : T_max * stepGates M W ≤ (12 + nQ + 10 * nΓ + A) * X ^ 2 := by
      calc T_max * stepGates M W
          ≤ X * ((12 + nQ + 10 * nΓ + A) * X) := Nat.mul_le_mul hTX hstep_le
        _ = (12 + nQ + 10 * nΓ + A) * X ^ 2 := by ring
    have hacc : nQ + 1 ≤ (1 + nQ) * X ^ 2 := by
      calc nQ + 1 = (1 + nQ) * 1 := by ring
        _ ≤ (1 + nQ) * X ^ 2 := Nat.mul_le_mul_left _ hX2
    change initGates M k + T_max * stepGates M W + nQ + 1 ≤ (16 + 2 * nQ + 16 * nΓ + A) * X ^ 2
    linarith
  · rw [h₂ x]
    have hn : (index k x : ℕ) < 2 ^ k := (index k x).isLt
    have hRun : IsRun (runW M.toMachine id (binWord M.toMachine zero (index k x))) :=
      isRun_runW id _
    have hfrz := eq_of_halt hRun (hM (index k x)).1 (hT (index k x) hn)
    change M.accept (runW M.toMachine id (binWord M.toMachine zero (index k x)) T_max).q = _
    rw [hfrz]
    exact (hM (index k x)).2

/-! ### Exponential circuit lower bounds imply `Problem3Robust` -/

theorem sq_le_two_pow {q : ℕ} (hq : 4 ≤ q) : q ^ 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    calc (q + 1) ^ 2 ≤ 2 * q ^ 2 := by nlinarith
      _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (q + 1) := by rw [pow_succ']

/-- Exponential circuit lower bounds exclude `n^{o(1)}`-time one-tape machines: if for some
`d ≥ 1` and infinitely many `k`, no `Prog` with at most `2 ^ (k / d)` gates computes
`x ↦ f (index k x)`, then no one-tape Turing machine decides `f` in time `n^{o(1)}`. -/
theorem not_decidesBin_subpoly_of_exp_circuits {f : ℕ → Bool} {d : ℕ} (hd : 0 < d)
    (h : ∃ᶠ k in atTop, ∀ s : ℕ, s + 1 ≤ 2 ^ (k / d) →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun x => f (index k x))) :
    ¬ ∃ (M : TM) (zero : M.Γ) (T : ℕ → ℕ),
      DecidesBinInTime M.toMachine zero f T ∧ ∀ j : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → T n ^ j ≤ n := by
  rintro ⟨M, zero, T, hM, hT⟩
  obtain ⟨N, hN⟩ := hT (3 * d)
  set T_small := ∑ m ∈ Finset.range N, T m
  set C := simGateConst M
  set Q₀ := max (T_small + 6 * d + 6) (9 * C + 4)
  set K₀ := max 1 (3 * d * Q₀)
  obtain ⟨k, hk_hard, hkK⟩ := (h.and_eventually (eventually_ge_atTop K₀)).exists
  have hk : 0 < k := lt_of_lt_of_le Nat.one_pos (le_of_max_le_left hkK)
  let q := k / (3 * d)
  have hqQ : Q₀ ≤ q := by
    have hk_ge : 3 * d * Q₀ ≤ k := le_of_max_le_right hkK
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  have hk_le : k ≤ 3 * d * (q + 1) := by
    have h1 := Nat.div_add_mod k (3 * d)
    have h2 := Nat.mod_lt k (show 0 < 3 * d by positivity)
    change 3 * d * q + k % (3 * d) = k at h1
    linarith
  have hT_bound : ∀ n < 2 ^ k, T n ≤ T_small + 2 ^ (q + 1) := by
    intro n hn
    by_cases hnN : N ≤ n
    · have hpow : T n ^ (3 * d) < 2 ^ k := (hN n hnN).trans_lt hn
      have hk_lt : k ≤ (q + 1) * (3 * d) := by linarith
      have hpow2 : T n ^ (3 * d) < (2 ^ (q + 1)) ^ (3 * d) :=
        lt_of_lt_of_le hpow (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) hk_lt)
      have hle : T n ≤ 2 ^ (q + 1) := by
        by_contra hgt
        push Not at hgt
        exact not_le_of_gt hpow2 (Nat.pow_le_pow_left hgt.le (3 * d))
      exact le_trans hle (Nat.le_add_left _ _)
    · have hle : T n ≤ T_small :=
        Finset.single_le_sum (f := T) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      exact le_trans hle (Nat.le_add_right _ _)
  obtain ⟨s, hs, P, hP⟩ := stepProgN_gate_bound M zero f T hM hk (T_small + 2 ^ (q + 1)) hT_bound
  have hq4 : 4 ≤ q := le_trans (le_trans (by omega : 4 ≤ 9 * C + 4) (le_max_right _ _)) hqQ
  have hlin_sq : T_small + k + 1 ≤ q ^ 2 := by
    have h1 : T_small + 6 * d + 6 ≤ q := le_trans (le_max_left _ _) hqQ
    nlinarith
  have hlin_pow : T_small + k + 1 ≤ 2 ^ q := hlin_sq.trans (sq_le_two_pow hq4)
  have hbase : T_small + 2 ^ (q + 1) + k + 1 ≤ 3 * 2 ^ q := by
    rw [pow_succ']
    linarith
  have h9C : 9 * C ≤ 2 ^ q := by
    have h2 : 9 * C ≤ q := by
      have : 9 * C + 4 ≤ q := le_trans (le_max_right _ _) hqQ
      omega
    exact h2.trans Nat.lt_two_pow_self.le
  have h3q : 3 * q ≤ k / d := by
    have hdiv : (k / d) / 3 = q := by
      dsimp [q]; rw [Nat.div_div_eq_div_mul, Nat.mul_comm 3 d]
    have := Nat.div_mul_le_self (k / d) 3
    omega
  have hs_exp : s + 1 ≤ 2 ^ (k / d) := by
    calc s + 1 ≤ C * (T_small + 2 ^ (q + 1) + k + 1) ^ 2 := hs
      _ ≤ C * (3 * 2 ^ q) ^ 2 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase 2)
      _ = (9 * C) * (2 ^ q * 2 ^ q) := by ring
      _ ≤ 2 ^ q * (2 ^ q * 2 ^ q) := Nat.mul_le_mul_right _ h9C
      _ = 2 ^ (3 * q) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (k / d) := Nat.pow_le_pow_right (by norm_num) h3q
  exact hk_hard s hs_exp P hP

/-- Translate a kit machine `M : Rule30Problem3.Machine` into `OneTapeGap.TM` with the exact same
step count (`Sum.inl p` for active states, `Sum.inr b` for halted answer `b`). -/
def ofKitMachine (M : Rule30Problem3.Machine) : TM where
  Q := Fin (M.q + 1) ⊕ Bool
  Γ := Fin (M.s + 3)
  blank := ⟨0, by omega⟩
  one := ⟨2, by omega⟩
  start := Sum.inl ⟨0, by omega⟩
  halt := Sum.isRight
  accept := Sum.elim (fun _ => false) id
  δ := fun q a => match q with
    | Sum.inl p => match M.δ p a with
      | .inl b => (Sum.inr b, a, .stay)
      | .inr (p', a', .left) => (Sum.inl p', a', .left)
      | .inr (p', a', .stay) => (Sum.inl p', a', .stay)
      | .inr (p', a', .right) => (Sum.inl p', a', .right)
    | Sum.inr b => (Sum.inr b, a, .stay)
  instFintype := inferInstance
  instFintypeΓ := inferInstance

theorem decidesBinInTime_ofKitMachine (M : Rule30Problem3.Machine) {f : ℕ → Bool} {T : ℕ → ℕ}
    (hM : Rule30Problem3.Computes M f T) :
    DecidesBinInTime (ofKitMachine M).toMachine ⟨1, by omega⟩ f T := by
  intro n
  let M' := (ofKitMachine M).toMachine
  have hrel : ∀ t, match M.run n t with
      | .inl b => (runW M' id (binWord M' ⟨1, by omega⟩ n) t).q = Sum.inr b
      | .inr c => runW M' id (binWord M' ⟨1, by omega⟩ n) t = ⟨Sum.inl c.state, c.head, c.tape⟩ := by
    intro t
    induction t with
    | zero =>
      show initW M' id (binWord M' ⟨1, by omega⟩ n) = ⟨Sum.inl ⟨0, _⟩, 0, (M.init n).tape⟩
      refine Cfg.ext' rfl rfl (funext fun i => ?_)
      have key : (0 ≤ i ∧ 2 ^ i.toNat ≤ n) ↔
          (0 ≤ i ∧ i < ((binWord M' ⟨1, by omega⟩ n).length : ℤ)) := by
        simp only [binWord, List.length_map, List.length_range]
        exact ⟨fun ⟨h0, h1⟩ => ⟨h0, by have := Nat.lt_size.2 h1; omega⟩,
               fun ⟨h0, h1⟩ => ⟨h0, Nat.lt_size.1 (by omega)⟩⟩
      simp only [initW, Rule30Problem3.Machine.init]
      by_cases h1 : 0 ≤ i ∧ 2 ^ i.toNat ≤ n
      · rw [dite_eq_left_of_eq_true (eq_true (key.1 h1)), ite_eq_left_of_eq_true _ _ (eq_true h1)]
        simp only [binWord, id, List.getElem_map, List.getElem_range]
        cases n.testBit i.toNat <;> rfl
      · rw [dite_eq_right_of_eq_false (eq_false fun h => h1 (key.2 h)),
            ite_eq_right_of_eq_false _ _ (eq_false h1)]
        rfl
    | succ t ih =>
      rw [(isRun_runW (M := M') id _) t]
      dsimp only [Rule30Problem3.Machine.run]
      cases hr : M.run n t with
      | inl b =>
        rw [hr] at ih
        have hh : M'.halt (runW M' id (binWord M' ⟨1, by omega⟩ n) t).q = true := by
          rw [ih]; rfl
        rw [step_of_halt hh, ih]
      | inr c =>
        rw [hr] at ih
        rw [ih]
        dsimp only [Rule30Problem3.Cfg.step]
        cases hδ : M.δ c.state (c.tape c.head) with
        | inl b =>
          rw [step_eq rfl]
          simp [M', ofKitMachine, hδ]
        | inr val =>
          rcases val with ⟨p', a', mv⟩
          rw [step_eq rfl]
          refine Cfg.ext' ?_ ?_ ?_
          · cases mv <;> simp [M', ofKitMachine, hδ]
          · cases mv <;> simp [M', ofKitMachine, hδ, Rule30Problem3.Move.apply, Move.shift,
              sub_eq_add_neg]
          · funext i
            cases mv <;> by_cases hi : i = c.head <;>
              simp [M', ofKitMachine, hδ, hi, Function.update_apply]
  have hT := hrel (T n)
  rw [hM n] at hT
  rw [hT]
  exact ⟨rfl, rfl⟩

/-- Exponential circuit lower bounds imply `Rule30Problem3.Problem3Robust`: if for some `d ≥ 1`
and infinitely many `k`, no `Prog` with at most `2 ^ (k / d)` gates computes `x ↦ c (index k x)`,
then no Turing machine computes `center n` in time `n^{o(1)}`. -/
theorem problem3Robust_of_exp_circuits {d : ℕ} (hd : 0 < d)
    (h : ∃ᶠ k in atTop, ∀ s : ℕ, s + 1 ≤ 2 ^ (k / d) →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun x => c (index k x))) :
    Rule30Problem3.Problem3Robust := by
  rintro ⟨M, T, hM, hT⟩
  exact not_decidesBin_subpoly_of_exp_circuits hd h
    ⟨ofKitMachine M, ⟨1, by omega⟩, T, decidesBinInTime_ofKitMachine M hM, hT⟩

/-- By Shannon's counting bound (`Circuits.ae_circuit_lower_bound_trace`), the `2 ^ (k / 2)`
hypothesis of `problem3Robust_of_exp_circuits` holds for almost every initial configuration. -/
theorem ae_exp_circuits_trace :
    ∀ᵐ x ∂(RandomConfigurations.coins ℤ), ∀ᶠ k in atTop, ∀ s : ℕ, s + 1 ≤ 2 ^ (k / 2) →
      ∀ P : Prog k (s + 1), ¬ P.Computes (fun y => Genericity.trace x (index k y)) := by
  filter_upwards [ae_circuit_lower_bound_trace] with x hx
  filter_upwards [hx, eventually_ge_atTop 34] with k hk hk34 s hs
  refine hk s (hs.trans ?_)
  have hq17 : 17 ≤ k / 2 := by omega
  have h8k : 8 * k ≤ 2 ^ (k - k / 2) := by
    calc 8 * k ≤ 8 * (2 * (k / 2) + 1) := by omega
      _ ≤ (k / 2) ^ 2 := by nlinarith
      _ ≤ 2 ^ (k / 2) := sq_le_two_pow (by omega)
      _ ≤ 2 ^ (k - k / 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine Nat.le_div_iff_mul_le (by omega) |>.mpr ?_
  calc 2 ^ (k / 2) * (8 * k) ≤ 2 ^ (k / 2) * 2 ^ (k - k / 2) := Nat.mul_le_mul_left _ h8k
    _ = 2 ^ k := by rw [← pow_add]; congr 1; omega


end Rule30Equivalents.MachineToCircuit
