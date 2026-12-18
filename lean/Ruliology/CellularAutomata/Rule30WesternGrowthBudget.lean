module

public import Std
public import Ruliology.CellularAutomata.Rule30WesternForkBudget

@[expose] public section

/-!
# Rule 30: western growth budget under eventual alternation

Two consequences of the forbidden western quartet (`Rule30WesternReferences.SeedBudget.exclude`)
and of its counting form (`Rule30WesternForkBudget.late_extension_budget`).

* `no_alternation_of_limit_quartet`: the quartet may be taken among *limit words*. If one limit
  word `R` of the late western words has three limit siblings departing from it at depths `d`,
  `d+2` and `d+4`, `d ≥ 14`, the centre does not eventually alternate. No age cutoff appears:
  limit words are approached after every cutoff.
* `growth_step`, `growth_bound`, `late_count_le`: let `lateCount A n` be the number of distinct
  words of length `n` that are prefixes of `west t` for some age `t ≥ A`. Under eventual
  alternation, from the uniform-entry deadline on, `lateCount A (D+6) ≤ 16 * lateCount A D` for
  `D ≥ 14`, hence `lateCount A (14+6k) ≤ 2^(14+4k)`: the late western words grow at rate at most
  `2^(2/3)` per cell, against `2` for all words.
* `no_alternation_of_growth`: more than `2^(14+4k)` late western words of length `14+6k`, for some
  `k` after every age cutoff, exclude an eventually alternating centre.

None of these statements settles a prize problem: the hypotheses of the criteria are not proved here.
-/

namespace Ruliology.CellularAutomata.Rule30WesternGrowthBudget

open Ruliology.CellularAutomata Rule30Jen
open Rule30WesternForkBudget
open Rule30WesternReferences

local notation "west" => Rule30WesternReferences.Recurrent.west
local notation "Word" => Rule30WesternReferences.Recurrent.Word
local notation "Departure" => Rule30WesternReferences.Recurrent.Departure
local notation "Limit" => Rule30WesternReferences.Recurrent.Limit

/-! ## Limit words -/

private theorem late_departure {S R : Word} {d n A : Nat} (hn : d+1 ≤ n)
    (l : Limit west (fun _ => True) S) (p : Departure S R d) :
    ∃ s ≥ A, Departure (west s) R d := by
  obtain ⟨s,hs,_,v⟩ := l n A
  exact ⟨s,hs,fun j hj => (v j (by omega)).trans (p.1 j hj),
    fun e => p.2 ((v d (by omega)).symm.trans e)⟩

/-- A limit word with three limit siblings at depths `d`, `d+2`, `d+4` rules out an eventually
alternating centre. -/
theorem no_alternation_of_limit_quartet {R S₁ S₂ S₃ : Word} {d : Nat} (hd : 14 ≤ d)
    (lR : Limit west (fun _ => True) R) (l₁ : Limit west (fun _ => True) S₁)
    (l₂ : Limit west (fun _ => True) S₂) (l₃ : Limit west (fun _ => True) S₃)
    (p₁ : Departure S₁ R d) (p₂ : Departure S₂ R (d+2)) (p₃ : Departure S₃ R (d+4)) :
    ¬ ∃ T, Rule30AlternatingArrivals.AltCenter T := by
  rintro ⟨T,alt⟩
  obtain ⟨v,hv,_,pv⟩ := lR (d+5) (T+70)
  obtain ⟨s,hs,ps⟩ := late_departure (A := T+70) (Nat.le_refl _) l₁ p₁
  obtain ⟨t,ht,pt⟩ := late_departure (A := T+70) (Nat.le_refl _) l₂ p₂
  obtain ⟨u,hu,pu⟩ := late_departure (A := T+70) (Nat.le_refl _) l₃ p₃
  exact SeedBudget.exclude alt hd hs ht hu hv ps pt pu pv

/-! ## Counting late western words -/

/-- `w` is the prefix of some western word at age at least `A`. -/
noncomputable def late (A : Nat) (w : List Bool) : Bool := by
  classical
  exact decide (∃ t ≥ A, ∀ j < w.length, w[j]? = some (west t j))

theorem late_iff {A : Nat} {w : List Bool} :
    late A w = true ↔ ∃ t ≥ A, ∀ j < w.length, w[j]? = some (west t j) := by
  classical
  simp [late]

/-- The number of distinct late western words of length `n`. -/
noncomputable def lateCount (A n : Nat) : Nat := mass (build (late A) n)

/-- `lateCount` counts exactly the late western words of length `n`, each once. -/
theorem lateCount_spec (A n : Nat) :
    ∃ L : List (List Bool), L.Nodup ∧ L.length = lateCount A n ∧
      ∀ w, w ∈ L ↔ late A w = true ∧ w.length = n :=
  ⟨(traces (build (late A) n)).map Prod.fst, words_nodup _,
    by simp [lateCount, mass_traces], words_exact (late A) n⟩

theorem mass_build_le_pow (p : List Bool → Bool) (n : Nat) : mass (build p n) ≤ 2^n := by
  induction n generalizing p with
  | zero => cases h : p [] <;> simp [build, h, mass]
  | succ n ih =>
    have a := ih (fun w => p (false::w))
    have b := ih (fun w => p (true::w))
    simp only [build, mass, Nat.pow_succ]
    omega

theorem mass_build_mono {p q : List Bool → Bool} (n : Nat)
    (h : ∀ w, w.length = n → p w = true → q w = true) :
    mass (build p n) ≤ mass (build q n) := by
  induction n generalizing p q with
  | zero =>
    cases hp : p [] with
    | false => simp [build, hp, mass]
    | true => simp [build, hp, h [] rfl hp, mass]
  | succ n ih =>
    have a := ih (p := fun w => p (false::w)) (q := fun w => q (false::w))
      (fun w hw => h (false::w) (by simp [hw]))
    have b := ih (p := fun w => p (true::w)) (q := fun w => q (true::w))
      (fun w hw => h (true::w) (by simp [hw]))
    simp only [build, mass]
    omega

/-- Splitting a prefix tree at depth `m`: if every subtree below a word of length `m` has at most
`c` leaves, and is empty unless the word satisfies `q`, the whole tree has at most `c` times as
many leaves as the tree of `q`. -/
theorem mass_build_split (c k : Nat) : ∀ (m : Nat) (p q : List Bool → Bool),
    (∀ u, u.length = m → mass (build (fun w => p (u ++ w)) k) ≤ c) →
    (∀ u, u.length = m → q u = false → mass (build (fun w => p (u ++ w)) k) = 0) →
    mass (build p (m + k)) ≤ c * mass (build q m)
  | 0, p, q, hc, hz => by
    have e : build p (0 + k) = build (fun w => p ([] ++ w)) k := by simp
    rw [e]
    cases hq : q [] with
    | false =>
      have z := hz [] rfl hq
      simp only [List.nil_append] at z ⊢
      simp [z]
    | true => simpa [build, hq, mass] using hc [] rfl
  | m+1, p, q, hc, hz => by
    have a := mass_build_split c k m (fun w => p (false::w)) (fun w => q (false::w))
      (fun u hu => by simpa using hc (false::u) (by simp [hu]))
      (fun u hu hq => by simpa using hz (false::u) (by simp [hu]) hq)
    have b := mass_build_split c k m (fun w => p (true::w)) (fun w => q (true::w))
      (fun u hu => by simpa using hc (true::u) (by simp [hu]))
      (fun u hu hq => by simpa using hz (true::u) (by simp [hu]) hq)
    rw [show m + 1 + k = (m + k) + 1 by omega]
    simp only [build, mass, Nat.mul_add]
    omega

theorem mass_build_eq_zero {p : List Bool → Bool} {n : Nat}
    (h : ∀ w, w.length = n → p w = false) : mass (build p n) = 0 := by
  have e := mass_build_mono (p := p) (q := fun _ => false) n
    (fun w hw hp => by rw [h w hw] at hp; exact hp)
  have z : ∀ m, mass (build (fun _ => false) m) = 0 := by
    intro m
    induction m with
    | zero => simp [build, mass]
    | succ m ih => simp only [build, mass]; omega
  have := z n
  omega

private theorem late_prefix {A : Nat} {u w : List Bool} (h : late A (u ++ w) = true) :
    late A u = true := by
  obtain ⟨t,ht,v⟩ := late_iff.mp h
  refine late_iff.mpr ⟨t,ht,fun j hj => ?_⟩
  rw [← List.getElem?_append_left hj]
  exact v j (by simp; omega)

private theorem late_continuation {A D : Nat} {u w : List Bool} (hu : u.length = D)
    (hw : w.length = 6) (h : late A (u ++ w) = true) :
    continuations A D (fun j => u.getD j false) w = true := by
  obtain ⟨t,ht,v⟩ := late_iff.mp h
  refine continuation_iff.mpr ⟨t,ht,fun j hj => ?_,?_⟩
  · have e := v j (by simp; omega)
    rw [List.getElem?_append_left (by omega)] at e
    simp [List.getD_eq_getElem?_getD, e]
  · apply List.ext_getElem?
    intro i
    by_cases hi : i < 6
    · rw [sixAt_bit _ _ _ hi]
      have e := v (D+i) (by simp; omega)
      rw [List.getElem?_append_right (by omega), show D+i-u.length = i by omega] at e
      exact e.symm
    · have l : (sixAt t D).length = 6 := by simp [sixAt]
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Six more cells multiply the number of late western words by at most sixteen. -/
theorem growth_step {T A D : Nat} (alt : Rule30AlternatingArrivals.AltCenter T)
    (hA : T+70 ≤ A) (hD : 14 ≤ D) :
    lateCount A (D+6) ≤ 16 * lateCount A D := by
  apply mass_build_split 16 6 D (late A) (late A)
  · intro u hu
    calc mass (build (fun w => late A (u ++ w)) 6)
        ≤ mass (build (continuations A D (fun j => u.getD j false)) 6) :=
          mass_build_mono 6 (fun w hw h => late_continuation hu hw h)
      _ ≤ 16 := late_extension_budget alt hA hD _
  · intro u _ hq
    apply mass_build_eq_zero
    intro w _
    cases h : late A (u ++ w) with
    | false => rfl
    | true => rw [late_prefix h] at hq; exact hq

theorem growth_bound {T A D : Nat} (alt : Rule30AlternatingArrivals.AltCenter T)
    (hA : T+70 ≤ A) (hD : 14 ≤ D) (k : Nat) :
    lateCount A (D+6*k) ≤ 16^k * lateCount A D := by
  induction k with
  | zero => simp
  | succ k ih =>
    have s := growth_step alt hA (show 14 ≤ D+6*k by omega)
    rw [show D+6*(k+1) = D+6*k+6 by omega, Nat.pow_succ]
    calc lateCount A (D+6*k+6) ≤ 16 * lateCount A (D+6*k) := s
      _ ≤ 16 * (16^k * lateCount A D) := Nat.mul_le_mul_left 16 ih
      _ = 16^k * 16 * lateCount A D := by
        rw [← Nat.mul_assoc, Nat.mul_comm 16 (16^k)]

/-- Under eventual alternation the late western words of length `14+6k` number at most
`2^(14+4k)`: growth rate at most `2^(2/3)` per cell. -/
theorem late_count_le {T A : Nat} (alt : Rule30AlternatingArrivals.AltCenter T)
    (hA : T+70 ≤ A) (k : Nat) :
    lateCount A (14+6*k) ≤ 2^(14+4*k) := by
  have g := growth_bound alt hA (Nat.le_refl 14) k
  have b := mass_build_le_pow (late A) 14
  have e : 2^(14+4*k) = 16^k * 2^14 := by
    rw [Nat.pow_add, Nat.mul_comm, Nat.pow_mul]
  rw [e]
  exact Nat.le_trans g (Nat.mul_le_mul_left _ b)

/-- To rule out eventual alternation, it suffices that after every age cutoff, for some `k`, more
than `2^(14+4k)` distinct western words of length `14+6k` occur. -/
theorem no_alternation_of_growth
    (h : ∀ A, ∃ k, 2^(14+4*k) < lateCount A (14+6*k)) :
    ¬ ∃ T, Rule30AlternatingArrivals.AltCenter T := by
  rintro ⟨T,alt⟩
  obtain ⟨k,hk⟩ := h (T+70)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hk (late_count_le alt (Nat.le_refl _) k))

end Ruliology.CellularAutomata.Rule30WesternGrowthBudget
