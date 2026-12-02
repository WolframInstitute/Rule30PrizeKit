module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Periodically driven Rule 30 left integers and low-bit complexity

Packing the singleton's left half gives the recurrence
`L(t+1) = ((L(t) >> 1) XOR (L(t) OR (L(t) << 1))) XOR b(t)`,
where `b(t)` records two consecutive black centre ticks. The bit-length
grows by one from any positive finite integer seed. On every driver phase,
the low-bit residue and the corresponding parity factor determine each
other. For a periodic driver this implies aperiodicity of the parity trace.

On a white run the first eastern cell is nondecreasing. This gives a
list of masked eastern words of size at most `3^((w+1)/3)`. If the centre
has eventual period P then P copies of this list cover the low-bit
residues of its driven left half at every width. The final theorems
give sufficient conditions for Problem 1 using residue counts, parity
factors, first repeats, or an arbitrary verified channel budget.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DrivenLeftComplexity

open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize

/-! ## Section 1: Universal Driven-`G` Bit-Length Growth, Aperiodicity, & Exact Phase Bijection -/

/-- The autonomous left-half integer map `G(L) = (L >>> 1) ^^^ (L ||| (L <<< 1))`. -/
def G (L : Nat) : Nat := (L >>> 1) ^^^ (L ||| (L <<< 1))

/-- Driven left-half integer orbit `L_{t+1} = G(L_t) ⊕ b_t`. -/
def drivenL (L₀ : Nat) (b : Nat → Bool) : Nat → Nat
  | 0 => L₀
  | t + 1 => G (drivenL L₀ b t) ^^^ (if b t then 1 else 0)

/-- Parity trace `a(t) = (drivenL L₀ b t).testBit 0`. -/
def drivenParity (L₀ : Nat) (b : Nat → Bool) (t : Nat) : Bool :=
  (drivenL L₀ b t).testBit 0

/-- Length-`w` contiguous segment of a Boolean stream `f` starting at `t`. -/
def seg (f : Nat → Bool) (t : Nat) : Nat → List Bool
  | 0 => []
  | w + 1 => f t :: seg f (t + 1) w

theorem seg_length (f : Nat → Bool) (t w : Nat) : (seg f t w).length = w := by
  induction w generalizing t with
  | zero => rfl
  | succ w ih => simp [seg, ih]

theorem seg_eq_iff (f g : Nat → Bool) (s t w : Nat) :
    seg f s w = seg g t w ↔ ∀ i, i < w → f (s + i) = g (t + i) := by
  induction w generalizing s t with
  | zero => simp [seg]
  | succ w ih =>
    simp only [seg, List.cons.injEq, ih]
    constructor
    · rintro ⟨h0, hrest⟩ i hi
      cases i with
      | zero => simpa using h0
      | succ j =>
        have := hrest j (by omega)
        rwa [show s + 1 + j = s + (j + 1) by omega, show t + 1 + j = t + (j + 1) by omega] at this
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      rwa [show s + (j + 1) = s + 1 + j by omega, show t + (j + 1) = t + 1 + j by omega] at this

theorem testBit_G_zero (L : Nat) : (G L).testBit 0 = xor (L.testBit 1) (L.testBit 0) := by
  unfold G
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  simp

theorem testBit_G_succ (L d : Nat) :
    (G L).testBit (d + 1) = xor (L.testBit (d + 2)) (L.testBit (d + 1) || L.testBit d) := by
  unfold G
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  have hge : 1 ≤ d + 1 := by omega
  have hsub : d + 1 - 1 = d := by omega
  have hadd : 1 + (d + 1) = d + 2 := by omega
  simp [hge, hsub, hadd]

theorem testBit_drivenL_succ_zero (L₀ : Nat) (b : Nat → Bool) (t : Nat) :
    (drivenL L₀ b (t + 1)).testBit 0 =
      xor (xor ((drivenL L₀ b t).testBit 1) ((drivenL L₀ b t).testBit 0)) (b t) := by
  rw [drivenL, Nat.testBit_xor, testBit_G_zero]
  cases b t <;> simp

private theorem testBit_eq_mod_two (n k : Nat) : n.testBit k = decide ((n / 2 ^ k) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases h : (n / 2 ^ k) % 2 with
  | zero => rfl
  | succ m =>
    have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm : m = 0 := by omega
    subst hm; rfl

private theorem testBit_one_succ (k : Nat) : (1 : Nat).testBit (k + 1) = false := by
  rw [testBit_eq_mod_two]
  have h2 : 2 ≤ 2 ^ (k + 1) := by
    rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
  rw [Nat.div_eq_of_lt (by omega)]; rfl

theorem testBit_drivenL_succ_succ (L₀ : Nat) (b : Nat → Bool) (t d : Nat) :
    (drivenL L₀ b (t + 1)).testBit (d + 1) =
      xor ((drivenL L₀ b t).testBit (d + 2))
        ((drivenL L₀ b t).testBit (d + 1) || (drivenL L₀ b t).testBit d) := by
  rw [drivenL, Nat.testBit_xor, testBit_G_succ]
  cases b t <;> simp [testBit_one_succ]

/-- Universal bit-length step for `G(L) ^^^ b` (`b ∈ {0, 1}`): holds for ALL `k ≥ 0`, including `k = 0` (`L = 1`)! -/
theorem drivenL_bit_length_step {L k : Nat} (hb : Bool) (hlo : 2 ^ k ≤ L) (hhi : L < 2 ^ (k + 1)) :
    2 ^ (k + 1) ≤ (G L ^^^ (if hb then 1 else 0)) ∧
      (G L ^^^ (if hb then 1 else 0)) < 2 ^ (k + 2) := by
  have hL_top : L.testBit k = true := by
    rw [testBit_eq_mod_two]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have h1 : 1 ≤ L / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using hlo)
    have h2 : L / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [Nat.pow_succ] at hhi; omega)
    have hdiv : L / 2 ^ k = 1 := by omega
    simp [hdiv]
  have hL_above : ∀ j, k < j → L.testBit j = false := by
    intro j hj
    rw [testBit_eq_mod_two]
    have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hhi hpow)]; rfl
  have hX_top : (G L ^^^ (if hb then 1 else 0)).testBit (k + 1) = true := by
    rw [Nat.testBit_xor, testBit_G_succ, hL_above (k + 2) (by omega),
      hL_above (k + 1) (by omega), hL_top]
    cases hb <;> simp [testBit_one_succ]
  have hX_above : ∀ j, k + 2 ≤ j → (G L ^^^ (if hb then 1 else 0)).testBit j = false := by
    intro j hj
    obtain ⟨u, rfl⟩ : ∃ u, j = u + 1 := ⟨j - 1, by omega⟩
    rw [Nat.testBit_xor, testBit_G_succ, hL_above (u + 2) (by omega),
      hL_above (u + 1) (by omega), hL_above u (by omega)]
    cases hb <;> simp [testBit_one_succ]
  constructor
  · by_cases hge : 2 ^ (k + 1) ≤ G L ^^^ (if hb then 1 else 0)
    · exact hge
    · exfalso
      rw [testBit_eq_mod_two, Nat.div_eq_of_lt (by omega)] at hX_top; cases hX_top
  · have heq : (G L ^^^ (if hb then 1 else 0)) = (G L ^^^ (if hb then 1 else 0)) % 2 ^ (k + 2) := by
      apply Nat.eq_of_testBit_eq
      intro j; rw [Nat.testBit_mod_two_pow]
      by_cases hj : j < k + 2
      · simp [hj]
      · simp [hj, hX_above j (by omega)]
    rw [heq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Every nonzero `L₀ > 0` lies in a unique dyadic band `[2^k, 2^(k+1))`. -/
theorem exists_dyadic_band {L : Nat} (hL : 0 < L) : ∃ k, 2 ^ k ≤ L ∧ L < 2 ^ (k + 1) := by
  induction L using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; exact ⟨0, by decide, by decide⟩
    · obtain ⟨k, hlo, hhi⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

/-- **Strict `+1` Bit-Length Growth for ALL Driven Orbits (`drivenL_band_all_b`):**
For EVERY `L₀ ∈ [2^k, 2^(k+1))`, EVERY injection stream `b : Nat → Bool`, and EVERY `t : Nat`,
`2^(k + t) ≤ drivenL L₀ b t < 2^(k + t + 1)`. -/
theorem drivenL_band_all_b {L₀ k : Nat} (b : Nat → Bool)
    (hlo : 2 ^ k ≤ L₀) (hhi : L₀ < 2 ^ (k + 1)) (t : Nat) :
    2 ^ (k + t) ≤ drivenL L₀ b t ∧ drivenL L₀ b t < 2 ^ (k + t + 1) := by
  induction t with
  | zero => simpa [drivenL] using And.intro hlo hhi
  | succ t ih =>
    have hstep := drivenL_bit_length_step (b t) ih.1 ih.2
    simpa [drivenL, Nat.add_assoc] using hstep

theorem drivenL_pos {L₀ : Nat} (hL₀ : 0 < L₀) (b : Nat → Bool) (t : Nat) :
    0 < drivenL L₀ b t := by
  obtain ⟨k, hlo, hhi⟩ := exists_dyadic_band hL₀
  exact Nat.lt_of_lt_of_le (Nat.two_pow_pos (k + t)) (drivenL_band_all_b b hlo hhi t).1

/-- **Prefix Determinacy & Injectivity of Driven Parity Traces (`drivenL_mod_iff_parity_seg`):**
Whenever two times `s, t` share the same `(w - 1)`-step injection stream `seg b s (w - 1) = seg b t (w - 1)`,
the low-`w`-bit residues `drivenL L₀ b s % 2^w` and `drivenL L₀ b t % 2^w` are equal IF AND ONLY IF
the length-`w` parity segments `seg (drivenParity L₀ b) s w` and `seg (drivenParity L₀ b) t w` are equal! -/
theorem drivenL_mod_iff_parity_seg (L₀ : Nat) (b : Nat → Bool) (s t w : Nat)
    (hb : ∀ i, i + 1 < w → b (s + i) = b (t + i)) :
    drivenL L₀ b s % 2 ^ w = drivenL L₀ b t % 2 ^ w ↔
      seg (drivenParity L₀ b) s w = seg (drivenParity L₀ b) t w := by
  rw [seg_eq_iff]
  constructor
  · intro hmod
    have hbits : ∀ k, k < w →
        (drivenL L₀ b s).testBit k = (drivenL L₀ b t).testBit k := by
      intro k hk
      have h := congrArg (fun n => n.testBit k) hmod
      simpa [Nat.testBit_mod_two_pow, hk] using h
    have hgen : ∀ i, ∀ d, i + d < w →
        (drivenL L₀ b (s + i)).testBit d = (drivenL L₀ b (t + i)).testBit d := by
      intro i
      induction i with
      | zero => intro d hd; simpa using hbits d (by omega)
      | succ i ih =>
        intro d hd
        cases d with
        | zero =>
          rw [show s + (i + 1) = (s + i) + 1 by omega, show t + (i + 1) = (t + i) + 1 by omega,
            testBit_drivenL_succ_zero, testBit_drivenL_succ_zero,
            ih 1 (by omega), ih 0 (by omega), hb i (by omega)]
        | succ d =>
          rw [show s + (i + 1) = (s + i) + 1 by omega, show t + (i + 1) = (t + i) + 1 by omega,
            testBit_drivenL_succ_succ, testBit_drivenL_succ_succ,
            ih (d + 2) (by omega), ih (d + 1) (by omega), ih d (by omega)]
    intro i hi
    exact hgen i 0 (by omega)
  · intro hpar
    have hgen : ∀ d, ∀ i, i + d < w →
        (drivenL L₀ b (s + i)).testBit d = (drivenL L₀ b (t + i)).testBit d := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro i hid
        cases d with
        | zero => exact hpar i (by omega)
        | succ d' =>
          cases d' with
          | zero =>
            have hnext := ih 0 (by omega) (i + 1) (by omega)
            have h0 := ih 0 (by omega) i (by omega)
            rw [show s + (i + 1) = (s + i) + 1 by omega, show t + (i + 1) = (t + i) + 1 by omega,
              testBit_drivenL_succ_zero, testBit_drivenL_succ_zero, h0, hb i (by omega)] at hnext
            cases ha : (drivenL L₀ b (s + i)).testBit 1 <;>
              cases hc : (drivenL L₀ b (t + i)).testBit 1 <;>
              cases h0v : (drivenL L₀ b (t + i)).testBit 0 <;>
              cases hbv : b (t + i) <;>
              rw [ha, hc, h0v, hbv] at hnext <;> first | rfl | cases hnext
          | succ r =>
            have hnext := ih (r + 1) (by omega) (i + 1) (by omega)
            have hr1 := ih (r + 1) (by omega) i (by omega)
            have hr0 := ih r (by omega) i (by omega)
            rw [show s + (i + 1) = (s + i) + 1 by omega, show t + (i + 1) = (t + i) + 1 by omega,
              testBit_drivenL_succ_succ, testBit_drivenL_succ_succ, hr1, hr0] at hnext
            cases ha : (drivenL L₀ b (s + i)).testBit (r + 2) <;>
              cases hc : (drivenL L₀ b (t + i)).testBit (r + 2) <;>
              cases hor : ((drivenL L₀ b (t + i)).testBit (r + 1) || (drivenL L₀ b (t + i)).testBit r) <;>
              rw [ha, hc, hor] at hnext <;> first | rfl | cases hnext
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hk : k < w
    · simp only [hk, decide_true, Bool.true_and]
      simpa using hgen k 0 (by omega)
    · simp [hk]

/-- Helper: periodic shift by any multiple of the period. -/
private theorem periodic_mul_from {f : Nat → Bool} {T P : Nat}
    (hper : ∀ t, T ≤ t → f (t + P) = f t) (m t : Nat) (ht : T ≤ t) :
    f (t + m * P) = f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, hper (t + m * P) (by omega), ih]

/-- **Universal Aperiodicity of EVERY Periodically Driven Left-Half Parity Trace
(`drivenL_parity_not_eventually_periodic`):**
For EVERY nonzero `L₀ > 0` and EVERY periodic injection stream `b : Nat → Bool` (`P > 0`),
the 1D parity trace `t ↦ (drivenL L₀ b t).testBit 0` is NEVER eventually periodic! -/
theorem drivenL_parity_not_eventually_periodic {L₀ P : Nat} (hL₀ : 0 < L₀) (hP : 0 < P)
    (b : Nat → Bool) (hb : ∀ t, b (t + P) = b t) :
    ¬ EventuallyPeriodic (drivenParity L₀ b) := by
  rintro ⟨T, Q, hQ, hper⟩
  let M := P * Q
  have hM : 0 < M := Nat.mul_pos hP hQ
  have hbM : ∀ t, b (t + M) = b t := fun t => by
    have := periodic_mul_from (fun u _ => hb u) Q t (Nat.zero_le t)
    rwa [Nat.mul_comm] at this
  have haM : ∀ t, T ≤ t → drivenParity L₀ b (t + M) = drivenParity L₀ b t := fun t ht => by
    exact periodic_mul_from hper P t ht
  obtain ⟨k, hlo, hhi⟩ := exists_dyadic_band hL₀
  let W := k + T + M + 1
  have hmod : drivenL L₀ b T % 2 ^ W = drivenL L₀ b (T + M) % 2 ^ W := by
    rw [drivenL_mod_iff_parity_seg L₀ b T (T + M) W]
    · rw [seg_eq_iff]
      intro i _
      rw [show T + M + i = (T + i) + M by omega, haM (T + i) (by omega)]
    · intro i _
      rw [show T + M + i = (T + i) + M by omega, hbM (T + i)]
  have hlt1 : drivenL L₀ b T < 2 ^ W := by
    have h1 := (drivenL_band_all_b b hlo hhi T).2
    have h2 : 2 ^ (k + T + 1) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_lt_of_le h1 h2
  have hlt2 : drivenL L₀ b (T + M) < 2 ^ W := by
    have h1 := (drivenL_band_all_b b hlo hhi (T + M)).2
    have h2 : 2 ^ (k + (T + M) + 1) = 2 ^ W := by congr 1; omega
    omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
  have hge2 := (drivenL_band_all_b b hlo hhi (T + M)).1
  have hlt1' := (drivenL_band_all_b b hlo hhi T).2
  have hpow : 2 ^ (k + T + 1) ≤ 2 ^ (k + (T + M)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Exact Phase-by-Phase Bijection (`drivenL_phase_lowBit_iff_parityFactor`):**
For any `P`-periodic `b` and any two times at the same phase `r mod P`, equality of low-`w`-bit
residues `L % 2^w` is equivalent to equality of length-`w` parity factors! -/
theorem drivenL_phase_lowBit_iff_parityFactor (L₀ P : Nat) (b : Nat → Bool)
    (hb : ∀ t, b (t + P) = b t) (r m₁ m₂ w : Nat) :
    drivenL L₀ b (P * m₁ + r) % 2 ^ w = drivenL L₀ b (P * m₂ + r) % 2 ^ w ↔
      seg (drivenParity L₀ b) (P * m₁ + r) w = seg (drivenParity L₀ b) (P * m₂ + r) w := by
  apply drivenL_mod_iff_parity_seg
  intro i _
  have h1 : b (P * m₁ + r + i) = b (r + i) := by
    rw [show P * m₁ + r + i = (r + i) + m₁ * P by rw [Nat.mul_comm]; omega]
    exact periodic_mul_from (fun u _ => hb u) m₁ (r + i) (Nat.zero_le _)
  have h2 : b (P * m₂ + r + i) = b (r + i) := by
    rw [show P * m₂ + r + i = (r + i) + m₂ * P by rw [Nat.mul_comm]; omega]
    exact periodic_mul_from (fun u _ => hb u) m₂ (r + i) (Nat.zero_le _)
  rw [h1, h2]

/-- Self-contained helper: mapping a `Nodup` list by an injective-on-members function preserves `Nodup`. -/
private theorem nodup_map_of_inj_on {α β : Type} {l : List α} {f : α → β}
    (hl : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ⟨hna, hnd⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hnd (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hm
    have heq := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hbeq
    subst heq; exact hna hb

/-- Self-contained pigeonhole lemma for `List.Nodup` against a covering list. -/
theorem nodup_length_le_cover {α : Type} {xs cov : List α}
    (hnd : xs.Nodup) (hsub : ∀ x, x ∈ xs → x ∈ cov) : xs.length ≤ cov.length := by
  induction xs generalizing cov with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    have ha : a ∈ cov := hsub a (List.mem_cons_self ..)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    have hsub' : ∀ x, x ∈ rest → x ∈ l₁ ++ l₂ := by
      intro x hx
      have hx' : x ∈ l₁ ++ a :: l₂ := hsub x (List.mem_cons_of_mem a hx)
      rcases List.mem_append.mp hx' with h1 | h2
      · exact List.mem_append_left l₂ h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact absurd hx hna
        · exact List.mem_append_right l₁ h3
    have hle := ih hnd' hsub'
    simp only [List.length_cons, List.length_append] at hle ⊢
    omega

/-- Self-contained **Morse–Hedlund Lower Bound (`morse_hedlund_lower_bound`)**:
If `f : Nat → Bool` is NOT eventually periodic, then for EVERY tail `T` and EVERY width `w`,
there exist `w + 1` ages `≥ T` with pairwise distinct length-`w` factors `seg f t w`! -/
theorem morse_hedlund_lower_bound {f : Nat → Bool} (haper : ¬ EventuallyPeriodic f) (T w : Nat) :
    ∃ ts : List Nat, (∀ t ∈ ts, T ≤ t) ∧ (ts.map (fun t => seg f t w)).Nodup ∧
      ts.length = w + 1 := by
  induction w with
  | zero => exact ⟨[T], by simp, by simp [seg], rfl⟩
  | succ w ih =>
    obtain ⟨ts, hge, hnd, hlen⟩ := ih
    -- If every observed length-w factor on t ≥ T had a unique right extension, f would be eventually periodic!
    by_cases hfork : ∃ s t, T ≤ s ∧ T ≤ t ∧ seg f s w = seg f t w ∧ f (s + w) ≠ f (t + w)
    · obtain ⟨s, t, hs, ht, hseg, hne⟩ := hfork
      -- Either seg f s w is already among ts.map (seg f · w), or it isn't!
      by_cases hmem : seg f s w ∈ ts.map (fun u => seg f u w)
      · -- Replace the witness u in ts with s, and add t!
        obtain ⟨u, hu, huseg⟩ := List.mem_map.mp hmem
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hu
        refine ⟨s :: t :: (l₁ ++ l₂), ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact hs
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact ht
            · exact hge x (by
                rcases List.mem_append.mp hx2 with h1 | h2
                · exact List.mem_append_left _ h1
                · exact List.mem_append_right _ (List.mem_cons_of_mem u h2))
        · have hnd_rest : ((l₁ ++ l₂).map (fun x => seg f x w)).Nodup := by
            rw [List.map_append, List.map_cons] at hnd
            have hsub : (l₁.map (fun x => seg f x w) ++ l₂.map (fun x => seg f x w)).Sublist
                (l₁.map (fun x => seg f x w) ++ seg f u w :: l₂.map (fun x => seg f x w)) :=
              List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
            rw [List.map_append]; exact hnd.sublist hsub
          have hnot_s : seg f s w ∉ (l₁ ++ l₂).map (fun x => seg f x w) := by
            intro hcontra
            rw [List.map_append, List.map_cons] at hnd
            rw [List.nodup_append] at hnd
            rcases hnd with ⟨hnd1, hnd2, hdisj⟩
            have hnd2' := List.nodup_cons.mp hnd2
            rw [List.map_append] at hcontra
            rw [← huseg] at hcontra
            rcases List.mem_append.mp hcontra with h1 | h2
            · exact hdisj (seg f u w) h1 (seg f u w) (List.mem_cons_self ..) rfl
            · exact hnd2'.1 h2
          have hpref_ne : ∀ x ∈ l₁ ++ l₂, seg f x (w + 1) ≠ seg f s (w + 1) ∧
              seg f x (w + 1) ≠ seg f t (w + 1) := by
            intro x hx
            have hne_w : seg f x w ≠ seg f s w := fun heq =>
              hnot_s (List.mem_map.mpr ⟨x, hx, heq⟩)
            constructor
            · intro heq
              apply hne_w
              rw [seg_eq_iff] at heq ⊢
              intro i hi; exact heq i (by omega)
            · intro heq
              apply hne_w
              rw [hseg, seg_eq_iff]; rw [seg_eq_iff] at heq
              intro i hi; exact heq i (by omega)
          have hst_ne : seg f s (w + 1) ≠ seg f t (w + 1) := by
            intro heq
            rw [seg_eq_iff] at heq
            exact hne (heq w (by omega))
          have hnd_lift : ∀ xs : List Nat, (xs.map (fun x => seg f x w)).Nodup →
              (xs.map (fun x => seg f x (w + 1))).Nodup := by
            intro xs
            induction xs with
            | nil => intro _; simp
            | cons a as iha =>
              intro hnd_a
              simp only [List.map_cons, List.nodup_cons] at hnd_a ⊢
              refine ⟨fun hm => hnd_a.1 ?_, iha hnd_a.2⟩
              obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hm
              refine List.mem_map.mpr ⟨b, hb, ?_⟩
              rw [seg_eq_iff] at hbeq ⊢; intro i hi; exact hbeq i (by omega)
          have hnd_rest' : ((l₁ ++ l₂).map (fun x => seg f x (w + 1))).Nodup :=
            hnd_lift (l₁ ++ l₂) hnd_rest
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, fun hm => ?_, hnd_rest'⟩
          · rcases List.mem_cons.mp hm with h1 | h2
            · exact hst_ne h1
            · obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp h2
              exact (hpref_ne x hx).1 hxeq
          · obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp hm
            exact (hpref_ne x hx).2 hxeq
        · simp only [List.length_cons, List.length_append] at hlen ⊢; omega
      · -- seg f s w is brand new! Just prepend s to ts!
        refine ⟨s :: ts, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact hs
          · exact hge x hx1
        · have hnd' : (ts.map (fun x => seg f x (w + 1))).Nodup := by
            clear hmem hlen hge hs ht hseg hne
            induction ts with
            | nil => simp
            | cons a as iha =>
              simp only [List.map_cons, List.nodup_cons] at hnd ⊢
              refine ⟨fun hm => hnd.1 ?_, iha hnd.2⟩
              obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hm
              refine List.mem_map.mpr ⟨b, hb, ?_⟩
              rw [seg_eq_iff] at hbeq ⊢; intro i hi; exact hbeq i (by omega)
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => hmem ?_, hnd'⟩
          obtain ⟨x, hx, hxeq⟩ := List.mem_map.mp hm
          refine List.mem_map.mpr ⟨x, hx, ?_⟩
          rw [seg_eq_iff] at hxeq ⊢; intro i hi; exact hxeq i (by omega)
        · simp [hlen]
    · -- No fork on t ≥ T! Pigeonhole on {T, ..., T + 2^w} gives eventual periodicity, contradicting haper!
      exfalso
      have hdet : ∀ s t, T ≤ s → T ≤ t → seg f s w = seg f t w → f (s + w) = f (t + w) := by
        intro s t hs ht hseg
        exact Classical.byContradiction fun hne => hfork ⟨s, t, hs, ht, hseg, hne⟩
      -- Map u ↦ seg f (T + u) w into {0, ..., 2^w - 1} via binary code
      let code : List Bool → Nat := List.foldr (fun b acc => 2 * acc + if b then 1 else 0) 0
      have hcode_cons : ∀ b bs, code (b :: bs) = 2 * code bs + if b then 1 else 0 := fun _ _ => rfl
      have hcode_lt : ∀ l : List Bool, code l < 2 ^ l.length := by
        intro l; induction l with
        | nil => show 0 < 1; decide
        | cons b bs ih =>
          rw [hcode_cons, List.length_cons, Nat.pow_succ]
          cases b <;> simp <;> omega
      have hcode_inj : ∀ l₁ l₂ : List Bool, l₁.length = l₂.length → code l₁ = code l₂ → l₁ = l₂ := by
        intro l₁; induction l₁ with
        | nil => intro l₂ hlen _; cases l₂ with | nil => rfl | cons _ _ => cases hlen
        | cons a as ih =>
          intro l₂ hlen heq
          cases l₂ with
          | nil => cases hlen
          | cons b bs =>
            rw [hcode_cons, hcode_cons] at heq
            have hab : a = b := by cases a <;> cases b <;> simp at heq <;> first | rfl | omega
            subst hab
            have hrest : code as = code bs := by cases a <;> simp at heq <;> omega
            rw [ih bs (by simp at hlen; exact hlen) hrest]
      -- Find a repeat in {0, ..., 2^w} via nodup_length_le_cover against List.range (2^w)
      have hrep : ∃ i j, i < j ∧ j ≤ 2 ^ w ∧ seg f (T + i) w = seg f (T + j) w := by
        apply Classical.byContradiction
        intro hno
        have hnd_codes : ((List.range (2 ^ w + 1)).map (fun i => code (seg f (T + i) w))).Nodup := by
          apply nodup_map_of_inj_on List.nodup_range
          intro i hi j hj heq
          have hi' := List.mem_range.mp hi
          have hj' := List.mem_range.mp hj
          have hseg := hcode_inj _ _ (by rw [seg_length, seg_length]) heq
          by_cases hlt : i < j
          · exact absurd ⟨i, j, hlt, by omega, hseg⟩ hno
          · by_cases hgt : j < i
            · exact absurd ⟨j, i, hgt, by omega, hseg.symm⟩ hno
            · omega
        have hle := nodup_length_le_cover hnd_codes (cov := List.range (2 ^ w)) (fun x hx => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
          rw [List.mem_range]
          have := hcode_lt (seg f (T + i) w)
          rwa [seg_length] at this)
        simp only [List.length_map, List.length_range] at hle
        omega
      obtain ⟨i, j, hij, _, hseg0⟩ := hrep
      let P := j - i
      have hP : 0 < P := by omega
      have hstep_all : ∀ k, seg f (T + i + k) w = seg f (T + j + k) w := by
        intro k
        induction k with
        | zero => simpa using hseg0
        | succ k ihk =>
          rw [seg_eq_iff]
          intro m hm
          by_cases hmw : m + 1 < w
          · have hprev := (seg_eq_iff f f _ _ w).mp ihk (m + 1) hmw
            simpa [show T + i + (k + 1) + m = T + i + k + (m + 1) by omega,
              show T + j + (k + 1) + m = T + j + k + (m + 1) by omega] using hprev
          · have hm_eq : m + 1 = w := by omega
            have hnext := hdet (T + i + k) (T + j + k) (by omega) (by omega) ihk
            simpa [show T + i + (k + 1) + m = T + i + k + w by omega,
              show T + j + (k + 1) + m = T + j + k + w by omega] using hnext
      apply haper
      refine ⟨T + i, P, hP, fun t ht => ?_⟩
      have h := hdet (T + i + (t - (T + i))) (T + j + (t - (T + i))) (by omega) (by omega)
        (hstep_all (t - (T + i)))
      -- Wait: if w = 0, use hdet directly! If w > 0, use index 0 of hstep_all!
      cases w with
      | zero =>
        simp only [Nat.add_zero] at h
        rw [show T + i + (t - (T + i)) = t by omega,
            show T + j + (t - (T + i)) = t + P by omega] at h
        exact h.symm
      | succ w' =>
        have h0 := (seg_eq_iff f f _ _ (w' + 1)).mp (hstep_all (t - (T + i))) 0 (by omega)
        rw [show T + i + (t - (T + i)) + 0 = t by omega,
            show T + j + (t - (T + i)) + 0 = t + P by omega] at h0
        exact h0.symm

/-- **Unconditional Linear Lower Bound on Driven-`G` Parity-Trace Complexity
(`drivenL_parity_complexity_ge_succ`):**
For EVERY nonzero `L₀ > 0`, EVERY periodic `b` (`P > 0`), EVERY tail `T`, and EVERY width `w`,
there exist `w + 1` times `≥ T` with pairwise distinct length-`w` parity factors! -/
theorem drivenL_parity_complexity_ge_succ {L₀ P : Nat} (hL₀ : 0 < L₀) (hP : 0 < P)
    (b : Nat → Bool) (hb : ∀ t, b (t + P) = b t) (T w : Nat) :
    ∃ ts : List Nat, (∀ t ∈ ts, T ≤ t) ∧
      (ts.map (fun t => seg (drivenParity L₀ b) t w)).Nodup ∧ ts.length = w + 1 :=
  morse_hedlund_lower_bound (drivenL_parity_not_eventually_periodic hL₀ hP b hb) T w

/-! ## Section 2: Pure 1-Variable Reduction of All-Period `Rule30Prize.Problem1` & 2-Adic Cantor-Set Trapping -/

/-- Masked eastern observation column `orCol t = cell t 0 || cell t 1`. -/
def orCol (t : Nat) : Bool := cell t 0 || cell t 1

/-- Recursive binary sum `∑_{i < N} (if f i then 2^i else 0)`. -/
def sumBits (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBits f n + if f n then 2 ^ n else 0

theorem sumBits_lt (f : Nat → Bool) (N : Nat) : sumBits f N < 2 ^ N := by
  induction N with
  | zero => show 0 < 1; decide
  | succ n ih =>
    simp only [sumBits, Nat.pow_succ]
    cases f n <;> simp <;> omega

theorem testBit_sumBits (f : Nat → Bool) (N d : Nat) :
    (sumBits f N).testBit d = if d < N then f d else false := by
  induction N with
  | zero => simp [sumBits]
  | succ n ih =>
    simp only [sumBits]
    have hlt := sumBits_lt f n
    have hbit : (sumBits f n + if f n then 2 ^ n else 0).testBit d =
        if d = n then f n else (sumBits f n).testBit d := by
      cases hfn : f n with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hdn : d = n
        · subst hdn
          simp [testBit_eq_mod_two, Nat.div_eq_of_lt hlt]
        · simp [hdn]
      | true =>
        simp only [↓reduceIte]
        by_cases hdn : d = n
        · subst hdn
          rw [testBit_eq_mod_two, Nat.add_div_right _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hlt]
          simp
        · simp only [hdn, ↓reduceIte]
          by_cases hlt_d : d < n
          · have hmul : 2 ^ n = 2 ^ (n - d) * 2 ^ d := by
              rw [← Nat.pow_add, show n - d + d = n by omega]
            have heven : 2 ∣ 2 ^ (n - d) := by
              have hpos : 1 ≤ n - d := by omega
              obtain ⟨m, hm⟩ : ∃ m, n - d = m + 1 := ⟨n - d - 1, by omega⟩
              rw [hm, Nat.pow_succ]; exact ⟨2 ^ m, by omega⟩
            rw [testBit_eq_mod_two, testBit_eq_mod_two, hmul,
              Nat.add_mul_div_right _ _ (Nat.two_pow_pos d)]
            obtain ⟨q, hq⟩ := heven
            rw [hq, show (sumBits f n / 2 ^ d + 2 * q) % 2 = (sumBits f n / 2 ^ d) % 2 by omega]
          · have hgt : n < d := by omega
            have hpow : 2 ^ (n + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
            have hsum_lt : sumBits f n + 2 ^ n < 2 ^ d := by
              have : sumBits f n + 2 ^ n < 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
              omega
            rw [testBit_eq_mod_two, testBit_eq_mod_two, Nat.div_eq_of_lt hsum_lt,
              Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt (by
                have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega))]
    rw [hbit, ih]
    by_cases hdn : d = n
    · subst hdn; simp
    · simp only [hdn, ↓reduceIte]
      by_cases hlt_d : d < n
      · simp [hlt_d, show d < n + 1 by omega]
      · simp [hlt_d, show ¬(d < n + 1) by omega]

/-- Left-half integer of the official Rule 30 singleton: bit `d` is `cell t (-(d + 1))`. -/
def leftInt (t : Nat) : Nat :=
  sumBits (fun d => cell t (-((d + 1 : Nat) : Int))) t

private theorem cell_eq_false_of_lt_neg (t : Nat) (p : Int) (hp : p < -(t : Int)) :
    cell t p = false := by
  induction t generalizing p with
  | zero =>
    show (p == 0) = false
    have : p ≠ 0 := by omega
    simp [this]
  | succ t ih =>
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
    rw [ih (p - 1) (by omega), ih p (by omega), ih (p + 1) (by omega)]; rfl

private theorem cell_left_edge_true (t : Nat) : cell t (-(t : Int)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show rule (cell t (-(t + 1 : Nat) - 1)) (cell t (-(t + 1 : Nat))) (cell t (-(t + 1 : Nat) + 1)) = true
    rw [cell_eq_false_of_lt_neg t _ (by omega), cell_eq_false_of_lt_neg t _ (by omega),
      show -((t + 1 : Nat) : Int) + 1 = -(t : Int) by omega, ih]; rfl

theorem testBit_leftInt (t d : Nat) : (leftInt t).testBit d = cell t (-((d + 1 : Nat) : Int)) := by
  unfold leftInt
  rw [testBit_sumBits]
  by_cases hd : d < t
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    exact (cell_eq_false_of_lt_neg t _ (by omega)).symm

theorem singleton_leftInt_pos {t : Nat} (ht : 1 ≤ t) : 0 < leftInt t := by
  apply Classical.byContradiction
  intro h0
  have heq : leftInt t = 0 := by omega
  have hbit := testBit_leftInt t (t - 1)
  rw [heq, Nat.zero_testBit, show -((t - 1 + 1 : Nat) : Int) = -(t : Int) by omega,
    cell_left_edge_true t] at hbit
  cases hbit

/-- Exact driven integer recurrence for the official singleton left half:
`leftInt (t + 1) = G (leftInt t) ⊕ (center t && center (t + 1))`. -/
theorem singleton_leftInt_step (t : Nat) :
    leftInt (t + 1) = G (leftInt t) ^^^ (if center t && center (t + 1) then 1 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro d
  rw [testBit_leftInt, Nat.testBit_xor]
  cases d with
  | zero =>
    rw [testBit_G_zero, testBit_leftInt, testBit_leftInt]
    have hcell : cell (t + 1) (-1) = rule (cell t (-2)) (cell t (-1)) (cell t 0) := by
      show rule (cell t (-1 - 1)) (cell t (-1)) (cell t (-1 + 1)) = _
      rfl
    have hcnext : center (t + 1) = rule (cell t (-1)) (cell t 0) (cell t 1) := by
      show rule (cell t (0 - 1)) (cell t 0) (cell t (0 + 1)) = _
      rfl
    change cell (t + 1) (-1) =
      xor (xor (cell t (-2)) (cell t (-1))) ((if cell t 0 && center (t + 1) then 1 else 0).testBit 0)
    rw [hcell, hcnext]
    unfold rule
    cases cell t (-2) <;> cases cell t (-1) <;> cases cell t 0 <;> cases cell t 1 <;> rfl
  | succ d =>
    rw [testBit_G_succ, testBit_leftInt, testBit_leftInt, testBit_leftInt]
    have hcell : cell (t + 1) (-((d + 1 + 1 : Nat) : Int)) =
        rule (cell t (-((d + 2 + 1 : Nat) : Int)))
             (cell t (-((d + 1 + 1 : Nat) : Int)))
             (cell t (-((d + 1 : Nat) : Int))) := by
      show rule (cell t (-((d + 1 + 1 : Nat) : Int) - 1))
                (cell t (-((d + 1 + 1 : Nat) : Int)))
                (cell t (-((d + 1 + 1 : Nat) : Int) + 1)) = _
      congr 1 <;> congr 1 <;> omega
    rw [hcell]
    cases center t && center (t + 1) <;> simp [rule, testBit_one_succ]

/-- From any starting time `T`, the singleton left-half integers coincide with `drivenL`. -/
theorem singleton_leftInt_eq_drivenL (T s : Nat) :
    leftInt (T + s) = drivenL (leftInt T) (fun u => center (T + u) && center (T + u + 1)) s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [show T + (s + 1) = (T + s) + 1 by omega, singleton_leftInt_step, drivenL, ih]

/-- Every consecutive-black injection stream `b t = c t && c (t + 1)` avoids `101`! -/
theorem consecBlack_avoids_101 (c : Nat → Bool) (t : Nat) :
    !((c t && c (t + 1)) && !(c (t + 1) && c (t + 2)) && (c (t + 2) && c (t + 3))) = true := by
  cases c t <;> cases c (t + 1) <;> cases c (t + 2) <;> cases c (t + 3) <;> rfl

/-- Left-permutivity reconstruction: `seg center s (w + 1)` and `seg orCol s w` uniquely determine
the low `w` bits `leftInt s % 2^w`! -/
theorem leftInt_mod_eq_of_center_orCol {s t w : Nat}
    (hc : seg center s (w + 1) = seg center t (w + 1))
    (ho : seg orCol s w = seg orCol t w) :
    leftInt s % 2 ^ w = leftInt t % 2 ^ w := by
  have hc' := (seg_eq_iff center center s t (w + 1)).mp hc
  have ho' := (seg_eq_iff orCol orCol s t w).mp ho
  have hcol : ∀ d, ∀ i, i + d ≤ w →
      cell (s + i) (-(d : Int)) = cell (t + i) (-(d : Int)) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hid
      have hprev : ∀ u p, cell u (p - 1) = xor (cell (u + 1) p) (cell u p || cell u (p + 1)) := by
        intro u p
        have hstep : cell (u + 1) p = rule (cell u (p - 1)) (cell u p) (cell u (p + 1)) := rfl
        rw [hstep]; unfold rule
        cases cell u (p - 1) <;> cases (cell u p || cell u (p + 1)) <;> rfl
      cases d with
      | zero => simpa [center] using hc' i (by omega)
      | succ d' =>
        cases d' with
        | zero =>
          have h1 := hprev (s + i) 0
          have h2 := hprev (t + i) 0
          rw [show (0 : Int) - 1 = -((0 + 1 : Nat) : Int) by omega] at h1 h2
          rw [h1, h2]
          have hnext := hc' (i + 1) (by omega)
          have hor := ho' i (by omega)
          unfold center at hnext; unfold orCol at hor
          rw [show s + i + 1 = s + (i + 1) by omega, show t + i + 1 = t + (i + 1) by omega, hnext]
          rw [show (0 : Int) + 1 = 1 by omega, hor]
        | succ r =>
          have h1 := hprev (s + i) (-((r + 1 : Nat) : Int))
          have h2 := hprev (t + i) (-((r + 1 : Nat) : Int))
          rw [show -((r + 1 : Nat) : Int) - 1 = -((r + 1 + 1 : Nat) : Int) by omega,
              show -((r + 1 : Nat) : Int) + 1 = -(r : Int) by omega] at h1 h2
          rw [h1, h2,
            show s + i + 1 = s + (i + 1) by omega, show t + i + 1 = t + (i + 1) by omega,
            ih (r + 1) (by omega) (i + 1) (by omega),
            ih (r + 1) (by omega) i (by omega),
            ih r (by omega) i (by omega)]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hk : k < w
  · simp only [hk, decide_true, Bool.true_and, testBit_leftInt]
    simpa using hcol (k + 1) 0 (by omega)
  · simp [hk]

/-- Monotone binary words of length `L`: `false^k ++ true^(L - k)` for `k = 0..L` (exact length `L + 1`). -/
def monotoneWords : Nat → List (List Bool)
  | 0 => [[]]
  | L + 1 => List.replicate (L + 1) true :: (monotoneWords L).map (false :: ·)

theorem monotoneWords_length (L : Nat) : (monotoneWords L).length = L + 1 := by
  induction L with
  | zero => rfl
  | succ L ih => simp [monotoneWords, ih]

/-- If `f` is monotone (`f i = true → f (i+1) = true` on `[t, t + L - 1)`), then `seg f t L ∈ monotoneWords L`. -/
theorem seg_mem_monotoneWords {f : Nat → Bool} {t L : Nat}
    (hmono : ∀ i, i + 1 < L → f (t + i) = true → f (t + i + 1) = true) :
    seg f t L ∈ monotoneWords L := by
  induction L generalizing t with
  | zero => simp [seg, monotoneWords]
  | succ L ih =>
    simp only [seg, monotoneWords]
    cases hft : f t with
    | false =>
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      refine ⟨seg f (t + 1) L, ih fun i hi => ?_, rfl⟩
      have h := hmono (i + 1) (by omega)
      rw [show t + (i + 1) = t + 1 + i by omega, show t + 1 + i + 1 = t + 1 + i + 1 from rfl] at h
      exact h
    | true =>
      have hall : ∀ j, j < L + 1 → f (t + j) = true := by
        intro j hj
        induction j with
        | zero => simpa using hft
        | succ j ihj =>
          exact hmono j (by omega) (ihj (by omega))
      have hrep : ∀ m s, (∀ j, j < m → f (s + j) = true) → seg f s m = List.replicate m true := by
        intro m; induction m with
        | zero => intro _ _; rfl
        | succ m ihm =>
          intro s hs
          have h0 : f s = true := by simpa using hs 0 (by omega)
          rw [seg, List.replicate_succ, h0]
          congr 1
          exact ihm (s + 1) (fun j hj => by
            have := hs (j + 1) (by omega)
            rwa [show s + (j + 1) = s + 1 + j by omega] at this)
      have heq : f t :: seg f (t + 1) L = List.replicate (L + 1) true := hrep (L + 1) t hall
      rw [hft] at heq
      rw [heq]; exact List.mem_cons_self ..

/-- Split a center word `c` into its leading `false`-run length and remaining tail starting after the
first `true` (if any). -/
def splitFalseRun : List Bool → Nat × List Bool
  | [] => (0, [])
  | true :: rest => (0, true :: rest)
  | false :: rest =>
    let p := splitFalseRun rest
    (p.1 + 1, p.2)

theorem splitFalseRun_spec (c : List Bool) :
    c = List.replicate (splitFalseRun c).1 false ++ (splitFalseRun c).2 ∧
      ((splitFalseRun c).2 = [] ∨ ∃ rest, (splitFalseRun c).2 = true :: rest) := by
  induction c with
  | nil => simp [splitFalseRun]
  | cons b bs ih =>
    cases b with
    | true => simp [splitFalseRun]
    | false =>
      simp only [splitFalseRun, List.replicate_succ, List.cons_append]
      exact ⟨congrArg (false :: ·) ih.1, ih.2⟩

/-- Explicit list of all right-half-realizable masked observations `orCol` compatible with center word `c`,
using white-run monotonicity `c_t = 0 ⇒ (orCol t = 1 → orCol (t+1) = 1)` and black masking `c_t = 1 ⇒ orCol t = 1`. -/
def maskedCandidates : List Bool → List (List Bool)
  | [] => [[]]
  | true :: rest => (maskedCandidates rest).map (true :: ·)
  | false :: rest =>
    let p := splitFalseRun rest
    let L := p.1 + 1
    match _h : p.2 with
    | [] => monotoneWords L
    | _ :: tail =>
      (monotoneWords L).flatMap (fun u => (maskedCandidates tail).map (fun v => u ++ true :: v))
termination_by c => c.length
decreasing_by
  · simp
  · have hsp := (splitFalseRun_spec rest).1
    have hlen := congrArg List.length hsp
    simp only [List.length_append, List.length_replicate] at hlen
    dsimp only [p] at _h
    rw [_h] at hlen
    simp only [List.length_cons] at hlen
    show tail.length < (false :: rest).length
    simp only [List.length_cons]
    omega

private theorem cube_le_three_pow (L : Nat) : (L + 1) ^ 3 ≤ 3 ^ (L + 1) := by
  induction L with
  | zero => decide
  | succ L ih =>
    cases L with
    | zero => decide
    | succ L =>
      cases L with
      | zero => decide
      | succ L =>
        have h3 : (L + 4) ^ 3 ≤ 3 * (L + 3) ^ 3 := by
          have hsq : (L + 4) * (L + 4) ≤ 2 * ((L + 3) * (L + 3)) := by
            have h1 : (L + 4) * (L + 4) = L * L + 8 * L + 16 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            have h2 : (L + 3) * (L + 3) = L * L + 6 * L + 9 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
            omega
          have hlin : 2 * (L + 4) ≤ 3 * (L + 3) := by omega
          have hmul : (2 * (L + 4)) * ((L + 4) * (L + 4)) ≤ (3 * (L + 3)) * (2 * ((L + 3) * (L + 3))) :=
            Nat.mul_le_mul hlin hsq
          have hL : (2 * (L + 4)) * ((L + 4) * (L + 4)) = 2 * (L + 4) ^ 3 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
          have hR : (3 * (L + 3)) * (2 * ((L + 3) * (L + 3))) = 2 * (3 * (L + 3) ^ 3) := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
          rw [hL, hR] at hmul
          exact Nat.le_of_mul_le_mul_left hmul (by decide)
        have hstep : 3 * (L + 3) ^ 3 ≤ 3 * 3 ^ (L + 3) := Nat.mul_le_mul_left 3 ih
        have hpow : 3 * 3 ^ (L + 3) = 3 ^ (L + 4) := by rw [Nat.mul_comm, ← Nat.pow_succ]
        exact Nat.le_trans h3 (by rw [← hpow]; exact hstep)

/-- **First-Principles Masked-Channel Bound (`maskedCandidates_length_cube_le`):**
For EVERY center word `c : List Bool`, `(maskedCandidates c).length ^ 3 ≤ 3 ^ (c.length + 1)`
(i.e. `≤ 3 ^ ((w + 1) / 3) ≈ (1.44225)^w`, box dimension `≤ log₂(3)/3 ≈ 0.5283`, with zero external
certificates!). -/
theorem maskedCandidates_length_cube_le (c : List Bool) :
    (maskedCandidates c).length ^ 3 ≤ 3 ^ (c.length + 1) := by
  induction hlen : c.length using Nat.strongRecOn generalizing c with
  | ind n ih =>
    subst hlen
    cases c with
    | nil => rw [maskedCandidates]; decide
    | cons b rest =>
      cases b with
      | true =>
        rw [maskedCandidates, List.length_map]
        have hrec := ih rest.length (by simp) rest rfl
        have hpow : 3 ^ (rest.length + 1) ≤ 3 ^ ((true :: rest).length + 1) :=
          Nat.pow_le_pow_right (by decide : 0 < 3) (by simp)
        exact Nat.le_trans hrec hpow
      | false =>
        rw [maskedCandidates]
        have hsp := splitFalseRun_spec rest
        generalize hp : splitFalseRun rest = p at hsp ⊢
        rcases p with ⟨k, rem⟩
        dsimp only at hsp ⊢
        cases rem with
        | nil =>
          rw [monotoneWords_length]
          have hlen_eq : (false :: rest).length = k + 1 := by
            have := congrArg List.length hsp.1
            simp only [List.append_nil, List.length_replicate] at this
            simp [this]
          rw [hlen_eq]
          exact cube_le_three_pow (k + 1)
        | cons b' tail =>
          have hlen_rest : rest.length = k + 1 + tail.length := by
            have := congrArg List.length hsp.1
            simp only [List.length_append, List.length_replicate, List.length_cons] at this
            omega
          have hflat : ∀ (xs : List (List Bool)) (ys : List (List Bool)),
              (xs.flatMap (fun u => ys.map (fun v => u ++ true :: v))).length = xs.length * ys.length := by
            intro xs ys
            induction xs with
            | nil => simp
            | cons x xs ihx => simp [List.flatMap_cons, List.length_append, ihx, Nat.succ_mul, Nat.add_comm]
          rw [hflat, monotoneWords_length]
          have htail := ih tail.length (by simp [hlen_rest]; omega) tail rfl
          have hcube := cube_le_three_pow (k + 1)
          have hmul : ((k + 1 + 1) * (maskedCandidates tail).length) ^ 3 =
              (k + 1 + 1) ^ 3 * (maskedCandidates tail).length ^ 3 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
          rw [hmul]
          calc
            (k + 1 + 1) ^ 3 * (maskedCandidates tail).length ^ 3
                ≤ 3 ^ (k + 2) * 3 ^ (tail.length + 1) := Nat.mul_le_mul hcube htail
            _ = 3 ^ (k + 2 + (tail.length + 1)) := (Nat.pow_add 3 _ _).symm
            _ = 3 ^ ((false :: rest).length + 1) := by
                congr 1; simp [hlen_rest]; omega

/-- Soundness of `maskedCandidates`: for every singleton age `t` and width `w`, the actual
masked observation `seg orCol t w` lies in `maskedCandidates (seg center t w)`. -/
theorem seg_orCol_mem_maskedCandidates (t w : Nat) :
    seg orCol t w ∈ maskedCandidates (seg center t w) := by
  induction w using Nat.strongRecOn generalizing t with
  | ind w ih =>
    cases w with
    | zero => simp [seg, maskedCandidates]
    | succ w' =>
      simp only [seg]
      cases hct : center t with
      | true =>
        rw [maskedCandidates]
        apply List.mem_map.mpr
        refine ⟨seg orCol (t + 1) w', ih w' (by omega) (t + 1), ?_⟩
        have hor : orCol t = true := by unfold orCol; unfold center at hct; rw [hct]; rfl
        rw [hor]
      | false =>
        rw [maskedCandidates]
        have hsp := splitFalseRun_spec (seg center (t + 1) w')
        generalize hp : splitFalseRun (seg center (t + 1) w') = p at hsp ⊢
        rcases p with ⟨k, rem⟩
        dsimp only at hsp ⊢
        have hseg_split : ∀ (f : Nat → Bool) a b s,
            seg f s (a + b) = seg f s a ++ seg f (s + a) b := by
          intro f a b
          induction a with
          | zero => intro s; simp [seg]
          | succ a iha =>
            intro s
            rw [show a + 1 + b = (a + b) + 1 by omega, seg, iha (s + 1), seg, List.cons_append]
            rw [show s + 1 + a = s + (a + 1) by omega]
        have hwhite_run : ∀ i, i < k + 1 → center (t + i) = false := by
          intro i hi
          cases i with
          | zero => simpa using hct
          | succ j =>
            have hk_le : k ≤ w' := by
              have := congrArg List.length hsp.1
              rw [seg_length, List.length_append, List.length_replicate] at this; omega
            have hidx : (seg center (t + 1) w')[j]'(by rw [seg_length]; omega) =
                (List.replicate k false ++ rem)[j]'(by simp only [List.length_append, List.length_replicate]; omega) := by
              congr 1; exact hsp.1
            have hleft : ∀ (f : Nat → Bool) s m idx (hidx : idx < m),
                (seg f s m)[idx]'(by rw [seg_length]; exact hidx) = f (s + idx) := by
              intro f s m
              induction m generalizing s with
              | zero => intro idx hidx; omega
              | succ m ihm =>
                intro idx hidx
                cases idx with
                | zero => simp [seg]
                | succ idx' =>
                  simp only [seg, List.getElem_cons_succ]
                  rw [ihm (s + 1) idx' (by omega), show s + 1 + idx' = s + (idx' + 1) by omega]
            rw [hleft center (t + 1) w' j (by omega)] at hidx
            rw [List.getElem_append_left (by simp; omega), List.getElem_replicate] at hidx
            rwa [show t + (j + 1) = t + 1 + j by omega]
        have hmono : ∀ i, i + 1 < k + 1 → orCol (t + i) = true → orCol (t + i + 1) = true := by
          intro i hi hor
          have hc0 : center (t + i) = false := hwhite_run i (by omega)
          have hc1 : center (t + i + 1) = false := by
            have := hwhite_run (i + 1) (by omega)
            rwa [show t + (i + 1) = t + i + 1 by omega] at this
          unfold orCol at hor ⊢
          unfold center at hc0 hc1
          rw [hc0, Bool.false_or] at hor
          rw [hc1, Bool.false_or]
          show rule (cell (t + i) (1 - 1)) (cell (t + i) 1) (cell (t + i) (1 + 1)) = true
          rw [show (1 : Int) - 1 = 0 by omega, hc0, hor]; rfl
        have hmem_mono : seg orCol t (k + 1) ∈ monotoneWords (k + 1) :=
          seg_mem_monotoneWords hmono
        cases rem with
        | nil =>
          have hlen_eq : w' = k := by
            have := congrArg List.length hsp.1
            rw [seg_length, List.append_nil, List.length_replicate] at this
            exact this
          subst hlen_eq
          exact hmem_mono
        | cons b' tail =>
          have hb' : b' = true := by
            rcases hsp.2 with hnil | ⟨r, hr⟩
            · cases hnil
            · exact (List.cons.inj hr).1
          subst hb'
          have hlen_w' : w' = k + 1 + tail.length := by
            have := congrArg List.length hsp.1
            rw [seg_length, List.length_append, List.length_replicate, List.length_cons] at this
            omega
          have hdrop_eq : seg center (t + 1 + k) (tail.length + 1) = true :: tail := by
            have h1 := hsp.1
            have h2 : seg center (t + 1) w' =
                seg center (t + 1) k ++ seg center (t + 1 + k) (tail.length + 1) := by
              rw [hlen_w', show k + 1 + tail.length = k + (tail.length + 1) by omega]
              exact hseg_split center k (tail.length + 1) (t + 1)
            rw [h2] at h1
            have hdrop := congrArg (List.drop k) h1
            rw [List.drop_append, List.drop_append, seg_length, List.length_replicate,
              Nat.sub_self, List.drop_zero, List.drop_zero,
              List.drop_of_length_le (by rw [seg_length]; exact Nat.le_refl k),
              List.drop_of_length_le (by rw [List.length_replicate]; exact Nat.le_refl k),
              List.nil_append, List.nil_append] at hdrop
            exact hdrop
          have htail_eq : tail = seg center (t + k + 2) tail.length := by
            have h := hdrop_eq
            rw [seg] at h
            have htl := (List.cons.inj h).2
            rw [show t + 1 + k + 1 = t + k + 2 by omega] at htl
            exact htl.symm
          have hc_true : center (t + (k + 1)) = true := by
            have h := hdrop_eq
            rw [seg] at h
            have hhd := (List.cons.inj h).1
            rwa [show t + (k + 1) = t + 1 + k by omega]
          have hor_true : orCol (t + (k + 1)) = true := by
            unfold orCol; unfold center at hc_true; rw [hc_true]; rfl
          have hseg_or : orCol t :: seg orCol (t + 1) w' =
              seg orCol t (k + 1) ++ true :: seg orCol (t + k + 2) tail.length := by
            change seg orCol t (w' + 1) = _
            have hlen2 : w' + 1 = (k + 1) + (tail.length + 1) := by omega
            have hseg2 : seg orCol (t + (k + 1)) (tail.length + 1) =
                true :: seg orCol (t + k + 2) tail.length := by
              rw [seg, hor_true, show t + (k + 1) + 1 = t + k + 2 by omega]
            rw [hlen2, hseg_split orCol (k + 1) (tail.length + 1) t, hseg2]
          rw [hseg_or]
          apply List.mem_flatMap.mpr
          refine ⟨seg orCol t (k + 1), hmem_mono, ?_⟩
          apply List.mem_map.mpr
          refine ⟨seg orCol (t + k + 2) tail.length, ?_, rfl⟩
          have hrec := ih tail.length (by omega) (t + k + 2)
          rwa [← htail_eq] at hrec

/-- Helper: general channel-budget covering of `drivenL (leftInt T') b s % 2^w` under `P`-periodic `center`. -/
theorem periodic_center_G_lowBit_cover_of_channel
    (cand : List Bool → List (List Bool))
    (hsound : ∀ t w, seg orCol t w ∈ cand (seg center t w))
    {T P : Nat} (hP : 0 < P) (hper : ∀ t, T ≤ t → center (t + P) = center t) (w : Nat) :
    let T' := max T 1
    let b := fun u => center (T' + u) && center (T' + u + 1)
    ∃ (cov : List (Nat × List Bool)),
      cov.length ≤ ((List.range P).map (fun r => (cand (seg center (T' + r) w)).length)).sum ∧
      ∀ s₁ s₂,
        (s₁ % P, seg orCol (T' + s₁) w) = (s₂ % P, seg orCol (T' + s₂) w) →
        drivenL (leftInt T') b s₁ % 2 ^ w = drivenL (leftInt T') b s₂ % 2 ^ w ∧
        (s₁ % P, seg orCol (T' + s₁) w) ∈ cov := by
  intro T' b
  let cov := (List.range P).flatMap (fun r => (cand (seg center (T' + r) w)).map (fun y => (r, y)))
  have hlen : cov.length = ((List.range P).map (fun r => (cand (seg center (T' + r) w)).length)).sum := by
    have hgen : ∀ rs : List Nat,
        (rs.flatMap (fun r => (cand (seg center (T' + r) w)).map (fun y => (r, y)))).length =
        (rs.map (fun r => (cand (seg center (T' + r) w)).length)).sum := by
      intro rs; induction rs with
      | nil => simp
      | cons r rs ihr => simp [List.flatMap_cons, List.length_append, ihr]
    exact hgen (List.range P)
  refine ⟨cov, Nat.le_of_eq hlen, fun s₁ s₂ hpair => ?_⟩
  have hmod : s₁ % P = s₂ % P := (Prod.mk.inj hpair).1
  have hor : seg orCol (T' + s₁) w = seg orCol (T' + s₂) w := (Prod.mk.inj hpair).2
  have hseg_phase : ∀ s m, seg center (T' + s) m = seg center (T' + s % P) m := by
    intro s m
    rw [seg_eq_iff]
    intro i _
    have hdiv : s = s % P + (s / P) * P := by
      have := Nat.div_add_mod s P; rw [Nat.mul_comm]; omega
    rw [show T' + s + i = (T' + s % P + i) + (s / P) * P by omega]
    exact periodic_mul_from hper (s / P) (T' + s % P + i) (by omega)
  have hc_eq : seg center (T' + s₁) (w + 1) = seg center (T' + s₂) (w + 1) := by
    rw [hseg_phase s₁ (w + 1), hseg_phase s₂ (w + 1), hmod]
  constructor
  · rw [← singleton_leftInt_eq_drivenL T' s₁, ← singleton_leftInt_eq_drivenL T' s₂]
    exact leftInt_mod_eq_of_center_orCol hc_eq hor
  · apply List.mem_flatMap.mpr
    refine ⟨s₁ % P, List.mem_range.mpr (Nat.mod_lt s₁ hP), ?_⟩
    apply List.mem_map.mpr
    refine ⟨seg orCol (T' + s₁) w, ?_, rfl⟩
    rw [← hseg_phase s₁ w]
    exact hsound (T' + s₁) w

/-- **All-Period 2-Adic Cantor-Set Trapping (`periodic_center_2adic_cantor_trapping`):**
If `center` is eventually `P`-periodic from `T`, then for `T' = max T 1`, `L₀ = leftInt T' > 0`,
and the `P`-periodic `101`-free injection stream `b u = center (T' + u) && center (T' + u + 1)`,
at EVERY width `w`, any finite list of times `ss` with pairwise distinct low-`w`-bit residues
`drivenL L₀ b s % 2^w` has `ss.length ^ 3 ≤ P ^ 3 * 3 ^ (w + 1)`! -/
theorem periodic_center_2adic_cantor_trapping {T P : Nat} (hP : 0 < P)
    (hper : ∀ t, T ≤ t → center (t + P) = center t) (w : Nat) (ss : List Nat)
    (hnd : (ss.map (fun s => drivenL (leftInt (max T 1))
      (fun u => center (max T 1 + u) && center (max T 1 + u + 1)) s % 2 ^ w)).Nodup) :
    ss.length ^ 3 ≤ P ^ 3 * 3 ^ (w + 1) := by
  let T' := max T 1
  let b := fun u => center (T' + u) && center (T' + u + 1)
  obtain ⟨cov, hcov_len, hcov_spec⟩ :=
    periodic_center_G_lowBit_cover_of_channel maskedCandidates seg_orCol_mem_maskedCandidates hP hper w
  have hnd_keys : (ss.map (fun s => (s % P, seg orCol (T' + s) w))).Nodup := by
    clear hcov_len
    induction ss with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨fun hm => hnd.1 ?_, ih hnd.2⟩
      obtain ⟨s₂, hs₂, heq⟩ := List.mem_map.mp hm
      refine List.mem_map.mpr ⟨s₂, hs₂, ?_⟩
      exact ((hcov_spec a s₂ heq.symm).1).symm
  have hle_cov : ss.length ≤ cov.length := by
    have h1 := nodup_length_le_cover hnd_keys (cov := cov) (fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact (hcov_spec s s rfl).2)
    rwa [List.length_map] at h1
  have hmax : ∀ (xs : List Nat), ∃ m, (m = 0 ∨ m ∈ xs) ∧ xs.sum ≤ xs.length * m := by
    intro xs
    induction xs with
    | nil => exact ⟨0, Or.inl rfl, by simp⟩
    | cons x rest ih =>
      obtain ⟨m, hm, hle⟩ := ih
      by_cases hxm : m ≤ x
      · refine ⟨x, Or.inr (List.mem_cons_self ..), ?_⟩
        simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
        have : rest.length * m ≤ rest.length * x := Nat.mul_le_mul_left _ hxm
        omega
      · refine ⟨m, ?_, ?_⟩
        · rcases hm with rfl | hmem
          · omega
          · exact Or.inr (List.mem_cons_of_mem x hmem)
        · simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          omega
  let xs := (List.range P).map (fun r => (maskedCandidates (seg center (T' + r) w)).length)
  obtain ⟨m, hm, hsum_le⟩ := hmax xs
  have hm_cube : m ^ 3 ≤ 3 ^ (w + 1) := by
    rcases hm with rfl | hmem
    · simp
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hmem
      have h := maskedCandidates_length_cube_le (seg center (T' + r) w)
      rwa [seg_length] at h
  have hxs_len : xs.length = P := by simp [xs]
  have hss_le : ss.length ≤ P * m := by
    have : cov.length ≤ P * m := by
      have h1 : xs.sum ≤ P * m := by rwa [hxs_len] at hsum_le
      exact Nat.le_trans hcov_len h1
    exact Nat.le_trans hle_cov this
  have hcube_mono : ∀ a b : Nat, a ≤ b → a ^ 3 ≤ b ^ 3 := fun a b h => Nat.pow_le_pow_left h 3
  have hmul_cube : (P * m) ^ 3 = P ^ 3 * m ^ 3 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
  calc
    ss.length ^ 3 ≤ (P * m) ^ 3 := hcube_mono _ _ hss_le
    _ = P ^ 3 * m ^ 3 := hmul_cube
    _ ≤ P ^ 3 * 3 ^ (w + 1) := Nat.mul_le_mul_left _ hm_cube

/-- **Pure 1-Variable Reduction of Official All-Period `Rule30Prize.Problem1` (`problem1_of_G_lowBit_growth`):**
If for EVERY nonzero `L₀ > 0` and EVERY periodic (`P > 0`), `101`-free injection stream `b : Nat → Bool`,
the 1-variable integer orbit `drivenL L₀ b s % 2^w` grows faster than `3^((w+1)/3)` (zero right half,
zero center-compatibility!), then official **`Rule30Prize.Problem1`** holds for ALL periods! -/
theorem problem1_of_G_lowBit_growth
    (hgrowth : ∀ (L₀ P : Nat), 0 < L₀ → 0 < P →
      ∀ (b : Nat → Bool), (∀ t, b (t + P) = b t) →
      (∀ t, !(b t && !(b (t + 1)) && b (t + 2)) = true) →
      ∀ A : Nat, ∃ (w : Nat) (ss : List Nat),
        (ss.map (fun s => drivenL L₀ b s % 2 ^ w)).Nodup ∧
        A ^ 3 * 3 ^ (w + 1) < ss.length ^ 3) :
    Problem1 := by
  unfold Problem1
  rintro ⟨T, P, hP, hper⟩
  let T' := max T 1
  let L₀ := leftInt T'
  let b := fun u => center (T' + u) && center (T' + u + 1)
  have hL₀ : 0 < L₀ := singleton_leftInt_pos (Nat.le_max_right T 1)
  have hb_per : ∀ u, b (u + P) = b u := fun u => by
    simp only [b]
    rw [show T' + (u + P) = (T' + u) + P by omega,
        show (T' + u) + P + 1 = (T' + u + 1) + P by omega,
        hper (T' + u) (by omega), hper (T' + u + 1) (by omega)]
  have hb_no101 : ∀ u, !(b u && !(b (u + 1)) && b (u + 2)) = true := fun u => by
    simpa only [b, show T' + (u + 1) = T' + u + 1 by omega,
      show T' + (u + 1) + 1 = T' + u + 2 by omega,
      show T' + (u + 2) = T' + u + 2 by omega,
      show T' + (u + 2) + 1 = T' + u + 3 by omega] using consecBlack_avoids_101 center (T' + u)
  obtain ⟨w, ss, hnd, hbig⟩ := hgrowth L₀ P hL₀ hP b hb_per hb_no101 P
  have hcap := periodic_center_2adic_cantor_trapping hP hper w ss hnd
  omega

/-- The masked cover counts distinct (phase, residue) pairs. -/
theorem problem1_of_G_phase_lowBit_growth_of_channel
    (cand : List Bool → List (List Bool)) (B : Nat → Nat)
    (hsound : ∀ t w, seg orCol t w ∈ cand (seg center t w))
    (hB : ∀ c : List Bool, (cand c).length ≤ B c.length)
    (hgrowth : ∀ (L₀ P : Nat), 0 < L₀ → 0 < P →
      ∀ (b : Nat → Bool), (∀ t, b (t + P) = b t) →
      (∀ t, !(b t && !(b (t + 1)) && b (t + 2)) = true) →
      ∀ A : Nat, ∃ (w : Nat) (ss : List Nat),
        (ss.map (fun s => (s % P, drivenL L₀ b s % 2 ^ w))).Nodup ∧
        A * B w < ss.length) :
    Problem1 := by
  unfold Problem1
  rintro ⟨T, P, hP, hper⟩
  let T' := max T 1
  let L₀ := leftInt T'
  let b := fun u => center (T' + u) && center (T' + u + 1)
  have hL₀ : 0 < L₀ := singleton_leftInt_pos (Nat.le_max_right T 1)
  have hb_per : ∀ u, b (u + P) = b u := fun u => by
    simp only [b]
    rw [show T' + (u + P) = (T' + u) + P by omega,
        show (T' + u) + P + 1 = (T' + u + 1) + P by omega,
        hper (T' + u) (by omega), hper (T' + u + 1) (by omega)]
  have hb_no101 : ∀ u, !(b u && !(b (u + 1)) && b (u + 2)) = true := fun u => by
    simpa only [b, show T' + (u + 1) = T' + u + 1 by omega,
      show T' + (u + 1) + 1 = T' + u + 2 by omega,
      show T' + (u + 2) = T' + u + 2 by omega,
      show T' + (u + 2) + 1 = T' + u + 3 by omega] using consecBlack_avoids_101 center (T' + u)
  obtain ⟨w, ss, hnd, hbig⟩ := hgrowth L₀ P hL₀ hP b hb_per hb_no101 P
  obtain ⟨cov, hcov_len, hcov_spec⟩ :=
    periodic_center_G_lowBit_cover_of_channel cand hsound hP hper w
  have hnd_keys : (ss.map (fun s => (s % P, seg orCol (T' + s) w))).Nodup := by
    clear hcov_len hbig
    induction ss with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨fun hm => hnd.1 ?_, ih hnd.2⟩
      obtain ⟨s₂, hs₂, heq⟩ := List.mem_map.mp hm
      refine List.mem_map.mpr ⟨s₂, hs₂, ?_⟩
      have phase : s₂ % P = a % P := (Prod.mk.inj heq).1
      exact Prod.ext phase ((hcov_spec a s₂ heq.symm).1).symm
  have hle_cov : ss.length ≤ cov.length := by
    have h1 := nodup_length_le_cover hnd_keys (cov := cov) (fun x hx => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact (hcov_spec s s rfl).2)
    rwa [List.length_map] at h1
  have hsum_le : ((List.range P).map (fun r => (cand (seg center (T' + r) w)).length)).sum ≤ P * B w := by
    have hgen : ∀ (rs : List Nat),
        (rs.map (fun r => (cand (seg center (T' + r) w)).length)).sum ≤ rs.length * B w := by
      intro rs; induction rs with
      | nil => simp
      | cons r rs ihr =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have h1 := hB (seg center (T' + r) w)
        rw [seg_length] at h1
        omega
    simpa [List.length_range] using hgen (List.range P)
  dsimp only [T'] at hsum_le
  omega

/-- The version using distinct residues across all driver phases. -/
theorem problem1_of_G_lowBit_growth_of_channel
    (cand : List Bool → List (List Bool)) (B : Nat → Nat)
    (hsound : ∀ t w, seg orCol t w ∈ cand (seg center t w))
    (hB : ∀ c : List Bool, (cand c).length ≤ B c.length)
    (hgrowth : ∀ (L₀ P : Nat), 0 < L₀ → 0 < P →
      ∀ (b : Nat → Bool), (∀ t, b (t + P) = b t) →
      (∀ t, !(b t && !(b (t + 1)) && b (t + 2)) = true) →
      ∀ A : Nat, ∃ (w : Nat) (ss : List Nat),
        (ss.map (fun s => drivenL L₀ b s % 2 ^ w)).Nodup ∧
        A * B w < ss.length) :
    Problem1 := by
  apply problem1_of_G_phase_lowBit_growth_of_channel cand B hsound hB
  intro L₀ P hL₀ hP b hb hb101 A
  obtain ⟨w,ss,distinct,bound⟩ := hgrowth L₀ P hL₀ hP b hb hb101 A
  refine ⟨w,ss,?_,bound⟩
  let value := fun s => drivenL L₀ b s % 2^w
  have preserve : ∀ l : List Nat, (l.map value).Nodup →
      (l.map (fun s => (s % P, value s))).Nodup := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.map_cons, List.nodup_cons]
      intro h
      refine ⟨fun hm => h.1 ?_, ih h.2⟩
      obtain ⟨s,hs,eq⟩ := List.mem_map.mp hm
      exact List.mem_map.mpr ⟨s,hs,congrArg Prod.snd eq⟩
  exact preserve ss distinct

/-- Only collisions within a driver phase count toward the first repeat. -/
theorem problem1_of_G_phase_first_repeat_of_channel
    (cand : List Bool → List (List Bool)) (B : Nat → Nat)
    (hsound : ∀ t w, seg orCol t w ∈ cand (seg center t w))
    (hB : ∀ c : List Bool, (cand c).length ≤ B c.length)
    (hgrowth : ∀ (L₀ P : Nat), 0 < L₀ → 0 < P →
      ∀ (b : Nat → Bool), (∀ t, b (t + P) = b t) →
      (∀ t, !(b t && !(b (t + 1)) && b (t + 2)) = true) →
      ∀ A : Nat, ∃ w N : Nat,
        (∀ s t, s < t → t < N → s % P = t % P →
          drivenL L₀ b s % 2^w ≠ drivenL L₀ b t % 2^w) ∧ A * B w < N) : Problem1 := by
  apply problem1_of_G_phase_lowBit_growth_of_channel cand B hsound hB
  intro L₀ P hL₀ hP b hb hb101 A
  obtain ⟨w,N,distinct,bound⟩ := hgrowth L₀ P hL₀ hP b hb hb101 A
  refine ⟨w,List.range N,?_,by simpa using bound⟩
  apply nodup_map_of_inj_on List.nodup_range
  intro s hs t ht eq
  by_cases lt : s < t
  · exact (distinct s t lt (List.mem_range.mp ht) (congrArg Prod.fst eq) (congrArg Prod.snd eq)).elim
  · by_cases gt : t < s
    · exact (distinct t s gt (List.mem_range.mp hs) (congrArg Prod.fst eq.symm) (congrArg Prod.snd eq.symm)).elim
    · omega

/-- **Parity-Trace Entropy Reduction (`problem1_of_G_parity_entropy`):**
If for EVERY nonzero `L₀ > 0` and EVERY periodic `101`-free `b`, the 1D parity trace
`t ↦ (drivenL L₀ b t).testBit 0` has temporal factor complexity exceeding `A · 3^((w+1)/3)`,
then official **`Rule30Prize.Problem1`** holds for ALL periods! -/
theorem problem1_of_G_parity_entropy
    (hgrowth : ∀ (L₀ P : Nat), 0 < L₀ → 0 < P →
      ∀ (b : Nat → Bool), (∀ t, b (t + P) = b t) →
      (∀ t, !(b t && !(b (t + 1)) && b (t + 2)) = true) →
      ∀ A : Nat, ∃ (w : Nat) (ss : List Nat),
        (ss.map (fun s => seg (drivenParity L₀ b) s w)).Nodup ∧
        A ^ 3 * 3 ^ (w + 1) < ss.length ^ 3) :
    Problem1 := by
  apply problem1_of_G_lowBit_growth
  intro L₀ P hL₀ hP b hb_per hb_no101 A
  obtain ⟨w, ss, hnd, hbig⟩ := hgrowth L₀ P hL₀ hP b hb_per hb_no101 (P * A)
  -- Pigeonhole across the P phases r = 0..P-1: some phase r has ≥ ss.length / P elements!
  -- Even cleaner: filter ss by (s % P = r); the sum of lengths over r < P equals ss.length!
  have hsum_part : ∀ (xs : List Nat),
      ((List.range P).map (fun r => (xs.filter (fun s => decide (s % P = r))).length)).sum = xs.length := by
    intro xs
    induction xs with
    | nil =>
      have h0 : ∀ n, ((List.range n).map (fun _ => 0)).sum = 0 := by
        intro n; induction n with | zero => rfl | succ n ihn => simp [List.range_succ, ihn]
      simpa using h0 P
    | cons x rest ih =>
      have hinc : ∀ (rs : List Nat), rs.Nodup →
          (rs.map (fun r => ((x :: rest).filter (fun s => decide (s % P = r))).length)).sum =
            (rs.map (fun r => (rest.filter (fun s => decide (s % P = r))).length)).sum +
              (if x % P ∈ rs then 1 else 0) := by
        intro rs hrs
        induction rs with
        | nil => simp
        | cons r rs ihr =>
          have ⟨hnr, hnd_rs⟩ := List.nodup_cons.mp hrs
          simp only [List.map_cons, List.sum_cons]
          rw [ihr hnd_rs, List.filter_cons]
          by_cases hxr : x % P = r
          · simp [hxr, hnr]
            omega
          · have hmem : (x % P ∈ r :: rs) ↔ (x % P ∈ rs) := by
              constructor
              · intro hm; rcases List.mem_cons.mp hm with h1 | h2
                · exact absurd h1 hxr
                · exact h2
              · intro h2; exact List.mem_cons_of_mem r h2
            by_cases hmr : x % P ∈ rs
            · have hmr' : x % P ∈ r :: rs := hmem.mpr hmr
              simp [hxr, hmr, hmr']
              omega
            · have hmr' : x % P ∉ r :: rs := fun h => hmr (hmem.mp h)
              simp [hxr, hmr, hmr']
      have hstep := hinc (List.range P) List.nodup_range
      have hmem : x % P ∈ List.range P := List.mem_range.mpr (Nat.mod_lt x hP)
      simp only [hmem, ↓reduceIte] at hstep
      rw [hstep, ih]; simp
  have hex_phase : ∃ r, r < P ∧ ss.length ≤ P * (ss.filter (fun s => decide (s % P = r))).length := by
    apply Classical.byContradiction
    intro hno
    have hlt_each : ∀ r ∈ List.range P,
        P * (ss.filter (fun s => decide (s % P = r))).length < ss.length := by
      intro r hr
      have hr' := List.mem_range.mp hr
      exact Classical.byContradiction fun hge => hno ⟨r, hr', by omega⟩
    have hsum_lt : ∀ (rs : List Nat), 0 < rs.length →
        (∀ r ∈ rs, P * (ss.filter (fun s => decide (s % P = r))).length < ss.length) →
        P * (rs.map (fun r => (ss.filter (fun s => decide (s % P = r))).length)).sum < rs.length * ss.length := by
      intro rs hpos hlt
      induction rs with
      | nil => simp at hpos
      | cons r rs ihr =>
        cases rs with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            List.length_singleton, Nat.one_mul]
          exact hlt r (List.mem_cons_self ..)
        | cons r2 rs2 =>
          simp only [List.map_cons, List.sum_cons, Nat.mul_add]
          have h1 := hlt r (List.mem_cons_self ..)
          have h2 := ihr (by simp) (fun x hx => hlt x (List.mem_cons_of_mem r hx))
          simp only [List.map_cons, List.sum_cons, Nat.mul_add] at h2
          have hlen_c : (r :: r2 :: rs2).length * ss.length = ss.length + (r2 :: rs2).length * ss.length := by
            rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
          rw [hlen_c]
          omega
    have hfinal := hsum_lt (List.range P) (by rw [List.length_range]; exact hP) hlt_each
    rw [hsum_part ss, List.length_range] at hfinal
    omega
  obtain ⟨r, _, hphase_len⟩ := hex_phase
  let ss_r := ss.filter (fun s => decide (s % P = r))
  refine ⟨w, ss_r, ?_, ?_⟩
  · have hnd_r : (ss_r.map (fun s => seg (drivenParity L₀ b) s w)).Nodup := by
      have hsub : ss_r.Sublist ss := List.filter_sublist
      exact hnd.sublist (hsub.map _)
    have hmem_r : ∀ s ∈ ss_r, s % P = r := fun s hs => by
      have := (List.mem_filter.mp hs).2; simpa using this
    have hlift : ∀ xs : List Nat,
        (xs.map (fun s => seg (drivenParity L₀ b) s w)).Nodup →
        (∀ s ∈ xs, s % P = r) →
        (xs.map (fun s => drivenL L₀ b s % 2 ^ w)).Nodup := by
      intro xs
      induction xs with
      | nil => intro _ _; simp
      | cons a rest ih =>
        intro hnd_x hmem_x
        simp only [List.map_cons, List.nodup_cons] at hnd_x ⊢
        have ha : a % P = r := hmem_x a (List.mem_cons_self ..)
        refine ⟨fun hm => hnd_x.1 ?_, ih hnd_x.2 (fun s hs => hmem_x s (List.mem_cons_of_mem a hs))⟩
        obtain ⟨s₂, hs₂, heq⟩ := List.mem_map.mp hm
        have hs₂_mod : s₂ % P = r := hmem_x s₂ (List.mem_cons_of_mem a hs₂)
        refine List.mem_map.mpr ⟨s₂, hs₂, ?_⟩
        have hdiv1 : a = P * (a / P) + r := by have := Nat.div_add_mod a P; omega
        have hdiv2 : s₂ = P * (s₂ / P) + r := by have := Nat.div_add_mod s₂ P; omega
        rw [hdiv1, hdiv2] at heq ⊢
        exact ((drivenL_phase_lowBit_iff_parityFactor L₀ P b hb_per r (a / P) (s₂ / P) w).mp heq.symm).symm
    exact hlift ss_r hnd_r hmem_r
  · have hcube_le : ss.length ^ 3 ≤ P ^ 3 * ss_r.length ^ 3 := by
      have h1 : ss.length ^ 3 ≤ (P * ss_r.length) ^ 3 := Nat.pow_le_pow_left hphase_len 3
      have h2 : (P * ss_r.length) ^ 3 = P ^ 3 * ss_r.length ^ 3 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
      omega
    have hPA : (P * A) ^ 3 * 3 ^ (w + 1) = P ^ 3 * (A ^ 3 * 3 ^ (w + 1)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    rw [hPA] at hbig
    have hP3 : 0 < P ^ 3 := Nat.pow_pos hP
    have hlt : P ^ 3 * (A ^ 3 * 3 ^ (w + 1)) < P ^ 3 * ss_r.length ^ 3 := Nat.lt_of_lt_of_le hbig hcube_le
    exact Nat.lt_of_mul_lt_mul_left hlt

/-- **First-Repeat Scale Reduction (`problem1_of_G_first_repeat_growth`):**
Just proving that the first `w`-bit collision age `N` of `drivenL L₀ b t % 2^w` (where `0..N-1`
are pairwise distinct mod `2^w`) grows faster than `3^((w+1)/3)` already settles **`Rule30Prize.Problem1`**! -/
theorem problem1_of_G_first_repeat_growth
    (hrep : ∀ (L₀ P : Nat), 0 < L₀ → 0 < P →
      ∀ (b : Nat → Bool), (∀ t, b (t + P) = b t) →
      (∀ t, !(b t && !(b (t + 1)) && b (t + 2)) = true) →
      ∀ A : Nat, ∃ (w N : Nat),
        (∀ s t, s < t → t < N → drivenL L₀ b s % 2 ^ w ≠ drivenL L₀ b t % 2 ^ w) ∧
        A ^ 3 * 3 ^ (w + 1) < N ^ 3) :
    Problem1 := by
  apply problem1_of_G_lowBit_growth
  intro L₀ P hL₀ hP b hb_per hb_no101 A
  obtain ⟨w, N, hdistinct, hbig⟩ := hrep L₀ P hL₀ hP b hb_per hb_no101 A
  refine ⟨w, List.range N, ?_, by rw [List.length_range]; exact hbig⟩
  apply nodup_map_of_inj_on List.nodup_range
  intro s hs t ht heq
  have hs' := List.mem_range.mp hs
  have ht' := List.mem_range.mp ht
  by_cases hlt : s < t
  · exact absurd heq (hdistinct s t hlt ht')
  · by_cases hgt : t < s
    · exact absurd heq.symm (hdistinct t s hgt hs')
    · omega

/-- If an orbit begins with top bit `k`, a width-`w` repetition starting
at ages `P*m+r` and `P*n+r` requires `w ≤ k+P*n+r`. -/
theorem phase_repeat_width_le {L P k r m n w : Nat} {b : Nat → Bool}
    (lo : 2^k ≤ L) (hi : L < 2^(k+1)) (hP : 0 < P)
    (hb : ∀ t, b (t+P) = b t) (ages : m < n)
    (repeatFactor : seg (drivenParity L b) (P*m+r) w =
      seg (drivenParity L b) (P*n+r) w) :
    w ≤ k+P*n+r := by
  have hs : P*m+r < P*n+r := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left ages hP) _
  have early := drivenL_band_all_b b lo hi (P*m+r)
  have late := drivenL_band_all_b b lo hi (P*n+r)
  have coincides := (drivenL_phase_lowBit_iff_parityFactor L P b hb r m n w).2 repeatFactor
  by_cases h : w ≤ k+P*n+r
  · exact h
  exfalso
  have ePow : 2^(k+(P*m+r)+1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have lPow : 2^(k+(P*n+r)+1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le early.2 ePow),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le late.2 lPow)] at coincides
  have hsep : 2^(k+(P*m+r)+1) ≤ 2^(k+(P*n+r)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- In the autonomous case, for any suffix starting at age `T`, the
shortest prefix containing two occurrences of a width-`w` factor has
length at least `2*w-(k+T)`. -/
theorem autonomous_repetition_prefix_ge {L k T s t w R : Nat}
    (lo : 2^k ≤ L) (hi : L < 2^(k+1)) (starts : s < t)
    (fit : t+w ≤ R)
    (repeatFactor : seg (drivenParity L (fun _ => false)) (T+s) w =
      seg (drivenParity L (fun _ => false)) (T+t) w) :
    2*w ≤ R+(k+T) := by
  have h := phase_repeat_width_le (P := 1) (r := T) (m := s) (n := t) (w := w)
    (b := fun _ => false) lo hi (by decide) (fun _ => rfl) starts
    (by simpa [Nat.add_comm] using repeatFactor)
  omega

/-- Blocking a phase subsequence into consecutive `P`-bit letters gives
the same repetition bound in block units, with the finite offset paid
just once. -/
theorem phase_block_repetition_prefix_ge {L P k r m n w R : Nat} {b : Nat → Bool}
    (lo : 2^k ≤ L) (hi : L < 2^(k+1)) (hP : 0 < P)
    (hb : ∀ t, b (t+P) = b t) (ages : m < n) (fit : n+w ≤ R)
    (repeatFactor : seg (drivenParity L b) (P*m+r) (P*w) =
      seg (drivenParity L b) (P*n+r) (P*w)) :
    P*(2*w) ≤ P*R+(k+r) := by
  have h := phase_repeat_width_le lo hi hP hb ages repeatFactor
  have hfit := Nat.mul_le_mul_left P fit
  rw [Nat.mul_add] at hfit
  rw [← Nat.mul_assoc, Nat.mul_comm P 2, Nat.mul_assoc, Nat.two_mul]
  omega

/-!
Bugeaud and Kim, "On the b-ary expansions of log(1 + 1/a) and e",
Theorem 3.3, derives a liminf factor-complexity slope of at least 9/8
from a repetition exponent at least 2. That external combinatorial
theorem applies to the exact finite inequalities below.
-/

/-- The joint trace of parity and injection obeys the repetition bound
for any driver, including aperiodic drivers. -/
theorem joint_trace_repetition_prefix_ge {L k T s t w R : Nat} {b : Nat → Bool}
    (lo : 2^k ≤ L) (hi : L < 2^(k+1)) (starts : s < t)
    (fit : t+w ≤ R)
    (driver : ∀ i < w, b (T+s+i) = b (T+t+i))
    (trace : ∀ i < w, drivenParity L b (T+s+i) = drivenParity L b (T+t+i)) :
    2*w ≤ R+(k+T) := by
  have early := drivenL_band_all_b b lo hi (T+s)
  have late := drivenL_band_all_b b lo hi (T+t)
  have agree := (drivenL_mod_iff_parity_seg L b (T+s) (T+t) w
    (fun i h => driver i (by omega))).mpr ((seg_eq_iff ..).2 trace)
  by_cases short : w ≤ k+T+t
  · omega
  have ePow : 2^(k+(T+s)+1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have lPow : 2^(k+(T+t)+1) ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le early.2 ePow),
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le late.2 lPow)] at agree
  have disjoint : 2^(k+(T+s)+1) ≤ 2^(k+(T+t)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- The actual singleton's center and masked east-observation joint
trace obeys the early-repetition bound at every width and offset. -/
theorem singleton_masked_repetition_prefix_ge {T s t w R : Nat}
    (starts : s < t) (fit : t+w ≤ R)
    (hc : ∀ i < w, Ruliology.CellularAutomata.Rule30Prize.center (T+s+i) =
      Ruliology.CellularAutomata.Rule30Prize.center (T+t+i))
    (ho : ∀ i < w, orCol (T+s+i) = orCol (T+t+i)) :
    2*w ≤ R+T := by
  by_cases short : w ≤ T+t
  · omega
  have wpos : 0 < w := by omega
  have c := (seg_eq_iff ..).2 hc
  change seg Ruliology.CellularAutomata.Rule30Prize.center (T+s) w =
    seg Ruliology.CellularAutomata.Rule30Prize.center (T+t) w at c
  rw [show w=w-1+1 by omega] at c
  have masked : seg orCol (T+s) (w-1) = seg orCol (T+t) (w-1) :=
    (seg_eq_iff ..).2 (fun i h => ho i (by omega))
  have agree := leftInt_mod_eq_of_center_orCol c masked
  let j := T+t-1
  have ht : j < w-1 := by dsimp [j]; omega
  have bits := congrArg (fun x : Nat => x.testBit j) agree
  simp only [Nat.testBit_mod_two_pow, ht, decide_true, Bool.true_and, testBit_leftInt] at bits
  have early : Ruliology.CellularAutomata.Rule30Jen.cell (T+s) (-((j+1:Nat):Int)) = false :=
    Ruliology.CellularAutomata.Rule30Jen.cell_eq_false_of_lt _ _ (by dsimp [j]; omega)
  have late : Ruliology.CellularAutomata.Rule30Jen.cell (T+t) (-((j+1:Nat):Int)) = true := by
    rw [show j+1=T+t by dsimp [j]; omega]
    exact Ruliology.CellularAutomata.Rule30Jen.cell_left_edge _
  rw [early,late] at bits
  contradiction

end Ruliology.CellularAutomata.Rule30DrivenLeftComplexity
