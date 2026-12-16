module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30: the first witness-free delay is at most any eventual period

Write `c t`, `b t`, `e t` for the center, its left neighbor and its right neighbor at time `t`,
so that `c (t + 1) = b t ⊕ (c t ∨ e t)`. Fix a scale `k`, put `n = 2 ^ k / 2`, `B = n - 1` and
`V = m_k · 2 ^ k`, where `m_k` is the last value of `lcm(1, 3, …, 2 j + 1)` that does not exceed
`k`. Compare the neighbors at `B + r` and `B + r + V` for `0 ≤ r < n`:

* `ub k r = b (B + r) ⊕ b (B + r + V)` and `ue k r = e (B + r) ⊕ e (B + r + V)`;
* a witness for the delay `h` at `r` is a change of `ub` between `r` and `r + h` without a change
  of `ue` (`witness`), `Vcount k h` counts the witnesses, and `tau k` is the least `1 ≤ h < n`
  with no witness, or `n`.

* `tau_le`: if the center is `P`-periodic from `T`, then `tau k ≤ P` at every scale with
  `B ≥ T`, `P ∣ V` and `P < n`. At equal centers the relation `c (t + 1) = b t ⊕ (c t ∨ e t)`
  at `t` and `t + V` gives `ub = ¬c ∧ ue` (`diff_rule`), and the center is the same at `B + r`
  and `B + r + P`.
* `eventually_tau_le`: every eventual period `P` bounds `tau k` at all large scales, since every
  odd number divides `m_k` from some scale on (`odd_dvd_mk`).
* `problem1_of_unbounded_tau`: if `tau` is unbounded, Problem 1 holds.

For the single seed, `tau k = 125, 252, 506, 1017, 2043, 4092` at `k = 8, …, 13` (computation,
not in this module), close to `n`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30FirstWitnessDelay

open Rule30Jen Rule30Prize

/-- The left neighbor of the center. -/
def b (t : Nat) : Bool := cell t (-1)

/-- The right neighbor of the center. -/
def e (t : Nat) : Bool := cell t 1

theorem center_succ (t : Nat) : center (t + 1) = xor (b t) (center t || e t) := rfl

/-- `lcm(1, 3, …, 2 j + 1)`. -/
def oddLcm : Nat → Nat
  | 0 => 1
  | j + 1 => Nat.lcm (oddLcm j) (2 * j + 3)

/-- The largest `j ≤ k` with `oddLcm j ≤ k` (or `0`). -/
def jk (k : Nat) : Nat := ((List.range (k + 1)).filter (fun j => decide (oddLcm j ≤ k))).foldl max 0

/-- The multiplier `m_k`. -/
def mk (k : Nat) : Nat := oddLcm (jk k)

def n (k : Nat) : Nat := 2 ^ k / 2

def B (k : Nat) : Nat := n k - 1

def V (k : Nat) : Nat := mk k * 2 ^ k

def ub (k r : Nat) : Bool := xor (b (B k + r)) (b (B k + r + V k))

def ue (k r : Nat) : Bool := xor (e (B k + r)) (e (B k + r + V k))

/-- A witness for the delay `h` at `r`: `U_k(r) ⊕ U_k(r + h) = (1, 0)`. -/
def witness (k h r : Nat) : Bool := xor (ub k r) (ub k (r + h)) && !(xor (ue k r) (ue k (r + h)))

/-- The number of witnesses for the delay `h`. -/
def Vcount (k h : Nat) : Nat := ((List.range (n k - h)).filter (witness k h)).length

/-- The first delay `1 ≤ h < n` without witness, or `n`. -/
def tau (k : Nat) : Nat := ((List.range' 1 (n k - 1)).find? (fun h => Vcount k h == 0)).getD (n k)

/-! ### The local identity -/

/-- If `w₀ ⊕ (c ∨ e₀) = w₁ ⊕ (c ∨ e₁)` then `w₀ ⊕ w₁ = ¬c ∧ (e₀ ⊕ e₁)`. -/
theorem diff_rule (w₀ w₁ c e₀ e₁ : Bool) (h : xor w₀ (c || e₀) = xor w₁ (c || e₁)) :
    xor w₀ w₁ = (!c && xor e₀ e₁) := by
  cases w₀ <;> cases w₁ <;> cases c <;> cases e₀ <;> cases e₁ <;> simp_all

/-! ### Periods -/

theorem period_mul {T P : Nat} (hT : ∀ t, T ≤ t → center (t + P) = center t) :
    ∀ m t, T ≤ t → center (t + m * P) = center t := by
  intro m
  induction m with
  | zero => intro t _; simp
  | succ m ih =>
    intro t ht
    rw [Nat.succ_mul, ← Nat.add_assoc, hT (t + m * P) (by omega), ih t ht]

theorem period_dvd {T P W : Nat} (hT : ∀ t, T ≤ t → center (t + P) = center t) (hW : P ∣ W) :
    ∀ t, T ≤ t → center (t + W) = center t := by
  obtain ⟨m, rfl⟩ := hW
  intro t ht
  rw [Nat.mul_comm]; exact period_mul hT m t ht

/-- Under a period dividing `V`, the left difference is the right difference on white centers. -/
theorem ub_rule {k T P : Nat} (hT : ∀ t, T ≤ t → center (t + P) = center t) (hV : P ∣ V k)
    (r : Nat) (hB : T ≤ B k + r) : ub k r = (!center (B k + r) && ue k r) := by
  have h0 := period_dvd hT hV (B k + r) hB
  have h1 := period_dvd hT hV (B k + r + 1) (by omega)
  have eq : xor (b (B k + r)) (center (B k + r) || e (B k + r)) =
      xor (b (B k + r + V k)) (center (B k + r) || e (B k + r + V k)) := by
    rw [← center_succ, ← h0, ← center_succ, show B k + r + V k + 1 = B k + r + 1 + V k by omega, h1]
  exact diff_rule _ _ _ _ _ eq

/-- **No witness at an eventual period.** -/
theorem no_witness {k T P : Nat} (hT : ∀ t, T ≤ t → center (t + P) = center t) (hV : P ∣ V k)
    (hB : T ≤ B k) : ∀ r, witness k P r = false := by
  intro r
  have hc : center (B k + (r + P)) = center (B k + r) := by
    rw [← Nat.add_assoc]; exact hT (B k + r) (by omega)
  simp only [witness]
  rw [ub_rule hT hV r (by omega), ub_rule hT hV (r + P) (by omega), hc]
  cases center (B k + r) <;> cases ue k r <;> cases ue k (r + P) <;> rfl

theorem find_le (p : Nat → Bool) : ∀ m s x, s ≤ x → x < s + m → p x = true →
    ∃ h, (List.range' s m).find? p = some h ∧ h ≤ x := by
  intro m
  induction m with
  | zero => intro s x _ h2 _; omega
  | succ m ih =>
    intro s x h1 h2 hp
    rw [List.range'_succ]
    by_cases hs : p s = true
    · exact ⟨s, by simp [List.find?, hs], h1⟩
    · have hx : s + 1 ≤ x := by
        rcases Nat.eq_or_lt_of_le h1 with h | h
        · subst h; exact absurd hp hs
        · exact h
      obtain ⟨h, hf, hle⟩ := ih (s + 1) x hx (by omega) hp
      exact ⟨h, by simp [List.find?, hs, hf], hle⟩

/-- **The first witness-free delay is at most the period.** -/
theorem tau_le {k T P : Nat} (hP : 0 < P) (hT : ∀ t, T ≤ t → center (t + P) = center t)
    (hV : P ∣ V k) (hB : T ≤ B k) (hn : P < n k) : tau k ≤ P := by
  have hz : (Vcount k P == 0) = true := by
    have : (List.range (n k - P)).filter (witness k P) = [] := by
      rw [List.filter_eq_nil_iff]; intro r _; simp [no_witness hT hV hB r]
    simp [Vcount, this]
  obtain ⟨h, hf, hle⟩ := find_le (fun h => Vcount k h == 0) (n k - 1) 1 P hP (by omega) hz
  simp only [tau, hf, Option.getD_some]
  exact hle

/-! ### Every period divides `V` at large scales -/

theorem oddLcm_pos : ∀ j, 0 < oddLcm j
  | 0 => by decide
  | j + 1 => Nat.lcm_pos (oddLcm_pos j) (by omega)

theorem oddLcm_dvd_succ (j : Nat) : oddLcm j ∣ oddLcm (j + 1) := Nat.dvd_lcm_left _ _

theorem oddLcm_dvd_of_le {i j : Nat} (h : i ≤ j) : oddLcm i ∣ oddLcm j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.dvd_refl _
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · rw [h']; exact Nat.dvd_refl _
    · exact Nat.dvd_trans (ih (by omega)) (oddLcm_dvd_succ j)

theorem odd_dvd_oddLcm (j : Nat) : 2 * j + 1 ∣ oddLcm j := by
  cases j with
  | zero => exact Nat.dvd_refl 1
  | succ j => exact Nat.dvd_lcm_right _ _

theorem le_foldl_max : ∀ (l : List Nat) (acc x : Nat), (x ∈ l ∨ x ≤ acc) → x ≤ l.foldl max acc := by
  intro l
  induction l with
  | nil => intro acc x h; simp at h; exact h
  | cons a l ih =>
    intro acc x h
    simp only [List.foldl]
    apply ih
    rcases h with h | h
    · simp at h
      rcases h with rfl | h
      · exact Or.inr (Nat.le_max_right _ _)
      · exact Or.inl h
    · exact Or.inr (Nat.le_trans h (Nat.le_max_left _ _))

theorem jk_ge {k j : Nat} (hj : j ≤ k) (hk : oddLcm j ≤ k) : j ≤ jk k :=
  le_foldl_max _ 0 j (Or.inl (by simp [List.mem_filter, List.mem_range]; exact ⟨by omega, hk⟩))

/-- Every odd number divides `m_k` from some scale on. -/
theorem odd_dvd_mk (j k : Nat) (h1 : j ≤ k) (h2 : oddLcm j ≤ k) : 2 * j + 1 ∣ mk k :=
  Nat.dvd_trans (odd_dvd_oddLcm j) (oddLcm_dvd_of_le (jk_ge h1 h2))

theorem odd_part : ∀ P, 0 < P → ∃ j a, P = (2 * j + 1) * 2 ^ a := by
  intro P
  induction P using Nat.strongRecOn with
  | ind P ih =>
    intro hP
    rcases Nat.mod_two_eq_zero_or_one P with h2 | h2
    · obtain ⟨j, a, h⟩ := ih (P / 2) (by omega) (by omega)
      refine ⟨j, a + 1, ?_⟩
      have hP2 : P = 2 * (P / 2) := by omega
      rw [hP2, h, Nat.pow_succ]
      simp only [Nat.mul_comm, Nat.mul_left_comm]
    · exact ⟨P / 2, 0, by simp; omega⟩

theorem n_ge (k : Nat) : k ≤ n k + 1 := by
  have := Nat.lt_two_pow_self (n := k)
  simp only [n]
  rcases k with _ | k
  · simp
  · rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    have := Nat.lt_two_pow_self (n := k)
    omega

/-- **Every eventual period bounds `tau` at all large scales.** -/
theorem eventually_tau_le {T P : Nat} (hP : 0 < P) (hT : ∀ t, T ≤ t → center (t + P) = center t) :
    ∃ K, ∀ k, K ≤ k → tau k ≤ P := by
  obtain ⟨j, a, hPa⟩ := odd_part P hP
  refine ⟨j + a + oddLcm j + T + P + 3, fun k hk => tau_le hP hT ?_ ?_ ?_⟩
  · rw [hPa, V]
    exact Nat.mul_dvd_mul (odd_dvd_mk j k (by omega) (by omega)) (Nat.pow_dvd_pow 2 (by omega))
  · have := n_ge k; simp only [B]; omega
  · have := n_ge k; omega

theorem bounded_below (f : Nat → Nat) : ∀ K, ∃ M, ∀ k, k < K → f k ≤ M := by
  intro K
  induction K with
  | zero => exact ⟨0, fun k hk => by omega⟩
  | succ K ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M (f K), fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · exact Nat.le_trans (hM k h) (Nat.le_max_left _ _)
    · rw [h]; exact Nat.le_max_right _ _

/-- **Bridge.** If the first witness-free delay is unbounded over the scales, Problem 1 holds. -/
theorem problem1_of_unbounded_tau (h : ∀ M, ∃ k, M < tau k) : Problem1 := by
  rintro ⟨T, P, hP, hT⟩
  obtain ⟨K, hK⟩ := eventually_tau_le hP hT
  obtain ⟨M, hM⟩ := bounded_below tau K
  obtain ⟨k, hk⟩ := h (max M P)
  by_cases hkK : k < K
  · have := hM k hkK; have := Nat.le_max_left M P; omega
  · have := hK k (by omega); have := Nat.le_max_right M P; omega

end Rule30FirstWitnessDelay
end Ruliology.CellularAutomata
