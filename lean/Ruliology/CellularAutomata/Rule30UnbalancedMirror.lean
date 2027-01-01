module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-!
# A repeating column allows no unbalanced relation

Let column `i` of a configuration with a leftmost black cell be eventually periodic. Then for no `s`
is the cell at `i + s + 1`, from some tick on, a function of the cells `i - s, …, i + s` and of the
tick modulo some `q` (`no_unbalanced`). More is true: for every clock there are late ticks of equal
phase with equal cells `i - n, …, i + n` and different cells `i + n` one tick later (`crossing`).
So the XOR of the cell at `i + b` with any function `g` of the cells nearer to `i` is not eventually
periodic (`xor_not_periodic`). With `g` the cell at `p`
this is a pair of cells at different distances (`pair_not_periodic`); with `g` an XOR of cells it is
any mask that reaches further to the right of `i` than to the left.

**Proof.** Beside a repeating column the cell at `i - s` is decided by the cells `i - s + 1, …, i + s`
and the phase (`peel`). If the next cell at `i + s` were decided too, the strip `i - s + 1, …, i + s`
would run on its own with a periodic clock. It would become periodic, and the cell at `i + 1` with
it, against Jen's theorem. This gives `crossing`. At the two ticks the cells at `i + s + 1` must
differ, which gives `no_unbalanced`.

The argument uses left permutivity and the leftmost black cell only, so it does not separate Rule 30
from rules such as Rule 90 whose center repeats. In `Rule30Orbit.Endpoint.split` the repeating column
is the right end of the strip and the undecided cell the left end; here the repeating column is in
the middle. `Rule30BondAndMaskAperiodicity.non_nested_f2_mask_jen` treats two XOR masks of which
neither spans the other; here the mask spans the repeating column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30UnbalancedMirror

open Rule30Jen Rule30Realization Rule30FiniteConfigs

/-- Two rows whose futures agree in column `i`, and that agree at `i - a + 1, …, i + a`, agree
at `i - a`. -/
theorem peel {x : Int → Bool} {i : Int} (a : Nat) : ∀ {u v : Nat},
    (∀ r, evol x (u + r) i = evol x (v + r) i) →
    (∀ p, i - a < p → p ≤ i + a → evol x u p = evol x v p) →
    evol x u (i - a) = evol x v (i - a) := by
  induction a with
  | zero => intro u v hc _; simpa using hc 0
  | succ a ih =>
    intro u v hc hw
    have next : ∀ p, i - a < p → p ≤ i + a → evol x (u + 1) p = evol x (v + 1) p := by
      intro p h1 h2
      show rule (evol x u (p - 1)) (evol x u p) (evol x u (p + 1)) =
        rule (evol x v (p - 1)) (evol x v p) (evol x v (p + 1))
      rw [hw (p - 1) (by omega) (by omega), hw p (by omega) (by omega),
        hw (p + 1) (by omega) (by omega)]
    have h := ih (u := u + 1) (v := v + 1)
      (fun r => by simpa [Nat.add_assoc, Nat.add_comm 1 r] using hc (r + 1)) next
    rw [show i - ((a + 1 : Nat) : Int) = i - (a : Int) - 1 by omega, evol_left, evol_left x v, h,
      hw (i - a) (by omega) (by omega), hw (i - a + 1) (by omega) (by omega)]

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
  obtain ⟨j, k, hjk, -, he⟩ := pigeonhole (2 * n)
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

/-- **No unbalanced relation.** If column `i` is eventually periodic, the cell at `i + s + 1` is
never decided, from some tick on, by the cells `i - s, …, i + s` and the tick modulo `q`. -/
theorem no_unbalanced (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (s : Nat) :
    ¬ ∃ T q : Nat, 0 < q ∧ ∀ u v, T ≤ u → T ≤ v → u % q = v % q →
      (∀ p, i - s ≤ p → p ≤ i + s → evol x u p = evol x v p) →
      evol x u (i + s + 1) = evol x v (i + s + 1) := by
  rintro ⟨T, q, hq, hf⟩
  by_cases hs : s = 0
  · subst hs
    obtain ⟨S, P, hP, per⟩ := id hc
    refine not_adjacent hlo hzero i hc ⟨max S T, q * P, Nat.mul_pos hq hP, fun t ht => ?_⟩
    have c := periodic_mul (f := fun t => evol x t i) per q t (by omega)
    have := hf (t + q * P) t (by omega) (by omega) (Nat.add_mul_mod_self_left t q P) fun p h1 h2 => by
      obtain rfl : p = i := by omega
      exact c
    simpa using this
  · obtain ⟨u, v, hu, hv, m, e, d⟩ := crossing hlo hzero i hc s (by omega) T q hq
    refine d ?_
    show rule (evol x u (i + s - 1)) (evol x u (i + s)) (evol x u (i + s + 1)) =
      rule (evol x v (i + s - 1)) (evol x v (i + s)) (evol x v (i + s + 1))
    rw [e _ (by omega) (by omega), e _ (by omega) (by omega), hf u v hu hv m e]

/-- **No unbalanced XOR.** If column `i` is eventually periodic and `g` depends on the cells nearer
to `i` than `i + b` only, the XOR of `g` and the cell at `i + b` is not eventually periodic. -/
theorem xor_not_periodic (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (b : Nat)
    (hb : 1 ≤ b) (g : (Int → Bool) → Bool)
    (hg : ∀ u v : Int → Bool, (∀ p, i - b < p → p < i + b → u p = v p) → g u = g v) :
    ¬ EventuallyPeriodic fun t => xor (g (evol x t)) (evol x t (i + b)) := by
  rintro ⟨T, q, hq, h⟩
  refine no_unbalanced hlo hzero i hc (b - 1) ⟨T, q, hq, fun u v hu hv hm hw => ?_⟩
  have key : ∀ t, T ≤ t → xor (g (evol x t)) (evol x t (i + b)) =
      xor (g (evol x (T + (t - T) % q))) (evol x (T + (t - T) % q) (i + b)) := by
    intro t ht
    have := periodic_mul (f := fun t => xor (g (evol x t)) (evol x t (i + b))) h
      ((t - T) / q) (T + (t - T) % q) (by omega)
    rwa [show T + (t - T) % q + (t - T) / q * q = t by
      have := Nat.mod_add_div (t - T) q; rw [Nat.mul_comm] at this; omega] at this
  have hmod : (u - T) % q = (v - T) % q := by
    have a1 : ((u - T : Nat) : Int) % q = ((v - T : Nat) : Int) % q := by
      have a2 : (u : Int) % q = (v : Int) % q := by exact_mod_cast hm
      rw [Int.ofNat_sub hu, Int.ofNat_sub hv, Int.sub_emod, a2, ← Int.sub_emod]
    exact_mod_cast a1
  have e := (key u hu).trans ((congrArg (fun r => xor (g (evol x (T + r)))
    (evol x (T + r) (i + b))) hmod).trans (key v hv).symm)
  rw [hg _ _ fun p h1 h2 => hw p (by omega) (by omega)] at e
  rw [show i + ((b - 1 : Nat) : Int) + 1 = i + (b : Int) by omega]
  exact (by decide : ∀ a b c : Bool, xor a b = xor a c → b = c) _ _ _ e

/-- **An unbalanced pair.** If column `i` is eventually periodic and `p` is nearer to `i` than
`i + b` is, the XOR of the cells at `p` and `i + b` is not eventually periodic. -/
theorem pair_not_periodic (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (b : Nat)
    (p : Int) (h1 : i - b < p) (h2 : p < i + b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t p) (evol x t (i + b)) :=
  xor_not_periodic hlo hzero i hc b (by omega) (fun r => r p) fun _ _ h => h p h1 h2

end

/-- The center column of the single black cell: if it is eventually periodic, no pair `-a`, `b`
with `a < b` has an eventually periodic XOR. -/
theorem center_xor_not_periodic (hc : EventuallyPeriodic fun t => cell t 0) (a b : Nat)
    (hab : a < b) : ¬ EventuallyPeriodic fun t => xor (cell t (-(a : Int))) (cell t b) := by
  have h := pair_not_periodic (x := seed) (lo := 0) (by decide)
    (fun p hp => by simp [seed]; omega) 0 (by simpa only [evol_seed] using hc) b (-(a : Int))
    (by omega) (by omega)
  simpa only [evol_seed, Int.zero_add] using h

end Rule30UnbalancedMirror
end Ruliology.CellularAutomata
