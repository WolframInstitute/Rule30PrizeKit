module

public import Ruliology.CellularAutomata.Rule30FiniteConfigs

/-!
# A repeating column allows no unbalanced relation

Let column `i` of a configuration with a leftmost black cell be eventually periodic, and let
`s ≥ 1`. Then the cell at `i + s + 1` is not, from some tick on, a function of the cells
`i - s, …, i + s` and of the tick modulo some `q` (`no_unbalanced`). In particular the XOR of the
cells at `i + b` and at `p` is not eventually periodic if `p` is nearer to `i` than `i + b` is
(`xor_not_periodic`).

**Proof.** Beside a repeating column the cell at `i - s` is decided by the cells `i - s + 1, …, i + s`
and the phase (`peel`). If the cell at `i + s + 1` were decided too, the strip `i - s + 1, …, i + s`
would run on its own with a periodic clock. It would become periodic, with two neighboring columns
inside, against Jen's theorem.

The argument uses left permutivity and the leftmost black cell only, so it does not separate Rule 30
from rules such as Rule 90 whose center repeats. In `Rule30Orbit.Endpoint.split` the repeating column
is the right end of the strip and the undecided cell the left end; here the repeating column is in
the middle. `Rule30BondAndMaskAperiodicity.non_nested_f2_mask_jen` treats two XOR masks of which
neither spans the other; here the mask spans the repeating column.

Written with Claude.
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

/-- **No unbalanced relation.** If column `i` is eventually periodic, the cell at `i + s + 1` is
never decided, from some tick on, by the cells `i - s, …, i + s` and the tick modulo `q`. -/
theorem no_unbalanced (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (s : Nat)
    (hs : 1 ≤ s) : ¬ ∃ T q : Nat, 0 < q ∧ ∀ u v, T ≤ u → T ≤ v → u % q = v % q →
      (∀ p, i - s ≤ p → p ≤ i + s → evol x u p = evol x v p) →
      evol x u (i + s + 1) = evol x v (i + s + 1) := by
  rintro ⟨T, q, hq, hf⟩
  obtain ⟨S, P, hP, hper⟩ := hc
  let N := max S T
  have hPq : 0 < P * q := Nat.mul_pos hP hq
  obtain ⟨m, n, hmn, -, he⟩ := pigeonhole (2 * s)
    (fun m => (List.range (2 * s)).map fun r : Nat => evol x (N + m * (P * q)) (i - s + 1 + r))
    (fun m => by simp)
  have hmul : m * (P * q) + (n - m) * (P * q) = n * (P * q) := by
    rw [← Nat.add_mul]; congr 1; omega
  let u := N + m * (P * q)
  let L := (n - m) * (P * q)
  have hL : 0 < L := Nat.mul_pos (by omega) hPq
  have huL : N + n * (P * q) = u + L := by simp only [u, L]; omega
  have hSu : S ≤ u := Nat.le_trans (Nat.le_max_left S T) (Nat.le_add_right _ _)
  have hTu : T ≤ u := Nat.le_trans (Nat.le_max_right S T) (Nat.le_add_right _ _)
  have center : ∀ t, S ≤ t → evol x (t + L) i = evol x t i := by
    intro t ht
    have := periodic_mul (f := fun t => evol x t i) hper ((n - m) * q) t ht
    rwa [show (n - m) * q * P = L by simp only [L]; rw [Nat.mul_assoc, Nat.mul_comm q P]] at this
  have phase : ∀ t, (t + L) % q = t % q := by
    intro t
    rw [show L = (n - m) * P * q by simp only [L]; rw [Nat.mul_assoc], Nat.add_mul_mod_self_right]
  have start : ∀ p, i - s < p → p ≤ i + s → evol x (u + L) p = evol x u p := by
    intro p h1 h2
    have := congrArg (fun l => l.getD (p - (i - s + 1)).toNat false) he
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show (p - (i - s + 1)).toNat < 2 * s by omega),
      Option.map_some, Option.getD_some] at this
    rw [show i - (s : Int) + 1 + (((p - (i - s + 1)).toNat : Nat) : Int) = p by omega, huL] at this
    exact this.symm
  have all : ∀ r, ∀ p, i - s < p → p ≤ i + s → evol x (u + r + L) p = evol x (u + r) p := by
    intro r
    induction r with
    | zero => exact start
    | succ r ih =>
      have west : evol x (u + r + L) (i - s) = evol x (u + r) (i - s) :=
        peel s (fun k => by
          rw [show u + r + L + k = u + r + k + L by omega]; exact center _ (by omega)) ih
      have closed : ∀ p, i - s ≤ p → p ≤ i + s → evol x (u + r + L) p = evol x (u + r) p := by
        intro p h1 h2
        by_cases e : p = i - s
        · rw [e]; exact west
        · exact ih p (by omega) h2
      have east := hf (u + r + L) (u + r) (by omega) (by omega) (phase _) closed
      have wide : ∀ p, i - s ≤ p → p ≤ i + s + 1 → evol x (u + r + L) p = evol x (u + r) p := by
        intro p h1 h2
        by_cases e : p = i + s + 1
        · rw [e]; exact east
        · exact closed p h1 (by omega)
      intro p h1 h2
      rw [show u + (r + 1) + L = u + r + L + 1 by omega, show u + (r + 1) = u + r + 1 by omega]
      show rule (evol x (u + r + L) (p - 1)) (evol x (u + r + L) p) (evol x (u + r + L) (p + 1)) =
        rule (evol x (u + r) (p - 1)) (evol x (u + r) p) (evol x (u + r) (p + 1))
      rw [wide (p - 1) (by omega) (by omega), wide p (by omega) (by omega),
        wide (p + 1) (by omega) (by omega)]
  refine not_adjacent hlo hzero i ⟨S, P, hP, hper⟩ ⟨u, L, hL, fun t ht => ?_⟩
  have := all (t - u) (i + 1) (by omega) (by omega)
  rwa [show u + (t - u) = t by omega] at this

/-- **An unbalanced pair.** If column `i` is eventually periodic and `p` is nearer to `i` than
`i + b` is, the XOR of the cells at `p` and `i + b` is not eventually periodic. -/
theorem xor_not_periodic (i : Int) (hc : EventuallyPeriodic fun t => evol x t i) (b : Nat) (p : Int)
    (h1 : i - b < p) (h2 : p < i + b) :
    ¬ EventuallyPeriodic fun t => xor (evol x t p) (evol x t (i + b)) := by
  intro hx
  by_cases hb : b = 1
  · subst hb
    have hp : p = i := by omega
    subst hp
    obtain ⟨S, Q, hQ, a, c⟩ := common_period hc hx
    refine not_adjacent hlo hzero p hc ⟨S, Q, hQ, fun t ht => ?_⟩
    have e1 := a t ht
    have e2 := c t ht
    simp only [Int.natCast_one] at e1 e2 ⊢
    rw [e1] at e2
    exact (by decide : ∀ a b c : Bool, xor a b = xor a c → b = c) _ _ _ e2
  · obtain ⟨T, q, hq, h⟩ := hx
    refine no_unbalanced hlo hzero i hc (b - 1) (by omega) ⟨T, q, hq, fun u v hu hv hm hw => ?_⟩
    have key : ∀ t, T ≤ t → xor (evol x t p) (evol x t (i + b)) =
        xor (evol x (T + (t - T) % q) p) (evol x (T + (t - T) % q) (i + b)) := by
      intro t ht
      have := periodic_mul (f := fun t => xor (evol x t p) (evol x t (i + b))) h
        ((t - T) / q) (T + (t - T) % q) (by omega)
      rwa [show T + (t - T) % q + (t - T) / q * q = t by
        have := Nat.mod_add_div (t - T) q; rw [Nat.mul_comm] at this; omega] at this
    have hmod : (u - T) % q = (v - T) % q := by
      have a1 : ((u - T : Nat) : Int) % q = ((v - T : Nat) : Int) % q := by
        have a2 : (u : Int) % q = (v : Int) % q := by exact_mod_cast hm
        rw [Int.ofNat_sub hu, Int.ofNat_sub hv, Int.sub_emod, a2, ← Int.sub_emod]
      exact_mod_cast a1
    have e := (key u hu).trans ((congrArg (fun r => xor (evol x (T + r) p)
      (evol x (T + r) (i + b))) hmod).trans (key v hv).symm)
    rw [hw p (by omega) (by omega)] at e
    rw [show i + ((b - 1 : Nat) : Int) + 1 = i + (b : Int) by omega]
    exact (by decide : ∀ a b c : Bool, xor a b = xor a c → b = c) _ _ _ e

end

/-- The center column of the single black cell: if it is eventually periodic, no pair `-a`, `b`
with `a < b` has an eventually periodic XOR. -/
theorem center_xor_not_periodic (hc : EventuallyPeriodic fun t => cell t 0) (a b : Nat)
    (hab : a < b) : ¬ EventuallyPeriodic fun t => xor (cell t (-(a : Int))) (cell t b) := by
  have h := xor_not_periodic (x := seed) (lo := 0) (by decide)
    (fun p hp => by simp [seed]; omega) 0 (by simpa only [evol_seed] using hc) b (-(a : Int))
    (by omega) (by omega)
  simpa only [evol_seed, Int.zero_add] using h

end Rule30UnbalancedMirror
end Ruliology.CellularAutomata
