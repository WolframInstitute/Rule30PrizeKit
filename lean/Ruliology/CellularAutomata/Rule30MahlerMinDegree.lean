module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30WhiteDegree
public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
# Mahler degree rigidity, doubling-depth stagnation, and window-algebra degree barrier

Structural results on the Mahler/Newton degree of periodic Boolean indicators and doubling-depth
stagnation on Rule 30's right-edge rows (`Rule30WhiteDegree.row`), built directly on
`Rule30MahlerDegreeDynamics` (`HasDegree`, `Period`, `AntiPeriod`, `difference`),
`Rule30MahlerLucasEastAlgebra` (`binom2`, `xorSum`), `Rule30DrivenRightCode` (`delta`, `Ui_top`),
and `Rule30WhiteDegree` (`row`):

1. Mahler transform and `HasDegree` / `Period` bridges (`mahlerCoeff_invol`, `hasDegree_iff_mahler`,
   `period_pow2_iff_mahler_lt`): defines the `GF(2)` Mahler coefficients `mahlerCoeff f n` via
   `binom2` and `xorSum`, proves the Möbius involution `mahlerCoeff (mahlerCoeff f) n = f n`,
   identifies `mahlerCoeff f n = difference n f 0`, and characterizes `HasDegree f d` and
   `Period (2 ^ e) f` directly in terms of `mahlerCoeff`.
2. Exact bit-by-bit `minDeg` recursion (`minDeg_exists_and_optimal`, `minDeg_le_sub_card`,
   `minDeg_shift_upper_half`, `minDeg_quarter_coset_le`): computes the exact minimum Mahler degree
   `minDeg e A` over all nonzero `2 ^ e`-periodic Boolean functions supported in `A ⊆ [0, 2 ^ e)`,
   achieving `HasDegree f (minDeg e A)` and proving optimality, the cardinality bound
   `minDeg e A ≤ 2 ^ e - |A|`, upper-half shift reduction, and the 4-point quarter-coset bound
   `minDeg e A ≤ 5 * 2 ^ (e - 3) - 1` (`e ≥ 3`).
3. Doubling-depth stagnation (`doubling_depth_stagnation`, `row_doubling_depth_stagnation`,
   `doubling_start_exact_deg`): at any doubling depth where `R (2L + j)` (`j < W`) have
   `Period (2 ^ e)` and `R (2L + W)` has `AntiPeriod (2 ^ e)`, proves exact cycle zero-count
   preservation, per-residue count invariance modulo every `M ∣ 2 ^ e`, existence of a
   `Period (2 ^ e)` witness, and degree-`< 2 ^ e` stagnation, instantiated directly on
   `Rule30WhiteDegree.row`.
4. Window-algebra bipartite degree barrier (`window_algebra_bipartite_barrier`): a window
   observable `F ∘ win` satisfies `Period (2 ^ m)` (equivalently Mahler degree `< 2 ^ m`) if and
   only if `F` is constant on connected components of the residue-word bipartite incidence graph,
   so a nonzero `F ∘ win` with `F 0 = false` and `Period (2 ^ m)` exists if and only if some
   residue `r < 2 ^ m` disconnects from `0`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MahlerMinDegree

open Rule30DrivenRightCode (delta Ui_top)
open Rule30MahlerDegreeDynamics (Period AntiPeriod difference HasDegree)
open Rule30MahlerLucasEastAlgebra (binom2 xorSum pascal degree_outside diagonal_unit)
open Rule30WhiteDegree (row)

/-! ## Section 0: Core `xorSum`, `countBelow`, `existsBelow`, and `binom2` Helpers -/

private theorem xorSum_congr {n : Nat} {g h : Nat → Bool}
    (heq : ∀ i, i < n → g i = h i) : xorSum g n = xorSum h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorSum]
    rw [ih (fun i hi => heq i (by omega)), heq n (by omega)]

private theorem xorSum_xor (n : Nat) (g h : Nat → Bool) :
    xorSum (fun i => xor (g i) (h i)) n = xor (xorSum g n) (xorSum h n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [xorSum, ih]
    cases xorSum g n <;> cases xorSum h n <;> cases g n <;> cases h n <;> rfl

private theorem xorSum_add (a b : Nat) (g : Nat → Bool) :
    xorSum g (a + b) = xor (xorSum g a) (xorSum (fun i => g (a + i)) b) := by
  induction b with
  | zero => simp [xorSum]
  | succ b ih =>
    rw [Nat.add_succ, xorSum, xorSum, ih]
    cases xorSum g a <;> cases xorSum (fun i => g (a + i)) b <;> cases g (a + b) <;> rfl

private theorem xorSum_eq_of_zero_above {m n : Nat} (hmn : m ≤ n) (g : Nat → Bool)
    (hz : ∀ i, m ≤ i → i < n → g i = false) :
    xorSum g n = xorSum g m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; rfl
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst heq; rfl
    · have hle : m ≤ n := by omega
      rw [xorSum, ih hle (fun i hi1 hi2 => hz i hi1 (by omega)), hz n hle (by omega)]
      simp

def countBelow : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => countBelow n p + if p n then 1 else 0

private theorem countBelow_add (a b : Nat) (p : Nat → Bool) :
    countBelow (a + b) p = countBelow a p + countBelow b (fun i => p (a + i)) := by
  induction b with
  | zero => simp [countBelow]
  | succ b ih =>
    rw [Nat.add_succ, countBelow, countBelow, ih]
    omega

private theorem countBelow_le (n : Nat) (p : Nat → Bool) : countBelow n p ≤ n := by
  induction n with
  | zero => simp [countBelow]
  | succ n ih =>
    rw [countBelow]
    cases p n <;> simp <;> omega

private theorem countBelow_congr {n : Nat} {p q : Nat → Bool}
    (h : ∀ i, i < n → p i = q i) : countBelow n p = countBelow n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [countBelow, countBelow, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem countBelow_and_add_or (n : Nat) (p q : Nat → Bool) :
    countBelow n (fun i => p i && q i) + countBelow n (fun i => p i || q i) =
    countBelow n p + countBelow n q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countBelow]
    by_cases hp : p n = true <;> by_cases hq : q n = true <;> simp [hp, hq] <;> omega

def existsBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => existsBelow n p || p n

private theorem existsBelow_true_iff (n : Nat) (p : Nat → Bool) :
    existsBelow n p = true ↔ ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [existsBelow]
  | succ n ih =>
    simp only [existsBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, hp⟩ | hn)
      · exact ⟨i, by omega, hp⟩
      · exact ⟨n, by omega, hn⟩
    · rintro ⟨i, hi, hp⟩
      by_cases h : i = n
      · right; subst h; exact hp
      · left; exact ⟨i, by omega, hp⟩

private theorem existsBelow_false_iff (n : Nat) (p : Nat → Bool) :
    existsBelow n p = false ↔ ∀ i, i < n → p i = false := by
  induction n with
  | zero => simp [existsBelow]
  | succ n ih =>
    simp only [existsBelow, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : i = n
      · subst h; exact h2
      · exact h1 i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

private theorem div_mod_decomp (t P : Nat) : t = t % P + (t / P) * P := by
  have h := Nat.div_add_mod t P
  rw [Nat.mul_comm] at h
  omega

private theorem testBit_add_pow2_lt {e i x : Nat} (hi : i < e) :
    (2 ^ e + x).testBit i = x.testBit i := by
  have hdvd : 2 ^ (i + 1) ∣ 2 ^ e := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have hpow : 2 ^ (i + 1) = 2 ^ i * 2 := by rw [Nat.pow_succ]
  have h2 : 2 ^ e = 2 ^ i * (2 * q) := by rw [hq, hpow, Nat.mul_assoc]
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
  rw [h2, Nat.mul_add_div hpos]
  rw [Nat.and_comm, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod, Nat.mul_add_mod]

private theorem land_add_pow2_lt {e k b : Nat} (hk : k < 2 ^ e) :
    (2 ^ e + b) &&& k = b &&& k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < e
  · rw [testBit_add_pow2_lt hi]
  · have hlt : k < 2 ^ i := Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]; simp

private theorem land_add_pow2_ge {e k b : Nat} (hk : k < 2 ^ e) (hb : b < 2 ^ e) :
    (2 ^ e + b) &&& (2 ^ e + k) = 2 ^ e + (b &&& k) := by
  have hkb : (b &&& k) < 2 ^ e := Nat.lt_of_le_of_lt Nat.and_le_right hk
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have htb_add : ∀ x, x < 2 ^ e →
      (2 ^ e + x).testBit i = if i = e then true else x.testBit i := by
    intro x hx
    by_cases hi : i < e
    · have hne : i ≠ e := by omega
      simp only [hne, ↓reduceIte]
      exact testBit_add_pow2_lt hi
    · by_cases heq : i = e
      · subst heq
        simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
        have hdiv : (2 ^ i + x) / 2 ^ i = 1 := by
          rw [show 2 ^ i + x = 2 ^ i * 1 + x by omega, Nat.mul_add_div hpos, Nat.div_eq_of_lt hx]
        rw [hdiv]; rfl
      · have hgt : e < i := by omega
        simp only [heq, ↓reduceIte]
        have h1 : 2 ^ (e + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 2 ^ (e + 1) = 2 ^ e * 2 := by rw [Nat.pow_succ]
        have hlt1 : 2 ^ e + x < 2 ^ i := by omega
        have hlt2 : x < 2 ^ i := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]
  rw [htb_add b hb, htb_add k hk, htb_add (b &&& k) hkb]
  by_cases hie : i = e
  · simp [hie]
  · simp [hie, Nat.testBit_and]

/-! ## Section 1: Mahler Transform, `HasDegree` Bridge, and Exact `minDeg` Recursion -/

/-- The `n`-th `GF(2)` Mahler coefficient of `f : Nat → Bool`, defined directly via
`Rule30MahlerLucasEastAlgebra.binom2` and `xorSum`. -/
def mahlerCoeff (f : Nat → Bool) (n : Nat) : Bool :=
  xorSum (fun k => binom2 n k && f k) (n + 1)

theorem mahlerCoeff_congr {f g : Nat → Bool} {n : Nat}
    (h : ∀ k, k ≤ n → f k = g k) : mahlerCoeff f n = mahlerCoeff g n := by
  unfold mahlerCoeff
  apply xorSum_congr
  intro i hi
  rw [h i (by omega)]

theorem mahlerCoeff_xor (f g : Nat → Bool) (n : Nat) :
    mahlerCoeff (fun t => xor (f t) (g t)) n = xor (mahlerCoeff f n) (mahlerCoeff g n) := by
  unfold mahlerCoeff
  rw [← xorSum_xor]
  apply xorSum_congr
  intro i _
  cases binom2 n i <;> simp

theorem mahlerCoeff_add_pow2 (f : Nat → Bool) {e b : Nat} (hb : b < 2 ^ e) :
    mahlerCoeff f (2 ^ e + b) =
      xor (mahlerCoeff f b) (mahlerCoeff (fun t => f (2 ^ e + t)) b) := by
  unfold mahlerCoeff
  have h1 : 2 ^ e + b + 1 = 2 ^ e + (b + 1) := by omega
  rw [h1, xorSum_add]
  have hleft :
      xorSum (fun k => binom2 (2 ^ e + b) k && f k) (2 ^ e) =
      xorSum (fun k => binom2 b k && f k) (b + 1) := by
    rw [xorSum_eq_of_zero_above (m := b + 1) (by omega)]
    · apply xorSum_congr
      intro k hk
      have hsm : binom2 (2 ^ e + b) k = binom2 b k := by
        unfold binom2
        rw [land_add_pow2_lt (by omega)]
      rw [hsm]
    · intro k hkm hkn
      have hsm : binom2 (2 ^ e + b) k = binom2 b k := by
        unfold binom2
        rw [land_add_pow2_lt hkn]
      rw [hsm, degree_outside (by omega)]
      rfl
  have hright :
      xorSum (fun i => binom2 (2 ^ e + b) (2 ^ e + i) && f (2 ^ e + i)) (b + 1) =
      xorSum (fun i => binom2 b i && f (2 ^ e + i)) (b + 1) := by
    apply xorSum_congr
    intro i hi
    have hsm : binom2 (2 ^ e + b) (2 ^ e + i) = binom2 b i := by
      unfold binom2
      rw [land_add_pow2_ge (by omega) hb]
      by_cases h : (b &&& i) = i
      · simp [h]
      · simp [h]
    rw [hsm]
  rw [hleft, hright]

private theorem mahlerCoeff_invol_lt (e : Nat) :
    ∀ (f : Nat → Bool) (n : Nat), n < 2 ^ e → mahlerCoeff (mahlerCoeff f) n = f n := by
  induction e with
  | zero =>
    intro f n hn
    have h0 : n = 0 := by omega
    subst h0
    simp [mahlerCoeff, xorSum, binom2]
  | succ e ih =>
    intro f n hn
    by_cases hlt : n < 2 ^ e
    · exact ih f n hlt
    · have hb : n - 2 ^ e < 2 ^ e := by rw [Nat.pow_succ] at hn; omega
      have hne : n = 2 ^ e + (n - 2 ^ e) := by omega
      rw [hne, mahlerCoeff_add_pow2 (mahlerCoeff f) hb]
      rw [ih f (n - 2 ^ e) hb]
      have hcongr :
          mahlerCoeff (fun t => mahlerCoeff f (2 ^ e + t)) (n - 2 ^ e) =
          mahlerCoeff (mahlerCoeff (fun u => xor (f u) (f (2 ^ e + u)))) (n - 2 ^ e) := by
        apply mahlerCoeff_congr
        intro k hk
        rw [mahlerCoeff_add_pow2 f (by omega), mahlerCoeff_xor]
      rw [hcongr, ih (fun u => xor (f u) (f (2 ^ e + u))) (n - 2 ^ e) hb]
      cases f (n - 2 ^ e) <;> cases f (2 ^ e + (n - 2 ^ e)) <;> rfl

/-- Full Möbius / Mahler involution over `GF(2)`: `mahlerCoeff (mahlerCoeff f) n = f n`. -/
theorem mahlerCoeff_invol (f : Nat → Bool) (n : Nat) :
    mahlerCoeff (mahlerCoeff f) n = f n :=
  mahlerCoeff_invol_lt (n + 1) f n (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_self (a := 2) (by omega)))

private theorem xorSum_shift_pascal (m : Nat) (g : Nat → Bool) :
    xor (xorSum (fun k => binom2 m k && g k) (m + 1))
        (xorSum (fun k => binom2 m k && g (k + 1)) (m + 1)) =
    xorSum (fun k => binom2 (m + 1) k && g k) (m + 2) := by
  have h1 : xorSum (fun k => binom2 m k && g k) (m + 1) =
            xorSum (fun k => binom2 m k && g k) (m + 2) := by
    symm; rw [xorSum, degree_outside (by omega)]; simp
  have h2 : xorSum (fun k => binom2 m k && g (k + 1)) (m + 1) =
            xorSum (fun k => (if k = 0 then false else binom2 m (k - 1)) && g k) (m + 2) := by
    have hsplit : ∀ r, xorSum (fun k => (if k = 0 then false else binom2 m (k - 1)) && g k) (r + 1) =
        xorSum (fun k => binom2 m k && g (k + 1)) r := by
      intro r
      induction r with
      | zero => simp [xorSum]
      | succ r ihr =>
        rw [xorSum, ihr, xorSum]
        simp
    exact (hsplit (m + 1)).symm
  rw [h1, h2, ← xorSum_xor]
  apply xorSum_congr
  intro k hk
  cases k with
  | zero => simp [binom2]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, pascal]
    cases binom2 m (k + 1) <;> cases binom2 m k <;> cases g (k + 1) <;> rfl

/-- Exact bridge between `Rule30MahlerDegreeDynamics.difference` and `binom2`/`xorSum`. -/
theorem difference_eq_xorSum (n : Nat) (f : Nat → Bool) (t : Nat) :
    difference n f t = xorSum (fun k => binom2 n k && f (t + k)) (n + 1) := by
  induction n generalizing t with
  | zero => simp [difference, xorSum, binom2]
  | succ n ih =>
    simp only [difference, ih (t + 1), ih t]
    rw [Bool.xor_comm]
    have hshift : xorSum (fun k => binom2 n k && f (t + 1 + k)) (n + 1) =
        xorSum (fun k => binom2 n k && f (t + (k + 1))) (n + 1) :=
      xorSum_congr (fun k _ => by congr 2; omega)
    rw [hshift]
    exact xorSum_shift_pascal n (fun k => f (t + k))

/-- The `n`-th Mahler coefficient equals the `n`-th forward difference at time `0`. -/
theorem mahlerCoeff_eq_difference (f : Nat → Bool) (n : Nat) :
    mahlerCoeff f n = difference n f 0 := by
  rw [difference_eq_xorSum]
  unfold mahlerCoeff
  exact xorSum_congr (fun k _ => by simp)

private theorem difference_shift_expansion (t : Nat) (f : Nat → Bool) (n : Nat) :
    difference n f t = xorSum (fun k => binom2 t k && difference (n + k) f 0) (t + 1) := by
  induction t generalizing n with
  | zero => simp [xorSum, binom2]
  | succ t ih =>
    have hstep : difference n f (t + 1) = xor (difference n f t) (difference (n + 1) f t) := by
      have hd : difference (n + 1) f t = xor (difference n f (t + 1)) (difference n f t) := rfl
      rw [hd]
      cases difference n f (t + 1) <;> cases difference n f t <;> rfl
    rw [hstep, ih n, ih (n + 1)]
    have hshift : xorSum (fun k => binom2 t k && difference (n + 1 + k) f 0) (t + 1) =
        xorSum (fun k => binom2 t k && difference (n + (k + 1)) f 0) (t + 1) :=
      xorSum_congr (fun k _ => by congr 2; omega)
    rw [hshift]
    exact xorSum_shift_pascal t (fun k => difference (n + k) f 0)

/-- A function `f` has exact Mahler degree `d` (`Rule30MahlerDegreeDynamics.HasDegree f d`) if and
only if `mahlerCoeff f d = true` and `mahlerCoeff f n = false` for every `n > d`. -/
theorem hasDegree_iff_mahler (f : Nat → Bool) (d : Nat) :
    HasDegree f d ↔ mahlerCoeff f d = true ∧ ∀ n, d < n → mahlerCoeff f n = false := by
  constructor
  · intro hdeg
    refine ⟨by rw [mahlerCoeff_eq_difference]; exact hdeg 0, ?_⟩
    have hzero : ∀ m t, difference (d + 1 + m) f t = false := by
      intro m
      induction m with
      | zero =>
        intro t
        simp only [difference, hdeg (t + 1), hdeg t]; rfl
      | succ m ihm =>
        intro t
        change xor (difference (d + 1 + m) f (t + 1)) (difference (d + 1 + m) f t) = false
        rw [ihm (t + 1), ihm t]; rfl
    intro n hn
    rw [mahlerCoeff_eq_difference, show n = d + 1 + (n - (d + 1)) by omega]
    exact hzero (n - (d + 1)) 0
  · rintro ⟨hd, hhi⟩ t
    rw [difference_shift_expansion t f d]
    rw [xorSum_eq_of_zero_above (m := 1) (by omega)]
    · simp only [xorSum, Nat.add_zero, binom2, Nat.and_zero, decide_true, Bool.true_and, Bool.false_xor]
      rw [← mahlerCoeff_eq_difference]; exact hd
    · intro k hk1 _
      rw [← mahlerCoeff_eq_difference, hhi (d + k) (by omega), Bool.and_false]

private theorem period_mul {P : Nat} {f : Nat → Bool} (hp : Period P f) (k : Nat) :
    Period (k * P) f := by
  induction k with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    have h : t + (k + 1) * P = (t + k * P) + P := by rw [Nat.succ_mul]; omega
    rw [h, hp, ih]

private theorem period_pow2_of_le {e m : Nat} (hem : e ≤ m) {f : Nat → Bool}
    (hp : Period (2 ^ e) f) : Period (2 ^ m) f := by
  have hm : 2 ^ m = 2 ^ (m - e) * 2 ^ e := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hm]
  exact period_mul hp _

private theorem exists_pow2_split {n : Nat} (hn : 0 < n) :
    ∃ m b, b < 2 ^ m ∧ n = 2 ^ m + b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; exact ⟨0, 0, by omega, by omega⟩
    · have hhalf : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨m, b, hb, hsplit⟩ := ih (n / 2) hlt hhalf
      refine ⟨m + 1, 2 * b + n % 2, ?_, ?_⟩
      · rw [Nat.pow_succ]; omega
      · rw [Nat.pow_succ]; omega

/-- A function `f` has dyadic period `2 ^ e` (`Rule30MahlerDegreeDynamics.Period (2 ^ e) f`) if and
only if every Mahler coefficient `mahlerCoeff f n` vanishes for `n ≥ 2 ^ e`. -/
theorem period_pow2_iff_mahler_lt (e : Nat) (f : Nat → Bool) :
    Period (2 ^ e) f ↔ ∀ n, 2 ^ e ≤ n → mahlerCoeff f n = false := by
  constructor
  · intro hp n hn
    have hpos : 0 < n := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hn
    obtain ⟨m, b, hb, hsplit⟩ := exists_pow2_split hpos
    have hem : e ≤ m := by
      by_cases hlt : m < e
      · have h1 : 2 ^ m + b < 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
        have h2 : 2 ^ (m + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · omega
    rw [hsplit, mahlerCoeff_add_pow2 f hb]
    have hpm : Period (2 ^ m) f := period_pow2_of_le hem hp
    have hcongr : mahlerCoeff (fun t => f (2 ^ m + t)) b = mahlerCoeff f b := by
      apply mahlerCoeff_congr
      intro k _
      have hcomm : 2 ^ m + k = k + 2 ^ m := by omega
      rw [hcomm, hpm k]
    rw [hcongr]
    cases mahlerCoeff f b <;> rfl
  · intro hd t
    rw [← mahlerCoeff_invol f (t + 2 ^ e), ← mahlerCoeff_invol f t]
    change xorSum (fun k => binom2 (t + 2 ^ e) k && mahlerCoeff f k) (t + 2 ^ e + 1) =
           xorSum (fun k => binom2 t k && mahlerCoeff f k) (t + 1)
    have h1 : ∀ x, xorSum (fun k => binom2 x k && mahlerCoeff f k) (x + 1) =
        xorSum (fun k => binom2 x k && mahlerCoeff f k) (2 ^ e) := by
      intro x
      by_cases hx : x + 1 ≤ 2 ^ e
      · symm
        apply xorSum_eq_of_zero_above hx
        intro k hk1 _
        rw [degree_outside (by omega)]; rfl
      · apply xorSum_eq_of_zero_above (by omega)
        intro k hk1 _
        rw [hd k hk1, Bool.and_false]
    rw [h1 (t + 2 ^ e), h1 t]
    apply xorSum_congr
    intro k hk
    have hsm : binom2 (t + 2 ^ e) k = binom2 t k := by
      unfold binom2
      have hand : (t + 2 ^ e) &&& k = t &&& k := by
        rw [Nat.add_comm]
        exact land_add_pow2_lt hk
      rw [hand]
    rw [hsm]

/-- Exact bit-by-bit minimum Mahler degree of a nonempty subset `A ⊆ [0, 2 ^ e)`. -/
def minDeg : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | e + 1, A =>
    let Q := 2 ^ e
    if existsBelow Q (fun u => A u && A (Q + u)) then
      minDeg e (fun u => A u && A (Q + u))
    else
      Q + minDeg e (fun u => A u || A (Q + u))

theorem minDeg_lt_pow2 (e : Nat) (A : Nat → Bool) : minDeg e A < 2 ^ e := by
  induction e generalizing A with
  | zero => simp [minDeg]
  | succ e ih =>
    simp only [minDeg]
    split
    · exact Nat.lt_of_lt_of_le (ih _) (Nat.pow_le_pow_right (by omega) (by omega))
    · have h := ih (fun u => A u || A (2 ^ e + u))
      rw [Nat.pow_succ]; omega

/-- Support constraint on `[0, 2 ^ e)` for a nonzero `2 ^ e`-periodic Boolean function `f`. -/
def supportedIn (e : Nat) (A : Nat → Bool) (f : Nat → Bool) : Prop :=
  Period (2 ^ e) f ∧ (∃ t, f t = true) ∧ ∀ t, t < 2 ^ e → A t = false → f t = false

private theorem isNonzero_of_period_iff {P : Nat} (hP : 0 < P) {f : Nat → Bool}
    (hp : Period P f) : (∃ t, f t = true) ↔ ∃ t, t < P ∧ f t = true := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t % P, Nat.mod_lt t hP, ?_⟩
    rw [div_mod_decomp t P, period_mul hp (t / P)] at ht
    exact ht
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

private theorem minDeg_exists_and_optimal_aux (e : Nat) :
    ∀ (A : Nat → Bool), (∃ u, u < 2 ^ e ∧ A u = true) →
      (∃ f, supportedIn e A f ∧ mahlerCoeff f (minDeg e A) = true ∧
        ∀ n, minDeg e A < n → mahlerCoeff f n = false) ∧
      (∀ f, supportedIn e A f → ¬ (∀ n, minDeg e A ≤ n → mahlerCoeff f n = false)) := by
  induction e with
  | zero =>
    intro A ⟨u, hu, hAu⟩
    have hu0 : u = 0 := by omega
    subst hu0
    constructor
    · refine ⟨fun _ => true, ⟨fun _ => rfl, ⟨0, rfl⟩, fun t ht hAt => ?_⟩, ?_, ?_⟩
      · have : t = 0 := by omega
        subst this; rw [hAu] at hAt; contradiction
      · simp [minDeg, mahlerCoeff, xorSum, binom2]
      · intro n hn
        exact (period_pow2_iff_mahler_lt 0 (fun _ => true)).1 (fun _ => rfl) n (by simp [minDeg] at hn; omega)
    · intro f ⟨hp, hnz, _⟩ hlt
      obtain ⟨t, ht, hft⟩ := (isNonzero_of_period_iff (by omega) hp).1 hnz
      have ht0 : t = 0 := by omega
      subst ht0
      have h0 : mahlerCoeff f 0 = false := hlt 0 (by simp [minDeg])
      simp [mahlerCoeff, xorSum, binom2] at h0
      rw [hft] at h0; contradiction
  | succ e ih =>
    intro A ⟨u0, hu0, hAu0⟩
    let Q := 2 ^ e
    let Ainter := fun u => A u && A (Q + u)
    let Aunion := fun u => A u || A (Q + u)
    by_cases hI : existsBelow Q Ainter = true
    · have hne : ∃ u, u < Q ∧ Ainter u = true := (existsBelow_true_iff Q Ainter).1 hI
      obtain ⟨⟨f, ⟨hfp, hfnz, hfsupp⟩, hfdeg, hflt⟩, hfopt⟩ := ih Ainter hne
      have hmd : minDeg (e + 1) A = minDeg e Ainter := by simp [minDeg, Q, Ainter, hI]
      rw [hmd]
      constructor
      · refine ⟨f, ⟨period_pow2_of_le (by omega) hfp, hfnz, ?_⟩, hfdeg, hflt⟩
        intro t ht hAt
        by_cases hlt : t < Q
        · apply hfsupp t hlt
          simp [Ainter, hAt]
        · have ht' : t - Q < Q := by rw [Nat.pow_succ] at ht; omega
          have hteq : t = (t - Q) + Q := by omega
          rw [hteq, hfp]
          apply hfsupp (t - Q) ht'
          have hcomm : Q + (t - Q) = t := by omega
          simp [Ainter, hcomm, hAt]
      · intro g ⟨hgp, hgnz, hgsupp⟩ hglt
        have hg_ltQ : ∀ n, Q ≤ n → mahlerCoeff g n = false := fun n hn =>
          hglt n (Nat.le_trans (Nat.le_of_lt (minDeg_lt_pow2 e Ainter)) hn)
        have hgpQ : Period Q g := (period_pow2_iff_mahler_lt e g).2 hg_ltQ
        apply hfopt g ⟨hgpQ, hgnz, ?_⟩ hglt
        intro t ht hAI
        dsimp only [Ainter] at hAI
        rw [Bool.and_eq_false_iff] at hAI
        rcases hAI with h0 | h1
        · exact hgsupp t (by rw [Nat.pow_succ]; omega) h0
        · have hteq : g t = g (Q + t) := by
            have hcomm : Q + t = t + Q := by omega
            rw [hcomm, hgpQ]
          rw [hteq]
          exact hgsupp (Q + t) (by rw [Nat.pow_succ]; omega) h1
    · have hIf : existsBelow Q Ainter = false := by
        cases h : existsBelow Q Ainter <;> simp_all
      have hdisj : ∀ u, u < Q → A u = false ∨ A (Q + u) = false := by
        intro u hu
        have h1 := (existsBelow_false_iff Q Ainter).1 hIf u hu
        dsimp only [Ainter] at h1
        rw [Bool.and_eq_false_iff] at h1
        exact h1
      have hneU : ∃ u, u < Q ∧ Aunion u = true := by
        by_cases hlt : u0 < Q
        · exact ⟨u0, hlt, by simp [Aunion, hAu0]⟩
        · refine ⟨u0 - Q, by rw [Nat.pow_succ] at hu0; omega, ?_⟩
          have hcomm : Q + (u0 - Q) = u0 := by omega
          simp [Aunion, hcomm, hAu0]
      obtain ⟨⟨h, ⟨hhp, hhnz, hhsupp⟩, hhdeg, hhlt⟩, hhopt⟩ := ih Aunion hneU
      have hmd : minDeg (e + 1) A = Q + minDeg e Aunion := by simp [minDeg, Q, Ainter, Aunion, hIf]
      rw [hmd]
      constructor
      · let f : Nat → Bool := fun t =>
          let r := t % (2 * Q)
          if r < Q then (if A r then h r else false)
          else (if A r then h (r - Q) else false)
        have hfp : Period (2 ^ (e + 1)) f := by
          intro t
          have h2Q : 2 ^ (e + 1) = 2 * Q := by rw [Nat.pow_succ, Nat.mul_comm]
          simp only [f, h2Q, Nat.add_mod_right]
        have hfxor : ∀ u, u < Q → xor (f u) (f (Q + u)) = h u := by
          intro u hu
          have hr1 : u % (2 * Q) = u := Nat.mod_eq_of_lt (by omega)
          have hr2 : (Q + u) % (2 * Q) = Q + u := Nat.mod_eq_of_lt (by omega)
          have hnotlt : ¬ (Q + u < Q) := by omega
          have hsub : Q + u - Q = u := by omega
          simp only [f, hr1, hr2, hu, hnotlt, hsub, ↓reduceIte]
          rcases hdisj u hu with h0 | h1
          · rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor]
            cases hA1 : A (Q + u) with
            | true => rfl
            | false =>
              symm; apply hhsupp u hu; simp [Aunion, h0, hA1]
          · rw [h1]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
            cases hA0 : A u with
            | true => rfl
            | false =>
              symm; apply hhsupp u hu; simp [Aunion, hA0, h1]
        have hfnz : ∃ t, f t = true := by
          obtain ⟨u, hu, hhu⟩ := (isNonzero_of_period_iff (Nat.pow_pos (by omega)) hhp).1 hhnz
          have hx := hfxor u hu
          rw [hhu] at hx
          cases hfu : f u with
          | true => exact ⟨u, hfu⟩
          | false =>
            rw [hfu, Bool.false_xor] at hx
            exact ⟨Q + u, hx⟩
        have hfsupp : ∀ t, t < 2 ^ (e + 1) → A t = false → f t = false := by
          intro t ht hAt
          have h2Q : 2 ^ (e + 1) = 2 * Q := by rw [Nat.pow_succ, Nat.mul_comm]
          have hr : t % (2 * Q) = t := Nat.mod_eq_of_lt (by omega)
          simp only [f, hr, hAt, Bool.false_eq_true, ↓reduceIte]
          split <;> rfl
        have hmc : ∀ b, b < Q → mahlerCoeff f (Q + b) = mahlerCoeff h b := by
          intro b hb
          rw [mahlerCoeff_add_pow2 f hb, ← mahlerCoeff_xor]
          exact mahlerCoeff_congr (fun k hk => hfxor k (by omega))
        refine ⟨f, ⟨hfp, hfnz, hfsupp⟩, ?_, ?_⟩
        · exact (hmc (minDeg e Aunion) (minDeg_lt_pow2 e Aunion)).trans hhdeg
        · intro n hn
          by_cases hlt2Q : n < 2 ^ (e + 1)
          · have hb : n - Q < Q := by rw [Nat.pow_succ] at hlt2Q; omega
            have hneq : n = Q + (n - Q) := by omega
            rw [hneq, hmc (n - Q) hb]
            exact hhlt (n - Q) (by omega)
          · exact (period_pow2_iff_mahler_lt (e + 1) f).1 hfp n (by omega)
      · intro g ⟨hgp, hgnz, hgsupp⟩ hglt
        let h : Nat → Bool := fun t => xor (g t) (g (t + Q))
        have hhp : Period Q h := by
          intro t
          simp only [h]
          have h2 : t + Q + Q = t + 2 ^ (e + 1) := by rw [Nat.pow_succ]; omega
          rw [h2, hgp t, Bool.xor_comm]
        have hhnz : ∃ t, h t = true := by
          obtain ⟨t, ht, hgt⟩ := (isNonzero_of_period_iff (Nat.pow_pos (by omega)) hgp).1 hgnz
          by_cases hltQ : t < Q
          · refine ⟨t, ?_⟩
            have hAt : A t = true := by
              cases hA : A t with
              | true => rfl
              | false => rw [hgsupp t ht hA] at hgt; contradiction
            have hA1 : A (Q + t) = false := by
              rcases hdisj t hltQ with h0 | h1
              · rw [hAt] at h0; contradiction
              · exact h1
            have hgt1 : g (t + Q) = false := by
              have hcomm : t + Q = Q + t := by omega
              rw [hcomm]
              exact hgsupp (Q + t) (by rw [Nat.pow_succ]; omega) hA1
            simp [h, hgt, hgt1]
          · refine ⟨t - Q, ?_⟩
            have hu : t - Q < Q := by rw [Nat.pow_succ] at ht; omega
            have hcomm : t - Q + Q = t := by omega
            have hcomm2 : Q + (t - Q) = t := by omega
            have hAt : A (Q + (t - Q)) = true := by
              cases hA : A (Q + (t - Q)) with
              | true => rfl
              | false => rw [hcomm2] at hA; rw [hgsupp t ht hA] at hgt; contradiction
            have hA0 : A (t - Q) = false := by
              rcases hdisj (t - Q) hu with h0 | h1
              · exact h0
              · rw [hAt] at h1; contradiction
            have hgt0 : g (t - Q) = false := hgsupp (t - Q) (by rw [Nat.pow_succ]; omega) hA0
            simp [h, hcomm, hgt, hgt0]
        have hhsupp : ∀ u, u < Q → Aunion u = false → h u = false := by
          intro u hu hAu
          simp only [Aunion, Bool.or_eq_false_iff] at hAu
          have h0 : g u = false := hgsupp u (by rw [Nat.pow_succ]; omega) hAu.1
          have h1 : g (u + Q) = false := by
            have hcomm : u + Q = Q + u := by omega
            rw [hcomm]; exact hgsupp (Q + u) (by rw [Nat.pow_succ]; omega) hAu.2
          simp [h, h0, h1]
        apply hhopt h ⟨hhp, hhnz, hhsupp⟩
        intro n hn
        by_cases hltQ : n < Q
        · have hmc : mahlerCoeff h n = mahlerCoeff g (Q + n) := by
            rw [mahlerCoeff_add_pow2 g hltQ, ← mahlerCoeff_xor]
            apply mahlerCoeff_congr
            intro k _
            have hcomm : k + Q = Q + k := by omega
            simp [h, Q, hcomm]
          rw [hmc]
          exact hglt (Q + n) (by omega)
        · exact (period_pow2_iff_mahler_lt e h).1 hhp n (by omega)

/-- For every nonempty subset `A ⊆ [0, 2 ^ e)`, there exists a `2 ^ e`-periodic function `f`
supported in `A` with exact degree `HasDegree f (minDeg e A)`, and every `f` supported in `A` with
`HasDegree f d` satisfies `minDeg e A ≤ d`. -/
theorem minDeg_exists_and_optimal (e : Nat) (A : Nat → Bool) (hne : ∃ u, u < 2 ^ e ∧ A u = true) :
    (∃ f, supportedIn e A f ∧ HasDegree f (minDeg e A)) ∧
    (∀ f d, supportedIn e A f → HasDegree f d → minDeg e A ≤ d) := by
  obtain ⟨⟨f, hsupp, htop, hhi⟩, hopt⟩ := minDeg_exists_and_optimal_aux e A hne
  refine ⟨⟨f, hsupp, (hasDegree_iff_mahler f (minDeg e A)).2 ⟨htop, hhi⟩⟩, ?_⟩
  intro g d hgsupp hgdeg
  have hgm := (hasDegree_iff_mahler g d).1 hgdeg
  by_cases hle : minDeg e A ≤ d
  · exact hle
  · exfalso
    apply hopt g hgsupp
    intro n hn
    exact hgm.2 n (by omega)

/-- For every nonempty `A ⊆ [0, 2 ^ e)`, `minDeg e A ≤ 2 ^ e - countBelow (2 ^ e) A`. -/
theorem minDeg_le_sub_card (e : Nat) :
    ∀ (A : Nat → Bool), (∃ u, u < 2 ^ e ∧ A u = true) →
      minDeg e A ≤ 2 ^ e - countBelow (2 ^ e) A := by
  induction e with
  | zero =>
    intro A _
    simp [minDeg]
  | succ e ih =>
    intro A ⟨u0, hu0, hAu0⟩
    let Ainter := fun u => A u && A (2 ^ e + u)
    let Aunion := fun u => A u || A (2 ^ e + u)
    have hsplit : countBelow (2 ^ (e + 1)) A =
        countBelow (2 ^ e) A + countBelow (2 ^ e) (fun u => A (2 ^ e + u)) := by
      have h2Q : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ]; omega
      rw [h2Q, countBelow_add]
    have hcomb : countBelow (2 ^ e) Ainter + countBelow (2 ^ e) Aunion =
        countBelow (2 ^ e) A + countBelow (2 ^ e) (fun u => A (2 ^ e + u)) :=
      countBelow_and_add_or (2 ^ e) A (fun u => A (2 ^ e + u))
    have hleU : countBelow (2 ^ e) Aunion ≤ 2 ^ e := countBelow_le (2 ^ e) Aunion
    have h2Q : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ]; omega
    by_cases hI : existsBelow (2 ^ e) Ainter = true
    · have hne : ∃ u, u < 2 ^ e ∧ Ainter u = true := (existsBelow_true_iff (2 ^ e) Ainter).1 hI
      have h1 := ih Ainter hne
      have hmd : minDeg (e + 1) A = minDeg e Ainter := by simp [minDeg, Ainter, hI]
      rw [hmd]
      omega
    · have hIf : existsBelow (2 ^ e) Ainter = false := by
        cases h : existsBelow (2 ^ e) Ainter <;> simp_all
      have hI0 : countBelow (2 ^ e) Ainter = 0 := by
        have hz := (existsBelow_false_iff (2 ^ e) Ainter).1 hIf
        rw [countBelow_congr (q := fun _ => false) hz]
        have hzero : ∀ k, countBelow k (fun _ => false) = 0 := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [countBelow, ihk]; rfl
        exact hzero (2 ^ e)
      have hneU : ∃ u, u < 2 ^ e ∧ Aunion u = true := by
        by_cases hlt : u0 < 2 ^ e
        · exact ⟨u0, hlt, by simp [Aunion, hAu0]⟩
        · refine ⟨u0 - 2 ^ e, by omega, ?_⟩
          have hcomm : 2 ^ e + (u0 - 2 ^ e) = u0 := by omega
          simp [Aunion, hcomm, hAu0]
      have h1 := ih Aunion hneU
      have hmd : minDeg (e + 1) A = 2 ^ e + minDeg e Aunion := by simp [minDeg, Ainter, Aunion, hIf]
      rw [hmd]
      omega

private theorem minDeg_congr (k : Nat) :
    ∀ (A B : Nat → Bool), (∀ u, u < 2 ^ k → A u = B u) → minDeg k A = minDeg k B := by
  induction k with
  | zero => intro A B _; rfl
  | succ k ihk =>
    intro A B hAB
    have hIeq : existsBelow (2 ^ k) (fun u => A u && A (2 ^ k + u)) =
                existsBelow (2 ^ k) (fun u => B u && B (2 ^ k + u)) := by
      by_cases h : existsBelow (2 ^ k) (fun u => A u && A (2 ^ k + u)) = true
      · rw [h]; symm; rw [existsBelow_true_iff]
        obtain ⟨u, hu, huA⟩ := (existsBelow_true_iff _ _).1 h
        refine ⟨u, hu, ?_⟩
        rw [← hAB u (by rw [Nat.pow_succ]; omega), ← hAB (2 ^ k + u) (by rw [Nat.pow_succ]; omega)]
        exact huA
      · have hf : existsBelow (2 ^ k) (fun u => A u && A (2 ^ k + u)) = false := by
          cases hv : existsBelow (2 ^ k) (fun u => A u && A (2 ^ k + u)) <;> simp_all
        rw [hf]; symm; rw [existsBelow_false_iff]
        intro u hu
        rw [← hAB u (by rw [Nat.pow_succ]; omega), ← hAB (2 ^ k + u) (by rw [Nat.pow_succ]; omega)]
        exact (existsBelow_false_iff _ _).1 hf u hu
    simp only [minDeg, hIeq]
    split
    · exact ihk _ _ (fun u hu => by
        rw [hAB u (by rw [Nat.pow_succ]; omega), hAB (2 ^ k + u) (by rw [Nat.pow_succ]; omega)])
    · congr 1
      exact ihk _ _ (fun u hu => by
        rw [hAB u (by rw [Nat.pow_succ]; omega), hAB (2 ^ k + u) (by rw [Nat.pow_succ]; omega)])

/-- Shifting a subset `A ⊆ [0, 2 ^ e)` into the upper half `[2 ^ e, 2 ^ (e + 1))` adds exactly
`2 ^ e` to its minimum Mahler degree. -/
theorem minDeg_shift_upper_half (e : Nat) (A : Nat → Bool) :
    minDeg (e + 1) (fun t => if t < 2 ^ e then false else A (t - 2 ^ e)) =
      2 ^ e + minDeg e A := by
  have hIf : existsBelow (2 ^ e)
      (fun u => (if u < 2 ^ e then false else A (u - 2 ^ e)) &&
                (if 2 ^ e + u < 2 ^ e then false else A (2 ^ e + u - 2 ^ e))) = false := by
    rw [existsBelow_false_iff]
    intro u hu; simp [hu]
  simp only [minDeg, hIf, Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply minDeg_congr e
  intro u hu
  have hnot : ¬ (2 ^ e + u < 2 ^ e) := by omega
  have hsub : 2 ^ e + u - 2 ^ e = u := by omega
  simp [hu, hnot, hsub]

/-- If `A ⊆ [0, 2 ^ e)` (`e ≥ 3`) contains a 4-point quarter-coset
`{j * 2 ^ (e - 1) + u + m * 2 ^ (e - 3) | m < 4}`, then `minDeg e A ≤ 5 * 2 ^ (e - 3) - 1`. -/
theorem minDeg_quarter_coset_le {e : Nat} (he : 3 ≤ e) (A : Nat → Bool)
    (j u : Nat) (hj : j < 2) (hu : u < 2 ^ (e - 3))
    (hcoset : ∀ m, m < 4 → A (j * 2 ^ (e - 1) + u + m * 2 ^ (e - 3)) = true) :
    minDeg e A ≤ 5 * 2 ^ (e - 3) - 1 := by
  have heq : e = (e - 3) + 3 := by omega
  have h4q : 2 ^ (e - 1) = 4 * 2 ^ (e - 3) := by
    have : e - 1 = (e - 3) + 2 := by omega
    rw [this, Nat.pow_add]; omega
  have h8q : 2 ^ e = 8 * 2 ^ (e - 3) := by
    have : 2 ^ e = 2 ^ ((e - 3) + 3) := by rw [← heq]
    rw [this, Nat.pow_add]; omega
  have hjcases : j = 0 ∨ j = 1 := by omega
  let q := 2 ^ (e - 3)
  let f : Nat → Bool := fun t => ((t % (8 * q)) / (4 * q) == j) && (t % q == u)
  have hfp : Period (2 ^ e) f := by
    intro t
    have h1 : (t + 8 * q) % (8 * q) = t % (8 * q) := Nat.add_mod_right t (8 * q)
    have h2 : (t + 8 * q) % q = t % q := by
      have : t + 8 * q = t + q * 8 := by omega
      rw [this, Nat.add_mul_mod_self_left]
    have h8q' : 2 ^ e = 8 * q := h8q
    simp only [f, h8q', h1, h2]
  have hfnz : ∃ t, f t = true := by
    refine ⟨j * (4 * q) + u, ?_⟩
    have hlt8 : j * (4 * q) + u < 8 * q := by rcases hjcases with rfl | rfl <;> omega
    have hmod8 : (j * (4 * q) + u) % (8 * q) = j * (4 * q) + u := Nat.mod_eq_of_lt hlt8
    have hdiv4 : (j * (4 * q) + u) / (4 * q) = j := by
      have hcomm : j * (4 * q) + u = (4 * q) * j + u := by rw [Nat.mul_comm]
      rw [hcomm, Nat.mul_add_div (by have := Nat.pow_pos (a := 2) (n := e - 3) (by omega); omega),
        Nat.div_eq_of_lt (by omega : u < 4 * q)]
      omega
    have hmodq : (j * (4 * q) + u) % q = u := by
      have hcomm : j * (4 * q) + u = u + q * (4 * j) := by
        rcases hjcases with rfl | rfl <;> omega
      rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
    simp [f, hmod8, hdiv4, hmodq]
  have hfsupp : ∀ t, t < 2 ^ e → A t = false → f t = false := by
    intro t ht hAt
    cases hft : f t with
    | false => rfl
    | true =>
      exfalso
      have hmod8 : t % (8 * q) = t := Nat.mod_eq_of_lt (by omega)
      simp only [f, hmod8, Bool.and_eq_true, beq_iff_eq] at hft
      obtain ⟨hdiv4, hmodq⟩ := hft
      have hqpos : 0 < q := Nat.pow_pos (by omega)
      let m := (t - j * (4 * q)) / q
      have ht_lo : j * (4 * q) ≤ t := by
        have h := Nat.div_add_mod t (4 * q)
        rw [hdiv4] at h
        rcases hjcases with rfl | rfl <;> omega
      have ht_hi : t < j * (4 * q) + 4 * q := by
        have h := Nat.div_add_mod t (4 * q)
        rw [hdiv4] at h
        have hmod := Nat.mod_lt t (by omega : 0 < 4 * q)
        rcases hjcases with rfl | rfl <;> omega
      have hm_lt : m < 4 := Nat.div_lt_of_lt_mul (by omega)
      have hsub_mod : (t - j * (4 * q)) % q = u := by
        have hsum : (t - j * (4 * q)) + q * (4 * j) = t := by
          rcases hjcases with rfl | rfl <;> omega
        have h1 := Nat.add_mul_mod_self_left (t - j * (4 * q)) q (4 * j)
        rw [hsum, hmodq] at h1
        exact h1.symm
      have ht_eq : t = j * 2 ^ (e - 1) + u + m * 2 ^ (e - 3) := by
        have hd := div_mod_decomp (t - j * (4 * q)) q
        rw [hsub_mod] at hd
        rw [h4q]
        dsimp only [m, q] at hd ht_lo ⊢
        omega
      have hAt' : A t = true := by rw [ht_eq]; exact hcoset m hm_lt
      rw [hAt'] at hAt; contradiction
  have hAne : ∃ x, x < 2 ^ e ∧ A x = true := by
    refine ⟨j * 2 ^ (e - 1) + u, ?_, by simpa using hcoset 0 (by omega)⟩
    rw [h4q, h8q]
    rcases hjcases with rfl | rfl <;> omega
  have hflt : ∀ n, 5 * q ≤ n → mahlerCoeff f n = false := by
    intro n hn
    by_cases hlt : n < 2 ^ e
    · have hb : n - 2 ^ (e - 1) < 2 ^ (e - 1) := by omega
      have hneq : n = 2 ^ (e - 1) + (n - 2 ^ (e - 1)) := by omega
      rw [hneq, mahlerCoeff_add_pow2 f hb, ← mahlerCoeff_xor]
      let g : Nat → Bool := fun t => t % q == u
      have hgp : Period q g := fun t => by simp [g, Nat.add_mod_right]
      have hfg : ∀ k, k < 4 * q → xor (f k) (f (4 * q + k)) = g k := by
        intro k hk
        have hm1 : k % (8 * q) = k := Nat.mod_eq_of_lt (by omega)
        have hm2 : (4 * q + k) % (8 * q) = 4 * q + k := Nat.mod_eq_of_lt (by omega)
        have hd1 : k / (4 * q) = 0 := Nat.div_eq_of_lt hk
        have hd2 : (4 * q + k) / (4 * q) = 1 := by
          have := Nat.mul_add_div (by have := Nat.pow_pos (a := 2) (n := e - 3) (by omega); omega : 0 < 4 * q) 1 k
          simpa [Nat.div_eq_of_lt hk] using this
        have hmq : (4 * q + k) % q = k % q := by
          have : 4 * q + k = k + q * 4 := by omega
          rw [this, Nat.add_mul_mod_self_left]
        simp only [f, hm1, hm2, hd1, hd2, hmq, g]
        rcases hjcases with rfl | rfl <;> simp
      have hcongr : mahlerCoeff (fun t => xor (f t) (f (2 ^ (e - 1) + t))) (n - 2 ^ (e - 1)) =
          mahlerCoeff g (n - 2 ^ (e - 1)) := by
        apply mahlerCoeff_congr
        intro k hk
        rw [h4q]
        exact hfg k (by omega)
      rw [hcongr]
      exact (period_pow2_iff_mahler_lt (e - 3) g).1 hgp (n - 2 ^ (e - 1)) (by omega)
    · exact (period_pow2_iff_mahler_lt e f).1 hfp n (by omega)
  obtain ⟨_, hAopt⟩ := minDeg_exists_and_optimal_aux e A hAne
  by_cases h : minDeg e A ≤ 5 * q - 1
  · exact h
  · exfalso
    apply hAopt f ⟨hfp, hfnz, hfsupp⟩
    intro n hn
    exact hflt n (by omega)

/-! ## Section 2: Doubling-Depth Stagnation -/

/-- All-white window indicator on depths `[2 * L, 2 * L + W)` for a ray family `R d t`. -/
def zeroWin (R : Nat → Nat → Bool) (L W t : Nat) : Bool :=
  !existsBelow W (fun j => R (2 * L + j) t)

private theorem zeroWin_true_iff (R : Nat → Nat → Bool) (L W t : Nat) :
    zeroWin R L W t = true ↔ ∀ j, j < W → R (2 * L + j) t = false := by
  simp [zeroWin, existsBelow_false_iff]

private theorem zeroWin_succ (R : Nat → Nat → Bool) (L W t : Nat) :
    zeroWin R L (W + 1) t = (zeroWin R L W t && !(R (2 * L + W) t)) := by
  simp [zeroWin, existsBelow, Bool.not_or]

/-- At any doubling depth `2L + W` (`W ≥ 1`, `H = 2 ^ e`) where `R (2L + j)` (`j < W`) have
`Period (2 ^ e)`, `R (2L + W)` has `AntiPeriod (2 ^ e)`, and `R (2L) L = true` (`L < 2 ^ e`):
1. Per-cycle zero-count preservation: `countBelow (2 ^ (e + 1)) (zeroWin R L (W + 1)) = countBelow (2 ^ e) (zeroWin R L W)`.
2. Per-residue count invariance modulo every `M ∣ 2 ^ e`.
3. Existence of a nonzero `Period (2 ^ e)` witness vanishing on `zeroWin R L W`.
4. Degree stagnation: every `Period (2 ^ e)` function vanishes on `zeroWin R L (W + 1)` if and
   only if it vanishes on `zeroWin R L W`. -/
theorem doubling_depth_stagnation
    (R : Nat → Nat → Bool) (L W e : Nat)
    (hL : L < 2 ^ e) (hR2L : R (2 * L) L = true) (hW : 1 ≤ W)
    (hper : ∀ j, j < W → Period (2 ^ e) (R (2 * L + j)))
    (hanti : AntiPeriod (2 ^ e) (R (2 * L + W))) :
    (countBelow (2 ^ (e + 1)) (zeroWin R L (W + 1)) =
      countBelow (2 ^ e) (zeroWin R L W)) ∧
    (∀ M r, M ∣ 2 ^ e →
      countBelow (2 ^ (e + 1)) (fun t => (t % M == r) && zeroWin R L (W + 1) t) =
      countBelow (2 ^ e) (fun t => (t % M == r) && zeroWin R L W t)) ∧
    (∃ f, Period (2 ^ e) f ∧ (∃ t, f t = true) ∧
      (∀ t, zeroWin R L W t = true → f t = false)) ∧
    (∀ f, Period (2 ^ e) f →
      ((∀ t, zeroWin R L (W + 1) t = true → f t = false) ↔
       (∀ t, zeroWin R L W t = true → f t = false))) := by
  have hZW_per : Period (2 ^ e) (zeroWin R L W) := by
    intro t
    cases h1 : zeroWin R L W t with
    | true =>
      have hall := (zeroWin_true_iff R L W t).1 h1
      rw [zeroWin_true_iff]
      intro j hj
      rw [hper j hj t, hall j hj]
    | false =>
      cases h2 : zeroWin R L W (t + 2 ^ e) with
      | false => rfl
      | true =>
        have hall := (zeroWin_true_iff R L W (t + 2 ^ e)).1 h2
        have h1' : zeroWin R L W t = true := by
          rw [zeroWin_true_iff]
          intro j hj
          have := hall j hj
          rw [hper j hj t] at this
          exact this
        rw [h1] at h1'; contradiction
  have hpair_sum : ∀ (p : Nat → Bool), Period (2 ^ e) p →
      countBelow (2 ^ (e + 1)) (fun t => p t && zeroWin R L (W + 1) t) =
      countBelow (2 ^ e) (fun t => p t && zeroWin R L W t) := by
    intro p hp
    have h2H : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ]; omega
    rw [h2H, countBelow_add]
    have hcomb : ∀ n, countBelow n (fun t => p t && zeroWin R L (W + 1) t) +
        countBelow n (fun t => p (2 ^ e + t) && zeroWin R L (W + 1) (2 ^ e + t)) =
        countBelow n (fun t => p t && zeroWin R L W t) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [countBelow, countBelow, countBelow]
        have hcomm : 2 ^ e + n = n + 2 ^ e := by omega
        rw [hcomm, hp n, zeroWin_succ, zeroWin_succ, hZW_per n, hanti n]
        cases p n <;> cases zeroWin R L W n <;> cases R (2 * L + W) n <;> simp <;> omega
    exact hcomb (2 ^ e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hpair_sum (fun _ => true) (fun _ => rfl)
  · intro M r hMdvd
    apply hpair_sum (fun t => t % M == r)
    intro t
    obtain ⟨k, hk⟩ := hMdvd
    dsimp only
    rw [hk, Nat.add_mul_mod_self_left]
  · refine ⟨fun t => t % 2 ^ e == L, fun t => by dsimp only; rw [Nat.add_mod_right],
      ⟨L, by dsimp only; rw [Nat.mod_eq_of_lt hL]; simp⟩, ?_⟩
    intro t ht
    dsimp only
    cases hmod : (t % 2 ^ e == L) with
    | false => rfl
    | true =>
      have hteq : t % 2 ^ e = L := beq_iff_eq.1 hmod
      have h0 : R (2 * L + 0) t = false := (zeroWin_true_iff R L W t).1 ht 0 (by omega)
      have hper0' : Period (2 ^ e) (R (2 * L)) := by simpa using hper 0 (by omega)
      have hper0 : R (2 * L) t = R (2 * L) L := by
        conv => lhs; rw [div_mod_decomp t (2 ^ e)]
        rw [period_mul hper0' (t / 2 ^ e), hteq]
      simp only [Nat.add_zero] at h0
      rw [hper0, hR2L] at h0; contradiction
  · intro f hfper
    constructor
    · intro hvan t ht
      cases hRd : R (2 * L + W) t with
      | false =>
        apply hvan t
        rw [zeroWin_succ, ht, hRd]; rfl
      | true =>
        rw [← hfper t]
        apply hvan (t + 2 ^ e)
        rw [zeroWin_succ, hZW_per t, ht, hanti t, hRd]; rfl
    · intro hvan t ht
      apply hvan t
      rw [zeroWin_succ] at ht
      cases h1 : zeroWin R L W t <;> simp_all

/-- Instantiation of `doubling_depth_stagnation` directly on `Rule30WhiteDegree.row`, where
`row L (2 * L) = true` holds automatically via `Rule30DrivenRightCode.Ui_top`. -/
theorem row_doubling_depth_stagnation
    (L W e : Nat) (hL : L < 2 ^ e) (hW : 1 ≤ W)
    (hper : ∀ j, j < W → Period (2 ^ e) (fun t => row t (2 * L + j)))
    (hanti : AntiPeriod (2 ^ e) (fun t => row t (2 * L + W))) :
    (countBelow (2 ^ (e + 1)) (zeroWin (fun d t => row t d) L (W + 1)) =
      countBelow (2 ^ e) (zeroWin (fun d t => row t d) L W)) ∧
    (∀ M r, M ∣ 2 ^ e →
      countBelow (2 ^ (e + 1)) (fun t => (t % M == r) && zeroWin (fun d t => row t d) L (W + 1) t) =
      countBelow (2 ^ e) (fun t => (t % M == r) && zeroWin (fun d t => row t d) L W t)) ∧
    (∃ f, Period (2 ^ e) f ∧ (∃ t, f t = true) ∧
      (∀ t, zeroWin (fun d t => row t d) L W t = true → f t = false)) ∧
    (∀ f, Period (2 ^ e) f →
      ((∀ t, zeroWin (fun d t => row t d) L (W + 1) t = true → f t = false) ↔
       (∀ t, zeroWin (fun d t => row t d) L W t = true → f t = false))) := by
  have htop : row L (2 * L) = true := by
    have h := (Ui_top delta 0 rfl (by intro d hd; simp [delta, show d ≠ 0 by omega]) L).1
    simpa [row] using h
  exact doubling_depth_stagnation (fun d t => row t d) L W e hL htop hW hper hanti

/-- If `R (2 * L)` has `AntiPeriod (2 ^ e)`, its exact `minDeg` at scale `e + 1` is `2 ^ e`. -/
theorem doubling_start_exact_deg (R : Nat → Nat → Bool) (L e : Nat)
    (hanti : AntiPeriod (2 ^ e) (R (2 * L))) :
    minDeg (e + 1) (R (2 * L)) = 2 ^ e := by
  let Q := 2 ^ e
  have hIf : existsBelow Q (fun u => R (2 * L) u && R (2 * L) (Q + u)) = false := by
    rw [existsBelow_false_iff]
    intro u _
    have hcomm : Q + u = u + Q := by omega
    rw [hcomm, hanti u]
    cases R (2 * L) u <;> rfl
  have hU : ∀ u, (R (2 * L) u || R (2 * L) (Q + u)) = true := by
    intro u
    have hcomm : Q + u = u + Q := by omega
    rw [hcomm, hanti u]
    cases R (2 * L) u <;> rfl
  simp only [minDeg, Q, hIf, Bool.false_eq_true, ↓reduceIte]
  have hzero : ∀ k (A : Nat → Bool), (∀ u, A u = true) → minDeg k A = 0 := by
    intro k
    induction k with
    | zero => intro A _; rfl
    | succ k ihk =>
      intro A hall
      have hIt : existsBelow (2 ^ k) (fun u => A u && A (2 ^ k + u)) = true := by
        rw [existsBelow_true_iff]
        exact ⟨0, Nat.pow_pos (by omega), by simp [hall]⟩
      simp only [minDeg, hIt, ↓reduceIte]
      exact ihk _ (fun u => by simp [hall])
  rw [hzero e _ hU]
  omega

/-! ## Section 3: Window-Algebra Bipartite Degree Barrier -/

/-- Reachability in the bipartite residue-word incidence graph for period `Q` and window
observable `win : Nat → Nat`. -/
inductive BipartiteReach (Q : Nat) (win : Nat → Nat) : Sum Nat Nat → Sum Nat Nat → Prop
  | refl (u : Sum Nat Nat) : BipartiteReach Q win u u
  | stepLR {r w : Nat} {v : Sum Nat Nat}
      (hr : r < Q) (s : Nat) (hw : win (Q * s + r) = w)
      (hrest : BipartiteReach Q win (Sum.inr w) v) :
      BipartiteReach Q win (Sum.inl r) v
  | stepRL {w r : Nat} {v : Sum Nat Nat}
      (hr : r < Q) (s : Nat) (hw : win (Q * s + r) = w)
      (hrest : BipartiteReach Q win (Sum.inl r) v) :
      BipartiteReach Q win (Sum.inr w) v

private theorem bipartiteReach_trans {Q : Nat} {win : Nat → Nat} {u v w : Sum Nat Nat}
    (h1 : BipartiteReach Q win u v) (h2 : BipartiteReach Q win v w) :
    BipartiteReach Q win u w := by
  induction h1 with
  | refl _ => exact h2
  | stepLR hr s hw _ ih => exact BipartiteReach.stepLR hr s hw (ih h2)
  | stepRL hr s hw _ ih => exact BipartiteReach.stepRL hr s hw (ih h2)

private theorem bipartiteReach_symm {Q : Nat} {win : Nat → Nat} {u v : Sum Nat Nat}
    (h : BipartiteReach Q win u v) : BipartiteReach Q win v u := by
  induction h with
  | refl u => exact BipartiteReach.refl u
  | stepLR hr s hw _ ih =>
    exact bipartiteReach_trans ih (BipartiteReach.stepRL hr s hw (BipartiteReach.refl _))
  | stepRL hr s hw _ ih =>
    exact bipartiteReach_trans ih (BipartiteReach.stepLR hr s hw (BipartiteReach.refl _))

/-- For any dyadic period `Q = 2 ^ m` and window observable `win : Nat → Nat`:
1. `F ∘ win` satisfies `Period (2 ^ m)` (equivalently Mahler degree `< 2 ^ m`) if and only if `F`
   is constant on connected components of `BipartiteReach (2 ^ m) win`.
2. A nonzero `F ∘ win` with `F 0 = false` and `Period (2 ^ m)` exists if and only if some residue
   `r < 2 ^ m` lies in a different connected component from `0`. -/
theorem window_algebra_bipartite_barrier (m : Nat) (win : Nat → Nat) :
    (∀ F : Nat → Bool,
      Period (2 ^ m) (fun t => F (win t)) ↔
        ∀ w1 w2, BipartiteReach (2 ^ m) win (Sum.inr w1) (Sum.inr w2) → F w1 = F w2) ∧
    ((∃ F : Nat → Bool, F 0 = false ∧ (∃ t, F (win t) = true) ∧
        Period (2 ^ m) (fun t => F (win t))) ↔
      (∃ r, r < 2 ^ m ∧ ¬ BipartiteReach (2 ^ m) win (Sum.inl r) (Sum.inr 0))) := by
  let Q := 2 ^ m
  have hQpos : 0 < Q := Nat.pow_pos (by omega)
  have hpart1 : ∀ F : Nat → Bool,
      Period Q (fun t => F (win t)) ↔
        ∀ w1 w2, BipartiteReach Q win (Sum.inr w1) (Sum.inr w2) → F w1 = F w2 := by
    intro F
    constructor
    · intro hper w1 w2 hreach
      have hgen : ∀ u v, BipartiteReach Q win u v →
          (match u with | Sum.inl r => F (win r) | Sum.inr w => F w) =
          (match v with | Sum.inl r => F (win r) | Sum.inr w => F w) := by
        intro u v h
        induction h with
        | refl _ => rfl
        | @stepLR r w v hr s hw _ ih =>
          dsimp only at ih ⊢
          rw [← ih, ← hw]
          have hcomm : Q * s + r = r + s * Q := by rw [Nat.mul_comm, Nat.add_comm]
          rw [hcomm]
          exact (period_mul hper s r).symm
        | @stepRL w r v hr s hw _ ih =>
          dsimp only at ih ⊢
          rw [← ih, ← hw]
          have hcomm : Q * s + r = r + s * Q := by rw [Nat.mul_comm, Nat.add_comm]
          rw [hcomm]
          exact period_mul hper s r
      exact hgen (Sum.inr w1) (Sum.inr w2) hreach
    · intro hconst t
      let r := t % Q
      have hr : r < Q := Nat.mod_lt t hQpos
      have ht1 : Q * (t / Q) + r = t := Nat.div_add_mod t Q
      have ht2 : Q * (t / Q + 1) + r = t + Q := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.div_add_mod t Q; omega
      have hreach : BipartiteReach Q win (Sum.inr (win (t + Q))) (Sum.inr (win t)) :=
        BipartiteReach.stepRL hr (t / Q + 1) (by rw [ht2])
          (BipartiteReach.stepLR hr (t / Q) (by rw [ht1]) (BipartiteReach.refl _))
      exact hconst _ _ hreach
  refine ⟨hpart1, ?_⟩
  constructor
  · rintro ⟨F, hF0, ⟨t, hFt⟩, hper⟩
    have hconst := (hpart1 F).1 hper
    let r := t % Q
    have hr : r < Q := Nat.mod_lt t hQpos
    have ht1 : Q * (t / Q) + r = t := Nat.div_add_mod t Q
    refine ⟨r, hr, fun hreach => ?_⟩
    have hww : BipartiteReach Q win (Sum.inr (win t)) (Sum.inr 0) :=
      BipartiteReach.stepRL hr (t / Q) (by rw [ht1]) hreach
    have heq := hconst (win t) 0 hww
    rw [hFt, hF0] at heq; contradiction
  · rintro ⟨r, hr, hnot⟩
    letI := Classical.propDecidable
    let F : Nat → Bool := fun w => decide (¬ BipartiteReach Q win (Sum.inr w) (Sum.inr 0))
    refine ⟨F, ?_, ?_, ?_⟩
    · simp only [F, decide_eq_false_iff_not, Classical.not_not]
      exact BipartiteReach.refl _
    · refine ⟨r, ?_⟩
      simp only [F, decide_eq_true_eq]
      intro hreach
      apply hnot
      exact BipartiteReach.stepLR hr 0 (by simp) hreach
    · rw [hpart1]
      intro w1 w2 hreach
      simp only [F]
      by_cases h1 : BipartiteReach Q win (Sum.inr w1) (Sum.inr 0)
      · have h2 : BipartiteReach Q win (Sum.inr w2) (Sum.inr 0) :=
          bipartiteReach_trans (bipartiteReach_symm hreach) h1
        simp [h1, h2]
      · have h2 : ¬ BipartiteReach Q win (Sum.inr w2) (Sum.inr 0) :=
          fun h => h1 (bipartiteReach_trans hreach h)
        simp [h1, h2]


end Ruliology.CellularAutomata.Rule30MahlerMinDegree
