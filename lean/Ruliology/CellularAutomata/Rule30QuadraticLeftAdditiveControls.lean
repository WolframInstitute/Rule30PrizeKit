module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30RightEdgeDoublingParity

/-!
# Quadratic Left-Additive Elementary CA Controls, Rule-60 Frobenius Defect, and Polarization Algebra

Comparative barrier theorems and exact algebraic identities building directly on `Rule30Realization`,
`Rule30RightEdgeDoublingParity`, and `Rule30MahlerDegreeDynamics`:

1. **Ray-cone locality and arbitrary-onset Period-2 controls (`right_vacuum_ray_cone_locality`,
   `arbitrary_onset_period2_ray_control`):** Extends `Rule30Realization.seed_perturbation` from
   `t = 0` agreement to entire infinite right-edge rays `t ↦ evol x t (↑t - ↑d)`: whenever two
   initial rows agree on the right half (`p ≥ 1`) and on column `0` through time `d`, their
   evolutions agree on the entire infinite ray `d`. Using `Rule30Realization.conf`, for every
   onset `T` and phase `p`, a right-vacuum Rule 30 initial row is strictly Period-2 on column `0`
   for `t ≥ T` while matching `evol seed` bit-for-bit on all infinite rays `d < T`.
2. **Four-rule quadratic left-additive doubling barrier (`four_rule_doubling_equivalence`,
   `rule120_seed11_control`, `quad_doubling_barrier`):** All four quadratic left-additive rules
   `{30, 120, 180, 210}` match their Wolfram ECA code tables and obey the identical `Δ^H`
   anti-period/period transfer law `quadF q (!u) v ^^ quadF q u v = xor (quadFlip q) v`. Combining
   this with our Rule 120 seed-`11` control (`c(t) = false` for `t ≥ 3`) and
   `Rule30Realization.center210` (`run g210 (t + 1) 0 = false`) shows that `Δ^H` doubling/parity
   laws alone cannot separate Rule 30 from eventually constant rules.
3. **Bilinear high-band recurrence and exact Rule-60 Frobenius defect expansion
   (`high_band_recurrence`, `rule60_frobenius_identity`):** Exact degree-2 difference identity at
   arbitrary offset `H`, and exact dyadic Frobenius expansion for `Rule30Realization.evol x`
   expressing `evol x (A + 2^e) p` as `evol x A p ^^ evol x A (p - 2^e)` plus the Lucas-triangle
   (`s &&& k = 0`) XOR sum of nonlinear defects `defect30 x (A + s) (p - k)` across all `e, A : Nat`
   and `p : Int`.
4. **Exact 2-cube polarization and `GF(4)` bulk annihilation (`two_cube_polarization_identity`,
   `gf4_bulk_annihilation`):** Unconditional bitwise 2-cube polarization identity on packed
   western Rule 30 (`F30_raw`), linear additivity of `F90_raw` and `F150_raw`, exact collapse
   `F210_raw Y c = F90_raw Y c` whenever `Q_raw Y c = 0`, and exact `GF(4)` bulk annihilation
   `phiGF4 (N + 1) (aLin Z) = (Z.testBit 0, Z.testBit 0)` for every `N, Z : Nat` with `Z < 2 ^ N`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30QuadraticLeftAdditiveControls

open Ruliology.CellularAutomata.Rule30Realization (evol seed conf realize evol_conf lc_congr)
open Ruliology.CellularAutomata.Rule30RightEdgeDoublingParity (Period AntiPeriod)

set_option maxHeartbeats 400000

/-! ## Shared Bitwise & XOR-Sum Helpers -/

/-- XOR sum `⊕_{k < n} f k`. -/
def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorRange n f) (f n)

private theorem xorRange_congr {n : Nat} {f g : Nat → Bool} (h : ∀ k < n, f k = g k) :
    xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold xorRange
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

private theorem xorRange_false (n : Nat) : xorRange n (fun _ => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [xorRange, ih]

private theorem xorRange_succ (n : Nat) (f : Nat → Bool) :
    xorRange (n + 1) f = xor (xorRange n f) (f n) := rfl

private theorem xorRange_add (m n : Nat) (f : Nat → Bool) :
    xorRange (m + n) f = xor (xorRange m f) (xorRange n (fun k => f (m + k))) := by
  induction n with
  | zero => simp [xorRange]
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega, xorRange_succ, xorRange_succ, ih, Bool.xor_assoc]

private theorem xorRange_xor (n : Nat) (f g : Nat → Bool) :
    xorRange n (fun k => xor (f k) (g k)) = xor (xorRange n f) (xorRange n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorRange_succ, xorRange_succ, xorRange_succ, ih]
    change xor (xor (xorRange n f) (xorRange n g)) (xor (f n) (g n)) =
      xor (xor (xorRange n f) (f n)) (xor (xorRange n g) (g n))
    cases xorRange n f <;> cases xorRange n g <;> cases f n <;> cases g n <;> rfl

private theorem xorRange_comm (m n : Nat) (f : Nat → Nat → Bool) :
    xorRange m (fun i => xorRange n (fun j => f i j)) =
      xorRange n (fun j => xorRange m (fun i => f i j)) := by
  induction m with
  | zero => simp [xorRange, xorRange_false]
  | succ m ih =>
    rw [xorRange_succ, ih, ← xorRange_xor]
    rfl

private theorem xorRange_split (H : Nat) (f : Nat → Bool) :
    xorRange (2 * H) f = xor (xorRange H f) (xorRange H (fun k => f (H + k))) := by
  rw [show 2 * H = H + H by omega]
  exact xorRange_add H H f

private theorem testBit_eq_decide_div (x : Nat) : ∀ i, x.testBit i = decide ((x / 2 ^ i) % 2 = 1)
  | 0 => by rw [Nat.testBit_zero]; simp
  | i + 1 => by
    rw [Nat.testBit_succ, testBit_eq_decide_div (x / 2) i, Nat.div_div_eq_div_mul,
      Nat.mul_comm 2 (2 ^ i), ← Nat.pow_succ]

private theorem testBit_add_pow2_lt {n r i : Nat} (_hr : r < 2 ^ n) (hi : i < n) :
    (2 ^ n + r).testBit i = r.testBit i := by
  have hr_eq : 2 ^ n + r = r + 2 ^ n * 1 := by omega
  rw [hr_eq, testBit_eq_decide_div, testBit_eq_decide_div]
  have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hi)]
  have hsplit : 2 ^ (n - i) = 2 * 2 ^ (n - i - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hp : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hdiv : (r + 2 ^ n * 1) / 2 ^ i = r / 2 ^ i + 2 * 2 ^ (n - i - 1) := by
    rw [Nat.mul_one, hpow, hsplit, Nat.add_comm, Nat.mul_add_div hp, Nat.add_comm]
  rw [hdiv]
  have hmod : (r / 2 ^ i + 2 * 2 ^ (n - i - 1)) % 2 = (r / 2 ^ i) % 2 := by omega
  rw [hmod]

private theorem testBit_add_pow2_ge {n r i : Nat} (hr : r < 2 ^ n) (hi : n ≤ i) :
    (2 ^ n + r).testBit i = decide (i = n) := by
  by_cases heq : i = n
  · subst heq
    simp only [decide_true]
    rw [testBit_eq_decide_div, show 2 ^ i + r = 2 ^ i * 1 + r by omega,
      Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hr]
    rfl
  · have hlt : n < i := by omega
    simp only [heq, decide_false]
    have hpow : 2 ^ i = 2 ^ n * 2 ^ (i - n) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hlt)]
    rw [testBit_eq_decide_div, hpow, ← Nat.div_div_eq_div_mul,
      show 2 ^ n + r = 2 ^ n * 1 + r by omega,
      Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hge1 : 1 ≤ i - n := by omega
    have hpow2 : 2 ≤ 2 ^ (i - n) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (i - n) := Nat.pow_le_pow_right (by decide) hge1
    rw [Nat.div_eq_of_lt hpow2]
    rfl

/-! ## Part 1: Ray-Cone Locality and Arbitrary-Onset Period-2 Controls (via `Rule30Realization`) -/

private theorem right_cone_agree {x x' : Int → Bool}
    (hvac : ∀ p : Int, 1 ≤ p → x p = x' p) (d : Nat)
    (hcol : ∀ s, s ≤ d → evol x s 0 = evol x' s 0) :
    ∀ t : Nat, ∀ n : Nat, t ≤ n + d → evol x t (↑n) = evol x' t (↑n) := by
  intro t
  induction t with
  | zero =>
    intro n _
    cases n with
    | zero => simpa using hcol 0 (Nat.zero_le d)
    | succ n' => exact hvac (↑(n' + 1)) (by omega)
  | succ t ih =>
    intro n hn
    cases n with
    | zero => simpa using hcol (t + 1) (by omega)
    | succ n' =>
      show Rule30Jen.rule (evol x t (↑(n' + 1) - 1)) (evol x t (↑(n' + 1))) (evol x t (↑(n' + 1) + 1)) =
        Rule30Jen.rule (evol x' t (↑(n' + 1) - 1)) (evol x' t (↑(n' + 1))) (evol x' t (↑(n' + 1) + 1))
      rw [show (↑(n' + 1) : Int) - 1 = ↑n' by omega,
          show (↑(n' + 1) : Int) + 1 = ↑(n' + 2) by omega,
          ih n' (by omega), ih (n' + 1) (by omega), ih (n' + 2) (by omega)]

/-- **Ray-Cone Locality (`right_vacuum_ray_cone_locality`):**
Building directly on `Rule30Realization`, if two initial configurations `x, x' : Int → Bool` agree
on the right half (`p ≥ 1`) and their Rule 30 evolutions agree on column `0` through time `d`, then
their evolutions agree on the entire infinite right-edge ray `t ↦ evol x t (↑t - ↑d)`. -/
theorem right_vacuum_ray_cone_locality {x x' : Int → Bool}
    (hR : ∀ p : Int, 1 ≤ p → x p = x' p) (d : Nat)
    (hcol : ∀ s, s ≤ d → evol x s 0 = evol x' s 0) :
    ∀ t : Nat, evol x t (↑t - ↑d) = evol x' t (↑t - ↑d) := by
  have hx : x = conf x (fun s => evol x s 0) :=
    Rule30Realization.unique (fun p hp => by simp [conf, hp]) (fun t => (realize x (fun s => evol x s 0)).2 t |>.symm)
  have hx' : x' = conf x (fun s => evol x' s 0) :=
    Rule30Realization.unique (fun p hp => by rw [conf, ite_eq_left hp, hR p hp]) (fun t => (realize x (fun s => evol x' s 0)).2 t |>.symm)
  intro t
  by_cases hdt : d ≤ t
  · obtain ⟨n, hn⟩ : ∃ n : Nat, (↑t - ↑d : Int) = ↑n := ⟨t - d, by omega⟩
    rw [hn]
    exact right_cone_agree hR d hcol t n (by omega)
  · obtain ⟨k, hk⟩ : ∃ k : Nat, (↑t - ↑d : Int) = -(↑(k + 1) : Int) := ⟨d - t - 1, by omega⟩
    rw [hk, hx, hx', evol_conf, evol_conf]
    have hneg : ¬ (1 ≤ -(↑(k + 1) : Int)) := by omega
    simp only [hneg, ↓reduceIte]
    exact lc_congr x (-( -(↑(k + 1) : Int))).toNat t (fun s hs => hcol s (by omega))

/-- **Arbitrary-Onset Period-2 Ray Control (`arbitrary_onset_period2_ray_control`):**
Using `Rule30Realization.conf`, for every onset `T : Nat` and phase `p : Bool`, there exists an
initial configuration `x : Int → Bool` with singleton right-half vacuum (`j ≥ 1 → x j = false`)
whose Rule 30 evolution is strictly Period-2 on column `0` for `t ≥ T`, while matching the
single-seed evolution `evol seed` bit-for-bit on every infinite ray `v_d(t) = evol seed t (↑t - ↑d)`
with `d < T`. -/
theorem arbitrary_onset_period2_ray_control (T : Nat) (p : Bool) :
    ∃ x : Int → Bool,
      (∀ j : Int, 1 ≤ j → x j = false) ∧
      (∀ t, T ≤ t → evol x t 0 = xor p (decide ((t - T) % 2 = 1))) ∧
      (∀ t, T ≤ t → evol x (t + 2) 0 = evol x t 0) ∧
      (∀ d : Nat, d < T → ∀ t : Nat, evol x t (↑t - ↑d) = evol seed t (↑t - ↑d)) := by
  let c : Nat → Bool := fun t => if t < T then evol seed t 0 else xor p (decide ((t - T) % 2 = 1))
  let x : Int → Bool := conf (fun _ => false) c
  obtain ⟨hR, hcol⟩ := realize (fun _ => false) c
  refine ⟨x, hR, ?_, ?_, ?_⟩
  · intro t ht
    rw [hcol t]
    simp [c, show ¬ (t < T) by omega]
  · intro t ht
    rw [hcol (t + 2), hcol t]
    simp [c, show ¬ (t < T) by omega, show ¬ (t + 2 < T) by omega, show (t + 2 - T) % 2 = (t - T) % 2 by omega]
  · intro d hd t
    apply right_vacuum_ray_cone_locality
    · intro j hj
      change conf (fun _ => false) c j = seed j
      rw [hR j hj]
      simp [seed, show j ≠ 0 by omega]
    · intro s hs
      change evol (conf (fun _ => false) c) s 0 = evol seed s 0
      rw [hcol s]
      simp [c, show s < T by omega]

/-! ## Part 2: Four-Rule Quadratic Left-Additive Doubling Equivalence and Barrier -/

inductive QuadRule where | r30 | r120 | r180 | r210

def quadF : QuadRule → Bool → Bool → Bool
  | .r30, c, r => c || r
  | .r120, c, r => c && r
  | .r180, c, r => c && !r
  | .r210, c, r => !c && r

def quadStep (q : QuadRule) (l c r : Bool) : Bool := xor l (quadF q c r)

def quadFlip : QuadRule → Bool
  | .r30 => true
  | .r120 => false
  | .r180 => true
  | .r210 => false

def ecaRuleBit (ruleId : Nat) (l c r : Bool) : Bool :=
  ruleId.testBit ((if l then 4 else 0) + (if c then 2 else 0) + (if r then 1 else 0))

def quadId : QuadRule → Nat
  | .r30 => 30 | .r120 => 120 | .r180 => 180 | .r210 => 210

/-- **Four-Rule Doubling Equivalence (`four_rule_doubling_equivalence`):**
All four quadratic left-additive rules `{30, 120, 180, 210}` match their Wolfram ECA code tables
and obey the same `Δ^H` anti-period/period transfer law:
`quadF q (!u) v ^^ quadF q u v = xor (quadFlip q) v`. -/
theorem four_rule_doubling_equivalence :
    (∀ q l c r, quadStep q l c r = ecaRuleBit (quadId q) l c r) ∧
    (∀ (q : QuadRule) (H : Nat) (u v : Nat → Bool),
      AntiPeriod H u → Period H v →
      ∀ t, xor (quadF q (u (t + H)) (v (t + H))) (quadF q (u t) (v t)) = xor (quadFlip q) (v t)) := by
  refine ⟨?_, ?_⟩
  · intro q l c r
    cases q <;> cases l <;> cases c <;> cases r <;> decide
  · intro q H u v hu hv t
    rw [hu t, hv t]
    cases q <;> cases u t <;> cases v t <;> decide

/-- General Rule-120 / Rule-210 / Rule-90 bi-infinite evolution from initial configuration `init`. -/
def ruleEvol (f : Bool → Bool → Bool) (init : Int → Bool) : Nat → Int → Bool
  | 0, x => init x
  | t + 1, x => xor (ruleEvol f init t (x - 1)) (f (ruleEvol f init t x) (ruleEvol f init t (x + 1)))

/-- **Rule 120 `11` finite-seed constant-center control:**
From 2-bit seed `11` (`x = 0, 1`), `col 0` stays `true` at `t = 0, 1, 2` and vanishes
identically (`false`) for all `t ≥ 3`. -/
theorem rule120_seed11_control :
    let init11 : Int → Bool := fun x => decide (x = 0 ∨ x = 1)
    let g := ruleEvol (quadF .r120) init11
    (g 0 0 = true ∧ g 1 0 = true ∧ g 2 0 = true) ∧
    (∀ t, 3 ≤ t → g t 0 = false) := by
  let init11 : Int → Bool := fun x => decide (x = 0 ∨ x = 1)
  have hneg : ∀ t : Nat, ∀ x : Int, x < 0 → ruleEvol (quadF .r120) init11 t x = false := by
    intro t
    induction t with
    | zero => intro x hx; simp [ruleEvol, init11]; omega
    | succ t ih =>
      intro x hx
      simp [ruleEvol, quadF, ih (x - 1) (by omega), ih x hx]
  have ht3 : ruleEvol (quadF .r120) init11 3 0 = false := by decide
  refine ⟨⟨rfl, by decide, by decide⟩, ?_⟩
  intro t ht
  obtain ⟨k, hk⟩ : ∃ k : Nat, t = k + 3 := ⟨t - 3, by omega⟩
  clear ht
  subst hk
  induction k with
  | zero => exact ht3
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega]
    change xor (ruleEvol (quadF .r120) init11 (k + 3) (0 - 1))
      (quadF .r120 (ruleEvol (quadF .r120) init11 (k + 3) 0)
        (ruleEvol (quadF .r120) init11 (k + 3) (0 + 1))) = false
    rw [show (0 : Int) - 1 = -1 by omega, hneg (k + 3) (-1) (by omega), ih]
    rfl

/-- **Quadratic Left-Additive Doubling Barrier (`quad_doubling_barrier`):**
Combines `four_rule_doubling_equivalence` with `rule120_seed11_control` and
`Rule30Realization.center210`: all four quadratic left-additive rules `{30, 120, 180, 210}` obey
the same `Δ^H` anti-period/period transfer law as `Rule30RightEdgeDoublingParity`, yet both
Rule 120 (from seed `11`) and Rule 210 (from the singleton seed, via `Rule30Realization.center210`)
have eventually constant white center columns. -/
theorem quad_doubling_barrier :
    (∀ (q : QuadRule) (H : Nat) (u v : Nat → Bool),
      AntiPeriod H u → Period H v →
      ∀ t, xor (quadF q (u (t + H)) (v (t + H))) (quadF q (u t) (v t)) = xor (quadFlip q) (v t)) ∧
    (∀ t, 3 ≤ t → ruleEvol (quadF .r120) (fun x => decide (x = 0 ∨ x = 1)) t 0 = false) ∧
    (∀ t, Rule30Realization.run Rule30Realization.g210 (t + 1) 0 = false) :=
  ⟨four_rule_doubling_equivalence.2, rule120_seed11_control.2, Rule30Realization.center210⟩

/-! ## Part 3: Bilinear High-Band Recurrence and Rule-60 Frobenius Defect Identity -/

/-- **Bilinear High-Band Recurrence (`high_band_recurrence`):**
Exact bilinear degree-2 high-band difference identity at offset `H`:
`H₀(t+1) ^^ H₀(t) = (H₁(t) && !L₂(t)) ^^ (H₂(t) && !L₁(t)) ^^ (H₁(t) && H₂(t))`. -/
theorem high_band_recurrence (r0 r1 r2 : Nat → Bool)
    (hstep : ∀ t, r0 (t + 1) = xor (r0 t) (r1 t || r2 t)) (H t : Nat) :
    let H0 := fun s => xor (r0 (s + H)) (r0 s)
    let H1 := fun s => xor (r1 (s + H)) (r1 s)
    let H2 := fun s => xor (r2 (s + H)) (r2 s)
    xor (H0 (t + 1)) (H0 t) =
      xor (xor (H1 t && !(r2 t)) (H2 t && !(r1 t))) (H1 t && H2 t) := by
  dsimp only
  have h1 := hstep t
  have h2 := hstep (t + H)
  rw [show t + 1 + H = (t + H) + 1 by omega, h2, h1]
  cases r0 (t + H) <;> cases r0 t <;> cases r1 (t + H) <;> cases r1 t <;>
    cases r2 (t + H) <;> cases r2 t <;> rfl


/-- Rule-60 defect term `(!evol x t p) && evol x t (p + 1)` turning Rule 30 into Rule 60 + defect. -/
def defect30 (x : Int → Bool) (t : Nat) (p : Int) : Bool :=
  (!evol x t p) && evol x t (p + 1)

/-- **Rule-60 Frobenius Defect Identity (`rule60_frobenius_identity`):**
For every initial configuration `x : Int → Bool`, dyadic height `2 ^ e`, start row `A`, and
column `p`: `evol x (A + 2^e) p = evol x A p ^^ evol x A (p - 2^e) ^^ ⊕_{s,k < 2^e, s&k=0} defect30 x (A+s) (p-k)`. -/
theorem rule60_frobenius_identity (x : Int → Bool) :
    ∀ e : Nat, ∀ A : Nat, ∀ p : Int,
      evol x (A + 2 ^ e) p =
        xor (evol x A p) (xor (evol x A (p - ↑(2 ^ e)))
          (xorRange (2 ^ e) fun s =>
            xorRange (2 ^ e) fun k =>
              if (s &&& k) = 0 then defect30 x (A + s) (p - ↑k) else false))
  | 0, A, p => by
    rw [show (p - ↑(2 ^ 0) : Int) = p - 1 by simp]
    simp only [Nat.pow_zero, xorRange, Bool.false_xor, Nat.and_self, ↓reduceIte, Nat.add_zero]
    rw [show (p - ↑(0 : Nat) : Int) = p by simp]
    show Rule30Jen.rule (evol x A (p - 1)) (evol x A p) (evol x A (p + 1)) = _
    unfold Rule30Jen.rule defect30
    cases evol x A (p - 1) <;> cases evol x A p <;> cases evol x A (p + 1) <;> rfl
  | e + 1, A, p => by
    let H := 2 ^ e
    have hH2 : (2 ^ (e + 1) : Nat) = 2 * H := by
      change 2 ^ (e + 1) = 2 * 2 ^ e
      rw [Nat.pow_succ, Nat.mul_comm]
    have ihA := rule60_frobenius_identity x e (A + 2 ^ e) p
    have ihB := rule60_frobenius_identity x e A p
    have ihC := rule60_frobenius_identity x e A (p - ↑(2 ^ e))
    have hLHS : evol x (A + 2 ^ (e + 1)) p = evol x ((A + 2 ^ e) + 2 ^ e) p := by
      congr 1; omega
    rw [hLHS, ihA, ihB, ihC]
    let Q := fun (p0 : Int) (A0 s k : Nat) =>
      if (s &&& k) = 0 then defect30 x (A0 + s) (p0 - ↑k) else false
    have hquad :
        xor (xorRange H fun s => xorRange H fun k => Q p (A + H) s k)
          (xor (xorRange H fun s => xorRange H fun k => Q p A s k)
               (xorRange H fun s => xorRange H fun k => Q (p - ↑H) A s k)) =
          xorRange (2 ^ (e + 1)) (fun s =>
            xorRange (2 ^ (e + 1)) fun k => Q p A s k) := by
      rw [hH2, xorRange_split H]
      have h00 : ∀ s < H,
          xorRange (2 * H) (fun k => Q p A s k) =
            xor (xorRange H fun k => Q p A s k) (xorRange H fun k => Q (p - ↑H) A s k) := by
        intro s hs
        rw [xorRange_split H]
        congr 1
        apply xorRange_congr
        intro k hk
        have hs_lt : s < 2 ^ e := hs
        have hk_lt : k < 2 ^ e := hk
        have hand : ((s &&& (2 ^ e + k)) = 0) ↔ ((s &&& k) = 0) := by
          constructor <;> intro h <;> apply Nat.eq_of_testBit_eq <;> intro i
          · by_cases hi : i < e
            · have hi0 := congrArg (fun z => z.testBit i) h
              rw [Nat.testBit_and, testBit_add_pow2_lt hk_lt hi] at hi0
              simpa [Nat.testBit_and] using hi0
            · have hsF : s.testBit i = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs_lt (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [Nat.testBit_and, hsF]
          · by_cases hi : i < e
            · have hi0 := congrArg (fun z => z.testBit i) h
              rw [Nat.testBit_and] at hi0
              simpa [Nat.testBit_and, testBit_add_pow2_lt hk_lt hi] using hi0
            · have hsF : s.testBit i = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs_lt (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [Nat.testBit_and, hsF]
        simp only [Q, show p - ↑(H + k) = (p - ↑H) - ↑k by omega]
        by_cases hk0 : (s &&& k) = 0
        · have hk1 : (s &&& (H + k)) = 0 := hand.mpr hk0
          simp [hk0, hk1]
        · have hk1 : (s &&& (H + k)) ≠ 0 := fun hp => hk0 (hand.mp hp)
          simp [hk0, hk1]
      have h10 : ∀ s < H,
          xorRange (2 * H) (fun k => Q p A (H + s) k) =
            xorRange H (fun k => Q p (A + H) s k) := by
        intro s hs
        rw [xorRange_split H]
        have hdrop : xorRange H (fun k => Q p A (H + s) (H + k)) = false := by
          have hcongr : ∀ k < H, Q p A (H + s) (H + k) = false := by
            intro k hk
            have hs_lt : s < 2 ^ e := hs
            have hk_lt : k < 2 ^ e := hk
            have hne : ((2 ^ e + s) &&& (2 ^ e + k)) ≠ 0 := by
              intro hz
              have hbit := congrArg (fun z => z.testBit e) hz
              rw [Nat.testBit_and, testBit_add_pow2_ge hs_lt (Nat.le_refl e),
                testBit_add_pow2_ge hk_lt (Nat.le_refl e)] at hbit
              simp at hbit
            simp [Q, H, hne]
          rw [xorRange_congr hcongr, xorRange_false]
        rw [hdrop, Bool.xor_false]
        apply xorRange_congr
        intro k hk
        have hs_lt : s < 2 ^ e := hs
        have hk_lt : k < 2 ^ e := hk
        have hand : (((2 ^ e + s) &&& k) = 0) ↔ ((s &&& k) = 0) := by
          constructor <;> intro h <;> apply Nat.eq_of_testBit_eq <;> intro i
          · by_cases hi : i < e
            · have hi0 := congrArg (fun z => z.testBit i) h
              rw [Nat.testBit_and, testBit_add_pow2_lt hs_lt hi] at hi0
              simpa [Nat.testBit_and] using hi0
            · have hkF : k.testBit i = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [Nat.testBit_and, hkF]
          · by_cases hi : i < e
            · have hi0 := congrArg (fun z => z.testBit i) h
              rw [Nat.testBit_and] at hi0
              simpa [Nat.testBit_and, testBit_add_pow2_lt hs_lt hi] using hi0
            · have hkF : k.testBit i = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide) (by omega)))
              simp [Nat.testBit_and, hkF]
        simp only [Q, show A + (H + s) = (A + H) + s by omega]
        by_cases hk0 : (s &&& k) = 0
        · have hk1 : ((H + s) &&& k) = 0 := hand.mpr hk0
          simp [hk0, hk1]
        · have hk1 : ((H + s) &&& k) ≠ 0 := fun hp => hk0 (hand.mp hp)
          simp [hk0, hk1]
      rw [xorRange_congr h00, xorRange_congr h10, xorRange_xor]
      cases (xorRange H fun s => xorRange H fun k => Q p (A + H) s k) <;>
        cases (xorRange H fun s => xorRange H fun k => Q p A s k) <;>
        cases (xorRange H fun s => xorRange H fun k => Q (p - ↑H) A s k) <;> rfl
    have hshift : (p - ↑H - ↑H) = p - ↑(2 ^ (e + 1)) := by
      have : (2 : Int) ^ (e + 1) = (2 : Int) ^ e + (2 : Int) ^ e := by
        rw [Int.pow_succ]; omega
      change p - (2 : Int) ^ e - (2 : Int) ^ e = p - (2 : Int) ^ (e + 1)
      omega
    rw [← hshift]
    change xor (xor (evol x A p) (xor (evol x A (p - ↑H))
          (xorRange H fun s => xorRange H fun k => Q p A s k)))
        (xor (xor (evol x A (p - ↑H)) (xor (evol x A (p - ↑H - ↑H))
          (xorRange H fun s => xorRange H fun k => Q (p - ↑H) A s k)))
          (xorRange H fun s => xorRange H fun k => Q p (A + H) s k)) =
      xor (evol x A p) (xor (evol x A (p - ↑H - ↑H))
        (xorRange (2 ^ (e + 1)) fun s => xorRange (2 ^ (e + 1)) fun k => Q p A s k))
    rw [← hquad]
    cases evol x A p <;> cases evol x A (p - ↑H) <;> cases evol x A (p - ↑H - ↑H) <;>
      cases (xorRange H fun s => xorRange H fun k => Q p (A + H) s k) <;>
      cases (xorRange H fun s => xorRange H fun k => Q p A s k) <;>
      cases (xorRange H fun s => xorRange H fun k => Q (p - ↑H) A s k) <;> rfl

def F30_raw (Y c : Nat) : Nat := (Y >>> 1) ^^^ (Y ||| ((Y <<< 1) ||| c))
def F90_raw (Y c : Nat) : Nat := (Y >>> 1) ^^^ ((Y <<< 1) ||| c)
def F150_raw (Y c : Nat) : Nat := (Y >>> 1) ^^^ Y ^^^ ((Y <<< 1) ||| c)
def Q_raw (Y c : Nat) : Nat := Y &&& ((Y <<< 1) ||| c)
def F210_raw (Y c : Nat) : Nat := (Y >>> 1) ^^^ (((Y <<< 1) ||| c) ^^^ Q_raw Y c)
def B_pair (U V : Nat) : Nat := (U &&& (V <<< 1)) ^^^ (V &&& (U <<< 1))
def aLin (Y : Nat) : Nat := (Y >>> 1) ^^^ Y ^^^ (Y <<< 1)

private theorem testBit_shiftLeft1 (Y i : Nat) :
    (Y <<< 1).testBit i = if i = 0 then false else Y.testBit (i - 1) := by
  rw [Nat.testBit_shiftLeft]
  cases i with
  | zero => simp
  | succ i' => simp [show 1 ≤ i' + 1 by omega]

private theorem testBit_shiftLeft1_or (Y c : Nat) (hc : c < 2) (i : Nat) :
    ((Y <<< 1) ||| c).testBit i = if i = 0 then c.testBit 0 else Y.testBit (i - 1) := by
  rw [Nat.testBit_or, testBit_shiftLeft1]
  cases i with
  | zero => simp
  | succ i' =>
    have hcF : c.testBit (i' + 1) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ i' + 1)))
    simp [hcF]

private theorem testBit_F30_raw (Y c : Nat) (hc : c < 2) (i : Nat) :
    (F30_raw Y c).testBit i =
      xor (Y.testBit (i + 1)) (Y.testBit i || (if i = 0 then c.testBit 0 else Y.testBit (i - 1))) := by
  unfold F30_raw
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, testBit_shiftLeft1_or Y c hc,
    Nat.add_comm i 1]

private theorem testBit_F90_raw (Y c : Nat) (hc : c < 2) (i : Nat) :
    (F90_raw Y c).testBit i =
      xor (Y.testBit (i + 1)) (if i = 0 then c.testBit 0 else Y.testBit (i - 1)) := by
  unfold F90_raw
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, testBit_shiftLeft1_or Y c hc, Nat.add_comm i 1]

private theorem testBit_F150_raw (Y c : Nat) (hc : c < 2) (i : Nat) :
    (F150_raw Y c).testBit i =
      xor (xor (Y.testBit (i + 1)) (Y.testBit i)) (if i = 0 then c.testBit 0 else Y.testBit (i - 1)) := by
  unfold F150_raw
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftRight, testBit_shiftLeft1_or Y c hc,
    Nat.add_comm i 1]

private theorem testBit_B_pair (U V i : Nat) :
    (B_pair U V).testBit i =
      if i = 0 then false else xor (U.testBit i && V.testBit (i - 1)) (V.testBit i && U.testBit (i - 1)) := by
  unfold B_pair
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, testBit_shiftLeft1, testBit_shiftLeft1]
  cases i <;> simp


/-! ## Part 4: Exact 2-Cube Polarization Identity and Linear / Rule-210 Collapse -/

private theorem cube_linear_shift :
    ∀ a d e m x0 x1 x2 x3 : Bool,
      xor (xor (xor (xor a x0) (xor (xor a d) x1)) (xor (xor a e) x2))
          (xor (xor (xor (xor a d) e) m) x3) =
        xor m (xor (xor (xor x0 x1) x2) x3) := by
  decide

private theorem rhs_reassoc :
    ∀ b1 lm nlm b2 : Bool,
      xor (xor b1 (xor lm nlm)) b2 = xor lm (xor (xor b1 nlm) b2) := by
  decide

private theorem or_cube_bool_id :
    ∀ a0 a1 d0 d1 e0 e1 m0 m1 : Bool,
      xor (xor (xor (a1 || a0) ((xor a1 d1) || (xor a0 d0)))
               ((xor a1 e1) || (xor a0 e0)))
          ((xor (xor (xor a1 d1) e1) m1) || (xor (xor (xor a0 d0) e0) m0)) =
      xor (xor (xor ((d1 && e0) != (e1 && d0)) (m1 || m0))
               ((xor (xor a1 d1) e1) && m0))
          (m1 && (xor (xor a0 d0) e0)) := by
  decide

private theorem two_cube_F30_raw (A d e M : Nat) :
    F30_raw A 0 ^^^ F30_raw (A ^^^ d) 0 ^^^ F30_raw (A ^^^ e) 0 ^^^ F30_raw (A ^^^ d ^^^ e ^^^ M) 0 =
      B_pair d e ^^^ F30_raw M 0 ^^^ B_pair (A ^^^ d ^^^ e) M := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, testBit_F30_raw _ 0 (by decide), testBit_B_pair]
  cases i with
  | zero =>
    simp only [↓reduceIte, Bool.false_xor]
    have hz : (0 : Nat).testBit 0 = false := rfl
    rw [hz]
    simp only [Bool.or_false]
    rw [cube_linear_shift]
    have h0_bool : ∀ a0 d0 e0 m0 : Bool,
        xor (xor (xor a0 (xor a0 d0)) (xor a0 e0)) (xor (xor (xor a0 d0) e0) m0) = m0 := by
      decide
    rw [h0_bool]
    simp only [Bool.xor_false]
  | succ i' =>
    have hne : i' + 1 ≠ 0 := by omega
    simp only [hne, ↓reduceIte, show i' + 1 - 1 = i' by omega]
    rw [cube_linear_shift, rhs_reassoc]
    have hr := or_cube_bool_id
      (A.testBit i') (A.testBit (i' + 1))
      (d.testBit i') (d.testBit (i' + 1))
      (e.testBit i') (e.testBit (i' + 1))
      (M.testBit i') (M.testBit (i' + 1))
    refine congrArg (xor (M.testBit (i' + 1 + 1))) ?_
    simpa [Bool.xor_assoc] using hr

private theorem f90_xor (X Y : Nat) :
    F90_raw (X ^^^ Y) 0 = F90_raw X 0 ^^^ F90_raw Y 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_F90_raw _ 0 (by decide), testBit_F90_raw _ 0 (by decide),
    testBit_F90_raw _ 0 (by decide)]
  cases i with
  | zero => simp [Nat.testBit_xor]
  | succ i' =>
    simp only [show i' + 1 ≠ 0 by omega, ↓reduceIte, Nat.testBit_xor]
    cases X.testBit (i' + 1 + 1) <;> cases Y.testBit (i' + 1 + 1) <;>
      cases X.testBit (i' + 1 - 1) <;> cases Y.testBit (i' + 1 - 1) <;> rfl

private theorem f150_xor (X Y : Nat) :
    F150_raw (X ^^^ Y) 0 = F150_raw X 0 ^^^ F150_raw Y 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_F150_raw _ 0 (by decide), testBit_F150_raw _ 0 (by decide),
    testBit_F150_raw _ 0 (by decide)]
  cases i with
  | zero =>
    simp only [↓reduceIte, Nat.testBit_xor]
    rw [show (0 : Nat).testBit 0 = false from rfl]
    cases X.testBit 1 <;> cases Y.testBit 1 <;> cases X.testBit 0 <;> cases Y.testBit 0 <;> rfl
  | succ i' =>
    simp only [show i' + 1 ≠ 0 by omega, ↓reduceIte, Nat.testBit_xor]
    cases X.testBit (i' + 1 + 1) <;> cases Y.testBit (i' + 1 + 1) <;>
      cases X.testBit (i' + 1) <;> cases Y.testBit (i' + 1) <;>
      cases X.testBit (i' + 1 - 1) <;> cases Y.testBit (i' + 1 - 1) <;> rfl

private theorem f210_eq_f90_of_Q_zero (Y c : Nat) (hQ : Q_raw Y c = 0) :
    F210_raw Y c = F90_raw Y c := by
  unfold F210_raw F90_raw
  rw [hQ, Nat.xor_zero]

/-- **2-Cube Polarization Identity (`two_cube_polarization_identity`):** Exact unconditional
bitwise 2-cube polarization identity on `F30_raw`, exact linear additivity of `F90_raw` and
`F150_raw`, and `Q_raw = 0` collapse of `F210_raw` to `F90_raw`. -/
theorem two_cube_polarization_identity :
    (∀ A d e M : Nat,
      F30_raw A 0 ^^^ F30_raw (A ^^^ d) 0 ^^^ F30_raw (A ^^^ e) 0 ^^^ F30_raw (A ^^^ d ^^^ e ^^^ M) 0 =
        B_pair d e ^^^ F30_raw M 0 ^^^ B_pair (A ^^^ d ^^^ e) M) ∧
    (∀ X Y : Nat, F90_raw (X ^^^ Y) 0 = F90_raw X 0 ^^^ F90_raw Y 0) ∧
    (∀ X Y : Nat, F150_raw (X ^^^ Y) 0 = F150_raw X 0 ^^^ F150_raw Y 0) ∧
    (∀ Y c : Nat, Q_raw Y c = 0 → F210_raw Y c = F90_raw Y c) :=
  ⟨two_cube_F30_raw, f90_xor, f150_xor, f210_eq_f90_of_Q_zero⟩

/-! ## Part 5: Exact `GF(4)` Bulk Annihilation (`Φ(A_lin Z) = ω^2 * Z[0]`) -/

def gf4Add (p q : Bool × Bool) : Bool × Bool := (xor p.1 q.1, xor p.2 q.2)
def gf4MulW (p : Bool × Bool) : Bool × Bool := (p.2, xor p.1 p.2)
def gf4MulW2 (p : Bool × Bool) : Bool × Bool := (xor p.1 p.2, p.1)

def gf4Basis (j : Nat) : Bool × Bool :=
  match j % 3 with
  | 0 => (true, false)
  | 1 => (false, true)
  | _ => (true, true)

def phiGF4 : Nat → Nat → Bool × Bool
  | 0, _ => (false, false)
  | N + 1, Z => gf4Add (phiGF4 N Z) (if Z.testBit N then gf4Basis N else (false, false))

private theorem gf4Add_zero_right (p : Bool × Bool) : gf4Add p (false, false) = p := by
  cases p; simp [gf4Add]

private theorem gf4Add_zero_left (p : Bool × Bool) : gf4Add (false, false) p = p := by
  cases p; simp [gf4Add]

private theorem gf4MulW_add (p q : Bool × Bool) :
    gf4MulW (gf4Add p q) = gf4Add (gf4MulW p) (gf4MulW q) := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem gf4MulW2_add (p q : Bool × Bool) :
    gf4MulW2 (gf4Add p q) = gf4Add (gf4MulW2 p) (gf4MulW2 q) := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem gf4MulW_basis (j : Nat) : gf4MulW (gf4Basis j) = gf4Basis (j + 1) := by
  unfold gf4Basis gf4MulW
  have hm : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hm with h | h | h
  · have h1 : (j + 1) % 3 = 1 := by omega
    simp [h, h1]
  · have h1 : (j + 1) % 3 = 2 := by omega
    simp [h, h1]
  · have h1 : (j + 1) % 3 = 0 := by omega
    simp [h, h1]

private theorem gf4MulW2_basis (j : Nat) : gf4MulW2 (gf4Basis (j + 1)) = gf4Basis j := by
  unfold gf4Basis gf4MulW2
  have hm : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases hm with h | h | h
  · have h1 : (j + 1) % 3 = 1 := by omega
    simp [h, h1]
  · have h1 : (j + 1) % 3 = 2 := by omega
    simp [h, h1]
  · have h1 : (j + 1) % 3 = 0 := by omega
    simp [h, h1]

private theorem phiGF4_xor : ∀ N X Y, phiGF4 N (X ^^^ Y) = gf4Add (phiGF4 N X) (phiGF4 N Y)
  | 0, _, _ => rfl
  | N + 1, X, Y => by
    unfold phiGF4
    rw [phiGF4_xor N X Y, Nat.testBit_xor]
    cases X.testBit N <;> cases Y.testBit N <;>
      rcases phiGF4 N X with ⟨a, b⟩ <;> rcases phiGF4 N Y with ⟨c, d⟩ <;>
      rcases gf4Basis N with ⟨e, f⟩ <;>
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem phiGF4_shiftLeft1 :
    ∀ N Z, phiGF4 (N + 1) (Z <<< 1) = gf4MulW (phiGF4 N Z)
  | 0, Z => by
    simp [phiGF4, gf4MulW, gf4Add]
  | N + 1, Z => by
    have hL : phiGF4 (N + 2) (Z <<< 1) =
        gf4Add (phiGF4 (N + 1) (Z <<< 1)) (if (Z <<< 1).testBit (N + 1) then gf4Basis (N + 1) else (false, false)) := rfl
    have hR : phiGF4 (N + 1) Z =
        gf4Add (phiGF4 N Z) (if Z.testBit N then gf4Basis N else (false, false)) := rfl
    rw [hL, phiGF4_shiftLeft1 N Z, hR, gf4MulW_add, testBit_shiftLeft1]
    simp only [show N + 1 ≠ 0 by omega, ↓reduceIte, show N + 1 - 1 = N by omega]
    cases Z.testBit N
    · simp [gf4MulW]
    · simp [gf4MulW_basis]

private theorem phiGF4_shiftRight_gen :
    ∀ N Z, gf4MulW2 (gf4Add (phiGF4 (N + 1) Z) (Z.testBit 0, false)) = phiGF4 N (Z >>> 1)
  | 0, Z => by
    simp only [phiGF4, gf4Add_zero_left]
    cases h0 : Z.testBit 0 <;> simp [gf4Basis, gf4Add, gf4MulW2]
  | N + 1, Z => by
    have hL : phiGF4 (N + 2) Z =
        gf4Add (phiGF4 (N + 1) Z) (if Z.testBit (N + 1) then gf4Basis (N + 1) else (false, false)) := rfl
    have hR : phiGF4 (N + 1) (Z >>> 1) =
        gf4Add (phiGF4 N (Z >>> 1)) (if (Z >>> 1).testBit N then gf4Basis N else (false, false)) := rfl
    have hre : ∀ p q r : Bool × Bool, gf4Add (gf4Add p q) r = gf4Add (gf4Add p r) q := by
      intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl
    rw [hL, hre, gf4MulW2_add, phiGF4_shiftRight_gen N Z, hR, Nat.testBit_shiftRight, Nat.add_comm N 1]
    cases Z.testBit (1 + N)
    · simp [gf4MulW2]
    · rw [show 1 + N = N + 1 by omega]
      simp [gf4MulW2_basis]

private theorem gf4_bulk_cancel_bool (p : Bool × Bool) (z0 : Bool) :
    gf4Add (gf4Add (gf4MulW2 (gf4Add p (z0, false))) p) (gf4MulW p) = (z0, z0) := by
  rcases p with ⟨c0, c1⟩
  cases c0 <;> cases c1 <;> cases z0 <;> rfl

/-- **Exact `GF(4)` Bulk Annihilation (`gf4_bulk_annihilation`):** For every `N, Z : Nat` with
`Z < 2 ^ N`, `phiGF4 (N + 1) (aLin Z) = (Z.testBit 0, Z.testBit 0)` (`ω^2 * Z[0]`),
annihilating the entire `N`-bit interior bulk. -/
theorem gf4_bulk_annihilation :
    ∀ N Z : Nat, Z < 2 ^ N → phiGF4 (N + 1) (aLin Z) = (Z.testBit 0, Z.testBit 0) := by
  intro N Z hZ
  cases N with
  | zero =>
    have hz0 : Z = 0 := by omega
    subst hz0
    rfl
  | succ N' =>
    unfold aLin
    rw [phiGF4_xor, phiGF4_xor, phiGF4_shiftLeft1]
    have hbitN1 : Z.testBit (N' + 1) = false := Nat.testBit_lt_two_pow hZ
    have hbitN2 : Z.testBit (N' + 2) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hZ (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)))
    have hZ_eq : phiGF4 (N' + 2) Z = phiGF4 (N' + 1) Z := by
      have hd : phiGF4 (N' + 2) Z =
          gf4Add (phiGF4 (N' + 1) Z) (if Z.testBit (N' + 1) then gf4Basis (N' + 1) else (false, false)) := rfl
      rw [hd, hbitN1]
      exact gf4Add_zero_right _
    have hZR_eq : phiGF4 (N' + 2) (Z >>> 1) = phiGF4 (N' + 1) (Z >>> 1) := by
      have hd : phiGF4 (N' + 2) (Z >>> 1) =
          gf4Add (phiGF4 (N' + 1) (Z >>> 1))
            (if (Z >>> 1).testBit (N' + 1) then gf4Basis (N' + 1) else (false, false)) := rfl
      have htb : (Z >>> 1).testBit (N' + 1) = false := by
        rw [Nat.testBit_shiftRight, show 1 + (N' + 1) = N' + 2 by omega]; exact hbitN2
      rw [hd, htb]
      exact gf4Add_zero_right _
    have hZR_eq2 : phiGF4 (N' + 1) (Z >>> 1) = phiGF4 N' (Z >>> 1) := by
      have hd : phiGF4 (N' + 1) (Z >>> 1) =
          gf4Add (phiGF4 N' (Z >>> 1))
            (if (Z >>> 1).testBit N' then gf4Basis N' else (false, false)) := rfl
      have htb : (Z >>> 1).testBit N' = false := by
        rw [Nat.testBit_shiftRight, show 1 + N' = N' + 1 by omega]; exact hbitN1
      rw [hd, htb]
      exact gf4Add_zero_right _
    rw [hZ_eq, hZR_eq, hZR_eq2, ← phiGF4_shiftRight_gen N' Z]
    exact gf4_bulk_cancel_bool (phiGF4 (N' + 1) Z) (Z.testBit 0)

end Ruliology.CellularAutomata.Rule30QuadraticLeftAdditiveControls
