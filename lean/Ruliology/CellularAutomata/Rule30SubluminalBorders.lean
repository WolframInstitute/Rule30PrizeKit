module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Sub-luminal rational-slope worldlines, masked east-slope transfer, and velocity trichotomy

Studies discrete rational-velocity worldlines `x0 + (p * t) / q` (`q > 0`) in Rule 30:

1. Proves the step-shift trichotomy `{-1, 0, +1}`, shift equivariance under `t -> t + k * q`,
   and existence of a non-eastward anchor step in every length-`q` window whenever `-q < p < q`.
2. Proves zero-delay westward period transfer across all `-q < p < q` and masked east-slope
   transfer via `(!W_0) && W_1` whenever `0 <= p < q`.
3. Generalizes adjacent-column aperiodicity (`Rule30Jen`) to every sub-luminal slope `-q < p < q`
   and every initial row with a leftmost black cell.
4. Proves sharpness at both luminal light-cone borders `p = -q` and `p = +q`.
5. Proves super-luminal worldline extinction whenever `p < -q` or `q < p`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SubluminalBorders
set_option autoImplicit false

open Ruliology.CellularAutomata
open Ruliology.CellularAutomata.Rule30Jen
open Ruliology.CellularAutomata.Rule30Prize
open Ruliology.CellularAutomata.Rule30Realization
/-! ### 0. General Initial-Row Evolution, Rational Worldlines, & Floor-Division Algebra -/

def singleSeedRow (x : Int) : Bool := decide (x = 0)

private theorem evol_singleSeed_eq_cell : forall (t : Nat) (x : Int),
    evol singleSeedRow t x = cell t x
  | 0, _ => rfl
  | t + 1, x => by
    dsimp only [evol, cell]
    rw [evol_singleSeed_eq_cell t (x - 1), evol_singleSeed_eq_cell t x, evol_singleSeed_eq_cell t (x + 1)]

private theorem evol_left_step (r0 : Int -> Bool) (t : Nat) (x : Int) :
    evol r0 t (x - 1) = xor (evol r0 (t + 1) x) (evol r0 t x || evol r0 t (x + 1)) := by
  dsimp only [evol, rule]
  cases evol r0 t (x - 1) <;> cases evol r0 t x <;> cases evol r0 t (x + 1) <;> rfl

private theorem natCast_mul_eq : forall a b : Nat, (((a * b : Nat) : Int)) = (a : Int) * (b : Int)
  | 0, _ => by simp
  | a + 1, b => by
    rw [Nat.succ_mul, show (((a * b + b : Nat) : Int)) = (((a * b : Nat) : Int)) + (b : Int) by omega,
        natCast_mul_eq a b, show (((a + 1 : Nat) : Int)) = (a : Int) + 1 by omega, Int.add_mul, Int.one_mul]

def rayPos (p : Int) (q : Nat) (x0 : Int) (t : Nat) : Int :=
  x0 + (p * (t : Int)) / (q : Int)

def worldline (r0 : Int -> Bool) (p : Int) (q : Nat) (x0 : Int) (t : Nat) : Bool :=
  evol r0 t (rayPos p q x0 t)

def cellWorldline (p : Int) (q : Nat) (x0 : Int) (t : Nat) : Bool :=
  cell t (rayPos p q x0 t)

private theorem int_ediv_unique {a b quo rem : Int} (hb : 0 < b)
    (heq : a = b * quo + rem) (hr0 : 0 ≤ rem) (hrb : rem < b) : a / b = quo := by
  have hdm := Int.mul_ediv_add_emod (a) (b)
  have hm0 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
  have hmb : a % b < b := Int.emod_lt_of_pos a hb
  by_cases hlt : a / b < quo
  · have hle : a / b + 1 ≤ quo := by omega
    have hmul : b * (a / b + 1) ≤ b * quo := Int.mul_le_mul_of_nonneg_left hle (by omega)
    rw [Int.mul_add, Int.mul_one] at hmul; omega
  · by_cases hgt : quo < a / b
    · have hle : quo + 1 ≤ a / b := by omega
      have hmul : b * (quo + 1) ≤ b * (a / b) := Int.mul_le_mul_of_nonneg_left hle (by omega)
      rw [Int.mul_add, Int.mul_one] at hmul; omega
    · omega

private theorem int_ediv_mono {a c b : Int} (hb : 0 < b) (hle : a ≤ c) : a / b ≤ c / b := by
  have hda := Int.mul_ediv_add_emod (a) (b)
  have hdc := Int.mul_ediv_add_emod (c) (b)
  have hma : a % b < b := Int.emod_lt_of_pos a hb
  have hmc0 : 0 ≤ c % b := Int.emod_nonneg c (by omega)
  have hmc : c % b < b := Int.emod_lt_of_pos c hb
  by_cases hgt : c / b < a / b
  · have h1 : c / b + 1 ≤ a / b := by omega
    have hmul : b * (c / b + 1) ≤ b * (a / b) := Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have ha0 : 0 ≤ a % b := Int.emod_nonneg a (by omega)
    rw [Int.mul_add, Int.mul_one] at hmul; omega
  · omega

/-! ### 1. Sub-Luminal Step-Shift Trichotomy & Bounded Anchor Window (`-q < p < q`) -/

private theorem rayPos_period_shift (p : Int) (q : Nat) (hq : 0 < q) (x0 : Int) (t k : Nat) :
    rayPos p q x0 (t + k * q) = rayPos p q x0 t + (k : Int) * p := by
  dsimp only [rayPos]
  have hb : 0 < (q : Int) := by omega
  let Q0 := (p * (t : Int)) / (q : Int)
  let R0 := (p * (t : Int)) % (q : Int)
  have hdm : (q : Int) * Q0 + R0 = p * (t : Int) := Int.mul_ediv_add_emod (p * (t : Int)) ((q : Int))
  have hr0 : 0 ≤ R0 := Int.emod_nonneg _ (by omega)
  have hrb : R0 < (q : Int) := Int.emod_lt_of_pos _ hb
  have hexp : p * (((t + k * q : Nat) : Int)) = (q : Int) * (Q0 + (k : Int) * p) + R0 := by
    have hcast : (((t + k * q : Nat) : Int)) = (t : Int) + (k : Int) * (q : Int) := by
      rw [show (((t + k * q : Nat) : Int)) = (t : Int) + (((k * q : Nat) : Int)) by omega, natCast_mul_eq k q]
    rw [hcast, Int.mul_add, ← hdm, Int.mul_add]
    have hcomm : p * ((k : Int) * (q : Int)) = (q : Int) * ((k : Int) * p) := by
      rw [← Int.mul_assoc, Int.mul_comm p (k : Int), Int.mul_assoc, Int.mul_comm p (q : Int), ← Int.mul_assoc, Int.mul_comm (k : Int) (q : Int), Int.mul_assoc]
    rw [hcomm]; omega
  have hediv := int_ediv_unique hb hexp hr0 hrb
  change x0 + (p * (((t + k * q : Nat) : Int))) / (q : Int) = x0 + Q0 + (k : Int) * p
  rw [hediv]; omega

private theorem rayPos_step_trichotomy (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) (t : Nat) :
    let d := rayPos p q x0 (t + 1) - rayPos p q x0 t
    (-1 ≤ d ∧ d ≤ 1) ∧ (0 ≤ p -> (d = 0 ∨ d = 1)) := by
  dsimp only [rayPos]
  have hb : 0 < (q : Int) := by omega
  let Q0 := (p * (t : Int)) / (q : Int)
  let R0 := (p * (t : Int)) % (q : Int)
  have hdm : (q : Int) * Q0 + R0 = p * (t : Int) := Int.mul_ediv_add_emod (p * (t : Int)) ((q : Int))
  have hr0 : 0 ≤ R0 := Int.emod_nonneg _ (by omega)
  have hrb : R0 < (q : Int) := Int.emod_lt_of_pos _ hb
  have hnext : p * (((t + 1 : Nat) : Int)) = (q : Int) * Q0 + (R0 + p) := by
    rw [show (((t + 1 : Nat) : Int)) = (t : Int) + 1 by omega, Int.mul_add, Int.mul_one, ← hdm]; omega
  change (-1 ≤ (x0 + (p * (((t + 1 : Nat) : Int))) / (q : Int)) - (x0 + Q0) ∧
          (x0 + (p * (((t + 1 : Nat) : Int))) / (q : Int)) - (x0 + Q0) ≤ 1) ∧ _
  by_cases hc1 : R0 + p < 0
  · have heq1 : p * (((t + 1 : Nat) : Int)) = (q : Int) * (Q0 - 1) + (R0 + p + (q : Int)) := by
      rw [hnext, Int.mul_sub, Int.mul_one]; omega
    have hd := int_ediv_unique hb heq1 (by omega) (by omega)
    rw [hd]; refine ⟨⟨by omega, by omega⟩, fun _ => by omega⟩
  · by_cases hc2 : R0 + p < (q : Int)
    · have hd := int_ediv_unique hb hnext (by omega) hc2
      rw [hd]; exact ⟨⟨by omega, by omega⟩, fun _ => Or.inl (by omega)⟩
    · have heq3 : p * (((t + 1 : Nat) : Int)) = (q : Int) * (Q0 + 1) + (R0 + p - (q : Int)) := by
        rw [hnext, Int.mul_add, Int.mul_one]; omega
      have hd := int_ediv_unique hb heq3 (by omega) (by omega)
      rw [hd]; exact ⟨⟨by omega, by omega⟩, fun _ => Or.inr (by omega)⟩

/-- Sub-luminal worldline step-shift trichotomy and bounded anchor-window theorem: for every
`q > 0` and `-q < p < q`, shifting time by `k * q` translates `rayPos p q x0` by `k * p`,
each single step shifts `rayPos` by `-1`, `0`, or `+1` (`0` or `+1` when `0 <= p`), and every
time window `[t, t + q)` contains at least one non-eastward anchor step `rayPos (s + 1) <= rayPos s`. -/
theorem subluminal_ray_shift_and_anchor_window (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) :
    (forall t k : Nat, rayPos p q x0 (t + k * q) = rayPos p q x0 t + (k : Int) * p) ∧
    (forall t : Nat, -1 ≤ rayPos p q x0 (t + 1) - rayPos p q x0 t ∧
                     rayPos p q x0 (t + 1) - rayPos p q x0 t ≤ 1) ∧
    (0 ≤ p -> forall t : Nat, rayPos p q x0 (t + 1) = rayPos p q x0 t ∨
                              rayPos p q x0 (t + 1) = rayPos p q x0 t + 1) ∧
    (forall t : Nat, exists s : Nat, t ≤ s ∧ s < t + q ∧ rayPos p q x0 (s + 1) ≤ rayPos p q x0 s) := by
  refine ⟨rayPos_period_shift p q hq x0, fun t => (rayPos_step_trichotomy p q hq hlo hhi x0 t).1,
          fun hp t => ?_, fun t => ?_⟩
  · rcases (rayPos_step_trichotomy p q hq hlo hhi x0 t).2 hp with h0 | h1
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · refine Classical.byContradiction fun hno => ?_
    have hall_gt : forall r : Nat, r < q -> rayPos p q x0 (t + r) + 1 ≤ rayPos p q x0 (t + r + 1) := by
      intro r hr
      by_cases hle : rayPos p q x0 (t + r + 1) ≤ rayPos p q x0 (t + r)
      · exfalso; exact hno ⟨t + r, by omega, by omega, hle⟩
      · omega
    have hsum : forall m : Nat, m ≤ q -> rayPos p q x0 t + (m : Int) ≤ rayPos p q x0 (t + m) := by
      intro m; induction m with
      | zero => intro _; rw [Nat.add_zero]; simp
      | succ m' ihm =>
        intro hm'; have ih := ihm (by omega); have hstep := hall_gt m' (by omega)
        rw [show t + (m' + 1) = t + m' + 1 by omega]; omega
    have hq_le := hsum q (Nat.le_refl q)
    have hsh := rayPos_period_shift p q hq x0 t 1
    rw [Nat.one_mul, Int.ofNat_one, Int.one_mul] at hsh
    omega

/-! ### 2. Zero-Delay Westward Period Transfer & Masked East-Slope Channel -/

private theorem west_one_period_transfer (r0 : Int -> Bool) (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) (T0 k : Nat)
    (hW0 : forall t : Nat, T0 ≤ t -> worldline r0 p q x0 (t + k * q) = worldline r0 p q x0 t)
    (hW1 : forall t : Nat, T0 ≤ t -> worldline r0 p q (x0 + 1) (t + k * q) = worldline r0 p q (x0 + 1) t) :
    forall t : Nat, T0 ≤ t -> worldline r0 p q (x0 - 1) (t + k * q) = worldline r0 p q (x0 - 1) t := by
  let M := k * q
  have hpos_sh : forall (c : Int) (s : Nat), rayPos p q (x0 + c) s = rayPos p q x0 s + c := by
    intro c s; dsimp only [rayPos]; omega
  have hpos_sub : forall s : Nat, rayPos p q (x0 - 1) s = rayPos p q x0 s - 1 := by
    intro s; dsimp only [rayPos]; omega
  have hdX_per : forall s : Nat, rayPos p q x0 (s + M + 1) - rayPos p q x0 (s + M) = rayPos p q x0 (s + 1) - rayPos p q x0 s := by
    intro s
    have h1 := rayPos_period_shift p q hq x0 s k
    have h2 := rayPos_period_shift p q hq x0 (s + 1) k
    rw [show s + 1 + k * q = s + M + 1 by dsimp only [M]; omega] at h2
    change rayPos p q x0 (s + M + 1) - rayPos p q x0 (s + k * q) = _; omega
  have h_anchor : forall s : Nat, T0 ≤ s -> rayPos p q x0 (s + 1) ≤ rayPos p q x0 s ->
      worldline r0 p q (x0 - 1) (s + M) = worldline r0 p q (x0 - 1) s := by
    intro s hs hstep_le
    have htri := (rayPos_step_trichotomy p q hq hlo hhi x0 s).1
    dsimp only [worldline]; rw [hpos_sub (s + M), hpos_sub s]
    rw [evol_left_step r0 (s + M) (rayPos p q x0 (s + M)), evol_left_step r0 s (rayPos p q x0 s)]
    have heq_w0 : evol r0 (s + M) (rayPos p q x0 (s + M)) = evol r0 s (rayPos p q x0 s) := hW0 s hs
    have heq_w1 : evol r0 (s + M) (rayPos p q x0 (s + M) + 1) = evol r0 s (rayPos p q x0 s + 1) := by
      rw [← hpos_sh 1 (s + M), ← hpos_sh 1 s]; exact hW1 s hs
    by_cases h0 : rayPos p q x0 (s + 1) = rayPos p q x0 s
    · have h0M : rayPos p q x0 (s + M + 1) = rayPos p q x0 (s + M) := by have := hdX_per s; omega
      have htop : evol r0 (s + M + 1) (rayPos p q x0 (s + M)) = evol r0 (s + 1) (rayPos p q x0 s) := by
        rw [← h0M, ← h0, show s + M + 1 = (s + 1) + M by omega]; exact hW0 (s + 1) (by omega)
      rw [htop, heq_w0, heq_w1]
    · have hm1 : rayPos p q x0 s = rayPos p q x0 (s + 1) + 1 := by omega
      have hm1M : rayPos p q x0 (s + M) = rayPos p q x0 (s + M + 1) + 1 := by have := hdX_per s; omega
      have htop : evol r0 (s + M + 1) (rayPos p q x0 (s + M)) = evol r0 (s + 1) (rayPos p q x0 s) := by
        rw [hm1M, hm1, ← hpos_sh 1 (s + M + 1), ← hpos_sh 1 (s + 1), show s + M + 1 = (s + 1) + M by omega]
        exact hW1 (s + 1) (by omega)
      rw [htop, heq_w0, heq_w1]
  have h_back : forall (dist s : Nat), T0 ≤ s ->
      rayPos p q x0 (s + dist + 1) ≤ rayPos p q x0 (s + dist) ->
      worldline r0 p q (x0 - 1) (s + M) = worldline r0 p q (x0 - 1) s := by
    intro dist; induction dist with
    | zero => intro s hs hle; simp only [Nat.add_zero] at hle; exact h_anchor s hs hle
    | succ d' ihd =>
      intro s hs hle
      by_cases hnow : rayPos p q x0 (s + 1) ≤ rayPos p q x0 s
      · exact h_anchor s hs hnow
      · have htri := (rayPos_step_trichotomy p q hq hlo hhi x0 s).1
        have hjmp : rayPos p q x0 s = rayPos p q (x0 - 1) (s + 1) := by rw [hpos_sub (s + 1)]; omega
        have hjmpM : rayPos p q x0 (s + M) = rayPos p q (x0 - 1) (s + M + 1) := by
          rw [hpos_sub (s + M + 1)]; have := hdX_per s; omega
        have hnext_per := ihd (s + 1) (by omega) (by rwa [show s + 1 + d' = s + (d' + 1) by omega])
        dsimp only [worldline] at hnext_per ⊢
        rw [hpos_sub (s + M), hpos_sub s,
            evol_left_step r0 (s + M) (rayPos p q x0 (s + M)),
            evol_left_step r0 s (rayPos p q x0 s)]
        have htop : evol r0 (s + M + 1) (rayPos p q x0 (s + M)) = evol r0 (s + 1) (rayPos p q x0 s) := by
          rw [hjmpM, hjmp, show s + M + 1 = (s + 1) + M by omega]; exact hnext_per
        have heq_w0 : evol r0 (s + M) (rayPos p q x0 (s + M)) = evol r0 s (rayPos p q x0 s) := hW0 s hs
        have heq_w1 : evol r0 (s + M) (rayPos p q x0 (s + M) + 1) = evol r0 s (rayPos p q x0 s + 1) := by
          rw [← hpos_sh 1 (s + M), ← hpos_sh 1 s]; exact hW1 s hs
        rw [htop, heq_w0, heq_w1]
  intro t ht
  obtain ⟨s, hts, _, hanch⟩ := (subluminal_ray_shift_and_anchor_window p q hq hlo hhi x0).2.2.2 t
  exact h_back (s - t) t ht (by rwa [show t + (s - t) = s by omega])

private theorem masked_east_one_period_transfer (r0 : Int -> Bool) (p : Int) (q : Nat) (hq : 0 < q)
    (hp0 : 0 ≤ p) (hhi : p < (q : Int)) (x0 : Int) (T0 k : Nat)
    (hW0 : forall t : Nat, T0 ≤ t -> worldline r0 p q x0 (t + k * q) = worldline r0 p q x0 t)
    (hMask : forall t : Nat, T0 ≤ t ->
      ((!worldline r0 p q x0 (t + k * q)) && worldline r0 p q (x0 + 1) (t + k * q)) =
      ((!worldline r0 p q x0 t) && worldline r0 p q (x0 + 1) t)) :
    forall t : Nat, T0 ≤ t -> worldline r0 p q (x0 - 1) (t + k * q) = worldline r0 p q (x0 - 1) t := by
  let M := k * q
  have hlo : -(q : Int) < p := by omega
  have hpos_sh : forall (c : Int) (s : Nat), rayPos p q (x0 + c) s = rayPos p q x0 s + c := by
    intro c s; dsimp only [rayPos]; omega
  have hpos_sub : forall s : Nat, rayPos p q (x0 - 1) s = rayPos p q x0 s - 1 := by
    intro s; dsimp only [rayPos]; omega
  have hdX_per : forall s : Nat, rayPos p q x0 (s + M + 1) - rayPos p q x0 (s + M) = rayPos p q x0 (s + 1) - rayPos p q x0 s := by
    intro s
    have h1 := rayPos_period_shift p q hq x0 s k
    have h2 := rayPos_period_shift p q hq x0 (s + 1) k
    rw [show s + 1 + k * q = s + M + 1 by dsimp only [M]; omega] at h2
    change rayPos p q x0 (s + M + 1) - rayPos p q x0 (s + k * q) = _; omega
  have hor_from_mask : forall s : Nat, T0 ≤ s ->
      (evol r0 (s + M) (rayPos p q x0 (s + M)) || evol r0 (s + M) (rayPos p q x0 (s + M) + 1)) =
      (evol r0 s (rayPos p q x0 s) || evol r0 s (rayPos p q x0 s + 1)) := by
    intro s hs
    have hw0 := hW0 s hs; have hmk := hMask s hs
    dsimp only [worldline] at hw0 hmk
    rw [hpos_sh 1 (s + M), hpos_sh 1 s] at hmk
    have hbool : forall a1 b1 a2 b2 : Bool, a1 = a2 -> ((!a1) && b1) = ((!a2) && b2) -> (a1 || b1) = (a2 || b2) := by
      intro a1 b1 a2 b2 h1 h2; cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp_all
    exact hbool _ _ _ _ hw0 hmk
  have h_back : forall (dist s : Nat), T0 ≤ s ->
      rayPos p q x0 (s + dist + 1) ≤ rayPos p q x0 (s + dist) ->
      worldline r0 p q (x0 - 1) (s + M) = worldline r0 p q (x0 - 1) s := by
    intro dist; induction dist with
    | zero =>
      intro s hs hle; simp only [Nat.add_zero] at hle
      have h01 := (subluminal_ray_shift_and_anchor_window p q hq hlo hhi x0).2.2.1 hp0 s
      have h0 : rayPos p q x0 (s + 1) = rayPos p q x0 s := by rcases h01 with h | h <;> omega
      have h0M : rayPos p q x0 (s + M + 1) = rayPos p q x0 (s + M) := by have := hdX_per s; omega
      dsimp only [worldline]; rw [hpos_sub (s + M), hpos_sub s,
          evol_left_step r0 (s + M) (rayPos p q x0 (s + M)),
          evol_left_step r0 s (rayPos p q x0 s), hor_from_mask s hs]
      have htop : evol r0 (s + M + 1) (rayPos p q x0 (s + M)) = evol r0 (s + 1) (rayPos p q x0 s) := by
        rw [← h0M, ← h0, show s + M + 1 = (s + 1) + M by omega]; exact hW0 (s + 1) (by omega)
      rw [htop]
    | succ d' ihd =>
      intro s hs hle
      have h01 := (subluminal_ray_shift_and_anchor_window p q hq hlo hhi x0).2.2.1 hp0 s
      rcases h01 with h0 | hj
      · have h0M : rayPos p q x0 (s + M + 1) = rayPos p q x0 (s + M) := by have := hdX_per s; omega
        dsimp only [worldline]; rw [hpos_sub (s + M), hpos_sub s,
            evol_left_step r0 (s + M) (rayPos p q x0 (s + M)),
            evol_left_step r0 s (rayPos p q x0 s), hor_from_mask s hs]
        have htop : evol r0 (s + M + 1) (rayPos p q x0 (s + M)) = evol r0 (s + 1) (rayPos p q x0 s) := by
          rw [← h0M, ← h0, show s + M + 1 = (s + 1) + M by omega]; exact hW0 (s + 1) (by omega)
        rw [htop]
      · have hjmp : rayPos p q x0 s = rayPos p q (x0 - 1) (s + 1) := by rw [hpos_sub (s + 1)]; omega
        have hjmpM : rayPos p q x0 (s + M) = rayPos p q (x0 - 1) (s + M + 1) := by
          rw [hpos_sub (s + M + 1)]; have := hdX_per s; omega
        have hnext_per := ihd (s + 1) (by omega) (by rwa [show s + 1 + d' = s + (d' + 1) by omega])
        dsimp only [worldline] at hnext_per ⊢
        rw [hpos_sub (s + M), hpos_sub s,
            evol_left_step r0 (s + M) (rayPos p q x0 (s + M)),
            evol_left_step r0 s (rayPos p q x0 s), hor_from_mask s hs]
        have htop : evol r0 (s + M + 1) (rayPos p q x0 (s + M)) = evol r0 (s + 1) (rayPos p q x0 s) := by
          rw [hjmpM, hjmp, show s + M + 1 = (s + 1) + M by omega]; exact hnext_per
        rw [htop]
  intro t ht
  obtain ⟨s, hts, _, hanch⟩ := (subluminal_ray_shift_and_anchor_window p q hq hlo hhi x0).2.2.2 t
  exact h_back (s - t) t ht (by rwa [show t + (s - t) = s by omega])

/-- Zero-delay westward period transfer for all sub-luminal slopes `-q < p < q` and masked
east-slope transfer for `0 <= p < q`: (1) if `worldline r0 p q x0` and `worldline r0 p q (x0 + 1)`
have period `k * q` from `T0`, then every parallel western worldline `x0 - d` (`d : Nat`) has
period `k * q` from the same `T0`; (2) when `0 <= p < q`, `k * q`-periodicity of `worldline r0 p q x0`
and the masked stream `(!worldline r0 p q x0 t) && worldline r0 p q (x0 + 1) t` already transfers
to `worldline r0 p q (x0 - 1)` from `T0`. -/
theorem subluminal_westward_period_transfer_and_masked_east (r0 : Int -> Bool) (p : Int) (q : Nat)
    (hq : 0 < q) (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) (T0 k : Nat) :
    ((forall t : Nat, T0 ≤ t -> worldline r0 p q x0 (t + k * q) = worldline r0 p q x0 t) ->
     (forall t : Nat, T0 ≤ t -> worldline r0 p q (x0 + 1) (t + k * q) = worldline r0 p q (x0 + 1) t) ->
     forall (d t : Nat), T0 ≤ t -> worldline r0 p q (x0 - (d : Int)) (t + k * q) = worldline r0 p q (x0 - (d : Int)) t) ∧
    (0 ≤ p ->
     (forall t : Nat, T0 ≤ t -> worldline r0 p q x0 (t + k * q) = worldline r0 p q x0 t) ->
     (forall t : Nat, T0 ≤ t ->
       ((!worldline r0 p q x0 (t + k * q)) && worldline r0 p q (x0 + 1) (t + k * q)) =
       ((!worldline r0 p q x0 t) && worldline r0 p q (x0 + 1) t)) ->
     forall t : Nat, T0 ≤ t -> worldline r0 p q (x0 - 1) (t + k * q) = worldline r0 p q (x0 - 1) t) := by
  refine ⟨fun hw0 hw1 d => ?_, fun hp0 hw0 hmk => masked_east_one_period_transfer r0 p q hq hp0 hhi x0 T0 k hw0 hmk⟩
  have hall_d : forall (n : Nat) (y0 : Int),
      (forall t : Nat, T0 ≤ t -> worldline r0 p q y0 (t + k * q) = worldline r0 p q y0 t) ->
      (forall t : Nat, T0 ≤ t -> worldline r0 p q (y0 + 1) (t + k * q) = worldline r0 p q (y0 + 1) t) ->
      forall t : Nat, T0 ≤ t -> worldline r0 p q (y0 - (n : Int)) (t + k * q) = worldline r0 p q (y0 - (n : Int)) t := by
    intro n; induction n with
    | zero => intro y0 hy0 _ t ht; rw [Int.ofNat_zero, Int.sub_zero]; exact hy0 t ht
    | succ n' ihn =>
      intro y0 hy0 hy1 t ht
      have hym1 := west_one_period_transfer r0 p q hq hlo hhi y0 T0 k hy0 hy1
      have hy0_eq : (y0 - 1) + 1 = y0 := by omega
      have hstep := ihn (y0 - 1) hym1 (by rw [hy0_eq]; exact hy0) t ht
      have hsub : y0 - (((n' + 1 : Nat) : Int)) = (y0 - 1) - (n' : Int) := by omega
      rwa [hsub]
  exact hall_d d x0 hw0 hw1

/-! ### 3. Universal Sub-Luminal Adjacent-Worldline Aperiodicity Theorem -/

def HasLeftmostBlack (r0 : Int -> Bool) (ell : Int) : Prop :=
  r0 ell = true ∧ forall x : Int, x < ell -> r0 x = false

private theorem evol_west_front {r0 : Int -> Bool} {ell : Int} (h : HasLeftmostBlack r0 ell) :
    forall t : Nat, (forall x : Int, x < ell - (t : Int) -> evol r0 t x = false) ∧
                    evol r0 t (ell - (t : Int)) = true
  | 0 => ⟨fun x hx => h.2 x (by omega), by dsimp only [evol]; rw [Int.ofNat_zero, Int.sub_zero]; exact h.1⟩
  | t + 1 => by
    obtain ⟨hvac, hedge⟩ := evol_west_front h t
    refine ⟨fun x hx => ?_, ?_⟩
    · dsimp only [evol]
      rw [hvac (x - 1) (by omega), hvac x (by omega), hvac (x + 1) (by omega)]; rfl
    · dsimp only [evol]
      have hl : evol r0 t (ell - (((t + 1 : Nat) : Int)) - 1) = false := hvac _ (by omega)
      have hc : evol r0 t (ell - (((t + 1 : Nat) : Int))) = false := hvac _ (by omega)
      have hr : evol r0 t (ell - (((t + 1 : Nat) : Int)) + 1) = true := by
        rw [show ell - (((t + 1 : Nat) : Int)) + 1 = ell - (t : Int) by omega]; exact hedge
      rw [hl, hc, hr]; rfl

private theorem periodic_nat_mul {f : Nat -> Bool} {T P : Nat} (hf : forall t, T ≤ t -> f (t + P) = f t) :
    forall (m t : Nat), T ≤ t -> f (t + m * P) = f t
  | 0, t, _ => by rw [Nat.zero_mul, Nat.add_zero]
  | m + 1, t, ht => by
    rw [Nat.succ_mul, ← Nat.add_assoc, hf (t + m * P) (by omega), periodic_nat_mul hf m t ht]

/-- Universal sub-luminal two-worldline aperiodicity theorem: for every initial row `r0` with a
leftmost black cell `ell`, every `q > 0`, every sub-luminal velocity `-q < p < q`, and every
`x0 : Int`, adjacent worldlines `worldline r0 p q x0` and `worldline r0 p q (x0 + 1)` cannot
both be eventually periodic; moreover, when `0 <= p < q`, `worldline r0 p q x0` and the masked
stream `(!worldline r0 p q x0 t) && worldline r0 p q (x0 + 1) t` cannot both be eventually periodic. -/
theorem subluminal_adjacent_worldlines_not_both_periodic (r0 : Int -> Bool) (ell : Int)
    (hlb : HasLeftmostBlack r0 ell) (p : Int) (q : Nat) (hq : 0 < q)
    (hlo : -(q : Int) < p) (hhi : p < (q : Int)) (x0 : Int) :
    ¬ (EventuallyPeriodic (worldline r0 p q x0) ∧ EventuallyPeriodic (worldline r0 p q (x0 + 1))) ∧
    (0 ≤ p -> ¬ (EventuallyPeriodic (worldline r0 p q x0) ∧
                 EventuallyPeriodic (fun t => (!worldline r0 p q x0 t) && worldline r0 p q (x0 + 1) t))) := by
  have hcontra : forall (y0 : Int) (T0 k : Nat), 0 < k ->
      (forall t : Nat, T0 ≤ t -> worldline r0 p q y0 (t + k * q) = worldline r0 p q y0 t) ->
      (forall t : Nat, T0 ≤ t -> worldline r0 p q (y0 + 1) (t + k * q) = worldline r0 p q (y0 + 1) t) ->
      False := by
    intro y0 T0 k hk hw0 hw1
    have hall_d := (subluminal_westward_period_transfer_and_masked_east r0 p q hq hlo hhi y0 T0 k).1 hw0 hw1
    let baseVal : Int := rayPos p q y0 T0 + (T0 : Int)
    let m : Nat := (ell - baseVal).toNat
    let t_star : Nat := T0 + m * q
    have ht_ge : T0 ≤ t_star := by dsimp only [t_star]; omega
    have hpos_end : ell - (((t_star + k * q : Nat) : Int)) ≤ rayPos p q y0 (t_star + k * q) := by
      have hsh : rayPos p q y0 (T0 + (m + k) * q) = rayPos p q y0 T0 + (((m + k : Nat) : Int)) * p :=
        rayPos_period_shift p q hq y0 T0 (m + k)
      have ht_eq : t_star + k * q = T0 + (m + k) * q := by dsimp only [t_star]; rw [Nat.add_mul]; omega
      rw [ht_eq, hsh]
      have hpq_ge1 : 1 ≤ p + (q : Int) := by omega
      have hprod : (((m + k : Nat) : Int)) * 1 ≤ (((m + k : Nat) : Int)) * (p + (q : Int)) :=
        Int.mul_le_mul_of_nonneg_left hpq_ge1 (by omega)
      rw [Int.mul_one, Int.mul_add] at hprod
      have hm_ge : ell - baseVal ≤ (m : Int) := by dsimp only [m]; omega
      dsimp only [baseVal] at hm_ge
      have hcast_end : (((T0 + (m + k) * q : Nat) : Int)) = (T0 : Int) + (((m + k : Nat) : Int)) * (q : Int) := by
        rw [show (((T0 + (m + k) * q : Nat) : Int)) = (T0 : Int) + ((((m + k) * q : Nat) : Int)) by omega, natCast_mul_eq (m + k) q]
      rw [hcast_end]; omega
    let d_int : Int := rayPos p q y0 (t_star + k * q) - (ell - (((t_star + k * q : Nat) : Int)))
    let d : Nat := d_int.toNat
    have hd_eq : (d : Int) = d_int := Int.toNat_of_nonneg (by dsimp only [d_int]; omega)
    have hper := hall_d d t_star ht_ge
    dsimp only [worldline] at hper
    have hpos1 : rayPos p q (y0 - (d : Int)) (t_star + k * q) = ell - (((t_star + k * q : Nat) : Int)) := by
      dsimp only [d_int, rayPos] at hd_eq ⊢; omega
    have hpos0_lt : rayPos p q (y0 - (d : Int)) t_star < ell - (t_star : Int) := by
      have hsh_d := rayPos_period_shift p q hq (y0 - (d : Int)) t_star k
      have hk_pq : 1 ≤ (k : Int) * (p + (q : Int)) := by
        have h1 : (1 : Int) * 1 ≤ (k : Int) * (p + (q : Int)) :=
          Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
        simpa using h1
      rw [Int.mul_add] at hk_pq
      rw [hpos1, show (((t_star + k * q : Nat) : Int)) = (t_star : Int) + (((k * q : Nat) : Int)) by omega, natCast_mul_eq k q] at hsh_d
      omega
    have hv_true : evol r0 (t_star + k * q) (rayPos p q (y0 - (d : Int)) (t_star + k * q)) = true := by
      rw [hpos1]; exact (evol_west_front hlb (t_star + k * q)).2
    have hv_false : evol r0 t_star (rayPos p q (y0 - (d : Int)) t_star) = false :=
      (evol_west_front hlb t_star).1 _ hpos0_lt
    rw [hv_true, hv_false] at hper; nomatch hper
  refine ⟨fun ⟨⟨T0, P0, hP0, hf0⟩, ⟨T1, P1, hP1, hf1⟩⟩ => ?_, fun hp0 ⟨⟨T0, P0, hP0, hf0⟩, ⟨T1, P1, hP1, hmk1⟩⟩ => ?_⟩
  · let k := P0 * P1
    have hk : 0 < k := Nat.mul_pos hP0 hP1
    have hw0 : forall t, (T0 + T1) ≤ t -> worldline r0 p q x0 (t + k * q) = worldline r0 p q x0 t := by
      intro t ht; rw [show k * q = (P1 * q) * P0 by dsimp only [k]; rw [Nat.mul_assoc, Nat.mul_comm P0 (P1 * q), Nat.mul_assoc]]
      exact periodic_nat_mul hf0 (P1 * q) t (by omega)
    have hw1 : forall t, (T0 + T1) ≤ t -> worldline r0 p q (x0 + 1) (t + k * q) = worldline r0 p q (x0 + 1) t := by
      intro t ht; rw [show k * q = (P0 * q) * P1 by dsimp only [k]; rw [Nat.mul_assoc, Nat.mul_comm P1 q, ← Nat.mul_assoc]]
      exact periodic_nat_mul hf1 (P0 * q) t (by omega)
    exact hcontra x0 (T0 + T1) k hk hw0 hw1
  · let k := P0 * P1
    have hk : 0 < k := Nat.mul_pos hP0 hP1
    have hw0 : forall t, (T0 + T1) ≤ t -> worldline r0 p q x0 (t + k * q) = worldline r0 p q x0 t := by
      intro t ht; rw [show k * q = (P1 * q) * P0 by dsimp only [k]; rw [Nat.mul_assoc, Nat.mul_comm P0 (P1 * q), Nat.mul_assoc]]
      exact periodic_nat_mul hf0 (P1 * q) t (by omega)
    have hmk : forall t, (T0 + T1) ≤ t ->
        ((!worldline r0 p q x0 (t + k * q)) && worldline r0 p q (x0 + 1) (t + k * q)) =
        ((!worldline r0 p q x0 t) && worldline r0 p q (x0 + 1) t) := by
      intro t ht; rw [show k * q = (P0 * q) * P1 by dsimp only [k]; rw [Nat.mul_assoc, Nat.mul_comm P1 q, ← Nat.mul_assoc]]
      exact periodic_nat_mul (f := fun s => (!worldline r0 p q x0 s) && worldline r0 p q (x0 + 1) s) hmk1 (P0 * q) t (by omega)
    have hwm1 := masked_east_one_period_transfer r0 p q hq hp0 hhi x0 (T0 + T1) k hw0 hmk
    have hx_add : (x0 - 1) + 1 = x0 := by omega
    exact hcontra (x0 - 1) (T0 + T1) k hk hwm1 (by rw [hx_add]; exact hw0)

/-! ### 4. Sharpness on Both Luminal Light-Cone Borders (`p = -q` and `p = +q`) -/

private theorem evol_east_front : forall t : Nat,
    (forall x : Int, (t : Int) < x -> cell t x = false) ∧ cell t (t : Int) = true
  | 0 => ⟨fun x hx => by dsimp only [cell]; exact decide_eq_false (by omega), rfl⟩
  | t + 1 => by
    obtain ⟨hvac, hedge⟩ := evol_east_front t
    refine ⟨fun x hx => ?_, ?_⟩
    · dsimp only [cell]; rw [hvac (x - 1) (by omega), hvac x (by omega), hvac (x + 1) (by omega)]; rfl
    · dsimp only [cell]
      have hl : cell t (((t + 1 : Nat) : Int) - 1) = true := by
        rw [show (((t + 1 : Nat) : Int) - 1) = (t : Int) by omega]; exact hedge
      have hc : cell t (((t + 1 : Nat) : Int)) = false := hvac _ (by omega)
      have hr : cell t (((t + 1 : Nat) : Int) + 1) = false := hvac _ (by omega)
      rw [hl, hc, hr]; rfl

private theorem cell_west_sub1_true : forall t : Nat, 1 ≤ t -> cell t (-(t : Int) + 1) = true
  | 0, h => by omega
  | 1, _ => rfl
  | t + 2, _ => by
    change rule (cell (t + 1) (-(((t + 2 : Nat) : Int)) + 1 - 1))
                (cell (t + 1) (-(((t + 2 : Nat) : Int)) + 1))
                (cell (t + 1) (-(((t + 2 : Nat) : Int)) + 1 + 1)) = true
    have hl : cell (t + 1) (-(((t + 2 : Nat) : Int)) + 1 - 1) = false := by
      have h := (evol_west_front (r0 := singleSeedRow) (ell := 0) ⟨rfl, fun x hx => decide_eq_false (by omega)⟩ (t + 1)).1 (-(((t + 2 : Nat) : Int)) + 1 - 1) (by omega)
      rwa [evol_singleSeed_eq_cell] at h
    have hc : cell (t + 1) (-(((t + 2 : Nat) : Int)) + 1) = true := by
      rw [show -(((t + 2 : Nat) : Int)) + 1 = -(((t + 1 : Nat) : Int)) by omega]
      exact cell_left_edge (t + 1)
    rw [hl, hc]; dsimp only [rule]; rw [Bool.true_or]; rfl

private theorem cell_east_sub1_alt : forall t : Nat, 1 ≤ t -> cell (t + 1) (((t + 1 : Nat) : Int) - 1) = !cell t ((t : Int) - 1) := by
  intro t _; change rule (cell t (((t + 1 : Nat) : Int) - 1 - 1)) (cell t (((t + 1 : Nat) : Int) - 1)) (cell t (((t + 1 : Nat) : Int) - 1 + 1)) = _
  have hl : (((t + 1 : Nat) : Int) - 1 - 1) = (t : Int) - 1 := by omega
  have hc : cell t (((t + 1 : Nat) : Int) - 1) = true := by
    rw [show (((t + 1 : Nat) : Int) - 1) = (t : Int) by omega]; exact (evol_east_front t).2
  rw [hl, hc]; dsimp only [rule]; rw [Bool.true_or]; cases cell t ((t : Int) - 1) <;> rfl

/-- Sharpness at both luminal light-cone borders `p = -q` and `p = +q`: for every `q > 0`,
both the western boundary pair `(cellWorldline (-q) q 0, cellWorldline (-q) q 1)` and the
eastern boundary pair `(cellWorldline q q (-1), cellWorldline q q 0)` are simultaneously
eventually periodic, showing `-q < p < q` is sharp at both endpoints. -/
theorem luminal_boundary_worldline_periodicity (q : Nat) (hq : 0 < q) :
    (EventuallyPeriodic (cellWorldline (-(q : Int)) q 0) ∧
     EventuallyPeriodic (cellWorldline (-(q : Int)) q 1)) ∧
    (EventuallyPeriodic (cellWorldline (q : Int) q (-1)) ∧
     EventuallyPeriodic (cellWorldline (q : Int) q 0)) := by
  have hdiv_pos : forall t : Nat, ((q : Int) * (t : Int)) / (q : Int) = (t : Int) := by
    intro t; exact int_ediv_unique (rem := 0) (by omega) (by omega) (by omega) (by omega)
  have hdiv_neg : forall t : Nat, (-(q : Int) * (t : Int)) / (q : Int) = -(t : Int) := by
    intro t; exact int_ediv_unique (rem := 0) (by omega) (by rw [Int.neg_mul, ← Int.mul_neg]; omega) (by omega) (by omega)
  refine ⟨⟨⟨0, 1, by omega, fun t _ => ?_⟩, ⟨1, 1, by omega, fun t ht => ?_⟩⟩,
          ⟨⟨1, 2, by omega, fun t ht => ?_⟩, ⟨0, 1, by omega, fun t _ => ?_⟩⟩⟩
  · dsimp only [cellWorldline, rayPos]; rw [hdiv_neg (t + 1), hdiv_neg t, Int.zero_add, Int.zero_add, cell_left_edge, cell_left_edge]
  · dsimp only [cellWorldline, rayPos]; rw [hdiv_neg (t + 1), hdiv_neg t, show 1 + -(((t + 1 : Nat) : Int)) = -(((t + 1 : Nat) : Int)) + 1 by omega, show 1 + -(t : Int) = -(t : Int) + 1 by omega, cell_west_sub1_true (t + 1) (by omega), cell_west_sub1_true t ht]
  · dsimp only [cellWorldline, rayPos]; rw [hdiv_pos (t + 2), hdiv_pos t, show -1 + (((t + 2 : Nat) : Int)) = (((t + 2 : Nat) : Int)) - 1 by omega, show -1 + (t : Int) = (t : Int) - 1 by omega]
    have h1 := cell_east_sub1_alt (t + 1) (by omega)
    have h2 := cell_east_sub1_alt t ht
    rw [show t + 1 + 1 = t + 2 by omega] at h1; rw [h1, h2, Bool.not_not]
  · dsimp only [cellWorldline, rayPos]; rw [hdiv_pos (t + 1), hdiv_pos t, Int.zero_add, Int.zero_add, (evol_east_front (t + 1)).2, (evol_east_front t).2]

/-! ### 5. Super-Luminal Extinction (`|p| > q`) & Complete Three-Zone Velocity Trichotomy -/

/-- Super-luminal worldline extinction and complete three-zone velocity trichotomy: (1) whenever
`p < -q` or `q < p`, every worldline `cellWorldline p q x0` eventually vanishes (`= false` for
all large `t`, hence eventually periodic of period `1`); (2) specializing sub-luminal
aperiodicity to `p = 0, q = 1, x0 = 0` yields `Problem1 ∨ ¬ EventuallyPeriodic (fun t => cell t 1)`,
and for every `-q < p < q` and `x0 : Int`, `¬ EventuallyPeriodic (cellWorldline p q x0) ∨ ¬ EventuallyPeriodic (cellWorldline p q (x0 + 1))`. -/
theorem superluminal_worldline_extinction_and_velocity_trichotomy (q : Nat) (hq : 0 < q) :
    (forall (p x0 : Int), (p < -(q : Int) ∨ (q : Int) < p) ->
      exists T : Nat, forall t : Nat, T ≤ t -> cellWorldline p q x0 t = false) ∧
    (forall (p x0 : Int), -(q : Int) < p -> p < (q : Int) ->
      ¬ EventuallyPeriodic (cellWorldline p q x0) ∨ ¬ EventuallyPeriodic (cellWorldline p q (x0 + 1))) ∧
    (Problem1 ∨ ¬ EventuallyPeriodic (fun t => cell t 1)) := by
  refine ⟨fun p x0 hsup => ?_, fun p x0 hlo hhi => ?_, ?_⟩
  · rcases hsup with hwest | heast
    · let K : Nat := x0.toNat + 1
      refine ⟨K * q, fun t ht => ?_⟩
      dsimp only [cellWorldline, rayPos]
      have hp_le : p ≤ -(q : Int) - 1 := by omega
      have hmul : p * (t : Int) ≤ (-(q : Int) - 1) * (t : Int) :=
        Int.mul_le_mul_of_nonneg_right hp_le (by omega : 0 ≤ (t : Int))
      have hrhs : (-(q : Int) - 1) * (t : Int) ≤ (q : Int) * (-(t : Int) - (K : Int)) := by
        have hKq : (K : Int) * (q : Int) ≤ (t : Int) := by rw [← natCast_mul_eq K q]; omega
        rw [Int.sub_mul, Int.neg_mul, Int.one_mul, Int.mul_sub, Int.mul_neg, Int.mul_comm (q : Int) (K : Int)]
        omega
      have hdiv_le := int_ediv_mono (b := (q : Int)) (by omega) (Int.le_trans hmul hrhs)
      have hexact : ((q : Int) * (-(t : Int) - (K : Int))) / (q : Int) = -(t : Int) - (K : Int) :=
        int_ediv_unique (rem := 0) (by omega) (by omega) (by omega) (by omega)
      rw [hexact] at hdiv_le
      have hx0_le : x0 < (K : Int) := by dsimp only [K]; omega
      exact cell_eq_false_of_lt t _ (by omega)
    · let K : Nat := (-x0).toNat + 1
      refine ⟨K * q, fun t ht => ?_⟩
      dsimp only [cellWorldline, rayPos]
      have hp_ge : (q : Int) + 1 ≤ p := by omega
      have hmul : ((q : Int) + 1) * (t : Int) ≤ p * (t : Int) :=
        Int.mul_le_mul_of_nonneg_right hp_ge (by omega)
      have hlhs : (q : Int) * ((t : Int) + (K : Int)) ≤ ((q : Int) + 1) * (t : Int) := by
        have hKq : (K : Int) * (q : Int) ≤ (t : Int) := by rw [← natCast_mul_eq K q]; omega
        rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_comm (q : Int) (K : Int)]; omega
      have hdiv_ge := int_ediv_mono (b := (q : Int)) (by omega) (Int.le_trans hlhs hmul)
      have hexact : ((q : Int) * ((t : Int) + (K : Int))) / (q : Int) = (t : Int) + (K : Int) :=
        int_ediv_unique (rem := 0) (by omega) (by omega) (by omega) (by omega)
      rw [hexact] at hdiv_ge
      have hx0_ge : -(K : Int) < x0 := by dsimp only [K]; omega
      exact (evol_east_front t).1 _ (by omega)
  · have hcw : forall y : Int, cellWorldline p q y = worldline singleSeedRow p q y := by
      intro y; funext t; dsimp only [cellWorldline, worldline]; exact (evol_singleSeed_eq_cell t _).symm
    have hnot := (subluminal_adjacent_worldlines_not_both_periodic singleSeedRow 0
      ⟨rfl, fun x hx => decide_eq_false (by omega)⟩ p q hq hlo hhi x0).1
    rw [← hcw x0, ← hcw (x0 + 1)] at hnot
    by_cases h0 : EventuallyPeriodic (cellWorldline p q x0)
    · exact Or.inr (fun h1 => hnot ⟨h0, h1⟩)
    · exact Or.inl h0
  · have hnot := (subluminal_adjacent_worldlines_not_both_periodic singleSeedRow 0
      ⟨rfl, fun x hx => decide_eq_false (by omega)⟩ 0 1 (by omega) (by omega) (by omega) 0).1
    have hw0 : worldline singleSeedRow 0 1 0 = center := by
      funext t; dsimp only [worldline, rayPos, center]; rw [evol_singleSeed_eq_cell]; congr 1; simp
    have hw1 : worldline singleSeedRow 0 1 (0 + 1) = (fun t => cell t 1) := by
      funext t; dsimp only [worldline, rayPos]; rw [evol_singleSeed_eq_cell]; congr 1; simp
    rw [hw0, hw1] at hnot
    by_cases hp1 : EventuallyPeriodic center
    · exact Or.inr (fun hc1 => hnot ⟨hp1, hc1⟩)
    · exact Or.inl hp1

end Ruliology.CellularAutomata.Rule30SubluminalBorders
