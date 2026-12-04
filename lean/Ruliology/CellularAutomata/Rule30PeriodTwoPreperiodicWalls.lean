module

public import Ruliology.CellularAutomata.Rule30PeriodTwoQuintupleExclusions

/-!
# Preperiodic Sideways-Wall Mass Laws (`[3, 5]`, `[5, 3]`, `[3, 3, 5]`, `[3, 5, 5]`, `[2, 5]`)

Building on `Rule30PeriodTwoQuintupleExclusions`, this module generalizes the sideways-wall mass
engine from purely periodic (`μ = 0`) to arbitrary preperiodic (`μ ≥ 0, λ ≥ 1`) `T`-periodic wall
orbits `perPair T (packTrace T b) (μ + λ) = perPair T (packTrace T b) μ`:

1. Preperiodic sideways-wall weight decomposition (`wt_eq_preperiodic_decomp`): for every finite
   seed `Y : Nat` matching `b` below horizon `H ≥ μ`,
   `wt H Y = cnt f μ + ((H - μ) / λ) * cnt (fun k => f (μ + k)) λ + cnt (fun k => f (μ + k)) ((H - μ) % λ)`.
2. Single-pass checker (`stepCheckOrbit`, `checkPreperiodicOrbitLaw`) and soundness
   (`preperiodic_wall_mass_law`), checked by the kernel over `μ + λ + 2` steps of the sideways
   column map: when `W_cyc > 0` and `λ ≤ 4 * W_cyc`, this yields:
   - two-sided linear mass bounds `W_cyc * H ≤ λ * wt H Y + Clo` and
     `λ * wt H Y ≤ W_cyc * H + Chi` for all `H : Nat`;
   - the slope-4 mass floor `H + 2 ≤ 4 * wt H Y` for all `H ≥ 2`;
   - non-existence of any infinite finite-seed realization (`∀ Y, ∃ t, tr Y t ≠ b t`).
3. Concrete `{3, 5}` gate-trap and `[2, 5]` preperiodic sideways mass laws, each checked by the
   kernel over `μ + λ + 2` steps of the sideways column map (`decide +kernel`):
   - `gate35` (`[3, 5]^∞`, `T = 16`, `μ = 38`, `λ = 325`, `W_tr = 19`, `W_cyc = 163`, density
     `163/325 ≈ 0.501538`),
   - `gate53` (`[5, 3]^∞`, `T = 16`, `μ = 38`, `λ = 325`, `W_tr = 17`, `W_cyc = 168`, density
     `168/325 ≈ 0.516923`),
   - `gate335` (`[3, 3, 5]^∞`, `T = 22`, `μ = 72`, `λ = 13123`, `W_tr = 43`, `W_cyc = 6632`,
     density `6632/13123 ≈ 0.505372`),
   - `gate355` (`[3, 5, 5]^∞`, `T = 26`, `μ = 2406`, `λ = 2444`, `W_tr = 1231`, `W_cyc = 1221`,
     density `1221/2444 ≈ 0.499591`),
   - `gate25` (`[2, 5]^∞`, `T = 14`, `μ = 0`, `λ = 728`, `W_tr = 0`, `W_cyc = 342`, density
     `342/728 = 171/364 ≈ 0.469780`).
-/

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

namespace Ruliology.CellularAutomata
namespace Rule30PeriodTwoPreperiodicWalls

open Rule30PeriodTwoWidth13 (tr)
open Rule30PeriodTwoQuintupleExclusions (packTrace rotR perStep perPair perCol wt_eq_cnt_perCol)

/-! ### Section 1: Bitwise Helpers & General Preperiodic Sideways-Wall Mass Engine -/

private theorem testBit_zero_eq (n : Nat) : n.testBit 0 = (n % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem testBit_of_div_pow (n i : Nat) : n.testBit i = ((n / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> simp [h]

private theorem testBit_zero_of_lt_pow2 {a w i : Nat} (ha : a < 2 ^ w) (hi : w ≤ i) :
    a.testBit i = false := by
  have hm : a % 2 ^ w = a := Nat.mod_eq_of_lt ha
  rw [← hm, Nat.testBit_mod_two_pow]
  simp [Nat.not_lt.mpr hi]

private theorem testBit_nat_xor (a b i : Nat) :
    (Nat.xor a b).testBit i = bne (a.testBit i) (b.testBit i) :=
  Nat.testBit_xor a b i

private theorem testBit_nat_lor (a b i : Nat) :
    (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

private theorem testBit_nat_land (a b i : Nat) :
    (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

private theorem shift1_eq_pow (n : Nat) : (1 <<< n) = 2 ^ n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

private theorem land_pow2_sub1 (a k : Nat) : Nat.land a ((1 <<< k) - 1) = a % (1 <<< k) := by
  rw [shift1_eq_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_nat_land, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]

private theorem mod2_eq_if_testBit0 (n : Nat) : n % 2 = if n.testBit 0 then 1 else 0 := by
  rw [testBit_zero_eq]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- Preperiodic invariance of `perPair`: once `perPair T c0 (mu + lam) = perPair T c0 mu`,
every depth `d ≥ mu` repeats with period `lam`. -/
theorem perPair_add_preperiod {T c0 mu lam : Nat}
    (hloop : perPair T c0 (mu + lam) = perPair T c0 mu) :
    ∀ k, perPair T c0 (mu + k + lam) = perPair T c0 (mu + k)
  | 0 => by simpa using hloop
  | k + 1 => by
    rw [show mu + (k + 1) + lam = (mu + k + lam) + 1 by omega,
        show mu + (k + 1) = (mu + k) + 1 by omega]
    unfold perPair
    rw [perPair_add_preperiod hloop k]

private theorem cnt_add (f : Nat → Bool) (a : Nat) :
    ∀ b, Rule30PeriodTwoMass.cnt f (a + b) =
      Rule30PeriodTwoMass.cnt f a + Rule30PeriodTwoMass.cnt (fun k => f (a + k)) b
  | 0 => by simp [Rule30PeriodTwoMass.cnt]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [Rule30PeriodTwoMass.cnt, cnt_add f a b]
    omega

private theorem cnt_add_period (g : Nat → Bool) (lam : Nat) (hper : ∀ k, g (k + lam) = g k) :
    ∀ n, Rule30PeriodTwoMass.cnt g (n + lam) =
      Rule30PeriodTwoMass.cnt g n + Rule30PeriodTwoMass.cnt g lam := by
  intro n
  have h1 := cnt_add g lam n
  rw [Nat.add_comm lam n] at h1
  rw [h1, Nat.add_comm]
  congr 1
  exact Rule30PeriodTwoMass.cnt_congr (fun k _ => by rw [Nat.add_comm lam k]; exact hper k) n (Nat.le_refl n)

private theorem cnt_div_mod_period (g : Nat → Bool) {lam : Nat} (_hlam : 0 < lam)
    (hper : ∀ k, g (k + lam) = g k) (n : Nat) :
    Rule30PeriodTwoMass.cnt g n =
      (n / lam) * Rule30PeriodTwoMass.cnt g lam + Rule30PeriodTwoMass.cnt g (n % lam) := by
  have hmul : ∀ q r, Rule30PeriodTwoMass.cnt g (q * lam + r) =
      q * Rule30PeriodTwoMass.cnt g lam + Rule30PeriodTwoMass.cnt g r := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.succ_mul, show q * lam + lam + r = (q * lam + r) + lam by omega,
          cnt_add_period g lam hper (q * lam + r), ih]
      omega
  have h := hmul (n / lam) (n % lam)
  rw [show n / lam * lam + n % lam = n by rw [Nat.mul_comm]; exact Nat.div_add_mod n lam] at h
  exact h

/-- Exact All-Horizon Preperiodic Sideways-Wall Weight Decomposition (`wt_eq_preperiodic_decomp`):
if `b` is a `T`-periodic wall trace (`0 < T`) whose `T`-bit sideways column pair orbit closes with
preperiod `mu` and period `lam > 0` (`perPair T (packTrace T b) (mu + lam) = perPair T (packTrace T b) mu`),
then for every horizon `H ≥ mu` and every finite seed `Y` agreeing with `b` below `H`,
`wt H Y` decomposes exactly into the transient weight `cnt f mu`, `((H - mu) / lam)` full cycle
weights `cnt (fun k => f (mu + k)) lam`, and the remainder weight `cnt (fun k => f (mu + k)) ((H - mu) % lam)`. -/
theorem wt_eq_preperiodic_decomp {T mu lam H Y : Nat} {b : Nat → Bool}
    (hT : 0 < T) (hlam : 0 < lam)
    (hper : ∀ t, b (t + T) = b t)
    (hloop : perPair T (packTrace T b) (mu + lam) = perPair T (packTrace T b) mu)
    (hH : mu ≤ H) (htr : ∀ t, t < H → tr Y t = b t) :
    let f := fun d => (perCol T (packTrace T b) d).testBit 0
    Rule30PeriodTwoMass.wt H Y =
      Rule30PeriodTwoMass.cnt f mu +
      ((H - mu) / lam) * Rule30PeriodTwoMass.cnt (fun k => f (mu + k)) lam +
      Rule30PeriodTwoMass.cnt (fun k => f (mu + k)) ((H - mu) % lam) := by
  intro f
  rw [wt_eq_cnt_perCol hT hper htr]
  change Rule30PeriodTwoMass.cnt f H = _
  have hg_per : ∀ k, f (mu + (k + lam)) = f (mu + k) := fun k => by
    dsimp only [f, perCol]
    rw [show mu + (k + lam) = mu + k + lam by omega, perPair_add_preperiod hloop k]
  conv => lhs; rw [show H = mu + (H - mu) by omega]
  rw [cnt_add f mu (H - mu),
      cnt_div_mod_period (fun k => f (mu + k)) hlam hg_per (H - mu)]
  omega

/-- Fast one-step sideways orbit transition reusing precomputed `hiBit = 1 <<< (T - 1)`. -/
def perStepFast (hiBit : Nat) (p : Nat × Nat) : Nat × Nat :=
  let rot := Nat.lor (p.2 >>> 1) (if Nat.beq (p.2 % 2) 1 then hiBit else 0)
  (p.2, Nat.xor rot (Nat.lor p.2 p.1))

private theorem perStepFast_eq_perStep (T : Nat) (p : Nat × Nat) :
    perStepFast (1 <<< (T - 1)) p = perStep T p := by
  unfold perStepFast perStep rotR
  rw [testBit_zero_eq]
  rcases Nat.mod_two_eq_zero_or_one p.2 with h | h <;> simp [h]

/-- Single-pass checker advancing `steps` sideways orbit transitions from `(d, w, p)`,
verifying optional two-sided linear mass bounds and the slope-`4` mass floor `d + 2 ≤ 4 * w` (`d ≥ 2`). -/
def stepCheckOrbit (hiBit lam W_cyc Clo Chi : Nat) (checkLin : Bool) :
    Nat → Nat → Nat → Nat × Nat → Bool × Nat × (Nat × Nat)
  | 0, _, w, p => (true, w, p)
  | n + 1, d, w, p =>
    let okLin :=
      if checkLin then
        Nat.ble (W_cyc * d) (lam * w + Clo) && Nat.ble (lam * w) (W_cyc * d + Chi)
      else true
    let okS4 := if Nat.ble 2 d then Nat.ble (d + 2) (4 * w) else true
    if !(okLin && okS4) then (false, w, p)
    else
      let w' := w + (p.1 % 2)
      stepCheckOrbit hiBit lam W_cyc Clo Chi checkLin n (d + 1) w' (perStepFast hiBit p)

private theorem stepCheckOrbit_spec (T c0 lam W_cyc Clo Chi : Nat) (checkLin : Bool) :
    ∀ (steps d : Nat),
      (stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi checkLin steps d
        (Rule30PeriodTwoMass.cnt (fun i => (perCol T c0 i).testBit 0) d) (perPair T c0 d)).1 = true →
        (stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi checkLin steps d
          (Rule30PeriodTwoMass.cnt (fun i => (perCol T c0 i).testBit 0) d) (perPair T c0 d)).2.1 =
          Rule30PeriodTwoMass.cnt (fun i => (perCol T c0 i).testBit 0) (d + steps) ∧
        (stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi checkLin steps d
          (Rule30PeriodTwoMass.cnt (fun i => (perCol T c0 i).testBit 0) d) (perPair T c0 d)).2.2 =
          perPair T c0 (d + steps) ∧
        (∀ k, k < steps →
          (checkLin = true →
            W_cyc * (d + k) ≤ lam * Rule30PeriodTwoMass.cnt (fun i => (perCol T c0 i).testBit 0) (d + k) + Clo ∧
            lam * Rule30PeriodTwoMass.cnt (fun i => (perCol T c0 i).testBit 0) (d + k) ≤ W_cyc * (d + k) + Chi) ∧
          (2 ≤ d + k →
            (d + k) + 2 ≤ 4 * Rule30PeriodTwoMass.cnt (fun i => (perCol T c0 i).testBit 0) (d + k)))
  | 0, d => by
    intro _
    exact ⟨by simp [stepCheckOrbit], by simp [stepCheckOrbit], fun _ hk => by omega⟩
  | n + 1, d => by
    intro hok
    let f := fun i => (perCol T c0 i).testBit 0
    let okLin :=
      if checkLin then
        Nat.ble (W_cyc * d) (lam * Rule30PeriodTwoMass.cnt f d + Clo) &&
        Nat.ble (lam * Rule30PeriodTwoMass.cnt f d) (W_cyc * d + Chi)
      else true
    let okS4 := if Nat.ble 2 d then Nat.ble (d + 2) (4 * Rule30PeriodTwoMass.cnt f d) else true
    have hcnt_succ : Rule30PeriodTwoMass.cnt f d + (perPair T c0 d).1 % 2 =
        Rule30PeriodTwoMass.cnt f (d + 1) := by
      rw [mod2_eq_if_testBit0]; rfl
    have hstep_eq : perStepFast (1 <<< (T - 1)) (perPair T c0 d) = perPair T c0 (d + 1) := by
      rw [perStepFast_eq_perStep]; rfl
    have hunfold :
        stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi checkLin (n + 1) d
          (Rule30PeriodTwoMass.cnt f d) (perPair T c0 d) =
        if !(okLin && okS4) then (false, Rule30PeriodTwoMass.cnt f d, perPair T c0 d)
        else stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi checkLin n (d + 1)
          (Rule30PeriodTwoMass.cnt f (d + 1)) (perPair T c0 (d + 1)) := by
      conv => lhs; unfold stepCheckOrbit
      dsimp only
      rw [hcnt_succ, hstep_eq]
    change (stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi checkLin (n + 1) d
        (Rule30PeriodTwoMass.cnt f d) (perPair T c0 d)).1 = true at hok
    rw [hunfold] at hok
    have hboth : (okLin && okS4) = true := by
      cases h : okLin && okS4
      · rw [h] at hok; simp at hok
      · rfl
    have hokLin : okLin = true := (Bool.and_eq_true _ _ |>.mp hboth).1
    have hokS4 : okS4 = true := (Bool.and_eq_true _ _ |>.mp hboth).2
    rw [hboth] at hok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    obtain ⟨hw_end, hp_end, hbounds⟩ :=
      stepCheckOrbit_spec T c0 lam W_cyc Clo Chi checkLin n (d + 1) hok
    have hres_eq :
        stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi checkLin (n + 1) d
          (Rule30PeriodTwoMass.cnt f d) (perPair T c0 d) =
        stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi checkLin n (d + 1)
          (Rule30PeriodTwoMass.cnt f (d + 1)) (perPair T c0 (d + 1)) := by
      rw [hunfold, hboth]; rfl
    change
      (stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi checkLin (n + 1) d
        (Rule30PeriodTwoMass.cnt f d) (perPair T c0 d)).2.1 = _ ∧
      (stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi checkLin (n + 1) d
        (Rule30PeriodTwoMass.cnt f d) (perPair T c0 d)).2.2 = _ ∧ _
    rw [hres_eq, show d + (n + 1) = d + 1 + n by omega]
    refine ⟨hw_end, hp_end, fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      refine ⟨fun hcl => ?_, fun h2 => ?_⟩
      · dsimp only [okLin] at hokLin
        rw [hcl] at hokLin
        simp only [↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hokLin
        exact hokLin
      · dsimp only [okS4] at hokS4
        rw [Nat.ble_eq.mpr h2] at hokS4
        simp only [↓reduceIte, Nat.ble_eq] at hokS4
        exact hokS4
    | succ k =>
      simpa [show d + (k + 1) = d + 1 + k by omega] using hbounds k (by omega)

/-- Single-pass kernel checker for any preperiodic (`mu ≥ 0, lam ≥ 1, mu + lam ≥ 2`) sideways
orbit mass law: checks transient steps `0 .. mu - 1`, cycle steps `mu .. mu + lam - 1`, exact
transient weight `W_tr`, exact cycle weight `W_cyc > 0` with `lam ≤ 4 * W_cyc`, orbit closure
`perPair T c0 (mu + lam) = perPair T c0 mu`, and two boundary slope-`4` steps `mu + lam`, `mu + lam + 1`. -/
def checkPreperiodicOrbitLaw (T c0 mu lam W_tr W_cyc Clo Chi : Nat) : Bool :=
  if !(Nat.ble 1 T && Nat.ble 1 lam && Nat.ble 2 (mu + lam) &&
       Nat.ble 1 W_cyc && Nat.ble lam (4 * W_cyc)) then false
  else
    let hiBit := 1 <<< (T - 1)
    let p0 := perPair T c0 0
    let r1 := stepCheckOrbit hiBit lam W_cyc Clo Chi true mu 0 0 p0
    if !r1.1 then false
    else
      let wMu := r1.2.1
      let pMu := r1.2.2
      if !Nat.beq wMu W_tr then false
      else
        let r2 := stepCheckOrbit hiBit lam W_cyc Clo Chi true lam mu wMu pMu
        if !r2.1 then false
        else
          let wEnd := r2.2.1
          let pEnd := r2.2.2
          if !(Nat.beq wEnd (W_tr + W_cyc) &&
               Nat.beq pEnd.1 pMu.1 && Nat.beq pEnd.2 pMu.2) then false
          else
            let r3 := stepCheckOrbit hiBit lam W_cyc Clo Chi false 2 (mu + lam) wEnd pEnd
            r3.1

/-- General All-Horizon Preperiodic Sideways-Wall Mass Law Engine (`preperiodic_wall_mass_law`):
if `b` is a `T`-periodic wall trace and `checkPreperiodicOrbitLaw T (packTrace T b) mu lam W_tr W_cyc Clo Chi = true`,
then:
1. Orbit closure holds (`perPair T (packTrace T b) (mu + lam) = perPair T (packTrace T b) mu`),
   with exact transient weight `W_tr` and exact cycle weight `W_cyc`;
2. Every finite seed `Y` matching `b` below any horizon `H ≥ mu` satisfies the exact preperiodic
   weight decomposition `wt H Y = W_tr + ((H - mu) / lam) * W_cyc + cnt (fun k => f (mu + k)) ((H - mu) % lam)`;
3. Every finite seed `Y` matching `b` below any horizon `H` satisfies both two-sided linear mass
   bounds (`W_cyc * H ≤ lam * wt H Y + Clo`, `lam * wt H Y ≤ W_cyc * H + Chi`) and the universal
   slope-`4` mass floor (`2 ≤ H → H + 2 ≤ 4 * wt H Y`);
4. No finite seed `Y : Nat` realizes `b` forever (`∀ Y, ∃ t, tr Y t ≠ b t`). -/
theorem preperiodic_wall_mass_law {T mu lam W_tr W_cyc Clo Chi : Nat} {b : Nat → Bool}
    (hper : ∀ t, b (t + T) = b t)
    (hchk : checkPreperiodicOrbitLaw T (packTrace T b) mu lam W_tr W_cyc Clo Chi = true) :
    let c0 := packTrace T b
    let f := fun d => (perCol T c0 d).testBit 0
    (perPair T c0 (mu + lam) = perPair T c0 mu ∧
      Rule30PeriodTwoMass.cnt f mu = W_tr ∧
      Rule30PeriodTwoMass.cnt (fun k => f (mu + k)) lam = W_cyc) ∧
    (∀ H Y : Nat, mu ≤ H → (∀ t, t < H → tr Y t = b t) →
      Rule30PeriodTwoMass.wt H Y =
        W_tr + ((H - mu) / lam) * W_cyc +
        Rule30PeriodTwoMass.cnt (fun k => f (mu + k)) ((H - mu) % lam)) ∧
    (∀ H Y : Nat, (∀ t, t < H → tr Y t = b t) →
      W_cyc * H ≤ lam * Rule30PeriodTwoMass.wt H Y + Clo ∧
      lam * Rule30PeriodTwoMass.wt H Y ≤ W_cyc * H + Chi ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y)) ∧
    (∀ Y : Nat, ∃ t, tr Y t ≠ b t) := by
  intro c0 f
  unfold checkPreperiodicOrbitLaw at hchk
  dsimp only at hchk
  have hguard : (Nat.ble 1 T && Nat.ble 1 lam && Nat.ble 2 (mu + lam) &&
      Nat.ble 1 W_cyc && Nat.ble lam (4 * W_cyc)) = true := by
    cases h : Nat.ble 1 T && Nat.ble 1 lam && Nat.ble 2 (mu + lam) &&
        Nat.ble 1 W_cyc && Nat.ble lam (4 * W_cyc)
    · rw [h] at hchk; simp at hchk
    · rfl
  rw [hguard] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hguard
  rcases hguard with ⟨⟨⟨⟨hT, hlam⟩, hml2⟩, hWcyc_pos⟩, hlam4W⟩
  let hiBit := 1 <<< (T - 1)
  let r1 := stepCheckOrbit hiBit lam W_cyc Clo Chi true mu 0 0 (perPair T c0 0)
  have hr1 : r1.1 = true := by
    cases h : r1.1
    · change (if !r1.1 then false else _) = true at hchk
      rw [h] at hchk; simp at hchk
    · rfl
  change (if !r1.1 then false else _) = true at hchk
  rw [hr1] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  obtain ⟨hw1, hp1, hb1⟩ :=
    stepCheckOrbit_spec T c0 lam W_cyc Clo Chi true mu 0 hr1
  rw [Nat.zero_add] at hw1 hp1
  change r1.2.1 = Rule30PeriodTwoMass.cnt f mu at hw1
  change r1.2.2 = perPair T c0 mu at hp1
  have hwMu_eq : r1.2.1 = W_tr := by
    cases h : Nat.beq r1.2.1 W_tr
    · rw [h] at hchk; simp at hchk
    · exact Nat.beq_eq.mp h
  rw [Nat.beq_eq.mpr hwMu_eq] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hcnt_mu : Rule30PeriodTwoMass.cnt f mu = W_tr := hw1.symm.trans hwMu_eq
  let r2 := stepCheckOrbit hiBit lam W_cyc Clo Chi true lam mu r1.2.1 r1.2.2
  have hr2 : r2.1 = true := by
    cases h : r2.1
    · change (if !r2.1 then false else _) = true at hchk
      rw [h] at hchk; simp at hchk
    · rfl
  change (if !r2.1 then false else _) = true at hchk
  rw [hr2] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hr2_eq : r2 = stepCheckOrbit hiBit lam W_cyc Clo Chi true lam mu
      (Rule30PeriodTwoMass.cnt f mu) (perPair T c0 mu) := by
    dsimp only [r2]; rw [hw1, hp1]
  have hr2' : (stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi true lam mu
      (Rule30PeriodTwoMass.cnt f mu) (perPair T c0 mu)).1 = true := by
    rw [hr2_eq] at hr2; exact hr2
  obtain ⟨hw2, hp2, hb2⟩ :=
    stepCheckOrbit_spec T c0 lam W_cyc Clo Chi true lam mu hr2'
  have hw2' : r2.2.1 = Rule30PeriodTwoMass.cnt f (mu + lam) := by rw [hr2_eq]; exact hw2
  have hp2' : r2.2.2 = perPair T c0 (mu + lam) := by rw [hr2_eq]; exact hp2
  have hclose : (Nat.beq r2.2.1 (W_tr + W_cyc) &&
      Nat.beq r2.2.2.1 r1.2.2.1 && Nat.beq r2.2.2.2 r1.2.2.2) = true := by
    cases h : Nat.beq r2.2.1 (W_tr + W_cyc) &&
        Nat.beq r2.2.2.1 r1.2.2.1 && Nat.beq r2.2.2.2 r1.2.2.2
    · rw [h] at hchk; simp at hchk
    · rfl
  rw [hclose] at hchk
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hclose
  rcases hclose with ⟨⟨hwEnd_eq, hpEnd1⟩, hpEnd2⟩
  have hloop : perPair T c0 (mu + lam) = perPair T c0 mu := by
    rw [← hp2', ← hp1]
    exact Prod.ext hpEnd1 hpEnd2
  have hcnt_cyc : Rule30PeriodTwoMass.cnt (fun k => f (mu + k)) lam = W_cyc := by
    have hadd := cnt_add f mu lam
    have htot : Rule30PeriodTwoMass.cnt f (mu + lam) = W_tr + W_cyc := hw2'.symm.trans hwEnd_eq
    omega
  have hr3' : (stepCheckOrbit (1 <<< (T - 1)) lam W_cyc Clo Chi false 2 (mu + lam)
      (Rule30PeriodTwoMass.cnt f (mu + lam)) (perPair T c0 (mu + lam))).1 = true := by
    change (stepCheckOrbit hiBit lam W_cyc Clo Chi false 2 (mu + lam) r2.2.1 r2.2.2).1 = true at hchk
    rw [hw2', hp2'] at hchk
    exact hchk
  obtain ⟨_, _, hb3⟩ :=
    stepCheckOrbit_spec T c0 lam W_cyc Clo Chi false 2 (mu + lam) hr3'
  -- Assemble all small-H bounds (`H < mu + lam` for linear bounds; `H < mu + lam + 2` for slope-4).
  have hlin_lt : ∀ H, H < mu + lam →
      W_cyc * H ≤ lam * Rule30PeriodTwoMass.cnt f H + Clo ∧
      lam * Rule30PeriodTwoMass.cnt f H ≤ W_cyc * H + Chi := by
    intro H hH
    by_cases hlt : H < mu
    · have h := (hb1 H hlt).1 rfl
      rw [Nat.zero_add] at h
      exact h
    · have h := (hb2 (H - mu) (by omega)).1 rfl
      rw [show mu + (H - mu) = H by omega] at h
      exact h
  have hs4_lt : ∀ H, H < mu + lam + 2 → 2 ≤ H →
      H + 2 ≤ 4 * Rule30PeriodTwoMass.cnt f H := by
    intro H hH h2
    by_cases h1 : H < mu
    · have h := (hb1 H h1).2 (by omega)
      rw [Nat.zero_add] at h
      exact h
    · by_cases h2' : H < mu + lam
      · have h := (hb2 (H - mu) (by omega)).2 (by omega)
        rw [show mu + (H - mu) = H by omega] at h
        exact h
      · have h := (hb3 (H - (mu + lam)) (by omega)).2 (by omega)
        rw [show mu + lam + (H - (mu + lam)) = H by omega] at h
        exact h
  have hdecomp : ∀ H Y : Nat, mu ≤ H → (∀ t, t < H → tr Y t = b t) →
      Rule30PeriodTwoMass.wt H Y =
        W_tr + ((H - mu) / lam) * W_cyc +
        Rule30PeriodTwoMass.cnt (fun k => f (mu + k)) ((H - mu) % lam) := by
    intro H Y hH htr
    have hd := wt_eq_preperiodic_decomp hT hlam hper hloop hH htr
    dsimp only at hd
    rw [hd, hcnt_mu, hcnt_cyc]
  have hcnt_shift : ∀ q H0, mu ≤ H0 →
      Rule30PeriodTwoMass.cnt f (H0 + q * lam) =
        Rule30PeriodTwoMass.cnt f H0 + q * W_cyc := by
    intro q H0 hH0
    have hg_per : ∀ k, f (mu + (k + lam)) = f (mu + k) := fun k => by
      dsimp only [f, perCol]
      rw [show mu + (k + lam) = mu + k + lam by omega, perPair_add_preperiod hloop k]
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul, Nat.succ_mul, show H0 + (q * lam + lam) = (H0 + q * lam) + lam by omega]
      have h1 : Rule30PeriodTwoMass.cnt f ((H0 + q * lam) + lam) =
          Rule30PeriodTwoMass.cnt f (H0 + q * lam) + W_cyc := by
        rw [show H0 + q * lam + lam = mu + ((H0 + q * lam - mu) + lam) by omega,
            cnt_add f mu ((H0 + q * lam - mu) + lam),
            cnt_add_period (fun k => f (mu + k)) lam hg_per (H0 + q * lam - mu),
            hcnt_cyc, ← Nat.add_assoc, ← cnt_add f mu (H0 + q * lam - mu),
            show mu + (H0 + q * lam - mu) = H0 + q * lam by omega]
      rw [h1, ih]
      omega
  have hmain : ∀ H Y : Nat, (∀ t, t < H → tr Y t = b t) →
      W_cyc * H ≤ lam * Rule30PeriodTwoMass.wt H Y + Clo ∧
      lam * Rule30PeriodTwoMass.wt H Y ≤ W_cyc * H + Chi ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y) := by
    intro H Y htr
    rw [wt_eq_cnt_perCol hT hper htr]
    change W_cyc * H ≤ lam * Rule30PeriodTwoMass.cnt f H + Clo ∧
      lam * Rule30PeriodTwoMass.cnt f H ≤ W_cyc * H + Chi ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.cnt f H)
    refine ⟨?_, ?_, ?_⟩
    · by_cases hlt : H < mu + lam
      · exact (hlin_lt H hlt).1
      · let q := (H - mu) / lam
        let r := (H - mu) % lam
        have hr_lt : r < lam := Nat.mod_lt (H - mu) hlam
        have hH_eq : H = (mu + r) + q * lam := by
          have hdm := Nat.div_add_mod (H - mu) lam
          rw [Nat.mul_comm] at hdm
          dsimp only [q, r]; omega
        have hcnt_eq : Rule30PeriodTwoMass.cnt f H = Rule30PeriodTwoMass.cnt f (mu + r) + q * W_cyc := by
          conv => lhs; rw [hH_eq]
          exact hcnt_shift q (mu + r) (by omega)
        have hbase := (hlin_lt (mu + r) (by omega)).1
        rw [hcnt_eq]
        have hWH : W_cyc * H = W_cyc * (mu + r) + q * (lam * W_cyc) := by
          conv => lhs; rw [hH_eq]
          rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm W_cyc lam]
        have hlW : lam * (Rule30PeriodTwoMass.cnt f (mu + r) + q * W_cyc) =
            lam * Rule30PeriodTwoMass.cnt f (mu + r) + q * (lam * W_cyc) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
        omega
    · by_cases hlt : H < mu + lam
      · exact (hlin_lt H hlt).2
      · let q := (H - mu) / lam
        let r := (H - mu) % lam
        have hr_lt : r < lam := Nat.mod_lt (H - mu) hlam
        have hH_eq : H = (mu + r) + q * lam := by
          have hdm := Nat.div_add_mod (H - mu) lam
          rw [Nat.mul_comm] at hdm
          dsimp only [q, r]; omega
        have hcnt_eq : Rule30PeriodTwoMass.cnt f H = Rule30PeriodTwoMass.cnt f (mu + r) + q * W_cyc := by
          conv => lhs; rw [hH_eq]
          exact hcnt_shift q (mu + r) (by omega)
        have hbase := (hlin_lt (mu + r) (by omega)).2
        rw [hcnt_eq]
        have hWH : W_cyc * H = W_cyc * (mu + r) + q * (lam * W_cyc) := by
          conv => lhs; rw [hH_eq]
          rw [Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm W_cyc lam]
        have hlW : lam * (Rule30PeriodTwoMass.cnt f (mu + r) + q * W_cyc) =
            lam * Rule30PeriodTwoMass.cnt f (mu + r) + q * (lam * W_cyc) := by
          rw [Nat.mul_add, Nat.mul_left_comm]
        omega
    · intro h2
      by_cases hlt : H < mu + lam + 2
      · exact hs4_lt H hlt h2
      · let q := (H - mu) / lam
        let r := (H - mu) % lam
        have hr_lt : r < lam := Nat.mod_lt (H - mu) hlam
        have hH_eq : H = (mu + r) + q * lam := by
          have hdm := Nat.div_add_mod (H - mu) lam
          rw [Nat.mul_comm] at hdm
          dsimp only [q, r]; omega
        have hq1 : 1 ≤ q := by
          have := Nat.div_le_div_right (c := lam) (show lam ≤ H - mu by omega)
          rw [Nat.div_self hlam] at this
          exact this
        by_cases hmr2 : 2 ≤ mu + r
        · have hbase := hs4_lt (mu + r) (by omega) hmr2
          have hcnt_eq : Rule30PeriodTwoMass.cnt f H = Rule30PeriodTwoMass.cnt f (mu + r) + q * W_cyc := by
            conv => lhs; rw [hH_eq]
            exact hcnt_shift q (mu + r) (by omega)
          have hqmul : q * lam ≤ q * (4 * W_cyc) := Nat.mul_le_mul_left q hlam4W
          have h4mul : 4 * (Rule30PeriodTwoMass.cnt f (mu + r) + q * W_cyc) =
              4 * Rule30PeriodTwoMass.cnt f (mu + r) + q * (4 * W_cyc) := by
            rw [Nat.mul_add, Nat.mul_left_comm]
          rw [hcnt_eq, h4mul, hH_eq]
          omega
        · let H0 := mu + lam + r
          have hH0_ge2 : 2 ≤ H0 := by dsimp only [H0]; omega
          have hH0_lt : H0 < mu + lam + 2 := by dsimp only [H0]; omega
          have hbase := hs4_lt H0 hH0_lt hH0_ge2
          have hH_split : H = H0 + (q - 1) * lam := by
            dsimp only [H0]
            have hqeq : q * lam = lam + (q - 1) * lam := by
              conv => lhs; rw [show q = (q - 1) + 1 by omega]
              rw [Nat.succ_mul]; omega
            omega
          have hcnt_eq : Rule30PeriodTwoMass.cnt f H = Rule30PeriodTwoMass.cnt f H0 + (q - 1) * W_cyc := by
            conv => lhs; rw [hH_split]
            exact hcnt_shift (q - 1) H0 (by dsimp only [H0]; omega)
          have hqmul : (q - 1) * lam ≤ (q - 1) * (4 * W_cyc) := Nat.mul_le_mul_left (q - 1) hlam4W
          have h4mul : 4 * (Rule30PeriodTwoMass.cnt f H0 + (q - 1) * W_cyc) =
              4 * Rule30PeriodTwoMass.cnt f H0 + (q - 1) * (4 * W_cyc) := by
            rw [Nat.mul_add, Nat.mul_left_comm]
          rw [hcnt_eq, h4mul, hH_split]
          omega
  refine ⟨⟨hloop, hcnt_mu, hcnt_cyc⟩, hdecomp, hmain, fun Y => ?_⟩
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ t, tr Y t = b t := fun t =>
    Classical.byContradiction fun hne => hno ⟨t, hne⟩
  have hY_lt : Y < 2 ^ Y := Nat.lt_two_pow_self
  let H := lam * Y + Clo + 1
  have hwt_le : Rule30PeriodTwoMass.wt H Y ≤ Y := by
    have hconst : ∀ n, Y ≤ n → Rule30PeriodTwoMass.wt n Y = Rule30PeriodTwoMass.wt Y Y := by
      intro n hn
      induction n with
      | zero =>
        have hY0 : Y = 0 := by omega
        rw [hY0]
      | succ n ih =>
        by_cases heq : n + 1 = Y
        · rw [heq]
        · have hle : Y ≤ n := by omega
          show Rule30PeriodTwoMass.wt n Y + (if Y.testBit n then 1 else 0) = _
          rw [testBit_zero_of_lt_pow2 hY_lt hle, ih hle]
          simp
    have hHY : Y ≤ H := by
      have : 1 * Y ≤ lam * Y := Nat.mul_le_mul_right Y hlam
      omega
    rw [hconst H hHY]
    exact Rule30PeriodTwoMass.cnt_le Y.testBit Y
  have hlow := (hmain H Y (fun t _ => hall t)).1
  have hWH : H ≤ W_cyc * H := by
    have := Nat.mul_le_mul_right H hWcyc_pos
    simpa using this
  have hlwt : lam * Rule30PeriodTwoMass.wt H Y ≤ lam * Y := Nat.mul_le_mul_left lam hwt_le
  omega

/-! ### Section 2: Concrete `{3, 5}` Gate-Trap & `GE2TwentyThreeWords` Preperiodic Mass Laws -/

/-- Periodic wall trace for the `{3, 5}` gate-trap cycle `[3, 5]^∞` (`T = 16`, white at `t % 16 ∈ {0, 6}`). -/
def gate35Trace (t : Nat) : Bool := decide (t % 16 != 0 && t % 16 != 6)

/-- Periodic wall trace for the rotated `{3, 5}` cycle `[5, 3]^∞` (`T = 16`, white at `t % 16 ∈ {0, 10}`). -/
def gate53Trace (t : Nat) : Bool := decide (t % 16 != 0 && t % 16 != 10)

/-- Periodic wall trace for the `{3, 5}` gate-trap cycle `[3, 3, 5]^∞` (`T = 22`, white at `t % 22 ∈ {0, 6, 12}`). -/
def gate335Trace (t : Nat) : Bool := decide (t % 22 != 0 && t % 22 != 6 && t % 22 != 12)

/-- Periodic wall trace for the `{3, 5}` gate-trap cycle `[3, 5, 5]^∞` (`T = 26`, white at `t % 26 ∈ {0, 6, 16}`). -/
def gate355Trace (t : Nat) : Bool := decide (t % 26 != 0 && t % 26 != 6 && t % 26 != 16)

/-- Periodic wall trace for the `GE2TwentyThreeWords`-valid cycle `[2, 5]^∞` (`T = 14`, white at `t % 14 ∈ {0, 4}`). -/
def gate25Trace (t : Nat) : Bool := decide (t % 14 != 0 && t % 14 != 4)

private theorem chk_preperiodic_gate35 :
    checkPreperiodicOrbitLaw 16 (packTrace 16 gate35Trace) 38 325 19 163 1146 2008 = true := by
  decide +kernel

private theorem chk_preperiodic_gate53 :
    checkPreperiodicOrbitLaw 16 (packTrace 16 gate53Trace) 38 325 17 168 3439 146 = true := by
  decide +kernel

private theorem chk_preperiodic_gate335 :
    checkPreperiodicOrbitLaw 22 (packTrace 22 gate335Trace) 72 13123 43 6632 651344 488427 = true := by
  decide +kernel

private theorem chk_preperiodic_gate355 :
    checkPreperiodicOrbitLaw 26 (packTrace 26 gate355Trace) 2406 2444 1231 1221 24733 99210 = true := by
  decide +kernel

private theorem chk_preperiodic_gate25 :
    checkPreperiodicOrbitLaw 14 (packTrace 14 gate25Trace) 0 728 0 342 8828 1650 = true := by
  decide +kernel

private theorem gate35Trace_per (t : Nat) : gate35Trace (t + 16) = gate35Trace t := by
  simp [gate35Trace, Nat.add_mod_right]

private theorem gate53Trace_per (t : Nat) : gate53Trace (t + 16) = gate53Trace t := by
  simp [gate53Trace, Nat.add_mod_right]

private theorem gate335Trace_per (t : Nat) : gate335Trace (t + 22) = gate335Trace t := by
  simp [gate335Trace, Nat.add_mod_right]

private theorem gate355Trace_per (t : Nat) : gate355Trace (t + 26) = gate355Trace t := by
  simp [gate355Trace, Nat.add_mod_right]

private theorem gate25Trace_per (t : Nat) : gate25Trace (t + 14) = gate25Trace t := by
  simp [gate25Trace, Nat.add_mod_right]

/-- Exact Preperiodic Mass Law for `gate35` (`[3, 5]^∞`, `T = 16`, `μ = 38`, `λ = 325`, Density `163/325`):
every finite seed `Y : Nat` matching `gate35Trace` below horizon `H` satisfies the exact two-sided
linear mass bounds `163 * H ≤ 325 * wt H Y + 1146`, `325 * wt H Y ≤ 163 * H + 2008`, and the
all-horizon slope-4 mass floor `H + 2 ≤ 4 * wt H Y` for all `H ≥ 2`. -/
theorem gate35_mass_law :
    ∀ H Y : Nat, (∀ t, t < H → tr Y t = gate35Trace t) →
      163 * H ≤ 325 * Rule30PeriodTwoMass.wt H Y + 1146 ∧
      325 * Rule30PeriodTwoMass.wt H Y ≤ 163 * H + 2008 ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y) :=
  (preperiodic_wall_mass_law gate35Trace_per chk_preperiodic_gate35).2.2.1

/-- Exact Preperiodic Weight Decomposition for `gate35` (`[3, 5]^∞`, `μ = 38`, `λ = 325`, `W_tr = 19`, `W_cyc = 163`). -/
theorem gate35_exact_decomp :
    ∀ H Y : Nat, 38 ≤ H → (∀ t, t < H → tr Y t = gate35Trace t) →
      Rule30PeriodTwoMass.wt H Y =
        19 + ((H - 38) / 325) * 163 +
        Rule30PeriodTwoMass.cnt
          (fun k => (perCol 16 (packTrace 16 gate35Trace) (38 + k)).testBit 0)
          ((H - 38) % 325) :=
  (preperiodic_wall_mass_law gate35Trace_per chk_preperiodic_gate35).2.1

/-- No Finite Seed Realizes `gate35` (`[3, 5]^∞`) Forever (`no_finite_seed_gate35`). -/
theorem no_finite_seed_gate35 : ∀ Y : Nat, ∃ t, tr Y t ≠ gate35Trace t :=
  (preperiodic_wall_mass_law gate35Trace_per chk_preperiodic_gate35).2.2.2

/-- Exact Preperiodic Mass Law for `gate53` (`[5, 3]^∞`, `T = 16`, `μ = 38`, `λ = 325`, Density `168/325`). -/
theorem gate53_mass_law :
    ∀ H Y : Nat, (∀ t, t < H → tr Y t = gate53Trace t) →
      168 * H ≤ 325 * Rule30PeriodTwoMass.wt H Y + 3439 ∧
      325 * Rule30PeriodTwoMass.wt H Y ≤ 168 * H + 146 ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y) :=
  (preperiodic_wall_mass_law gate53Trace_per chk_preperiodic_gate53).2.2.1

/-- No Finite Seed Realizes `gate53` (`[5, 3]^∞`) Forever (`no_finite_seed_gate53`). -/
theorem no_finite_seed_gate53 : ∀ Y : Nat, ∃ t, tr Y t ≠ gate53Trace t :=
  (preperiodic_wall_mass_law gate53Trace_per chk_preperiodic_gate53).2.2.2

/-- Exact Preperiodic Mass Law for `gate335` (`[3, 3, 5]^∞`, `T = 22`, `μ = 72`, `λ = 13123`, Density `6632/13123`):
every finite seed `Y : Nat` matching `gate335Trace` below horizon `H` satisfies
`6632 * H ≤ 13123 * wt H Y + 651344`, `13123 * wt H Y ≤ 6632 * H + 488427`, and
`H + 2 ≤ 4 * wt H Y` for all `H ≥ 2`. -/
theorem gate335_mass_law :
    ∀ H Y : Nat, (∀ t, t < H → tr Y t = gate335Trace t) →
      6632 * H ≤ 13123 * Rule30PeriodTwoMass.wt H Y + 651344 ∧
      13123 * Rule30PeriodTwoMass.wt H Y ≤ 6632 * H + 488427 ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y) :=
  (preperiodic_wall_mass_law gate335Trace_per chk_preperiodic_gate335).2.2.1

/-- Exact Preperiodic Weight Decomposition for `gate335` (`[3, 3, 5]^∞`, `μ = 72`, `λ = 13123`, `W_tr = 43`, `W_cyc = 6632`). -/
theorem gate335_exact_decomp :
    ∀ H Y : Nat, 72 ≤ H → (∀ t, t < H → tr Y t = gate335Trace t) →
      Rule30PeriodTwoMass.wt H Y =
        43 + ((H - 72) / 13123) * 6632 +
        Rule30PeriodTwoMass.cnt
          (fun k => (perCol 22 (packTrace 22 gate335Trace) (72 + k)).testBit 0)
          ((H - 72) % 13123) :=
  (preperiodic_wall_mass_law gate335Trace_per chk_preperiodic_gate335).2.1

/-- No Finite Seed Realizes `gate335` (`[3, 3, 5]^∞`) Forever (`no_finite_seed_gate335`). -/
theorem no_finite_seed_gate335 : ∀ Y : Nat, ∃ t, tr Y t ≠ gate335Trace t :=
  (preperiodic_wall_mass_law gate335Trace_per chk_preperiodic_gate335).2.2.2

/-- Exact Preperiodic Mass Law for `gate355` (`[3, 5, 5]^∞`, `T = 26`, `μ = 2406`, `λ = 2444`, Density `1221/2444`):
every finite seed `Y : Nat` matching `gate355Trace` below horizon `H` satisfies
`1221 * H ≤ 2444 * wt H Y + 24733`, `2444 * wt H Y ≤ 1221 * H + 99210`, and
`H + 2 ≤ 4 * wt H Y` for all `H ≥ 2`. -/
theorem gate355_mass_law :
    ∀ H Y : Nat, (∀ t, t < H → tr Y t = gate355Trace t) →
      1221 * H ≤ 2444 * Rule30PeriodTwoMass.wt H Y + 24733 ∧
      2444 * Rule30PeriodTwoMass.wt H Y ≤ 1221 * H + 99210 ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y) :=
  (preperiodic_wall_mass_law gate355Trace_per chk_preperiodic_gate355).2.2.1

/-- Exact Preperiodic Weight Decomposition for `gate355` (`[3, 5, 5]^∞`, `μ = 2406`, `λ = 2444`, `W_tr = 1231`, `W_cyc = 1221`). -/
theorem gate355_exact_decomp :
    ∀ H Y : Nat, 2406 ≤ H → (∀ t, t < H → tr Y t = gate355Trace t) →
      Rule30PeriodTwoMass.wt H Y =
        1231 + ((H - 2406) / 2444) * 1221 +
        Rule30PeriodTwoMass.cnt
          (fun k => (perCol 26 (packTrace 26 gate355Trace) (2406 + k)).testBit 0)
          ((H - 2406) % 2444) :=
  (preperiodic_wall_mass_law gate355Trace_per chk_preperiodic_gate355).2.1

/-- No Finite Seed Realizes `gate355` (`[3, 5, 5]^∞`) Forever (`no_finite_seed_gate355`). -/
theorem no_finite_seed_gate355 : ∀ Y : Nat, ∃ t, tr Y t ≠ gate355Trace t :=
  (preperiodic_wall_mass_law gate355Trace_per chk_preperiodic_gate355).2.2.2

/-- Exact Periodic Mass Law for `gate25` (`[2, 5]^∞`, `T = 14`, `μ = 0`, `λ = 728`, Density `342/728`):
every finite seed `Y : Nat` matching `gate25Trace` below horizon `H` satisfies
`342 * H ≤ 728 * wt H Y + 8828`, `728 * wt H Y ≤ 342 * H + 1650`, and
`H + 2 ≤ 4 * wt H Y` for all `H ≥ 2`. -/
theorem gate25_mass_law :
    ∀ H Y : Nat, (∀ t, t < H → tr Y t = gate25Trace t) →
      342 * H ≤ 728 * Rule30PeriodTwoMass.wt H Y + 8828 ∧
      728 * Rule30PeriodTwoMass.wt H Y ≤ 342 * H + 1650 ∧
      (2 ≤ H → H + 2 ≤ 4 * Rule30PeriodTwoMass.wt H Y) :=
  (preperiodic_wall_mass_law gate25Trace_per chk_preperiodic_gate25).2.2.1

/-- No Finite Seed Realizes `gate25` (`[2, 5]^∞`) Forever (`no_finite_seed_gate25`). -/
theorem no_finite_seed_gate25 : ∀ Y : Nat, ∃ t, tr Y t ≠ gate25Trace t :=
  (preperiodic_wall_mass_law gate25Trace_per chk_preperiodic_gate25).2.2.2


end Rule30PeriodTwoPreperiodicWalls
end Ruliology.CellularAutomata
