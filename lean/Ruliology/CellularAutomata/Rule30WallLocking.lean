module

public import Ruliology.CellularAutomata.Rule30EtherExpansion
public import Ruliology.CellularAutomata.Rule30SuperluminalWaves
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-!
# Rule 30: interfaces between periodic backgrounds travel right at one cell per step and do not collide

An *interface* is a configuration that agrees with one periodic Rule 30 orbit `E_L` far to the
left and with a different one `E_R` far to the right. Moving interfaces and localized patterns on
a periodic background are the usual carriers of signals in a cellular automaton built to compute.
This module pins down what an interface of Rule 30 can do. `defect`, `ExactLeft` and `ExactRight`
are those of `Rule30EtherExpansion`, and every statement holds for every configuration of the line.

* **Travelling interfaces move one cell per step** (`interface_wave_shift_eq_period`). If
  `evol X p = X (· - d)` with `p ≥ 1` and `X` agrees with a periodic `E_L` on a left half-line and
  with a different periodic `E_R` on a right half-line, then `d = p`. This is a short corollary of
  `Rule30SuperluminalWaves.spatially_periodic`: otherwise `X` is spatially periodic, hence equal to
  both backgrounds.
* **Interface edges** (`backgrounds_stay_distinct`, `exists_interface_right_edge`,
  `interface_edges_travel`, `interface_velocity_bound`). Let `E_L` and `E_R` be orbits that are
  periodic in space and time and different at time 0, and let `X0` agree with `E_L 0` left of `L0`
  and with `E_R 0` right of `R0`. The two backgrounds stay different, the difference of `X0` from
  `E_R` has an exact right edge that moves one cell right per step, and the left edge of its
  difference from `E_L` never passes that right edge by more than `lcm S_L S_R`. An interface whose
  width grows like `t / q` moves at speed at least `(q - 1) / q`.
* **Bounded interfaces eventually travel** (`bounded_interface_eventually_travels`). If the width
  stays bounded, there are `t1 < t2` with `evol (evol X0 t1) (t2 - t1) = evol X0 t1 (· - (t2 - t1))`.
* **Separated interfaces glue** (`separated_interfaces_glue`, `gap_two_interacts`). Any number of
  interfaces of widths at most `Wmax i`, placed in order with gaps of at least `Wmax (i+1) + 3`,
  keep at least two background cells between them for ever, and gluing their separate evolutions
  gives the evolution of the glued row. The gap cannot be lowered to 2: the row `0010100` already
  interacts at the first step.
* **Co-moving cells next to a periodic background are periodic** (`comoving_cells_periodic`). In
  the frame moving one cell right per step (the map `Phi` of `Rule30RingOrbits`, restated here as
  `comov` with its one-way horizon `comov_one_way_horizon`), if `X0` agrees with an
  `(S_R, T_R)`-periodic background right of `uR`, then for every `W` some `j ≤ W` makes each of the
  `W` co-moving cells ending at `uR` exactly periodic, with no transient, of period
  `lcm S_R T_R · 2^j`. This extends the doubling of right-edge periods (`Rule30RightPeriods`,
  `Rule30GateClocks`) from a white right half to any periodic one.
* **Periods of travelling rows** (`comov_flip_xor`, `comov_flip_period_iff`,
  `travelling_period_dvd_white_0001`, `travelling_period_dvd_0001_white`,
  `travelling_period_dvd_white_01`). Changing a row at and left of a cell changes the co-moving
  column through it by a constant (the flip law `Rule30DiagonalWords.diag_succ` in this frame), so
  its periods do not change. For a white block of length `k` before `0001`, a block of `0001` of
  length `k` before white, and a white block before `01`, every period `p` with which the evolved
  row moves one cell right per step is divisible by an explicit power of two once `k` passes an
  explicit threshold (for example `16 ∣ p` for `k ≥ 6` in the first case), whatever lies further
  left and from every start time.

Nothing here concerns the single-seed centre column, and nothing here proves that Rule 30 is not
computationally universal.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30WallLocking

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30EveryKLine (stepLine evol_succ)
open Rule30EtherExpansion (defect ExactLeft ExactRight xorRange evol_zero_fn tower_step_range defect_step_law
  defect_right_edge_iter defect_left_lower_bound exists_exactLeft_of_bound)
open Rule30EvasivenessCertificate (evol_cone)


/-! ## Basic lemmas -/

theorem eq_of_defect_false {E E' : Int → Bool} {x : Int} (h : defect E E' x = false) : E' x = E x := by
  unfold defect at h
  cases ha : E x <;> cases hb : E' x
  · rfl
  · rw [ha, hb] at h; cases h
  · rw [ha, hb] at h; cases h
  · rfl

theorem stepLine_cone_agree (u v : Int → Bool) (x : Int)
    (h : ∀ y : Int, x - 1 ≤ y → y ≤ x + 1 → u y = v y) :
    stepLine u x = stepLine v x :=
  evol_cone 1 u v x (fun y h1 h2 => h y (by omega) (by omega))

theorem periodic_mul_nat (S : Int) (u : Int → Bool) (h : ∀ x, u (x + S) = u x) (n : Nat) (x : Int) :
    u (x + S * (n : Int)) = u x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x + S * ((n + 1 : Nat) : Int) = (x + S * (n : Int)) + S by
      rw [Int.natCast_add, Int.mul_add, show S * ((1 : Nat) : Int) = S by simp, Int.add_assoc]]
    rw [h, ih]

theorem periodic_mul_int (S : Int) (u : Int → Bool) (h : ∀ x, u (x + S) = u x) (q x : Int) :
    u (x + S * q) = u x := by
  cases q with
  | ofNat n => exact periodic_mul_nat S u h n x
  | negSucc n =>
    induction n with
    | zero =>
      have h1 := h (x + S * Int.negSucc 0)
      rw [show x + S * Int.negSucc 0 + S = x by
        change x + S * (-1) + S = x; rw [Int.mul_neg, Int.mul_one]; omega] at h1
      exact h1.symm
    | succ n ih =>
      have h1 := h (x + S * Int.negSucc (n + 1))
      rw [show x + S * Int.negSucc (n + 1) + S = x + S * Int.negSucc n by
        change x + S * (-(n + 2 : Int)) + S = x + S * (-(n + 1 : Int))
        simp only [Int.mul_neg, Int.mul_add, Int.mul_one]; omega] at h1
      exact h1.symm.trans ih

theorem periodic_mul_dvd (S1 S2 : Nat) (h12 : S1 ∣ S2) (u : Int → Bool)
    (h : ∀ x, u (x + (S1 : Int)) = u x) :
    ∀ x, u (x + (S2 : Int)) = u x := by
  obtain ⟨k, hk⟩ := h12
  intro x; rw [hk, Int.natCast_mul]
  exact periodic_mul_nat (S1 : Int) u h k x

theorem exists_exactRight_of_bound (x0 B : Int) (D : Int → Bool)
    (hB : ∀ x, B < x → D x = false) (hx0 : D x0 = true) :
    ∃ R : Int, x0 ≤ R ∧ R ≤ B ∧ ExactRight R D := by
  have hxB : x0 ≤ B := by
    by_cases h : x0 ≤ B
    · exact h
    · exfalso; have := hB x0 (by omega); rw [this] at hx0; cases hx0
  have haux : ∀ n : Nat, ∀ b : Int, (∀ x, b < x → D x = false) →
      (∃ x, b - (n : Int) ≤ x ∧ x ≤ b ∧ D x = true) →
      ∃ R, b - (n : Int) ≤ R ∧ R ≤ b ∧ ExactRight R D := by
    intro n; induction n with
    | zero =>
      intro b hb ⟨x, hx1, hx2, hDx⟩
      have hxb : x = b := by omega
      subst hxb; exact ⟨x, by omega, by omega, hDx, hb⟩
    | succ n ih =>
      intro b hb ⟨x, hx1, hx2, hDx⟩
      cases hDb : D b with
      | true => exact ⟨b, by omega, by omega, hDb, hb⟩
      | false =>
        have hb1 : ∀ y, b - 1 < y → D y = false := by
          intro y hy
          by_cases hyb : b < y
          · exact hb y hyb
          · have : y = b := by omega
            subst this; exact hDb
        have hxlt : x ≤ b - 1 := by
          by_cases h : x ≤ b - 1
          · exact h
          · have hxb : x = b := by omega
            rw [hxb, hDb] at hDx; cases hDx
        obtain ⟨R, hR1, hR2, hRex⟩ := ih (b - 1) hb1 ⟨x, by omega, hxlt, hDx⟩
        exact ⟨R, by omega, by omega, hRex⟩
  obtain ⟨R, hR1, hR2, hRex⟩ := haux (B - x0).toNat B hB ⟨x0, by omega, hxB, hx0⟩
  exact ⟨R, by omega, hR2, hRex⟩

/-! ## Travelling interfaces -/

/-- A configuration that returns after `p ≥ 1` steps moved `d` cells to the right, and agrees with
a periodic background `E_L` on a left half-line and with a different periodic background `E_R` on a
right half-line, has `d = p`. Otherwise `Rule30SuperluminalWaves.spatially_periodic` makes it
spatially periodic, so it equals each background everywhere. -/
theorem interface_wave_shift_eq_period
    (E_L E_R : Int → Bool) (S_L S_R : Nat) (hSL : 1 ≤ S_L) (hSR : 1 ≤ S_R)
    (hperL : ∀ x, E_L (x + (S_L : Int)) = E_L x)
    (hperR : ∀ x, E_R (x + (S_R : Int)) = E_R x)
    (hneq : ∃ x : Int, E_L x ≠ E_R x)
    (p : Nat) (_hp : 1 ≤ p) (d : Int)
    (L0 R0 : Int) (X0 : Int → Bool)
    (hwave : ∀ x : Int, evol X0 p x = X0 (x - d))
    (hleft : ∀ x : Int, x ≤ L0 → X0 x = E_L x)
    (hright : ∀ x : Int, R0 ≤ x → X0 x = E_R x) : d = (p : Int) := by
  refine Classical.byContradiction fun hd => ?_
  obtain ⟨P, hP, hper⟩ := Rule30SuperluminalWaves.spatially_periodic (k := p) (d := -d)
    (by omega) (fun i => by rw [hwave, Int.sub_eq_add_neg])
  obtain ⟨x, hx⟩ := hneq
  apply hx
  have hX : ∀ q : Int, X0 (x + (P : Int) * q) = X0 x :=
    fun q => periodic_mul_int P X0 (fun y => hper y) q x
  -- a multiple of `S * P` that reaches past both cut points
  have far : ∀ S : Nat, 1 ≤ S → ∀ N : Int, 0 ≤ N → N ≤ ((S : Int) * P) * N := by
    intro S hS N hN
    have hA : (1 : Int) ≤ (S : Int) * P := by
      have := Nat.mul_le_mul hS hP
      exact_mod_cast this
    have := Int.mul_le_mul_of_nonneg_right hA hN
    simpa using this
  let N : Int := (if x - L0 < 0 then L0 - x else x - L0) + (if R0 - x < 0 then x - R0 else R0 - x) + 1
  have hN : 0 ≤ N := by simp only [N]; split <;> split <;> omega
  have hNL : x - L0 ≤ N := by simp only [N]; split <;> split <;> omega
  have hNR : R0 - x ≤ N := by simp only [N]; split <;> split <;> omega
  have hfarL := far S_L hSL N hN
  have hfarR := far S_R hSR N hN
  have eL : E_L x = X0 x := by
    rw [← periodic_mul_int (S_L : Int) E_L hperL ((P : Int) * -N) x,
      ← hleft _ (by rw [← Int.mul_assoc, Int.mul_neg]; omega),
      show (S_L : Int) * ((P : Int) * -N) = (P : Int) * (-((S_L : Int) * N)) by
        rw [Int.mul_left_comm, Int.mul_neg],
      hX]
  have eR : E_R x = X0 x := by
    rw [← periodic_mul_int (S_R : Int) E_R hperR ((P : Int) * N) x,
      ← hright _ (by rw [← Int.mul_assoc]; omega),
      show (S_R : Int) * ((P : Int) * N) = (P : Int) * ((S_R : Int) * N) by
        rw [Int.mul_left_comm],
      hX]
  rw [eL, eR]

/-! ## The edges of an interface -/

/-- Elementary finite pigeonhole on `f : Nat → Nat` bounded by `< M`:
some `t1 < t2` (`t2 ≤ M`) satisfy `f t1 = f t2`. -/
theorem pigeonhole_nat (M : Nat) (f : Nat → Nat) (hf : ∀ i, f i < M) :
    ∃ t1 t2 : Nat, t1 < t2 ∧ f t1 = f t2 := by
  have haux : ∀ (n : Nat) (g : Nat → Nat), (∀ i, i ≤ n → g i < n) →
      ∃ a b, a < b ∧ b ≤ n ∧ g a = g b := by
    intro n; induction n with
    | zero => intro g hg; exfalso; have := hg 0 (Nat.le_refl 0); omega
    | succ n ih =>
      intro g hg
      by_cases hex : ∃ i, i ≤ n ∧ g i = g (n + 1)
      · obtain ⟨i, hi, heq⟩ := hex
        exact ⟨i, n + 1, by omega, Nat.le_refl _, heq⟩
      · -- Map values `< n + 1` excluding `g (n + 1)` into `< n`:
        let g' (i : Nat) : Nat := if g i < g (n + 1) then g i else g i - 1
        have hg' : ∀ i, i ≤ n → g' i < n := by
          intro i hi
          have hlt := hg i (by omega)
          have hlt_n := hg (n + 1) (Nat.le_refl _)
          have hne : g i ≠ g (n + 1) := fun h => hex ⟨i, hi, h⟩
          dsimp only [g']; split <;> omega
        obtain ⟨a, b, hab, hbn, heq'⟩ := ih g' hg'
        refine ⟨a, b, hab, by omega, ?_⟩
        have hnea : g a ≠ g (n + 1) := fun h => hex ⟨a, by omega, h⟩
        have hneb : g b ≠ g (n + 1) := fun h => hex ⟨b, by omega, h⟩
        dsimp only [g'] at heq'
        split at heq' <;> split at heq' <;> omega
  obtain ⟨a, b, hab, _, heq⟩ := haux M f (fun i _ => hf i)
  exact ⟨a, b, hab, heq⟩

/-- Pack a window `[start, start + len - 1]` of `u : Int → Bool` into a `Nat < 2^len`. -/
def packWindow (u : Int → Bool) (start : Int) : Nat → Nat
  | 0 => 0
  | len + 1 => (if u start then 1 else 0) + 2 * packWindow u (start + 1) len

theorem packWindow_lt (u : Int → Bool) (start : Int) (len : Nat) :
    packWindow u start len < 2 ^ len := by
  induction len generalizing start with
  | zero => simp [packWindow]
  | succ len ih =>
    unfold packWindow
    have h := ih (start + 1)
    rw [Nat.pow_succ]
    cases u start <;> simp <;> omega

theorem packWindow_inj (u v : Int → Bool) (s1 s2 : Int) (len : Nat)
    (heq : packWindow u s1 len = packWindow v s2 len) :
    ∀ i : Nat, i < len → u (s1 + (i : Int)) = v (s2 + (i : Int)) := by
  induction len generalizing s1 s2 with
  | zero => intro i hi; omega
  | succ len ih =>
    unfold packWindow at heq
    have h0 : u s1 = v s2 := by
      cases hu : u s1 <;> cases hv : v s2 <;> simp_all <;> omega
    have htail : packWindow u (s1 + 1) len = packWindow v (s2 + 1) len := by
      rw [h0] at heq; omega
    intro i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := ih (s1 + 1) (s2 + 1) htail i (by omega)
      rw [show s1 + ((i + 1 : Nat) : Int) = s1 + 1 + (i : Int) by omega,
          show s2 + ((i + 1 : Nat) : Int) = s2 + 1 + (i : Int) by omega]
      exact this

private theorem interface_lock_parts
    (E_L E_R : Nat → Int → Bool) (S_L S_R T_L T_R : Nat)
    (hSL : 1 ≤ S_L) (hSR : 1 ≤ S_R) (hTL : 1 ≤ T_L) (hTR : 1 ≤ T_R)
    (hEL_step : ∀ t, E_L (t + 1) = stepLine (E_L t))
    (hER_step : ∀ t, E_R (t + 1) = stepLine (E_R t))
    (hEL_sper : ∀ t x, E_L t (x + (S_L : Int)) = E_L t x)
    (hER_sper : ∀ t x, E_R t (x + (S_R : Int)) = E_R t x)
    (hEL_tper : ∀ t x, E_L (t + T_L) x = E_L t x)
    (hER_tper : ∀ t x, E_R (t + T_R) x = E_R t x)
    (hneq0 : ∃ x : Int, E_L 0 x ≠ E_R 0 x)
    (L0 R0 : Int) (X0 : Int → Bool)
    (hleft0 : ∀ x : Int, x < L0 → X0 x = E_L 0 x)
    (hright0 : ∀ x : Int, R0 < x → X0 x = E_R 0 x) :
    let S_LR := Nat.lcm S_L S_R
    (∀ t : Nat, ∃ x : Int, E_L t x ≠ E_R t x) ∧
    (∃ R_star0 : Int,
      ExactRight R_star0 (defect (E_R 0) X0) ∧
      (∀ t : Nat,
        ExactRight (R_star0 + (t : Int)) (defect (E_R t) (evol X0 t)) ∧
        ∃ L_t : Int,
          ExactLeft L_t (defect (E_L t) (evol X0 t)) ∧
          (R_star0 + (t : Int)) - L_t ≥ -(S_LR : Int)) ∧
      (∀ (q : Nat) (C : Int) (t : Nat) (L_t : Int), 1 ≤ q →
        ExactLeft L_t (defect (E_L t) (evol X0 t)) →
        (R_star0 + (t : Int)) - L_t ≤ (t : Int) / (q : Int) + C →
        ((q : Int) - 1) * (t : Int) - (q : Int) * C ≤ (q : Int) * (L_t - R_star0)) ∧
      (∀ Wmax : Nat,
        (∀ t : Nat, ∀ L_t : Int, ExactLeft L_t (defect (E_L t) (evol X0 t)) →
          (R_star0 + (t : Int)) - L_t ≤ (Wmax : Int)) →
        ∃ t1 t2 : Nat, t1 < t2 ∧
          ∀ x : Int, evol (evol X0 t1) (t2 - t1) x = evol X0 t1 (x - ((t2 - t1 : Nat) : Int)))) := by
  intro S_LR
  have hS_LR_pos : 1 ≤ S_LR := by
    have hposL : 0 < S_L := by omega
    have hposR : 0 < S_R := by omega
    have hne : Nat.lcm S_L S_R ≠ 0 := by
      intro h0
      have h1 : S_L * S_R = Nat.gcd S_L S_R * Nat.lcm S_L S_R := (Nat.gcd_mul_lcm S_L S_R).symm
      rw [h0, Nat.mul_zero] at h1
      have : 0 < S_L * S_R := Nat.mul_pos hposL hposR
      omega
    omega
  have hT_LR_pos : 1 ≤ T_L * T_R := Nat.mul_le_mul hTL hTR
  have hEL_iter : ∀ t, E_L t = evol (E_L 0) t := by
    intro t; induction t with | zero => rfl | succ t ih => rw [hEL_step, ih]; rfl
  have hER_iter : ∀ t, E_R t = evol (E_R 0) t := by
    intro t; induction t with | zero => rfl | succ t ih => rw [hER_step, ih]; rfl
  have hEL_tper_mul : ∀ k t x, E_L (t + T_L * k) x = E_L t x := by
    intro k; induction k with
    | zero => intro t x; simp
    | succ k ih =>
      intro t x; rw [show t + T_L * (k + 1) = (t + T_L * k) + T_L by rw [Nat.mul_add, Nat.mul_one]; omega]
      rw [hEL_tper, ih]
  have hER_tper_mul : ∀ k t x, E_R (t + T_R * k) x = E_R t x := by
    intro k; induction k with
    | zero => intro t x; simp
    | succ k ih =>
      intro t x; rw [show t + T_R * (k + 1) = (t + T_R * k) + T_R by rw [Nat.mul_add, Nat.mul_one]; omega]
      rw [hER_tper, ih]
  -- Non-merging: `∀ t, ∃ x, E_L t x ≠ E_R t x`:
  have hnonmerge : ∀ t : Nat, ∃ x : Int, E_L t x ≠ E_R t x := by
    intro t
    apply Classical.byContradiction; intro hsame
    have heq_t : E_L t = E_R t := by
      funext x; apply Classical.byContradiction; intro hne; exact hsame ⟨x, hne⟩
    have heq_ge : ∀ s : Nat, E_L (t + s) = E_R (t + s) := by
      intro s; induction s with
      | zero => exact heq_t
      | succ s ih => rw [← Nat.add_assoc, hEL_step, hER_step, ih]
    let T_LR := T_L * T_R
    have hmul_ge : t ≤ T_LR * (t + 1) := by
      have h1 : 1 * (t + 1) ≤ T_LR * (t + 1) := Nat.mul_le_mul_right (t + 1) hT_LR_pos
      omega
    have h0_eq : ∀ x, E_L 0 x = E_R 0 x := by
      intro x
      have hL : E_L (T_LR * (t + 1)) x = E_L 0 x := by
        have := hEL_tper_mul (T_R * (t + 1)) 0 x
        simpa [T_LR, Nat.mul_assoc] using this
      have hR : E_R (T_LR * (t + 1)) x = E_R 0 x := by
        have := hER_tper_mul (T_L * (t + 1)) 0 x
        have heq_arg : T_R * (T_L * (t + 1)) = T_LR * (t + 1) := by
          dsimp only [T_LR]; rw [← Nat.mul_assoc, Nat.mul_comm T_R T_L]
        simpa [heq_arg] using this
      have hmid := congrFun (heq_ge (T_LR * (t + 1) - t)) x
      rw [show t + (T_LR * (t + 1) - t) = T_LR * (t + 1) by omega] at hmid
      exact hL.symm.trans (hmid.trans hR)
    obtain ⟨x0, hx0⟩ := hneq0
    exact hx0 (h0_eq x0)
  -- Helper: any `S_LR`-periodic nonzero function takes `true` in every block `[a, a + S_LR - 1]`:
  have hex_block : ∀ (t : Nat) (a : Int), ∃ x : Int, a ≤ x ∧ x < a + (S_LR : Int) ∧ E_L t x ≠ E_R t x := by
    intro t a
    obtain ⟨x0, hx0⟩ := hnonmerge t
    have hEL_S : ∀ z, E_L t (z + (S_LR : Int)) = E_L t z :=
      periodic_mul_dvd S_L S_LR (Nat.dvd_lcm_left S_L S_R) (E_L t) (hEL_sper t)
    have hER_S : ∀ z, E_R t (z + (S_LR : Int)) = E_R t z :=
      periodic_mul_dvd S_R S_LR (Nat.dvd_lcm_right S_L S_R) (E_R t) (hER_sper t)
    let r : Int := (x0 - a) % (S_LR : Int)
    have hr1 : 0 ≤ r := Int.emod_nonneg (x0 - a) (by omega)
    have hr2 : r < (S_LR : Int) := Int.emod_lt_of_pos (x0 - a) (by omega)
    let q : Int := (x0 - a) / (S_LR : Int)
    have hdecomp : x0 = (a + r) + (S_LR : Int) * q := by
      have := Int.mul_ediv_add_emod (x0 - a) (S_LR : Int)
      dsimp only [q, r]; omega
    refine ⟨a + r, by omega, by omega, ?_⟩
    rw [← periodic_mul_int (S_LR : Int) (E_L t) hEL_S q (a + r),
        ← periodic_mul_int (S_LR : Int) (E_R t) hER_S q (a + r), ← hdecomp]
    exact hx0
  -- Find `R_star0` using `hex_block 0 (L0 - S_LR)`:
  obtain ⟨x_wit, _, hx_lt, hx_ne⟩ := hex_block 0 (L0 - (S_LR : Int))
  have hDR0_wit : defect (E_R 0) X0 x_wit = true := by
    unfold defect; rw [hleft0 x_wit (by omega)]
    cases ha : E_R 0 x_wit <;> cases hb : E_L 0 x_wit
    · exfalso; exact hx_ne (hb.trans ha.symm)
    · rfl
    · rfl
    · exfalso; exact hx_ne (hb.trans ha.symm)
  have hDR0_ub : ∀ x, R0 < x → defect (E_R 0) X0 x = false := by
    intro x hx; unfold defect; rw [hright0 x hx]; cases E_R 0 x <;> rfl
  obtain ⟨R_star0, _, _, hR_star0⟩ := exists_exactRight_of_bound x_wit R0 (defect (E_R 0) X0) hDR0_ub hDR0_wit
  refine ⟨hnonmerge, R_star0, hR_star0, ?_, ?_, ?_⟩
  · -- Part 1: exact right-front lock and `R_*(t) - L_*(t) ≥ -S_LR`:
    intro t
    have hRt : ExactRight (R_star0 + (t : Int)) (defect (E_R t) (evol X0 t)) := by
      rw [hER_iter t]; exact defect_right_edge_iter t (E_R 0) X0 R_star0 hR_star0
    -- Find a witness for `defect (E_L t) (evol X0 t)` to the right of `R_star0 + t`:
    obtain ⟨y_wit, hy1, _, hy_ne⟩ := hex_block t (R_star0 + (t : Int) + 1)
    have hX_y : evol X0 t y_wit = E_R t y_wit := eq_of_defect_false (hRt.2 y_wit (by omega))
    have hDL_wit : defect (E_L t) (evol X0 t) y_wit = true := by
      unfold defect; rw [hX_y]
      cases ha : E_L t y_wit <;> cases hb : E_R t y_wit
      · exfalso; exact hy_ne (ha.trans hb.symm)
      · rfl
      · rfl
      · exfalso; exact hy_ne (ha.trans hb.symm)
    have hDL_lb : ∀ x, x < L0 - (t : Int) → defect (E_L t) (evol X0 t) x = false := by
      rw [hEL_iter t]
      exact defect_left_lower_bound t (E_L 0) X0 L0 (fun x hx => by
        unfold defect; rw [hleft0 x hx]; cases E_L 0 x <;> rfl)
    obtain ⟨L_t, _, _, hLt⟩ := exists_exactLeft_of_bound (L0 - (t : Int)) y_wit _ hDL_lb hDL_wit
    -- Prove `R_star0 + t - L_t ≥ -S_LR` using `hex_block t (L_t - S_LR)`:
    obtain ⟨z_wit, hz1, hz2, hz_ne⟩ := hex_block t (L_t - (S_LR : Int))
    have hX_z : evol X0 t z_wit = E_L t z_wit := eq_of_defect_false (hLt.2 z_wit (by omega))
    have hDR_z : defect (E_R t) (evol X0 t) z_wit = true := by
      unfold defect; rw [hX_z]
      cases ha : E_R t z_wit <;> cases hb : E_L t z_wit
      · exfalso; exact hz_ne (hb.trans ha.symm)
      · rfl
      · rfl
      · exfalso; exact hz_ne (hb.trans ha.symm)
    have hz_le_R : z_wit ≤ R_star0 + (t : Int) := by
      by_cases h : z_wit ≤ R_star0 + (t : Int)
      · exact h
      · exfalso; have := hRt.2 z_wit (by omega); rw [this] at hDR_z; cases hDR_z
    exact ⟨hRt, L_t, hLt, by omega⟩
  · -- Part 2: Sublinear-width velocity lock:
    intro q C t L_t hq _ hsub
    have hmul : (q : Int) * ((t : Int) / (q : Int)) ≤ (t : Int) := by
      have h1 := Int.mul_ediv_add_emod (t : Int) (q : Int)
      have h2 := Int.emod_nonneg (t : Int) (by omega : (q : Int) ≠ 0)
      omega
    have hle1 : (q : Int) * (R_star0 + (t : Int) - L_t) ≤ (q : Int) * ((t : Int) / (q : Int) + C) :=
      Int.mul_le_mul_of_nonneg_left hsub (by omega)
    rw [Int.mul_add] at hle1
    have h1 : (q : Int) * (R_star0 + (t : Int) - L_t) = (q : Int) * (t : Int) - (q : Int) * (L_t - R_star0) := by
      have : R_star0 + (t : Int) - L_t = (t : Int) - (L_t - R_star0) := by omega
      rw [this, Int.mul_sub]
    have h2 : ((q : Int) - 1) * (t : Int) = (q : Int) * (t : Int) - (t : Int) := by
      rw [Int.sub_mul, Int.one_mul]
    omega
  · -- Part 3: Automatic ultimate periodicity into `Σ_p^{(+1)}` under bounded width `Wmax`:
    intro Wmax hWmax
    let T_LR := T_L * T_R
    -- Encode state at time `t` as a single `Nat < T_LR * S_LR * 2^(Wmax + 1)`:
    let len := Wmax + 1
    let enc (t : Nat) : Nat :=
      let a := t % T_LR
      let b := ((R_star0 + (t : Int)) % (S_LR : Int)).toNat
      let c := packWindow (evol X0 t) (R_star0 + (t : Int) - (Wmax : Int)) len
      (a * S_LR + b) * (2 ^ len) + c
    have henc_lt : ∀ t, enc t < T_LR * S_LR * (2 ^ len) := by
      intro t; dsimp only [enc]
      have ha : t % T_LR < T_LR := Nat.mod_lt t (by omega)
      have hb : ((R_star0 + (t : Int)) % (S_LR : Int)).toNat < S_LR := by
        have h1 := Int.emod_nonneg (R_star0 + (t : Int)) (by omega : (S_LR : Int) ≠ 0)
        have h2 := Int.emod_lt_of_pos (R_star0 + (t : Int)) (by omega : 0 < (S_LR : Int))
        omega
      have hc : packWindow (evol X0 t) (R_star0 + (t : Int) - (Wmax : Int)) len < 2 ^ len :=
        packWindow_lt _ _ len
      have hab : t % T_LR * S_LR + ((R_star0 + (t : Int)) % (S_LR : Int)).toNat < T_LR * S_LR := by
        have h1 : (t % T_LR + 1) * S_LR ≤ T_LR * S_LR := Nat.mul_le_mul_right S_LR (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have h1 : (t % T_LR * S_LR + ((R_star0 + (t : Int)) % (S_LR : Int)).toNat + 1) * 2 ^ len ≤
          T_LR * S_LR * 2 ^ len := Nat.mul_le_mul_right (2 ^ len) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    obtain ⟨t1, t2, hlt, heq⟩ := pigeonhole_nat (T_LR * S_LR * (2 ^ len)) enc henc_lt
    -- Unpack `enc t1 = enc t2` into `a1 = a2`, `b1 = b2`, `c1 = c2`:
    have hc_eq : packWindow (evol X0 t1) (R_star0 + (t1 : Int) - (Wmax : Int)) len =
        packWindow (evol X0 t2) (R_star0 + (t2 : Int) - (Wmax : Int)) len := by
      dsimp only [enc] at heq
      have hc1 := packWindow_lt (evol X0 t1) (R_star0 + (t1 : Int) - (Wmax : Int)) len
      have hc2 := packWindow_lt (evol X0 t2) (R_star0 + (t2 : Int) - (Wmax : Int)) len
      have hmod := congrArg (· % 2 ^ len) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hmod
      exact hmod
    have hab_eq : t1 % T_LR * S_LR + ((R_star0 + (t1 : Int)) % (S_LR : Int)).toNat =
        t2 % T_LR * S_LR + ((R_star0 + (t2 : Int)) % (S_LR : Int)).toNat := by
      dsimp only [enc] at heq
      have hpos : 0 < 2 ^ len := Nat.two_pow_pos len
      have hdiv := congrArg (· / 2 ^ len) heq
      have hc1 := packWindow_lt (evol X0 t1) (R_star0 + (t1 : Int) - (Wmax : Int)) len
      have hc2 := packWindow_lt (evol X0 t2) (R_star0 + (t2 : Int) - (Wmax : Int)) len
      rw [Nat.mul_comm _ (2 ^ len), Nat.mul_comm _ (2 ^ len),
          Nat.mul_add_div hpos, Nat.mul_add_div hpos,
          Nat.div_eq_of_lt hc1, Nat.div_eq_of_lt hc2, Nat.add_zero, Nat.add_zero] at hdiv
      exact hdiv
    have hb1_lt : ((R_star0 + (t1 : Int)) % (S_LR : Int)).toNat < S_LR := by
      have h1 := Int.emod_nonneg (R_star0 + (t1 : Int)) (by omega : (S_LR : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos (R_star0 + (t1 : Int)) (by omega : 0 < (S_LR : Int))
      omega
    have hb2_lt : ((R_star0 + (t2 : Int)) % (S_LR : Int)).toNat < S_LR := by
      have h1 := Int.emod_nonneg (R_star0 + (t2 : Int)) (by omega : (S_LR : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos (R_star0 + (t2 : Int)) (by omega : 0 < (S_LR : Int))
      omega
    have ha_eq : t1 % T_LR = t2 % T_LR := by
      have hdiv := congrArg (· / S_LR) hab_eq
      rw [Nat.mul_comm _ S_LR, Nat.mul_comm _ S_LR,
          Nat.mul_add_div (by omega : 0 < S_LR), Nat.mul_add_div (by omega : 0 < S_LR),
          Nat.div_eq_of_lt hb1_lt, Nat.div_eq_of_lt hb2_lt, Nat.add_zero, Nat.add_zero] at hdiv
      exact hdiv
    have hb_eq : (R_star0 + (t1 : Int)) % (S_LR : Int) = (R_star0 + (t2 : Int)) % (S_LR : Int) := by
      have hmod := congrArg (· % S_LR) hab_eq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hb1_lt, Nat.mod_eq_of_lt hb2_lt] at hmod
      have h1 := Int.emod_nonneg (R_star0 + (t1 : Int)) (by omega : (S_LR : Int) ≠ 0)
      have h2 := Int.emod_nonneg (R_star0 + (t2 : Int)) (by omega : (S_LR : Int) ≠ 0)
      omega
    -- Hence `T_LR ∣ (t2 - t1)` and `S_LR ∣ (t2 - t1)`!
    let p : Nat := t2 - t1
    have hp_T : T_LR ∣ p := by
      have h1 := Nat.div_add_mod t1 T_LR
      have h2 := Nat.div_add_mod t2 T_LR
      have hle : t1 / T_LR ≤ t2 / T_LR := Nat.div_le_div_right (by omega)
      refine ⟨t2 / T_LR - t1 / T_LR, ?_⟩
      rw [Nat.mul_sub]
      dsimp only [p]; omega
    have hp_S : S_LR ∣ p := by
      have h1 : ((t2 - t1 : Nat) : Int) % (S_LR : Int) = 0 := by
        have hsub : ((R_star0 + (t2 : Int)) - (R_star0 + (t1 : Int))) % (S_LR : Int) = 0 := by
          rw [Int.sub_emod, hb_eq, Int.sub_self, Int.zero_emod]
        rw [show (R_star0 + (t2 : Int)) - (R_star0 + (t1 : Int)) = ((t2 - t1 : Nat) : Int) by omega] at hsub
        exact hsub
      have h2 : ((p % S_LR : Nat) : Int) = 0 := (Int.natCast_emod p S_LR).trans h1
      exact Nat.dvd_of_mod_eq_zero (Int.ofNat.inj h2)
    -- Show `E_L t2 x = E_L t1 (x - p)` and `E_R t2 x = E_R t1 (x - p)` for all `x`:
    have hEL_shift : ∀ x, E_L t2 x = E_L t1 (x - (p : Int)) := by
      intro x
      obtain ⟨kT, hkT⟩ := hp_T
      have ht_eq : E_L t2 x = E_L t1 x := by
        rw [show t2 = t1 + T_L * (T_R * kT) by dsimp only [p, T_LR] at hkT; rw [← Nat.mul_assoc]; omega]
        exact hEL_tper_mul (T_R * kT) t1 x
      have hx_eq : E_L t1 x = E_L t1 (x - (p : Int)) := by
        have hS := periodic_mul_dvd S_L p (Nat.dvd_trans (Nat.dvd_lcm_left S_L S_R) hp_S) (E_L t1) (hEL_sper t1) (x - (p : Int))
        rw [show x - (p : Int) + (p : Int) = x by omega] at hS
        exact hS
      exact ht_eq.trans hx_eq
    have hER_shift : ∀ x, E_R t2 x = E_R t1 (x - (p : Int)) := by
      intro x
      obtain ⟨kT, hkT⟩ := hp_T
      have ht_eq : E_R t2 x = E_R t1 x := by
        rw [show t2 = t1 + T_R * (T_L * kT) by
          dsimp only [p, T_LR] at hkT; rw [← Nat.mul_assoc, Nat.mul_comm T_R T_L]; omega]
        exact hER_tper_mul (T_L * kT) t1 x
      have hx_eq : E_R t1 x = E_R t1 (x - (p : Int)) := by
        have hS := periodic_mul_dvd S_R p (Nat.dvd_trans (Nat.dvd_lcm_right S_L S_R) hp_S) (E_R t1) (hER_sper t1) (x - (p : Int))
        rw [show x - (p : Int) + (p : Int) = x by omega] at hS
        exact hS
      exact ht_eq.trans hx_eq
    -- Finally, prove `evol (evol X0 t1) p x = evol X0 t1 (x - p)` on all 3 regions:
    refine ⟨t1, t2, hlt, ?_⟩
    intro x
    rw [Rule30FiniteRoots.evol_add, show t1 + (t2 - t1) = t2 by omega]
    by_cases hgt : R_star0 + (t2 : Int) < x
    · -- Right region: both equal `E_R`:
      have hRt1 : ExactRight (R_star0 + (t1 : Int)) (defect (E_R t1) (evol X0 t1)) := by
        rw [hER_iter t1]; exact defect_right_edge_iter t1 (E_R 0) X0 R_star0 hR_star0
      have hRt2 : ExactRight (R_star0 + (t2 : Int)) (defect (E_R t2) (evol X0 t2)) := by
        rw [hER_iter t2]; exact defect_right_edge_iter t2 (E_R 0) X0 R_star0 hR_star0
      have hx2 : evol X0 t2 x = E_R t2 x := eq_of_defect_false (hRt2.2 x hgt)
      have hx1 : evol X0 t1 (x - (p : Int)) = E_R t1 (x - (p : Int)) :=
        eq_of_defect_false (hRt1.2 (x - (p : Int)) (by dsimp only [p]; omega))
      rw [hx2, hx1, hER_shift x]
    · by_cases hltW : x < R_star0 + (t2 : Int) - (Wmax : Int)
      · -- Left region: both equal `E_L` since `L_t ≥ R_star0 + t - Wmax`:
        have hLeft_eq : ∀ s : Nat, ∀ z : Int, z < R_star0 + (s : Int) - (Wmax : Int) →
            evol X0 s z = E_L s z := by
          intro s z hz
          have hRs : ExactRight (R_star0 + (s : Int)) (defect (E_R s) (evol X0 s)) := by
            rw [hER_iter s]; exact defect_right_edge_iter s (E_R 0) X0 R_star0 hR_star0
          obtain ⟨y_wit, hy1, _, hy_ne⟩ := hex_block s (R_star0 + (s : Int) + 1)
          have hX_y : evol X0 s y_wit = E_R s y_wit := eq_of_defect_false (hRs.2 y_wit (by omega))
          have hDL_wit : defect (E_L s) (evol X0 s) y_wit = true := by
            unfold defect; rw [hX_y]
            cases ha : E_L s y_wit <;> cases hb : E_R s y_wit
            · exfalso; exact hy_ne (ha.trans hb.symm)
            · rfl
            · rfl
            · exfalso; exact hy_ne (ha.trans hb.symm)
          have hDL_lb : ∀ w, w < L0 - (s : Int) → defect (E_L s) (evol X0 s) w = false := by
            rw [hEL_iter s]
            exact defect_left_lower_bound s (E_L 0) X0 L0 (fun w hw => by
              unfold defect; rw [hleft0 w hw]; cases E_L 0 w <;> rfl)
          obtain ⟨Ls, _, _, hLs⟩ := exists_exactLeft_of_bound (L0 - (s : Int)) y_wit _ hDL_lb hDL_wit
          have hW := hWmax s Ls hLs
          exact eq_of_defect_false (hLs.2 z (by omega))
        rw [hLeft_eq t2 x hltW, hLeft_eq t1 (x - (p : Int)) (by dsimp only [p]; omega), hEL_shift x]
      · -- Middle window `[R_star0 + t2 - Wmax, R_star0 + t2]`: agrees by `packWindow_inj`!
        let idx : Nat := (x - (R_star0 + (t2 : Int) - (Wmax : Int))).toNat
        have hidx_lt : idx < len := by dsimp only [idx, len]; omega
        have hwin := packWindow_inj _ _ _ _ len hc_eq idx hidx_lt
        have he1 : R_star0 + (t1 : Int) - (Wmax : Int) + (idx : Int) = x - (p : Int) := by
          dsimp only [idx, p]; omega
        have he2 : R_star0 + (t2 : Int) - (Wmax : Int) + (idx : Int) = x := by
          dsimp only [idx]; omega
        rw [he1, he2] at hwin
        exact hwin.symm


/-- An exact right edge is unique. -/
theorem ExactRight.unique {R R' : Int} {D : Int → Bool} (h : ExactRight R D) (h' : ExactRight R' D) :
    R = R' := by
  rcases Int.lt_trichotomy R R' with hlt | heq | hgt
  · have := h.2 R' hlt; rw [h'.1] at this; cases this
  · exact heq
  · have := h'.2 R hgt; rw [h.1] at this; cases this

/-- Two distinct recurrent spatially periodic orbits stay distinct at every time. -/
theorem backgrounds_stay_distinct
    (E_L E_R : Nat → Int → Bool) (S_L S_R T_L T_R : Nat)
    (hSL : 1 ≤ S_L) (hSR : 1 ≤ S_R) (hTL : 1 ≤ T_L) (hTR : 1 ≤ T_R)
    (hEL_step : ∀ t, E_L (t + 1) = stepLine (E_L t))
    (hER_step : ∀ t, E_R (t + 1) = stepLine (E_R t))
    (hEL_sper : ∀ t x, E_L t (x + (S_L : Int)) = E_L t x)
    (hER_sper : ∀ t x, E_R t (x + (S_R : Int)) = E_R t x)
    (hEL_tper : ∀ t x, E_L (t + T_L) x = E_L t x)
    (hER_tper : ∀ t x, E_R (t + T_R) x = E_R t x)
    (hneq0 : ∃ x : Int, E_L 0 x ≠ E_R 0 x) :
    ∀ t : Nat, ∃ x : Int, E_L t x ≠ E_R t x :=
  (interface_lock_parts E_L E_R S_L S_R T_L T_R hSL hSR hTL hTR hEL_step hER_step hEL_sper hER_sper
    hEL_tper hER_tper hneq0 0 0 (fun x => if x < 0 then E_L 0 x else E_R 0 x)
    (fun _ hx => ite_eq_left hx) (fun _ hx => ite_eq_right (by omega))).1

/-- A row that agrees with the background `E_L 0` far left and with a different background `E_R 0`
far right differs from `E_R 0` somewhere, and the difference has an exact right edge. -/
theorem exists_interface_right_edge
    (E_L E_R : Nat → Int → Bool) (S_L S_R T_L T_R : Nat)
    (hSL : 1 ≤ S_L) (hSR : 1 ≤ S_R) (hTL : 1 ≤ T_L) (hTR : 1 ≤ T_R)
    (hEL_step : ∀ t, E_L (t + 1) = stepLine (E_L t))
    (hER_step : ∀ t, E_R (t + 1) = stepLine (E_R t))
    (hEL_sper : ∀ t x, E_L t (x + (S_L : Int)) = E_L t x)
    (hER_sper : ∀ t x, E_R t (x + (S_R : Int)) = E_R t x)
    (hEL_tper : ∀ t x, E_L (t + T_L) x = E_L t x)
    (hER_tper : ∀ t x, E_R (t + T_R) x = E_R t x)
    (hneq0 : ∃ x : Int, E_L 0 x ≠ E_R 0 x)
    (L0 R0 : Int) (X0 : Int → Bool)
    (hleft0 : ∀ x : Int, x < L0 → X0 x = E_L 0 x)
    (hright0 : ∀ x : Int, R0 < x → X0 x = E_R 0 x) :
    ∃ R : Int, ExactRight R (defect (E_R 0) X0) :=
  let ⟨R, hR, _⟩ := (interface_lock_parts E_L E_R S_L S_R T_L T_R hSL hSR hTL hTR hEL_step hER_step hEL_sper hER_sper hEL_tper hER_tper hneq0 L0 R0 X0 hleft0 hright0).2; ⟨R, hR⟩

/-- The exact right edge `R` of the difference from `E_R` moves one cell right per step, and the
difference from `E_L` has an exact left edge at most `lcm S_L S_R` cells to the right of it. -/
theorem interface_edges_travel
    (E_L E_R : Nat → Int → Bool) (S_L S_R T_L T_R : Nat)
    (hSL : 1 ≤ S_L) (hSR : 1 ≤ S_R) (hTL : 1 ≤ T_L) (hTR : 1 ≤ T_R)
    (hEL_step : ∀ t, E_L (t + 1) = stepLine (E_L t))
    (hER_step : ∀ t, E_R (t + 1) = stepLine (E_R t))
    (hEL_sper : ∀ t x, E_L t (x + (S_L : Int)) = E_L t x)
    (hER_sper : ∀ t x, E_R t (x + (S_R : Int)) = E_R t x)
    (hEL_tper : ∀ t x, E_L (t + T_L) x = E_L t x)
    (hER_tper : ∀ t x, E_R (t + T_R) x = E_R t x)
    (hneq0 : ∃ x : Int, E_L 0 x ≠ E_R 0 x)
    (L0 R0 : Int) (X0 : Int → Bool)
    (hleft0 : ∀ x : Int, x < L0 → X0 x = E_L 0 x)
    (hright0 : ∀ x : Int, R0 < x → X0 x = E_R 0 x)
    (R : Int) (hR : ExactRight R (defect (E_R 0) X0)) :
    ∀ t : Nat,
      ExactRight (R + (t : Int)) (defect (E_R t) (evol X0 t)) ∧
      ∃ L_t : Int, ExactLeft L_t (defect (E_L t) (evol X0 t)) ∧
        (R + (t : Int)) - L_t ≥ -(Nat.lcm S_L S_R : Int) := by
  obtain ⟨R', hR', h, _⟩ := (interface_lock_parts E_L E_R S_L S_R T_L T_R hSL hSR hTL hTR hEL_step hER_step hEL_sper hER_sper hEL_tper hER_tper hneq0 L0 R0 X0 hleft0 hright0).2
  rw [ExactRight.unique hR hR']; exact h

/-- Velocity lock: if at time `t` the interface is at most `t / q + C` wide (`q ≥ 1`), its left
edge `L_t` has moved right by at least `(q - 1) t / q - C`, measured from the initial right edge. -/
theorem interface_velocity_bound
    (E_L E_R : Nat → Int → Bool) (S_L S_R T_L T_R : Nat)
    (hSL : 1 ≤ S_L) (hSR : 1 ≤ S_R) (hTL : 1 ≤ T_L) (hTR : 1 ≤ T_R)
    (hEL_step : ∀ t, E_L (t + 1) = stepLine (E_L t))
    (hER_step : ∀ t, E_R (t + 1) = stepLine (E_R t))
    (hEL_sper : ∀ t x, E_L t (x + (S_L : Int)) = E_L t x)
    (hER_sper : ∀ t x, E_R t (x + (S_R : Int)) = E_R t x)
    (hEL_tper : ∀ t x, E_L (t + T_L) x = E_L t x)
    (hER_tper : ∀ t x, E_R (t + T_R) x = E_R t x)
    (hneq0 : ∃ x : Int, E_L 0 x ≠ E_R 0 x)
    (L0 R0 : Int) (X0 : Int → Bool)
    (hleft0 : ∀ x : Int, x < L0 → X0 x = E_L 0 x)
    (hright0 : ∀ x : Int, R0 < x → X0 x = E_R 0 x)
    (R : Int) (hR : ExactRight R (defect (E_R 0) X0)) :
    ∀ (q : Nat) (C : Int) (t : Nat) (L_t : Int), 1 ≤ q →
      ExactLeft L_t (defect (E_L t) (evol X0 t)) →
      (R + (t : Int)) - L_t ≤ (t : Int) / (q : Int) + C →
      ((q : Int) - 1) * (t : Int) - (q : Int) * C ≤ (q : Int) * (L_t - R) := by
  obtain ⟨R', hR', _, h, _⟩ := (interface_lock_parts E_L E_R S_L S_R T_L T_R hSL hSR hTL hTR hEL_step hER_step hEL_sper hER_sper hEL_tper hER_tper hneq0 L0 R0 X0 hleft0 hright0).2
  rw [ExactRight.unique hR hR']; exact h

/-- An interface of bounded width eventually travels: if its width stays at most `Wmax`, then some
row `evol X0 t1` comes back at time `t2 > t1` moved exactly `t2 - t1` cells to the right. -/
theorem bounded_interface_eventually_travels
    (E_L E_R : Nat → Int → Bool) (S_L S_R T_L T_R : Nat)
    (hSL : 1 ≤ S_L) (hSR : 1 ≤ S_R) (hTL : 1 ≤ T_L) (hTR : 1 ≤ T_R)
    (hEL_step : ∀ t, E_L (t + 1) = stepLine (E_L t))
    (hER_step : ∀ t, E_R (t + 1) = stepLine (E_R t))
    (hEL_sper : ∀ t x, E_L t (x + (S_L : Int)) = E_L t x)
    (hER_sper : ∀ t x, E_R t (x + (S_R : Int)) = E_R t x)
    (hEL_tper : ∀ t x, E_L (t + T_L) x = E_L t x)
    (hER_tper : ∀ t x, E_R (t + T_R) x = E_R t x)
    (hneq0 : ∃ x : Int, E_L 0 x ≠ E_R 0 x)
    (L0 R0 : Int) (X0 : Int → Bool)
    (hleft0 : ∀ x : Int, x < L0 → X0 x = E_L 0 x)
    (hright0 : ∀ x : Int, R0 < x → X0 x = E_R 0 x)
    (R : Int) (hR : ExactRight R (defect (E_R 0) X0)) (Wmax : Nat)
    (hW : ∀ t : Nat, ∀ L_t : Int, ExactLeft L_t (defect (E_L t) (evol X0 t)) →
      (R + (t : Int)) - L_t ≤ (Wmax : Int)) :
    ∃ t1 t2 : Nat, t1 < t2 ∧
      ∀ x : Int, evol (evol X0 t1) (t2 - t1) x = evol X0 t1 (x - ((t2 - t1 : Nat) : Int)) := by
  obtain ⟨R', hR', _, _, h⟩ := (interface_lock_parts E_L E_R S_L S_R T_L T_R hSL hSR hTL hTR hEL_step hER_step hEL_sper hER_sper hEL_tper hER_tper hneq0 L0 R0 X0 hleft0 hright0).2
  rw [ExactRight.unique hR hR'] at hW; exact h Wmax hW
/-! ## Separated interfaces -/

/-- Piecewise glued configuration for `m` separated interfaces (`m ≥ 2`): picks the first interface `i`
whose right boundary `R_i(t)` has not yet been passed by `x` (or the last interface `m - 1`).
Equivalently, `gluedRows` returns `W i t x` on `[R_{i-1}(t) + 1, L_{i+1}(t) - 1]`. -/
def gluedRowsGo {m : Nat} (W : Fin m → Nat → Int → Bool) (R0 : Fin m → Int)
    (t : Nat) (x : Int) : (i : Nat) → i < m → Bool
  | i, hi =>
    if hnext : i + 1 < m then
      if x ≤ R0 ⟨i, hi⟩ + (t : Int) then W ⟨i, hi⟩ t x
      else gluedRowsGo W R0 t x (i + 1) hnext
    else W ⟨i, hi⟩ t x
termination_by i _ => m - i

def gluedRows {m : Nat} (hm : 1 ≤ m) (W : Fin m → Nat → Int → Bool) (R0 : Fin m → Int)
    (t : Nat) (x : Int) : Bool :=
  gluedRowsGo W R0 t x 0 (by omega)

private theorem separated_interfaces_parts :
    (∀ (m : Nat) (hm : 2 ≤ m)
      (E : Fin (m + 1) → Nat → Int → Bool)
      (W : Fin m → Nat → Int → Bool)
      (R0 : Fin m → Int) (L : Fin m → Nat → Int) (Wmax : Fin m → Int),
      (∀ (i : Fin m) (t : Nat), W i (t + 1) = stepLine (W i t)) →
      (∀ (i : Fin m) (t : Nat), ExactRight (R0 i + (t : Int)) (defect (E i.succ t) (W i t))) →
      (∀ (i : Fin m) (t : Nat), ExactLeft (L i t) (defect (E i.castSucc t) (W i t))) →
      (∀ (i : Fin m) (t : Nat), (R0 i + (t : Int)) - L i t ≤ Wmax i) →
      (∀ (i : Nat) (hi : i + 1 < m),
        R0 ⟨i, by omega⟩ ≤ R0 ⟨i + 1, hi⟩) →
      (∀ (i : Nat) (hi : i + 1 < m),
        R0 ⟨i + 1, hi⟩ - R0 ⟨i, by omega⟩ ≥ Wmax ⟨i + 1, hi⟩ + 3) →
      let Y := gluedRows (by omega : 1 ≤ m) W R0
      (∀ (t : Nat) (i : Nat) (hi : i + 1 < m),
        L ⟨i + 1, hi⟩ t - (R0 ⟨i, by omega⟩ + (t : Int)) ≥ 3) ∧
      (∀ t x, stepLine (Y t) x = Y (t + 1) x)) ∧
    (let W1 : Int → Bool := fun x => x == 0
     let W2 : Int → Bool := fun x => x == 2
     let Ycomb : Int → Bool := fun x => x == 0 || x == 2
     stepLine W1 1 = true ∧ stepLine W2 1 = true ∧ stepLine Ycomb 1 = false) := by
  refine ⟨?_, by decide⟩
  intro m hm E W R0 L Wmax hW_step hR hL hWmax hmonoR hsep Y
  have hgap : ∀ (t : Nat) (i : Nat) (hi : i + 1 < m),
      L ⟨i + 1, hi⟩ t - (R0 ⟨i, by omega⟩ + (t : Int)) ≥ 3 := by
    intro t i hi
    have h1 := hsep i hi
    have h2 := hWmax ⟨i + 1, hi⟩ t
    omega
  have hW_eq_EL : ∀ (i : Fin m) (t : Nat) (z : Int), z < L i t → W i t z = E i.castSucc t z := by
    intro i t z hz
    have h0 := (hL i t).2 z hz; unfold defect at h0
    cases ha : E i.castSucc t z <;> cases hb : W i t z <;> simp_all
  have hW_eq_ER : ∀ (i : Fin m) (t : Nat) (z : Int), R0 i + (t : Int) < z → W i t z = E i.succ t z := by
    intro i t z hz
    have h0 := (hR i t).2 z hz; unfold defect at h0
    cases ha : E i.succ t z <;> cases hb : W i t z <;> simp_all
  -- Downward induction on `rem = m - 1 - i` for `gluedRowsGo W R0 t x i hi`:
  have htail : ∀ (rem : Nat) (i : Nat) (hi : i < m), i + rem = m - 1 →
      (∀ t x, stepLine (fun z => gluedRowsGo W R0 t z i hi) x = gluedRowsGo W R0 (t + 1) x i hi) ∧
      (∀ (hi_prev : 0 < i) (t : Nat) (z : Int), z ≤ R0 ⟨i - 1, by omega⟩ + (t : Int) + 2 →
        gluedRowsGo W R0 t z i hi = E ⟨i, by omega⟩ t z) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hsum
      have hnot : ¬ (i + 1 < m) := by omega
      have heq_fn : ∀ t z, gluedRowsGo W R0 t z i hi = W ⟨i, hi⟩ t z := by
        intro t z; unfold gluedRowsGo; simp [hnot]
      constructor
      · intro t x
        have hstep := congrFun (hW_step ⟨i, hi⟩ t) x
        rw [heq_fn (t + 1) x, hstep]
        apply stepLine_cone_agree; intro y _ _; exact heq_fn t y
      · intro hi_prev t z hz
        rw [heq_fn t z]
        have hgi := hgap t (i - 1) (by omega)
        have hidx : (⟨i - 1 + 1, by omega⟩ : Fin m) = ⟨i, hi⟩ := by apply Fin.ext; dsimp only; omega
        rw [hidx] at hgi
        have hlt : z < L ⟨i, hi⟩ t := by omega
        exact hW_eq_EL ⟨i, hi⟩ t z hlt
    | succ rem ih =>
      intro i hi hsum
      have hnext : i + 1 < m := by omega
      obtain ⟨ih_step, ih_left⟩ := ih (i + 1) hnext (by omega)
      have heq_step : ∀ (t : Nat) (z : Int), gluedRowsGo W R0 t z i hi =
          if z ≤ R0 ⟨i, hi⟩ + (t : Int) then W ⟨i, hi⟩ t z else gluedRowsGo W R0 t z (i + 1) hnext := by
        intro t z; conv => lhs; unfold gluedRowsGo
        simp only [hnext, ↓reduceDIte]
      have hY_next_eq : ∀ (t : Nat) (z : Int), z ≤ R0 ⟨i, hi⟩ + (t : Int) + 2 →
          gluedRowsGo W R0 t z (i + 1) hnext = E ⟨i + 1, by omega⟩ t z := by
        intro t z hz
        exact ih_left (by omega) t z (by simpa using hz)
      constructor
      · intro t x
        rw [heq_step (t + 1) x]
        by_cases hx : x ≤ R0 ⟨i, hi⟩ + ((t + 1 : Nat) : Int)
        · simp only [hx, ↓reduceIte]
          have hstep := congrFun (hW_step ⟨i, hi⟩ t) x
          rw [hstep]
          apply stepLine_cone_agree
          intro z hz1 hz2
          rw [heq_step t z]
          by_cases hz : z ≤ R0 ⟨i, hi⟩ + (t : Int)
          · simp only [hz, ↓reduceIte]
          · simp only [hz, ↓reduceIte]
            rw [hY_next_eq t z (by omega), hW_eq_ER ⟨i, hi⟩ t z (by omega)]
            rfl
        · simp only [hx, ↓reduceIte]
          rw [← ih_step t x]
          apply stepLine_cone_agree
          intro z hz1 hz2
          rw [heq_step t z]
          have hnotz : ¬ (z ≤ R0 ⟨i, hi⟩ + (t : Int)) := by omega
          simp only [hnotz, ↓reduceIte]
      · intro hi_prev t z hz
        rw [heq_step t z]
        have hgi := hgap t (i - 1) (by omega)
        have hidx : (⟨i - 1 + 1, by omega⟩ : Fin m) = ⟨i, hi⟩ := by apply Fin.ext; dsimp only; omega
        rw [hidx] at hgi
        have hlt_L : z < L ⟨i, hi⟩ t := by omega
        by_cases hzR : z ≤ R0 ⟨i, hi⟩ + (t : Int)
        · simp only [hzR, ↓reduceIte]
          exact hW_eq_EL ⟨i, hi⟩ t z hlt_L
        · simp only [hzR, ↓reduceIte]
          have hRprev : R0 ⟨i - 1, by omega⟩ ≤ R0 ⟨i, hi⟩ := by
            have := hmonoR (i - 1) (by omega)
            rw [hidx] at this; exact this
          rw [hY_next_eq t z (by omega)]
          have h1 := hW_eq_ER ⟨i, hi⟩ t z (by omega)
          have h2 := hW_eq_EL ⟨i, hi⟩ t z hlt_L
          exact h1.symm.trans h2
  refine ⟨hgap, ?_⟩
  have h0 := (htail (m - 1) 0 (by omega) (by omega)).1
  intro t x
  exact h0 t x


/-- Separated interfaces glue. Take `m ≥ 2` interface orbits `W i` between periodic backgrounds `E i` and `E (i+1)`, with exact right edges `R0 i + t`, exact left edges `L i t` and widths at most `Wmax i`. If the right edges are ordered and consecutive ones are at least `Wmax (i+1) + 3` apart, then at every time at least two background cells separate consecutive interfaces, and the row glued from the pieces (`gluedRows`) evolves by Rule 30. -/
theorem separated_interfaces_glue :
    ∀ (m : Nat) (hm : 2 ≤ m)
        (E : Fin (m + 1) → Nat → Int → Bool)
        (W : Fin m → Nat → Int → Bool)
        (R0 : Fin m → Int) (L : Fin m → Nat → Int) (Wmax : Fin m → Int),
        (∀ (i : Fin m) (t : Nat), W i (t + 1) = stepLine (W i t)) →
        (∀ (i : Fin m) (t : Nat), ExactRight (R0 i + (t : Int)) (defect (E i.succ t) (W i t))) →
        (∀ (i : Fin m) (t : Nat), ExactLeft (L i t) (defect (E i.castSucc t) (W i t))) →
        (∀ (i : Fin m) (t : Nat), (R0 i + (t : Int)) - L i t ≤ Wmax i) →
        (∀ (i : Nat) (hi : i + 1 < m),
          R0 ⟨i, by omega⟩ ≤ R0 ⟨i + 1, hi⟩) →
        (∀ (i : Nat) (hi : i + 1 < m),
          R0 ⟨i + 1, hi⟩ - R0 ⟨i, by omega⟩ ≥ Wmax ⟨i + 1, hi⟩ + 3) →
        let Y := gluedRows (by omega : 1 ≤ m) W R0
        (∀ (t : Nat) (i : Nat) (hi : i + 1 < m),
          L ⟨i + 1, hi⟩ t - (R0 ⟨i, by omega⟩ + (t : Int)) ≥ 3) ∧
        (∀ t x, stepLine (Y t) x = Y (t + 1) x) :=
  separated_interfaces_parts.1

/-- The gap in `separated_interfaces_glue` cannot be lowered to two: the single cells at `0` and `2` each turn cell `1` black after one step, but together they leave it white. -/
theorem gap_two_interacts :
    let W1 : Int → Bool := fun x => x == 0
       let W2 : Int → Bool := fun x => x == 2
       let Ycomb : Int → Bool := fun x => x == 0 || x == 2
       stepLine W1 1 = true ∧ stepLine W2 1 = true ∧ stepLine Ycomb 1 = false :=
  separated_interfaces_parts.2
def comov (X0 : Int → Bool) (t : Nat) (u : Int) : Bool :=
  evol X0 t (u + (t : Int))

theorem periodic_mul_nat_time (T : Nat) (f : Nat → Bool) (h : ∀ t, f (t + T) = f t) (k t : Nat) :
    f (t + T * k) = f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show t + T * (k + 1) = (t + T * k) + T by rw [Nat.mul_add, Nat.mul_one]; omega, h, ih]

theorem periodic_mul_dvd_nat (T1 T2 : Nat) (h12 : T1 ∣ T2) (f : Nat → Bool)
    (h : ∀ t, f (t + T1) = f t) :
    ∀ t, f (t + T2) = f t := by
  obtain ⟨k, hk⟩ := h12
  intro t; rw [hk]
  exact periodic_mul_nat_time T1 f h k t

/-! ## Period doubling of parity integrators -/

theorem xorRange_periodic_shift (f : Nat → Bool) (Q : Nat) (hper : ∀ t, f (t + Q) = f t) (t0 : Nat) :
    xorRange f t0 Q = xorRange f 0 Q := by
  have hstep : ∀ s, xorRange f (s + 1) Q = xorRange f s Q := by
    intro s
    have hsplit : ∀ n a, xorRange f a (n + 1) = xor (f a) (xorRange f (a + 1) n) := by
      intro n; induction n with
      | zero => intro a; simp [xorRange]
      | succ n ih =>
        intro a
        change xor (xorRange f a (n + 1)) (f (a + (n + 1))) =
               xor (f a) (xor (xorRange f (a + 1) n) (f ((a + 1) + n)))
        rw [ih a, show a + (n + 1) = (a + 1) + n by omega]
        cases f a <;> cases xorRange f (a + 1) n <;> cases f (a + 1 + n) <;> rfl
    cases Q with
    | zero => rfl
    | succ Q' =>
      have h1 := hsplit Q' s
      have h2 : xorRange f s (Q' + 1) = xor (xorRange f s Q') (f (s + Q')) := rfl
      have h3 : xorRange f (s + 1) (Q' + 1) = xor (xorRange f (s + 1) Q') (f (s + 1 + Q')) := rfl
      rw [h3, show s + 1 + Q' = s + (Q' + 1) by omega, hper s, h1]
      cases f s <;> cases xorRange f (s + 1) Q' <;> rfl
  induction t0 with
  | zero => rfl
  | succ t0 ih => exact (hstep t0).trans ih

/-- Exact XOR-integrator period law (`transient = 0` ALWAYS):
if `F` is `Q`-periodic and `y (t + 1) = xor (y t) (F t)`, then:
- `xorRange F 0 Q = false → ∀ t, y (t + Q) = y t`,
- `xorRange F 0 Q = true → (∀ t, y (t + Q) = !(y t)) ∧ (∀ t, y (t + 2 * Q) = y t)`. -/
theorem xor_integrator_period_law (y F : Nat → Bool) (Q : Nat)
    (hstep : ∀ t, y (t + 1) = xor (y t) (F t))
    (hper : ∀ t, F (t + Q) = F t) :
    (xorRange F 0 Q = false → ∀ t, y (t + Q) = y t) ∧
    (xorRange F 0 Q = true → (∀ t, y (t + Q) = !(y t)) ∧ (∀ t, y (t + 2 * Q) = y t)) := by
  constructor
  · intro h0 t
    rw [tower_step_range y F hstep t Q, xorRange_periodic_shift F Q hper t, h0, Bool.xor_false]
  · intro h1
    have hanti : ∀ t, y (t + Q) = !(y t) := by
      intro t
      rw [tower_step_range y F hstep t Q, xorRange_periodic_shift F Q hper t, h1]
      cases y t <;> rfl
    refine ⟨hanti, fun t => ?_⟩
    rw [show t + 2 * Q = (t + Q) + Q by omega, hanti (t + Q), hanti t, Bool.not_not]

/-- Helper: every positive `n : Nat` factors as `2^b * m` with `m` odd. -/
theorem nat_factor_two_pow (n : Nat) (hn : 1 ≤ n) :
    ∃ b m : Nat, m % 2 = 1 ∧ n = 2 ^ b * m := by
  have hstrong : ∀ N n, 1 ≤ n → n ≤ N → ∃ b m, m % 2 = 1 ∧ n = 2 ^ b * m := by
    intro N; induction N with
    | zero => intro n hn hle; omega
    | succ N ih =>
      intro n hn hle
      by_cases hodd : n % 2 = 1
      · exact ⟨0, n, hodd, by simp⟩
      · have hhalf_pos : 1 ≤ n / 2 := by omega
        have hhalf_le : n / 2 ≤ N := by omega
        obtain ⟨b, m, hm, heq⟩ := ih (n / 2) hhalf_pos hhalf_le
        refine ⟨b + 1, m, hm, ?_⟩
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, ← heq]
        omega
  exact hstrong n n hn (Nat.le_refl n)

/-- Universal Antiperiodic Divisibility Kill Lemma:
if `s : Nat → Bool` is `Q`-antiperiodic (`∀ t, s (t + Q) = !(s t)`) with `2^a ∣ Q`,
then `s` CANNOT be eventually `p`-periodic (`∃ t0, ∀ t ≥ t0, s (t + p) = s t`) for ANY
`p ≥ 1` with `¬ (2^(a + 1) ∣ p)`! -/
theorem antiperiodic_forbids_period (s : Nat → Bool) (Q a p t0 : Nat)
    (hanti : ∀ t, s (t + Q) = !(s t))
    (haQ : 2 ^ a ∣ Q) (hp : 1 ≤ p) (hndvd : ¬ (2 ^ (a + 1) ∣ p))
    (hper : ∀ t, t0 ≤ t → s (t + p) = s t) : False := by
  obtain ⟨b, m, hm_odd, hp_eq⟩ := nat_factor_two_pow p hp
  have hba : b ≤ a := by
    by_cases h : b ≤ a
    · exact h
    · exfalso; apply hndvd
      have hge : a + 1 ≤ b := by omega
      have hdvd : 2 ^ (a + 1) ∣ 2 ^ b := ⟨2 ^ (b - (a + 1)), by rw [← Nat.pow_add, show a + 1 + (b - (a + 1)) = b by omega]⟩
      rw [hp_eq]; exact Nat.dvd_trans hdvd (Nat.dvd_mul_right (2 ^ b) m)
  obtain ⟨q, hQ_eq⟩ := haQ
  -- `m * Q = (2^(a - b) * q) * p`:
  have hmul_eq : m * Q = p * (2 ^ (a - b) * q) := by
    rw [hQ_eq, hp_eq]
    have hpow : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← Nat.pow_add, show b + (a - b) = a by omega]
    rw [hpow]
    rw [Nat.mul_assoc (2 ^ b), Nat.mul_comm m (2 ^ b * (2 ^ (a - b) * q)),
        Nat.mul_assoc (2 ^ b), Nat.mul_comm (2 ^ (a - b) * q) m, ← Nat.mul_assoc]
  -- On one hand, `s (t0 + m * Q) = !(s t0)` since `m` is odd:
  have hodd_step : ∀ k, s (t0 + k * Q) = if k % 2 == 1 then !(s t0) else s t0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show t0 + (k + 1) * Q = (t0 + k * Q) + Q by rw [Nat.add_mul, Nat.one_mul]; omega,
          hanti, ih]
      by_cases h : k % 2 = 1
      · have h1 : (k % 2 == 1) = true := beq_iff_eq.mpr h
        have h2 : ((k + 1) % 2 == 1) = false := beq_false_of_ne (by omega)
        simp [h1, h2]
      · have h1 : (k % 2 == 1) = false := beq_false_of_ne h
        have h2 : ((k + 1) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
        simp [h1, h2]
  have hlhs : s (t0 + m * Q) = !(s t0) := by
    rw [hodd_step m, beq_iff_eq.mpr hm_odd]; rfl
  -- On the other hand, `s (t0 + p * c) = s t0` for all `c`:
  have hper_mul : ∀ c, s (t0 + p * c) = s t0 := by
    intro c; induction c with
    | zero => simp
    | succ c ih =>
      rw [show t0 + p * (c + 1) = (t0 + p * c) + p by rw [Nat.mul_add, Nat.mul_one]; omega,
          hper _ (by omega), ih]
  have hrhs : s (t0 + m * Q) = s t0 := by rw [hmul_eq]; exact hper_mul (2 ^ (a - b) * q)
  have hcontra : (!(s t0)) = s t0 := hlhs.symm.trans hrhs
  cases h : s t0 <;> rw [h] at hcontra <;> cases hcontra

/-! ## Co-moving cells next to a periodic background -/

theorem comov_step_law (X0 : Int → Bool) (t : Nat) (u : Int) :
    comov X0 (t + 1) u = xor (comov X0 t u) (comov X0 t (u + 1) || comov X0 t (u + 2)) := by
  unfold comov
  change rule (evol X0 t (u + ((t + 1 : Nat) : Int) - 1))
                 (evol X0 t (u + ((t + 1 : Nat) : Int)))
                 (evol X0 t (u + ((t + 1 : Nat) : Int) + 1)) =
         rule (evol X0 t (u + (t : Int)))
                 (evol X0 t (u + 1 + (t : Int)))
                 (evol X0 t (u + 2 + (t : Int)))
  have e1 : u + ((t + 1 : Nat) : Int) - 1 = u + (t : Int) := by omega
  have e2 : u + ((t + 1 : Nat) : Int) = u + 1 + (t : Int) := by omega
  have e3 : u + 1 + (t : Int) + 1 = u + 2 + (t : Int) := by omega
  rw [e1, e2, e3]

theorem comov_one_way_horizon (X0 X0' : Int → Bool) (u0 : Int)
    (hagree : ∀ x : Int, u0 ≤ x → X0 x = X0' x) :
    ∀ (t : Nat) (u : Int), u0 ≤ u → comov X0 t u = comov X0' t u := by
  intro t; induction t with
  | zero => intro u hu; (try unfold comov); (try simp only [evol_zero_fn]); rw [show u + ((0 : Nat) : Int) = u by omega]; exact hagree u hu
  | succ t ih =>
    intro u hu
    rw [comov_step_law, comov_step_law, ih u hu, ih (u + 1) (by omega), ih (u + 2) (by omega)]

/-- Let `X0` agree, right of `uR`, with a background orbit `E_R` that is periodic with spatial period
`S_R` and temporal period `T_R`, and let `P_R = lcm S_R T_R`. For every `W` there is `j ≤ W` such
that each of the `W` co-moving cells `uR - d`, `d < W`, is exactly periodic from time `0`, with no
transient, of period `P_R * 2 ^ j`. -/
theorem comoving_cells_periodic :
    ∀ (E_R : Nat → Int → Bool) (S_R T_R : Nat) (uR : Int) (W : Nat) (X0 : Int → Bool),
      (∀ t, E_R (t + 1) = stepLine (E_R t)) →
      (∀ t x, E_R t (x + (S_R : Int)) = E_R t x) →
      (∀ t x, E_R (t + T_R) x = E_R t x) →
      (∀ x : Int, uR < x → X0 x = E_R 0 x) →
      let P_R := Nat.lcm S_R T_R
      ∃ j : Nat, j ≤ W ∧
        ∀ (d : Nat), d < W → ∀ t : Nat,
          comov X0 (t + P_R * 2 ^ j) (uR - (d : Int)) = comov X0 t (uR - (d : Int)) := by
  intro E_R S_R T_R uR W X0 hER_step hER_sper hER_tper hright P_R
  have hER_iter : ∀ t, E_R t = evol (E_R 0) t := by
    intro t; induction t with | zero => rfl | succ t ih => rw [hER_step, ih]; rfl
  -- First, for any `u > uR`, `comov X0 t u = E_R t (u + t)` is `P_R`-periodic in `t`:
  have hright_per : ∀ (u : Int), uR < u → ∀ t : Nat, comov X0 (t + P_R) u = comov X0 t u := by
    intro u hu t
    have hmatch : ∀ s, comov X0 s u = E_R s (u + (s : Int)) := by
      intro s
      have h1 := comov_one_way_horizon X0 (E_R 0) (uR + 1) (fun x hx => hright x (by omega)) s u (by omega)
      rw [h1]; unfold comov; rw [← hER_iter s]
    rw [hmatch (t + P_R), hmatch t]
    have ht : E_R (t + P_R) (u + ((t + P_R : Nat) : Int)) = E_R t (u + ((t + P_R : Nat) : Int)) :=
      periodic_mul_dvd_nat T_R P_R (Nat.dvd_lcm_right S_R T_R) (fun s => E_R s (u + ((t + P_R : Nat) : Int)))
        (fun s => hER_tper s _) t
    rw [ht, show u + ((t + P_R : Nat) : Int) = (u + (t : Int)) + (P_R : Int) by omega]
    exact periodic_mul_dvd S_R P_R (Nat.dvd_lcm_left S_R T_R) (E_R t) (hER_sper t) (u + (t : Int))
  -- Induct on `W`:
  have hind : ∀ w : Nat, ∃ j : Nat, j ≤ w ∧
      ∀ (u : Int), uR - (w : Int) < u → ∀ t : Nat, comov X0 (t + P_R * 2 ^ j) u = comov X0 t u := by
    intro w; induction w with
    | zero =>
      refine ⟨0, Nat.le_refl 0, fun u hu t => ?_⟩
      simpa using hright_per u (by omega) t
    | succ w ih =>
      obtain ⟨j, hjw, hper_prev⟩ := ih
      let Q := P_R * 2 ^ j
      let u_new := uR - (w : Int)
      let F (t : Nat) : Bool := comov X0 t (u_new + 1) || comov X0 t (u_new + 2)
      have hFper : ∀ t, F (t + Q) = F t := by
        intro t; dsimp only [F, Q]
        rw [hper_prev (u_new + 1) (by dsimp only [u_new]; omega) t,
            hper_prev (u_new + 2) (by dsimp only [u_new]; omega) t]
      have hstep_new : ∀ t, comov X0 (t + 1) u_new = xor (comov X0 t u_new) (F t) :=
        fun t => comov_step_law X0 t u_new
      have hlaw := xor_integrator_period_law (fun t => comov X0 t u_new) F Q hstep_new hFper
      cases hxor : xorRange F 0 Q with
      | false =>
        refine ⟨j, by omega, fun u hu t => ?_⟩
        by_cases hgt : uR - (w : Int) < u
        · exact hper_prev u hgt t
        · have hueq : u = u_new := by dsimp only [u_new]; omega
          subst hueq; exact hlaw.1 hxor t
      | true =>
        refine ⟨j + 1, by omega, fun u hu t => ?_⟩
        have hpow : P_R * 2 ^ (j + 1) = 2 * Q := by
          dsimp only [Q]; rw [Nat.pow_succ, Nat.mul_comm (2 ^ j) 2, ← Nat.mul_assoc, Nat.mul_comm P_R 2, Nat.mul_assoc]
        rw [hpow]
        by_cases hgt : uR - (w : Int) < u
        · rw [show t + 2 * Q = (t + Q) + Q by omega, hper_prev u hgt (t + Q), hper_prev u hgt t]
        · have hueq : u = u_new := by dsimp only [u_new]; omega
          subst hueq; exact (hlaw.2 hxor).2 t
  obtain ⟨j, hjW, hper⟩ := hind W
  exact ⟨j, hjW, fun d hd t => hper (uR - (d : Int)) (by omega) t⟩

/-! ## Periods of travelling rows -/

/-- If `X0` and `X0'` agree on `x ≥ u0 + 1`, then for every `t`,
`comov X0' t u0 = xor (comov X0 t u0) (xor (X0 u0) (X0' u0))`. -/
theorem comov_flip_xor (X0 X0' : Int → Bool) (u0 : Int)
    (hagree : ∀ x : Int, u0 + 1 ≤ x → X0 x = X0' x) :
    ∀ t : Nat, comov X0' t u0 = xor (comov X0 t u0) (xor (X0 u0) (X0' u0)) := by
  intro t; induction t with
  | zero =>
    (try unfold comov); (try simp only [evol_zero_fn])
    rw [show u0 + ((0 : Nat) : Int) = u0 by omega]
    cases X0 u0 <;> cases X0' u0 <;> rfl
  | succ t ih =>
    rw [comov_step_law, comov_step_law, ih]
    have h1 := comov_one_way_horizon X0 X0' (u0 + 1) hagree t (u0 + 1) (by omega)
    have h2 := comov_one_way_horizon X0 X0' (u0 + 1) hagree t (u0 + 2) (by omega)
    rw [h1, h2]
    cases comov X0 t u0 <;> cases (X0 u0) <;> cases (X0' u0) <;>
    cases (comov X0' t (u0 + 1) || comov X0' t (u0 + 2)) <;> rfl

/-- The white row, and the phases `phi` of the alternating row `01` and of the row `0001`. -/
def whiteRow (_x : Int) : Bool := false
def altPhase (phi : Nat) (x : Int) : Bool := ((x - (phi : Int)) % 2 + 2) % 2 == 1
def phase0001 (phi : Nat) (x : Int) : Bool := ((x - (phi : Int)) % 4 + 4) % 4 == 3

/-- Pure 2-domain reference step `E_mid^∞ | E_right` (cut at `x = 0`: `x < 0` is `E_mid`, `x ≥ 0` is `E_right`). -/
def twoDomainStep (E_mid E_right : Int → Bool) (x : Int) : Bool :=
  if x < 0 then E_mid x else E_right x

/-- Computes the exact `2 * Q`-bit stream of `comov u_ref t (-d)` for `t = 0 .. 2*Q - 1`
starting from the exact `2*Q`-bit streams at `u = 0` and `u = 1` (computed directly via `(fun t u => evol u t)`
or a fast table for the white row, `01` and `0001`). -/
def phase0001At (phi : Nat) (t : Nat) (x : Int) : Bool :=
  let r := (((x - (phi : Int)) % 4 + 4) % 4).toNat
  match t % 8 with
  | 0 => r == 3
  | 1 => r == 0 || r == 2 || r == 3
  | 2 => r == 2
  | 3 => r == 3 || r == 1 || r == 2
  | 4 => r == 1
  | 5 => r == 2 || r == 0 || r == 1
  | 6 => r == 0
  | _ => r == 1 || r == 3 || r == 0

theorem phase0001At_eq_evol (phi : Nat) (t : Nat) (x : Int) :
    phase0001At phi t x = evol (phase0001 phi) t x := by
  have h0 : ∀ z, phase0001At phi 0 z = phase0001 phi z := by
    intro z; unfold phase0001At phase0001
    have hlt : ((z - (phi : Int)) % 4).toNat < 4 := by omega
    have heq : (((z - (phi : Int)) % 4).toNat : Int) = (z - (phi : Int)) % 4 := by omega
    have hpos : (((z - (phi : Int)) % 4 + 4) % 4) = (z - (phi : Int)) % 4 := by omega
    simp only [Nat.zero_mod, hpos]
    have h4 : ∀ i : Nat, i < 4 → (i == 3) = ((i : Int) == 3) := by decide
    rw [h4 _ hlt, heq]
  have hstep : ∀ s z, phase0001At phi (s + 1) z = stepLine (phase0001At phi s) z := by
    intro s z
    have hchk : ∀ r8 < 8, ∀ r4 : Nat, r4 < 4 →
        phase0001At 0 (r8 + 1) (r4 : Int) = stepLine (phase0001At 0 r8) (r4 : Int) := by decide
    have hshift : ∀ k w, phase0001At phi k w = phase0001At 0 (k % 8) (((w - (phi : Int)) % 4 + 4) % 4) := by
      intro k w; unfold phase0001At; simp
    have hlt4 : (((z - (phi : Int)) % 4 + 4) % 4).toNat < 4 := by omega
    have heq4 : ((((z - (phi : Int)) % 4 + 4) % 4).toNat : Int) = ((z - (phi : Int)) % 4 + 4) % 4 := by omega
    have hlhs : phase0001At phi (s + 1) z = phase0001At 0 (s % 8 + 1) (((z - (phi : Int)) % 4 + 4) % 4) := by
      rw [hshift (s + 1) z]; unfold phase0001At
      have hm : (s + 1) % 8 % 8 = (s % 8 + 1) % 8 := by omega
      rw [hm]
    have hrhs : stepLine (phase0001At phi s) z = stepLine (phase0001At 0 (s % 8)) (((z - (phi : Int)) % 4 + 4) % 4) := by
      (try unfold stepLine)
      rw [hshift s (z - 1), hshift s z, hshift s (z + 1)]
      have e1 : phase0001At 0 (s % 8) (((z - 1 - (phi : Int)) % 4 + 4) % 4) =
          phase0001At 0 (s % 8) ((((z - (phi : Int)) % 4 + 4) % 4) - 1) := by
        unfold phase0001At
        have hm : (((((z - 1 - (phi : Int)) % 4 + 4) % 4 - ((0 : Nat) : Int)) % 4 + 4) % 4) =
            ((((((z - (phi : Int)) % 4 + 4) % 4 - 1) - ((0 : Nat) : Int)) % 4 + 4) % 4) := by omega
        rw [hm]
      have e2 : phase0001At 0 (s % 8) (((z - (phi : Int)) % 4 + 4) % 4) =
          phase0001At 0 (s % 8) (((z - (phi : Int)) % 4 + 4) % 4) := rfl
      have e3 : phase0001At 0 (s % 8) (((z + 1 - (phi : Int)) % 4 + 4) % 4) =
          phase0001At 0 (s % 8) ((((z - (phi : Int)) % 4 + 4) % 4) + 1) := by
        unfold phase0001At
        have hm : (((((z + 1 - (phi : Int)) % 4 + 4) % 4 - ((0 : Nat) : Int)) % 4 + 4) % 4) =
            ((((((z - (phi : Int)) % 4 + 4) % 4 + 1) - ((0 : Nat) : Int)) % 4 + 4) % 4) := by omega
        rw [hm]
      rw [e1, e3]
    rw [hlhs, hrhs, ← heq4]
    exact hchk (s % 8) (Nat.mod_lt s (by omega)) _ hlt4
  induction t generalizing x with
  | zero => exact h0 x
  | succ t ih =>
    rw [hstep t x]; (try simp only [evol_succ]); (try unfold stepLine)
    rw [ih (x - 1), ih x, ih (x + 1)]

theorem altPhase_fixed (phi : Nat) (x : Int) : stepLine (altPhase phi) x = altPhase phi x := by
  have hper : ∀ z, altPhase phi (z + 2) = altPhase phi z := by
    intro z; unfold altPhase
    have hm : (z + 2 - (phi : Int)) % 2 = (z - (phi : Int)) % 2 := by omega
    rw [hm]
  have hchk : ∀ r : Nat, r < 2 → stepLine (altPhase 0) (r : Int) = altPhase 0 (r : Int) := by decide
  have hshift : ∀ w, altPhase phi w = altPhase 0 (((w - (phi : Int)) % 2 + 2) % 2) := by
    intro w; unfold altPhase
    have hm : ((((w - (phi : Int)) % 2 + 2) % 2 - ((0 : Nat) : Int)) % 2 + 2) % 2 =
        ((w - (phi : Int)) % 2 + 2) % 2 := by omega
    rw [hm]
  have hstep : stepLine (altPhase phi) x = stepLine (altPhase 0) (((x - (phi : Int)) % 2 + 2) % 2) := by
    (try unfold stepLine); rw [hshift (x - 1), hshift x, hshift (x + 1)]
    have e1 : altPhase 0 (((x - 1 - (phi : Int)) % 2 + 2) % 2) = altPhase 0 ((((x - (phi : Int)) % 2 + 2) % 2) - 1) := by
      unfold altPhase
      have hm : (((((x - 1 - (phi : Int)) % 2 + 2) % 2 - ((0 : Nat) : Int)) % 2 + 2) % 2) =
          ((((((x - (phi : Int)) % 2 + 2) % 2 - 1) - ((0 : Nat) : Int)) % 2 + 2) % 2) := by omega
      rw [hm]
    have e3 : altPhase 0 (((x + 1 - (phi : Int)) % 2 + 2) % 2) = altPhase 0 ((((x - (phi : Int)) % 2 + 2) % 2) + 1) := by
      unfold altPhase
      have hm : (((((x + 1 - (phi : Int)) % 2 + 2) % 2 - ((0 : Nat) : Int)) % 2 + 2) % 2) =
          ((((((x - (phi : Int)) % 2 + 2) % 2 + 1) - ((0 : Nat) : Int)) % 2 + 2) % 2) := by omega
      rw [hm]
    rw [e1, e3]
  have hlt2 : (((x - (phi : Int)) % 2 + 2) % 2).toNat < 2 := by omega
  have heq2 : ((((x - (phi : Int)) % 2 + 2) % 2).toNat : Int) = ((x - (phi : Int)) % 2 + 2) % 2 := by omega
  rw [hstep, hshift x, ← heq2]
  exact hchk _ hlt2

/-- Exact periodic co-moving integrator for a `2`-domain step: given exact period `Q` and `Q`-bit
masks `(m1, m2)` for `u + 1` and `u + 2`, advances one column left to `u`, returning
`(Q_new, m_new, doubled)` where `doubled = true` iff `m_new` is `Q`-antiperiodic (`Q_new = 2 * Q`). -/
def maskXorParityGo (F : Nat) : Nat → Bool → Bool
  | 0, acc => acc
  | n + 1, acc => maskXorParityGo F n (xor acc (F.testBit n))

def maskXorParity (Q F : Nat) : Bool := maskXorParityGo F Q false

def integratePeriodicGo (F : Nat) : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, t, b, acc =>
    let acc' := if b then acc ||| (1 <<< t) else acc
    integratePeriodicGo F rem (t + 1) (xor b (F.testBit t)) acc'

def doubleMask (Q m : Nat) : Nat :=
  let mc := m &&& ((1 <<< Q) - 1)
  mc ||| (mc <<< Q)

/-- Advance `d` columns left from `(Q0, m_u1, m_u0)` (representing `u = 1` and `u = 0`),
returning `(Q_final, doubled_at_last)` at column `u = -d`! -/
def antiperiodScan (E_mid : Int → Bool) : Nat → Int → Nat → Nat → Nat → Nat × Bool
  | 0, _, Q, _, _ => (Q, false)
  | rem + 1, u, Q, m2, m1 =>
    let F := (m1 ||| m2) &&& ((1 <<< Q) - 1)
    let odd := maskXorParity Q F
    let b0 := E_mid u
    if rem == 0 then
      (Q, odd)
    else if odd then
      let Q' := 2 * Q
      let m1' := doubleMask Q m1
      let F' := doubleMask Q F
      let m0 := integratePeriodicGo F' Q' 0 b0 0
      antiperiodScan E_mid rem (u - 1) Q' m1' m0
    else
      let m0 := integratePeriodicGo F Q 0 b0 0
      antiperiodScan E_mid rem (u - 1) Q m1 m0

def packStreamGo (f : Nat → Bool) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => packStreamGo f n (if f n then acc ||| (1 <<< n) else acc)

def packStream (Q : Nat) (f : Nat → Bool) : Nat := packStreamGo f Q 0

theorem packStream_testBit (Q : Nat) (f : Nat → Bool) (t : Nat) (ht : t < Q) :
    (packStream Q f).testBit t = f t := by
  unfold packStream
  have hgo : ∀ m acc, m ≤ Q → (∀ i, m ≤ i → i < Q → acc.testBit i = f i) →
      (∀ i, i < m → acc.testBit i = false) →
      ∀ i, i < Q → (packStreamGo f m acc).testBit i = f i := by
    intro m; induction m with
    | zero => intro acc _ hge _ i hi; unfold packStreamGo; exact hge i (Nat.zero_le i) hi
    | succ m ih =>
      intro acc hm hge hlt i hi; unfold packStreamGo
      apply ih _ (by omega)
      · intro j hj1 hj2
        by_cases hjm : m = j
        · subst hjm; cases h : f m
          · exact hlt m (by omega)
          · simp [Nat.testBit_or, Nat.testBit_shiftLeft]
        · cases f m with
          | false => exact hge j (by omega) hj2
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have h10 : (1 : Nat).testBit (j - m) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [h10, hge j (by omega) hj2]
      · intro j hj
        cases f m with
        | false => exact hlt j (by omega)
        | true =>
          simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
          have hnot : ¬ (j ≥ m) := by omega
          simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
          exact hlt j (by omega)
      · exact hi
  exact hgo Q 0 (Nat.le_refl Q) (fun _ h1 h2 => by omega) (fun _ _ => by simp) t ht

/-- Soundness of `antiperiodScan`: if `antiperiodScan E_mid d (-1) Q0 m1 m0 = (Q_out, true)`,
then `comov (twoDomainStep E_mid E_right) t (-d)` is `Q_out`-antiperiodic! -/
theorem antiperiodScan_sound (E_mid E_right : Int → Bool) (d : Nat)
    (Q0 Q_out m1 m0 : Nat)
    (hm1_per : ∀ t, comov (twoDomainStep E_mid E_right) (t + Q0) 1 = comov (twoDomainStep E_mid E_right) t 1)
    (hm0_per : ∀ t, comov (twoDomainStep E_mid E_right) (t + Q0) 0 = comov (twoDomainStep E_mid E_right) t 0)
    (hm1_bit : ∀ t, t < Q0 → m1.testBit t = comov (twoDomainStep E_mid E_right) t 1)
    (hm0_bit : ∀ t, t < Q0 → m0.testBit t = comov (twoDomainStep E_mid E_right) t 0)
    (hscan : antiperiodScan E_mid d (-1) Q0 m1 m0 = (Q_out, true)) :
    ∀ t : Nat, comov (twoDomainStep E_mid E_right) (t + Q_out) (-(d : Int)) =
      !(comov (twoDomainStep E_mid E_right) t (-(d : Int))) := by
  let X := twoDomainStep E_mid E_right
  have hxor_eq : ∀ Q F, maskXorParity Q F = xorRange (fun t => F.testBit t) 0 Q := by
    intro Q F; unfold maskXorParity
    have hgo : ∀ n acc, maskXorParityGo F n acc = xor acc (xorRange (fun t => F.testBit t) 0 n) := by
      intro n; induction n with
      | zero => intro acc; unfold maskXorParityGo xorRange; simp
      | succ n ih =>
        intro acc; unfold maskXorParityGo xorRange
        rw [ih, Nat.zero_add]
        cases acc <;> cases F.testBit n <;> cases xorRange (fun t => F.testBit t) 0 n <;> rfl
    have h0 := hgo Q false; simpa using h0
  have hdouble_bit : ∀ Q m t, t < 2 * Q →
      (doubleMask Q m).testBit t = m.testBit (t % Q) := by
    intro Q m t ht
    unfold doubleMask; dsimp only
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
        show 1 <<< Q = 2 ^ Q by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
    by_cases hlt : t < Q
    · have hnot : ¬ (t ≥ Q) := by omega
      rw [Nat.mod_eq_of_lt hlt]
      simp [hlt, hnot]
    · have hge : t ≥ Q := by omega
      have hmod : t % Q = t - Q := by
        have h1 : t = Q + (t - Q) := by omega
        have h2 : t - Q < Q := by omega
        conv => lhs; rw [h1]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]
      have hlt2 : t - Q < Q := by omega
      rw [hmod]; simp [hlt, hge, hlt2]
  have hinteg_bit : ∀ Q F (y : Nat → Bool),
      (∀ t, t < Q → y (t + 1) = xor (y t) (F.testBit t)) →
      ∀ t, t < Q → (integratePeriodicGo F Q 0 (y 0) 0).testBit t = y t := by
    intro Q F y hstep t ht
    have hgo : ∀ rem idx cur acc, idx + rem = Q → cur = y idx →
        (∀ i, i < idx → acc.testBit i = y i) → (∀ i, idx ≤ i → acc.testBit i = false) →
        ∀ i, i < Q → (integratePeriodicGo F rem idx cur acc).testBit i = y i := by
      intro rem; induction rem with
      | zero => intro idx _ acc hsum _ hlt _ i hi; unfold integratePeriodicGo; exact hlt i (by omega)
      | succ rem ih =>
        intro idx cur acc hsum hcur hlt hge i hi
        unfold integratePeriodicGo; dsimp only
        apply ih (idx + 1) (xor cur (F.testBit idx)) (if cur then acc ||| (1 <<< idx) else acc) (by omega)
        · rw [hcur, hstep idx (by omega)]
        · intro j hj
          by_cases hltj : j < idx
          · cases cur with
            | false => exact hlt j hltj
            | true =>
              simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              have hnot : ¬ (j ≥ idx) := by omega
              simp only [hnot, decide_false, Bool.false_and, Bool.or_false]; exact hlt j hltj
          · have hjeq : j = idx := by omega
            subst hjeq; rw [← hcur]
            cases hc : cur with
            | false => exact hge j (Nat.le_refl j)
            | true => simp [Nat.testBit_or, Nat.testBit_shiftLeft]
        · intro j hj
          cases cur with
          | false => exact hge j (by omega)
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            rw [hge j (by omega), Bool.false_or]
            have h10 : (1 : Nat).testBit (j - idx) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [h10]
        · exact hi
    exact hgo Q 0 (y 0) 0 (by omega) rfl (fun _ h => by omega) (fun _ _ => by simp) t ht
  -- General induction on `rem` starting at column `u < 0`:
  have hgen : ∀ (rem : Nat) (u : Int) (Q m2 m1 : Nat),
      u < 0 →
      (∀ t, comov X (t + Q) (u + 2) = comov X t (u + 2)) →
      (∀ t, comov X (t + Q) (u + 1) = comov X t (u + 1)) →
      (∀ t, t < Q → m2.testBit t = comov X t (u + 2)) →
      (∀ t, t < Q → m1.testBit t = comov X t (u + 1)) →
      antiperiodScan E_mid rem u Q m2 m1 = (Q_out, true) →
      ∀ t : Nat, comov X (t + Q_out) (u - ((rem - 1 : Nat) : Int)) = !(comov X t (u - ((rem - 1 : Nat) : Int))) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ _ _ _ _ _ hs; unfold antiperiodScan at hs; cases hs
    | succ rem ih =>
      intro u Q m2 m1 hu hper2 hper1 hbit2 hbit1 hs
      unfold antiperiodScan at hs; dsimp only at hs
      let F := (m1 ||| m2) &&& ((1 <<< Q) - 1)
      let Ffn (t : Nat) : Bool := comov X t (u + 1) || comov X t (u + 2)
      have hFbit : ∀ t, t < Q → F.testBit t = Ffn t := by
        intro t ht; dsimp only [F, Ffn]
        rw [Nat.testBit_and, show 1 <<< Q = 2 ^ Q by simp [Nat.shiftLeft_eq],
            Nat.testBit_two_pow_sub_one, Nat.testBit_or, hbit1 t ht, hbit2 t ht]
        simp [ht]
      have hFper : ∀ t, Ffn (t + Q) = Ffn t := by
        intro t; dsimp only [Ffn]; rw [hper1 t, hper2 t]
      have hxor_same : maskXorParity Q F = xorRange Ffn 0 Q := by
        rw [hxor_eq Q F]
        have hcongr : ∀ n (f g : Nat → Bool), (∀ i, i < n → f i = g i) → xorRange f 0 n = xorRange g 0 n := by
          intro n f g hfg; induction n with
          | zero => rfl
          | succ n ihn => unfold xorRange; rw [ihn (fun i hi => hfg i (by omega)), Nat.zero_add, hfg n (by omega)]
        exact hcongr Q _ _ hFbit
      have hstep_u : ∀ t, comov X (t + 1) u = xor (comov X t u) (Ffn t) := fun t => comov_step_law X t u
      have hb0_eq : E_mid u = comov X 0 u := by
        (try unfold comov); (try simp only [evol_zero_fn]); rw [show u + ((0 : Nat) : Int) = u by omega]
        dsimp only [X]; unfold twoDomainStep; simp [hu]
      have hlaw := xor_integrator_period_law (fun t => comov X t u) Ffn Q hstep_u hFper
      cases rem with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte] at hs
        have hQeq : Q = Q_out := by injection hs with h1 _
        have hodd : maskXorParity Q F = true := by injection hs with _ h2
        rw [← hQeq, show u - ((1 - 1 : Nat) : Int) = u by omega]
        exact (hlaw.2 (hxor_same.symm.trans hodd)).1
      | succ rem' =>
        have hne0 : ((rem' + 1 : Nat) == 0) = false := beq_false_of_ne (by omega)
        simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hs
        cases hodd : maskXorParity Q F with
        | true =>
          have hodd' : maskXorParity Q ((m1 ||| m2) &&& ((1 <<< Q) - 1)) = true := hodd
          simp only [hodd', ↓reduceIte] at hs
          have hlaw2 := hlaw.2 (hxor_same.symm.trans hodd)
          have hper_m1' : ∀ t, comov X (t + 2 * Q) (u - 1 + 2) = comov X t (u - 1 + 2) := by
            intro t; rw [show u - 1 + 2 = u + 1 by omega, show t + 2 * Q = (t + Q) + Q by omega, hper1, hper1]
          have hper_m0 : ∀ t, comov X (t + 2 * Q) (u - 1 + 1) = comov X t (u - 1 + 1) := by
            intro t; rw [show u - 1 + 1 = u by omega]; exact hlaw2.2 t
          have hbit_m1' : ∀ t, t < 2 * Q → (doubleMask Q m1).testBit t = comov X t (u - 1 + 2) := by
            intro t ht; rw [hdouble_bit Q m1 t ht, show u - 1 + 2 = u + 1 by omega]
            have hQpos : 0 < Q := by omega
            rw [hbit1 (t % Q) (Nat.mod_lt t hQpos)]
            have hdiv : t = t % Q + Q * (t / Q) := by rw [Nat.add_comm]; exact (Nat.div_add_mod t Q).symm
            conv => rhs; rw [hdiv]
            exact (periodic_mul_nat_time Q (fun s => comov X s (u + 1)) hper1 (t / Q) (t % Q)).symm
          have hF'_bit : ∀ t, t < 2 * Q → (doubleMask Q F).testBit t = Ffn t := by
            intro t ht; rw [hdouble_bit Q F t ht]
            have hQpos : 0 < Q := by omega
            rw [hFbit (t % Q) (Nat.mod_lt t hQpos)]
            have hdiv : t = t % Q + Q * (t / Q) := by rw [Nat.add_comm]; exact (Nat.div_add_mod t Q).symm
            conv => rhs; rw [hdiv]
            exact (periodic_mul_nat_time Q Ffn hFper (t / Q) (t % Q)).symm
          have hbit_m0 : ∀ t, t < 2 * Q → (integratePeriodicGo (doubleMask Q F) (2 * Q) 0 (E_mid u) 0).testBit t = comov X t (u - 1 + 1) := by
            intro t ht; rw [show u - 1 + 1 = u by omega, hb0_eq]
            exact hinteg_bit (2 * Q) (doubleMask Q F) (fun s => comov X s u) (fun s hs => by rw [hF'_bit s hs]; exact hstep_u s) t ht
          have hrec := ih (u - 1) (2 * Q) (doubleMask Q m1) (integratePeriodicGo (doubleMask Q F) (2 * Q) 0 (E_mid u) 0)
            (by omega) hper_m1' hper_m0 hbit_m1' hbit_m0 hs
          intro t
          have heq_u : u - 1 - ((rem' + 1 - 1 : Nat) : Int) = u - ((rem' + 1 + 1 - 1 : Nat) : Int) := by omega
          rw [heq_u] at hrec; exact hrec t
        | false =>
          have hodd' : maskXorParity Q ((m1 ||| m2) &&& ((1 <<< Q) - 1)) = false := hodd
          simp only [hodd', Bool.false_eq_true, ↓reduceIte] at hs
          have hper_u : ∀ t, comov X (t + Q) u = comov X t u := hlaw.1 (hxor_same.symm.trans hodd)
          have hper_m1 : ∀ t, comov X (t + Q) (u - 1 + 2) = comov X t (u - 1 + 2) := by
            intro t; rw [show u - 1 + 2 = u + 1 by omega]; exact hper1 t
          have hper_m0 : ∀ t, comov X (t + Q) (u - 1 + 1) = comov X t (u - 1 + 1) := by
            intro t; rw [show u - 1 + 1 = u by omega]; exact hper_u t
          have hbit_m1 : ∀ t, t < Q → m1.testBit t = comov X t (u - 1 + 2) := by
            intro t ht; rw [show u - 1 + 2 = u + 1 by omega]; exact hbit1 t ht
          have hbit_m0 : ∀ t, t < Q → (integratePeriodicGo F Q 0 (E_mid u) 0).testBit t = comov X t (u - 1 + 1) := by
            intro t ht; rw [show u - 1 + 1 = u by omega, hb0_eq]
            exact hinteg_bit Q F (fun s => comov X s u) (fun s hs => by rw [hFbit s hs]; exact hstep_u s) t ht
          have hrec := ih (u - 1) Q m1 (integratePeriodicGo F Q 0 (E_mid u) 0)
            (by omega) hper_m1 hper_m0 hbit_m1 hbit_m0 hs
          intro t
          have heq_u : u - 1 - ((rem' + 1 - 1 : Nat) : Int) = u - ((rem' + 1 + 1 - 1 : Nat) : Int) := by omega
          rw [heq_u] at hrec; exact hrec t
  have h0 := hgen d (-1) Q0 m1 m0 (by omega)
    (by simpa using hm1_per) (by simpa using hm0_per)
    (by simpa using hm1_bit) (by simpa using hm0_bit) hscan
  cases d with
  | zero => unfold antiperiodScan at hscan; cases hscan
  | succ d' =>
    intro t
    have heq : (-1 : Int) - ((d' + 1 - 1 : Nat) : Int) = -((d' + 1 : Nat) : Int) := by omega
    rw [heq] at h0; exact h0 t

/-- Packed co-moving streams of the phases of `0001` and `01`. -/
def colMask0001 (phi : Nat) (u : Int) : Nat :=
  packStream 8 (fun t => phase0001At phi t (u + (t : Int)))

def colMaskAlt (phi : Nat) (u : Int) : Nat :=
  packStream 2 (fun t => altPhase phi (u + (t : Int)))

/-- Kernel-verified exact `antiperiodScan` antiperiodicity certificates for all 3 mediated families:
- Case 1 (`0^k | 0001(phi_R)`): `d = [4, 7, 6, 5]` gives `(8, true)` (`16 ∤ p` for `k ≥ 6`),
  `d = [5, 8, 7, 6]` gives `(16, true)` (`32 ∤ p` for `k ≥ 7`).
- Case 2 (`0001(phi_M)^k | 0^∞`): `d = [4, 7, 6, 5]` gives `(2, true)` (`4 ∤ p` for `k ≥ 6`),
  `d = [7, 10, 9, 8]` gives `(8, true)` (`16 ∤ p` for `k ≥ 9`).
- Case 3 (`0^k | 01(phi_R)`): `d = [2, 3]` gives `(2, true)` (`k ≥ 2`), `d = [3, 4]` gives `(4, true)` (`k ≥ 3`),
  `d = [5, 6]` gives `(8, true)` (`k ≥ 5`), `d = [6, 7]` gives `(16, true)` (`k ≥ 6`). -/
theorem antiperiodic_certs :
    (antiperiodScan whiteRow 4 (-1) 8 (colMask0001 0 1) (colMask0001 0 0) = (8, true) ∧
     antiperiodScan whiteRow 7 (-1) 8 (colMask0001 1 1) (colMask0001 1 0) = (8, true) ∧
     antiperiodScan whiteRow 6 (-1) 8 (colMask0001 2 1) (colMask0001 2 0) = (8, true) ∧
     antiperiodScan whiteRow 5 (-1) 8 (colMask0001 3 1) (colMask0001 3 0) = (8, true)) ∧
    (antiperiodScan whiteRow 5 (-1) 8 (colMask0001 0 1) (colMask0001 0 0) = (16, true) ∧
     antiperiodScan whiteRow 8 (-1) 8 (colMask0001 1 1) (colMask0001 1 0) = (16, true) ∧
     antiperiodScan whiteRow 7 (-1) 8 (colMask0001 2 1) (colMask0001 2 0) = (16, true) ∧
     antiperiodScan whiteRow 6 (-1) 8 (colMask0001 3 1) (colMask0001 3 0) = (16, true)) ∧
    (antiperiodScan (phase0001 0) 4 (-1) 1 0 0 = (2, true) ∧
     antiperiodScan (phase0001 1) 7 (-1) 1 0 0 = (2, true) ∧
     antiperiodScan (phase0001 2) 6 (-1) 1 0 0 = (2, true) ∧
     antiperiodScan (phase0001 3) 5 (-1) 1 0 0 = (2, true)) ∧
    (antiperiodScan (phase0001 0) 7 (-1) 1 0 0 = (8, true) ∧
     antiperiodScan (phase0001 1) 10 (-1) 1 0 0 = (8, true) ∧
     antiperiodScan (phase0001 2) 9 (-1) 1 0 0 = (8, true) ∧
     antiperiodScan (phase0001 3) 8 (-1) 1 0 0 = (8, true)) ∧
    (antiperiodScan whiteRow 2 (-1) 2 (colMaskAlt 0 1) (colMaskAlt 0 0) = (2, true) ∧
     antiperiodScan whiteRow 3 (-1) 2 (colMaskAlt 1 1) (colMaskAlt 1 0) = (2, true)) ∧
    (antiperiodScan whiteRow 3 (-1) 2 (colMaskAlt 0 1) (colMaskAlt 0 0) = (4, true) ∧
     antiperiodScan whiteRow 4 (-1) 2 (colMaskAlt 1 1) (colMaskAlt 1 0) = (4, true)) ∧
    (antiperiodScan whiteRow 5 (-1) 2 (colMaskAlt 0 1) (colMaskAlt 0 0) = (8, true) ∧
     antiperiodScan whiteRow 6 (-1) 2 (colMaskAlt 1 1) (colMaskAlt 1 0) = (8, true)) ∧
    (antiperiodScan whiteRow 6 (-1) 2 (colMaskAlt 0 1) (colMaskAlt 0 0) = (16, true) ∧
     antiperiodScan whiteRow 7 (-1) 2 (colMaskAlt 1 1) (colMaskAlt 1 0) = (16, true)) := by
  decide

/-- Helper: lifting a `Q`-antiperiodic 2-domain column `u = -d` to ANY 3-domain sandwich
`X0` agreeing with `E_mid(x - k)` on `0 ≤ x < k` and `E_right(x - k)` on `x ≥ k` for `k ≥ d - 1`,
ruling out ultimate speed-`+1` periodicity `R30^p(X(t0)) = shift_p(X(t0))` for all `2^(a+1) ∤ p`! -/
theorem noncapture_from_antiperiodic (E_mid E_right : Int → Bool) (d Q a k p t0 : Nat)
    (hk : d ≤ k + 1) (haQ : 2 ^ a ∣ Q) (hp : 1 ≤ p) (hndvd : ¬ (2 ^ (a + 1) ∣ p))
    (hanti : ∀ t, comov (twoDomainStep E_mid E_right) (t + Q) (-(d : Int)) =
      !(comov (twoDomainStep E_mid E_right) t (-(d : Int))))
    (X0 : Int → Bool)
    (hmid : ∀ x : Int, 0 ≤ x → x < (k : Int) → X0 x = E_mid (x - (k : Int)))
    (hright : ∀ x : Int, (k : Int) ≤ x → X0 x = E_right (x - (k : Int)))
    (hcapt : ∀ x : Int, evol (evol X0 t0) p x = evol X0 t0 (x - (p : Int))) : False := by
  -- Compare `X0` against `X_ref(x) := twoDomainStep E_mid E_right (x - k)` on `x ≥ k - d + 1`:
  let X_ref (x : Int) : Bool := twoDomainStep E_mid E_right (x - (k : Int))
  have hagree : ∀ x : Int, ((k : Int) - (d : Int)) + 1 ≤ x → X_ref x = X0 x := by
    intro x hx
    dsimp only [X_ref]; unfold twoDomainStep
    by_cases hlt : x - (k : Int) < 0
    · simp only [hlt, ↓reduceIte]; exact (hmid x (by omega) (by omega)).symm
    · simp only [hlt, ↓reduceIte]; exact (hright x (by omega)).symm
  have hflip := comov_flip_xor X_ref X0 ((k : Int) - (d : Int)) hagree
  -- `comov X_ref t (k - d) = comov (twoDomainStep E_mid E_right) t (-d)`:
  have hshift : ∀ t, comov X_ref t ((k : Int) - (d : Int)) = comov (twoDomainStep E_mid E_right) t (-(d : Int)) := by
    intro t; unfold comov
    have h1 : evol (fun z => twoDomainStep E_mid E_right (z - (k : Int))) t ((k : Int) - (d : Int) + (t : Int)) =
        evol (twoDomainStep E_mid E_right) t ((k : Int) - (d : Int) + (t : Int) - (k : Int)) :=
      congrFun (Rule30FiniteRoots.evol_translate (k : Int) (twoDomainStep E_mid E_right) t) _
    dsimp only [X_ref]; rw [h1, show (k : Int) - (d : Int) + (t : Int) - (k : Int) = -(d : Int) + (t : Int) by omega]
  have hanti_X0 : ∀ t, comov X0 (t + Q) ((k : Int) - (d : Int)) = !(comov X0 t ((k : Int) - (d : Int))) := by
    intro t; rw [hflip (t + Q), hflip t, hshift (t + Q), hshift t, hanti t]
    cases comov (twoDomainStep E_mid E_right) t (-(d : Int)) <;>
    cases (X_ref ((k : Int) - (d : Int))) <;> cases (X0 ((k : Int) - (d : Int))) <;> rfl
  -- From `hcapt`, `comov X0 (t + p) u = comov X0 t u` for all `t ≥ t0`:
  have hper_X0 : ∀ t, t0 ≤ t → comov X0 (t + p) ((k : Int) - (d : Int)) = comov X0 t ((k : Int) - (d : Int)) := by
    intro t ht
    unfold comov
    have hdt : ∀ dt x, evol X0 (t0 + dt + p) x = evol X0 (t0 + dt) (x - (p : Int)) := by
      intro dt; induction dt with
      | zero =>
        intro x; rw [Nat.add_zero, ← Rule30FiniteRoots.evol_add]; exact hcapt x
      | succ dt ih =>
        intro x
        rw [show t0 + (dt + 1) + p = (t0 + dt + p) + 1 by omega, show t0 + (dt + 1) = (t0 + dt) + 1 by omega]
        (try simp only [evol_succ]); (try unfold stepLine)
        rw [ih (x - 1), ih x, ih (x + 1),
            show x - 1 - (p : Int) = x - (p : Int) - 1 by omega,
            show x + 1 - (p : Int) = x - (p : Int) + 1 by omega]
    have h1 := hdt (t - t0) ((k : Int) - (d : Int) + ((t + p : Nat) : Int))
    rw [show t0 + (t - t0) = t by omega,
        show (k : Int) - (d : Int) + ((t + p : Nat) : Int) - (p : Int) = (k : Int) - (d : Int) + (t : Int) by omega] at h1
    exact h1
  exact antiperiodic_forbids_period (fun t => comov X0 t ((k : Int) - (d : Int))) Q a p t0 hanti_X0 haQ hp hndvd hper_X0

private theorem travelling_period_parts :
    (∀ (X0 X0' : Int → Bool) (u0 : Int),
      (∀ x : Int, u0 + 1 ≤ x → X0 x = X0' x) →
      (∀ t : Nat, comov X0' t u0 = xor (comov X0 t u0) (xor (X0 u0) (X0' u0))) ∧
      (∀ p t : Nat, comov X0' (t + p) u0 = comov X0' t u0 ↔ comov X0 (t + p) u0 = comov X0 t u0)) ∧
    -- Case 1: `E_A | 0^k | 0001(phi_R)` (`k ≥ 6` kills `16 ∤ p`; `k ≥ 7` kills `32 ∤ p`):
    (∀ (phi_R : Fin 4) (k p t0 : Nat) (X0 : Int → Bool),
      (∀ x : Int, 0 ≤ x → x < (k : Int) → X0 x = false) →
      (∀ x : Int, (k : Int) ≤ x → X0 x = phase0001 phi_R.val (x - (k : Int))) →
      1 ≤ p → (∀ x : Int, evol (evol X0 t0) p x = evol X0 t0 (x - (p : Int))) →
      (6 ≤ k → 16 ∣ p) ∧ (7 ≤ k → 32 ∣ p)) ∧
    -- Case 2: `E_A | 0001(phi_M)^k | 0^∞` (`k ≥ 6` kills `4 ∤ p`; `k ≥ 9` kills `16 ∤ p`):
    (∀ (phi_M : Fin 4) (k p t0 : Nat) (X0 : Int → Bool),
      (∀ x : Int, 0 ≤ x → x < (k : Int) → X0 x = phase0001 phi_M.val (x - (k : Int))) →
      (∀ x : Int, (k : Int) ≤ x → X0 x = false) →
      1 ≤ p → (∀ x : Int, evol (evol X0 t0) p x = evol X0 t0 (x - (p : Int))) →
      (6 ≤ k → 4 ∣ p) ∧ (9 ≤ k → 16 ∣ p)) ∧
    -- Case 3: `E_A | 0^k | 01(phi_R)` (`k ≥ 2, 3, 5, 6` kills `4, 8, 16, 32 ∤ p`):
    (∀ (phi_R : Fin 2) (k p t0 : Nat) (X0 : Int → Bool),
      (∀ x : Int, 0 ≤ x → x < (k : Int) → X0 x = false) →
      (∀ x : Int, (k : Int) ≤ x → X0 x = altPhase phi_R.val (x - (k : Int))) →
      1 ≤ p → (∀ x : Int, evol (evol X0 t0) p x = evol X0 t0 (x - (p : Int))) →
      (2 ≤ k → 4 ∣ p) ∧ (3 ≤ k → 8 ∣ p) ∧ (5 ≤ k → 16 ∣ p) ∧ (6 ≤ k → 32 ∣ p)) := by
  -- Helper lemmas linking `comov (twoDomainStep _ E_right)` at `u = 0, 1` to `phase0001At, whiteRow, altPhase`:
  have hE3_right : ∀ (E_mid : Int → Bool) (phi : Nat) (u : Int), 0 ≤ u →
      (∀ t, comov (twoDomainStep E_mid (phase0001 phi)) (t + 8) u = comov (twoDomainStep E_mid (phase0001 phi)) t u) ∧
      (∀ t, t < 8 → (colMask0001 phi u).testBit t = comov (twoDomainStep E_mid (phase0001 phi)) t u) := by
    intro E_mid phi u hu
    have hmatch : ∀ t, comov (twoDomainStep E_mid (phase0001 phi)) t u = phase0001At phi t (u + (t : Int)) := by
      intro t
      have h1 := comov_one_way_horizon (twoDomainStep E_mid (phase0001 phi)) (phase0001 phi) 0
        (fun x hx => by unfold twoDomainStep; have hnot : ¬ (x < 0) := (by omega); simp [hnot]) t u hu
      rw [h1]; unfold comov; exact (phase0001At_eq_evol phi t (u + (t : Int))).symm
    constructor
    · intro t; rw [hmatch (t + 8), hmatch t]; unfold phase0001At
      have ht : (t + 8) % 8 = t % 8 := by omega
      have hx : ((u + ((t + 8 : Nat) : Int) - (phi : Int)) % 4 + 4) % 4 = ((u + (t : Int) - (phi : Int)) % 4 + 4) % 4 := by omega
      rw [ht, hx]
    · intro t ht; rw [hmatch t]; unfold colMask0001; exact packStream_testBit 8 _ t ht
  have hE1_right : ∀ (E_mid : Int → Bool) (u : Int), 0 ≤ u →
      (∀ t, comov (twoDomainStep E_mid whiteRow) (t + 1) u = comov (twoDomainStep E_mid whiteRow) t u) ∧
      (∀ t, t < 1 → (0 : Nat).testBit t = comov (twoDomainStep E_mid whiteRow) t u) := by
    intro E_mid u hu
    have hmatch : ∀ t, comov (twoDomainStep E_mid whiteRow) t u = false := by
      intro t
      have h1 := comov_one_way_horizon (twoDomainStep E_mid whiteRow) whiteRow 0
        (fun x hx => by unfold twoDomainStep; have hnot : ¬ (x < 0) := (by omega); simp [hnot]) t u hu
      rw [h1]; unfold comov
      have hiter : ∀ s z, evol whiteRow s z = false := by
        intro s; induction s with
        | zero => intro _; rfl
        | succ s ih => intro z; (try simp only [evol_succ]); (try unfold stepLine); (try unfold rule); rw [ih, ih, ih]; rfl
      exact hiter t _
    exact ⟨fun t => by rw [hmatch, hmatch], fun t _ => by rw [hmatch]; simp⟩
  have hE2_right : ∀ (E_mid : Int → Bool) (phi : Nat) (u : Int), 0 ≤ u →
      (∀ t, comov (twoDomainStep E_mid (altPhase phi)) (t + 2) u = comov (twoDomainStep E_mid (altPhase phi)) t u) ∧
      (∀ t, t < 2 → (colMaskAlt phi u).testBit t = comov (twoDomainStep E_mid (altPhase phi)) t u) := by
    intro E_mid phi u hu
    have hmatch : ∀ t, comov (twoDomainStep E_mid (altPhase phi)) t u = altPhase phi (u + (t : Int)) := by
      intro t
      have h1 := comov_one_way_horizon (twoDomainStep E_mid (altPhase phi)) (altPhase phi) 0
        (fun x hx => by unfold twoDomainStep; have hnot : ¬ (x < 0) := (by omega); simp [hnot]) t u hu
      rw [h1]; unfold comov
      have hiter : ∀ s z, evol (altPhase phi) s z = altPhase phi z := by
        intro s; induction s with
        | zero => intro _; rfl
        | succ s ih =>
          intro z; (try simp only [evol_succ])
          have : evol (altPhase phi) s = altPhase phi := funext ih
          rw [this]; exact altPhase_fixed phi z
      exact hiter t _
    constructor
    · intro t; rw [hmatch (t + 2), hmatch t]; unfold altPhase
      have hx : ((u + ((t + 2 : Nat) : Int) - (phi : Int)) % 2 + 2) % 2 = ((u + (t : Int) - (phi : Int)) % 2 + 2) % 2 := by omega
      rw [hx]
    · intro t ht; rw [hmatch t]; unfold colMaskAlt; exact packStream_testBit 2 _ t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Parity-Integrator Period Invariance Lemma:
    intro X0 X0' u0 hagree
    have hflip := comov_flip_xor X0 X0' u0 hagree
    refine ⟨hflip, fun p t => ?_⟩
    rw [hflip (t + p), hflip t]
    cases comov X0 (t + p) u0 <;> cases comov X0 t u0 <;> cases (X0 u0) <;> cases (X0' u0) <;> simp
  · -- Case 1: `E_A | 0^k | 0001(phi_R)`:
    intro phi_R k p t0 X0 hmid hright hp hcapt
    have hc1 := antiperiodic_certs.1
    have hc2 := antiperiodic_certs.2.1
    constructor
    · intro hk; apply Classical.byContradiction; intro hndvd
      rcases phi_R with ⟨v, hv⟩
      have hanti : ∃ d : Nat, d ≤ 7 ∧ ∀ t, comov (twoDomainStep whiteRow (phase0001 v)) (t + 8) (-(d : Int)) =
          !(comov (twoDomainStep whiteRow (phase0001 v)) t (-(d : Int))) := by
        match v, hv with
        | 0, _ => exact ⟨4, by omega, antiperiodScan_sound whiteRow (phase0001 0) 4 8 8 _ _ (hE3_right _ 0 1 (by omega)).1 (hE3_right _ 0 0 (by omega)).1 (hE3_right _ 0 1 (by omega)).2 (hE3_right _ 0 0 (by omega)).2 hc1.1⟩
        | 1, _ => exact ⟨7, by omega, antiperiodScan_sound whiteRow (phase0001 1) 7 8 8 _ _ (hE3_right _ 1 1 (by omega)).1 (hE3_right _ 1 0 (by omega)).1 (hE3_right _ 1 1 (by omega)).2 (hE3_right _ 1 0 (by omega)).2 hc1.2.1⟩
        | 2, _ => exact ⟨6, by omega, antiperiodScan_sound whiteRow (phase0001 2) 6 8 8 _ _ (hE3_right _ 2 1 (by omega)).1 (hE3_right _ 2 0 (by omega)).1 (hE3_right _ 2 1 (by omega)).2 (hE3_right _ 2 0 (by omega)).2 hc1.2.2.1⟩
        | 3, _ => exact ⟨5, by omega, antiperiodScan_sound whiteRow (phase0001 3) 5 8 8 _ _ (hE3_right _ 3 1 (by omega)).1 (hE3_right _ 3 0 (by omega)).1 (hE3_right _ 3 1 (by omega)).2 (hE3_right _ 3 0 (by omega)).2 hc1.2.2.2⟩
      obtain ⟨d, hd, hanti_d⟩ := hanti
      exact noncapture_from_antiperiodic whiteRow (phase0001 v) d 8 3 k p t0 (by omega) ⟨1, rfl⟩ hp hndvd hanti_d X0 hmid hright hcapt
    · intro hk; apply Classical.byContradiction; intro hndvd
      rcases phi_R with ⟨v, hv⟩
      have hanti : ∃ d : Nat, d ≤ 8 ∧ ∀ t, comov (twoDomainStep whiteRow (phase0001 v)) (t + 16) (-(d : Int)) =
          !(comov (twoDomainStep whiteRow (phase0001 v)) t (-(d : Int))) := by
        match v, hv with
        | 0, _ => exact ⟨5, by omega, antiperiodScan_sound whiteRow (phase0001 0) 5 8 16 _ _ (hE3_right _ 0 1 (by omega)).1 (hE3_right _ 0 0 (by omega)).1 (hE3_right _ 0 1 (by omega)).2 (hE3_right _ 0 0 (by omega)).2 hc2.1⟩
        | 1, _ => exact ⟨8, by omega, antiperiodScan_sound whiteRow (phase0001 1) 8 8 16 _ _ (hE3_right _ 1 1 (by omega)).1 (hE3_right _ 1 0 (by omega)).1 (hE3_right _ 1 1 (by omega)).2 (hE3_right _ 1 0 (by omega)).2 hc2.2.1⟩
        | 2, _ => exact ⟨7, by omega, antiperiodScan_sound whiteRow (phase0001 2) 7 8 16 _ _ (hE3_right _ 2 1 (by omega)).1 (hE3_right _ 2 0 (by omega)).1 (hE3_right _ 2 1 (by omega)).2 (hE3_right _ 2 0 (by omega)).2 hc2.2.2.1⟩
        | 3, _ => exact ⟨6, by omega, antiperiodScan_sound whiteRow (phase0001 3) 6 8 16 _ _ (hE3_right _ 3 1 (by omega)).1 (hE3_right _ 3 0 (by omega)).1 (hE3_right _ 3 1 (by omega)).2 (hE3_right _ 3 0 (by omega)).2 hc2.2.2.2⟩
      obtain ⟨d, hd, hanti_d⟩ := hanti
      exact noncapture_from_antiperiodic whiteRow (phase0001 v) d 16 4 k p t0 (by omega) ⟨1, rfl⟩ hp hndvd hanti_d X0 hmid hright hcapt
  · -- Case 2: `E_A | 0001(phi_M)^k | 0^∞`:
    intro phi_M k p t0 X0 hmid hright hp hcapt
    have hc1 := antiperiodic_certs.2.2.1
    have hc2 := antiperiodic_certs.2.2.2.1
    constructor
    · intro hk; apply Classical.byContradiction; intro hndvd
      rcases phi_M with ⟨v, hv⟩
      have hanti : ∃ d : Nat, d ≤ 7 ∧ ∀ t, comov (twoDomainStep (phase0001 v) whiteRow) (t + 2) (-(d : Int)) =
          !(comov (twoDomainStep (phase0001 v) whiteRow) t (-(d : Int))) := by
        match v, hv with
        | 0, _ => exact ⟨4, by omega, antiperiodScan_sound (phase0001 0) whiteRow 4 1 2 0 0 (hE1_right _ 1 (by omega)).1 (hE1_right _ 0 (by omega)).1 (hE1_right _ 1 (by omega)).2 (hE1_right _ 0 (by omega)).2 hc1.1⟩
        | 1, _ => exact ⟨7, by omega, antiperiodScan_sound (phase0001 1) whiteRow 7 1 2 0 0 (hE1_right _ 1 (by omega)).1 (hE1_right _ 0 (by omega)).1 (hE1_right _ 1 (by omega)).2 (hE1_right _ 0 (by omega)).2 hc1.2.1⟩
        | 2, _ => exact ⟨6, by omega, antiperiodScan_sound (phase0001 2) whiteRow 6 1 2 0 0 (hE1_right _ 1 (by omega)).1 (hE1_right _ 0 (by omega)).1 (hE1_right _ 1 (by omega)).2 (hE1_right _ 0 (by omega)).2 hc1.2.2.1⟩
        | 3, _ => exact ⟨5, by omega, antiperiodScan_sound (phase0001 3) whiteRow 5 1 2 0 0 (hE1_right _ 1 (by omega)).1 (hE1_right _ 0 (by omega)).1 (hE1_right _ 1 (by omega)).2 (hE1_right _ 0 (by omega)).2 hc1.2.2.2⟩
      obtain ⟨d, hd, hanti_d⟩ := hanti
      exact noncapture_from_antiperiodic (phase0001 v) whiteRow d 2 1 k p t0 (by omega) ⟨1, rfl⟩ hp hndvd hanti_d X0 hmid hright hcapt
    · intro hk; apply Classical.byContradiction; intro hndvd
      rcases phi_M with ⟨v, hv⟩
      have hanti : ∃ d : Nat, d ≤ 10 ∧ ∀ t, comov (twoDomainStep (phase0001 v) whiteRow) (t + 8) (-(d : Int)) =
          !(comov (twoDomainStep (phase0001 v) whiteRow) t (-(d : Int))) := by
        match v, hv with
        | 0, _ => exact ⟨7, by omega, antiperiodScan_sound (phase0001 0) whiteRow 7 1 8 0 0 (hE1_right _ 1 (by omega)).1 (hE1_right _ 0 (by omega)).1 (hE1_right _ 1 (by omega)).2 (hE1_right _ 0 (by omega)).2 hc2.1⟩
        | 1, _ => exact ⟨10, by omega, antiperiodScan_sound (phase0001 1) whiteRow 10 1 8 0 0 (hE1_right _ 1 (by omega)).1 (hE1_right _ 0 (by omega)).1 (hE1_right _ 1 (by omega)).2 (hE1_right _ 0 (by omega)).2 hc2.2.1⟩
        | 2, _ => exact ⟨9, by omega, antiperiodScan_sound (phase0001 2) whiteRow 9 1 8 0 0 (hE1_right _ 1 (by omega)).1 (hE1_right _ 0 (by omega)).1 (hE1_right _ 1 (by omega)).2 (hE1_right _ 0 (by omega)).2 hc2.2.2.1⟩
        | 3, _ => exact ⟨8, by omega, antiperiodScan_sound (phase0001 3) whiteRow 8 1 8 0 0 (hE1_right _ 1 (by omega)).1 (hE1_right _ 0 (by omega)).1 (hE1_right _ 1 (by omega)).2 (hE1_right _ 0 (by omega)).2 hc2.2.2.2⟩
      obtain ⟨d, hd, hanti_d⟩ := hanti
      exact noncapture_from_antiperiodic (phase0001 v) whiteRow d 8 3 k p t0 (by omega) ⟨1, rfl⟩ hp hndvd hanti_d X0 hmid hright hcapt
  · -- Case 3: `E_A | 0^k | 01(phi_R)`:
    intro phi_R k p t0 X0 hmid hright hp hcapt
    have hc1 := antiperiodic_certs.2.2.2.2.1
    have hc2 := antiperiodic_certs.2.2.2.2.2.1
    have hc3 := antiperiodic_certs.2.2.2.2.2.2.1
    have hc4 := antiperiodic_certs.2.2.2.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hk; apply Classical.byContradiction; intro hndvd
      rcases phi_R with ⟨v, hv⟩
      have hanti : ∃ d : Nat, d ≤ 3 ∧ ∀ t, comov (twoDomainStep whiteRow (altPhase v)) (t + 2) (-(d : Int)) =
          !(comov (twoDomainStep whiteRow (altPhase v)) t (-(d : Int))) := by
        match v, hv with
        | 0, _ => exact ⟨2, by omega, antiperiodScan_sound whiteRow (altPhase 0) 2 2 2 _ _ (hE2_right _ 0 1 (by omega)).1 (hE2_right _ 0 0 (by omega)).1 (hE2_right _ 0 1 (by omega)).2 (hE2_right _ 0 0 (by omega)).2 hc1.1⟩
        | 1, _ => exact ⟨3, by omega, antiperiodScan_sound whiteRow (altPhase 1) 3 2 2 _ _ (hE2_right _ 1 1 (by omega)).1 (hE2_right _ 1 0 (by omega)).1 (hE2_right _ 1 1 (by omega)).2 (hE2_right _ 1 0 (by omega)).2 hc1.2⟩
      obtain ⟨d, hd, hanti_d⟩ := hanti
      exact noncapture_from_antiperiodic whiteRow (altPhase v) d 2 1 k p t0 (by omega) ⟨1, rfl⟩ hp hndvd hanti_d X0 hmid hright hcapt
    · intro hk; apply Classical.byContradiction; intro hndvd
      rcases phi_R with ⟨v, hv⟩
      have hanti : ∃ d : Nat, d ≤ 4 ∧ ∀ t, comov (twoDomainStep whiteRow (altPhase v)) (t + 4) (-(d : Int)) =
          !(comov (twoDomainStep whiteRow (altPhase v)) t (-(d : Int))) := by
        match v, hv with
        | 0, _ => exact ⟨3, by omega, antiperiodScan_sound whiteRow (altPhase 0) 3 2 4 _ _ (hE2_right _ 0 1 (by omega)).1 (hE2_right _ 0 0 (by omega)).1 (hE2_right _ 0 1 (by omega)).2 (hE2_right _ 0 0 (by omega)).2 hc2.1⟩
        | 1, _ => exact ⟨4, by omega, antiperiodScan_sound whiteRow (altPhase 1) 4 2 4 _ _ (hE2_right _ 1 1 (by omega)).1 (hE2_right _ 1 0 (by omega)).1 (hE2_right _ 1 1 (by omega)).2 (hE2_right _ 1 0 (by omega)).2 hc2.2⟩
      obtain ⟨d, hd, hanti_d⟩ := hanti
      exact noncapture_from_antiperiodic whiteRow (altPhase v) d 4 2 k p t0 (by omega) ⟨1, rfl⟩ hp hndvd hanti_d X0 hmid hright hcapt
    · intro hk; apply Classical.byContradiction; intro hndvd
      rcases phi_R with ⟨v, hv⟩
      have hanti : ∃ d : Nat, d ≤ 6 ∧ ∀ t, comov (twoDomainStep whiteRow (altPhase v)) (t + 8) (-(d : Int)) =
          !(comov (twoDomainStep whiteRow (altPhase v)) t (-(d : Int))) := by
        match v, hv with
        | 0, _ => exact ⟨5, by omega, antiperiodScan_sound whiteRow (altPhase 0) 5 2 8 _ _ (hE2_right _ 0 1 (by omega)).1 (hE2_right _ 0 0 (by omega)).1 (hE2_right _ 0 1 (by omega)).2 (hE2_right _ 0 0 (by omega)).2 hc3.1⟩
        | 1, _ => exact ⟨6, by omega, antiperiodScan_sound whiteRow (altPhase 1) 6 2 8 _ _ (hE2_right _ 1 1 (by omega)).1 (hE2_right _ 1 0 (by omega)).1 (hE2_right _ 1 1 (by omega)).2 (hE2_right _ 1 0 (by omega)).2 hc3.2⟩
      obtain ⟨d, hd, hanti_d⟩ := hanti
      exact noncapture_from_antiperiodic whiteRow (altPhase v) d 8 3 k p t0 (by omega) ⟨1, rfl⟩ hp hndvd hanti_d X0 hmid hright hcapt
    · intro hk; apply Classical.byContradiction; intro hndvd
      rcases phi_R with ⟨v, hv⟩
      have hanti : ∃ d : Nat, d ≤ 7 ∧ ∀ t, comov (twoDomainStep whiteRow (altPhase v)) (t + 16) (-(d : Int)) =
          !(comov (twoDomainStep whiteRow (altPhase v)) t (-(d : Int))) := by
        match v, hv with
        | 0, _ => exact ⟨6, by omega, antiperiodScan_sound whiteRow (altPhase 0) 6 2 16 _ _ (hE2_right _ 0 1 (by omega)).1 (hE2_right _ 0 0 (by omega)).1 (hE2_right _ 0 1 (by omega)).2 (hE2_right _ 0 0 (by omega)).2 hc4.1⟩
        | 1, _ => exact ⟨7, by omega, antiperiodScan_sound whiteRow (altPhase 1) 7 2 16 _ _ (hE2_right _ 1 1 (by omega)).1 (hE2_right _ 1 0 (by omega)).1 (hE2_right _ 1 1 (by omega)).2 (hE2_right _ 1 0 (by omega)).2 hc4.2⟩
      obtain ⟨d, hd, hanti_d⟩ := hanti
      exact noncapture_from_antiperiodic whiteRow (altPhase v) d 16 4 k p t0 (by omega) ⟨1, rfl⟩ hp hndvd hanti_d X0 hmid hright hcapt


/-- Changing a row only at and left of `u0` does not change which periods the co-moving cell `u0`
has: `comov X0' (t + p) u0 = comov X0' t u0` exactly when the same holds for `X0`. -/
theorem comov_flip_period_iff (X0 X0' : Int → Bool) (u0 : Int)
    (hagree : ∀ x : Int, u0 + 1 ≤ x → X0 x = X0' x) (p t : Nat) :
    comov X0' (t + p) u0 = comov X0' t u0 ↔ comov X0 (t + p) u0 = comov X0 t u0 :=
  (travelling_period_parts.1 X0 X0' u0 hagree).2 p t

/-- Let `X0` be white on `[0, k)` and continue as a phase of the period-4 background `0001` from `k` on, with anything left of `0`. If from some time `t0` on the row moves one cell right per step with period `p`, then `16 ∣ p` when `k ≥ 6`, and `32 ∣ p` when `k ≥ 7`. -/
theorem travelling_period_dvd_white_0001 :
    ∀ (phi_R : Fin 4) (k p t0 : Nat) (X0 : Int → Bool),
        (∀ x : Int, 0 ≤ x → x < (k : Int) → X0 x = false) →
        (∀ x : Int, (k : Int) ≤ x → X0 x = phase0001 phi_R.val (x - (k : Int))) →
        1 ≤ p → (∀ x : Int, evol (evol X0 t0) p x = evol X0 t0 (x - (p : Int))) →
        (6 ≤ k → 16 ∣ p) ∧ (7 ≤ k → 32 ∣ p) :=
  travelling_period_parts.2.1

/-- Let `X0` be a phase of the period-4 background `0001` on `[0, k)` and white from `k` on, with anything left of `0`. If from some time `t0` on the row moves one cell right per step with period `p`, then `4 ∣ p` when `k ≥ 6`, and `16 ∣ p` when `k ≥ 9`. -/
theorem travelling_period_dvd_0001_white :
    ∀ (phi_M : Fin 4) (k p t0 : Nat) (X0 : Int → Bool),
        (∀ x : Int, 0 ≤ x → x < (k : Int) → X0 x = phase0001 phi_M.val (x - (k : Int))) →
        (∀ x : Int, (k : Int) ≤ x → X0 x = false) →
        1 ≤ p → (∀ x : Int, evol (evol X0 t0) p x = evol X0 t0 (x - (p : Int))) →
        (6 ≤ k → 4 ∣ p) ∧ (9 ≤ k → 16 ∣ p) :=
  travelling_period_parts.2.2.1

/-- Let `X0` be white on `[0, k)` and continue as a phase of the alternating background `01` from `k` on, with anything left of `0`. If from some time `t0` on the row moves one cell right per step with period `p`, then `4`, `8`, `16`, `32` divide `p` when `k` is at least `2`, `3`, `5`, `6`. -/
theorem travelling_period_dvd_white_01 :
    ∀ (phi_R : Fin 2) (k p t0 : Nat) (X0 : Int → Bool),
        (∀ x : Int, 0 ≤ x → x < (k : Int) → X0 x = false) →
        (∀ x : Int, (k : Int) ≤ x → X0 x = altPhase phi_R.val (x - (k : Int))) →
        1 ≤ p → (∀ x : Int, evol (evol X0 t0) p x = evol X0 t0 (x - (p : Int))) →
        (2 ≤ k → 4 ∣ p) ∧ (3 ≤ k → 8 ∣ p) ∧ (5 ≤ k → 16 ∣ p) ∧ (6 ≤ k → 32 ∣ p) :=
  travelling_period_parts.2.2.2
end Rule30WallLocking
end Ruliology.CellularAutomata
