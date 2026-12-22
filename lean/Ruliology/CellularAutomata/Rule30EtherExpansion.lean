module

public import Ruliology.CellularAutomata.Rule30EveryKLine
public import Ruliology.CellularAutomata.Rule30FiniteRoots

/-!
# Rule 30: how the difference between two orbits spreads on a periodic background

The *defect* of a configuration `E'` relative to a background `E` is the set of sites where they
differ (`defect E E' x = xor (E' x) (E x)`). `ExactLeft L D` and `ExactRight R D` say that `L` and
`R` are the leftmost and rightmost sites of `D`. Every theorem holds for every configuration of
the line, with `evol` the kit's Rule 30 evolution (`Rule30Realization.evol`).

Rule 30 is left-permutive, so the right edge of a defect moves right by exactly one cell per step
on every background (`defect_right_edge_iter`; compare `Rule30LightCone.evol_flip_leftmost`). This
module studies the left edge and the cells just behind the right edge. For the background `0001`
the exact growth rate is `Rule30EtherTiles.span_six`.

* **Growth from a finite test** (`forced_expansion_induction`). On any background orbit `E`, if
  every defect gains a cell left of its left edge within `H` steps and its left edge never moves
  more than `Dmax` cells right in fewer than `H` steps, then the width of every defect grows at
  rate at least `(H + 1) / H`.
* **Odd factors of a period are invisible behind the right edge** (`right_edge_tower_step`,
  `tower_period_drops_odd_factor`). Along the diagonals `R0 + t - k` behind the right edge the
  defect bits `α k t` obey the triangular parity recursion
  `α (k+1) (t+1) = α (k+1) t ⊕ towerF(e, α k t, α (k-1) t)`, driven by the background cells `e`.
  If the background columns have period `Q`, `Q ∣ P0` and `m` is odd, then every solution of
  period `P0 * m` already has period `P0`.
* **A finite test for the recursion** (`towerCertEmpty_sound`). If the bounded search
  `towerCertEmpty E P R0 maxK` returns `true`, no solution of the recursion driven by `E` has
  period `P`.
* **The left edge** (`defect_left_advance_iff`, `persistent_single_difference_widens`). The left
  edge moves right in one step exactly under an explicit three-cell condition on the background and
  the defect, and a single-cell defect that is still a single cell one step later has at least
  three cells the step after, on every background.
* **Rows that two steps move two cells right** (`two_steps_shift_two_iff_local`,
  `two_steps_shift_two_classification`). `evol x 2 = x (· - 2)` holds exactly when every pair of
  equal neighbours `x k = x (k+1)` is followed by two white cells, that is, when `x` is white, one
  of the two alternating rows, or alternating up to one equal pair and white after it.
  `Rule30MovingWaves` bounds the words of such rows at every period below 12; at period 2 this is
  the complete list.

Nothing here concerns the single-seed centre column.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EtherExpansion

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30EveryKLine (stepLine evol_succ)

theorem evol_zero_fn (u : Int → Bool) : evol u 0 = u := rfl

/-! ## Edge laws of a defect -/

def defect (E E' : Int → Bool) (x : Int) : Bool := xor (E' x) (E x)

def ExactLeft (L : Int) (D : Int → Bool) : Prop :=
  D L = true ∧ ∀ x : Int, x < L → D x = false

def ExactRight (R : Int) (D : Int → Bool) : Prop :=
  D R = true ∧ ∀ x : Int, R < x → D x = false

theorem defect_step_law (E E' : Int → Bool) (x : Int) :
    defect (stepLine E) (stepLine E') x =
      xor (defect E E' (x - 1))
        (xor ((xor (E x) (defect E E' x)) || (xor (E (x + 1)) (defect E E' (x + 1))))
             (E x || E (x + 1))) := by
  (try unfold defect); (try unfold stepLine); (try unfold rule)
  cases E (x - 1) <;> cases E' (x - 1) <;> cases E x <;> cases E' x <;>
    cases E (x + 1) <;> cases E' (x + 1) <;> rfl

theorem defect_right_edge_iter (t : Nat) (E E' : Int → Bool) (R0 : Int)
    (hR : ExactRight R0 (defect E E')) :
    ExactRight (R0 + (t : Int)) (defect (evol E t) (evol E' t)) := by
  induction t with
  | zero => simpa [evol_succ, evol_zero_fn] using hR
  | succ t ih =>
    have eR : R0 + ((t + 1 : Nat) : Int) = R0 + (t : Int) + 1 := by omega
    rw [eR]
    refine ⟨?_, ?_⟩
    · (try simp only [evol_succ])
      rw [defect_step_law, show R0 + (t : Int) + 1 - 1 = R0 + (t : Int) by omega,
          ih.1, ih.2 (R0 + (t : Int) + 1) (by omega), ih.2 (R0 + (t : Int) + 1 + 1) (by omega)]
      cases evol E t (R0 + (t : Int) + 1) <;> cases evol E t (R0 + (t : Int) + 1 + 1) <;> rfl
    · intro x hx; (try simp only [evol_succ])
      rw [defect_step_law, ih.2 (x - 1) (by omega), ih.2 x (by omega), ih.2 (x + 1) (by omega)]
      cases evol E t x <;> cases evol E t (x + 1) <;> rfl

theorem defect_left_lower_bound (t : Nat) (E E' : Int → Bool) (L0 : Int)
    (hL : ∀ x : Int, x < L0 → defect E E' x = false) :
    ∀ x : Int, x < L0 - (t : Int) → defect (evol E t) (evol E' t) x = false := by
  induction t with
  | zero => intro x hx; exact hL x (by omega)
  | succ t ih =>
    intro x hx; (try simp only [evol_succ])
    rw [defect_step_law, ih (x - 1) (by omega), ih x (by omega), ih (x + 1) (by omega)]
    cases evol E t x <;> cases evol E t (x + 1) <;> rfl

/-- Existence of exact leftmost defect site whenever bounded below and nonempty. -/
theorem exists_exactLeft_of_bound (Lmin R : Int) (D : Int → Bool)
    (hlow : ∀ x : Int, x < Lmin → D x = false) (hR : D R = true) :
    ∃ L : Int, Lmin ≤ L ∧ L ≤ R ∧ ExactLeft L D := by
  have hLR : Lmin ≤ R := by
    by_cases h : Lmin ≤ R
    · exact h
    · exfalso; have := hlow R (by omega); rw [hR] at this; cases this
  have hmin : ∀ N : Nat, (∃ d : Nat, d ≤ N ∧ D (Lmin + (d : Int)) = true) →
      ∃ d0 : Nat, d0 ≤ N ∧ D (Lmin + (d0 : Int)) = true ∧ ∀ j : Nat, j < d0 → D (Lmin + (j : Int)) = false := by
    intro N; induction N with
    | zero =>
      intro ⟨d, hd, hD⟩; have hd0 : d = 0 := by omega
      subst hd0; exact ⟨0, Nat.le_refl 0, hD, fun j hj => by omega⟩
    | succ N ih =>
      intro ⟨d, hd, hD⟩
      by_cases hprev : ∃ d' : Nat, d' ≤ N ∧ D (Lmin + (d' : Int)) = true
      · obtain ⟨d0, hd0, hD0, hlt0⟩ := ih hprev
        exact ⟨d0, by omega, hD0, hlt0⟩
      · refine ⟨N + 1, Nat.le_refl _, ?_, ?_⟩
        · have hdeq : d = N + 1 := by
            by_cases hle : d ≤ N
            · exfalso; exact hprev ⟨d, hle, hD⟩
            · omega
          rwa [← hdeq]
        · intro j hj
          cases hc : D (Lmin + (j : Int))
          · rfl
          · exfalso; exact hprev ⟨j, by omega, hc⟩
  obtain ⟨d0, hd0le, hD0, hlt0⟩ := hmin (R - Lmin).toNat
    ⟨(R - Lmin).toNat, Nat.le_refl _, by rw [show Lmin + ((R - Lmin).toNat : Int) = R by omega]; exact hR⟩
  refine ⟨Lmin + (d0 : Int), by omega, by omega, hD0, fun x hx => ?_⟩
  by_cases h1 : x < Lmin
  · exact hlow x h1
  · rw [show x = Lmin + ((x - Lmin).toNat : Int) by omega]
    exact hlt0 (x - Lmin).toNat (by omega)

/-! ## Growth from a finite test -/

/-- General all-`t` forced linear expansion induction from a period-`H` certificate `dL ≤ -1`. -/
theorem forced_expansion_induction (E : Nat → Int → Bool) (hE : ∀ t, E (t + 1) = stepLine (E t))
    (H Dmax : Nat) (hH : 1 ≤ H)
    (hstepH : ∀ t0 L0 E', ExactLeft L0 (defect (E t0) E') →
      ∃ x : Int, x ≤ L0 - 1 ∧ defect (E (t0 + H)) (evol E' H) x = true)
    (hrem : ∀ r t0 L0 E', r < H → ExactLeft L0 (defect (E t0) E') →
      ∃ x : Int, x ≤ L0 + (Dmax : Int) ∧ defect (E (t0 + r)) (evol E' r) x = true)
    (t0 : Nat) (L0 R0 : Int) (E' : Int → Bool)
    (hL0 : ExactLeft L0 (defect (E t0) E')) (hR0 : ExactRight R0 (defect (E t0) E')) :
    ∀ t : Nat, ∃ Lt : Int, ExactLeft Lt (defect (E (t0 + t)) (evol E' t)) ∧
      ExactRight (R0 + (t : Int)) (defect (E (t0 + t)) (evol E' t)) ∧
      Lt ≤ L0 - ((t / H : Nat) : Int) + (Dmax : Int) ∧
      (H : Int) * ((R0 + (t : Int) - Lt + 1)) ≥
        ((H + 1 : Nat) : Int) * (t : Int) + (H : Int) * (R0 - L0 + 1) - (H : Int) * (Dmax : Int) - ((H - 1 : Nat) : Int) := by
  have hE_iter : ∀ a b, E (a + b) = evol (E a) b := by
    intro a b; induction b with
    | zero => rfl
    | succ b ih => rw [← Nat.add_assoc, hE, ih]; rfl
  -- Induction on `q` for `t = q * H`:
  have hq : ∀ q : Nat, ∃ Lq : Int, ExactLeft Lq (defect (E (t0 + q * H)) (evol E' (q * H))) ∧
      Lq ≤ L0 - (q : Int) := by
    intro q; induction q with
    | zero => exact ⟨L0, by simpa [evol_succ, evol_zero_fn] using hL0, by omega⟩
    | succ q ih =>
      obtain ⟨Lq, hLq, hLq_le⟩ := ih
      have hx := hstepH (t0 + q * H) Lq (evol E' (q * H)) hLq
      obtain ⟨x, hxle, hxdef⟩ := hx
      have hadd : (q + 1) * H = q * H + H := by rw [Nat.add_mul, Nat.one_mul]
      have hlow := defect_left_lower_bound H (E (t0 + q * H)) (evol E' (q * H)) Lq hLq.2
      rw [← hE_iter (t0 + q * H) H] at hlow
      obtain ⟨L', _, hL'x, hL'ex⟩ := exists_exactLeft_of_bound (Lq - (H : Int)) x _ hlow hxdef
      refine ⟨L', ?_, by omega⟩
      rw [hadd, ← Rule30FiniteRoots.evol_add, show t0 + (q * H + H) = t0 + q * H + H by omega]
      exact hL'ex
  intro t
  let q := t / H
  let r := t % H
  obtain ⟨Lq, hLq, hLq_le⟩ := hq q
  have htr : t = r + q * H := by dsimp only [q, r]; rw [Nat.add_comm, Nat.mul_comm]; exact (Nat.div_add_mod t H).symm
  obtain ⟨x, hxle, hxdef⟩ := hrem r (t0 + q * H) Lq (evol E' (q * H)) (Nat.mod_lt t (by omega)) hLq
  have hlow := defect_left_lower_bound r (E (t0 + q * H)) (evol E' (q * H)) Lq hLq.2
  rw [← hE_iter (t0 + q * H) r] at hlow
  obtain ⟨Lt, _, hLtx, hLtex⟩ := exists_exactLeft_of_bound (Lq - (r : Int)) x _ hlow hxdef
  have hRt := defect_right_edge_iter t (E t0) E' R0 hR0
  rw [← hE_iter t0 t] at hRt
  refine ⟨Lt, ?_, hRt, ?_, ?_⟩
  · rw [htr, Nat.add_comm r (q * H), ← Rule30FiniteRoots.evol_add, show t0 + (q * H + r) = t0 + q * H + r by omega]; exact hLtex
  · dsimp only [q] at hLq_le; omega
  · have hdiv : (H : Int) * ((t / H : Nat) : Int) ≥ (t : Int) - ((H - 1 : Nat) : Int) := by
      have h1 : t = H * (t / H) + t % H := (Nat.div_add_mod t H).symm
      have h2 : t % H ≤ H - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt t (by omega))
      have hnat : t ≤ H * (t / H) + (H - 1) :=
        Nat.le_trans (Nat.le_of_eq h1) (Nat.add_le_add_left h2 (H * (t / H)))
      have hint : (t : Int) ≤ ((H * (t / H) + (H - 1) : Nat) : Int) := Int.ofNat_le.mpr hnat
      rw [Int.natCast_add, Int.natCast_mul] at hint
      omega
    have hmulH : (H : Int) * (R0 + (t : Int) - Lt + 1) ≥
        (H : Int) * (R0 + (t : Int) - (L0 - ((t / H : Nat) : Int) + (Dmax : Int)) + 1) := by
      have hle : R0 + (t : Int) - (L0 - ((t / H : Nat) : Int) + (Dmax : Int)) + 1 ≤ R0 + (t : Int) - Lt + 1 := by omega
      exact Int.mul_le_mul_of_nonneg_left hle (by omega)
    have hexp : (H : Int) * (R0 + (t : Int) - (L0 - ((t / H : Nat) : Int) + (Dmax : Int)) + 1) =
        (H : Int) * (t : Int) + (H : Int) * ((t / H : Nat) : Int) + (H : Int) * (R0 - L0 + 1) - (H : Int) * (Dmax : Int) := by
      have h1 : R0 + (t : Int) - (L0 - ((t / H : Nat) : Int) + (Dmax : Int)) + 1 =
          (t : Int) + ((t / H : Nat) : Int) + (R0 - L0 + 1) - (Dmax : Int) := by omega
      rw [h1]; simp [Int.mul_add, Int.mul_sub]
    have hH1 : ((H + 1 : Nat) : Int) * (t : Int) = (H : Int) * (t : Int) + (t : Int) := by
      rw [Int.natCast_add, Int.add_mul, show ((1 : Nat) : Int) * (t : Int) = (t : Int) by simp]
    omega

/-! ## The recursion behind the right edge -/

/-- Exact right-front tower forcing function `F_k(t)` from background bits `e_k(t), e_{k-1}(t)`
and lower tower layers `α_{k-1}(t), α_{k-2}(t)`. -/
def towerF (ek ek1 ak1 ak2 : Bool) : Bool :=
  xor ((xor ek ak1) || (xor ek1 ak2)) (ek || ek1)

/-- XOR sum `⊕_{i=0}^{n-1} f(t0 + i)`. -/
def xorRange (f : Nat → Bool) (t0 : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => xor (xorRange f t0 n) (f (t0 + n))

theorem xorRange_add (f : Nat → Bool) (t0 a b : Nat) :
    xorRange f t0 (a + b) = xor (xorRange f t0 a) (xorRange f (t0 + a) b) := by
  induction b with
  | zero => simp [xorRange]
  | succ b ih =>
    have : a + (b + 1) = (a + b) + 1 := by omega
    rw [this, xorRange, xorRange, ih, show t0 + (a + b) = t0 + a + b by omega]
    cases xorRange f t0 a <;> cases xorRange f (t0 + a) b <;> cases f (t0 + a + b) <;> rfl

theorem xorRange_periodic_mul (f : Nat → Bool) (P0 m t0 : Nat)
    (hper : ∀ t, f (t + P0) = f t) :
    xorRange f t0 (P0 * m) = if m % 2 == 1 then xorRange f t0 P0 else false := by
  have hshift : ∀ q, xorRange f (t0 + P0 * q) P0 = xorRange f t0 P0 := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      have h1 : ∀ n, xorRange f (t0 + P0 * (q + 1)) n = xorRange f (t0 + P0 * q) n := by
        intro n; induction n with
        | zero => rfl
        | succ n ihn =>
          unfold xorRange; rw [ihn]
          have harg : t0 + P0 * (q + 1) + n = (t0 + P0 * q + n) + P0 := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [harg, hper]
      rw [h1 P0, ih]
  induction m with
  | zero => simp [xorRange]
  | succ m ih =>
    have hm : P0 * (m + 1) = P0 * m + P0 := by rw [Nat.mul_add, Nat.mul_one]
    rw [hm, xorRange_add, ih, hshift m]
    by_cases hodd : m % 2 = 1
    · have h1 : (m % 2 == 1) = true := beq_iff_eq.mpr hodd
      have h2 : ((m + 1) % 2 == 1) = false := beq_false_of_ne (by omega)
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
      cases xorRange f t0 P0 <;> rfl
    · have h1 : (m % 2 == 1) = false := beq_false_of_ne hodd
      have h2 : ((m + 1) % 2 == 1) = true := beq_iff_eq.mpr (by omega)
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Bool.false_xor]

theorem tower_step_range (α F : Nat → Bool) (hstep : ∀ t, α (t + 1) = xor (α t) (F t)) (t0 n : Nat) :
    α (t0 + n) = xor (α t0) (xorRange F t0 n) := by
  induction n with
  | zero => simp [xorRange]
  | succ n ih =>
    have : t0 + (n + 1) = (t0 + n) + 1 := by omega
    rw [this, hstep, ih, xorRange]
    cases α t0 <;> cases xorRange F t0 n <;> cases F (t0 + n) <;> rfl

private theorem right_edge_tower_parts :
    (∀ (E E' : Nat → Int → Bool) (R0 : Int),
      (∀ t, E (t + 1) = stepLine (E t)) → (∀ t, E' (t + 1) = stepLine (E' t)) →
      ExactRight R0 (defect (E 0) (E' 0)) →
      let α (k t : Nat) : Bool := defect (E t) (E' t) (R0 + (t : Int) - (k : Int))
      let e (k t : Nat) : Bool := E t (R0 + (t : Int) + 1 - (k : Int))
      (∀ t, α 0 t = true) ∧
      (∀ k t, α (k + 1) (t + 1) =
        xor (α (k + 1) t) (towerF (e (k + 1) t) (e k t) (α k t) (if k = 0 then false else α (k - 1) t)))) ∧
    (∀ (e α : Nat → Nat → Bool) (Q P0 m : Nat),
      Q ∣ P0 → m % 2 = 1 →
      (∀ k t, e k (t + Q) = e k t) →
      (∀ t, α 0 t = true) →
      (∀ k t, α (k + 1) (t + 1) =
        xor (α (k + 1) t) (towerF (e (k + 1) t) (e k t) (α k t) (if k = 0 then false else α (k - 1) t))) →
      (∀ k t, α k (t + P0 * m) = α k t) →
      ∀ k t, α k (t + P0) = α k t) := by
  constructor
  · intro E E' R0 hE hE' hR0 α e
    have hE_it : ∀ t, E t = evol (E 0) t := by
      intro t; induction t with | zero => rfl | succ t ih => rw [hE, ih]; rfl
    have hE'_it : ∀ t, E' t = evol (E' 0) t := by
      intro t; induction t with | zero => rfl | succ t ih => rw [hE', ih]; rfl
    have hRt : ∀ t : Nat, ExactRight (R0 + (t : Int)) (defect (E t) (E' t)) := by
      intro t; rw [hE_it t, hE'_it t]; exact defect_right_edge_iter t (E 0) (E' 0) R0 hR0
    refine ⟨fun t => by dsimp only [α]; rw [show R0 + (t : Int) - ((0 : Nat) : Int) = R0 + (t : Int) by omega]; exact (hRt t).1, ?_⟩
    intro k t
    dsimp only [α, e]; rw [hE t, hE' t, defect_step_law]
    unfold towerF
    have e1 : R0 + ((t + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) - 1 = R0 + (t : Int) - ((k + 1 : Nat) : Int) := by omega
    have e2 : R0 + ((t + 1 : Nat) : Int) - ((k + 1 : Nat) : Int) = R0 + (t : Int) - (k : Int) := by omega
    have e3 : R0 + (t : Int) - (k : Int) + 1 = R0 + (t : Int) + 1 - (k : Int) := by omega
    have e4 : R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int) = R0 + (t : Int) - (k : Int) := by omega
    rw [e1, e2, e3, e4]
    cases k with
    | zero =>
      simp only [↓reduceIte]
      have hgt : R0 + (t : Int) < R0 + (t : Int) + 1 - ((0 : Nat) : Int) := by omega
      rw [(hRt t).2 _ hgt]
    | succ k' =>
      have hne : ¬ (k' + 1 = 0) := by omega
      simp only [hne, ↓reduceIte, Nat.add_sub_cancel]
      have e5 : R0 + (t : Int) + 1 - ((k' + 1 : Nat) : Int) = R0 + (t : Int) - (k' : Int) := by omega
      rw [e5]
  · intro e α Q P0 m hQP hm he hα0 hstep hperPm
    obtain ⟨q, hq⟩ := hQP
    have heP0 : ∀ k t, e k (t + P0) = e k t := by
      intro k t; rw [hq]
      have hmul : ∀ c s, e k (s + Q * c) = e k s := by
        intro c; induction c with
        | zero => intro s; simp
        | succ c ih => intro s; rw [show s + Q * (c + 1) = (s + Q * c) + Q by rw [Nat.mul_add, Nat.mul_one]; omega, he, ih]
      exact hmul q t
    -- Strong induction on `k`:
    have hstrong : ∀ N k, k ≤ N → ∀ t, α k (t + P0) = α k t := by
      intro N; induction N with
      | zero =>
        intro k hk t
        have hk0 : k = 0 := by omega
        subst hk0
        rw [hα0, hα0]
      | succ N ih =>
        intro k hk t
        by_cases hle : k ≤ N
        · exact ih k hle t
        · have hkeq : k = N + 1 := by omega
          subst hkeq
          let F (s : Nat) : Bool := towerF (e (N + 1) s) (e N s) (α N s) (if N = 0 then false else α (N - 1) s)
          have hFper : ∀ s, F (s + P0) = F s := by
            intro s; dsimp only [F]
            rw [heP0 (N + 1) s, heP0 N s, ih N (Nat.le_refl N) s]
            by_cases hN0 : N = 0
            · simp [hN0]
            · simp only [hN0, ↓reduceIte, ih (N - 1) (by omega) s]
          have hPm := tower_step_range (α (N + 1)) F (hstep N) t (P0 * m)
          rw [hperPm (N + 1) t, xorRange_periodic_mul F P0 m t hFper, beq_iff_eq.mpr hm] at hPm
          simp only [↓reduceIte] at hPm
          have hxor0 : xorRange F t P0 = false := by
            cases h1 : α (N + 1) t <;> cases h2 : xorRange F t P0 <;> simp_all
          have hP0 := tower_step_range (α (N + 1)) F (hstep N) t P0
          rw [hP0, hxor0, Bool.xor_false]
    intro k t; exact hstrong k k (Nat.le_refl k) t


/-- Behind the exact right edge `R0 + t` of the difference between two orbits `E` and `E'`, the cell `k` places to the left, `α k t`, obeys a one-step recursion. `α 0` is always `true`, and `α (k+1)` changes at time `t` by `towerF` of the background cells `e (k+1) t`, `e k t` and the two cells `α k t`, `α (k-1) t` below it. -/
theorem right_edge_tower_step :
    ∀ (E E' : Nat → Int → Bool) (R0 : Int),
        (∀ t, E (t + 1) = stepLine (E t)) → (∀ t, E' (t + 1) = stepLine (E' t)) →
        ExactRight R0 (defect (E 0) (E' 0)) →
        let α (k t : Nat) : Bool := defect (E t) (E' t) (R0 + (t : Int) - (k : Int))
        let e (k t : Nat) : Bool := E t (R0 + (t : Int) + 1 - (k : Int))
        (∀ t, α 0 t = true) ∧
        (∀ k t, α (k + 1) (t + 1) =
          xor (α (k + 1) t) (towerF (e (k + 1) t) (e k t) (α k t) (if k = 0 then false else α (k - 1) t))) :=
  right_edge_tower_parts.1

/-- Odd factors drop out of the tower recursion. If the background columns `e k` have period `Q` dividing `P0`, every level `α k` has period `P0 * m` with `m` odd, `α 0` is `true` and the recursion of `right_edge_tower_step` holds, then every level already has period `P0`. -/
theorem tower_period_drops_odd_factor :
    ∀ (e α : Nat → Nat → Bool) (Q P0 m : Nat),
        Q ∣ P0 → m % 2 = 1 →
        (∀ k t, e k (t + Q) = e k t) →
        (∀ t, α 0 t = true) →
        (∀ k t, α (k + 1) (t + 1) =
          xor (α (k + 1) t) (towerF (e (k + 1) t) (e k t) (α k t) (if k = 0 then false else α (k - 1) t))) →
        (∀ k t, α k (t + P0 * m) = α k t) →
        ∀ k t, α k (t + P0) = α k t :=
  right_edge_tower_parts.2
/-! ## A finite test for the recursion -/

/-- Bitwise `P`-bit right-front tower solver (tracks surviving `(α_{k-1}, α_k)` pairs as `Nat × Nat`
`P`-bit masks). Returns `true` iff the tower becomes EMPTY within `maxK` layers! -/
def popcountMaskGo (m : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => popcountMaskGo m k (if m.testBit k then acc + 1 else acc)

def popcountMask (P m : Nat) : Nat := popcountMaskGo m P 0

def xorMask (P m : Nat) : Bool := (popcountMask P m) % 2 == 1

def integrateMaskGo (F : Nat) : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, acc => acc
  | rem + 1, t, cur, acc =>
    let acc' := if cur then acc ||| (1 <<< t) else acc
    integrateMaskGo F rem (t + 1) (xor cur (F.testBit t)) acc'

def integrateMask (P F : Nat) (b0 : Bool) : Nat := integrateMaskGo F P 0 b0 0

def bgRightMaskGo (E : Nat → Int → Bool) (R0 : Int) (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | t + 1, acc =>
    let acc' := if E t (R0 + (t : Int) + 1 - (k : Int)) then acc ||| (1 <<< t) else acc
    bgRightMaskGo E R0 k t acc'

def bgRightMask (E : Nat → Int → Bool) (P : Nat) (R0 : Int) (k : Nat) : Nat :=
  bgRightMaskGo E R0 k P 0

def towerFMask (P ek ek1 ak1 ak2 : Nat) : Nat :=
  let maskP := (1 <<< P) - 1
  (((ek ^^^ ak1) ||| (ek1 ^^^ ak2)) ^^^ (ek ||| ek1)) &&& maskP

def insertPair (p : Nat × Nat) (l : List (Nat × Nat)) : List (Nat × Nat) :=
  if l.contains p then l else p :: l

def towerStepLayer (E : Nat → Int → Bool) (P : Nat) (R0 : Int) (k : Nat)
    (states : List (Nat × Nat)) : List (Nat × Nat) :=
  let ek := bgRightMask E P R0 k
  let ek1 := bgRightMask E P R0 (k - 1)
  states.foldl (fun acc (ak2, ak1) =>
    let F := towerFMask P ek ek1 ak1 ak2
    if xorMask P F then acc
    else
      let a0 := integrateMask P F false
      let a1 := integrateMask P F true
      insertPair (ak1, a1) (insertPair (ak1, a0) acc)) []

def towerCertEmptyGo (E : Nat → Int → Bool) (P : Nat) (R0 : Int) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, st => st.isEmpty
  | rem + 1, k, st =>
    if st.isEmpty then true
    else towerCertEmptyGo E P R0 rem (k + 1) (towerStepLayer E P R0 k st)

def towerCertEmpty (E : Nat → Int → Bool) (P : Nat) (R0 : Int) (maxK : Nat) : Bool :=
  let allOnes := (1 <<< P) - 1
  towerCertEmptyGo E P R0 maxK 1 [(0, allOnes)]

def packAGo (α : Nat → Nat → Bool) (k : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | t + 1, acc => packAGo α k t (if α k t then acc ||| (1 <<< t) else acc)

/-- Exact soundness of `towerCertEmpty`: if `towerCertEmpty E P R0 maxK = true`, then NO `P`-periodic
right-front tower solution `α` exists for background `E` at right edge `R0`! -/
theorem towerCertEmpty_sound (E : Nat → Int → Bool) (P : Nat) (_hP : 1 ≤ P) (R0 : Int) (maxK : Nat)
    (hcert : towerCertEmpty E P R0 maxK = true)
    (α : Nat → Nat → Bool)
    (hα0 : ∀ t, α 0 t = true)
    (hstep : ∀ k t, α (k + 1) (t + 1) =
      xor (α (k + 1) t) (towerF (E t (R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int)))
                                (E t (R0 + (t : Int) + 1 - (k : Int)))
                                (α k t) (if k = 0 then false else α (k - 1) t)))
    (hper : ∀ k t, α k (t + P) = α k t) : False := by
  -- Pack `α k` on `t = 0..P-1` into a `P`-bit mask `packA k`:
  let packA (k : Nat) : Nat := packAGo α k P 0
  have hpack_bit : ∀ k t, t < P → (packA k).testBit t = α k t := by
    intro k t ht
    have hgo : ∀ m acc, m ≤ P → (∀ i, m ≤ i → i < P → acc.testBit i = α k i) →
        (∀ i, i < m → acc.testBit i = false) →
        ∀ i, i < P → (packAGo α k m acc).testBit i = α k i := by
      intro m; induction m with
      | zero => intro acc _ hge _ i hi; unfold packAGo; exact hge i (Nat.zero_le i) hi
      | succ m ih =>
        intro acc hm hge hlt i hi; unfold packAGo
        apply ih _ (by omega)
        · intro j hj1 hj2
          by_cases hjm : m = j
          · subst hjm; cases h : α k m
            · exact hlt m (by omega)
            · simp [Nat.testBit_or, Nat.testBit_shiftLeft]
          · cases α k m with
            | false => exact hge j (by omega) hj2
            | true =>
              simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              have h10 : (1 : Nat).testBit (j - m) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [h10, hge j (by omega) hj2]
        · intro j hj
          cases α k m with
          | false => exact hlt j (by omega)
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have hnot : ¬ (j ≥ m) := by omega
            simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
            exact hlt j (by omega)
        · exact hi
    exact hgo P 0 (Nat.le_refl P) (fun _ h1 h2 => by omega) (fun _ _ => by simp) t ht
  have hpack_hi : ∀ k t, P ≤ t → (packA k).testBit t = false := by
    intro k t ht
    have hgo : ∀ m acc, (∀ j, P ≤ j → acc.testBit j = false) → m ≤ P → (packAGo α k m acc).testBit t = false := by
      intro m; induction m with
      | zero => intro acc hacc _; unfold packAGo; exact hacc t ht
      | succ m ih =>
        intro acc hacc hm; unfold packAGo
        apply ih _ (fun j hj => ?_) (by omega)
        cases α k m with
        | false => exact hacc j hj
        | true =>
          simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
          have h10 : (1 : Nat).testBit (j - m) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
              (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hacc j hj, h10]
    exact hgo P 0 (fun _ _ => by simp) (Nat.le_refl P)
  have hbg_bit : ∀ k t, t < P → (bgRightMask E P R0 k).testBit t = E t (R0 + (t : Int) + 1 - (k : Int)) := by
    intro k t ht
    have hgo : ∀ m acc, m ≤ P → (∀ i, m ≤ i → i < P → acc.testBit i = E i (R0 + (i : Int) + 1 - (k : Int))) →
        (∀ i, i < m → acc.testBit i = false) →
        ∀ i, i < P → (bgRightMaskGo E R0 k m acc).testBit i = E i (R0 + (i : Int) + 1 - (k : Int)) := by
      intro m; induction m with
      | zero => intro acc _ hge _ i hi; unfold bgRightMaskGo; exact hge i (Nat.zero_le i) hi
      | succ m ih =>
        intro acc hm hge hlt i hi; unfold bgRightMaskGo; dsimp only
        apply ih _ (by omega)
        · intro j hj1 hj2
          by_cases hjm : m = j
          · subst hjm; cases h : E m (R0 + (m : Int) + 1 - (k : Int))
            · exact hlt m (by omega)
            · simp [Nat.testBit_or, Nat.testBit_shiftLeft]
          · cases E m (R0 + (m : Int) + 1 - (k : Int)) with
            | false => exact hge j (by omega) hj2
            | true =>
              simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              have h10 : (1 : Nat).testBit (j - m) = false :=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                  (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [h10, hge j (by omega) hj2]
        · intro j hj
          cases E m (R0 + (m : Int) + 1 - (k : Int)) with
          | false => exact hlt j (by omega)
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have hnot : ¬ (j ≥ m) := by omega
            simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
            exact hlt j (by omega)
        · exact hi
    exact hgo P 0 (Nat.le_refl P) (fun _ h1 h2 => by omega) (fun _ _ => by simp) t ht
  have hpack0 : packA 0 = (1 <<< P) - 1 := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [show 1 <<< P = 2 ^ P by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]
    by_cases ht : t < P
    · rw [hpack_bit 0 t ht, hα0 t]; simp [ht]
    · rw [hpack_hi 0 t (by omega)]; simp [ht]
  have hmem_insert : ∀ (p q : Nat × Nat) (l : List (Nat × Nat)),
      (p = q ∨ q ∈ l) → q ∈ insertPair p l := by
    intro p q l h; unfold insertPair; split
    · rename_i hcon; rcases h with rfl | hmem; exact List.contains_iff_mem.mp hcon; exact hmem
    · rcases h with rfl | hmem; exact List.Mem.head _; exact List.Mem.tail _ hmem
  -- `xorMask P F` equals `xorRange (fun t => F.testBit t) 0 P`:
  have hxor_eq : ∀ F, xorMask P F = xorRange (fun t => F.testBit t) 0 P := by
    intro F; unfold xorMask popcountMask
    have hgo : ∀ m acc, ((popcountMaskGo F m acc) % 2 == 1) = xor (acc % 2 == 1) (xorRange (fun t => F.testBit t) 0 m) := by
      intro m; induction m with
      | zero => intro acc; unfold popcountMaskGo xorRange; simp
      | succ m ih =>
        intro acc; unfold popcountMaskGo xorRange
        rw [ih, Nat.zero_add]
        cases F.testBit m with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          have h1 : ((acc + 1) % 2 == 1) = !(acc % 2 == 1) := by
            by_cases h : acc % 2 = 1
            · rw [beq_iff_eq.mpr h, beq_false_of_ne (by omega)]; rfl
            · rw [beq_false_of_ne h, beq_iff_eq.mpr (by omega)]; rfl
          rw [h1]; cases (acc % 2 == 1) <;> cases xorRange (fun t => F.testBit t) 0 m <;> rfl
    have h0 := hgo P 0; simpa using h0
  -- `integrateMask P F (α (k+1) 0) = packA (k+1)` when `F.testBit t = F_{k+1}(t)`:
  have hinteg : ∀ k F, (∀ t, t < P → F.testBit t =
      towerF (E t (R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int)))
             (E t (R0 + (t : Int) + 1 - (k : Int)))
             (α k t) (if k = 0 then false else α (k - 1) t)) →
      integrateMask P F (α (k + 1) 0) = packA (k + 1) := by
    intro k F hF
    apply Nat.eq_of_testBit_eq; intro t
    have hgo : ∀ rem idx cur acc,
        idx + rem = P →
        cur = α (k + 1) idx →
        (∀ i, i < idx → acc.testBit i = α (k + 1) i) →
        (∀ i, idx ≤ i → acc.testBit i = false) →
        (integrateMaskGo F rem idx cur acc).testBit t = if t < P then α (k + 1) t else false := by
      intro rem; induction rem with
      | zero =>
        intro idx cur acc hsum _ hlt hge
        unfold integrateMaskGo
        by_cases ht : t < P
        · simp only [ht, ↓reduceIte]; exact hlt t (by omega)
        · simp only [ht, ↓reduceIte]; exact hge t (by omega)
      | succ rem ih =>
        intro idx cur acc hsum hcur hlt hge
        unfold integrateMaskGo; dsimp only
        apply ih (idx + 1) (xor cur (F.testBit idx)) (if cur then acc ||| (1 <<< idx) else acc) (by omega)
        · rw [hcur, hF idx (by omega), hstep k idx]
        · intro i hi
          by_cases hit : i < idx
          · cases cur with
            | false => exact hlt i hit
            | true =>
              simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
              have hnot : ¬ (i ≥ idx) := by omega
              simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
              exact hlt i hit
          · have hieq : i = idx := by omega
            subst hieq; rw [← hcur]
            cases hc : cur with
            | false => exact hge i (Nat.le_refl i)
            | true => simp [Nat.testBit_or, Nat.testBit_shiftLeft]
        · intro i hi
          cases cur with
          | false => exact hge i (by omega)
          | true =>
            simp only [↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            rw [hge i (by omega), Bool.false_or]
            have h10 : (1 : Nat).testBit (i - idx) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 1 < 2 ^ 1 by decide)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            simp [h10]
    unfold integrateMask
    rw [hgo P 0 (α (k + 1) 0) 0 (by omega) rfl (fun _ hi => by omega) (fun _ _ => by simp)]
    by_cases ht : t < P
    · simp only [ht, ↓reduceIte]; exact (hpack_bit (k + 1) t ht).symm
    · simp only [ht, ↓reduceIte]; exact (hpack_hi (k + 1) t (by omega)).symm
  -- Show `(if k = 0 then 0 else packA (k - 1), packA k)` stays in `st` at every layer `k`:
  have hlayer : ∀ k st,
      ((if k = 0 then 0 else packA (k - 1)), packA k) ∈ st →
      (packA k, packA (k + 1)) ∈ towerStepLayer E P R0 (k + 1) st := by
    intro k st hm
    let ak2 := if k = 0 then 0 else packA (k - 1)
    let ak1 := packA k
    let F := towerFMask P (bgRightMask E P R0 (k + 1)) (bgRightMask E P R0 k) ak1 ak2
    have hF_bit : ∀ t, t < P → F.testBit t =
        towerF (E t (R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int)))
               (E t (R0 + (t : Int) + 1 - (k : Int)))
               (α k t) (if k = 0 then false else α (k - 1) t) := by
      intro t ht
      dsimp only [F]; unfold towerFMask towerF
      rw [Nat.testBit_and, show 1 <<< P = 2 ^ P by simp [Nat.shiftLeft_eq], Nat.testBit_two_pow_sub_one]
      simp only [ht, decide_true, Bool.and_true, Nat.testBit_xor, Nat.testBit_or,
        hbg_bit (k + 1) t ht, hbg_bit k t ht]
      have h1 : ak1.testBit t = α k t := hpack_bit k t ht
      have h2 : ak2.testBit t = if k = 0 then false else α (k - 1) t := by
        dsimp only [ak2]; split; simp; exact hpack_bit (k - 1) t ht
      rw [h1, h2]
    have hxorF : xorMask P F = false := by
      rw [hxor_eq F]
      have hrange : xorRange (fun t => F.testBit t) 0 P =
          xorRange (fun t => towerF (E t (R0 + (t : Int) + 1 - ((k + 1 : Nat) : Int)))
                                    (E t (R0 + (t : Int) + 1 - (k : Int)))
                                    (α k t) (if k = 0 then false else α (k - 1) t)) 0 P := by
        have hcongr : ∀ m (f g : Nat → Bool), (∀ i, i < m → f i = g i) → xorRange f 0 m = xorRange g 0 m := by
          intro m f g hfg; induction m with
          | zero => rfl
          | succ m ih => unfold xorRange; rw [ih (fun i hi => hfg i (by omega)), Nat.zero_add, hfg m (by omega)]
        exact hcongr P _ _ hF_bit
      rw [hrange]
      have hts := tower_step_range (α (k + 1)) _ (hstep k) 0 P
      have hp0 : α (k + 1) P = α (k + 1) 0 := by simpa using hper (k + 1) 0
      rw [Nat.zero_add, hp0] at hts
      cases ha : α (k + 1) 0 <;> cases hx : xorRange _ 0 P <;> simp_all
    have hint_eq := hinteg k F hF_bit
    unfold towerStepLayer; dsimp only
    let ek := bgRightMask E P R0 (k + 1)
    let ek1 := bgRightMask E P R0 (k + 1 - 1)
    let stepFn := fun (acc : List (Nat × Nat)) (p : Nat × Nat) =>
      let Fm := towerFMask P ek ek1 p.2 p.1
      if xorMask P Fm then acc
      else insertPair (p.2, integrateMask P Fm true) (insertPair (p.2, integrateMask P Fm false) acc)
    have hmono : ∀ (l acc : List (Nat × Nat)) (q : Nat × Nat), q ∈ acc → q ∈ l.foldl stepFn acc := by
      intro l; induction l with
      | nil => intro acc q hq; exact hq
      | cons hd tl ih =>
        intro acc q hq; apply ih; dsimp only [stepFn]; split
        · exact hq
        · exact hmem_insert _ _ _ (Or.inr (hmem_insert _ _ _ (Or.inr hq)))
    have hhit : ∀ (l acc : List (Nat × Nat)), (ak2, ak1) ∈ l → (ak1, packA (k + 1)) ∈ l.foldl stepFn acc := by
      intro l; induction l with
      | nil => intro _ h; cases h
      | cons hd tl ih =>
        intro acc hmem
        cases hmem with
        | head =>
          dsimp only [List.foldl]
          apply hmono
          dsimp only [stepFn]
          have hFeq : towerFMask P ek ek1 ak1 ak2 = F := rfl
          rw [hFeq, hxorF]
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases ha0 : α (k + 1) 0
          · rw [ha0] at hint_eq; rw [hint_eq]
            exact hmem_insert _ _ _ (Or.inr (hmem_insert _ _ _ (Or.inl rfl)))
          · rw [ha0] at hint_eq; rw [hint_eq]
            exact hmem_insert _ _ _ (Or.inl rfl)
        | tail _ htl => exact ih _ htl
    exact hhit st [] hm
  -- Trace `towerCertEmptyGo`:
  unfold towerCertEmpty at hcert
  have hgo_false : ∀ rem k st,
      ((if k = 0 then 0 else packA (k - 1)), packA k) ∈ st →
      towerCertEmptyGo E P R0 rem (k + 1) st = false := by
    intro rem; induction rem with
    | zero =>
      intro k st hm; unfold towerCertEmptyGo
      cases st with | nil => cases hm | cons _ _ => rfl
    | succ rem ih =>
      intro k st hm; unfold towerCertEmptyGo
      cases hst : st with
      | nil => rw [hst] at hm; cases hm
      | cons hd tl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        apply ih (k + 1) _
        have h1 := hlayer k (hd :: tl) (by rw [← hst]; exact hm)
        have hne : ¬ (k + 1 = 0) := by omega
        simpa [hne] using h1
  have hinit : ((if 0 = 0 then 0 else packA (0 - 1)), packA 0) ∈ [(0, (1 <<< P) - 1)] := by
    simp only [↓reduceIte, hpack0]; exact List.Mem.head _
  have hfalse := hgo_false maxK 0 [(0, (1 <<< P) - 1)] hinit
  rw [hfalse] at hcert; cases hcert

/-! ## The left edge of a defect -/

theorem defect_right_edge_step (E E' : Int → Bool) (R : Int) (hR : ExactRight R (defect E E')) :
    ExactRight (R + 1) (defect (stepLine E) (stepLine E')) := by
  refine ⟨?_, ?_⟩
  · rw [defect_step_law, show R + 1 - 1 = R by omega, hR.1, hR.2 (R + 1) (by omega), hR.2 (R + 1 + 1) (by omega)]
    cases E (R + 1) <;> cases E (R + 1 + 1) <;> rfl
  · intro x hx
    rw [defect_step_law, hR.2 (x - 1) (by omega), hR.2 x (by omega), hR.2 (x + 1) (by omega)]
    cases E x <;> cases E (x + 1) <;> rfl

theorem defect_left_edge_step (E E' : Int → Bool) (L : Int) (hL : ExactLeft L (defect E E')) :
    (∀ x : Int, x < L - 1 → defect (stepLine E) (stepLine E') x = false) ∧
    defect (stepLine E) (stepLine E') (L - 1) = !(E (L - 1)) := by
  constructor
  · intro x hx
    rw [defect_step_law, hL.2 (x - 1) (by omega), hL.2 x (by omega), hL.2 (x + 1) (by omega)]
    cases E x <;> cases E (x + 1) <;> rfl
  · rw [defect_step_law, hL.2 (L - 1 - 1) (by omega), hL.2 (L - 1) (by omega),
        show L - 1 + 1 = L by omega, hL.1]
    cases E (L - 1) <;> cases E L <;> rfl

theorem defect_left_advance_iff (E E' : Int → Bool) (L : Int) (hL : ExactLeft L (defect E E')) :
    (defect (stepLine E) (stepLine E') (L - 1) = false ∧ defect (stepLine E) (stepLine E') L = false) ↔
    (E (L - 1) = true ∧
      ((defect E E' (L + 1) = false ∧ E (L + 1) = true) ∨
       (defect E E' (L + 1) = true ∧ E L ≠ E (L + 1)))) := by
  have h1 := (defect_left_edge_step E E' L hL).2
  have h2 : defect (stepLine E) (stepLine E') L =
      xor ((!(E L)) || xor (E (L + 1)) (defect E E' (L + 1))) (E L || E (L + 1)) := by
    rw [defect_step_law, hL.2 (L - 1) (by omega), hL.1]
    cases E L <;> cases E (L + 1) <;> cases defect E E' (L + 1) <;> rfl
  rw [h1, h2]
  cases E (L - 1) <;> cases E L <;> cases E (L + 1) <;> cases defect E E' (L + 1) <;> decide

theorem persistent_single_difference_widens (E E' : Int → Bool) (x0 : Int)
    (hW0 : ∀ x : Int, defect E E' x = (x == x0))
    (hW1 : ∀ x : Int, defect (stepLine E) (stepLine E') x = (x == x0 + 1)) :
    E (x0 - 1) = true ∧ E (x0 + 1) = true ∧ stepLine E x0 = false ∧
    defect (evol E 2) (evol E' 2) x0 = true ∧
    defect (evol E 2) (evol E' 2) (x0 + 2) = true := by
  have hL0 : ExactLeft x0 (defect E E') :=
    ⟨by rw [hW0]; simp, fun x hx => by rw [hW0]; exact beq_false_of_ne (by omega)⟩
  have hR0 : ExactRight x0 (defect E E') :=
    ⟨by rw [hW0]; simp, fun x hx => by rw [hW0]; exact beq_false_of_ne (by omega)⟩
  have hadv := (defect_left_advance_iff E E' x0 hL0).mp
    ⟨by rw [hW1]; exact beq_false_of_ne (by omega), by rw [hW1]; exact beq_false_of_ne (by omega)⟩
  have hd1 : defect E E' (x0 + 1) = false := by rw [hW0]; exact beq_false_of_ne (by omega)
  have hEm1 : E (x0 - 1) = true := hadv.1
  have hEp1 : E (x0 + 1) = true := by
    rcases hadv.2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · rw [hd1] at h; cases h
  have hE1x0 : stepLine E x0 = false := by
    (try unfold stepLine); (try unfold rule); rw [hEm1, hEp1]; cases E x0 <;> rfl
  have hL1 : ExactLeft (x0 + 1) (defect (stepLine E) (stepLine E')) :=
    ⟨by rw [hW1]; simp, fun x hx => by rw [hW1]; exact beq_false_of_ne (by omega)⟩
  have hR1 : ExactRight (x0 + 1) (defect (stepLine E) (stepLine E')) :=
    ⟨by rw [hW1]; simp, fun x hx => by rw [hW1]; exact beq_false_of_ne (by omega)⟩
  have hD2L := (defect_left_edge_step (stepLine E) (stepLine E') (x0 + 1) hL1).2
  have hD2R := (defect_right_edge_step (stepLine E) (stepLine E') (x0 + 1) hR1).1
  rw [show x0 + 1 - 1 = x0 by omega, hE1x0] at hD2L
  rw [show x0 + 1 + 1 = x0 + 2 by omega] at hD2R
  exact ⟨hEm1, hEp1, hE1x0, hD2L, hD2R⟩

/-! ## Rows that two steps move two cells right -/

def g2Formula (z1 z2 z3 z4 : Bool) : Bool :=
  (!(xor z1 z2)) && (z3 || z4)

theorem evol_two_eq_xor_g2 (Z : Int → Bool) (x : Int) :
    evol Z 2 x = xor (Z (x - 2)) (g2Formula (Z (x - 1)) (Z x) (Z (x + 1)) (Z (x + 2))) := by
  simp only [evol_succ, evol_zero_fn, stepLine, rule, g2Formula]
  have e1 : x - 1 - 1 = x - 2 := by omega
  have e2 : x - 1 + 1 = x := by omega
  have e3 : x + 1 - 1 = x := by omega
  have e4 : x + 1 + 1 = x + 2 := by omega
  rw [e1, e2, e3, e4]
  cases Z (x - 2) <;> cases Z (x - 1) <;> cases Z x <;> cases Z (x + 1) <;> cases Z (x + 2) <;> rfl

private theorem shift_two_parts :
    (∀ Z x, evol Z 2 x = xor (Z (x - 2)) (g2Formula (Z (x - 1)) (Z x) (Z (x + 1)) (Z (x + 2)))) ∧
    (∀ X0 : Int → Bool,
      (∀ x : Int, evol X0 2 x = X0 (x - 2)) ↔
      (∀ k : Int, X0 k = X0 (k + 1) → X0 (k + 2) = false ∧ X0 (k + 3) = false)) ∧
    (∀ X0 : Int → Bool,
      (∀ x : Int, evol X0 2 x = X0 (x - 2)) ↔
      ((∀ k : Int, X0 k ≠ X0 (k + 1)) ∨
       (∀ x : Int, X0 x = false) ∨
       (∃ m : Int, (∀ x : Int, x ≤ m - 1 → X0 x ≠ X0 (x + 1)) ∧
         X0 m = X0 (m + 1) ∧ (∀ x : Int, m + 2 ≤ x → X0 x = false)))) := by
  have hiff : ∀ X0 : Int → Bool,
      (∀ x : Int, evol X0 2 x = X0 (x - 2)) ↔
      (∀ k : Int, X0 k = X0 (k + 1) → X0 (k + 2) = false ∧ X0 (k + 3) = false) := by
    intro X0
    constructor
    · intro h k heq
      have hx := h (k + 1)
      rw [evol_two_eq_xor_g2] at hx
      unfold g2Formula at hx
      have e1 : k + 1 - 1 = k := by omega
      have e2 : k + 1 + 1 = k + 2 := by omega
      have e3 : k + 1 + 2 = k + 3 := by omega
      rw [e1, e2, e3, heq] at hx
      cases h0 : X0 (k + 1 - 2) <;> cases h1 : X0 (k + 1) <;>
        cases h2 : X0 (k + 2) <;> cases h3 : X0 (k + 3) <;> simp_all
    · intro h x
      rw [evol_two_eq_xor_g2]
      unfold g2Formula
      by_cases heq : X0 (x - 1) = X0 x
      · have hz := h (x - 1) (by rw [show x - 1 + 1 = x by omega]; exact heq)
        rw [show x - 1 + 2 = x + 1 by omega, show x - 1 + 3 = x + 2 by omega] at hz
        rw [hz.1, hz.2]; cases X0 (x - 2) <;> cases X0 (x - 1) <;> cases X0 x <;> rfl
      · cases h1 : X0 (x - 1) <;> cases h2 : X0 x <;> simp_all
  refine ⟨evol_two_eq_xor_g2, hiff, ?_⟩
  intro X0
  rw [hiff X0]
  constructor
  · intro h
    -- Propagation lemma: if `X0 k = X0 (k + 1)`, then `∀ x ≥ k + 2, X0 x = false`!
    have hprop : ∀ k : Int, X0 k = X0 (k + 1) → ∀ n : Nat, X0 (k + 2 + (n : Int)) = false := by
      intro k hk n
      have hpair : ∀ q : Nat, X0 (k + 2 + 2 * (q : Int)) = false ∧ X0 (k + 2 + 2 * (q : Int) + 1) = false := by
        intro q; induction q with
        | zero =>
          have h0 := h k hk
          refine ⟨?_, ?_⟩
          · rw [show k + 2 + 2 * ((0 : Nat) : Int) = k + 2 by omega]; exact h0.1
          · rw [show k + 2 + 2 * ((0 : Nat) : Int) + 1 = k + 3 by omega]; exact h0.2
        | succ q ih =>
          have hnext := h (k + 2 + 2 * (q : Int)) (by rw [ih.1, ih.2])
          refine ⟨?_, ?_⟩
          · rw [show k + 2 + 2 * ((q + 1 : Nat) : Int) = k + 2 + 2 * (q : Int) + 2 by omega]; exact hnext.1
          · rw [show k + 2 + 2 * ((q + 1 : Nat) : Int) + 1 = k + 2 + 2 * (q : Int) + 3 by omega]; exact hnext.2
      have hq := hpair (n / 2)
      by_cases hev : n % 2 = 0
      · rw [show k + 2 + (n : Int) = k + 2 + 2 * ((n / 2 : Nat) : Int) by omega]; exact hq.1
      · rw [show k + 2 + (n : Int) = k + 2 + 2 * ((n / 2 : Nat) : Int) + 1 by omega]; exact hq.2
    -- Classical trichotomy on `E_eq = {k | X0 k = X0 (k + 1)}`:
    by_cases hne : ∃ k : Int, X0 k = X0 (k + 1)
    · by_cases hlb : ∃ b : Int, ∀ k : Int, X0 k = X0 (k + 1) → b ≤ k
      · -- Nonempty and bounded below: find minimum `m`!
        obtain ⟨k0, hk0⟩ := hne
        obtain ⟨b, hb⟩ := hlb
        have hmin : ∀ N : Nat, (∃ d : Nat, d ≤ N ∧ X0 (b + (d : Int)) = X0 (b + (d : Int) + 1)) →
            ∃ d0 : Nat, d0 ≤ N ∧ X0 (b + (d0 : Int)) = X0 (b + (d0 : Int) + 1) ∧
              ∀ j : Nat, j < d0 → X0 (b + (j : Int)) ≠ X0 (b + (j : Int) + 1) := by
          intro N; induction N with
          | zero =>
            intro ⟨d, hd, hEq⟩; have hd0 : d = 0 := by omega
            subst hd0; exact ⟨0, Nat.le_refl 0, hEq, fun j hj => by omega⟩
          | succ N ih =>
            intro ⟨d, hd, hEq⟩
            by_cases hprev : ∃ d' : Nat, d' ≤ N ∧ X0 (b + (d' : Int)) = X0 (b + (d' : Int) + 1)
            · obtain ⟨d0, hd0, hEq0, hlt0⟩ := ih hprev
              exact ⟨d0, by omega, hEq0, hlt0⟩
            · refine ⟨N + 1, Nat.le_refl _, ?_, ?_⟩
              · have hdeq : d = N + 1 := by
                  by_cases hle : d ≤ N
                  · exfalso; exact hprev ⟨d, hle, hEq⟩
                  · omega
                rwa [← hdeq]
              · intro j hj heqj; exact hprev ⟨j, by omega, heqj⟩
        have hb0 : b ≤ k0 := hb k0 hk0
        obtain ⟨d0, _, hd0eq, hd0min⟩ := hmin (k0 - b).toNat
          ⟨(k0 - b).toNat, Nat.le_refl _, by rw [show b + ((k0 - b).toNat : Int) = k0 by omega]; exact hk0⟩
        right; right
        refine ⟨b + (d0 : Int), ?_, hd0eq, ?_⟩
        · intro x hx heqx
          have hxb : b ≤ x := hb x heqx
          exact hd0min (x - b).toNat (by omega) (by rw [show b + ((x - b).toNat : Int) = x by omega]; exact heqx)
        · intro x hx
          rw [show x = b + (d0 : Int) + 2 + ((x - (b + (d0 : Int) + 2)).toNat : Int) by omega]
          exact hprop (b + (d0 : Int)) hd0eq _
      · -- Unbounded below: `∀ x, X0 x = false`!
        right; left; intro x
        have hex : ∃ k : Int, X0 k = X0 (k + 1) ∧ k < x - 2 := by
          apply Classical.byContradiction; intro hno
          apply hlb; refine ⟨x - 2, fun k hk => ?_⟩
          apply Classical.byContradiction; intro hlt
          exact hno ⟨k, hk, by omega⟩
        obtain ⟨k, hk, hkx⟩ := hex
        rw [show x = k + 2 + ((x - (k + 2)).toNat : Int) by omega]
        exact hprop k hk _
    · -- `E_eq = empty`: `(01)^∞`!
      left; intro k heq; exact hne ⟨k, heq⟩
  · intro h k hk
    rcases h with h01 | h0 | ⟨m, hlt, _, hge⟩
    · exfalso; exact h01 k hk
    · exact ⟨h0 (k + 2), h0 (k + 3)⟩
    · have hkm : m ≤ k := by
        by_cases h1 : k ≤ m - 1
        · exfalso; exact hlt k h1 hk
        · omega
      exact ⟨hge (k + 2) (by omega), hge (k + 3) (by omega)⟩


/-- A row `X0` satisfies `evol X0 2 x = X0 (x - 2)` for all `x` exactly when every pair of equal neighbours `X0 k = X0 (k+1)` is followed by two white cells. -/
theorem two_steps_shift_two_iff_local :
    ∀ X0 : Int → Bool,
        (∀ x : Int, evol X0 2 x = X0 (x - 2)) ↔
        (∀ k : Int, X0 k = X0 (k + 1) → X0 (k + 2) = false ∧ X0 (k + 3) = false) :=
  shift_two_parts.2.1

/-- The rows with `evol X0 2 x = X0 (x - 2)` are exactly three kinds: the two alternating rows, the white row, and rows that alternate up to a site `m`, repeat once at `m, m+1`, and are white from `m+2` on. -/
theorem two_steps_shift_two_classification :
    ∀ X0 : Int → Bool,
        (∀ x : Int, evol X0 2 x = X0 (x - 2)) ↔
        ((∀ k : Int, X0 k ≠ X0 (k + 1)) ∨
         (∀ x : Int, X0 x = false) ∨
         (∃ m : Int, (∀ x : Int, x ≤ m - 1 → X0 x ≠ X0 (x + 1)) ∧
           X0 m = X0 (m + 1) ∧ (∀ x : Int, m + 2 ≤ x → X0 x = false))) :=
  shift_two_parts.2.2
end Rule30EtherExpansion
end Ruliology.CellularAutomata
