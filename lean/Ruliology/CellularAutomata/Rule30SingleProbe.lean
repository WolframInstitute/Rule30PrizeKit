module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# One center experiment identifies every bounded singleton right half up to a chosen age

For a horizon A, keep the initial singleton unchanged on and east of -A. Choose one
finite western continuation. It preserves the whole region p >= t - A, including
the original center through A. At every age a <= A, keep its actual strict west
fixed and replace sites 0 to a arbitrarily, keeping the exterior to the east white.
One and the same center record through absolute date 2H detects every nontrivial
replacement, for every a. We can take any H >= A that is a period of R A.

The experiment uses a white interval with a black right endpoint at date H.
We characterize exactly when this intermediate row can be prepared and prove
uniqueness on the finite region of the initial row that matters.

The earlier response-width theorem excludes shorter representatives when *all*
drivers agree. Here one experiment suffices and includes equal-width rivals.
The unchanged singleton is observed through A only. There is no assertion that
its subsequent unmodified center identifies any such half or is aperiodic.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SingleProbe

open Rule30Jen Rule30Realization Rule30Diagonals Rule30RightPeriods Rule30RecordCharge

abbrev Row := Int → Bool

/-- The only editable initial sites are -2H through -A-1. -/
def Preserves (A H : Nat) (x : Row) : Prop :=
  (∀ p : Int, -(A : Int) ≤ p → x p = cell 0 p) ∧
  ∀ p : Int, p < -2 * (H : Int) → x p = false

/-- On [-H,∞) the prepared row at time H is a single black cell at H. -/
def Prepared (H : Nat) (x : Row) : Prop :=
  ∀ p : Int, -(H : Int) ≤ p → evol x H p = decide (p = (H : Int))

/-- The observation starts at age a. All competitors use the same strict west.
Every one of the a+1 cells from the center through the tip is free. -/
def Identifies (x : Row) (a N : Nat) : Prop :=
  ∀ y : Row, (∀ p : Int, p < 0 → y p = evol x a p) →
    (∀ p : Int, (a : Int) < p → y p = false) →
    (∀ u : Nat, u ≤ N → evol y u 0 = evol x (a + u) 0) → y = evol x a

private theorem step_left (a b c d : Bool) :
    rule a c d = rule b c d ↔ a = b := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- A rightmost discrepancy moves at speed one. Keep the equality case too. -/
private theorem edge {x y : Row} {p : Int} (h : ∀ q, p < q → x q = y q) (t : Nat) :
    (∀ q : Int, p + (t : Int) < q → evol x t q = evol y t q) ∧
    (evol x t (p + t) = evol y t (p + t) ↔ x p = y p) := by
  induction t with
  | zero =>
    simp only [evol, Int.ofNat_zero, Int.add_zero]
    exact ⟨h, trivial⟩
  | succ t ih =>
    constructor
    · intro q hq
      rw [evol, evol, ih.1 (q-1) (by omega), ih.1 q (by omega), ih.1 (q+1) (by omega)]
    · rw [evol, evol, ih.1 (p + ((t+1 : Nat) : Int)) (by omega),
          ih.1 (p + ((t+1 : Nat) : Int) + 1) (by omega), step_left,
          show p + ((t+1 : Nat) : Int) - 1 = p + t by omega, ih.2]

private theorem right_eq {x y : Row} (t : Nat) (L U : Int)
    (h : ∀ q, U < q → x q = y q)
    (he : ∀ q, L + (t : Int) ≤ q → evol x t q = evol y t q) :
    ∀ q, L ≤ q → x q = y q := by
  have aux : ∀ n : Nat, ∀ q : Int, L ≤ q → U - n < q → x q = y q := by
    intro n
    induction n with
    | zero => intro q _ hq; exact h q (by omega)
    | succ n ih =>
      intro q hq hdist
      exact (edge (p := q) (fun i hi => ih i (by omega) (by omega)) t).2.mp
        (he (q + t) (by omega))
  intro q hq
  exact aux (U-q+1).toNat q hq (by omega)

private theorem follow {x : Row} {A H : Nat} (hp : Preserves A H x) (t : Nat) (p : Int)
    (h : (t : Int) - A ≤ p) : evol x t p = cell t p := by
  induction t generalizing p with
  | zero => exact hp.1 p (by omega)
  | succ t ih =>
    rw [evol, cell, ih (p-1) (by omega), ih p (by omega), ih (p+1) (by omega)]

private theorem return_iff (A H : Nat) :
    Per A H ↔ ∀ i, i ≤ A → R i H = R i 0 := by
  constructor
  · intro h i hi
    simpa using (per_mono_le hi h) 0
  · induction A with
    | zero => exact fun _ => per_zero H
    | succ a ih =>
      intro h
      apply (per_succ_iff (ih (fun i hi => h i (by omega)))).mpr
      exact (h (a+1) (by omega)).trans (R_init (by omega))

private theorem one_more {x : Row} (t : Nat) (p : Int) (b : Bool) :
    ∃ y : Row, (∀ q, q ≠ p → y q = x q) ∧ evol y t (p + t) = b := by
  by_cases h : evol x t (p+t) = b
  · exact ⟨x, fun _ _ => rfl, h⟩
  let y : Row := fun i => if i = p then !x i else x i
  have ha : ∀ q, q ≠ p → y q = x q := fun _ hq => ite_eq_right hq
  refine ⟨y,ha,?_⟩
  have he : evol y t (p+t) ≠ evol x t (p+t) := by
    rw [Ne, (edge (p := p) (fun q hq => ha q (by omega)) t).2]
    simp [y]
  revert he h
  cases evol y t (p+t) <;> cases evol x t (p+t) <;> cases b <;> decide


/-- Starting at the tip and working west, solve for one fresh bit at each step. -/
private theorem prepare {A H : Nat} (h : Per A H) (n : Nat) :
    ∃ x : Row, (∀ p : Int, -(A : Int) ≤ p → x p = cell 0 p) ∧
      (∀ p : Int, p < -(A : Int) - n → x p = false) ∧
      ∀ p : Int, (H : Int) - A - n ≤ p → evol x H p = decide (p = (H : Int)) := by
  induction n with
  | zero =>
    refine ⟨cell 0, fun _ _ => rfl, ?_, ?_⟩
    · intro p hp
      simp [cell, show p ≠ 0 by omega]
    intro p hp
    have hseed : Preserves A H (cell 0) := by
      refine ⟨fun _ _ => rfl, ?_⟩
      intro q hq
      simp [cell, show q ≠ 0 by omega]
    rw [follow hseed H p (by omega)]
    by_cases hb : (H : Int) < p
    · rw [cell_eq_false_of_gt H p hb]
      simp [show p ≠ (H : Int) by omega]
    let i := ((H : Int) - p).toNat
    have hi : i ≤ A := by unfold i; omega
    have hr := (return_iff A H).mp h i hi
    unfold R at hr
    rw [show (H : Int) - (i : Int) = p by unfold i; omega] at hr
    rw [hr, cell]
    exact decide_eq_decide.mpr (by unfold i; omega)
  | succ n ih =>
    obtain ⟨x, hx, hw, he⟩ := ih
    let p := -(A : Int) - n - 1
    obtain ⟨y, ha, hb⟩ := one_more (x := x) H p (decide (p + H = (H : Int)))
    have hp : p = -(A : Int) - n - 1 := rfl
    refine ⟨y, fun q hq => (ha q (by omega)).trans (hx q hq),
      fun q hq => (ha q (by omega)).trans (hw q (by omega)), ?_⟩
    intro q hq
    by_cases hq' : q = p + H
    · exact hq' ▸ hb
    exact ((edge (p := p) (fun i hi => ha i (by omega)) H).1 q (by omega)).trans
      (he q (by omega))

/-- Exact preparation criterion. The equivalence is for the specified intermediate
row, not for every possible way of identifying the right half. -/
theorem preparation_iff {A H : Nat} (ha : A ≤ H) :
    (∃ x : Row, (Preserves A H x ∧ Prepared H x) ∧
      ∀ y : Row, Preserves A H y ∧ Prepared H y → y = x) ↔ Per A H := by
  constructor
  · rintro ⟨x, ⟨hx,hp⟩, _⟩
    apply (return_iff A H).mpr
    intro i hi
    unfold R
    rw [← follow hx H ((H : Int) - i) (by omega), hp _ (by omega), cell]
    exact decide_eq_decide.mpr (by omega)
  intro h
  obtain ⟨x,hs,hw,he⟩ := prepare h (2*H-A)
  have hx : Preserves A H x := ⟨hs,fun p hp => hw p (by omega)⟩
  have hp : Prepared H x := fun p hq => he p (by omega)
  refine ⟨x, ⟨hx,hp⟩, ?_⟩
  rintro y ⟨hy,hz⟩
  funext p
  by_cases hq : -2 * (H : Int) ≤ p
  · exact right_eq H (-2 * H) 0
      (fun q hq => (hy.1 q (by omega)).trans (hx.1 q (by omega)).symm)
      (fun q hq => (hz q (by omega)).trans (hp q (by omega)).symm) p hq
  exact (hy.2 p (by omega)).trans (hx.2 p (by omega)).symm

private theorem add_time (x : Row) (a u : Nat) (p : Int) :
    evol (evol x a) u p = evol x (a+u) p := by
  induction u generalizing p with
  | zero => rfl
  | succ u ih =>
    rw [Nat.add_succ, evol, ih, ih, ih]
    rfl

/-- There is a triangle of white cells above the prepared interval. -/
private theorem pulse {x : Row} {H : Nat} (hp : Prepared H x)
    (u : Nat) (p : Int) (h : (u : Int) - H ≤ p) :
    evol x (H+u) p = cell u (p - H) := by
  induction u generalizing p with
  | zero =>
    rw [Nat.add_zero, hp p (by omega), cell]
    exact decide_eq_decide.mpr (by omega)
  | succ u ih =>
    rw [Nat.add_succ, evol, cell, ih (p-1) (by omega), ih p (by omega),
      ih (p+1) (by omega), show p - 1 - H = p - H - 1 by omega,
      show p + 1 - H = p - H + 1 by omega]


private theorem west {x y : Row} (hw : ∀ p : Int, p < 0 → y p = x p)
    {N : Nat} (hc : ∀ u : Nat, u ≤ N → evol y u 0 = evol x u 0)
    (u : Nat) (hu : u ≤ N) (p : Int) (hp : p ≤ 0) :
    evol y u p = evol x u p := by
  induction u generalizing p with
  | zero =>
    by_cases h : p = 0
    · subst p; exact hc 0 hu
    exact hw p (by omega)
  | succ u ih =>
    by_cases h : p = 0
    · subst p; exact hc _ hu
    rw [evol, evol, ih (by omega) (p-1) (by omega), ih (by omega) p hp,
      ih (by omega) (p+1) (by omega)]

private theorem transmit {a b c : Bool}
    (h : rule a false b = rule a false c) : b = c := by
  revert h
  cases a <;> cases b <;> cases c <;> decide

/-- A common western side and a white triangle let the center record
recover the base of the triangle including its right endpoint. -/
private theorem read_triangle {z y : Row} {s H : Nat}
    (hw : ∀ p : Int, p < 0 → y p = z p)
    (hc : ∀ u : Nat, u ≤ s+H → evol y u 0 = evol z u 0)
    (hwht : ∀ (u i : Nat), u+i < H → evol z (s+u) i = false)
    (i u : Nat) (hi : u+i ≤ H) :
    evol y (s+u) i = evol z (s+u) i := by
  suffices h : ∀ n : Nat, ∀ u : Nat, ∀ p : Int, p ≤ n → (u : Int)+p ≤ H → u ≤ H →
      evol y (s+u) p = evol z (s+u) p by
    exact h i u i (by omega) (by omega) (by omega)
  intro n
  induction n with
  | zero =>
    intro v p hp _ hv
    exact west hw hc (s+v) (by omega) p (by omega)
  | succ n ih =>
    intro v p hp ht hv
    by_cases h : p ≤ (n : Int)
    · exact ih v p h ht hv
    have hpn : p = (n : Int)+1 := by omega
    rw [hpn]
    have e := ih (v+1) n (by omega) (by omega) (by omega)
    rw [Nat.add_succ, evol, evol, ih v ((n : Int)-1) (by omega) (by omega) hv,
        ih v n (by omega) (by omega) hv, hwht v n (by omega)] at e
    exact transmit e

private theorem right_white {x : Row} {b : Nat} (hw : ∀ p : Int, (b : Int) < p → x p = false)
    (u : Nat) (p : Int) (hp : (b : Int)+u < p) : evol x u p = false := by
  induction u generalizing p with
  | zero => exact hw _ (by omega)
  | succ u ih =>
    rw [evol, ih (p-1) (by omega), ih p (by omega), ih (p+1) (by omega)]
    rfl


/-- One test distinguishes the whole bounded right half, including equally
wide competitors. There is no requirement on the pattern of the rival bits. -/
theorem prepared_identifies {A H a : Nat} {x : Row}
    (hs : Preserves A H x) (hp : Prepared H x) (ha : a ≤ H) :
    Identifies x a (2*H-a) := by
  intro y hw hr hc
  let s := H-a
  have hs' : a+s = H := by unfold s; omega
  have hrx : ∀ p : Int, (a : Int) < p → evol x a p = false := by
    intro p h
    rw [follow hs a p (by omega), cell_eq_false_of_gt a p h]
  have hcent : ∀ u, u ≤ s+H → evol y u 0 = evol (evol x a) u 0 := by
    intro u hu
    rw [add_time, hc u (by omega)]
  have clean : ∀ (u i : Nat), u+i < H → evol (evol x a) (s+u) i = false := by
    intro u i hi
    rw [add_time, ← Nat.add_assoc, hs', pulse hp u i (by omega),
        cell_eq_false_of_lt u _ (by omega)]
  funext p
  by_cases h : p < 0
  · exact hw p h
  apply right_eq s 0 a (fun q hq => (hr q hq).trans (hrx q hq).symm) _ p (by omega)
  intro q hq
  by_cases ht : (H : Int) < q
  · exact (right_white hr s q (by omega)).trans (right_white hrx s q (by omega)).symm
  have e := read_triangle hw hcent clean q.toNat 0 (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0 ≤ q), Nat.add_zero] at e
  exact e

/-- A single finite preparation works at all ages a through A.
The center is white from H through 2H-1, then black at 2H. -/
theorem one_probe {A H : Nat} (ha : A ≤ H) (hp : Per A H) :
    ∃ x : Row, Preserves A H x ∧ Prepared H x ∧
      (∀ t : Nat, ∀ p : Int, (t : Int) - A ≤ p → evol x t p = cell t p) ∧
      (∀ u, u < H → evol x (H+u) 0 = false) ∧ evol x (2*H) 0 = true ∧
      ∀ a, a ≤ A → Identifies x a (2*H-a) := by
  obtain ⟨x, ⟨hs,h⟩, _⟩ := (preparation_iff ha).mpr hp
  refine ⟨x,hs,h,follow hs,?_,?_,fun a hl => prepared_identifies hs h (by omega)⟩
  · intro u hu
    rw [pulse h u 0 (by omega), cell_eq_false_of_lt u _ (by omega)]
  · rw [show 2*H = H+H by omega, pulse h H 0 (by omega), Int.zero_sub, cell_left_edge]

/-- An unconditional deadline from the singleton diagonal clock bound. -/
theorem probe_deadline (A : Nat) :
    ∃ H : Nat, A ≤ H ∧ H ≤ 2 * 2 ^ B A ∧
      ∃ x : Row, Preserves A H x ∧
        (∀ t : Nat, ∀ p : Int, (t : Int) - A ≤ p → evol x t p = cell t p) ∧
        ∀ a, a ≤ A → Identifies x a (2*H-a) := by
  have hp := per_upper_half A
  have ha : A ≤ 2 * 2 ^ B A := by
    apply Classical.byContradiction
    intro hn
    apply not_per_small (j := A) (k := B A) (by omega) _ hp
    rw [Nat.pow_succ]
    omega
  obtain ⟨x,hs,_,hf,_,_,hi⟩ := one_probe ha (hp.mul 2)
  exact ⟨_,ha,Nat.le_refl _,x,hs,hf,hi⟩

end Ruliology.CellularAutomata.Rule30SingleProbe
