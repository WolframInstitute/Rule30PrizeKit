module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# The pair of the first two graded layers of Rule 30 never repeats in a column

Over `F_2`, Rule 30 is `x' = l + c + r + c r`: Rule 150 plus one product (`rule_eq`). Put a
parameter `e` in front of the product. The layers of `x` are the coefficients of the powers of
`e`; this is the graded recurrence of T. Nersissian, *Graded Layers and Pair Sources in Rule 30*
(https://doi.org/10.5281/zenodo.22747649), read modulo two. Modulo `e ^ 2` two layers remain, a
four-color cellular automaton (`layers`):

  `u' = l + c + r` (Rule 150),   `v' = l + c + r + u_c u_r`.

* `column_not_eventually_periodic`: from every finite row whose `u` layer is not white, no column of
  pairs `(u, v)` is eventually periodic.
* `columns_separate`: for two different finite rows of black and white cells, taken as `u` layers
  above a white `v` layer, the columns at any fixed site differ at arbitrarily late times. More
  generally, a column from some time on determines the `u` layer (`same_layer`).
* `second_center_not_eventually_periodic`: from one black cell, the center column of `v` alone is not
  eventually periodic.

The `u` layer alone has neither of the first two properties: from one black cell its center is
constantly black (`center_layer_zero`), and a row and its mirror image have the same center column.

**Method.** Let `U` be the prefix sums of `u`. `restart` is an exact formula for the row
`2 ^ (n + 1)` steps later in terms of the present row. In it the product treats the copies arriving
from the left and from the right differently, so a column from some time on determines `U` (`core`).
An eventually periodic column would make the `u` layers of a row and of a later row equal, but the
left edge moves (`left_edge`).

**What this does not show.** It says nothing about the center column of Rule 30, which is the sum of
all layers at `e = 1`. Compare the coefficient `e` with `e + e ^ 2`. Both give the same two layers
modulo `e ^ 2`, but at `e = 1` the second one is `0`, and the rule is Rule 150, whose center repeats.
Working modulo `d ^ 2` at `e = 1 + d` does not help: there `e + e ^ 2` equals `d`
(`other_coefficient`), so the pair never repeats although its constant term is constantly black
(`barrier`). The theorems here cannot by themselves exclude a periodic center.

**In the kit already.** `Rule30DyadicDefectParity` has the dyadic formula for Rule 150 and Rule 30 as
Rule 150 with a source; `Rule30Realization.center150` has the constant center of Rule 150;
`Rule30GradedRightEdge` studies the integer grades of the same recurrence on the right edge.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30TwoLayers

/-- Rule 30 is Rule 150 plus a product. -/
theorem rule_eq (l c r : Bool) : Rule30Jen.rule l c r = xor (xor l (xor c r)) (c && r) := by
  cases l <;> cases c <;> cases r <;> rfl

def iter {α : Type} (F : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter F n (F x)
theorem iter_add {α : Type} (F : α → α)
    (a b : Nat) (x : α) : iter F (a + b) x = iter F b (iter F a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega]; exact ih (F x)
theorem iter_succ' {α : Type} (F : α → α)
    (n : Nat) (x : α) : iter F (n + 1) x = F (iter F n x) := by
  rw [iter_add F n 1 x]; rfl

abbrev Row := Int → Bool
/-- Rule 150. -/
def T (u : Row) : Row := fun i => xor (u (i - 1)) (xor (u i) (u (i + 1)))
/-- The second layer, with the first layer given by its prefix sums `U`: `u i = U i + U (i - 1)`. -/
def W (U v : Row) : Row := fun i =>
  xor (T v i) ((xor (U i) (U (i - 1))) && (xor (U i) (U (i + 1))))
/-- One step of the pair (prefix sums of the first layer, second layer). -/
def F (s : Row × Row) : Row × Row := (T s.1, W s.1 s.2)

theorem bool3 : ∀ a b c d e : Bool,
    xor (xor ((xor b a) && (xor b c)) (xor ((xor c b) && (xor c d)) ((xor d c) && (xor d e))))
      ((xor (xor b (xor c d)) (xor a (xor b c))) && (xor (xor b (xor c d)) (xor c (xor d e)))) =
    xor (xor b d) ((xor c a) && (xor c e)) := by decide

local instance : Std.Associative (α := Bool) xor := ⟨by decide⟩
local instance : Std.Commutative (α := Bool) xor := ⟨by decide⟩

/-- **The exact row `2H` steps later**, `H = 2 ^ e`: three copies at distance `2H`, plus the sums at
distance `H`, plus one product of sums. The first half is the known dyadic formula for Rule 150
(`Rule30DyadicDefectParity.r150_frobenius_step`); the second half is the step used here. -/
theorem restart : ∀ (e : Nat) (U v : Row) (i : Int),
    (iter F (2 ^ e + 2 ^ e) (U, v)).1 i = xor (U (i - (2 ^ e + 2 ^ e : Nat)))
        (xor (U i) (U (i + (2 ^ e + 2 ^ e : Nat)))) ∧
    (iter F (2 ^ e + 2 ^ e) (U, v)).2 i =
      xor (xor (v (i - (2 ^ e + 2 ^ e : Nat))) (xor (v i) (v (i + (2 ^ e + 2 ^ e : Nat)))))
        (xor (xor (U (i - (2 ^ e : Nat))) (U (i + (2 ^ e : Nat))))
          ((xor (U i) (U (i - (2 ^ e + 2 ^ e : Nat)))) &&
              (xor (U i) (U (i + (2 ^ e + 2 ^ e : Nat)))))) := by
  intro e; induction e with
  | zero =>
    intro U v i
    constructor
    · show xor (xor (U (i - 1 - 1)) (xor (U (i - 1)) (U (i - 1 + 1)))) (xor (xor (U (i - 1))
          (xor (U i) (U (i + 1))))
        (xor (U (i + 1 - 1)) (xor (U (i + 1)) (U (i + 1 + 1))))) = xor (U (i - 2))
            (xor (U i) (U (i + 2)))
      rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega,
          show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
      generalize U (i - 2) = a; generalize U (i - 1) = b; generalize U i = c
      generalize U (i + 1) = d; generalize U (i + 2) = e
      revert a b c d e; decide
    · show xor (xor (W U v (i - 1)) (xor (W U v i) (W U v (i + 1)))) ((xor (T U i) (T U
          (i - 1))) && (xor (T U i) (T U (i + 1)))) =
        xor (xor (v (i - 2)) (xor (v i) (v (i + 2)))) (xor
            (xor (U (i - 1)) (U (i + 1))) ((xor (U i) (U (i - 2))) && (xor (U i) (U (i + 2)))))
      simp only [W, T]
      rw [show i - 1 - 1 = i - 2 by omega, show i - 1 + 1 = i by omega,
          show i + 1 - 1 = i by omega, show i + 1 + 1 = i + 2 by omega]
      generalize U (i - 2) = a; generalize U (i - 1) = b; generalize U i = c
      generalize U (i + 1) = d; generalize U (i + 2) = e
      generalize v (i - 2) = p; generalize v (i - 1) = q; generalize v i = r
      generalize v (i + 1) = s; generalize v (i + 2) = t
      revert a b c d e p q r s t; decide
  | succ e ih =>
    intro U v i
    have h2 : 2 ^ (e + 1) = 2 ^ e + 2 ^ e := by rw [Nat.pow_succ]; omega
    rw [h2]; generalize 2 ^ e = H at *
    rw [iter_add]
    obtain ⟨U1, v1, h1⟩ : ∃ U1 v1, iter F (H + H) (U, v) = (U1, v1) := ⟨_, _, rfl⟩
    have a1 : ∀ i, U1 i = xor (U (i - (H + H : Nat)))
        (xor (U i) (U (i + (H + H : Nat)))) := fun i => by
      have := (ih U v i).1; rw [h1] at this; exact this
    have a2 : ∀ i, v1 i = xor (xor (v (i - (H + H : Nat))) (xor (v i) (v (i + (H + H : Nat)))))
        (xor (xor (U (i - (H : Nat))) (U (i + (H : Nat))))
          ((xor (U i) (U (i - (H + H : Nat)))) &&
              (xor (U i) (U (i + (H + H : Nat)))))) := fun i => by
      have := (ih U v i).2; rw [h1] at this; exact this
    have b := ih U1 v1 i
    rw [h1]
    have n1 : i - ((H + H : Nat) : Int) - ((H + H : Nat) : Int) = i - ((H + H +
        (H + H) : Nat) : Int) := by omega
    have n2 : i - ((H + H : Nat) : Int) + ((H + H : Nat) : Int) = i := by omega
    have n3 : i + ((H + H : Nat) : Int) - ((H + H : Nat) : Int) = i := by omega
    have n4 : i + ((H + H : Nat) : Int) + ((H + H : Nat) : Int) = i + ((H + H +
        (H + H) : Nat) : Int) := by omega
    have n5 : i - ((H + H : Nat) : Int) + (H : Int) = i - (H : Int) := by omega
    have n6 : i + ((H + H : Nat) : Int) - (H : Int) = i + (H : Int) := by omega
    have n7 : i - (H : Int) + ((H + H : Nat) : Int) = i + (H : Int) := by omega
    have n8 : i + (H : Int) - ((H + H : Nat) : Int) = i - (H : Int) := by omega
    have n9 : i - (H : Int) - ((H + H : Nat) : Int) = i - ((H + H : Nat) : Int) -
        (H : Int) := by omega
    have n10 : i + (H : Int) + ((H + H : Nat) : Int) = i + ((H + H : Nat) : Int) +
        (H : Int) := by omega
    refine ⟨b.1.trans ?_, b.2.trans ?_⟩
    · rw [a1, a1 i, a1, n1, n2, n3, n4]
      generalize U (i - ((H + H + (H + H) : Nat) : Int)) = a
      generalize U (i - ((H + H : Nat) : Int)) = b; generalize U i = c
      generalize U (i + ((H + H : Nat) : Int)) = d
      generalize U (i + ((H + H + (H + H) : Nat) : Int)) = e
      revert a b c d e; decide
    · rw [a2, a2 i, a2, a1, a1 (i + H), a1 i, a1 (i - (H + H : Nat)), a1 (i + (H + H : Nat)), n1,
          n2, n3, n4, n5, n6, n7, n8, n9, n10]
      generalize U (i - ((H + H + (H + H) : Nat) : Int)) = a
      generalize U (i - ((H + H : Nat) : Int)) = b; generalize U i = c
      generalize U (i + ((H + H : Nat) : Int)) = d
      generalize U (i + ((H + H + (H + H) : Nat) : Int)) = e
      generalize v (i - ((H + H + (H + H) : Nat) : Int)) = p
      generalize v (i - ((H + H : Nat) : Int)) = q; generalize v i = r
      generalize v (i + ((H + H : Nat) : Int)) = s
      generalize v (i + ((H + H + (H + H) : Nat) : Int)) = t
      generalize U (i - ((H + H : Nat) : Int) - (H : Int)) = f; generalize U (i - (H : Int)) = g
      generalize U (i + (H : Int)) = h
      generalize U (i + ((H + H : Nat) : Int) + (H : Int)) = j
      have key := bool3 a b c d e
      have lin : ∀ p q r s t f g h j x1 x2 x3 x4 y : Bool, xor (xor x1 (xor x2 x3)) x4 = y →
          xor (xor (xor (xor p (xor q r)) (xor (xor f g) x1)) (xor (xor (xor q (xor r s)) (xor
              (xor g h) x2)) (xor (xor r (xor s t)) (xor (xor h j) x3))))
            (xor (xor (xor f (xor g h)) (xor g (xor h j))) x4) = xor (xor p (xor r t)) y := by
        intro p q r s t f g h j x1 x2 x3 x4 y hy; subst hy
        cases p <;> cases q <;> cases r <;> cases s <;> cases t <;> cases f <;> cases g <;>
            cases h <;> cases j <;> (revert x1 x2 x3 x4; decide)
      exact lin _ _ _ _ _ _ _ _ _ _ _ _ _ _ key

/-! ### The edges of a finite row -/
theorem fst_iter : ∀ (t : Nat) (U v : Row), (iter F t (U, v)).1 = iter T t U := by
  intro t; induction t with
  | zero => intro U v; rfl
  | succ t ih => intro U v; exact ih (T U) (W U v)

theorem edge_left : ∀ (t : Nat) (U v : Row) (m : Int), (∀ i, i < m → U i = false) →
    (∀ i, i < m → v i = false) →
    ∀ i, i < m - t → iter T t U i = false ∧ (iter F t (U, v)).2 i = false := by
  intro t; induction t with
  | zero => intro U v m h1 h2 i hi; exact ⟨h1 i (by omega), h2 i (by omega)⟩
  | succ t ih =>
    intro U v m h1 h2 i hi
    refine ih (T U) (W U v) (m - 1) (fun j hj => ?_) (fun j hj => ?_) i (by omega)
    · show xor (U (j - 1)) (xor (U j) (U (j + 1))) = false
      rw [h1 (j - 1) (by omega), h1 j (by omega), h1 (j + 1) (by omega)]; rfl
    · show xor (xor (v (j - 1)) (xor (v j) (v (j + 1)))) ((xor (U j) (U (j - 1))) &&
          (xor (U j) (U (j + 1)))) = false
      rw [h1 (j - 1) (by omega), h1 j (by omega), h1 (j + 1) (by omega), h2 (j - 1) (by omega),
          h2 j (by omega), h2 (j + 1) (by omega)]; rfl

theorem edge_right : ∀ (t : Nat) (U v : Row) (b : Int) (σ : Bool), (∀ i, b ≤ i → U i = σ) →
    (∀ i, b ≤ i → v i = false) →
    ∀ i, b + t ≤ i → iter T t U i = σ ∧ (iter F t (U, v)).2 i = false := by
  intro t; induction t with
  | zero => intro U v b σ h1 h2 i hi; exact ⟨h1 i (by omega), h2 i (by omega)⟩
  | succ t ih =>
    intro U v b σ h1 h2 i hi
    refine ih (T U) (W U v) (b + 1) σ (fun j hj => ?_) (fun j hj => ?_) i (by omega)
    · show xor (U (j - 1)) (xor (U j) (U (j + 1))) = σ
      rw [h1 (j - 1) (by omega), h1 j (by omega), h1 (j + 1) (by omega)]; cases σ <;> rfl
    · show xor (xor (v (j - 1)) (xor (v j) (v (j + 1)))) ((xor (U j) (U (j - 1))) &&
          (xor (U j) (U (j + 1)))) = false
      rw [h1 (j - 1) (by omega), h1 j (by omega), h1 (j + 1) (by omega), h2 (j - 1) (by omega),
          h2 j (by omega), h2 (j + 1) (by omega)]
      cases σ <;> rfl

/-- The right edge of a Rule 150 row moves right by one cell per step. -/
theorem rightmost : ∀ (t : Nat) (E : Row) (r : Int), E r = true → (∀ i, r < i → E i = false) →
    iter T t E (r + t) = true ∧ ∀ i, r + t < i → iter T t E i = false := by
  intro t; induction t with
  | zero => intro E r h1 h2; exact ⟨by simpa [iter] using h1, fun i hi => h2 i (by omega)⟩
  | succ t ih =>
    intro E r h1 h2
    have h := ih (T E) (r + 1) (by
      show xor (E (r + 1 - 1)) (xor (E (r + 1)) (E (r + 1 + 1))) = true
      rw [show r + 1 - 1 = r by omega, h1, h2 (r + 1) (by omega),
          h2 (r + 1 + 1) (by omega)]; rfl) (fun j hj => by
      show xor (E (j - 1)) (xor (E j) (E (j + 1))) = false
      rw [h2 (j - 1) (by omega), h2 j (by omega), h2 (j + 1) (by omega)]; rfl)
    rw [show r + 1 + (t : Int) = r + ((t + 1 : Nat) : Int) by omega] at h
    exact h

theorem T_xor (U U' : Row) : T (fun i => xor (U i) (U' i)) = fun i => xor (T U i) (T U' i) := by
  funext i; show xor (xor _ _) (xor (xor _ _) (xor _ _)) = xor (xor _ (xor _ _)) (xor _
      (xor _ _)); ac_rfl
theorem iter_T_xor : ∀ (t : Nat) (U U' : Row),
    iter T t (fun i => xor (U i) (U' i)) = fun i => xor (iter T t U i) (iter T t U' i) := by
  intro t; induction t with
  | zero => intro U U'; rfl
  | succ t ih => intro U U'; show iter T t (T _) = _; rw [T_xor, ih]; rfl

/-- The second layer of cell `c` at time `s + 2H`, from the row at time `s`, for large `H = 2 ^ e`. -/
theorem center (U v : Row) (m b c : Int) (σ : Bool) (hU : ∀ i, i < m → U i = false)
    (hU' : ∀ i, b ≤ i → U i = σ)
    (hv : ∀ i, i < m → v i = false) (hv' : ∀ i, b ≤ i → v i = false) (e s : Nat)
    (h1 : c - (2 ^ e + 2 ^ e : Nat) < m - s) (h2 : b + s ≤ c + (2 ^ e + 2 ^ e : Nat)) :
    (iter F (s + (2 ^ e + 2 ^ e)) (U, v)).2 c = xor ((iter F s (U, v)).2 c)
      (xor (xor (iter T s U (c - (2 ^ e : Nat))) (iter T s U (c + (2 ^ e : Nat)))) (iter T s U c &&
          !σ)) := by
  have l := edge_left s U v m hU hv _ h1
  have r := edge_right s U v b σ hU' hv' _ h2
  rw [iter_add]
  have h := (restart e (iter F s (U, v)).1 (iter F s (U, v)).2 c).2
  refine h.trans ?_
  rw [l.2, r.2, fst_iter, l.1, r.1]
  generalize (iter F s (U, v)).2 c = a; generalize iter T s U (c - ((2 ^ e : Nat) : Int)) = p
  generalize iter T s U (c + ((2 ^ e : Nat) : Int)) = q; generalize iter T s U c = d
  cases σ <;> (revert a p q d; decide)

theorem exists_last (f : Int → Prop) (b : Int) (hb : ∀ i, b < i → ¬ f i) :
    ∀ (n : Nat) (m : Int), (b - m).toNat ≤ n → f m → ∃ w, m ≤ w ∧ f w ∧ ∀ j, w < j → ¬ f j := by
  intro n; induction n with
  | zero =>
    intro m h1 h2
    exact ⟨m, by omega, h2, fun j hj h3 => hb j (by omega) h3⟩
  | succ n ih =>
    intro m h1 h2
    by_cases h : ∃ j, m < j ∧ f j
    · obtain ⟨j, j1, j2⟩ := h
      obtain ⟨w, w1, w2, w3⟩ := ih j (by omega) j2
      exact ⟨w, by omega, w2, w3⟩
    · exact ⟨m, by omega, h2, fun j hj h3 => h ⟨j, hj, h3⟩⟩

/-- Core statement in terms of prefix sums. -/
theorem core (U v U' v' : Row) (m b c : Int) (σ σ' : Bool) (T0 : Nat)
    (hU : ∀ i, i < m → U i = false) (hUb : ∀ i, b ≤ i → U i = σ) (hv : ∀ i, i < m → v i = false)
        (hvb : ∀ i, b ≤ i → v i = false)
    (hU' : ∀ i, i < m → U' i = false) (hUb' : ∀ i, b ≤ i → U' i = σ')
        (hv' : ∀ i, i < m → v' i = false) (hvb' : ∀ i, b ≤ i → v' i = false)
    (hc1 : ∀ t, T0 ≤ t → xor (iter T t U c) (iter T t U (c - 1)) = xor (iter T t U' c) (iter T t U'
        (c - 1)))
    (hc2 : ∀ t, T0 ≤ t → (iter F t (U, v)).2 c = (iter F t (U', v')).2 c) : ∀ i, U i = U' i := by
  let E : Row := fun i => xor (U i) (U' i)
  have hE : ∀ t i, iter T t E i = xor (iter T t U i) (iter T t U' i) := fun t i => congrFun
      (iter_T_xor t U U') i
  have stp : ∀ t i, iter T (t + 1) E i = xor (iter T t E (i - 1))
      (xor (iter T t E i) (iter T t E (i + 1))) := fun t i => by
    rw [iter_succ']; rfl
  -- sideways: `E` is a mirror about the axis `c - 1/2`
  have side : ∀ j : Nat, ∀ t, T0 ≤ t → iter T t E (c + j) = iter T t E (c - 1 - j) ∧
      iter T t E (c + j + 1) = iter T t E (c - 1 - j - 1) := by
    have base : ∀ t, T0 ≤ t → iter T t E c = iter T t E (c - 1) := fun t ht => by
      rw [hE, hE]; have := hc1 t ht; revert this
      generalize iter T t U c = a; generalize iter T t U (c - 1) = b; generalize iter T t U' c = d
      generalize iter T t U' (c - 1) = e
      revert a b d e; decide
    intro j; induction j with
    | zero =>
      intro t ht
      have b0 := base t ht
      have s1 := stp t c
      have s2 := stp t (c - 1)
      have b1 := base (t + 1) (by omega)
      rw [show c + ((0 : Nat) : Int) = c by omega, show c - 1 - ((0 : Nat) : Int) = c - 1 by omega]
      refine ⟨b0, ?_⟩
      rw [show c - 1 + 1 = c by omega] at s2
      rw [s1, s2, b0] at b1
      revert b1
      generalize iter T t E (c - 1) = x; generalize iter T t E (c + 1) = y
      generalize iter T t E (c - 1 - 1) = z
      revert x y z; decide
    | succ j ih =>
      intro t ht
      have i1 := ih t ht
      have i2 := (ih (t + 1) (by omega)).2
      rw [show c + ((j + 1 : Nat) : Int) = c + j + 1 by omega,
          show c - 1 - ((j + 1 : Nat) : Int) = c - 1 - j - 1 by omega]
      refine ⟨i1.2, ?_⟩
      have s1 := stp t (c + j + 1)
      have s2 := stp t (c - 1 - j - 1)
      rw [show c + (j : Int) + 1 - 1 = c + j by omega] at s1
      rw [show c - 1 - (j : Int) - 1 + 1 = c - 1 - j by omega] at s2
      rw [s1, s2, i1.1, i1.2] at i2
      revert i2
      generalize iter T t E (c - 1 - j) = x; generalize iter T t E (c - 1 - j - 1) = y
      generalize iter T t E (c + j + 1 + 1) = z; generalize iter T t E (c - 1 - j - 1 - 1) = w
      revert x y z w; decide
  -- parity of the two rows agrees
  have hσ : σ = σ' := by
    have h := (side (T0 + (b - c).toNat + (c - m).toNat) T0 (Nat.le_refl _)).1
    rw [hE, hE, (edge_right T0 U v b σ hUb hvb _ (by omega)).1,
        (edge_right T0 U' v' b σ' hUb' hvb' _ (by omega)).1,
      (edge_left T0 U v m hU hv _ (by omega)).1, (edge_left T0 U' v' m hU' hv' _ (by omega)).1] at h
    cases σ <;> cases σ' <;> first | rfl | exact absurd h (by decide)
  subst hσ
  intro i0
  refine Classical.byContradiction fun hne => ?_
  have hE0 : ∀ i, b ≤ i → E i = false := fun i hi => by
      show xor (U i) (U' i) = false; rw [hUb i hi, hUb' i hi]; cases σ <;> rfl
  obtain ⟨r, _, r2, r3⟩ := exists_last (fun i => E i = true) b
    (fun i hi h => by rw [hE0 i (by omega)] at h; cases h) _ i0
    (Nat.le_refl _) (by
      show xor (U i0) (U' i0) = true; revert hne; generalize U i0 = x; generalize U' i0 = y
      revert x y; decide)
  have r3' : ∀ i, r < i → E i = false := fun i hi => by
      have := r3 i hi; revert this; generalize E i = x; revert x; decide
  -- (i) one far restart: `(1+σ) E_c(s) = 0` for all `s ≥ T0`
  have quiet : ∀ s, T0 ≤ s → (iter T s E c && !σ) = false := by
    intro s hs
    obtain ⟨e, he⟩ : ∃ e : Nat, s + (b - c).toNat + (c - m).toNat + 1 ≤ 2 ^ e :=
      ⟨_, Nat.le_of_lt Nat.lt_two_pow_self⟩
    have a := center U v m b c σ hU hUb hv hvb e s (by omega) (by omega)
    have a' := center U' v' m b c σ hU' hUb' hv' hvb' e s (by omega) (by omega)
    have q := hc2 (s + (2 ^ e + 2 ^ e)) (by omega)
    rw [a, a', hc2 s hs, (edge_left s U v m hU hv _ (by omega)).1,
        (edge_left s U' v' m hU' hv' _ (by omega)).1,
      (edge_right s U v b σ hUb hvb _ (by omega)).1,
          (edge_right s U' v' b σ hUb' hvb' _ (by omega)).1] at q
    rw [hE]; revert q
    generalize (iter F s (U', v')).2 c = x; generalize iter T s U c = y
    generalize iter T s U' c = z
    cases σ <;> (revert x y z; decide)
  -- (ii) the restart whose half-distance sums meet the right edge of `E`
  obtain ⟨e, he⟩ : ∃ e : Nat, T0 + (b - c).toNat + (c - m).toNat + (b - r).toNat + (r - c).toNat +
      (c - r).toNat + 1 ≤ 2 ^ e :=
    ⟨_, Nat.le_of_lt Nat.lt_two_pow_self⟩
  have hrb : r < b := Int.not_le.1 fun h => by rw [hE0 r h] at r2; cases r2
  have hrm : m ≤ r := Int.not_lt.1 fun h => by
    have : E r = false := by show xor (U r) (U' r) = false; rw [hU r h, hU' r h]; rfl
    rw [this] at r2; cases r2
  obtain ⟨s, hs⟩ : ∃ s : Nat, (s : Int) = c + (2 ^ e : Nat) - 1 - r := ⟨(c +
      (2 ^ e : Nat) - 1 - r).toNat, by omega⟩
  have hsT : T0 ≤ s := by omega
  have a := center U v m b c σ hU hUb hv hvb e s (by omega) (by omega)
  have a' := center U' v' m b c σ hU' hUb' hv' hvb' e s (by omega) (by omega)
  have q := hc2 (s + (2 ^ e + 2 ^ e)) (by omega)
  have g := rightmost s E r r2 r3'
  have g1 : iter T s E (c + (2 ^ e : Nat)) = false := g.2 _ (by omega)
  obtain ⟨j, hj⟩ : ∃ j : Nat, (j : Int) = (2 ^ e : Nat) - 1 := ⟨2 ^ e - 1, by omega⟩
  have g2 : iter T s E (c - (2 ^ e : Nat)) = true := by
    have h := (side j s hsT).1
    rw [show c + (j : Int) = r + s by omega, show c - 1 - (j : Int) = c - (2 ^ e : Nat) by omega,
        g.1] at h
    exact h.symm
  have g3 := quiet s hsT
  rw [a, a', hc2 s hsT] at q
  rw [hE] at g1 g2 g3
  revert q g1 g2 g3
  generalize (iter F s (U', v')).2 c = x1; generalize iter T s U c = x2
  generalize iter T s U' c = x3
  generalize iter T s U (c - ((2 ^ e : Nat) : Int)) = x4
  generalize iter T s U' (c - ((2 ^ e : Nat) : Int)) = x5
  generalize iter T s U (c + ((2 ^ e : Nat) : Int)) = x6
  generalize iter T s U' (c + ((2 ^ e : Nat) : Int)) = x7
  cases σ <;> (revert x1 x2 x3 x4 x5 x6 x7; decide)

/-! ### The pair of layers -/
/-- **The first two layers**: `u' = l + c + r` and `v' = l + c + r + u_c u_r`. -/
def layers (x : Int → Bool × Bool) (i : Int) : Bool × Bool :=
  (xor (x (i - 1)).1 (xor (x i).1 (x (i + 1)).1),
   xor (xor (x (i - 1)).2 (xor (x i).2 (x (i + 1)).2)) ((x i).1 && (x (i + 1)).1))

theorem proj : ∀ (t : Nat) (x : Int → Bool × Bool) (U : Row),
    (∀ i, (x i).1 = xor (U i) (U (i - 1))) → ∀ i,
    (iter layers t x i).1 = xor (iter T t U i) (iter T t U (i - 1)) ∧ (iter layers t x i).2 =
        (iter F t (U, fun i => (x i).2)).2 i := by
  intro t; induction t with
  | zero => intro x U h i; exact ⟨h i, rfl⟩
  | succ t ih =>
    intro x U h i
    have h1 : ∀ i, (layers x i).1 = xor (T U i) (T U (i - 1)) := fun i => by
      show xor (x (i - 1)).1 (xor (x i).1 (x (i + 1)).1) = xor (xor (U (i - 1))
          (xor (U i) (U (i + 1)))) (xor (U (i - 1 - 1)) (xor (U (i - 1)) (U (i - 1 + 1))))
      rw [h, h i, h (i + 1), show i + 1 - 1 = i by omega, show i - 1 + 1 = i by omega]
      generalize U (i - 1 - 1) = a; generalize U (i - 1) = b; generalize U i = c
      generalize U (i + 1) = d
      revert a b c d; decide
    have h2 : (fun i => (layers x i).2) = W U (fun i => (x i).2) := by
      funext i
      show xor (xor (x (i - 1)).2 (xor (x i).2 (x (i + 1)).2)) ((x i).1 && (x (i + 1)).1) =
        xor (xor (x (i - 1)).2 (xor (x i).2 (x (i + 1)).2)) ((xor (U i) (U (i - 1))) &&
            (xor (U i) (U (i + 1))))
      rw [h i, h (i + 1), show i + 1 - 1 = i by omega]
      generalize U (i - 1) = b; generalize U i = c; generalize U (i + 1) = d
      cases b <;> cases c <;> cases d <;> rfl
    have := ih (layers x) (T U) h1 i
    rw [h2] at this
    exact this

theorem prim (u : Row) (m : Int) (h : ∀ i, i < m → u i = false) :
    ∃ U : Row, (∀ i, i < m → U i = false) ∧ ∀ i, u i = xor (U i) (U (i - 1)) := by
  let g : Nat → Bool := fun n => Nat.rec false (fun n a => xor a (u (m + n))) n
  refine ⟨fun i => g (i - m + 1).toNat, fun i hi => ?_, fun i => ?_⟩
  · show g (i - m + 1).toNat = false
    rw [show (i - m + 1).toNat = 0 by omega]; rfl
  · show u i = xor (g (i - m + 1).toNat) (g (i - 1 - m + 1).toNat)
    by_cases hi : i < m
    · rw [h i hi, show (i - m + 1).toNat = 0 by omega, show (i - 1 - m + 1).toNat = 0 by omega]; rfl
    · obtain ⟨n, hn⟩ : ∃ n : Nat, i = m + n := ⟨(i - m).toNat, by omega⟩
      rw [show (i - m + 1).toNat = n + 1 by omega, show (i - 1 - m + 1).toNat = n by omega, hn]
      show u (m + n) = xor (xor (g n) (u (m + n))) (g n)
      generalize g n = a; generalize u (m + n) = b; revert a b; decide

/-- All cells outside some interval are white in both layers. -/
def FiniteRow (x : Int → Bool × Bool) : Prop := ∃ m b : Int, ∀ i, (i < m ∨ b < i) →
    x i = (false, false)

/-- **A column determines the first layer.** Two finite rows with the same column from some time on
have the same first layer. -/
theorem same_layer (x x' : Int → Bool × Bool) (hx : FiniteRow x)
    (hx' : FiniteRow x') (c : Int) (T0 : Nat)
    (h : ∀ t, T0 ≤ t → iter layers t x c = iter layers t x' c) : ∀ i, (x i).1 = (x' i).1 := by
  obtain ⟨m, b, h1⟩ := hx; obtain ⟨m', b', h1'⟩ := hx'
  obtain ⟨U, u1, u2⟩ := prim (fun i => (x i).1) (min m m') (fun i hi => by
      show (x i).1 = false; rw [h1 i (by omega)])
  obtain ⟨U', u1', u2'⟩ := prim (fun i => (x' i).1) (min m m') (fun i hi => by
      show (x' i).1 = false; rw [h1' i (by omega)])
  have const : ∀ (V : Row) (y : Int → Bool × Bool) (B : Int),
      (∀ i, (y i).1 = xor (V i) (V (i - 1))) → (∀ i, B < i → y i = (false, false)) →
      ∀ n : Nat, V (B + n) = V B := by
    intro V y B e1 e2 n; induction n with
    | zero => simp
    | succ n ih =>
      have a := e1 (B + (n + 1 : Nat))
      rw [e2 _ (by omega), show B + ((n + 1 : Nat) : Int) - 1 = B + n by omega, ih] at a
      revert a; generalize V (B + ((n + 1 : Nat) : Int)) = p; generalize V B = q; revert p q; decide
  have k := core U (fun i => (x i).2) U' (fun i => (x' i).2) (min m m') (max b b' + 1) c (U
      (max b b')) (U' (max b b')) T0 u1
    (fun i hi => by
      have := const U x (max b b') u2 (fun j hj => h1 j (by omega)) (i - max b b').toNat
      rwa [show max b b' + ((i - max b b').toNat : Int) = i by omega] at this)
    (fun i hi => by show (x i).2 = false; rw [h1 i (by omega)])
    (fun i hi => by show (x i).2 = false; rw [h1 i (by omega)]) u1'
    (fun i hi => by
      have := const U' x' (max b b') u2' (fun j hj => h1' j (by omega)) (i - max b b').toNat
      rwa [show max b b' + ((i - max b b').toNat : Int) = i by omega] at this)
    (fun i hi => by show (x' i).2 = false; rw [h1' i (by omega)])
    (fun i hi => by show (x' i).2 = false; rw [h1' i (by omega)])
    (fun t ht => by rw [← (proj t x U u2 c).1, ← (proj t x' U' u2' c).1, h t ht])
    (fun t ht => by rw [← (proj t x U u2 c).2, ← (proj t x' U' u2' c).2, h t ht])
  intro i
  have a1 := u2 i; have a2 := u2' i
  show (x i).1 = (x' i).1
  rw [show (x i).1 = _ from a1, show (x' i).1 = _ from a2, k, k]

/-- The left edge of the first layer moves left by one cell per step. -/
theorem left_edge : ∀ (t : Nat) (x : Int → Bool × Bool) (m : Int), (x m).1 = true →
    (∀ i, i < m → (x i).1 = false) →
    (iter layers t x (m - t)).1 = true ∧ ∀ i, i < m - t → (iter layers t x i).1 = false := by
  intro t; induction t with
  | zero => intro x m h1 h2; exact ⟨by simpa [iter] using h1, fun i hi => h2 i (by omega)⟩
  | succ t ih =>
    intro x m h1 h2
    have h := ih (layers x) (m - 1) (by
      show xor (x (m - 1 - 1)).1 (xor (x (m - 1)).1 (x (m - 1 + 1)).1) = true
      rw [show m - 1 + 1 = m by omega, h1, h2 (m - 1) (by omega),
          h2 (m - 1 - 1) (by omega)]; rfl) (fun j hj => by
      show xor (x (j - 1)).1 (xor (x j).1 (x (j + 1)).1) = false
      rw [h2 (j - 1) (by omega), h2 j (by omega), h2 (j + 1) (by omega)]; rfl)
    rw [show m - 1 - (t : Int) = m - ((t + 1 : Nat) : Int) by omega] at h
    exact h

theorem FiniteRow.iter : ∀ (t : Nat) (x : Int → Bool × Bool), FiniteRow x →
    FiniteRow (Rule30TwoLayers.iter layers t x) := by
  intro t; induction t with
  | zero => intro x h; exact h
  | succ t ih =>
    intro x ⟨m, b, h⟩
    refine ih (layers x) ⟨m - 1, b + 1, fun i hi => ?_⟩
    show (xor (x (i - 1)).1 (xor (x i).1 (x (i + 1)).1),
        xor (xor (x (i - 1)).2 (xor (x i).2 (x (i + 1)).2)) ((x i).1 && (x (i + 1)).1)) = _
    rw [h (i - 1) (by omega), h i (by omega), h (i + 1) (by omega)]; rfl

/-! ### The statements -/

/-- **No column of the first two layers is eventually periodic**, from any finite row whose first
layer is not white. -/
theorem column_not_eventually_periodic (x : Int → Bool × Bool) (hx : FiniteRow x)
    (hu : ∃ i, (x i).1 = true) (c : Int) :
    ¬ ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → iter layers (t + P) x c = iter layers t x c := by
  rintro ⟨T0, P, hP, h⟩
  have e := same_layer (iter layers P x) x
      (hx.iter P) hx c T0 (fun t ht => by rw [← iter_add, Nat.add_comm P t]; exact h t ht)
  obtain ⟨i, hi⟩ := hu
  obtain ⟨m0, b0, hb⟩ := hx
  obtain ⟨w, _, w2, w3⟩ := exists_last (fun i => (x (-i)).1 = true) (-m0)
    (fun i hi h => by rw [hb (-i) (by omega)] at h; cases h) _ (-i)
    (Nat.le_refl _) (by show (x (- -i)).1 = true; rw [Int.neg_neg]; exact hi)
  have l := left_edge P x (-w) w2 (fun j hj => by
    have := w3 (-j) (by omega); rw [Int.neg_neg] at this; revert this; generalize
        (x j).1 = a; revert a; decide)
  have l1 := l.1
  rw [e] at l1
  exact w3 (w + P) (by omega) (by
    show (x (-(w + P))).1 = true
    rw [show -(w + (P : Int)) = -w - P by omega]; exact l1)

/-- **Different finite rows have different columns, at arbitrarily late times.** -/
theorem columns_separate (a b : Row) (ha : ∃ m n : Int, ∀ i, (i < m ∨ n < i) → a i = false)
    (hb : ∃ m n : Int, ∀ i, (i < m ∨ n < i) → b i = false) (hab : a ≠ b) (c : Int) (T : Nat) :
    ∃ t, T ≤ t ∧ iter layers t (fun i => (a i, false)) c ≠
      iter layers t (fun i => (b i, false)) c := by
  refine Classical.byContradiction fun hn => hab ?_
  obtain ⟨m, n, h⟩ := ha; obtain ⟨m', n', h'⟩ := hb
  funext i
  exact same_layer _ _ ⟨m, n, fun i hi => by rw [h i hi]⟩ ⟨m', n', fun i hi => by rw [h' i hi]⟩ c T
    (fun t ht => Classical.byContradiction fun h => hn ⟨t, ht, h⟩) i

/-! ### The barrier -/

/-- Multiplication of `p + q d` with `d ^ 2 = 0`. -/
def dmul (p q : Bool × Bool) : Bool × Bool := (p.1 && q.1, xor (p.1 && q.2) (p.2 && q.1))
/-- Addition of `p + q d`. -/
def dadd (p q : Bool × Bool) : Bool × Bool := (xor p.1 q.1, xor p.2 q.2)

/-- The rule `x' = l + c + r + e c r` with a coefficient `e = p + q d`. -/
def withCoefficient (e : Bool × Bool) (x : Int → Bool × Bool) (i : Int) : Bool × Bool :=
  dadd (dadd (x (i - 1)) (dadd (x i) (x (i + 1)))) (dmul e (dmul (x i) (x (i + 1))))

/-- `e + e ^ 2` at `e = 1 + d` is `d`. -/
theorem other_coefficient : dadd (true, true) (dmul (true, true) (true, true)) =
    (false, true) := rfl

/-- The two layers are the rule with coefficient `d`. -/
theorem layers_eq_withCoefficient : layers = withCoefficient (false, true) := by
  funext x i
  simp only [layers, withCoefficient, dadd, dmul]
  simp

theorem layer_zero : ∀ (t : Nat) (x : Int → Bool × Bool) (i : Int),
    (iter layers t x i).1 = iter T t (fun j => (x j).1) i := by
  intro t; induction t with
  | zero => intro x i; rfl
  | succ t ih => intro x i; exact ih (layers x) i

theorem symmetric_step {u : Row} (h : ∀ j, u (-j) = u j) : ∀ j, T u (-j) = T u j := by
  intro j
  show xor (u (-j - 1)) (xor (u (-j)) (u (-j + 1))) = xor (u (j - 1)) (xor (u j) (u (j + 1)))
  rw [show -j - 1 = -(j + 1) by omega, show -j + 1 = -(j - 1) by omega, h (j + 1), h j, h (j - 1)]
  generalize u (j - 1) = a; generalize u j = b; generalize u (j + 1) = c
  revert a b c; decide

theorem symmetric_center : ∀ (t : Nat) (u : Row), (∀ j, u (-j) = u j) → iter T t u 0 = u 0 := by
  intro t; induction t with
  | zero => intro u _; rfl
  | succ t ih =>
    intro u h
    show iter T t (T u) 0 = u 0
    rw [ih (T u) (symmetric_step h)]
    show xor (u (0 - 1)) (xor (u 0) (u (0 + 1))) = u 0
    rw [show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega, h 1]
    generalize u 0 = a; generalize u 1 = b; revert a b; decide

/-- One black cell, with a white second layer. -/
def seed (i : Int) : Bool × Bool := (decide (i = 0), false)

/-- The first layer of the single cell has a constantly black center (compare
`Rule30Realization.center150`). -/
theorem center_layer_zero (t : Nat) : (iter layers t seed 0).1 = true := by
  rw [layer_zero, symmetric_center t _ (fun j => ?_)]
  · rfl
  · show decide (-j = 0) = decide (j = 0)
    exact decide_eq_decide.2 (by omega)

/-- **The second layer alone, from one black cell, has a center column that is not eventually
periodic.** -/
theorem second_center_not_eventually_periodic :
    ¬ ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t →
      (iter layers (t + P) seed 0).2 = (iter layers t seed 0).2 := by
  rintro ⟨T, P, hP, h⟩
  refine column_not_eventually_periodic seed ⟨0, 0, fun i hi => ?_⟩ ⟨0, rfl⟩ 0
    ⟨T, P, hP, fun t ht => ?_⟩
  · show (decide (i = 0), false) = _
    rw [decide_eq_false (by omega)]
  · exact Prod.ext ((center_layer_zero _).trans (center_layer_zero _).symm) (h t ht)

/-- **Barrier.** With the coefficient `e + e ^ 2` at `e = 1 + d`, the constant term of the center
is constantly black, yet the center modulo `d ^ 2` is not eventually periodic. -/
theorem barrier : let F := withCoefficient (dadd (true, true) (dmul (true, true) (true, true)))
    (∀ t, (iter F t seed 0).1 = true) ∧
    ¬ ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → iter F (t + P) seed 0 = iter F t seed 0 := by
  show (∀ t, (iter (withCoefficient (false, true)) t seed 0).1 = true) ∧
    ¬ ∃ T P : Nat, 0 < P ∧ ∀ t, T ≤ t → iter (withCoefficient (false, true)) (t + P) seed 0 =
      iter (withCoefficient (false, true)) t seed 0
  rw [← layers_eq_withCoefficient]
  refine ⟨center_layer_zero, column_not_eventually_periodic seed ⟨0, 0, fun i hi => ?_⟩ ⟨0, rfl⟩ 0⟩
  show (decide (i = 0), false) = (false, false)
  rw [decide_eq_false (by omega)]

end Rule30TwoLayers
end Ruliology.CellularAutomata
