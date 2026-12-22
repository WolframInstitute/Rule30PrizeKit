module

public import Ruliology.CellularAutomata.Rule30OverlappingFactors

/-!
# When can a local observation lose all its overlap bits?

For a nonconstant exact observation, `Rule30OverlappingFactors.fiber_bound`
allows at most `2^r` rows per report, where the window has width `s+r`
and stride `s > 0`.

* `sharp`: for any positive overlap and stride a single table attains the
  bound and works for all times and displacements. Its only nontrivial
  fiber consists of the rows with spatial period dividing `r`.
* `maximal_constant`: at stride one, attaining the bound forces a constant
  report. In particular a row with a leftmost black cell cannot attain it.
* `binary_strict`: with just two output symbols at stride one the bound
  is always strict for positive overlap.

The construction works for any shift-commuting dynamics. The restrictions
use Rule 30. The decisive test changes the rightmost input to a window.
A black neighbor blocks the earliest arrival, whereas white transmits it.
This tests the observation table itself, not a proposed rule on its image.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SharpFibers

open Rule30OverlappingFactors
open Rule30Realization (evol)

set_option autoImplicit false

variable {β : Type} {r s t : Nat} {d : Int} {P : List Bool → β} {x y : Row}

private theorem agree {a b : Int} {n : Nat} :
    strip x a n = strip y b n ↔ ∀ j : Int, 0 ≤ j → j < n → x (a+j) = y (b+j) := by
  induction n generalizing a b with
  | zero => simp [strip]
            omega
  | succ n ih =>
    rw [strip, strip, List.cons.injEq, ih]
    constructor
    · rintro ⟨h, w⟩ j lo hi
      by_cases e : j = 0
      · simpa [e] using h
      simpa only [show a+1+(j-1) = a+j by omega, show b+1+(j-1) = b+j by omega]
        using w (j-1) (by omega) (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega) (by omega), ?_⟩
      intro j lo hi
      simpa only [Int.add_assoc] using h (1+j) (by omega) (by omega)

private theorem splitAtN (x : Row) (a : Int) (u v : Nat) :
    strip x a (u+v) = strip x a u ++ strip x (a+u) v := by
  induction u generalizing a with
  | zero => simp [strip]
  | succ u ih =>
    rw [Nat.succ_add, strip, ih, strip, List.cons_append,
      show a+1+u = a+↑(u+1 : Nat) by omega]

private theorem last (x : Row) (a : Int) (n : Nat) :
    strip x a (n+1) = strip x a n ++ [x (a+n)] := by
  rw [splitAtN]; rfl

/-- One symbol for an equal pair of length-s strips at distance r.
Otherwise report the entire word. -/
def mask (s r : Nat) (u : List Bool) : Option (List Bool) :=
  if u.take s = u.drop r then none else some u

def Period (r : Nat) (x : Row) := ∀ i : Int, x (i+r) = x i

private theorem dark (x : Row) (a : Int) :
    mask s r (strip x a (s+r)) = none ↔ strip x a s = strip x (a+r) s := by
  have h : (strip x a (s+r)).drop r = strip x (a+r) s := by
    rw [Nat.add_comm, splitAtN, List.drop_left' (length_strip ..)]
  unfold mask
  rw [h, splitAtN, List.take_left' (length_strip ..)]
  simp

private theorem grid (hs : 0 < s) (i : Int) :
    ∃ k : Int, k*s ≤ i ∧ i < k*s+s := by
  refine ⟨i/s, Int.ediv_mul_le _ (by omega), ?_⟩
  have h := Int.emod_add_mul_ediv i (s : Int)
  rw [Int.mul_comm] at h
  have := Int.emod_lt_of_pos i (show (0:Int) < s by omega)
  omega

private theorem blank (hs : 0 < s) (x : Row) :
    (∀ k : Int, mask s r (strip x (k*s) (s+r)) = none) ↔ Period r x := by
  constructor
  · intro h i
    obtain ⟨k, lo, hi⟩ := grid hs i
    have z := agree.mp ((dark _ _).mp (h k)) (i-k*s) (by omega) (by omega)
    rwa [show k*↑s+(i-k*↑s) = i by omega, show k*↑s+↑r+(i-k*↑s) = i+r by omega,
      eq_comm] at z
  · intro h k
    apply (dark _ _).mpr
    apply agree.mpr
    intro j _ _
    rw [show k*↑s+↑r+j = k*↑s+j+r by omega, h]

private theorem mask_diff (h : Same s (s+r) (mask s r) x y) (hs : 0 < s)
    (i : Int) : x i ≠ y i ↔ x (i+r) ≠ y (i+r) := by
  obtain ⟨k, lo, hi⟩ := grid hs i
  have e := h k
  by_cases m : mask s r (strip x (k*s) (s+r)) = none
  · have bit (z : Row) (v : mask s r (strip z (k*s) (s+r)) = none) :
        z i = z (i+r) := by
      have g := agree.mp ((dark _ _).mp v) (i-k*s) (by omega) (by omega)
      rwa [show k*↑s+(i-k*↑s) = i by omega, show k*↑s+↑r+(i-k*↑s) = i+r by omega] at g
    rw [bit x m, bit y (e.symm.trans m)]
  · have g : strip x (k*s) (s+r) = strip y (k*s) (s+r) := by
      unfold mask at e m
      split at e <;> split at e <;> simp_all
    have f (j : Int) (l : k*s ≤ j) (u : j < k*s+↑(s+r : Nat)) : x j = y j := by
      have z := agree.mp g (j-k*s) (by omega) (by omega)
      rwa [show k*↑s+(j-k*↑s) = j by omega] at z
    simp [f i lo (by omega), f (i+r) (by omega) (by omega)]

/-- The exact equivalence relation, including the two infinite directions. -/
theorem mask_same (hs : 0 < s) (hr : 0 < r) :
    Same s (s+r) (mask s r) x y ↔ x = y ∨ (Period r x ∧ Period r y) := by
  constructor
  · intro h
    by_cases eq : x = y
    · exact .inl eq
    right
    have b : ∀ k : Int, mask s r (strip x (k*s) (s+r)) = none := by
      intro k
      apply Classical.byContradiction
      intro ne
      have e := h k
      have w : strip x (k*s) (s+r) = strip y (k*s) (s+r) := by
        unfold mask at e ne
        split at e <;> split at e <;> simp_all
      have step (i : Int) : x i = y i ↔ x (i+r) = y (i+r) :=
        by simpa using not_congr (mask_diff h hs i)
      have bound (n : Nat) (i : Int) (l : k*s-n ≤ i) (u : i < k*s+r+n) :
          x i = y i := by
        induction n generalizing i with
        | zero =>
          have z := agree.mp w (i-k*s) (by omega) (by omega)
          rwa [show k*↑s+(i-k*↑s) = i by omega] at z
        | succ n ih =>
          by_cases left : i < k*s
          · exact (step i).mpr (ih _ (by omega) (by omega))
          by_cases rt : k*s+r ≤ i
          · have z := (step (i-r)).mp (ih _ (by omega) (by omega))
            simpa using z
          exact ih _ (by omega) (by omega)
      exact eq (funext fun i => bound ((i-k*s).natAbs+1) i (by omega) (by omega))
    exact ⟨(blank hs x).mp b, (blank hs y).mp (fun k => (h k).symm.trans (b k))⟩
  · rintro (rfl | ⟨a,b⟩) k
    · rfl
    · rw [(blank hs x).mpr a, (blank hs y).mpr b]

private theorem period_jump (h : Period r x) (t : Nat) (d : Int) : Period r (jump t d x) := by
  intro i
  unfold jump
  induction t generalizing i with
  | zero => rw [evol, evol, show i+↑r+d = i+d+r by omega, h]
  | succ t ih =>
    rw [evol, evol]
    congr 1
    · simpa only [show i-1+↑r+d = i+↑r+d-1 by omega, show i-1+d = i+d-1 by omega] using ih (i-1)
    · exact ih i
    · simpa only [show i+1+↑r+d = i+↑r+d+1 by omega, show i+1+d = i+d+1 by omega] using ih (i+1)

private theorem populated (r : Nat) {u : List Bool} (hu : u.length = r) :
    ∃ x : Row, Period r x ∧ strip x 0 r = u := by
  let x : Row := fun i => u[(i % r).toNat]?.getD false
  refine ⟨x, fun i => by simp [x], ?_⟩
  have showWord (a n : Nat) (e : a+n = r) : strip x a n = u.drop a := by
    induction n generalizing a with
    | zero =>
      rw [strip, List.drop_eq_nil_of_le (by omega)]
    | succ n ih =>
      rw [strip, ← Int.natCast_succ, ih (a+1) (by omega)]
      have ha : a < u.length := by omega
      rw [List.drop_eq_getElem_cons ha]
      simp [x, Int.emod_eq_of_lt (show (0:Int) ≤ a by omega) (show (a:Int) < r by omega), ha]
  simpa using showWord 0 r (by omega)

/-- The bound is attained simultaneously for every lag and drift.
The periodic fiber realizes every one of the 2^r overlap words. -/
theorem sharp (hs : 0 < s) (hr : 0 < r) :
    Nonconstant (s+r) (mask s r) ∧ (∀ t d, Exact s (s+r) t d (mask s r)) ∧
      ∀ u : List Bool, u.length = r → ∃ x : Row, strip x 0 r = u ∧
        Same s (s+r) (mask s r) x (fun _ => false) := by
  refine ⟨?_, ?_, ?_⟩
  · let z : Row := fun _ => false
    let a : Row := fun i => decide (i = 0)
    refine ⟨strip z 0 (s+r), strip a 0 (s+r), length_strip .., length_strip .., ?_⟩
    have e := (blank (r := r) hs z).mpr (fun _ => rfl) 0
    rw [Int.zero_mul] at e
    rw [e]
    intro h
    have bad := agree.mp ((dark _ _).mp h.symm) 0 (by omega) (by omega)
    simp [a] at bad; omega
  · intro t d x y h
    rw [mask_same hs hr] at h ⊢
    exact h.elim (fun e => .inl (congrArg _ e)) fun ⟨a,b⟩ =>
      .inr ⟨period_jump a t d, period_jump b t d⟩
  · intro u hu
    obtain ⟨x, a, b⟩ := populated r hu
    exact ⟨x,b,(mask_same hs hr).mpr (.inr ⟨a, fun _ => rfl⟩)⟩


/-! ### A binary observation cannot be permutive at both endpoints -/

private abbrev Test := List Bool → Bool
private def East (B : Test) (r : Nat) := ∀ u : List Bool, u.length = r →
    B (u ++ [false]) ≠ B (u ++ [true])
private def West (B : Test) (r : Nat) := ∀ u : List Bool, u.length = r →
    B (false :: u) ≠ B (true :: u)

private theorem chooseBit (g : Bool → Bool) (h : g false ≠ g true) (a : Bool) :
    g (xor (g false) a) = a := by
  cases e : g false <;> cases f : g true <;> cases a <;> simp_all

/-- Fill the west from the prescribed r bits in [-r,0), all black. -/
private def left (B : Test) (r : Nat) (x : Row) (i : Int) : Bool :=
  if i < -(r:Int) then
    let z : Row := fun j => if i < j ∧ j < 0 then left B r x j else false
    xor (B (false :: strip z (i+1) r)) (B (strip x i (r+1)))
  else true
termination_by (-i).toNat
decreasing_by omega

/-- Extend a common western half by solving for each new eastern bit. -/
private def right (B : Test) (r : Nat) (w x : Row) (i : Int) : Bool :=
  if 0 ≤ i then
    let z : Row := fun j => if j < i then right B r w x j else false
    xor (B (strip z (i-r) r ++ [false])) (B (strip x (i-r) (r+1)))
  else w i
termination_by (i+1).toNat
decreasing_by omega

private theorem matched {B : Test} (l : West B r) (e : East B r) (z x : Row)
    (h : ∀ i : Int, i < 0 → z i = x i) :
    Same 1 (r+1) B z (right B r (left B r x) z) := by
  let w := left B r x
  let y := right B r w z
  have past (i : Int) (hi : i < 0) : y i = w i := by
    unfold y; rw [right, ite_eq_right (by omega)]
  intro i
  simp only [Int.natCast_one, Int.mul_one]
  change B _ = B (strip y i (r+1))
  by_cases hi : i < -(r:Int)
  · have eq : strip z i (r+1) = strip x i (r+1) :=
      agree.mpr (fun j _ hj => h _ (by omega))
    rw [eq, show strip y i (r+1) = y i :: strip y (i+1) r from rfl, past _ (by omega)]
    have tail : strip (fun j => if i < j ∧ j < 0 then w j else false) (i+1) r =
        strip y (i+1) r := by
      apply agree.mpr
      intro j lo up
      rw [past _ (by omega), ite_eq_left (by omega)]
    have hw : w i = xor (B (false :: strip y (i+1) r)) (B (strip x i (r+1))) := by
      conv => lhs; unfold w; rw [left, ite_eq_left hi]
      rw [← tail]
    rw [hw]
    exact (chooseBit (fun a => B (a :: strip y (i+1) r)) (l _ (length_strip ..)) _).symm
  · have pre : strip (fun j => if j < i+r then y j else false) i r = strip y i r := by
      apply agree.mpr
      intro j lo up
      rw [ite_eq_left (by omega)]
    have hy : y (i+r) = xor (B (strip y i r ++ [false])) (B (strip z i (r+1))) := by
      conv => lhs; unfold y; rw [right, ite_eq_left (by omega), Int.add_sub_cancel]
      rw [← pre]
    rw [last y, hy]
    exact (chooseBit (fun a => B (strip y i r ++ [a])) (e _ (length_strip ..)) _).symm

private theorem before_front {x y : Row} (h : ∀ i : Int, i < 0 → x i = y i)
    (t : Nat) (i : Int) (hi : i < -(t:Int)) : evol x t i = evol y t i := by
  induction t generalizing i with
  | zero => exact h _ (by omega)
  | succ t ih =>
    rw [evol, evol, ih (i-1) (by omega), ih i (by omega), ih (i+1) (by omega)]

private theorem blocked {x y : Row} (h : ∀ i : Int, i < 0 → x i = y i)
    (b : x (-1) = true) (ht : 0 < t) :
    evol x t (-(t:Int)) = evol y t (-(t:Int)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [evol, evol, before_front h t _ (by omega), before_front h t _ (by omega)]
    by_cases z : t = 0
    · subst t
      have by' := (h (-1) (by decide)).symm.trans b
      simp [evol, Rule30Jen.rule, by']
    rw [show -(↑(t+1 : Nat) : Int)+1 = -(t:Int) by omega, ih (by omega)]

private theorem no_both {B : Test} (hr : 0 < r) (ht : 0 < t)
    (a : Exact 1 (r+1) t d B) (l : West B r) (e : East B r) : False := by
  let z : Row := fun _ => false
  let x := Rule30Jen.cell 0
  have hx : ∀ i : Int, i < 0 → x i = z i := fun i h =>
    Rule30Jen.cell_eq_false_of_lt _ _ (by omega)
  let w := left B r z
  let y := right B r w z
  let v := right B r w x
  have h (i : Int) (hi : i < 0) : y i = v i := by
    unfold y v; rw [right, ite_eq_right (by omega), right, ite_eq_right (by omega)]
  have b : y (-1) = true := by
    unfold y; rw [right, ite_eq_right (by decide)]; unfold w; rw [left, ite_eq_right (by omega)]
  let k : Int := -↑t-d-r
  have inputs : strip (jump t d y) k (r+1) = strip (jump t d v) k (r+1) := by
    apply agree.mpr
    intro j lo up
    unfold jump
    by_cases hj : j = r
    · rw [show k+j+d = -(t:Int) by unfold k; omega]
      exact blocked h b ht
    exact before_front h _ _ (by unfold k; omega)
  have c := a _ _ (matched l e z z (fun _ _ => rfl)) k
  have f := a _ _ (matched l e x z hx) k
  simp only [Int.natCast_one, Int.mul_one] at c f
  have clash := c.trans ((congrArg B inputs).trans f.symm)
  have pre : strip (jump t d x) k r = strip (jump t d z) k r :=
    agree.mpr (fun j _ hj => before_front hx t _ (by unfold k; omega))
  have white (n : Nat) (i : Int) : evol z n i = false := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp [evol, ih, Rule30Jen.rule]
  have seed (n : Nat) (i : Int) : evol x n i = Rule30Jen.cell n i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [evol, Rule30Jen.cell, ih, ih, ih]
  have edge : k+r+d = -(t:Int) := by unfold k; omega
  rw [last, last (jump t d x), pre, show jump t d z (k+r) = false from white _ _,
    show jump t d x (k+r) = true by
      unfold jump; rw [edge, seed, Rule30Jen.cell_left_edge]] at clash
  exact e _ (length_strip ..) clash


/-! ### What saturation forces at a single cut -/

/-- A fiber contains the upper bound number of distinct rows, including x. -/
def Maximal (P : List Bool → β) (r : Nat) (x : Row) :=
  ∃ X : Nat → Row, (∀ n, Same 1 (r+1) P x (X n)) ∧
    ∀ i j, i < j → j < 2^r → X i ≠ X j

private def Full (P : List Bool → β) (r : Nat) (x : Row) (k : Int) :=
  ∀ u : List Bool, u.length = r → ∃ y, Same 1 (r+1) P x y ∧ strip y k r = u

private abbrev out (P : List Bool → β) (r : Nat) (x : Row) (k : Int) :=
  P (strip x k (r+1))

private theorem at_site {x y : Row} (h : Same 1 (r+1) P x y) (i : Int) :
    out P r x i = out P r y i := by
  simpa only [Int.natCast_one, Int.mul_one] using h i

private theorem finite_cut (N : Nat) (f : Nat → Int) :
    ∃ b : Int, ∀ i, i < N → f i < b := by
  induction N with
  | zero => exact ⟨0, by omega⟩
  | succ N ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max b (f N+1), fun i hi => ?_⟩
    by_cases g : i < N
    · have := h i g; omega
    rw [show i = N by omega]; omega

private theorem far (ht : 0 < t) (a : Exact 1 (r+1) t d P)
    (nc : Nonconstant (r+1) P) (mx : Maximal P r x) :
    ∃ b, ∀ k : Int, b ≤ k → Full P r x k := by
  classical
  obtain ⟨X,H,ne⟩ := mx
  have sep (i j : Nat) : ∃ l : Int, i < j → j < 2^r → X i l ≠ X j l := by
    by_cases h : i < j ∧ j < 2^r
    · have n := ne i j h.1 h.2
      obtain ⟨l,g⟩ : ∃ l, X i l ≠ X j l := by
        apply Classical.byContradiction
        intro H
        exact n (funext fun j => Classical.byContradiction fun e => H ⟨j,e⟩)
      exact ⟨l, fun _ _ => g⟩
    exact ⟨0, by omega⟩
  let f (i j : Nat) := (sep i j).choose
  let b (i : Nat) := (finite_cut (2^r) (f i)).choose
  obtain ⟨B,U⟩ := finite_cut (2^r) b
  refine ⟨B, ?_⟩
  intro k hk u hu
  let v (n : Nat) := if n < 2^r then strip (X n) k r else u
  obtain ⟨i,j,ij,hj,e⟩ := Rule30Jen.pigeonhole r v (fun n => by
    unfold v; split <;> simp [length_strip,hu])
  have hi : i < 2^r := by omega
  unfold v at e
  rw [ite_eq_left hi] at e
  split at e
  · rename_i hj'
    have same : Same 1 (r+1) P (X i) (X j) :=
      fun m => ((H i) m).symm.trans (H j m)
    have past := overlap_decodes_past (by decide) ht a nc same k
    simp only [Int.natCast_one, Int.mul_one, Nat.add_sub_cancel] at past
    have g : f i j < b i := (finite_cut (2^r) (f i)).choose_spec j hj'
    have := U i hi
    exact absurd (past e (f i j) (by omega)) ((sep i j).choose_spec ij hj')
  · exact ⟨X i,H i,e⟩

/-- One distinguished symbol can be reached from every prefix. For each
suffix it has a unique incoming bit. -/
private structure Complete (P : List Bool → β) (r : Nat) (p : β) : Prop where
  forward : ∀ u : List Bool, u.length = r → ∃ b, P (u ++ [b]) = p
  backward : ∀ u : List Bool, u.length = r → ∃ b, P (b :: u) = p
  unique : ∀ u : List Bool, u.length = r → ∀ a b,
    P (a :: u) = p → P (b :: u) = p → a = b

private theorem incoming {k : Int} (h : Full P r x (k+1)) (u : List Bool)
    (hu : u.length = r) : ∃ b, P (b :: u) = out P r x k := by
  obtain ⟨y,g,e⟩ := h u hu
  exact ⟨y k, by rw [← e]; exact (at_site g k).symm⟩

private theorem complete {k : Int} (hr : 0 < r) (ht : 0 < t) (a : Exact 1 (r+1) t d P)
    (nc : Nonconstant (r+1) P) (h : Full P r x k) (h' : Full P r x (k+1)) :
    Complete P r (out P r x k) := by
  refine ⟨?_, incoming h', ?_⟩
  · intro u hu
    obtain ⟨y,g,e⟩ := h u hu
    refine ⟨y (k+r), ?_⟩
    rw [← e, ← last]; exact (at_site g k).symm
  · intro u hu b c eb ec
    obtain ⟨y,gy,ey⟩ := h' u hu
    have force (v : Bool) (p : P (v :: u) = out P r x k) : v = y k := by
      let w := (v :: u).take r
      have hw : w.length = r := by simp [w, hu]
      obtain ⟨z,gz,ez⟩ := h w hw
      let m : Row := fun i => if i ≤ k then z i else y i
      have ew : strip m k (r+1) = v :: u := by
        have head : z k = v := by
          cases r with
          | zero => omega
          | succ r =>
            simp [w,strip] at ez
            exact ez.1
        have tail : strip m (k+1) r = strip y (k+1) r :=
          agree.mpr (fun j hj _ => ite_eq_right (by omega))
        rw [strip, tail, ey, show m k = z k from ite_eq_left (by omega), head]
      have pre : strip m k r = strip z k r := by
        rw [ez, show w = (v :: u).take r from rfl, ← ew, splitAtN m k r 1,
          List.take_left' (length_strip ..)]
      have east (i : Int) (hi : k+1 ≤ i) : m i = y i := ite_eq_right (by omega)
      have sm : Same 1 (r+1) P m y := by
        intro i
        simp only [Int.natCast_one, Int.mul_one]
        rcases Int.lt_trichotomy i k with lt | eq | gt
        · have em : strip m i (r+1) = strip z i (r+1) := by
            apply agree.mpr
            intro j lo up
            by_cases g : i+j ≤ k
            · exact ite_eq_left g
            have q := agree.mp pre (i+j-k) (by omega) (by omega)
            rwa [show k+(i+j-k) = i+j by omega] at q
          rw [em]
          exact (at_site gz i).symm.trans (at_site gy i)
        · subst i
          rw [ew]; exact p.trans (at_site gy k)
        · exact congrArg P (agree.mpr (fun j _ _ => east _ (by omega)))
      have eq := left_closing (by decide) ht a nc sm (k+1) east
      rw [eq, strip] at ew
      exact (List.cons.inj ew).1.symm
    exact (force b eb).trans (force c ec).symm


private theorem other_bit {a b : Bool} (h : a ≠ b) (c : Bool) : c = a ∨ c = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private theorem Complete.only {p : β} (h : Complete P r p) (hr : 0 < r)
    (u : List Bool) (hu : u.length = r) (b c : Bool)
    (hb : P (u ++ [b]) = p) (hc : P (u ++ [c]) = p) : b = c := by
  apply Classical.byContradiction
  intro ne
  cases u with
  | nil => simp at hu; omega
  | cons a v =>
    obtain ⟨z, e⟩ := h.forward ((!a) :: v) hu
    have g : P (a :: (v ++ [z])) = p := by
      rcases other_bit ne z with rfl | rfl
      · exact hb
      · exact hc
    have eq := h.unique (v ++ [z]) (by simpa using hu) a (!a) g e
    cases a <;> contradiction

/-- Recode the distinguished symbol as true. If all remaining words
have just one other value, this recoding preserves exactness. -/
private theorem many_colors {p : β} (hr : 0 < r) (ht : 0 < t)
    (a : Exact 1 (r+1) t d P) (h : Complete P r p)
    (two : ∀ u v : List Bool, u.length = r+1 → v.length = r+1 →
      P u ≠ p → P v ≠ p → P u = P v) : False := by
  classical
  let B : Test := fun u => decide (P u = p)
  have tag (u v : List Bool) : B u = B v ↔ (P u = p ↔ P v = p) := by simp [B]
  have ex : Exact 1 (r+1) t d B := by
    intro x y s
    have same : Same 1 (r+1) P x y := by
      intro k
      have q := (tag _ _).mp (s k)
      by_cases e : P (strip x (k*↑(1:Nat)) (r+1)) = p
      · exact e.trans (q.mp e).symm
      exact two _ _ (length_strip ..) (length_strip ..) e (fun f => e (q.mpr f))
    intro k
    exact (tag _ _).mpr (by rw [a _ _ same k])
  apply no_both hr ht ex
  · intro u hu eq
    have e := (tag _ _).mp eq
    obtain ⟨b,hb⟩ := h.backward u hu
    cases b
    · exact Bool.false_ne_true (h.unique u hu _ _ hb (e.mp hb))
    · exact Bool.false_ne_true (h.unique u hu _ _ (e.mpr hb) hb)
  · intro u hu eq
    have e := (tag _ _).mp eq
    obtain ⟨b,hb⟩ := h.forward u hu
    cases b
    · exact Bool.false_ne_true (h.only hr u hu _ _ hb (e.mp hb))
    · exact Bool.false_ne_true (h.only hr u hu _ _ (e.mpr hb) hb)

/-- The upper bound 2^r is strict for every nonconstant binary table
at stride one and positive overlap, with arbitrary lag and displacement. -/
theorem binary_strict {B : List Bool → Bool} (hr : 0 < r) (ht : 0 < t)
    (a : Exact 1 (r+1) t d B) (nc : Nonconstant (r+1) B) (x : Row) :
    ¬ Maximal B r x := by
  intro mx
  obtain ⟨b,g⟩ := far ht a nc mx
  have h := complete hr ht a nc (g b (by omega)) (g (b+1) (by omega))
  apply many_colors hr ht a h
  intro u v _ _ eu ev
  exact (other_bit eu (B v)).resolve_right ev |>.symm

/-- A different symbol covering every suffix would use up the remaining
incoming edge at every suffix, making the table binary. -/
private theorem forced {p : β} {k : Int} (hr : 0 < r) (ht : 0 < t)
    (a : Exact 1 (r+1) t d P) (h : Complete P r p) (f : Full P r x (k+1)) :
    out P r x k = p ∧ Full P r x k := by
  have eq : out P r x k = p := by
    apply Classical.byContradiction
    intro ne
    have val (u : List Bool) (hu : u.length = r+1) (e : P u ≠ p) :
        P u = out P r x k := by
      cases u with
      | nil => simp at hu
      | cons b v =>
        have hv : v.length = r := by simpa using hu
        obtain ⟨i,hi⟩ := h.backward v hv
        obtain ⟨j,hj⟩ := incoming f v hv
        have diff : j ≠ i := by
          rintro rfl; exact ne (hj.symm.trans hi)
        rcases other_bit diff b with rfl | rfl
        · exact hj
        · contradiction
    exact many_colors hr ht a h fun u v hu hv eu ev =>
      (val u hu eu).trans (val v hv ev).symm
  refine ⟨eq, ?_⟩
  intro u hu
  obtain ⟨b,hb⟩ := h.forward u hu
  have wh : (u ++ [b]).length = r+1 := by simp [hu]
  obtain ⟨c,v,H⟩ : ∃ c v, u ++ [b] = c :: v := by
    cases e : u ++ [b] with
    | nil => simp [e] at wh
    | cons c v => exact ⟨c,v,rfl⟩
  rw [H] at hb wh
  have hv : v.length = r := by simpa using wh
  obtain ⟨y,sy,ey⟩ := f v hv
  have hy : P (y k :: v) = p := by
    rw [← ey]; exact (at_site sy k).symm.trans eq
  have whole : strip y k (r+1) = u ++ [b] := by
    rw [H, strip, ey, h.unique v hv _ _ hy hb]
  rw [last] at whole
  have part := congrArg (List.take r) whole
  rw [List.take_left' (length_strip ..), List.take_left' hu] at part
  exact ⟨y,sy,part⟩

/-- Equality in the fiber bound at unit stride forces a constant report
on the entire line, even for a larger alphabet. -/
theorem maximal_constant (hr : 0 < r) (ht : 0 < t) (a : Exact 1 (r+1) t d P)
    (nc : Nonconstant (r+1) P) (mx : Maximal P r x) :
    ∀ i j : Int, P (strip x i (r+1)) = P (strip x j (r+1)) := by
  obtain ⟨b,g⟩ := far ht a nc mx
  have h := complete hr ht a nc (g b (by omega)) (g (b+1) (by omega))
  have sweep (n : Nat) (i : Int) (hi : b-n ≤ i) : Full P r x i := by
    induction n generalizing i with
    | zero => exact g i (by omega)
    | succ n ih => exact (forced hr ht a h (ih (i+1) (by omega))).2
  have val (i : Int) := (forced (k := i) hr ht a h (sweep (b-i).toNat (i+1) (by omega))).1
  exact fun i j => (val i).trans (val j).symm

/-- In particular the fiber of the report of *each* single-seed row is
strictly smaller than the general bound. A leftmost black cell suffices. -/
theorem leftmost_strict (hr : 0 < r) (ht : 0 < t) (a : Exact 1 (r+1) t d P)
    (nc : Nonconstant (r+1) P) (l : Int) (tip : x l = true)
    (west : ∀ i : Int, i < l → x i = false) : ¬ Maximal P r x := by
  intro mx
  have c := maximal_constant hr ht a nc mx
  let X (n : Nat) : Row := fun i => x (i+n)
  have read (n : Nat) (k : Int) : strip (X n) k (r+1) = strip x (k+n) (r+1) := by
    apply agree.mpr
    intro j _ _
    unfold X
    rw [show k+j+n = k+n+j by omega]
  obtain ⟨i,j,ij,_,eq⟩ := fiber_bound (by decide) ht a nc X (by
    intro i j _ _ k
    rw [read,read]
    exact c ..)
  have bad := congrFun eq (l-j)
  change x (l-j+i) = x (l-j+j) at bad
  rw [west _ (by omega), Int.sub_add_cancel, tip] at bad
  contradiction

theorem singleton_strict (hr : 0 < r) (ht : 0 < t) (a : Exact 1 (r+1) t d P)
    (nc : Nonconstant (r+1) P) (n : Nat) : ¬ Maximal P r (Rule30Jen.cell n) :=
  leftmost_strict hr ht a nc _ (Rule30Jen.cell_left_edge n)
    (Rule30Jen.cell_eq_false_of_lt n)

end Ruliology.CellularAutomata.Rule30SharpFibers
