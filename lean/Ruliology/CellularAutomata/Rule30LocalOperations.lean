module

public import Ruliology.CellularAutomata.Rule30Centralizer

/-!
# Local operations on independent copies of Rule 30 at arbitrary sampling times

For every positive k and every finite family of rows, a local, translation-equivariant operation
that commutes with k simultaneous ticks is either identically white or selects one input and applies
a shift and an iterate to it (`rule30_local_operations`). In particular the centralizer does not grow
at any positive power (`rule30_power_centralizer`). The roots of every translated positive power
are classified by `rule30_power_roots`. For q independent copies, the n-th power has
a k-th root exactly when k divides q*n (`rule30_parallel_roots`).

The one-tick unary classification and its canonical fibre argument are from Rule30Centralizer.
Here a sufficiently long multiple of k moves the last input past the whole window. One test on a
white tail and one on a black interval ending just before a white cell force the two constant
values to coincide whenever both ends matter. This permits descent by one tick even when only
commutation with k ticks is assumed. For several inputs, substitute widely separated translates
of a single row. Moving one window by a single cell cannot change the parity of the distance
between the extreme responses to a single black cell. This forces both extremes into one window.
The root criterion follows by adding the evolution times around the permutation of the inputs.
All statements concern maps on the full shift. No assertion about a single orbit is intended.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LocalOperations

set_option autoImplicit false

open Ruliology.CellularAutomata
open Rule30Centralizer Rule30CurtisHedlundShift

private abbrev Ray := Nat → Bool
private abbrev Test := Ray → Bool

/-- The output sequence of a one-sided local rule. -/
def code (g : (Nat → Bool) → Bool) (x : Nat → Bool) (i : Nat) := g (shN i x)

/-- Commutation tested only at the specified sampling time. -/
def AtTime (k : Nat) (g : (Nat → Bool) → Bool) : Prop :=
  ∀ x, code g (phiN k x) = phiN k (code g x)

private theorem shiftN (t j : Nat) (x : Ray) : phiN t (shN j x) = shN j (phiN t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => simp only [phiN, shN_phi, ih]

private theorem outer (t : Nat) (x : Ray) : phiN t (phi x) = phi (phiN t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ih (phi x)

private theorem add (a b : Nat) (x : Ray) : phiN (a+b) x = phiN b (phiN a x) := by
  induction a generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih (phi x)

private theorem multiple {k : Nat} {g : Test} (h : AtTime k g) (q : Nat) :
    AtTime (q*k) g := by
  induction q with
  | zero => rw [Nat.zero_mul]; intro x; rfl
  | succ q ih => intro x; rw [Nat.succ_mul, add, h, ih, add]

private theorem zero (t : Nat) : phiN t (cst false) = cst false := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

private theorem blank {k : Nat} (pos : 0 < k) (b : Bool) : phiN k (cst b) = cst false := by
  cases k with
  | zero => omega
  | succ k => cases b <;> exact zero k

private theorem map_zero {k : Nat} {g : Test} (pos : 0 < k) (h : AtTime k g) :
    g (cst false) = false := by
  have e : code g (cst false) = cst (g (cst false)) := by
    funext j
    have hs : shN j (cst false) = cst false := funext fun i => shN_apply j _ i
    simp only [code, hs]; rfl
  have w := h (cst false)
  rw [zero, e, blank pos] at w
  exact congrFun w 0

private theorem cone (t m : Nat) {x y : Ray} (e : ∀ i, i < m+2*t → x i = y i) :
    ∀ i, i < m → phiN t x i = phiN t y i := by
  induction t generalizing x y with
  | zero => intro i hi; exact e i (by omega)
  | succ t ih =>
    refine ih (x := phi x) (y := phi y) ?_
    intro i hi; unfold phi
    rw [e i (by omega), e (i+1) (by omega), e (i+2) (by omega)]

private theorem backwards (t m : Nat) (u : Ray) :
    ∃ x, (∀ i, i < m → phiN t x i = u i) ∧ ∀ i, m ≤ i → x i = false := by
  induction t with
  | zero =>
    exact ⟨fun i => if i < m then u i else false, fun _ h => ite_eq_left h,
      fun _ h => ite_eq_right (by omega)⟩
  | succ t ih =>
    obtain ⟨v,hv,v0⟩ := ih
    obtain ⟨f,z⟩ := canon_spec m v
    have w : phi (canon m v) = v := by
      funext i
      by_cases hi : i < m
      · exact f i hi
      · unfold phi; rw [z i (by omega), z (i+1) (by omega), z (i+2) (by omega), v0 i (by omega)]; rfl
    exact ⟨canon m v, by rw [phiN,w]; exact hv, z⟩

/-! ## A power has no nonconstant invariant depending on a finite prefix. -/

private theorem invariant {n k : Nat} (pos : 0 < k) {s : Test} (hl : LocalOn n s)
    (hi : ∀ x, s (phiN k x) = s x) (x : Ray) : s x = s (cst false) := by
  classical
  let P (v : Ray) := ∃ j, j < k ∧ s (phiN j v) ≠ s (cst false)
  let b (v : Ray) := decide (P v)
  have bl : LocalOn (n+2*k) b := by
    intro v w e
    have a (j : Nat) (hj : j < k) : s (phiN j v) = s (phiN j w) :=
      hl _ _ (cone j n fun i h => e i (by omega))
    have eq : P v ↔ P w := by
      constructor
      · rintro ⟨j,hj,ne⟩; exact ⟨j,hj,by rwa [← a j hj]⟩
      · rintro ⟨j,hj,ne⟩; exact ⟨j,hj,by rwa [a j hj]⟩
    simp only [b, eq]
  have bi (v : Ray) : b (phi v) = b v := by
    have eq : P (phi v) ↔ P v := by
      constructor
      · rintro ⟨j,hj,ne⟩
        by_cases h : j+1 < k
        · exact ⟨j+1,h,ne⟩
        · have w : s (phiN j (phi v)) = s v := by
            change s (phiN (j+1) v) = s v
            rw [show j+1 = k by omega,hi]
          exact ⟨0,pos,by rw [w] at ne; exact ne⟩
      · rintro ⟨j,hj,ne⟩
        cases j with
        | succ j => exact ⟨j,by omega,ne⟩
        | zero =>
          obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          refine ⟨p,by omega,?_⟩
          change s (phiN (p+1) v) ≠ _
          rw [hi]; exact ne
    simp only [b, eq]
  have eq := inv_const _ _ bl bi x (cst false)
  apply Classical.byContradiction
  intro h
  have yes : P x := ⟨0,pos,h⟩
  have no : ¬ P (cst false) := by rintro ⟨j,_,ne⟩; rw [zero] at ne; exact ne rfl
  simp [b,yes,no] at eq

private theorem first (t : Nat) (x : Ray) :
    phiN t (flipAt 0 x) = flipAt 0 (phiN t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [phiN,phi_flip0,ih]; rfl

private theorem front {g : Test} {k n : Nat} (pos : 0 < k) (h : AtTime k g)
    (hl : LocalOn n g) (x : Ray) : sens 0 g x = sens 0 g (cst false) := by
  apply invariant pos (sens_local hl) _ x
  intro v
  have pair (a b : Ray) (e : ∀ i, 0 < i → a i = b i) :
      xor (phiN k a 0) (phiN k b 0) = xor (a 0) (b 0) := by
    by_cases w : a 0 = b 0
    · have ab : a = b := funext fun i => by cases i with
        | zero => exact w
        | succ i => exact e _ (by omega)
      simp [ab]
    · have ab : b = flipAt 0 a := by
        funext i
        cases i with
        | zero => simp [flipAt]; revert w; cases a 0 <;> cases b 0 <;> decide
        | succ i => simpa [flipAt] using (e (i+1) (by omega)).symm
      simp [ab,first,flipAt]
  have a := pair (code g v) (code g (flipAt 0 v)) (fun i hi => by
    have w : shN i v = shN i (flipAt 0 v) := by
      funext j; rw [shN_apply,shN_apply]; simp [flipAt, Nat.ne_of_gt hi]
    unfold code; rw [w])
  rw [← h,← h,first] at a
  exact a


/-! ## The extreme right input -/

private def Split (x y : Ray) (m : Nat) : Prop :=
  (∀ i, i < m → x i = y i) ∧ x m ≠ y m

private theorem split_step {x y : Ray} {m : Nat} (d : Split x y (m+2)) (w : x (m+1) = false) :
    Split (phi x) (phi y) m := by
  refine ⟨fun i hi => ?_, ?_⟩
  · unfold phi; rw [d.1 i (by omega), d.1 (i+1) (by omega), d.1 (i+2) (by omega)]
  · unfold phi; rw [← d.1 m (by omega), ← d.1 (m+1) (by omega),w]
    simpa using d.2

private theorem open_path (t m : Nat) {x y : Ray} (d : Split x y (m+2*t))
    (w : ∀ i, m ≤ i → i < m+2*t → x i = false) : Split (phiN t x) (phiN t y) m := by
  induction t generalizing x y with
  | zero => exact d
  | succ t ih =>
    rw [show m+2*(t+1) = m+2*t+2 by omega] at d
    apply ih (split_step d (w _ (by omega) (by omega)))
    intro i il iu
    unfold phi; rw [w i il (by omega),w (i+1) (by omega) (by omega),w (i+2) (by omega) (by omega)]
    rfl

private theorem blocked (t m : Nat) {x y : Ray}
    (e : ∀ i, i < m+2*t+2 → x i = y i) (b : x (m+2*t+1) = true) :
    ∀ i, i < m+1 → phiN (t+1) x i = phiN (t+1) y i := by
  apply cone t (m+1) (x := phi x) (y := phi y)
  intro i hi; unfold phi
  rw [← e i (by omega),← e (i+1) (by omega)]
  by_cases he : i = m+2*t
  · rw [he,b]; simp
  · rw [e (i+2) (by omega)]

private theorem through_code {g : Test} {m d : Nat} (hl : LocalOn (m+1) g)
    {x y : Ray} (e : ∀ i, i < m+d → x i = y i) :
    ∀ i, i < d → code g x i = code g y i := by
  intro i hi; apply hl
  intro j hj; rw [shN_apply,shN_apply]; exact e _ (by omega)

private theorem reads_last {g : Test} {m : Nat} (hl : LocalOn (m+2) g)
    {x y : Ray} (d : Split x y (m+1)) (hd : sens (m+1) g x = true) : g x ≠ g y := by
  have eq : g (flipAt (m+1) x) = g y := by
    apply hl
    intro i hi
    by_cases w : i = m+1
    · rw [w]; simp only [flipAt,↓reduceIte]
      have ne := d.2
      revert ne; cases x (m+1) <;> cases y (m+1) <;> decide
    · simpa [flipAt,w] using d.1 i (by omega)
  unfold sens at hd; rw [eq] at hd
  intro h; simp [h] at hd

private theorem flip_split (x : Ray) (m : Nat) : Split x (flipAt m x) m :=
  ⟨fun i hi => by simp [flipAt,Nat.ne_of_lt hi], by simp [flipAt]⟩

/-- When the time step is long enough, the far input lies past the initial word.
Prescribe any test word at the output and invert on a white tail. -/
private theorem white_test {g : Test} {m t : Nat} (hl : LocalOn (m+2) g)
    (h : AtTime t g) (large : m+1 ≤ 2*t) (dep : ∃ x, sens (m+1) g x = true) :
    sens (m+1) g (cst false) = true := by
  obtain ⟨u,hu⟩ := dep
  obtain ⟨x,hx,z⟩ := backwards t (m+1) u
  let y := flipAt (m+1+2*t) x
  have sp : Split x y (m+1+2*t) := flip_split _ _
  have d := open_path t (m+1) sp (fun i hi _ => z i hi)
  have ne := reads_last hl d ((rho_local hl _ _ hx).trans hu)
  change code g (phiN t x) 0 ≠ code g (phiN t y) 0 at ne
  rw [h,h] at ne
  have far : code g x (2*t) ≠ code g y (2*t) := by
    intro eq; apply ne
    exact cone t 1 (fun i hi => by
      by_cases hi' : i < 2*t
      · exact through_code hl sp.1 _ hi'
      · rwa [show i = 2*t by omega]) 0 (by omega)
  have x0 : shN (2*t) x = cst false := by
    funext i; rw [shN_apply]; exact z _ (by omega)
  have y0 : shN (2*t) y = flipAt (m+1) (cst false) := by
    funext i; rw [shN_apply]; simp only [y,flipAt,cst,z (i+2*t) (by omega),Nat.add_right_cancel_iff]
  unfold code at far; rw [x0,y0] at far
  unfold sens; revert far; generalize g (cst false) = a; generalize g (flipAt (m+1) (cst false)) = b
  cases a <;> cases b <;> decide

private theorem force_white {g : Test} (lp : ∀ x, g (flipAt 0 x) = !g x)
    (n : Nat) (u : Ray) : ∃ x, shN n x = u ∧ ∀ i, i < n → code g x i = false := by
  induction n with
  | zero => exact ⟨u,rfl,fun _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨x,tail,w⟩ := ih
    obtain ⟨b,hb⟩ := exists_cons_white lp x
    have s (j : Nat) : shN (j+1) (cons b x) = shN j x := by
      funext i; rw [shN_apply,shN_apply,← Nat.add_assoc]; rfl
    refine ⟨cons b x,(s n).trans tail,?_⟩
    intro i hi
    cases i with
    | zero => exact hb
    | succ j => unfold code; rw [s]; exact w j (by omega)

/-- A black penultimate bit cuts the extreme path. On the coded side an arbitrary
prefix of white cells can be arranged by permutivity. -/
private theorem closed_gate {g : Test} {m t : Nat} (hl : LocalOn (m+2) g)
    (h : AtTime (t+1) g) (lp : ∀ x, g (flipAt 0 x) = !g x)
    (u : Ray) (hu : u m = true) : g (flipAt (m+1) u) = g u := by
  let d := 2*t+2
  obtain ⟨x,hx,w⟩ := force_white lp d u
  let y := flipAt (m+1+d) x
  have sp : Split x y (m+1+d) := flip_split _ _
  have hy : shN d y = flipAt (m+1) u := by
    rw [← hx]; funext i; simp [y,shN_apply,flipAt]
  have b : x (m+1+2*t+1) = true := by
    rw [← hx,shN_apply] at hu
    rwa [show m+1+2*t+1 = m+d by dsimp [d]; omega]
  have eq : code g (phiN (t+1) x) 0 = code g (phiN (t+1) y) 0 :=
    hl _ _ (blocked t (m+1) (fun i hi => sp.1 _ (by dsimp [d]; omega)) b)
  rw [h,h] at eq
  apply Classical.byContradiction; intro ne
  have split : Split (code g x) (code g y) d := by
    refine ⟨through_code hl sp.1,?_⟩
    unfold code; rw [hx,hy]; exact Ne.symm ne
  rw [show d = 0+2*(t+1) by dsimp [d]; omega] at split
  exact (open_path (t+1) 0 split (fun i _ hi => w _ (by dsimp [d]; omega))).2 eq

/-- On 1^(m+2t+2) followed by white, the first tick leaves a black cell just
at the new extremity. Flipping the cell after the first white toggles that cell. -/
private theorem black_test {g : Test} {m t : Nat} (hl : LocalOn (m+2) g)
    (h : AtTime (t+1) g) (lp : ∀ x, g (flipAt 0 x) = !g x)
    (hw : sens (m+1) g (cst false) = true) : g (cst true) = false := by
  let n := m+1+2*t
  let x := ramp (n+1)
  let y := flipAt (n+2) x
  have sp : Split x y (n+2) := flip_split _ _
  have sn := split_step sp (by simp [x,ramp])
  have z (i : Nat) (hi : i < n) : phi x i = false := by
    simp [phi,x,ramp,show i < n+1 by omega,show i+1 < n+1 by omega]
  have pair := open_path t (m+1) sn (fun i _ hi => z i hi)
  have zz : ∀ i, i < m+1 → phiN t (phi x) i = cst false i := by
    have e := cone t (m+1) (x := phi x) (y := cst false) z
    rwa [zero] at e
  have ne := reads_last hl pair ((rho_local hl _ _ zz).trans hw)
  change code g (phiN (t+1) x) 0 ≠ code g (phiN (t+1) y) 0 at ne
  rw [h,h] at ne
  have w : g (shN (2*t+1) x) = false := by
    cases e : g (shN (2*t+1) x) with
    | false => rfl
    | true =>
      have same := through_code (d := 2*t+2) hl (x := x) (y := y)
        (fun i hi => sp.1 _ (by dsimp [n]; omega))
      exact (ne (blocked t 0 (x := code g x) (y := code g y) (fun i hi => same i (by omega)) (by rw [Nat.zero_add]; exact e) 0 (by omega))).elim
  have u : shN (2*t+1) x m = true := by
    rw [shN_apply]; exact decide_eq_true (by dsimp [n]; omega : m+(2*t+1) < n+1)
  have eq := closed_gate hl h lp _ u
  rw [← w, ← eq]
  apply hl; intro i hi
  unfold flipAt; rw [shN_apply]
  by_cases e : i = m+1
  · subst i; simp [x,ramp,n,show ¬(m+1+(2*t+1) < m+1+2*t+1) by omega,cst]
  · simp [e,x,ramp,cst,show i+(2*t+1) < n+1 by dsimp [n]; omega]


/-! ## Descent through one tick -/

private theorem cancel_tail (k : Nat) {x y : Ray} (h : phiN k x = phiN k y)
    (N : Nat) (tail : ∀ i, N ≤ i → x i = y i) : x = y := by
  induction k generalizing x y with
  | zero => exact h
  | succ k ih =>
    have p : phi x = phi y := ih h (fun i hi => by
      unfold phi; rw [tail i hi,tail (i+1) (by omega),tail (i+2) (by omega)])
    funext i
    by_cases hi : i < N
    · exact phi_fibre_unique N x y (fun j _ => congrFun p j)
        (tail N (by omega)) (tail (N+1) (by omega)) _ (by omega)
    · exact tail _ (by omega)

private theorem cancel_phi {k n : Nat} {f : Test} (hl : LocalOn n f) (x : Ray)
    (h : ∀ u, f (phiN k (phi u)) = phiN k (code f (phi u)) 0) :
    f (phiN k x) = phiN k (code f x) 0 := by
  obtain ⟨e,_⟩ := canon_spec (n+2*k) x
  let u := canon (n+2*k) x
  have a := hl _ _ (cone k n (x := phi u) (y := x) e)
  have b := cone k 1 (x := code f (phi u)) (y := code f x) (fun i hi => by
    apply hl
    intro j hj; rw [shN_apply,shN_apply]; exact e _ (by omega))
  exact a.symm.trans ((h u).trans (b 0 (by omega)))

private theorem all_sites {k : Nat} {g : Test}
    (h : ∀ x, g (phiN k x) = phiN k (code g x) 0) : AtTime k g := by
  intro x; funext i
  have e : code g (shN i x) = shN i (code g x) := by
    funext j; rw [shN_apply]; unfold code; apply congrArg g
    funext m; rw [shN_apply,shN_apply,shN_apply,Nat.add_assoc]
  have a := h (shN i x)
  rw [shiftN,e,shiftN,shN_apply,Nat.zero_add] at a
  exact a

private theorem descend {k m : Nat} (pos : 0 < k) {g : Test}
    (hl : LocalOn (m+2) g) (hc : AtTime k g) (lp : ∀ x, g (flipAt 0 x) = !g x)
    (dep : ∃ x, sens (m+1) g x = true) :
    ∃ f, LocalOn m f ∧ AtTime k f ∧ ∀ x, g x = f (phi x) := by
  have h1 : g (cst true) = false := by
    have large := Nat.le_mul_of_pos_right (m+1) pos
    have long := multiple hc (m+1)
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (m+1)*k ≠ 0)
    rw [ht] at long large
    exact black_test hl long lp (white_test hl long (by omega) dep)
  have merge (x y : Ray) (eq : ∀ i, phi x i = phi y i) (N : Nat)
      (tail : ∀ i, N ≤ i → g (shN i x) = g (shN i y)) : g x = g y := by
    have h : phiN k x = phiN k y := by
      cases k with
      | zero => omega
      | succ k => rw [phiN,phiN,funext eq]
    have e : phiN k (code g x) = phiN k (code g y) := by rw [← hc,← hc,h]
    exact congrFun (cancel_tail k e N tail) 0
  let f := fun v => g (canon m v)
  have fac (x : Ray) : g x = f (phi x) :=
    fibre_canon hl merge (map_zero pos hc) h1 x (canon m (phi x)) _ _ rfl rfl
      (canon_spec m (phi x)).1 ((canon_spec m (phi x)).2 _ (by omega))
      ((canon_spec m (phi x)).2 _ (by omega))
  have fl : LocalOn m f := by
    intro x y e
    obtain ⟨ax,bx⟩ := canon_spec m x
    obtain ⟨ay,biy⟩ := canon_spec m y
    refine hl _ _ (phi_fibre_unique m (canon m x) (canon m y) ?_ ?_ ?_)
    · intro i hi; rw [ax i hi,ay i hi,e i hi]
    · rw [bx m (by omega),biy m (by omega)]
    · rw [bx (m+1) (by omega),biy (m+1) (by omega)]
  refine ⟨f,fl,all_sites fun x => cancel_phi fl x (fun u => ?_),fac⟩
  have eq : code g u = code f (phi u) := by
    funext i; unfold code; rw [fac,shN_phi]
  rw [outer,← fac,← eq,← hc]; rfl

/-- Sampling rigidity in the right-moving frame. -/
theorem one_tick {k n : Nat} (pos : 0 < k) {g : (Nat → Bool) → Bool}
    (hl : LocalOn n g) (hc : AtTime k g) : Commutes g := by
  induction n using Nat.strongRecOn generalizing g with
  | ind n ih =>
    have h0 := map_zero pos hc
    cases n with
    | zero =>
      have c (x : Ray) : g x = false := (hl x _ (fun i h => by omega)).trans h0
      intro x; simp [c]
    | succ n =>
      by_cases prev : LocalOn n g
      · exact ih n (by omega) prev hc
      have dep := dep_of_not_local prev hl
      cases hs : sens 0 g (cst false) with
      | false =>
        have fac (x : Ray) : g x = g (cons false (sh x)) := by
          have w : xor (g x) (g (flipAt 0 x)) = false := (front pos hc hl x).trans hs
          have same : g x = g (flipAt 0 x) := by
            revert w; generalize g x = a; generalize g (flipAt 0 x) = b; cases a <;> cases b <;> decide
          cases hx : x 0 with
          | false => apply congrArg g; funext i; cases i with
                     | zero => exact hx
                     | succ i => rfl
          | true =>
            refine same.trans (congrArg g ?_)
            funext i; cases i <;> simp [flipAt,cons,sh,hx]
        let f := fun v => g (cons false v)
        have fl : LocalOn n f := by
          intro v v' e; apply hl; intro i hi
          cases i with
          | zero => rfl
          | succ i => exact e i (by omega)
        have fc : AtTime k f := by
          apply all_sites; intro x
          have w : code f x = code g (cons false x) := by
            funext i
            have eq : sh (shN i (cons false x)) = shN i x := by
              funext j; unfold sh; rw [shN_apply,shN_apply,show j+1+i=j+i+1 by omega]; rfl
            unfold code; rw [fac (shN i (cons false x)),eq]
          have h := fac (phiN k (cons false x))
          rw [← phiN_sh] at h
          rw [w,← hc]; exact h.symm
        have h := ih n (by omega) fl fc
        intro x
        rw [fac (phi x),fac x,fac (sh x),fac (sh (sh x))]
        exact h (sh x)
      | true =>
        have lp (x : Ray) : g (flipAt 0 x) = !g x := by
          have w : xor (g x) (g (flipAt 0 x)) = true := (front pos hc hl x).trans hs
          revert w; generalize g x = a; generalize g (flipAt 0 x) = b; cases a <;> cases b <;> decide
        cases n with
        | zero =>
          have idg (x : Ray) : g x = x 0 := by
            cases e : x 0 with
            | false => exact (hl x (cst false) (fun i hi => by rwa [show i=0 by omega])).trans h0
            | true =>
              rw [hl x (flipAt 0 (cst false)) (fun i hi => by rw [show i=0 by omega,e]; rfl),lp,h0]; rfl
          intro x; rw [idg,idg,idg,idg]; rfl
        | succ m =>
          obtain ⟨f,fl,fc,fac⟩ := descend pos hl hc lp dep
          have h := ih m (by omega) fl fc
          intro x; rw [fac,fac,fac,fac]; exact h (phi x)

/-- Sampling at a positive multiple of the clock adds no local symmetries or endomorphisms. -/
theorem rule30_power_centralizer (r k : Nat) (pos : 0 < k) (G : (Int → Bool) → (Int → Bool)) (hs : ShiftCommutes G)
    (hloc : OriginLocal r G) (hc : ∀ x, G (evolOp k x) = evolOp k (G x)) :
    (∀ x i, G x i = false) ∨
      ∃ (d : Int) (t : Nat), d.natAbs + t ≤ r ∧ ∀ x i, G x i = shiftCfg d (evolOp t x) i := by
  have hG : ∀ (x : Int → Bool) (i : Int),
      G x i = trace r G (fun n => x (i - (r : Int) + (n : Int))) := by
    intro x i
    have h1 : G (shiftCfg i x) 0 = G x (0 + i) := hs i x 0
    rw [Int.zero_add] at h1
    refine h1.symm.trans (hloc _ _ (fun j hj1 hj2 => ?_))
    show x (j + i) = x (i - (r : Int) + (((j + (r : Int)).toNat : Nat) : Int))
    exact congrArg x (by omega)
  have ht : AtTime k (trace r G) := by
    apply all_sites; intro y
    let x := emb r y
    have a (n : Nat) : y n = x (-(r:Int) + n) := by
      unfold x emb
      exact congrArg y (by omega)
    have b (i : Nat) : code (trace r G) y i = G x i := by
      rw [hG]; apply congrArg (trace r G); funext j
      rw [shN_apply,a]; exact congrArg x (by omega)
    have l := phiN_evolOp k x y (-(r:Int)) a
    have rr := phiN_evolOp k (G x) (code (trace r G) y) 0
      (fun n => by rw [Int.zero_add]; exact b n) 0
    rw [rr,← hc,hG]; apply congrArg (trace r G); funext j
    rw [l]; exact congrArg (evolOp k x) (by omega)
  rcases centralizer_one_sided (2 * r + 1) (trace r G) (trace_local hloc) (one_tick pos (trace_local hloc) ht)
    with h | ⟨i0, j, hij, h⟩
  · exact Or.inl (fun x i => (hG x i).trans (h _))
  · refine Or.inr ⟨(i0 : Int) + (j : Int) - (r : Int), j, by omega, fun x i => ?_⟩
    have hb := phiN_evolOp j x (fun n => x (i - (r : Int) + (n : Int))) (i - (r : Int)) (fun n => rfl) i0
    refine (hG x i).trans ((h _).trans (hb.trans ?_))
    show evolOp j x (i - (r : Int) + (i0 : Int) + (j : Int)) =
      evolOp j x (i + ((i0 : Int) + (j : Int) - (r : Int)))
    exact congrArg (evolOp j x) (by omega)

/-- A bi-infinite binary configuration. -/
abbrev Row := Int → Bool

private theorem translated_iter (G : Row → Row) (d : Int) (t : Nat)
    (hG : ∀ x i, G x i = shiftCfg d (evolOp t x) i) :
    ∀ (k : Nat) (x : Row), iterOp G k x = shiftCfg ((k:Int)*d) (evolOp (k*t) x)
  | 0, x => by funext i; simp [iterOp,shiftCfg,evolOp]
  | k+1, x => by
    rw [iterOp,translated_iter G d t hG k,funext (hG x),evolOp_shiftCfg,← evolOp_add,
        Nat.succ_mul,Nat.add_comm (k*t),Int.natCast_succ,Int.add_mul,Int.one_mul]
    funext i; unfold shiftCfg; rw [Int.add_assoc]

/-- The k-th roots of a translated n-th power, for positive n and k.
Both coordinates of the space-time displacement must divide exactly. -/
theorem rule30_power_roots (r k n : Nat) (e : Int) (pk : 0 < k) (pn : 0 < n)
    (G : Row → Row) (hs : ShiftCommutes G) (hl : OriginLocal r G) :
    (∀ x, iterOp G k x = shiftCfg e (evolOp n x)) ↔
    ∃ (d : Int) (t : Nat), e = (k:Int)*d ∧ n = k*t ∧ d.natAbs + t ≤ r ∧
      ∀ x i, G x i = shiftCfg d (evolOp t x) i := by
  constructor
  · intro h
    have hc (x : Row) : G (evolOp n x) = evolOp n (G x) := by
      have w := iterOp_comm G k x
      rw [h,h,funext (hs e (evolOp n x))] at w
      funext i
      have b := congrFun w (i-e)
      simpa [shiftCfg] using b
    rcases rule30_power_centralizer r n pn G hs hl hc with z | ⟨d,t,b,v⟩
    · cases k with
      | zero => omega
      | succ k =>
        have w := h delta
        rw [iterOp,← iterOp_comm] at w
        have a := z (iterOp G k delta) ((n:Int)-e)
        rw [w] at a
        simp [shiftCfg,evol_delta_east] at a
    · obtain ⟨a,c⟩ := shift_evol_unique e ((k:Int)*d) n (k*t)
        (fun x i => congrFun ((h x).symm.trans (translated_iter G d t v k x)) i)
      exact ⟨d,t,a,c,b,v⟩
  · rintro ⟨d,t,rfl,rfl,_,v⟩
    exact translated_iter G d t v k

/-! ### Independent inputs -/

private def pulse (p : Int) : Row := shiftCfg (-p) delta

private theorem pulse_eq (p i : Int) : pulse p i = decide (i = p) := by
  simp [pulse,shiftCfg,delta,← Int.sub_eq_add_neg,Int.sub_eq_zero]

private def Active (G : Row → Row) (p : Int) := G (pulse p) 0 = true

private structure Span (G : Row → Row) (l u : Int) : Prop where
  even : ∃ t : Nat, u = l + 2*(t:Int)
  left : Active G l
  right : Active G u
  bounds : ∀ p, Active G p → l ≤ p ∧ p ≤ u
  cover : ∀ x y, (∀ i, l ≤ i → i ≤ u → x i = y i) → G x 0 = G y 0

private theorem impulse_span {G : Row → Row} {d : Int} {t : Nat}
    (h : ∀ x i, G x i = shiftCfg d (evolOp t x) i) : Span G (d-t) (d+t) := by
  have a (p : Int) : G (pulse p) 0 = evolOp t delta (d-p) := by
    rw [h]; simp [pulse,evolOp_shiftCfg,shiftCfg,Int.sub_eq_add_neg]
  refine ⟨⟨t,by omega⟩, ?_, ?_, ?_, ?_⟩
  · unfold Active; rw [a,show d-(d-t)=(t:Int) by omega,evol_delta_east]
  · unfold Active; rw [a,show d-(d+t)= -(t:Int) by omega,evol_delta_west]
  · intro p hp; unfold Active at hp; rw [a] at hp
    apply Classical.byContradiction; intro ne
    rw [evol_delta_outside t (d-p) (by omega)] at hp; contradiction
  · intro x y w; rw [h,h]; simp only [shiftCfg,Int.zero_add]; exact evolOp_local t x y d w

/-- A common spatial translation of the inputs translates the output by the same amount. -/
def JointShift {q : Nat} (H : (Fin q → Row) → Row) : Prop :=
  ∀ (d : Int) X i, H (fun a => shiftCfg d (X a)) i = shiftCfg d (H X) i

/-- A radius bound common to every input. -/
def JointLocal {q : Nat} (r : Nat) (H : (Fin q → Row) → Row) : Prop :=
  ∀ X Y, (∀ a (j : Int), -(r:Int) ≤ j → j ≤ (r:Int) → X a j = Y a j) → H X 0 = H Y 0

/-- Run the same clock on all inputs. -/
def JointTime {q : Nat} (k : Nat) (H : (Fin q → Row) → Row) : Prop :=
  ∀ X, H (fun a => evolOp k (X a)) = evolOp k (H X)

private def pack {q : Nat} (H : (Fin q → Row) → Row) (D : Fin q → Int) (x : Row) :=
  H (fun a => shiftCfg (D a) x)

private theorem pack_law {r k q : Nat} (pos : 0 < k) {H : (Fin q → Row) → Row}
    (hs : JointShift H) (hl : JointLocal r H) (hc : JointTime k H)
    (D : Fin q → Int) (B : Nat) (hb : ∀ a, 0 ≤ D a ∧ D a ≤ B) :
    (∀ x i, pack H D x i = false) ∨
    ∃ (d : Int) (t : Nat), d.natAbs + t ≤ r+B ∧ ∀ x i, pack H D x i = shiftCfg d (evolOp t x) i := by
  apply rule30_power_centralizer (r+B) k pos
  · intro e x i
    unfold pack; rw [← hs]
    have eq (a : Fin q) : shiftCfg (D a) (shiftCfg e x) = shiftCfg e (shiftCfg (D a) x) := by
      funext j; unfold shiftCfg; exact congrArg x (by omega)
    simp only [eq]
  · intro x y h
    apply hl; intro a j lo hi
    have := hb a
    exact h (j+D a) (by omega) (by omega)
  · intro x; unfold pack; rw [← hc]; simp only [evolOp_shiftCfg]

private def offset (r : Nat) {q : Nat} (a : Fin q) : Int := ↑((2*r+2)*a.val)

private theorem gap (r : Nat) {q : Nat} {a b : Fin q} (ne : a ≠ b) :
    offset r a + 2*(r:Int) + 1 < offset r b ∨ offset r b + 2*(r:Int) + 1 < offset r a := by
  have lt (x y : Fin q) (h : x.val < y.val) : offset r x + 2*(r:Int) + 1 < offset r y := by
    have c := Nat.mul_le_mul_left (2*r+2) (show x.val+1 ≤ y.val from h)
    rw [Nat.mul_succ] at c; unfold offset; omega
  rcases Nat.lt_or_gt_of_ne (fun h => ne (Fin.ext h)) with h|h
  · exact Or.inl (lt a b h)
  · exact Or.inr (lt b a h)

private theorem bound (r : Nat) {q : Nat} (a : Fin q) :
    0 ≤ offset r a ∧ offset r a ≤ ((2*r+2)*q : Nat) := by
  have c := Nat.mul_le_mul_left (2*r+2) (Nat.le_of_lt a.isLt)
  unfold offset; omega

private def Inside (r : Nat) (c p : Int) : Prop := c-r ≤ p ∧ p ≤ c+r

private noncomputable def encode {q : Nat} (r : Nat) (X : Fin q → Row) (p : Int) : Bool :=
  open Classical in
  if h : ∃ a : Fin q, Inside r (offset r a) p then X h.choose (p-offset r h.choose) else false

private theorem read_back {q : Nat} {r : Nat} (X : Fin q → Row) (a : Fin q) (p : Int)
    (hp : Inside r (offset r a) p) : encode r X p = X a (p-offset r a) := by
  have h : ∃ b : Fin q, Inside r (offset r b) p := ⟨a,hp⟩
  have only (b : Fin q) (u : Inside r (offset r b) p) : b = a := by
    apply Classical.byContradiction; intro ne
    have v := gap r ne
    unfold Inside at u hp; omega
  unfold encode; rw [dite_eq_left h,only _ h.choose_spec]

private theorem locate {r q : Nat} {H : (Fin q → Row) → Row} (hl : JointLocal r H)
    (zero : H (fun _ _ => false) 0 = false) (D : Fin q → Int)
    (p : Int) (hp : Active (pack H D) p) : ∃ a, Inside r (D a) p := by
  apply Classical.byContradiction; intro ne
  unfold Active pack at hp
  have e : H (fun a => shiftCfg (D a) (pulse p)) 0 = H (fun _ _ => false) 0 := by
    apply hl; intro a i lo hi
    have b : ¬Inside r (D a) p := fun h => ne ⟨a,h⟩
    unfold Inside at b
    simp [shiftCfg,pulse_eq,show i+D a ≠ p by omega]
  rw [e,zero] at hp; contradiction

/-- Move any subset of the disjoint windows one cell to the right. An impulse inside a
window moves with that window. None of the other windows can see it before or after. -/
private theorem move {r q : Nat} {H : (Fin q → Row) → Row} (hl : JointLocal r H)
    (v : Fin q → Int) (hv : ∀ a, 0 ≤ v a ∧ v a ≤ 1) (a : Fin q) (p : Int)
    (hp : Inside r (offset r a) p) :
    pack H (fun b => offset r b + v b) (pulse (p+v a)) 0 = pack H (offset r) (pulse p) 0 := by
  apply hl; intro b i lo hi
  unfold shiftCfg; rw [pulse_eq,pulse_eq]
  by_cases e : a = b
  · subst b; rw [← Int.add_assoc]; simp
  · have g := gap r e
    have ha := hv a; have hb := hv b
    unfold Inside at hp
    simp [show i+(offset r b+v b) ≠ p+v a by omega,show i+offset r b ≠ p by omega]

private theorem same_window {r k q : Nat} (pos : 0 < k) {H : (Fin q → Row) → Row}
    (hs : JointShift H) (hl : JointLocal r H) (hc : JointTime k H)
    (zero : H (fun _ _ => false) 0 = false)
    {l u : Int} (s : Span (pack H (offset r)) l u) :
    ∃ a : Fin q, Inside r (offset r a) l ∧ Inside r (offset r a) u := by
  obtain ⟨a,ha⟩ := locate hl zero _ l s.left
  obtain ⟨b,hb⟩ := locate hl zero _ u s.right
  by_cases e : a = b
  · subst b; exact ⟨a,ha,hb⟩
  let v (c : Fin q) : Int := if c = b then 1 else 0
  have va : v a = 0 := by simp [v,e]
  have vb : v b = 1 := by simp [v]
  have hv (c : Fin q) : 0 ≤ v c ∧ v c ≤ 1 := by unfold v; split <;> decide
  let E (c : Fin q) := offset r c + v c
  have L : Active (pack H E) l := by
    have w := move hl v hv a l ha
    rw [va,Int.add_zero] at w
    exact w.trans s.left
  have U : Active (pack H E) (u+1) := by
    have w := move hl v hv b u hb
    rw [vb] at w; exact w.trans s.right
  have limits (p : Int) (hp : Active (pack H E) p) : l ≤ p ∧ p ≤ u+1 := by
    obtain ⟨c,w⟩ := locate hl zero E p hp
    have bnd := hv c
    have z := move hl v hv c (p-v c) (by unfold Inside E at w; unfold Inside; omega)
    rw [Int.sub_add_cancel] at z
    have h := s.bounds (p-v c) (z.symm.trans hp)
    omega
  have hbnd (c : Fin q) : 0 ≤ E c ∧ E c ≤ (((2*r+2)*q+1 : Nat) : Int) := by
    have := bound r c; have := hv c; unfold E; omega
  rcases pack_law pos hs hl hc E _ hbnd with z | ⟨d,t,_,w⟩
  · have h := (z (pulse l) 0).symm.trans L; contradiction
  · have s' := impulse_span w
    have i := limits _ s'.left
    have j := limits _ s'.right
    have m := s'.bounds _ L
    have n := s'.bounds _ U
    obtain ⟨t',h⟩ := s.even
    omega

/-- **All finite-arity local operations at any sampling time.** If a sliding block operation
on independent inputs intertwines k simultaneous ticks with k output ticks, for any positive k,
it is white or it reads a single fixed input, shifted and evolved. The radius bound is exact. -/
theorem rule30_local_operations {q r k : Nat} (pos : 0 < k) (H : (Fin q → Row) → Row)
    (hs : JointShift H) (hl : JointLocal r H) (hc : JointTime k H) :
    (∀ X i, H X i = false) ∨
    ∃ (a : Fin q) (d : Int) (t : Nat), d.natAbs + t ≤ r ∧
      ∀ X i, H X i = shiftCfg d (evolOp t (X a)) i := by
  have at_site (X : Fin q → Row) (i : Int) : H X i = H (fun a => shiftCfg i (X a)) 0 := by
    rw [hs]; simp [shiftCfg]
  have recover (X : Fin q → Row) : H X 0 = pack H (offset r) (encode r X) 0 := by
    apply hl; intro a j lo hi; unfold shiftCfg
    rw [read_back X a _ (by unfold Inside; omega),Int.add_sub_cancel]
  rcases pack_law pos hs hl hc (offset r) _ (bound r) with z | ⟨d,t,_,w⟩
  · left; intro X i; rw [at_site,recover,z]
  have s := impulse_span w
  have white (n : Nat) : evolOp n (fun _ => false) = fun _ => false := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  have zero : H (fun _ _ => false) 0 = false := by
    have e := w (fun _ => false) 0; rw [white] at e; exact e
  obtain ⟨a,ha,hb⟩ := same_window pos hs hl hc zero s
  have diag (X : Fin q → Row) : H X 0 = H (fun _ => X a) 0 := by
    rw [recover,recover]
    apply s.cover; intro i lo hi
    have h : Inside r (offset r a) i := by unfold Inside at *; omega
    rw [read_back X a i h,read_back (fun _ => X a) a i h]
  have at_diag (X : Fin q → Row) (i : Int) : H X i = pack H (fun _ => 0) (X a) i := by
    rw [at_site,diag]
    change H (fun _ => shiftCfg i (X a)) 0 = H (fun _ => shiftCfg 0 (X a)) i
    have h : shiftCfg 0 (X a) = X a := by funext j; simp [shiftCfg]
    rw [h,hs]; simp [shiftCfg]
  rcases pack_law pos hs hl hc (fun _ => 0) 0 (by simp) with z | ⟨d',t',b,v⟩
  · left; intro X i; rw [at_diag,z]
  · exact Or.inr ⟨a,d',t',b,fun X i => (at_diag X i).trans (v _ i)⟩

/-! ### Roots of direct products -/

/-- Apply a local operation with q outputs repeatedly. -/
def repeatRows {q : Nat} (A : (Fin q → Row) → Fin q → Row) :
    Nat → (Fin q → Row) → Fin q → Row
  | 0, X => X
  | m+1, X => A (repeatRows A m X)

private theorem commute_rows {q : Nat} (A : (Fin q → Row) → Fin q → Row)
    (m : Nat) (X : Fin q → Row) : repeatRows A m (A X) = A (repeatRows A m X) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatRows,ih]; rfl

/-- Each output is a local operation on the q inputs with a common finite radius. -/
def OnRows {q : Nat} (A : (Fin q → Row) → Fin q → Row) : Prop :=
  ∃ r, ∀ a, JointShift (fun X => A X a) ∧ JointLocal r (fun X => A X a)

private def route {q : Nat} (f : Fin q → Fin q) : Nat → Fin q → Fin q
  | 0, a => a
  | m+1, a => route f m (f a)

private def cost {q : Nat} (f : Fin q → Fin q) (t : Fin q → Nat) : Nat → Fin q → Nat
  | 0, _ => 0
  | m+1, a => t a + cost f t m (f a)

private theorem follow {q : Nat} {A : (Fin q → Row) → Fin q → Row}
    (f : Fin q → Fin q) (d : Fin q → Int) (t : Fin q → Nat)
    (h : ∀ a X, A X a = shiftCfg (d a) (evolOp (t a) (X (f a)))) :
    ∀ m : Nat, ∃ D : Fin q → Int, ∀ a X,
      repeatRows A m X a = shiftCfg (D a) (evolOp (cost f t m a) (X (route f m a)))
  | 0 => ⟨fun _ => 0, fun a X => by funext i; simp [repeatRows,shiftCfg,cost,evolOp,route]⟩
  | m+1 => by
    obtain ⟨D,ih⟩ := follow f d t h m
    refine ⟨fun a => d a + D (f a), fun a X => ?_⟩
    rw [repeatRows,h,ih,evolOp_shiftCfg,← evolOp_add,route,cost,Nat.add_comm (t a)]
    funext i; unfold shiftCfg; rw [Int.add_assoc]

private theorem full_cycle {q m : Nat} (f : Fin q → Fin q)
    (h : ∀ a, route f (m+1) a = a) :
    List.Perm ((List.finRange q).map f) (List.finRange q) := by
  have rot (a : Fin q) (j : Nat) : route f j (f a) = f (route f j a) := by
    induction j generalizing a with
    | zero => rfl
    | succ j ih => exact ih (f a)
  have inv (a : Fin q) : route f m (f a) = a := h a
  have inj (a b : Fin q) (e : f a = f b) : a = b := (inv a).symm.trans
      ((congrArg (route f m) e).trans (inv b))
  have nd : ((List.finRange q).map f).Nodup := by
    unfold List.Nodup; rw [List.pairwise_map]
    exact (List.nodup_finRange q).imp (fun {a b} hne eq => hne (inj a b eq))
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange q)).mpr
  intro a; simp only [List.mem_map,List.mem_finRange,true_and,iff_true]
  exact ⟨route f m a,(rot a m).symm.trans (inv a)⟩

private def total {q : Nat} (t : Fin q → Nat) := ((List.finRange q).map t).sum

private theorem total_cost {q : Nat} (f : Fin q → Fin q) (t : Fin q → Nat)
    (hf : List.Perm ((List.finRange q).map f) (List.finRange q)) (k : Nat) :
    total (cost f t k) = k * total t := by
  have add (u : Fin q → Nat) (l : List (Fin q)) :
      (l.map (fun a => t a + u (f a))).sum = (l.map t).sum + ((l.map f).map u).sum := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  induction k with
  | zero => simp [total,show cost f t 0 = fun _ => 0 by rfl,List.map_const',List.sum_replicate_nat]
  | succ k ih =>
    have eq : cost f t (k+1) = fun a => t a + cost f t k (f a) := by rfl
    unfold total at *
    rw [eq,add,(hf.map (cost f t k)).sum_nat,ih,Nat.succ_mul,Nat.add_comm]

private theorem necessary {q k n : Nat} (pk : 0 < k) (pn : 0 < n)
    (A : (Fin q → Row) → Fin q → Row) (ha : OnRows A)
    (h : ∀ X a, repeatRows A k X a = evolOp n (X a)) : k ∣ q*n := by
  obtain ⟨r,hw⟩ := ha
  cases k with
  | zero => omega
  | succ m =>
    have wire (a : Fin q) : ∃ (b : Fin q) (d : Int) (t : Nat),
        ∀ X, A X a = shiftCfg d (evolOp t (X b)) := by
      have hc : JointTime n (fun X => A X a) := by
        intro X
        have e : (fun b => evolOp n (X b)) = repeatRows A (m+1) X := (funext (h X)).symm
        rw [e]; exact (congrFun (commute_rows A (m+1) X).symm a).trans (h (A X) a)
      rcases rule30_local_operations pn _ (hw a).1 (hw a).2 hc with z | ⟨b,d,t,_,w⟩
      · have e := congrFun (h (fun _ => delta) a) (n:Int)
        rw [repeatRows,z,evol_delta_east] at e; contradiction
      · exact ⟨b,d,t,fun X => funext (w X)⟩
    let f := fun a => (wire a).choose
    let d := fun a => (wire a).choose_spec.choose
    let t := fun a => (wire a).choose_spec.choose_spec.choose
    obtain ⟨D,paths⟩ := follow (A:=A) f d t
      (fun a => (wire a).choose_spec.choose_spec.choose_spec) (m+1)
    have hf (a : Fin q) : route f (m+1) a = a := by
      apply Classical.byContradiction; intro ne
      let X := fun b => if b = a then delta else (fun _ => false : Row)
      have white (j : Nat) : evolOp j (fun _ => false) = fun _ => false := by
        induction j with
        | zero => rfl
        | succ j ih => exact ih
      have e := (paths a X).symm.trans (h X a)
      have g := congrFun e (n:Int)
      simp [X,ne,white,shiftCfg,evol_delta_east] at g
    have ht (a : Fin q) : cost f t (m+1) a = n := by
      apply (shift_evol_unique (D a) 0 _ _ ?_).2
      intro x i
      have e := (paths a (fun _ => x)).symm.trans (h (fun _ => x) a)
      rw [e]; simp [shiftCfg]
    have z := total_cost f t (full_cycle f hf) (m+1)
    rw [funext ht] at z
    exact ⟨total t,by simpa [total,List.map_const',List.sum_replicate_nat] using z⟩

/-- A step of size M around q tracks. Each wrap advances the Rule 30 clock by one. -/
private def rotateRows (q M : Nat) (X : Fin q → Row) (a : Fin q) : Row :=
  evolOp ((a.val + M) / q) (X ⟨(a.val + M) % q, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩)

private theorem rotate_local (q M : Nat) : OnRows (rotateRows q M) := by
  refine ⟨q+M, fun a => ⟨?_,?_⟩⟩
  · intro d X i; simp only [rotateRows,evolOp_shiftCfg]
  · intro X Y w; unfold rotateRows
    apply evolOp_local; intro j lo hi
    have h := Nat.div_le_self (a.val+M) q
    exact w _ _ (by omega) (by omega)

private theorem rotate_power (q M k : Nat) (a : Fin q) (X : Fin q → Row) :
    ∃ (t : Nat) (b : Fin q), q*t+b.val = a.val+k*M ∧
      repeatRows (rotateRows q M) k X a = evolOp t (X b) := by
  induction k generalizing a with
  | zero => exact ⟨0,a,by simp,rfl⟩
  | succ k ih =>
    let c : Fin q := ⟨(a.val+M)%q,Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
    obtain ⟨t,b,v,h⟩ := ih c
    refine ⟨t+(a.val+M)/q,b,?_,?_⟩
    · have w := Nat.mod_add_div (a.val+M) q
      change q*t + b.val = (a.val+M)%q+k*M at v
      rw [Nat.mul_add,Nat.succ_mul]; omega
    · rw [repeatRows]; unfold rotateRows at *
      rw [h,evolOp_add]

/-- **Exact root criterion on parallel copies.** On q independent rows, one cellular
automaton can implement n ticks of Rule 30 in k identical steps exactly when k divides q*n.
The unknown automaton can use all rows at once and has no prescribed radius. -/
theorem rule30_parallel_roots (q k n : Nat) (pk : 0 < k) (pn : 0 < n) :
    (∃ A : (Fin q → Row) → Fin q → Row, OnRows A ∧
      ∀ X a, repeatRows A k X a = evolOp n (X a)) ↔ k ∣ q*n := by
  constructor
  · rintro ⟨A,ha,h⟩; exact necessary pk pn A ha h
  · rintro ⟨M,eq⟩
    refine ⟨rotateRows q M,rotate_local q M,fun X a => ?_⟩
    obtain ⟨t,b,v,h⟩ := rotate_power q M k a X
    rw [← eq] at v
    have tn : t = n := by
      rcases Nat.lt_trichotomy t n with lt|e|gt
      · have w := Nat.mul_le_mul_left q (show t+1 ≤ n from lt)
        rw [Nat.mul_succ] at w; omega
      · exact e
      · have w := Nat.mul_le_mul_left q (show n+1 ≤ t from gt)
        rw [Nat.mul_succ] at w; omega
    subst t
    have ba : b = a := Fin.ext (by omega)
    rw [h,ba]

end Ruliology.CellularAutomata.Rule30LocalOperations
