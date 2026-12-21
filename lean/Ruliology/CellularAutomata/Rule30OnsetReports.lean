module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30ClockEntry

/-!
# Exterior reports detect the exact onset of a period

Read three cells beside the centre of any Rule 30 history: `L` at `-2`, `W` at `-1` and `E` at `+1`.
At tick `t` they make a report: if `E` is white it gives `C t XOR C (t+1)` as `W`, and if `E` is black
it gives `C t XOR C (t+2)` as `L XOR NOT W` (`read`). A window of `n` reports from `s` *fits* period
`p` if some `p`-periodic trial sequence passes all of them. Each window may choose its own trial,
in either colour orientation.

* For odd `p` and **every** initial row, every window of `p+1` reports from `s` on fits exactly
  when the centre has period `p` from `s` (`odd_iff`). For `p = 1` one report suffices (`one_iff`).
* For any `p`, if the centre is not eventually white, every window of `p+2` reports fits exactly
  when the centre has period `p` from `s` (`local_iff`).
* These are optimal. For even `p` a white centre tail lets every window of every length fit one
  tick too early (`white_needed`). For even `p ≥ 2` windows of `p+1` reports, and for odd
  `p ≥ 3` windows of `p` reports, can all fit one tick early on a row whose centre is not
  eventually white (`sharp_even`, `sharp_odd`).
* If the centre is not eventually white, then at a last wrong tick no positive phase shift brings
  back all reports of the failed window, even with a separate turn for each report (`missing`).
  If the column `+1` is not eventually black, a trial that passes every report from `s` differs
  from the centre by a constant (`two`).

For the single seed both conditions hold (`seed_white`, `seed_east`), so Problem 1 holds exactly
when for every `p > 0` a window of `p+2` reports fails arbitrarily late (`criterion`). At the seed
`Clock` is `Rule30ClockEntry.Center` (`seed_clock_iff`).

The proof of `local_iff` counts black cells in a moving window of length `p`. A fitting window can
hide a lost black cell at lag `p` but never a gained one (`onlyLoss`), so the count settles
(`settle`). At a last wrong tick the reports force the east black and the centre white for a
whole period (`last`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OnsetReports

open Rule30Jen Rule30Realization

section Reports
variable (x : Int → Bool)

/-- The centre of the history from `x`. -/
abbrev C (t : Nat) : Bool := evol x t 0
/-- The cell just west of the centre. -/
abbrev W (t : Nat) : Bool := evol x t (-1)
/-- The cell two sites west of the centre. -/
abbrev L (t : Nat) : Bool := evol x t (-2)
/-- The cell just east of the centre. -/
abbrev E (t : Nat) : Bool := evol x t 1

/-- The tick a report compares with: one ahead under a white east, two under a black one. -/
def dest (t : Nat) : Nat := if E x t then t+2 else t+1
/-- The reported parity, read without the centre. -/
def bit (t : Nat) : Bool := if E x t then L x t ^^ !W x t else W x t
/-- A trial passes the report at `t`. -/
def Pass (a : Nat → Bool) (t : Nat) : Prop := (a t ^^ a (dest x t)) = bit x t
/-- The difference between the centre and a trial. -/
def err (a : Nat → Bool) (t : Nat) : Bool := C x t ^^ a t
/-- The centre has period `p` from `s`. -/
def Clock (s p : Nat) : Prop := ∀ t, s ≤ t → C x (t+p) = C x t
/-- Some `p`-periodic trial passes the `n` reports at ticks `s` through `s+n-1`. -/
def Fits (n s p : Nat) : Prop :=
  ∃ a : Nat → Bool, (∀ t, s ≤ t → a (t+p) = a t) ∧ ∀ t, s ≤ t → t < s+n → Pass x a t
/-- The centre is eventually white. -/
def WhiteTail : Prop := ∃ T, ∀ t, T ≤ t → C x t = false
/-- The column `+1` is eventually black. -/
def BlackEast : Prop := ∃ T, ∀ t, T ≤ t → E x t = true

end Reports

variable {x : Int → Bool}

private theorem table (l w c e f : Bool) :
    (c ^^ (if e then rule (rule l w c) (rule w c e) (rule c e f) else rule w c e)) =
      (if e then l ^^ !w else w) := by
  cases l <;> cases w <;> cases c <;> cases e <;> cases f <;> rfl

/-- The report is the parity of the centre at its two ends. -/
theorem read (t : Nat) : (C x t ^^ C x (dest x t)) = bit x t := by
  have h := table (L x t) (W x t) (C x t) (E x t) (evol x t 2)
  have d : C x (dest x t) = if E x t then C x (t+2) else C x (t+1) := by
    unfold dest
    split <;> rfl
  rw [d]
  exact h

theorem transfer (a : Nat → Bool) (t : Nat) : Pass x a t ↔ err x a t = err x a (dest x t) := by
  unfold Pass err
  rw [← read]
  cases a t <;> cases a (dest x t) <;> cases C x t <;> cases C x (dest x t) <;> decide

theorem fall {t : Nat} (e : E x t = true) (f : E x (t+1) = true) : C x t = false := by
  have h : E x (t+1) = rule (C x t) (E x t) (evol x t 2) := rfl
  rw [f,e] at h
  revert h
  cases C x t <;> cases evol x t 2 <;> decide

/-- Once two consecutive errors differ, a passing report must jump two ticks. -/
theorem split {a : Nat → Bool} {s : Nat} (start : err x a s ≠ err x a (s+1)) (pass : Pass x a s) :
    E x s = true ∧ err x a (s+1) ≠ err x a (s+2) := by
  have h := (transfer a s).mp pass
  unfold dest at h
  cases e : E x s
  · rw [e] at h
    exact False.elim (start h)
  · rw [e] at h
    exact ⟨rfl, fun eq => start (h.trans eq.symm)⟩

theorem stretch {a : Nat → Bool} {s n : Nat} (start : err x a s ≠ err x a (s+1))
    (pass : ∀ t, s ≤ t → t ≤ n → Pass x a t) (le : s ≤ n) :
    E x n = true ∧ err x a n ≠ err x a (n+1) := by
  induction le with
  | refl => exact ⟨(split start (pass s (Nat.le_refl _) (Nat.le_refl _))).1,start⟩
  | @step n hn ih =>
    have u := (split (ih (fun t l r => pass t l (by omega))).2 (pass n hn (by omega))).2
    exact ⟨(split u (pass (n+1) (Nat.le.step hn) (Nat.le_refl _))).1,u⟩

theorem across {a : Nat → Bool} {i j : Nat} (le : i ≤ j) (ne : err x a i ≠ err x a j) :
    ∃ t, i ≤ t ∧ t < j ∧ err x a t ≠ err x a (t+1) := by
  induction le with
  | refl => exact False.elim (ne rfl)
  | @step j hj ih =>
    by_cases e : err x a j = err x a (j+1)
    · obtain ⟨t,l,r,d⟩ := ih (fun w => ne (w.trans e))
      exact ⟨t,l,by omega,d⟩
    · exact ⟨j,hj,by omega,e⟩

/-- Unless the column `+1` is eventually black, the only trials passing a whole tail are the
centre and its colour reversal. -/
theorem two (east : ¬ BlackEast x) {a : Nat → Bool} {s : Nat} :
    (∀ t, s ≤ t → Pass x a t) ↔ ∀ t, s ≤ t → err x a t = err x a s := by
  constructor
  · intro h t ht
    induction ht with
    | refl => rfl
    | @step t ht ih =>
      apply Eq.trans _ ih
      apply Eq.symm
      apply Classical.byContradiction
      intro ne
      exact east ⟨t,fun n hn => (stretch ne (fun i l _ => h i (Nat.le_trans ht l)) hn).1⟩
  · intro h t ht
    apply (transfer a t).mpr
    rw [h t ht, h (dest x t) (by unfold dest; split <;> omega)]

/-- The centre itself passes every report. -/
theorem clock_fits {s p : Nat} (cl : Clock x s p) (n : Nat) : ∀ t, s ≤ t → Fits x n t p :=
  fun _ ht => ⟨C x,fun i hi => cl i (by omega),fun i _ _ => read i⟩

/-- A white-to-black change at lag `p` is a local obstruction. -/
theorem onlyLoss {s p : Nat} (fits : Fits x (p+2) s p) (miss : C x (s+p) ≠ C x s) :
    C x (s+p) = false := by
  obtain ⟨a,clock,pass⟩ := fits
  have ne : err x a s ≠ err x a (s+p) := by
    unfold err
    rw [clock _ (Nat.le_refl _)]
    exact fun h => miss (Bool.xor_left_inj.mp h.symm)
  obtain ⟨t,l,r,d⟩ := across (by omega) ne
  exact fall (stretch d (fun i u v => pass i (by omega) (by omega)) (by omega : t ≤ s+p)).1
    (stretch d (fun i u v => pass i (by omega) (by omega)) (by omega : t ≤ s+p+1)).1

/-- At a last wrong tick a fitting window would force a white centre tail. -/
theorem last (white : ¬ WhiteTail x) {s p : Nat} (hp : 0 < p) (cl : Clock x (s+1) p)
    (bad : C x (s+p) ≠ C x s) : ¬ Fits x (p+2) s p := by
  rintro ⟨a,clock,pass⟩
  have same (i) (hi : s+1 ≤ i) : err x a (i+p) = err x a i := by
    unfold err
    rw [cl _ hi, clock _ (by omega)]
  have branch : err x a (s+1) ≠ err x a (s+2) := by
    intro e
    have start := (transfer a s).mp (pass s (Nat.le_refl _) (by omega))
    have stop := (transfer a (s+p)).mp (pass (s+p) (by omega) (by omega))
    have link : err x a s = err x a (s+p) := by
      rw [start,stop]
      unfold dest
      rw [show s+p+2=s+2+p by omega,show s+p+1=s+1+p by omega]
      split <;> split <;> rw [same _ (by omega)] <;> first | exact e | exact e.symm | rfl
    unfold err at link
    rw [clock s (Nat.le_refl _)] at link
    exact bad (Bool.xor_left_inj.mp link.symm)
  have east (i) (lo : s+1 ≤ i) (hi : i ≤ s+p+1) : E x i = true :=
    (stretch branch (fun j l r => pass j (by omega) (by omega)) lo).1
  apply white
  refine ⟨s+1,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h : n ≤ s+p
    · exact fall (east n hn (by omega)) (east (n+1) (by omega) (by omega))
    rw [show n = n-p+p by omega, cl _ (by omega)]
    exact ih (n-p) (by omega) (by omega)

/-- Black cells among the `n` letters of `f` from `a`. -/
def ones (f : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ones f a n + (if f (a+n) then 1 else 0)

private theorem countShift (f : Nat → Bool) (s : Nat) : ∀ p : Nat,
    ones f (s+1) p + (if f s then 1 else 0) = ones f s p + (if f (s+p) then 1 else 0)
  | 0 => by simp [ones]
  | p+1 => by
    have h := countShift f s p
    simp only [ones]
    rw [show s+1+p=s+(p+1) by omega]
    generalize ones f (s+1) p = u at h ⊢
    generalize ones f s p = v at h ⊢
    generalize (if f s then 1 else 0) = a at h ⊢
    generalize (if f (s+p) then 1 else 0) = b at h ⊢
    omega

private theorem cost {f : Nat → Bool} {s p : Nat} (g : f (s+p) ≠ f s → f (s+p) = false) :
    ones f (s+1) p ≤ ones f s p ∧ (f (s+p) ≠ f s → ones f (s+1) p < ones f s p) := by
  have h := countShift f s p
  by_cases e : f (s+p) = f s
  · rw [e] at h
    exact ⟨by omega,fun bad => False.elim (bad e)⟩
  have z := g e
  have one : f s = true := by
    rw [z] at e
    cases u : f s <;> simp [u] at e ⊢
  rw [z,one] at h
  simp at h
  exact ⟨by omega,fun _ => by omega⟩

/-- If no lag-`p` comparison from `s` gains a black cell, the centre settles into period `p`. -/
theorem settle {s p : Nat} (good : ∀ t, s ≤ t → C x (t+p) ≠ C x t → C x (t+p) = false) :
    ∃ k, s ≤ k ∧ Clock x k p := by
  suffices ∀ n t, s ≤ t → ones (C x) t p = n → ∃ k, s ≤ k ∧ Clock x k p from
    this _ s (Nat.le_refl _) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t ht h
    by_cases later : ∃ j, t ≤ j ∧ C x (j+p) ≠ C x j
    · obtain ⟨j,hj,ne⟩ := later
      have mono : ∀ u, t ≤ u → ones (C x) u p ≤ n := by
        intro u hu
        induction hu with
        | refl => exact Nat.le_of_eq h
        | @step v hv prev => exact Nat.le_trans (cost (good v (Nat.le_trans ht hv))).1 prev
      have lt := (cost (good j (by omega))).2 ne
      exact ih _ (Nat.lt_of_lt_of_le lt (mono j hj)) (j+1) (by omega) rfl
    · exact ⟨t,ht,fun i hi => Classical.byContradiction fun ne => later ⟨i,hi,ne⟩⟩

/-- Unless the centre is eventually white, every window of `p+2` reports
from `s` on fits a `p`-periodic trial, each its own, exactly when the centre has period `p` from
`s`. -/
theorem local_iff (white : ¬ WhiteTail x) (s p : Nat) (hp : 0 < p) :
    (∀ t, s ≤ t → Fits x (p+2) t p) ↔ Clock x s p := by
  constructor
  · intro good
    obtain ⟨k,le,cl⟩ := settle (s := s) (fun t ht => onlyLoss (good t ht))
    induction le with
    | refl => exact cl
    | @step j hj ih =>
      apply ih
      intro t ht
      by_cases h : t = j
      · subst t
        exact Classical.byContradiction fun ne => last white hp cl ne (good j hj)
      exact cl _ (by omega)
  · exact fun h => clock_fits h _

/-! ### Odd periods need one report fewer and no condition on the row -/

theorem ends {s p : Nat} (f : Fits x (p+1) s p) (miss : C x (s+p) ≠ C x s) :
    E x (s+p-1) = true ∧ E x (s+p) = true := by
  obtain ⟨a,h,ok⟩ := f
  have ne : err x a s ≠ err x a (s+p) := by
    unfold err
    rw [h _ (Nat.le_refl _)]
    exact fun w => miss (Bool.xor_left_inj.mp w.symm)
  obtain ⟨t,l,r,d⟩ := across (by omega) ne
  exact ⟨(stretch d (fun i u v => ok i (by omega) (by omega)) (by omega : t ≤ s+p-1)).1,
    (stretch d (fun i u v => ok i (by omega) (by omega)) (by omega : t ≤ s+p)).1⟩

private theorem toggle {f : Nat → Bool} {s m : Nat} (dif : ∀ j, j < m → f (s+j) ≠ f (s+j+1)) :
    f (s+m) = (f s ^^ decide (m%2=1)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => dif j (by omega))
    have ne := dif n (by omega)
    rw [← Nat.add_assoc]
    rw [prev] at ne
    by_cases k : n%2=1
    · have k' : (n+1)%2 ≠ 1 := by omega
      simp [k,k'] at ne ⊢
      revert ne
      cases f s <;> cases f (s+n+1) <;> decide
    · have k' : (n+1)%2=1 := by omega
      simp [k,k'] at ne ⊢
      revert ne
      cases f s <;> cases f (s+n+1) <;> decide

/-- A short window hides a lag failure followed by two agreements only at even lag. -/
theorem exception {s p : Nat} (f : Fits x (p+1) s p) (miss : C x (s+p) ≠ C x s)
    (one : C x (s+1+p) = C x (s+1)) (two' : C x (s+2+p) = C x (s+2)) : p%2 = 0 := by
  obtain ⟨a,h,ok⟩ := f
  have eq1 : err x a (s+1+p) = err x a (s+1) := by
    unfold err
    rw [one,h _ (by omega)]
  have eq2 : err x a (s+2+p) = err x a (s+2) := by
    unfold err
    rw [two',h _ (by omega)]
  have branch : err x a (s+1) ≠ err x a (s+2) := by
    intro e
    have link : err x a s = err x a (s+p) := by
      rw [(transfer a s).mp (ok _ (Nat.le_refl _) (by omega)),
        (transfer a (s+p)).mp (ok _ (by omega) (by omega))]
      unfold dest
      rw [show s+p+2=s+2+p by omega,show s+p+1=s+1+p by omega]
      split <;> split <;> simp only [eq1,eq2,e]
    unfold err at link
    rw [h s (Nat.le_refl _)] at link
    exact miss (Bool.xor_left_inj.mp link.symm)
  have alt := toggle (s := s+1) (m := p) (f := err x a)
    (fun j hj => (stretch branch (fun i u v => ok i (by omega) (by omega))
      (show s+1 ≤ s+1+j by omega)).2)
  rw [eq1] at alt
  by_cases e : p%2=1
  · exfalso
    rw [e] at alt
    revert alt
    cases err x a (s+1) <;> decide
  omega

/-- For every initial row, every window of `p+1` reports from `s` on fits exactly
when the centre has period `p` from `s`. -/
theorem odd_iff (s p : Nat) (odd : p%2=1) :
    (∀ t, s ≤ t → Fits x (p+1) t p) ↔ Clock x s p := by
  constructor
  · intro good
    have loss (t) (ht : s ≤ t) (miss : C x (t+p) ≠ C x t) : C x (t+p)=false := by
      have b := (ends (good t ht) miss).2
      apply fall b
      by_cases v : C x (t+1+p) = C x (t+1)
      · by_cases w : C x (t+2+p) = C x (t+2)
        · have := exception (good t ht) miss v w
          omega
        rw [show t+p+1=t+2+p-1 by omega]
        exact (ends (good (t+2) (by omega)) w).1
      rw [show t+p+1=t+1+p by omega]
      exact (ends (good (t+1) (by omega)) v).2
    obtain ⟨k,le,cl⟩ := settle loss
    induction le with
    | refl => exact cl
    | @step j hj ih =>
      apply ih
      intro t ht
      by_cases e : t = j
      · subst t
        apply Classical.byContradiction
        intro ne
        have := exception (good j hj) ne (cl _ (by omega)) (cl _ (by omega))
        omega
      exact cl _ (by omega)
  · exact fun h => clock_fits h _

/-- For every initial row a single report per window suffices. -/
theorem one_iff (s : Nat) : (∀ t, s ≤ t → Fits x 1 t 1) ↔ Clock x s 1 := by
  constructor
  · intro good
    have zero (t) (ht : s ≤ t) : bit x t = false := by
      obtain ⟨a,h,ok⟩ := good t ht
      have pass := ok t (Nat.le_refl _) (by omega)
      unfold Pass at pass
      have c : a (dest x t) = a t := by
        unfold dest
        split
        · rw [h _ (by omega), h _ (Nat.le_refl _)]
        · exact h _ (Nat.le_refl _)
      rw [c] at pass
      rw [← pass]
      cases a t <;> rfl
    let k : Nat → Bool := fun _ => false
    have passes (t) (ht : s ≤ t) : Pass x k t := by
      unfold Pass
      rw [zero t ht]
      rfl
    intro t ht
    apply Classical.byContradiction
    intro ne
    have d : err x k t ≠ err x k (t+1) := by
      unfold err
      intro w
      exact ne (by simpa [k] using w.symm)
    have east (n) (hn : t ≤ n) : E x n = true :=
      (stretch d (fun i l _ => passes i (by omega)) hn).1
    have w0 := fall (east t (Nat.le_refl _)) (east (t+1) (by omega))
    have w1 := fall (east (t+1) (by omega)) (east (t+2) (by omega))
    exact ne (w1.trans w0.symm)
  · exact fun h => clock_fits h _

/-! ### The phases lost at a last wrong tick -/

/-- The report at `t` reappears with the same east colour and parity at `t+r+kp`. -/
def Returns (p r t : Nat) : Prop :=
  ∃ k : Nat, E x (t+r+k*p) = E x t ∧ bit x (t+r+k*p) = bit x t

private theorem shifts {s p r t : Nat} (cl : Clock x (s+1) p) (hr : 0 < r) (l : s ≤ t)
    (h : Returns (x := x) p r t) : Pass x (fun i => C x (i+r)) t := by
  obtain ⟨k,e,b⟩ := h
  have same (u : Nat) (hu : s ≤ u) : C x (u+r+k*p) = C x (u+r) := by
    clear e b
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, cl _ (by omega), ih]
  have eq : dest x (t+r+k*p) = dest x t+r+k*p := by
    unfold dest
    rw [e]
    split <;> omega
  have lab := read (x := x) (t+r+k*p)
  rw [eq,b,same t l,same (dest x t) (by unfold dest; split <;> omega)] at lab
  exact lab

/-- At a last wrong tick no positive shift of phases recovers all the reports of the failed
window, even with a separate later turn for each report. -/
theorem missing (white : ¬ WhiteTail x) {s p : Nat} (hp : 0 < p) (cl : Clock x (s+1) p)
    (miss : C x (s+p) ≠ C x s) {r : Nat} (hr : 0 < r) :
    ∃ t, s ≤ t ∧ t ≤ s+p+1 ∧ ¬ Returns (x := x) p r t := by
  apply Classical.byContradiction
  intro no
  apply last white hp cl miss
  refine ⟨fun i => C x (i+r),?_,?_⟩
  · intro t l
    change C x (t+p+r) = C x (t+r)
    rw [show t+p+r=t+r+p by omega, cl _ (by omega)]
  · intro t l h
    exact shifts cl hr l (Classical.byContradiction fun m => no ⟨t,l,by omega,m⟩)

/-! ### The window lengths are optimal -/

private theorem east_step (t : Nat) : E x (t+1) = (C x t ^^ (E x t || evol x t 2)) := rfl

/-- While the centre stays white, a white east stays white. -/
private theorem east_white (R : Int → Bool) (c : Nat → Bool) (hR : ∀ i, 1 ≤ i → R i = false)
    {m : Nat} (hc : ∀ t, t < m → c t = false) :
    ∀ t, t ≤ m → ∀ i : Int, 1 ≤ i → evol (conf R c) t i = false := by
  intro t
  induction t with
  | zero => intro _ i hi; exact ((realize R c).1 i hi).trans (hR i hi)
  | succ t ih =>
    intro ht i hi
    have h : evol (conf R c) (t+1) i =
        rule (evol (conf R c) t (i-1)) (evol (conf R c) t i) (evol (conf R c) t (i+1)) := rfl
    rw [h, ih (by omega) i hi, ih (by omega) (i+1) (by omega)]
    by_cases e : i = 1
    · subst i
      rw [show (1:Int)-1 = 0 by decide, (realize R c).2, hc t (by omega)]
      rfl
    · rw [ih (by omega) (i-1) (by omega)]
      rfl

theorem dest_true {t : Nat} (h : E x t = true) : dest x t = t+2 := by
  unfold dest
  rw [h]
  rfl

theorem dest_false {t : Nat} (h : E x t = false) : dest x t = t+1 := by
  unfold dest
  rw [h]
  rfl

private theorem multiple {T p : Nat} (hp : 0 < p) : T ≤ (T+1)*p ∧ 0 < (T+1)*p := by
  have := Nat.mul_le_mul_left (T+1) (show 1 ≤ p from hp)
  rw [Nat.mul_one] at this
  exact ⟨by omega,Nat.mul_pos (by omega) hp⟩

/-- For even `p`, a centre that turns white for good lets every window of every length fit one
tick before the period starts. -/
theorem white_needed {p : Nat} (hp : 0 < p) (even : p%2 = 0) :
    ∃ x : Int → Bool, (∀ n t, Fits x n t p) ∧ Clock x 1 p ∧ ¬ Clock x 0 p := by
  let c : Nat → Bool := fun t => decide (t = 0)
  let R : Int → Bool := fun _ => false
  have center (t) : C (conf R c) t = c t := (realize R c).2 t
  have e0 : E (conf R c) 0 = false := (realize R c).1 1 (by decide)
  have cl : Clock (conf R c) 1 p := by
    intro t ht
    rw [center, center]
    simp only [c]
    simp [show t ≠ 0 by omega]
  have black (t) (ht : 1 ≤ t) : E (conf R c) t = true := by
    induction ht with
    | refl =>
      have f0 : evol (conf R c) 0 2 = false := (realize R c).1 2 (by decide)
      rw [east_step, center, e0, f0]
      rfl
    | @step t ht ih =>
      have h1 : 1 ≤ t := ht
      rw [east_step, ih, center]
      simp [c, show t ≠ 0 by omega]
  refine ⟨conf R c,?_,cl,?_⟩
  · intro n t
    by_cases t0 : t = 0
    · subst t
      let a : Nat → Bool := fun t => decide (t%2 = 1)
      refine ⟨a,fun t _ => by simp [a]; omega,fun t _ _ => ?_⟩
      apply (transfer a t).mpr
      unfold err
      rw [center, center]
      by_cases t1 : t = 0
      · subst t
        rw [dest_false e0]
        simp [a,c]
      · rw [dest_true (black t (by omega))]
        simp [a,c,t1,Nat.add_mod_right]
    · exact clock_fits cl n t (by omega)
  · intro h
    have := h 0 (Nat.le_refl _)
    rw [center, center] at this
    simp [c] at this
    omega

/-- For even `p ≥ 2`, windows of `p+1` reports can all fit one tick early, on a row whose centre
is not eventually white. -/
theorem sharp_even {p : Nat} (hp : 0 < p) (even : p%2 = 0) :
    ∃ x : Int → Bool, ¬ WhiteTail x ∧ (∀ t, Fits x (p+1) t p) ∧ Clock x 1 p ∧
      ¬ Clock x 0 p := by
  let c : Nat → Bool := fun t => decide (0 < t ∧ t%p = 0)
  let R : Int → Bool := fun i => decide (i = 2)
  have center (t) : C (conf R c) t = c t := (realize R c).2 t
  have e0 : E (conf R c) 0 = false := (realize R c).1 1 (by decide)
  have cp : c p = true := by simp [c]; omega
  have cl : Clock (conf R c) 1 p := by
    intro t ht
    rw [center, center]
    simp only [c, Nat.add_mod_right]
    simp [show 0 < t+p by omega, show 0 < t by omega]
  have black (t) (l : 1 ≤ t) (r : t ≤ p) : E (conf R c) t = true := by
    induction l with
    | refl =>
      have f0 : evol (conf R c) 0 2 = true := (realize R c).1 2 (by decide)
      rw [east_step, center, e0, f0]
      simp [c]
    | @step t ht ih =>
      have h1 : 1 ≤ t := ht
      rw [east_step, ih (by omega), center]
      have m := Nat.mod_eq_of_lt (show t < p by omega)
      simp [c, m]
      omega
  let a : Nat → Bool := fun t => if t = 0 then false else c t ^^ decide (t%2 = 0)
  have er (t) (z : t ≠ 0) : (c t ^^ a t) = decide (t%2 = 0) := by
    simp only [a, z, ↓reduceIte]
    cases c t <;> simp
  refine ⟨conf R c,?_,?_,cl,?_⟩
  · rintro ⟨T,h⟩
    have m := multiple (T := T) hp
    have := h _ m.1
    rw [center] at this
    simp [c, Nat.mul_mod_left, m.2] at this
  · intro t
    by_cases t0 : t = 0
    · subst t
      refine ⟨a,fun t _ => ?_,fun t _ ht => ?_⟩
      · by_cases z : t = 0
        · subst t
          simp [a, show p ≠ 0 by omega, cp, even]
        · have ct : c (t+p) = c t := by
            rw [← center, ← center]
            exact cl t (by omega)
          have pt : (t+p)%2 = t%2 := by omega
          simp [a, z, ct, pt]
      · apply (transfer a t).mpr
        unfold err
        rw [center, center]
        by_cases z : t = 0
        · subst t
          rw [dest_false e0, er 1 (by decide)]
          simp [a, c]
        · rw [dest_true (black t (by omega) (by omega)), er t z, er (t+2) (by omega),
            Nat.add_mod_right]
    · exact clock_fits cl _ t (by omega)
  · intro h
    have := h 0 (Nat.le_refl _)
    rw [center, center, Nat.zero_add, cp] at this
    simp [c] at this <;> omega

/-- For odd `p ≥ 3`, windows of `p` reports can all fit one tick early, on a row whose centre is
not eventually white. -/
theorem sharp_odd {p : Nat} (hp : 3 ≤ p) (odd : p%2 = 1) :
    ∃ x : Int → Bool, ¬ WhiteTail x ∧ (∀ t, Fits x p t p) ∧ Clock x 1 p ∧
      ¬ Clock x 0 p := by
  let c : Nat → Bool := fun t => decide (0 < t ∧ t%p = 0) || decide (t%p = p-2)
  let R : Int → Bool := fun _ => false
  have center (t) : C (conf R c) t = c t := (realize R c).2 t
  have cp : c p = true := by simp [c]; omega
  have cl : Clock (conf R c) 1 p := by
    intro t ht
    rw [center, center]
    simp only [c, Nat.add_mod_right]
    simp [show 0 < t+p by omega, show 0 < t by omega]
  have early (t) (ht : t < p-2) : c t = false := by
    have m := Nat.mod_eq_of_lt (show t < p by omega)
    simp [c, m]
    omega
  have white := east_white R c (fun _ _ => rfl) (m := p-2) (fun t ht => early t ht)
  have e1 : E (conf R c) (p-1) = true := by
    rw [show p-1 = p-2+1 by omega, east_step, center]
    have w1 : E (conf R c) (p-2) = false := white (p-2) (Nat.le_refl _) 1 (by decide)
    have w2 : evol (conf R c) (p-2) 2 = false := white (p-2) (Nat.le_refl _) 2 (by decide)
    have m := Nat.mod_eq_of_lt (show p-2 < p by omega)
    rw [w1, w2]
    simp [c, m]
  let a : Nat → Bool := fun t => decide (t%p = p-2)
  have er (t) : (c t ^^ a t) = decide (0 < t ∧ t%p = 0) := by
    by_cases h : t%p = p-2
    · have h0 : ¬ t%p = 0 := by omega
      simp [c, a, h, show p-2 ≠ 0 by omega]
    · simp [c, a, h]
  refine ⟨conf R c,?_,?_,cl,?_⟩
  · rintro ⟨T,h⟩
    have m := multiple (T := T) (show 0 < p by omega)
    have := h _ m.1
    rw [center] at this
    simp [c, Nat.mul_mod_left, m.2] at this
  · intro t
    by_cases t0 : t = 0
    · subst t
      refine ⟨a,fun t _ => by simp [a, Nat.add_mod_right],fun t _ ht => ?_⟩
      apply (transfer a t).mpr
      unfold err
      rw [center, center]
      by_cases z : t = p-1
      · subst t
        have h1 : (p-1)%p = p-1 := Nat.mod_eq_of_lt (by omega)
        have h2 : (p-1+2)%p = 1 := by
          rw [show p-1+2 = 1+p by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [dest_true e1, er, er, h1, h2]
        simp
        omega
      · have ez : E (conf R c) t = false := white t (by omega) 1 (by decide)
        rw [dest_false ez, er, er, Nat.mod_eq_of_lt (show t < p by omega),
          Nat.mod_eq_of_lt (show t+1 < p by omega)]
        simp
        omega
    · exact clock_fits cl _ t (by omega)
  · intro h
    have := h 0 (Nat.le_refl _)
    rw [center, center, Nat.zero_add, cp] at this
    simp [c] at this
    have := of_decide_eq_true this
    omega

/-! ### The single seed -/

theorem seed_white : ¬ WhiteTail seed := by
  rintro ⟨T,h⟩
  exact Rule30Prize.no_column_eventually_constant 0
    ⟨T,false,fun t ht => (evol_seed t 0).symm.trans (h t ht)⟩

theorem seed_east : ¬ BlackEast seed := by
  rintro ⟨T,h⟩
  exact Rule30Prize.no_column_eventually_constant 1
    ⟨T,true,fun t ht => (evol_seed t 1).symm.trans (h t ht)⟩

/-- Problem 1 holds exactly when, for every period, a window of `p+2` reports beside the seed's
centre fails arbitrarily late. -/
theorem criterion :
    Rule30Prize.Problem1 ↔ ∀ p, 0 < p → ∀ s, ∃ t, s ≤ t ∧ ¬ Fits seed (p+2) t p := by
  have eq (s p : Nat) :
      Clock seed s p ↔ ∀ t, s ≤ t → Rule30Prize.center (t+p) = Rule30Prize.center t := by
    unfold Clock Rule30Prize.center
    simp only [C, evol_seed]
  constructor
  · intro h p hp s
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨s,p,hp,(eq s p).mp ((local_iff seed_white s p hp).mp
      (fun t ht => Classical.byContradiction fun b => no ⟨t,ht,b⟩))⟩
  · rintro h ⟨s,p,hp,c⟩
    obtain ⟨t,ht,b⟩ := h p hp s
    exact b ((local_iff seed_white s p hp).mpr ((eq s p).mpr c) t ht)

/-- At the seed, a period of the centre from `s` is the catalogue's `Rule30ClockEntry.Center`. -/
theorem seed_clock_iff (s p : Nat) : Clock seed s p ↔ Rule30ClockEntry.Center s p := by
  unfold Clock Rule30ClockEntry.Center
  simp only [C, evol_seed]

end Ruliology.CellularAutomata.Rule30OnsetReports
