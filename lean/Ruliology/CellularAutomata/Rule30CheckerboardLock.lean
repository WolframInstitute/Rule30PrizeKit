module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Rule 30 on the checkerboard, run backwards: unique pasts and the lock at four cells per step

The checkerboard `cb i = (i odd)` is a fixed point of rule 30 (`cb_fixed`). This module is about
configurations of the whole line that agree with it far to the left, and about their predecessors.
`Pre x y` says that `y` is the image of `x` on the columns `i ≤ B`; nothing is assumed of `x`, and
nothing of either row beyond `B`, so the statements apply to every predecessor on the line
(`B` arbitrary) and to a left half beside any wall.

* `pre_clean_left`: if the image is the checkerboard left of `L`, every predecessor is the
  checkerboard left of `L - 4`. (The zero-boundary form of this bound is
  `Rule30ZeroBoundaryStripe.agrees_pre`.)
* `pre_clean_right`, `pre_unique`: if the image is the checkerboard right of `R`, every
  predecessor is the checkerboard from `R` on, so the image has at most one predecessor.
* `finite_perturbation_past`: **rule 30 is a bijection on the finite perturbations of the
  checkerboard.** Every such row has exactly one predecessor among all configurations of the
  line, and that predecessor is again a finite perturbation.
* `Lock`: the *lock*. `Lock y L` says that `L` is even, `y` is the checkerboard left of `L`, and
  the ten differences from the checkerboard at `L, …, L + 9` read `1101101 a a 1`.
* `lock_pre`: **if the image is locked at `L`, every predecessor is locked at `L - 4`.** So once
  the left front is locked it has moved exactly four cells per step at every earlier time:
  `lock_run`, `front_exact` (for `Rule30Realization.evol`: if `evol x t` is locked at `L`, then
  `x` is the checkerboard left of `L - 4 t` and differs from it at `L - 4 t`).
* `lock_free_bit`: along a locked past the free letter `a` never reads `1` twice running.
* `zbl_lock_pre`, `zbl_lock_run`, `zbl_front_exact`: the same in the zero-boundary left half
  (`Rule30ZeroBoundary.zrow`), where the checkerboard is the stripe. `Rule30ZeroBoundaryStripe`'s
  `agrees_pre_run` says that if the row at time `t` is the stripe beyond depth `m`, the start is the
  stripe beyond depth `m + 4 t`. For a row locked at depth `m ≥ 10` that bound is attained: the
  start differs from the stripe at depth `m + 4 t` exactly.

**Proof.** Rule 30 is `l xor (c || r)`, so a predecessor is rebuilt from right to left by
`x (i - 1) = y i xor (x i || x (i + 1))`, from any two adjacent cells (`back`, `back_spec`). Over
a stretch where the image is the checkerboard, the two cells forget their values within four
steps (`back_clean`, four start states at two parities), which gives the first three results.
For the lock, the cells `L - 6, …, L + 8` of a predecessor are a function of `a` and of the two
cells at `L + 9, L + 10`: eight cases, checked by `decide` (`lock_table`).

That rule 30 can be run backwards beside the checkerboard, and that the past of a finite
perturbation grows by four cells per step on the left, are observations of Trevor Cappallo (notes
of March 2024). The lock condition and its eight cases were worked out with Claude (Anthropic) in
November 2026. That every finite perturbation enters the lock is not proved here. Nothing here
concerns the centre column of the single cell: it is a statement about rule 30 as a reversible
system beside its period-2 background.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30CheckerboardLock

open Rule30Jen Rule30Realization

/-! ### The checkerboard -/

/-- The checkerboard: black exactly at the odd positions. -/
def cb (i : Int) : Bool := decide (i % 2 = 1)

theorem cb_sub_one (i : Int) : cb (i - 1) = !cb i := by
  unfold cb
  have h : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases h with h | h
  · have h' : (i - 1) % 2 = 1 := by omega
    simp [h, h']
  · have h' : (i - 1) % 2 = 0 := by omega
    simp [h, h']

theorem cb_add_one (i : Int) : cb (i + 1) = !cb i := by
  have := cb_sub_one (i + 1)
  rw [show i + 1 - 1 = i by omega] at this
  rw [this, Bool.not_not]

/-- The checkerboard at an even position plus `k`. -/
theorem cb_even_add (L : Int) (hL : L % 2 = 0) (k : Int) : cb (L + k) = cb k := by
  unfold cb
  have h : (L + k) % 2 = k % 2 := by omega
  rw [h]

/-- The checkerboard is a fixed point of rule 30. -/
theorem cb_fixed (i : Int) : rule (cb (i - 1)) (cb i) (cb (i + 1)) = cb i := by
  rw [cb_sub_one, cb_add_one]; cases cb i <;> rfl

theorem evol_cb : ∀ t i, evol cb t i = cb i
  | 0, _ => rfl
  | t + 1, i => by
    show rule (evol cb t (i - 1)) (evol cb t i) (evol cb t (i + 1)) = cb i
    rw [evol_cb t, evol_cb t, evol_cb t, cb_fixed]

/-! ### Predecessors, read from right to left -/

/-- `y` is the image of `x` under rule 30 at every column `i ≤ B`. -/
def Pre (B : Int) (x y : Int → Bool) : Prop :=
  ∀ i, i ≤ B → y i = rule (x (i - 1)) (x i) (x (i + 1))

/-- `y` is the image of `x` on the whole line. -/
def PreAll (x y : Int → Bool) : Prop := ∀ i, y i = rule (x (i - 1)) (x i) (x (i + 1))

theorem PreAll.pre {x y : Int → Bool} (h : PreAll x y) (B : Int) : Pre B x y := fun i _ => h i

theorem preAll_evol (x : Int → Bool) (t : Nat) : PreAll (evol x t) (evol x (t + 1)) := fun _ => rfl

theorem rule_left {a b c n : Bool} (h : n = rule a b c) : a = xor n (b || c) := by
  subst h; cases a <;> cases b <;> cases c <;> rfl

/-- The backward scan. From the two cells `(x R, x (R + 1))` and the image cells `f n = y (R - n)`,
`back f n` is `(x (R - n), x (R - n + 1))`. -/
def back (f : Nat → Bool) : Nat → Bool × Bool → Bool × Bool
  | 0, s => s
  | n + 1, s => (xor (f n) ((back f n s).1 || (back f n s).2), (back f n s).1)

theorem back_spec (x y : Int → Bool) (R : Int) (N : Nat) (f : Nat → Bool) (h : Pre R x y)
    (hf : ∀ n : Nat, n < N → y (R - n) = f n) :
    ∀ n : Nat, n ≤ N → back f n (x R, x (R + 1)) = (x (R - n), x (R - n + 1))
  | 0, _ => by simp [back]
  | n + 1, hn => by
    have ih := back_spec x y R N f h hf n (by omega)
    have e1 : R - ((n + 1 : Nat) : Int) = R - (n : Int) - 1 := by omega
    have e2 : R - ((n + 1 : Nat) : Int) + 1 = R - (n : Int) := by omega
    have hr := rule_left (h (R - (n : Int)) (by omega))
    rw [hf n (by omega)] at hr
    show (xor (f n) ((back f n (x R, x (R + 1))).1 || (back f n (x R, x (R + 1))).2),
      (back f n (x R, x (R + 1))).1) = _
    rw [ih, e2, e1, hr]

/-- The image cells of a checkerboard stretch, read leftwards from a position of parity `p`
(`p = true` for odd). -/
def fcb (p : Bool) (n : Nat) : Bool := xor p (decide (n % 2 = 1))

theorem cb_sub_nat (R : Int) (n : Nat) : cb (R - n) = fcb (cb R) n := by
  unfold fcb cb
  have h : R % 2 = 0 ∨ R % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h | h <;> rcases hn with hn | hn
  · have : (R - (n : Int)) % 2 = 0 := by omega
    simp [h, hn, this]
  · have : (R - (n : Int)) % 2 = 1 := by omega
    simp [h, hn, this]
  · have : (R - (n : Int)) % 2 = 1 := by omega
    simp [h, hn, this]
  · have : (R - (n : Int)) % 2 = 0 := by omega
    simp [h, hn, this]

/-- Over a checkerboard stretch the scan forgets its start within four steps, at both parities:
after four and five steps it reads the checkerboard. -/
theorem back_clean : ∀ p s0 s1 : Bool,
    (back (fcb p) 4 (s0, s1)).1 = fcb p 4 ∧ (back (fcb p) 5 (s0, s1)).1 = fcb p 5 ∧
    (back (fcb p) 6 (s0, s1)).1 = fcb p 6 := by decide

/-- Two adjacent checkerboard cells of a predecessor, with a checkerboard image to their left,
continue as the checkerboard for ever. -/
theorem clean_run (x y : Int → Bool) (c : Int) (h : Pre c x y) (hy : ∀ i, i ≤ c → y i = cb i)
    (h0 : x c = cb c) (h1 : x (c + 1) = cb (c + 1)) :
    ∀ n : Nat, x (c - n) = cb (c - n) ∧ x (c - n + 1) = cb (c - n + 1)
  | 0 => by simpa using ⟨h0, h1⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := clean_run x y c h hy h0 h1 n
    have e1 : c - ((n + 1 : Nat) : Int) = c - (n : Int) - 1 := by omega
    have e2 : c - ((n + 1 : Nat) : Int) + 1 = c - (n : Int) := by omega
    have hr := rule_left (h (c - (n : Int)) (by omega))
    rw [hy _ (by omega), a, b, cb_add_one] at hr
    rw [e2, e1]
    refine ⟨?_, a⟩
    rw [hr, cb_sub_one]; cases cb (c - (n : Int)) <;> rfl

theorem clean_left (x y : Int → Bool) (c : Int) (h : Pre c x y) (hy : ∀ i, i ≤ c → y i = cb i)
    (h0 : x c = cb c) (h1 : x (c + 1) = cb (c + 1)) : ∀ i, i ≤ c → x i = cb i := by
  intro i hi
  have := (clean_run x y c h hy h0 h1 (c - i).toNat).1
  rwa [show c - ((c - i).toNat : Int) = i by omega] at this

/-- A predecessor of a checkerboard stretch `[j + 1, j + 4]` is the checkerboard at `j`. -/
theorem pre_clean_cell (x y : Int → Bool) (j : Int) (h : Pre (j + 4) x y)
    (hy : ∀ i, j < i → i ≤ j + 4 → y i = cb i) : x j = cb j := by
  have hs := back_spec x y (j + 4) 4 (fcb (cb (j + 4))) h
    (fun n hn => by rw [hy _ (by omega) (by omega), cb_sub_nat]) 4 (Nat.le_refl 4)
  have ht := (back_clean (cb (j + 4)) (x (j + 4)) (x (j + 4 + 1))).1
  rw [hs] at ht
  have e : j + 4 - ((4 : Nat) : Int) = j := by omega
  rw [e] at ht
  have ht' : x j = fcb (cb (j + 4)) 4 := ht
  rw [ht', ← cb_sub_nat, e]

/-- **Four cells per step, at most.** If the image is the checkerboard left of `L`, every
predecessor is the checkerboard left of `L - 4`. -/
theorem pre_clean_left (x y : Int → Bool) (L : Int) (h : Pre (L - 1) x y)
    (hy : ∀ i, i < L → y i = cb i) : ∀ i, i < L - 4 → x i = cb i := by
  intro i hi
  exact pre_clean_cell x y i (fun k hk => h k (by omega)) (fun k _ hk => hy k (by omega))

/-- If the image is the checkerboard right of `R`, every predecessor is the checkerboard from
`R` on. -/
theorem pre_clean_right (x y : Int → Bool) (R : Int) (h : PreAll x y)
    (hy : ∀ i, R < i → y i = cb i) : ∀ i, R ≤ i → x i = cb i := by
  intro i hi
  exact pre_clean_cell x y i (h.pre _) (fun k hk _ => hy k (by omega))

/-- Two predecessors of one image that agree at two adjacent cells agree to their left. -/
theorem pre_agree_left (x x' y : Int → Bool) (c : Int) (h : Pre c x y) (h' : Pre c x' y)
    (h0 : x c = x' c) (h1 : x (c + 1) = x' (c + 1)) :
    ∀ n : Nat, x (c - n) = x' (c - n) ∧ x (c - n + 1) = x' (c - n + 1)
  | 0 => by simpa using ⟨h0, h1⟩
  | n + 1 => by
    obtain ⟨a, b⟩ := pre_agree_left x x' y c h h' h0 h1 n
    have e1 : c - ((n + 1 : Nat) : Int) = c - (n : Int) - 1 := by omega
    have e2 : c - ((n + 1 : Nat) : Int) + 1 = c - (n : Int) := by omega
    have hr := rule_left (h (c - (n : Int)) (by omega))
    have hr' := rule_left (h' (c - (n : Int)) (by omega))
    rw [e2, e1]
    exact ⟨by rw [hr, hr', a, b], a⟩

/-- **Unique pasts.** An image that is the checkerboard right of `R` has at most one predecessor
among all configurations of the line. -/
theorem pre_unique (x x' y : Int → Bool) (R : Int) (h : PreAll x y) (h' : PreAll x' y)
    (hy : ∀ i, R < i → y i = cb i) : x = x' := by
  have hx := pre_clean_right x y R h hy
  have hx' := pre_clean_right x' y R h' hy
  funext i
  by_cases hi : R ≤ i
  · rw [hx i hi, hx' i hi]
  · have := (pre_agree_left x x' y R (h.pre R) (h'.pre R) (by rw [hx R (by omega), hx' R (by omega)])
      (by rw [hx _ (by omega), hx' _ (by omega)]) (R - i).toNat).1
    rwa [show R - ((R - i).toNat : Int) = i by omega] at this

/-! ### Existence: the predecessor of a finite perturbation -/

/-- The predecessor of `y` that is the checkerboard from `R` on: scan leftwards from `R`. -/
def pred (y : Int → Bool) (R : Int) (i : Int) : Bool :=
  if R ≤ i then cb i else (back (fun n => y (R - n)) (R - i).toNat (cb R, cb (R + 1))).1

theorem pred_right (y : Int → Bool) (R i : Int) (hi : R ≤ i) : pred y R i = cb i := by
  simp [pred, hi]

theorem pred_scan (y : Int → Bool) (R : Int) :
    ∀ n : Nat, back (fun n => y (R - n)) n (cb R, cb (R + 1)) = (pred y R (R - n), pred y R (R - n + 1))
  | 0 => by
    show (cb R, cb (R + 1)) = _
    rw [show R - ((0 : Nat) : Int) = R by omega, pred_right y R R (by omega),
      pred_right y R (R + 1) (by omega)]
  | n + 1 => by
    have ih := pred_scan y R n
    have e2 : R - ((n + 1 : Nat) : Int) + 1 = R - (n : Int) := by omega
    show (xor (y (R - n)) ((back _ n (cb R, cb (R + 1))).1 || (back _ n (cb R, cb (R + 1))).2),
      (back _ n (cb R, cb (R + 1))).1) = _
    rw [e2, ih]
    have : pred y R (R - ((n + 1 : Nat) : Int)) =
        xor (y (R - n)) (pred y R (R - n) || pred y R (R - n + 1)) := by
      have hlt : ¬ R ≤ R - ((n + 1 : Nat) : Int) := by omega
      have ht : (R - (R - ((n + 1 : Nat) : Int))).toNat = n + 1 := by omega
      conv => lhs; unfold pred
      simp only [hlt, ↓reduceIte, ht]
      show xor (y (R - n)) ((back _ n (cb R, cb (R + 1))).1 || (back _ n (cb R, cb (R + 1))).2) = _
      rw [ih]
    rw [this]

/-- `pred y R` is a predecessor of `y` on the whole line, if `y` is the checkerboard right of
`R`. -/
theorem pred_pre (y : Int → Bool) (R : Int) (hy : ∀ i, R < i → y i = cb i) :
    PreAll (pred y R) y := by
  intro i
  by_cases hi : R < i
  · rw [hy i hi, pred_right y R _ (by omega), pred_right y R _ (by omega),
      pred_right y R _ (by omega), cb_fixed]
  · have h := pred_scan y R ((R - i).toNat + 1)
    have e0 : R - (((R - i).toNat : Nat) : Int) = i := by omega
    have e1 : R - (((R - i).toNat + 1 : Nat) : Int) = i - 1 := by omega
    have e2 : R - (((R - i).toNat + 1 : Nat) : Int) + 1 = i := by omega
    have h0 := pred_scan y R (R - i).toNat
    rw [e0] at h0
    have hstep : back (fun n => y (R - n)) ((R - i).toNat + 1) (cb R, cb (R + 1)) =
        (xor (y i) (pred y R i || pred y R (i + 1)), pred y R i) := by
      show (xor (y (R - ((R - i).toNat : Int)))
        ((back _ (R - i).toNat (cb R, cb (R + 1))).1 || (back _ (R - i).toNat (cb R, cb (R + 1))).2),
        (back _ (R - i).toNat (cb R, cb (R + 1))).1) = _
      rw [h0, e0]
    rw [hstep, e2, e1] at h
    have hl : pred y R (i - 1) = xor (y i) (pred y R i || pred y R (i + 1)) :=
      (congrArg Prod.fst h).symm
    rw [hl]
    cases y i <;> cases pred y R i <;> cases pred y R (i + 1) <;> rfl

/-- A finite perturbation of the checkerboard. -/
def FinPert (x : Int → Bool) : Prop := ∃ A B : Int, ∀ i, i < A ∨ B < i → x i = cb i

/-- **Rule 30 is a bijection on the finite perturbations of the checkerboard.** Every finite
perturbation has a predecessor that is a finite perturbation, and no other predecessor at all. -/
theorem finite_perturbation_past (y : Int → Bool) (hy : FinPert y) :
    ∃ x, PreAll x y ∧ FinPert x ∧ ∀ x', PreAll x' y → x' = x := by
  obtain ⟨A, B, hAB⟩ := hy
  have hr : ∀ i, B < i → y i = cb i := fun i hi => hAB i (Or.inr hi)
  have hp := pred_pre y B hr
  refine ⟨pred y B, hp, ⟨A - 4, B - 1, ?_⟩, fun x' h' => pre_unique x' (pred y B) y B h' hp hr⟩
  rintro i (hi | hi)
  · exact pre_clean_left (pred y B) y A (hp.pre _) (fun k hk => hAB k (Or.inl hk)) i hi
  · exact pred_right y B i (by omega)

/-- The image of a finite perturbation is a finite perturbation. -/
theorem finite_perturbation_image (x y : Int → Bool) (h : PreAll x y) (hx : FinPert x) :
    FinPert y := by
  obtain ⟨A, B, hAB⟩ := hx
  refine ⟨A - 1, B + 1, fun i hi => ?_⟩
  rw [h i, hAB (i - 1) (by omega), hAB i (by omega), hAB (i + 1) (by omega), cb_fixed]

/-! ### The lock -/

/-- The letters `1101101 a a 1`. -/
def letter (a : Bool) (k : Nat) : Bool :=
  [true, true, false, true, true, false, true, a, a, true].getD k false

/-- The lock with free letter `a`: `L` is even, the row is the checkerboard left of `L`, and its
differences from the checkerboard at `L, …, L + 9` read `1101101 a a 1`. -/
def LockAt (a : Bool) (y : Int → Bool) (L : Int) : Prop :=
  L % 2 = 0 ∧ (∀ i, i < L → y i = cb i) ∧
    ∀ k : Nat, k < 10 → y (L + k) = xor (cb (L + k)) (letter a k)

/-- The lock: `LockAt a` for some `a`. -/
def Lock (y : Int → Bool) (L : Int) : Prop := ∃ a, LockAt a y L

/-- The image cells of a locked row, read leftwards from `L + 9`. -/
def flock (a : Bool) (n : Nat) : Bool :=
  if n < 10 then xor (decide ((9 - n) % 2 = 1)) (letter a (9 - n)) else decide ((n + 1) % 2 = 1)

/-- The free letter of the predecessor: `a = 1` is followed by `0`, and `a = 0` by `1` unless the
two cells at `L + 9, L + 10` of the predecessor differ from the checkerboard as `(1, 0)`. -/
def nextLetter (a s0 s1 : Bool) : Bool := !a && !(!s0 && !s1)

/-- **The eight cases.** With the image locked at `L`, scan from the cells `(s0, s1)` of a
predecessor at `L + 9, L + 10`. Its cells `L - 4, …, L + 5` read the lock again, and its cells
`L - 5`, `L - 6` are the checkerboard. -/
theorem lock_table : ∀ a s0 s1 : Bool,
    (∀ j : Nat, j < 10 → (back (flock a) (13 - j) (s0, s1)).1 =
      xor (decide (j % 2 = 1)) (letter (nextLetter a s0 s1) j)) ∧
    (back (flock a) 14 (s0, s1)).1 = true ∧ (back (flock a) 15 (s0, s1)).1 = false := by decide

theorem cb_nat (k : Nat) : cb (k : Int) = decide (k % 2 = 1) := by
  unfold cb
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · have : ((k : Int)) % 2 = 0 := by omega
    simp [hk, this]
  · have : ((k : Int)) % 2 = 1 := by omega
    simp [hk, this]

theorem lockAt_flock {a : Bool} {y : Int → Bool} {L : Int} (h : LockAt a y L) :
    ∀ n : Nat, n < 16 → y (L + 9 - n) = flock a n := by
  obtain ⟨hL, hclean, hword⟩ := h
  intro n hn
  unfold flock
  by_cases h10 : n < 10
  · simp only [h10, ↓reduceIte]
    have := hword (9 - n) (by omega)
    rw [show L + ((9 - n : Nat) : Int) = L + 9 - n by omega] at this
    rw [this, show L + 9 - (n : Int) = L + ((9 - n : Nat) : Int) by omega, cb_even_add L hL, cb_nat]
  · simp only [h10, ↓reduceIte]
    rw [hclean _ (by omega)]
    unfold cb
    have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn2 with hn2 | hn2
    · have h1 : (L + 9 - (n : Int)) % 2 = 1 := by omega
      have h2 : (n + 1) % 2 = 1 := by omega
      simp [h1, h2]
    · have h1 : (L + 9 - (n : Int)) % 2 = 0 := by omega
      have h2 : (n + 1) % 2 = 0 := by omega
      simp [h1, h2]

/-- **The lock is kept by every predecessor**, with its free letter given by `nextLetter`. Only
the columns `i ≤ L + 9` are used. -/
theorem lockAt_pre (a : Bool) (x y : Int → Bool) (L : Int) (h : Pre (L + 9) x y)
    (hy : LockAt a y L) :
    LockAt (nextLetter a (x (L + 9)) (x (L + 10))) x (L - 4) := by
  have hL := hy.1
  have hs := back_spec x y (L + 9) 16 (flock a) h (lockAt_flock hy)
  obtain ⟨hw, h14, h15⟩ := lock_table a (x (L + 9)) (x (L + 10))
  have c5 : x (L - 5) = cb (L - 5) := by
    have := hs 14 (by omega)
    rw [show L + 9 + 1 = L + 10 by omega] at this
    rw [this] at h14
    rw [show L + 9 - ((14 : Nat) : Int) = L - 5 by omega] at h14
    have h14' : x (L - 5) = true := h14
    rw [h14']; unfold cb
    have : (L - 5) % 2 = 1 := by omega
    simp [this]
  have c6 : x (L - 6) = cb (L - 6) := by
    have := hs 15 (by omega)
    rw [show L + 9 + 1 = L + 10 by omega] at this
    rw [this] at h15
    rw [show L + 9 - ((15 : Nat) : Int) = L - 6 by omega] at h15
    have h15' : x (L - 6) = false := h15
    rw [h15']; unfold cb
    have : (L - 6) % 2 = 0 := by omega
    simp [this]
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi
    by_cases h5 : i = L - 5
    · rw [h5]; exact c5
    · exact clean_left x y (L - 6) (fun k hk => h k (by omega)) (fun k hk => hy.2.1 k (by omega))
        c6 (by rw [show L - 6 + 1 = L - 5 by omega]; exact c5) i (by omega)
  · intro j hj
    have := hs (13 - j) (by omega)
    rw [show L + 9 + 1 = L + 10 by omega] at this
    have hwj := hw j hj
    rw [this] at hwj
    rw [show L + 9 - ((13 - j : Nat) : Int) = L - 4 + j by omega] at hwj
    have hwj' : x (L - 4 + j) = xor (decide (j % 2 = 1))
        (letter (nextLetter a (x (L + 9)) (x (L + 10))) j) := hwj
    rw [hwj', cb_even_add (L - 4) (by omega), cb_nat]

/-- **If the image is locked at `L`, every predecessor is locked at `L - 4`.** -/
theorem lock_pre (x y : Int → Bool) (L : Int) (h : Pre (L + 9) x y) (hy : Lock y L) :
    Lock x (L - 4) := by
  obtain ⟨a, ha⟩ := hy
  exact ⟨_, lockAt_pre a x y L h ha⟩

/-- Along a locked past the free letter never reads `1` twice running. -/
theorem lock_free_bit (x y : Int → Bool) (L : Int) (h : Pre (L + 9) x y) (hy : LockAt true y L) :
    LockAt false x (L - 4) := by
  have := lockAt_pre true x y L h hy
  simpa [nextLetter] using this

/-- A locked row differs from the checkerboard at `L`, and nowhere to its left. -/
theorem lock_front {y : Int → Bool} {L : Int} (h : Lock y L) :
    (∀ i, i < L → y i = cb i) ∧ y L = !cb L := by
  obtain ⟨a, _, hclean, hword⟩ := h
  refine ⟨hclean, ?_⟩
  have := hword 0 (by omega)
  simp only [Int.natCast_zero, Int.add_zero] at this
  rw [this]; cases cb L <;> rfl

/-- **The locked front moves exactly four cells per step.** If `evol x t` is locked at `L`, then
`x` is locked at `L - 4 t`. -/
theorem lock_run (x : Int → Bool) : ∀ (t : Nat) (L : Int), Lock (evol x t) L → Lock x (L - 4 * t)
  | 0, L, h => by
    rw [show L - 4 * ((0 : Nat) : Int) = L by omega]; exact h
  | t + 1, L, h => by
    have h1 := lock_pre (evol x t) (evol x (t + 1)) L ((preAll_evol x t).pre _) h
    have := lock_run x t (L - 4) h1
    rwa [show L - 4 - 4 * (t : Int) = L - 4 * ((t + 1 : Nat) : Int) by omega] at this

/-- If `evol x t` is locked at `L`, the left front of `x` is at `L - 4 t` exactly. -/
theorem front_exact (x : Int → Bool) (t : Nat) (L : Int) (h : Lock (evol x t) L) :
    (∀ i, i < L - 4 * t → x i = cb i) ∧ x (L - 4 * t) = !cb (L - 4 * t) :=
  lock_front (lock_run x t L h)

/-! ### The zero-boundary left half -/

open Rule30ZeroBoundary

/-- A row of the zero-boundary left half read on the line: depth `k` is position `-k`, and the
row is white from position `0` on. -/
def onLine (z : Nat → Bool) (i : Int) : Bool := if i < 0 then z (-i).toNat else false

theorem onLine_neg (z : Nat → Bool) (hz : z 0 = false) (k : Nat) : onLine z (-(k : Int)) = z k := by
  unfold onLine
  cases k with
  | zero => simp [hz]
  | succ k =>
    have h : -(((k + 1 : Nat)) : Int) < 0 := by omega
    have e : (-(-(((k + 1 : Nat)) : Int))).toNat = k + 1 := by omega
    simp only [h, ↓reduceIte, e]

/-- One step of the zero-boundary left half is one step of rule 30 at the columns `i ≤ -1`. -/
theorem pre_zrow (y : Nat → Bool) (t : Nat) :
    Pre (-1) (onLine (zrow y t)) (onLine (zrow y (t + 1))) := by
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k : Nat, i = -((k + 1 : Nat) : Int) := ⟨(-i).toNat - 1, by omega⟩
  rw [show -((k + 1 : Nat) : Int) - 1 = -((k + 2 : Nat) : Int) by omega,
    show -((k + 1 : Nat) : Int) + 1 = -((k : Nat) : Int) by omega,
    onLine_neg _ (zrow_wall y _), onLine_neg _ (zrow_wall y _), onLine_neg _ (zrow_wall y _),
    onLine_neg _ (zrow_wall y _)]
  rfl

theorem cb_neg (k : Nat) : cb (-(k : Int)) = stripe k := by
  unfold cb stripe
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hk with hk | hk
  · have : (-(k : Int)) % 2 = 0 := by omega
    simp [hk, this]
  · have : (-(k : Int)) % 2 = 1 := by omega
    simp [hk, this]

/-- The lock in the zero-boundary left half, with its front at depth `m`: `m` is even, the row is
the stripe beyond depth `m`, and its differences from the stripe at the depths `m, m - 1, …,
m - 9` read `1101101 a a 1`. -/
def ZLockAt (a : Bool) (z : Nat → Bool) (m : Nat) : Prop :=
  m % 2 = 0 ∧ (∀ k, m < k → z k = stripe k) ∧
    ∀ k, k < 10 → z (m - k) = xor (stripe (m - k)) (letter a k)

/-- The lock at depth `m`, for some free letter. -/
def ZLock (z : Nat → Bool) (m : Nat) : Prop := ∃ a, ZLockAt a z m

theorem zlockAt_iff (a : Bool) (z : Nat → Bool) (hz : z 0 = false) (m : Nat) (hm : 9 ≤ m) :
    ZLockAt a z m ↔ LockAt a (onLine z) (-(m : Int)) := by
  constructor
  · rintro ⟨h2, hc, hw⟩
    refine ⟨by omega, fun i hi => ?_, fun k hk => ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j : Nat, i = -(j : Int) := ⟨(-i).toNat, by omega⟩
      rw [onLine_neg z hz, cb_neg]; exact hc j (by omega)
    · rw [show -(m : Int) + (k : Int) = -((m - k : Nat) : Int) by omega, onLine_neg z hz, cb_neg]
      exact hw k hk
  · rintro ⟨h2, hc, hw⟩
    refine ⟨by omega, fun k hk => ?_, fun k hk => ?_⟩
    · have := hc (-(k : Int)) (by omega)
      rwa [onLine_neg z hz, cb_neg] at this
    · have := hw k hk
      rwa [show -(m : Int) + (k : Int) = -((m - k : Nat) : Int) by omega, onLine_neg z hz,
        cb_neg] at this

/-- **The lock in the zero-boundary left half.** If the row at time `t + 1` is locked at depth
`m ≥ 10`, the row at time `t` is locked at depth `m + 4`. -/
theorem zbl_lock_pre (y : Nat → Bool) (t m : Nat) (hm : 10 ≤ m) (h : ZLock (zrow y (t + 1)) m) :
    ZLock (zrow y t) (m + 4) := by
  obtain ⟨a, ha⟩ := h
  have h1 := (zlockAt_iff a _ (zrow_wall y _) m (by omega)).mp ha
  have h2 := lockAt_pre a (onLine (zrow y t)) (onLine (zrow y (t + 1))) (-(m : Int))
    (fun i hi => pre_zrow y t i (by omega)) h1
  rw [show -(m : Int) - 4 = -((m + 4 : Nat) : Int) by omega] at h2
  exact ⟨_, (zlockAt_iff _ _ (zrow_wall y _) (m + 4) (by omega)).mpr h2⟩

/-- If the row at time `t` is locked at depth `m ≥ 10`, the row at time `0` is locked at depth
`m + 4 t`. -/
theorem zbl_lock_run (y : Nat → Bool) : ∀ (t m : Nat), 10 ≤ m → ZLock (zrow y t) m →
    ZLock (zrow y 0) (m + 4 * t)
  | 0, _, _, h => h
  | t + 1, m, hm, h => by
    have := zbl_lock_run y t (m + 4) (by omega) (zbl_lock_pre y t m hm h)
    rwa [show m + 4 + 4 * t = m + 4 * (t + 1) by omega] at this

/-- **The four-cell bound of `Rule30ZeroBoundaryStripe.agrees_pre_run` is attained on locked
rows.** If the row at time `t` is locked at depth `m ≥ 10`, the start is the stripe beyond depth
`m + 4 t` and differs from it at depth `m + 4 t`. -/
theorem zbl_front_exact (y : Nat → Bool) (t m : Nat) (hm : 10 ≤ m) (h : ZLock (zrow y t) m) :
    (∀ k, m + 4 * t < k → y k = stripe k) ∧ y (m + 4 * t) = !stripe (m + 4 * t) := by
  obtain ⟨a, _, hc, hw⟩ := zbl_lock_run y t m hm h
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [← zrow_zero_of_pos y (k := k) (by omega)]; exact hc k hk
  · have := hw 0 (by omega)
    rw [Nat.sub_zero, zrow_zero_of_pos y (by omega)] at this
    rw [this]; cases stripe (m + 4 * t) <;> rfl

end Rule30CheckerboardLock
end Ruliology.CellularAutomata
