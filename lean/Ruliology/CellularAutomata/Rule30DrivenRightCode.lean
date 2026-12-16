module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Rule 30: a two-bit code that decides every output of a driven right half

A right half is a row `f : Nat → Bool`, with `f i` the cell at column `i + 1`. It is driven by a
column `u : Nat → Bool` at column `0`: one tick sends `f` to `step (u k) f`, where column `i + 1`
becomes `rule (column i) (column i + 1) (column i + 2)` and column `0` reads the driver. The output
at tick `k` is column `1`, `run u f k 0`.

The driver needs `k + 1` ticks to reach column `k + 1`, so the cells `run u f k j` with `j ≥ k`
do not depend on `u` (`run_indep`). Read along the edge of this cone, they give the code
`code f (2 k) = A_k`, `code f (2 k + 1) = G_k` with

* `A_k = run 0 f k k` (column `k + 1` at tick `k`),
* `G_k = A_k || run 0 f k (k + 1)`.

* `output_eq_of_code`: if two right halves have the same code up to index `d - 1`, then for
  every common driver their outputs agree at every tick `t < d`.
* `output_eq_of_code_eq`: equal codes give equal outputs under every driver at every tick.

* `separate`: if the codes first differ at index `d`, some driver separates the outputs at tick
  `d`, so the first code difference is exactly the first tick at which the outputs can differ.
* `outputs_eq_iff_code_eq`: equal outputs under every driver if and only if equal codes.
* `code_unique`: among rows of width `n ≥ 2` (white from column `n + 1` on), the right half of the
  single seed at time `n` is the only one with its code.
* `tail_protection`: for every `D ≥ 1` and `L`, along a whole arithmetic progression of ages `n`,
  every row that agrees with the single seed's right half of time `n` on its first `n - D`
  columns, with any finite or infinite tail beyond, has the same outputs for `n + L` ticks under
  every common driver.

**Method.** Separation flips one driver bit per tick (`run_flip`), so that the common cell just
inside the difference is white and the difference moves one column per tick (`propagate`). For
uniqueness, a row of width `n` seen from its moving right end evolves by
`U x = x ⊕ (2x ∨ 4x)` on depths `0 .. n - 1`, whatever the driver (`run_edge`), and the code
reads depths `n - 1` and `n - 2`. The single seed is `U ^ n` of one black cell (`seed_edge`).
`U` returns every depth below `n` after `2 ^ n` ticks (`Ui_period`), so equal codes give equal
observations after moving both rows back to the seed; the top black depth climbs two depths per
tick (`Ui_top`), so the first nonzero observation and its parity locate the top depth, which
must be `0`. For protection, a black common cell at the inner end of an agreement keeps its
width for one tick (`keep`); one tick before a multiple of `2 ^ m` the depths below `m` of the
seed's right edge are black, since `U` sends the all-black row to one black cell (`U_ones`,
`seed_black`); waiting ticks spaced by growing powers of two (`ks`, `ks_dvd`) are all met along
one arithmetic progression of ages.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30DrivenRightCode

/-- One tick of a right half driven by `u` at column `0`; `f i` is column `i + 1`. -/
def step (u : Bool) (f : Nat → Bool) : Nat → Bool
  | 0 => xor u (f 0 || f 1)
  | i + 1 => xor (f i) (f (i + 1) || f (i + 2))

/-- The right half after `k` ticks under the driver `u`. -/
def run (u : Nat → Bool) (f : Nat → Bool) : Nat → Nat → Bool
  | 0 => f
  | k + 1 => step (u k) (run u f k)

/-- The white driver, used only to read the driver-free cells. -/
def zero : Nat → Bool := fun _ => false

def A (f : Nat → Bool) (k : Nat) : Bool := run zero f k k

def G (f : Nat → Bool) (k : Nat) : Bool := A f k || run zero f k (k + 1)

/-- The two-bit code `A_0, G_0, A_1, G_1, …`. -/
def code (f : Nat → Bool) (n : Nat) : Bool := if n % 2 = 0 then A f (n / 2) else G f (n / 2)

theorem code_even (f : Nat → Bool) (k : Nat) : code f (2 * k) = A f k := by
  simp [code, Nat.mul_mod_right, Nat.mul_div_cancel_left k (by decide : 0 < 2)]

theorem code_odd (f : Nat → Bool) (k : Nat) : code f (2 * k + 1) = G f k := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [code, h1, h2]

/-- Cells at or beyond the cone edge do not depend on the driver. -/
theorem run_indep (u v f : Nat → Bool) : ∀ k j, k ≤ j → run u f k j = run v f k j := by
  intro k
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    show step (u k) (run u f k) (j' + 1) = step (v k) (run v f k) (j' + 1)
    simp only [step]
    rw [ih j' (by omega), ih (j' + 1) (by omega), ih (j' + 2) (by omega)]

/-- Agreement on columns `1 .. m + 1` gives agreement on columns `1 .. m` one tick later. -/
theorem step_agree (b : Bool) (f g : Nat → Bool) (m : Nat) (h : ∀ i, i ≤ m → f i = g i) :
    ∀ i, i < m → step b f i = step b g i := by
  intro i hi
  cases i with
  | zero => simp only [step]; rw [h 0 (by omega), h 1 (by omega)]
  | succ i => simp only [step]; rw [h i (by omega), h (i + 1) (by omega), h (i + 2) (by omega)]

/-- Agreement on columns `1 .. m + 1` at tick `s` gives equal outputs at ticks `s .. s + m`. -/
theorem output_cone (u f g : Nat → Bool) (s : Nat) :
    ∀ m, (∀ i, i ≤ m → run u f s i = run u g s i) →
      ∀ j, j ≤ m → run u f (s + j) 0 = run u g (s + j) 0 := by
  intro m hm j hj
  have key : ∀ j, j ≤ m → ∀ i, i ≤ m - j → run u f (s + j) i = run u g (s + j) i := by
    intro j
    induction j with
    | zero => intro _ i hi; exact hm i (by omega)
    | succ j ih =>
      intro hj i hi
      show step (u (s + j)) (run u f (s + j)) i = step (u (s + j)) (run u g (s + j)) i
      exact step_agree _ _ _ (m - j) (ih (by omega)) i (by omega)
  exact key j hj 0 (Nat.zero_le _)

/-- Even half: the code up to `2 k` fixes columns `1 .. k + 1` at tick `k`; odd half: the code up
to `2 k + 1` fixes columns `1 .. k + 1` at tick `k + 1`. -/
theorem inner (u f g : Nat → Bool) : ∀ k, (∀ n, n ≤ 2 * k → code f n = code g n) →
    (∀ i, i ≤ k → run u f k i = run u g k i) ∧
    ((code f (2 * k + 1) = code g (2 * k + 1)) →
      ∀ i, i ≤ k → run u f (k + 1) i = run u g (k + 1) i) := by
  intro k
  induction k with
  | zero =>
    intro hc
    have a0 : f 0 = g 0 := by
      have := hc 0 (by omega); rw [show (0 : Nat) = 2 * 0 by rfl, code_even, code_even] at this
      exact this
    refine ⟨fun i hi => by rw [show i = 0 by omega]; exact a0, fun hg i hi => ?_⟩
    rw [show i = 0 by omega]
    have g0 : (f 0 || f 1) = (g 0 || g 1) := by
      rw [show 2 * 0 + 1 = 1 by rfl] at hg
      rw [show (1 : Nat) = 2 * 0 + 1 by rfl, code_odd, code_odd] at hg
      exact hg
    show step (u 0) f 0 = step (u 0) g 0
    simp only [step]; rw [g0]
  | succ k ih =>
    intro hc
    obtain ⟨_, hodd⟩ := ih (fun n hn => hc n (by omega))
    have hk1 := hodd (by have := hc (2 * k + 1) (by omega); exact this)
    have ha : A f (k + 1) = A g (k + 1) := by
      have := hc (2 * (k + 1)) (by omega); rwa [code_even, code_even] at this
    have even : ∀ i, i ≤ k + 1 → run u f (k + 1) i = run u g (k + 1) i := by
      intro i hi
      by_cases h : i ≤ k
      · exact hk1 i h
      · rw [show i = k + 1 by omega, run_indep u zero f (k + 1) (k + 1) (Nat.le_refl _),
          run_indep u zero g (k + 1) (k + 1) (Nat.le_refl _)]
        exact ha
    refine ⟨even, fun hg i hi => ?_⟩
    have hG : G f (k + 1) = G g (k + 1) := by rwa [code_odd, code_odd] at hg
    by_cases h : i < k + 1
    · show step (u (k + 1)) (run u f (k + 1)) i = step (u (k + 1)) (run u g (k + 1)) i
      exact step_agree _ _ _ (k + 1) even i h
    · rw [show i = k + 1 by omega]
      show step (u (k + 1)) (run u f (k + 1)) (k + 1) = step (u (k + 1)) (run u g (k + 1)) (k + 1)
      simp only [step]
      have e1 := even k (by omega)
      have e2 : (run u f (k + 1) (k + 1) || run u f (k + 1) (k + 2)) =
          (run u g (k + 1) (k + 1) || run u g (k + 1) (k + 2)) := by
        rw [run_indep u zero f (k + 1) (k + 1) (by omega), run_indep u zero f (k + 1) (k + 2) (by omega),
          run_indep u zero g (k + 1) (k + 1) (by omega), run_indep u zero g (k + 1) (k + 2) (by omega)]
        exact hG
      rw [e1, e2]

/-- **The code decides the outputs.** If two right halves have the same code at the indices
`0 .. d - 1`, then under every common driver their outputs agree at every tick `t < d`. -/
theorem output_eq_of_code (u f g : Nat → Bool) (d : Nat)
    (hc : ∀ n, n < d → code f n = code g n) : ∀ t, t < d → run u f t 0 = run u g t 0 := by
  intro t ht
  rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with hpar | hpar
  · obtain ⟨hev, _⟩ := inner u f g (t / 2) (fun n hn => hc n (by omega))
    have := output_cone u f g (t / 2) (t / 2) hev (t / 2) (Nat.le_refl _)
    rwa [show t / 2 + t / 2 = t by omega] at this
  · obtain ⟨_, hod⟩ := inner u f g (t / 2) (fun n hn => hc n (by omega))
    have h1 := hod (hc (2 * (t / 2) + 1) (by omega))
    have := output_cone u f g (t / 2 + 1) (t / 2) h1 (t / 2) (Nat.le_refl _)
    rwa [show t / 2 + 1 + t / 2 = t by omega] at this

/-- Equal codes give equal outputs under every driver at every tick. -/
theorem output_eq_of_code_eq (f g : Nat → Bool) (hc : ∀ n, code f n = code g n) :
    ∀ u t, run u f t 0 = run u g t 0 := fun u t =>
  output_eq_of_code u f g (t + 1) (fun n _ => hc n) t (by omega)

/-- The driver `u` with its bit `r` flipped. -/
def flip (u : Nat → Bool) (r : Nat) : Nat → Bool := fun n => if n = r then !u n else u n

/-- Driver bits from `r` on cannot reach column `j + 1` before tick `r + j + 1`. -/
theorem run_early (u v f : Nat → Bool) (r : Nat) (h : ∀ n, n < r → u n = v n) :
    ∀ s j, s ≤ r + j → run u f s j = run v f s j := by
  intro s
  induction s with
  | zero => intro j _; rfl
  | succ s ih =>
    intro j hj
    show step (u s) (run u f s) j = step (v s) (run v f s) j
    cases j with
    | zero =>
      simp only [step]
      rw [h s (by omega), ih 0 (by omega), ih 1 (by omega)]
    | succ j =>
      simp only [step]
      rw [ih j (by omega), ih (j + 1) (by omega), ih (j + 2) (by omega)]

/-- Flipping the driver bit `r` flips column `i + 1` at tick `r + 1 + i`. -/
theorem run_flip (u f : Nat → Bool) (r : Nat) :
    ∀ i, run (flip u r) f (r + 1 + i) i = !run u f (r + 1 + i) i := by
  have same : ∀ n, n < r → flip u r n = u n := by
    intro n hn; simp [flip, show n ≠ r by omega]
  intro i
  induction i with
  | zero =>
    show step (flip u r r) (run (flip u r) f r) 0 = !step (u r) (run u f r) 0
    simp only [step, flip]
    rw [run_early (flip u r) u f r same r 0 (by omega), run_early (flip u r) u f r same r 1 (by omega)]
    cases u r <;> simp
  | succ i ih =>
    rw [show r + 1 + (i + 1) = (r + 1 + i) + 1 by omega]
    show step _ (run (flip u r) f (r + 1 + i)) (i + 1) = !step _ (run u f (r + 1 + i)) (i + 1)
    simp only [step]
    rw [ih, run_early (flip u r) u f r same (r + 1 + i) (i + 1) (by omega),
      run_early (flip u r) u f r same (r + 1 + i) (i + 2) (by omega)]
    cases run u f (r + 1 + i) i <;> simp

/-- A difference at column `m + 1` that every driver leaves below it, carried to the output. -/
theorem propagate (f g : Nat → Bool) : ∀ m s, m ≤ s →
    (∀ v i, i < m → run v f s i = run v g s i) →
    ∀ u, run u f s m ≠ run u g s m → ∃ u', run u' f (s + m) 0 ≠ run u' g (s + m) 0 := by
  intro m
  induction m with
  | zero => intro s _ _ u hu; exact ⟨u, by simpa using hu⟩
  | succ m ih =>
    intro s hms hag u hu
    let r := s - 1 - m
    have hs : s = r + 1 + m := by omega
    -- choose the driver so that the common column `m + 1` is white at tick `s`
    obtain ⟨u1, hu1, hw⟩ : ∃ u1, (∀ n, n < r → u1 n = u n) ∧ run u1 f s m = false := by
      by_cases hb : run u f s m = false
      · exact ⟨u, fun _ _ => rfl, hb⟩
      · refine ⟨flip u r, fun n hn => by simp [flip, show n ≠ r by omega], ?_⟩
        rw [hs, run_flip]; rw [hs] at hb; simpa using hb
    have hd : run u1 f s (m + 1) ≠ run u1 g s (m + 1) := by
      rw [run_early u1 u f r hu1 s (m + 1) (by omega), run_early u1 u g r hu1 s (m + 1) (by omega)]
      exact hu
    have hwg : run u1 g s m = false := by rw [← hag u1 m (by omega)]; exact hw
    have hag' : ∀ v i, i < m → run v f (s + 1) i = run v g (s + 1) i := by
      intro v i hi
      exact step_agree (v s) (run v f s) (run v g s) m (fun j hj => hag v j (by omega)) i hi
    have hd' : run u1 f (s + 1) m ≠ run u1 g (s + 1) m := by
      show step (u1 s) (run u1 f s) m ≠ step (u1 s) (run u1 g s) m
      cases m with
      | zero =>
        simp only [step]; rw [hw, hwg]
        cases hf : run u1 f s 1 <;> cases hg : run u1 g s 1 <;> simp_all
      | succ m =>
        simp only [step]; rw [hw, hwg, hag u1 m (by omega)]
        cases hf : run u1 f s (m + 2) <;> cases hg : run u1 g s (m + 2) <;> simp_all
    obtain ⟨u', hu'⟩ := ih (s + 1) (by omega) hag' u1 hd'
    exact ⟨u', by rwa [show s + 1 + m = s + (m + 1) by omega] at hu'⟩

theorem xor_left_inj {a x y : Bool} (h : xor a x = xor a y) : x = y := by
  cases a <;> cases x <;> cases y <;> simp_all

/-- When columns `1 .. k + 1` agree at tick `k`, a difference of `G_k` is column `k + 1` at
tick `k + 1`. -/
theorem odd_diff (f g : Nat → Bool) (k : Nat)
    (hev : ∀ i, i ≤ k → run zero f k i = run zero g k i) (hG : G f k ≠ G g k) :
    run zero f (k + 1) k ≠ run zero g (k + 1) k := by
  have hG' : (run zero f k k || run zero f k (k + 1)) ≠ (run zero g k k || run zero g k (k + 1)) :=
    hG
  intro h
  apply hG'
  cases k with
  | zero => exact xor_left_inj h
  | succ i =>
    change step (zero (i + 1)) (run zero f (i + 1)) (i + 1) =
      step (zero (i + 1)) (run zero g (i + 1)) (i + 1) at h
    simp only [step] at h
    rw [hev i (by omega)] at h
    exact xor_left_inj h

/-- **The first code difference is visible.** If the codes agree below `d` and differ at `d`,
some driver separates the outputs at tick `d`. -/
theorem separate (f g : Nat → Bool) (d : Nat) (hc : ∀ n, n < d → code f n = code g n)
    (hd : code f d ≠ code g d) : ∃ u, run u f d 0 ≠ run u g d 0 := by
  rcases (by omega : d % 2 = 0 ∨ d % 2 = 1) with hp | hp
  · -- `d = 2 k`: the cells `A_k` differ
    have hk : d = 2 * (d / 2) := by omega
    let k := d / 2
    have hA : A f k ≠ A g k := by rw [hk, code_even, code_even] at hd; exact hd
    have hag : ∀ v i, i < k → run v f k i = run v g k i := by
      intro v i hi
      obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨_, hod⟩ := inner v f g k' (fun n hn => hc n (by omega))
      have := hod (hc (2 * k' + 1) (by omega)) i (by omega)
      rwa [← hk'] at this
    have hdiff : run zero f k k ≠ run zero g k k := hA
    obtain ⟨u, hu⟩ := propagate f g k k (Nat.le_refl _) hag zero hdiff
    exact ⟨u, by rwa [show k + k = d by omega] at hu⟩
  · -- `d = 2 k + 1`: the cells `G_k` differ
    have hk : d = 2 * (d / 2) + 1 := by omega
    let k := d / 2
    have hG : G f k ≠ G g k := by rw [hk, code_odd, code_odd] at hd; exact hd
    have hev : ∀ v i, i ≤ k → run v f k i = run v g k i :=
      fun v => (inner v f g k (fun n hn => hc n (by omega))).1
    have hag : ∀ v i, i < k → run v f (k + 1) i = run v g (k + 1) i :=
      fun v i hi => step_agree (v k) _ _ k (hev v) i hi
    have hdiff := odd_diff f g k (hev zero) hG
    obtain ⟨u, hu⟩ := propagate f g k (k + 1) (by omega) hag zero hdiff
    exact ⟨u, by rwa [show k + 1 + k = d by omega] at hu⟩

/-- **The code is exactly the observable.** Two right halves have equal outputs under every
driver at every tick if and only if they have the same two-bit code. -/
theorem outputs_eq_iff_code_eq (f g : Nat → Bool) :
    (∀ u t, run u f t 0 = run u g t 0) ↔ (∀ n, code f n = code g n) := by
  constructor
  · intro H n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      apply Classical.byContradiction
      intro hn
      obtain ⟨u, hu⟩ := separate f g n ih hn
      exact hu (H u n)
  · exact output_eq_of_code_eq f g

/-! ### The edge view and the uniqueness of the single-seed right half -/

/-- `pre x d = x (d - 1) || x (d - 2)`, with white cells below depth `0`. -/
def pre (x : Nat → Bool) : Nat → Bool
  | 0 => false
  | 1 => x 0
  | d + 2 => x (d + 1) || x d

/-- One tick seen from the moving right edge, depth `d` from the edge: `U x = x ⊕ (2x ∨ 4x)`. -/
def U (x : Nat → Bool) (d : Nat) : Bool := xor (x d) (pre x d)

def Ui : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, x => x
  | k + 1, x => U (Ui k x)

theorem Ui_add (x : Nat → Bool) (b : Nat) : ∀ a, Ui (a + b) x = Ui a (Ui b x) := by
  intro a
  induction a with
  | zero => simp [Ui]
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega]; simp only [Ui]; rw [ih]

/-- Agreement at the depths below `n`. -/
def Agree (n : Nat) (x y : Nat → Bool) : Prop := ∀ d, d < n → x d = y d

theorem pre_agree {n : Nat} {x y : Nat → Bool} (h : Agree n x y) (d : Nat) (hd : d ≤ n) :
    pre x d = pre y d := by
  match d, hd with
  | 0, _ => rfl
  | 1, hd => simp only [pre]; exact h 0 (by omega)
  | d + 2, hd => simp only [pre]; rw [h (d + 1) (by omega), h d (by omega)]

theorem Ui_agree {n : Nat} {x y : Nat → Bool} (h : Agree n x y) : ∀ k, Agree n (Ui k x) (Ui k y) := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    intro d hd
    simp only [Ui, U]
    rw [ih d hd, pre_agree ih d (by omega)]

def flipAt (x : Nat → Bool) (d : Nat) : Nat → Bool := fun e => if e = d then !x e else x e

theorem Ui_flip (x : Nat → Bool) (d : Nat) : ∀ k, Ui k (flipAt x d) d = !Ui k x d := by
  have low : Agree d (flipAt x d) x := fun e he => by simp [flipAt, show e ≠ d by omega]
  intro k
  induction k with
  | zero => simp [Ui, flipAt]
  | succ k ih =>
    simp only [Ui, U]
    rw [ih, pre_agree (Ui_agree low k) d (Nat.le_refl d)]
    cases Ui k x d <;> simp

/-- The change of depth `n` over `k` ticks depends only on the depths below `n`. -/
theorem drift_dep {n : Nat} {z z' : Nat → Bool} (h : Agree n z z') (k : Nat) :
    xor (Ui k z n) (z n) = xor (Ui k z' n) (z' n) := by
  by_cases hz : z n = z' n
  · have h' : Agree (n + 1) z z' := fun e he => by
      rcases (by omega : e < n ∨ e = n) with l | l
      · exact h e l
      · rw [l]; exact hz
    rw [Ui_agree h' k n (by omega), hz]
  · have h' : Agree (n + 1) (flipAt z n) z' := fun e he => by
      rcases (by omega : e < n ∨ e = n) with l | l
      · simp [flipAt, show e ≠ n by omega]; exact h e l
      · subst l; simp [flipAt]; cases hz1 : z e <;> cases hz2 : z' e <;> simp_all
    have e1 := Ui_agree h' k n (by omega)
    rw [Ui_flip] at e1
    have e2 : z' n = !z n := by cases h1 : z n <;> cases h2 : z' n <;> simp_all
    rw [← e1, e2]; cases Ui k z n <;> cases z n <;> rfl

/-- The edge view is periodic: `2 ^ n` ticks return every depth below `n`. -/
theorem Ui_period : ∀ n x, Agree n (Ui (2 ^ n) x) x := by
  intro n
  induction n with
  | zero => intro x d hd; omega
  | succ n ih =>
    intro x d hd
    have e : Ui (2 ^ (n + 1)) x = Ui (2 ^ n) (Ui (2 ^ n) x) := by
      rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by rw [Nat.pow_succ]; omega, Ui_add]
    rw [e]
    have hy := ih x
    rcases (by omega : d < n ∨ d = n) with l | l
    · rw [ih (Ui (2 ^ n) x) d l, hy d l]
    · subst l
      have k := drift_dep hy (2 ^ d)
      revert k
      cases Ui (2 ^ d) (Ui (2 ^ d) x) d <;> cases Ui (2 ^ d) x d <;> cases x d <;> simp

theorem Ui_period_mul (n : Nat) (x : Nat → Bool) : ∀ m, Agree n (Ui (m * 2 ^ n) x) x := by
  intro m
  induction m with
  | zero => intro d _; simp [Ui]
  | succ m ih =>
    intro d hd
    rw [Nat.succ_mul, Nat.add_comm, Ui_add, Ui_period n (Ui (m * 2 ^ n) x) d hd, ih d hd]

/-- The top black depth climbs two depths per tick. -/
theorem Ui_top (x : Nat → Bool) (j : Nat) (hj : x j = true) (hz : ∀ d, j < d → x d = false) :
    ∀ t, Ui t x (j + 2 * t) = true ∧ ∀ d, j + 2 * t < d → Ui t x d = false := by
  intro t
  induction t with
  | zero => exact ⟨hj, hz⟩
  | succ t ih =>
    obtain ⟨a, b⟩ := ih
    refine ⟨?_, fun d hd => ?_⟩
    · rw [show j + 2 * (t + 1) = (j + 2 * t) + 2 by omega]
      simp only [Ui, U, pre]
      rw [b _ (by omega), b _ (by omega), a]; rfl
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      simp only [Ui, U, pre]
      rw [b _ (by omega), b _ (by omega), b _ (by omega)]; rfl

theorem Ui_white : ∀ t d, Ui t (fun _ => false) d = false := by
  intro t
  induction t with
  | zero => intro d; rfl
  | succ t ih =>
    intro d
    simp only [Ui, U]
    match d with
    | 0 => simp [pre, ih]
    | 1 => simp [pre, ih]
    | d + 2 => simp [pre, ih]

theorem exists_top (x : Nat → Bool) : ∀ n, (∃ d, d < n ∧ x d = true) →
    ∃ j, j < n ∧ x j = true ∧ ∀ d, j < d → d < n → x d = false := by
  intro n
  induction n with
  | zero => intro ⟨d, hd, _⟩; omega
  | succ n ih =>
    intro h
    by_cases hn : x n = true
    · exact ⟨n, by omega, hn, fun d h1 h2 => by omega⟩
    · obtain ⟨j, h1, h2, h3⟩ := ih (by
        obtain ⟨d, hd, hx⟩ := h
        exact ⟨d, by rcases (by omega : d < n ∨ d = n) with l | l
                     · exact l
                     · subst l; exact absurd hx hn, hx⟩)
      refine ⟨j, by omega, h2, fun d hd1 hd2 => ?_⟩
      rcases (by omega : d < n ∨ d = n) with l | l
      · exact h3 d hd1 l
      · subst l; simpa using hn

/-- A row of width `n`: white from column `n + 1` on. -/
def Width (n : Nat) (f : Nat → Bool) : Prop := ∀ i, n ≤ i → f i = false

theorem run_white {n : Nat} {f : Nat → Bool} (hf : Width n f) (u : Nat → Bool) :
    ∀ k j, n + k ≤ j → run u f k j = false := by
  intro k
  induction k with
  | zero => intro j hj; exact hf j (by omega)
  | succ k ih =>
    intro j hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    show step (u k) (run u f k) (j' + 1) = false
    simp only [step]
    rw [ih j' (by omega), ih (j' + 1) (by omega), ih (j' + 2) (by omega)]; rfl

/-- The row read from its right end: depth `d` is column `n - d`. -/
def edge0 (n : Nat) (f : Nat → Bool) : Nat → Bool := fun d => if d < n then f (n - 1 - d) else false

/-- Seen from its moving right end, a row of width `n` evolves by `U`, whatever the driver. -/
theorem run_edge {n : Nat} {f : Nat → Bool} (hf : Width n f) (u : Nat → Bool) :
    ∀ k d, d < n → run u f k (n + k - 1 - d) = Ui k (edge0 n f) d := by
  intro k
  induction k with
  | zero => intro d hd; simp [Ui, edge0, hd, run]
  | succ k ih =>
    intro d hd
    obtain ⟨j', hj'⟩ : ∃ j', n + (k + 1) - 1 - d = j' + 1 := ⟨n + k - 1 - d, by omega⟩
    rw [hj']
    show step (u k) (run u f k) (j' + 1) = U (Ui k (edge0 n f)) d
    simp only [step, U]
    rw [show j' = n + k - 1 - d by omega, ih d hd]
    congr 1
    match d, hd with
    | 0, _ =>
      simp only [pre]
      rw [run_white hf u k _ (by omega), run_white hf u k _ (by omega)]; rfl
    | 1, hd =>
      simp only [pre]
      rw [show n + k - 1 - 1 + 1 = n + k - 1 - 0 by omega, ih 0 (by omega),
        run_white hf u k _ (by omega)]; simp
    | e + 2, hd =>
      simp only [pre]
      rw [show n + k - 1 - (e + 2) + 1 = n + k - 1 - (e + 1) by omega,
        show n + k - 1 - (e + 2) + 2 = n + k - 1 - e by omega, ih (e + 1) (by omega), ih e (by omega)]

theorem A_edge {n : Nat} {f : Nat → Bool} (hf : Width n f) (hn : 1 ≤ n) (k : Nat) :
    A f k = Ui k (edge0 n f) (n - 1) := by
  have := run_edge hf zero k (n - 1) (by omega)
  rw [show n + k - 1 - (n - 1) = k by omega] at this
  exact this

theorem G_edge {n : Nat} {f : Nat → Bool} (hf : Width n f) (hn : 2 ≤ n) (k : Nat) :
    G f k = (Ui k (edge0 n f) (n - 1) || Ui k (edge0 n f) (n - 2)) := by
  have := run_edge hf zero k (n - 2) (by omega)
  rw [show n + k - 1 - (n - 2) = k + 1 by omega] at this
  simp only [G]; rw [A_edge hf (by omega), this]

/-! ### The single seed -/

open Rule30Jen (cell rule)

theorem cell_right_false : ∀ (t : Nat) (p : Int), (t : Int) < p → cell t p = false
  | 0, p, h => by simp [cell]; omega
  | t + 1, p, h => by
    show rule (cell t (p - 1)) (cell t p) (cell t (p + 1)) = false
    rw [cell_right_false t (p - 1) (by omega), cell_right_false t p (by omega),
      cell_right_false t (p + 1) (by omega)]
    rfl

/-- The right half of the single seed at time `n`: column `i + 1` is `cell n (i + 1)`. -/
def R (n : Nat) : Nat → Bool := fun i => cell n ((i : Int) + 1)

theorem R_width (n : Nat) : Width n (R n) := fun i hi => cell_right_false n _ (by omega)

def delta : Nat → Bool := fun d => decide (d = 0)

/-- The right edge of the single seed, `cell t (t - d)`, is `U ^ t` of one black cell. -/
theorem seed_edge : ∀ (t d : Nat), cell t ((t : Int) - d) = Ui t delta d := by
  intro t
  induction t with
  | zero => intro d; simp [cell, Ui, delta]
  | succ t ih =>
    intro d
    show rule (cell t (((t + 1 : Nat) : Int) - d - 1)) (cell t (((t + 1 : Nat) : Int) - d))
      (cell t (((t + 1 : Nat) : Int) - d + 1)) = U (Ui t delta) d
    simp only [rule, U]
    rw [show ((t + 1 : Nat) : Int) - d - 1 = (t : Int) - d by omega, ih d]
    congr 1
    match d with
    | 0 =>
      simp only [pre]
      rw [cell_right_false t _ (by omega), cell_right_false t _ (by omega)]; rfl
    | 1 =>
      simp only [pre]
      rw [show ((t + 1 : Nat) : Int) - ((1 : Nat) : Int) = (t : Int) - ((0 : Nat) : Int) by omega, ih 0,
        cell_right_false t _ (by omega)]; simp
    | e + 2 =>
      simp only [pre]
      rw [show ((t + 1 : Nat) : Int) - ((e + 2 : Nat) : Int) = (t : Int) - ((e + 1 : Nat) : Int) by omega,
        show (t : Int) - ((e + 1 : Nat) : Int) + 1 = (t : Int) - ((e : Nat) : Int) by omega,
        ih (e + 1), ih e]

theorem R_edge (n : Nat) : Agree n (edge0 n (R n)) (Ui n delta) := by
  intro d hd
  simp only [edge0, hd, ite_true, R]
  rw [show ((n - 1 - d : Nat) : Int) + 1 = (n : Int) - d by omega, seed_edge]

/-- Observations at depths `n - 1` and `n - 2` locate the top black depth below `n`. -/
theorem obs_top (n : Nat) (hn : 2 ≤ n) (x : Nat → Bool) (j : Nat) (hj0 : j < n)
    (hj : x j = true) (hz : ∀ d, j < d → x d = false) :
    (∀ t, j + 2 * t + 2 < n → (Ui t x (n - 1) || Ui t x (n - 2)) = false) ∧
    (Ui ((n - 1 - j) / 2) x (n - 1) || Ui ((n - 1 - j) / 2) x (n - 2)) = true ∧
    Ui ((n - 1 - j) / 2) x (n - 1) = decide ((n - 1 - j) % 2 = 0) := by
  have top := Ui_top x j hj hz
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [(top t).2 (n - 1) (by omega), (top t).2 (n - 2) (by omega)]; rfl
  · rcases (by omega : (n - 1 - j) % 2 = 0 ∨ (n - 1 - j) % 2 = 1) with h | h
    · have := (top ((n - 1 - j) / 2)).1
      rw [show j + 2 * ((n - 1 - j) / 2) = n - 1 by omega] at this
      rw [this]; rfl
    · have := (top ((n - 1 - j) / 2)).1
      rw [show j + 2 * ((n - 1 - j) / 2) = n - 2 by omega] at this
      rw [this]; simp
  · rcases (by omega : (n - 1 - j) % 2 = 0 ∨ (n - 1 - j) % 2 = 1) with h | h
    · have := (top ((n - 1 - j) / 2)).1
      rw [show j + 2 * ((n - 1 - j) / 2) = n - 1 by omega] at this
      rw [this, h]; rfl
    · rw [(top ((n - 1 - j) / 2)).2 (n - 1) (by omega), h]; rfl

/-- **Uniqueness of the single-seed right half.** Among rows of width `n ≥ 2`, the right half
of the single seed at time `n` is the only one with its two-bit code; equivalently (by
`outputs_eq_iff_code_eq`), the only one whose outputs agree with it under every driver. -/
theorem code_unique (n : Nat) (hn : 2 ≤ n) (f : Nat → Bool) (hf : Width n f)
    (hc : ∀ m, code f m = code (R n) m) : ∀ i, i < n → f i = R n i := by
  let N := 2 ^ n
  have hN : 1 ≤ N := Nat.one_le_two_pow
  let M := (N - 1) * n
  have hMn : M + n = n * N := by
    show (N - 1) * n + n = n * N
    rw [Nat.mul_comm n N]; rw [Nat.sub_mul, Nat.one_mul]; have : n ≤ N * n := Nat.le_mul_of_pos_left n hN
    omega
  let a := edge0 n (R n)
  let b := edge0 n f
  -- observations of `b` and `a` agree at every tick
  have oA : ∀ k, Ui k b (n - 1) = Ui k a (n - 1) := by
    intro k
    have := hc (2 * k); rw [code_even, code_even, A_edge hf (by omega), A_edge (R_width n) (by omega)] at this
    exact this
  have oG : ∀ k, (Ui k b (n - 1) || Ui k b (n - 2)) = (Ui k a (n - 1) || Ui k a (n - 2)) := by
    intro k
    have := hc (2 * k + 1); rw [code_odd, code_odd, G_edge hf hn, G_edge (R_width n) hn] at this
    exact this
  -- `M` ticks after `a` the edge is one black cell
  have aM : Agree n (Ui M a) delta := by
    intro d hd
    rw [Ui_agree (R_edge n) M d hd, ← Ui_add, hMn]
    exact Ui_period_mul n delta n d hd
  let v := Ui M b
  let v' : Nat → Bool := fun d => if d < n then v d else false
  have vv : Agree n v' v := fun d hd => by simp [v', hd]
  have sA : ∀ t, Ui t v' (n - 1) = Ui t delta (n - 1) := by
    intro t
    rw [Ui_agree vv t _ (by omega), show Ui t v = Ui (t + M) b from (Ui_add b M t).symm, oA,
      Ui_add, Ui_agree aM t _ (by omega)]
  have sG : ∀ t, (Ui t v' (n - 1) || Ui t v' (n - 2)) = (Ui t delta (n - 1) || Ui t delta (n - 2)) := by
    intro t
    rw [Ui_agree vv t (n - 1) (by omega), Ui_agree vv t (n - 2) (by omega),
      show Ui t v = Ui (t + M) b from (Ui_add b M t).symm, oG, Ui_add, Ui_agree aM t (n - 1) (by omega),
      Ui_agree aM t (n - 2) (by omega)]
  have dtop := obs_top n hn delta 0 (by omega) rfl (fun d hd => by simp [delta]; omega)
  simp only [Nat.sub_zero, Nat.zero_add] at dtop
  -- `v'` is one black cell
  have vd : Agree n v' delta := by
    by_cases hex : ∃ d, d < n ∧ v' d = true
    · obtain ⟨j, hjn, hj, hjz⟩ := exists_top v' n hex
      have hz : ∀ d, j < d → v' d = false := fun d hd => by
        by_cases l : d < n
        · exact hjz d hd l
        · simp [v', l]
      have vtop := obs_top n hn v' j hjn hj hz
      have t1 : (n - 1 - j) / 2 = (n - 1) / 2 := by
        apply Classical.byContradiction; intro hne
        rcases (by omega : (n - 1 - j) / 2 < (n - 1) / 2 ∨ (n - 1) / 2 < (n - 1 - j) / 2) with l | l
        · have := sG ((n - 1 - j) / 2)
          rw [vtop.2.1, dtop.1 _ (by omega)] at this; exact absurd this (by decide)
        · have := sG ((n - 1) / 2)
          rw [vtop.1 _ (by omega), dtop.2.1] at this
          exact absurd this (by decide)
      have p1 := sA ((n - 1 - j) / 2)
      rw [vtop.2.2, t1, dtop.2.2] at p1
      have hj0 : j = 0 := by
        have h1 : (n - 1 - j) % 2 = (n - 1) % 2 := by
          rcases Nat.mod_two_eq_zero_or_one (n - 1 - j) with q1 | q1 <;>
            rcases Nat.mod_two_eq_zero_or_one (n - 1) with q2 | q2 <;> simp [q1, q2] at p1 <;> omega
        omega
      subst hj0
      intro d hd
      rcases (by omega : d = 0 ∨ 0 < d) with l | l
      · subst l; rw [hj]; rfl
      · rw [hjz d l hd]; simp [delta]; omega
    · exfalso
      have hw : ∀ d, v' d = false := fun d => by
        by_cases l : d < n
        · cases h : v' d
          · rfl
          · exact absurd ⟨d, l, h⟩ hex
        · simp [v', l]
      have : v' = fun _ => false := funext hw
      have := sG ((n - 1) / 2)
      rw [‹v' = fun _ => false›, Ui_white, Ui_white, dtop.2.1] at this
      exact absurd this (by decide)
  -- back to the start: `b` agrees with `a`
  have hb : Agree n b a := by
    intro d hd
    have e1 : Ui n v d = b d := by
      show Ui n (Ui M b) d = b d
      rw [← Ui_add, Nat.add_comm, hMn]
      exact Ui_period_mul n b n d hd
    rw [← e1, ← Ui_agree vv n d hd, Ui_agree vd n d hd]
    exact (R_edge n d hd).symm
  intro i hi
  have := hb (n - 1 - i) (by omega)
  simp only [b, a, edge0, show n - 1 - i < n by omega, ite_true,
    show n - 1 - (n - 1 - i) = i by omega] at this
  exact this

/-! ### Protection of the outer tail of the single-seed right half -/

/-- Agreement on columns `1 .. w` loses at most one column per tick. -/
theorem lose (u f g : Nat → Bool) (s w : Nat) (h : ∀ i, i < w → run u f s i = run u g s i) :
    ∀ j i, i + j < w → run u f (s + j) i = run u g (s + j) i := by
  intro j
  induction j with
  | zero => intro i hi; exact h i (by omega)
  | succ j ih =>
    intro i hi
    show step (u (s + j)) (run u f (s + j)) i = step (u (s + j)) (run u g (s + j)) i
    exact step_agree _ _ _ (i + 1) (fun e he => ih e (by omega)) i (by omega)

/-- A black common cell at the inner end of the agreement keeps its width for one tick. -/
theorem keep (u f g : Nat → Bool) (s w : Nat) (hw : 1 ≤ w)
    (h : ∀ i, i < w → run u f s i = run u g s i) (hb : run u g s (w - 1) = true) :
    ∀ i, i < w → run u f (s + 1) i = run u g (s + 1) i := by
  intro i hi
  show step (u s) (run u f s) i = step (u s) (run u g s) i
  by_cases hl : i + 1 < w
  · exact step_agree _ _ _ (i + 1) (fun e he => h e (by omega)) i (by omega)
  · have hi' : i = w - 1 := by omega
    have hbf : run u f s i = true := by rw [h i hi, hi']; exact hb
    have hbg : run u g s i = true := by rw [hi']; exact hb
    cases i with
    | zero => simp only [step]; rw [hbf, hbg]; simp
    | succ i => simp only [step]; rw [hbf, hbg, h i (by omega)]; simp

/-- Driven by the center of the single seed, the right half of time `n` is the seed itself. -/
theorem real_run (n : Nat) (u : Nat → Bool) : ∀ k i, k ≤ i → run u (R n) k i = cell (n + k) ((i : Int) + 1) := by
  intro k
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    show step (u k) (run u (R n) k) (i' + 1) = cell (n + k + 1) (((i' + 1 : Nat) : Int) + 1)
    simp only [step]
    rw [ih i' (by omega), ih (i' + 1) (by omega), ih (i' + 2) (by omega)]
    show _ = rule (cell (n + k) (((i' + 1 : Nat) : Int) + 1 - 1)) (cell (n + k) (((i' + 1 : Nat) : Int) + 1))
      (cell (n + k) (((i' + 1 : Nat) : Int) + 1 + 1))
    rw [show ((i' + 1 : Nat) : Int) + 1 - 1 = (i' : Int) + 1 by omega,
      show ((i' + 1 + 1 : Nat) : Int) + 1 = ((i' + 1 : Nat) : Int) + 1 + 1 by omega]
    rfl

def ones : Nat → Bool := fun _ => true

theorem U_ones : U ones = delta := by
  funext d
  match d with
  | 0 => rfl
  | 1 => rfl
  | d + 2 => rfl

/-- One tick before a multiple of `2 ^ m`, the depths below `m` of the seed's right edge are
black. -/
theorem seed_black (m c : Nat) (hc : 1 ≤ c) : Agree m (Ui (c * 2 ^ m - 1) delta) ones := by
  have h1 : 1 ≤ c * 2 ^ m := Nat.mul_le_mul hc Nat.one_le_two_pow
  have e : Ui (c * 2 ^ m) ones = Ui (c * 2 ^ m - 1) delta := by
    rw [show c * 2 ^ m = (c * 2 ^ m - 1) + 1 by omega, Ui_add]
    show Ui (c * 2 ^ m - 1) (U ones) = _
    rw [U_ones, show c * 2 ^ m - 1 + 1 - 1 = c * 2 ^ m - 1 by omega]
  rw [← e]
  exact Ui_period_mul m ones c

/-- The schedule of waiting ticks: each one at a multiple of the next modulus. -/
def ks (D : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ks D i + 2 ^ (D + 2 * ks D i - i + 1)

theorem ks_ge (D : Nat) : ∀ i, i ≤ ks D i := by
  intro i
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    show i + 1 ≤ ks D i + 2 ^ (D + 2 * ks D i - i + 1)
    have : 1 ≤ 2 ^ (D + 2 * ks D i - i + 1) := Nat.one_le_two_pow
    omega

theorem ks_mono (D : Nat) : ∀ i j, i ≤ j → ks D i ≤ ks D j := by
  intro i j hij
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    rcases (by omega : i = j + 1 ∨ i ≤ j) with h | h
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_trans (ih h) (Nat.le_add_right _ _)

/-- The modulus exponent of the `i`-th wait. -/
def mm (D i : Nat) : Nat := D + 2 * ks D i - i + 1

theorem mm_mono (D : Nat) : ∀ i j, i ≤ j → mm D i ≤ mm D j := by
  intro i j hij
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    rcases (by omega : i = j + 1 ∨ i ≤ j) with h | h
    · rw [h]; exact Nat.le_refl _
    · refine Nat.le_trans (ih h) ?_
      have g := ks_ge D j
      have : ks D (j + 1) = ks D j + 2 ^ (D + 2 * ks D j - j + 1) := rfl
      have : 1 ≤ 2 ^ (D + 2 * ks D j - j + 1) := Nat.one_le_two_pow
      simp only [mm]; omega

theorem ks_dvd (D i : Nat) : ∀ j, i ≤ j → 2 ^ mm D i ∣ ks D j - ks D i := by
  intro j hij
  induction j with
  | zero => rw [show i = 0 by omega]; simp
  | succ j ih =>
    rcases (by omega : i = j + 1 ∨ i ≤ j) with h | h
    · rw [h]; simp
    · have e : ks D (j + 1) - ks D i = (ks D j - ks D i) + 2 ^ mm D j := by
        have hm := ks_mono D i j h
        have hdef : ks D (j + 1) = ks D j + 2 ^ mm D j := rfl
        rw [hdef]; exact Nat.sub_add_comm hm
      rw [e]
      exact Nat.dvd_add (ih h) (Nat.pow_dvd_pow 2 (mm_mono D i j h))

/-- The outputs of the right half of time `n` do not see its columns beyond `n - D` for `n + L`
ticks, whatever the common driver and whatever replaces those columns. -/
def Protected (D L n : Nat) : Prop :=
  ∀ (f u : Nat → Bool), (∀ i, i < n - D → f i = R n i) →
    ∀ t, t < n + L → run u f t 0 = run u (R n) t 0

/-- **Tail protection.** For every `D ≥ 1` and `L`, along a whole arithmetic progression of ages
`n` the right half of the single seed can have all its columns beyond `n - D` replaced, by any
finite or infinite tail, without changing its outputs for `n + L` ticks under any common
driver. -/
theorem tail_protection (D L : Nat) (hD : 1 ≤ D) :
    ∃ Q K N, 0 < Q ∧ ∀ n, N ≤ n → Q ∣ n + K + 1 → Protected D L n := by
  let J := D + L
  let K := ks D (J - 1)
  refine ⟨2 ^ mm D (J - 1), K, D + 2 * K + 2, Nat.two_pow_pos _, ?_⟩
  intro n hn hQ f u hf
  have hK : K = ks D (J - 1) := rfl
  -- the wait ticks see black cells
  have black : ∀ i, i ≤ J - 1 → run u (R n) (ks D i) (n - D - ks D i + i - 1) = true := by
    intro i hi
    have hk := ks_mono D i (J - 1) hi
    have hki := ks_ge D i
    rw [real_run n u _ _ (by omega)]
    have hdv : 2 ^ mm D i ∣ n + ks D i + 1 := by
      have a1 : 2 ^ mm D i ∣ n + K + 1 :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (mm_mono D i (J - 1) hi)) hQ
      have a2 := ks_dvd D i (J - 1) hi
      have e : n + K + 1 = (K - ks D i) + (n + ks D i + 1) := by omega
      rw [e] at a1
      exact (Nat.dvd_add_right a2).mp a1
    obtain ⟨c, hc⟩ := hdv
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc; omega
      · exact h
    have hb := seed_black (mm D i) c hc1 (D + 2 * ks D i - i) (by simp only [mm]; omega)
    rw [show c * 2 ^ mm D i - 1 = n + ks D i by rw [Nat.mul_comm]; omega, ← seed_edge] at hb
    rw [show ((n - D - ks D i + i - 1 : Nat) : Int) + 1 = ((n + ks D i : Nat) : Int) - ((D + 2 * ks D i - i : Nat) : Int)
      by omega]
    exact hb
  -- invariant at the wait ticks
  have inv : ∀ i, i ≤ J - 1 → ∀ e, e < n - D - ks D i + i →
      run u f (ks D i) e = run u (R n) (ks D i) e := by
    intro i
    induction i with
    | zero => intro _ e he; exact hf e (by simp [ks] at he; omega)
    | succ i ih =>
      intro hi e he
      have hk := ks_mono D (i + 1) (J - 1) hi
      have hk0 := ks_mono D i (i + 1) (by omega)
      have hki := ks_ge D i
      have hp1 : 1 ≤ 2 ^ mm D i := Nat.one_le_two_pow
      have hdef0 : ks D (i + 1) = ks D i + 2 ^ mm D i := rfl
      have step1 := keep u f (R n) (ks D i) (n - D - ks D i + i) (by omega) (ih (by omega))
        (black i (by omega))
      have hdef : ks D (i + 1) = ks D i + 2 ^ mm D i := rfl
      have := lose u f (R n) (ks D i + 1) (n - D - ks D i + i) step1 (2 ^ mm D i - 1) e (by omega)
      rwa [show ks D i + 1 + (2 ^ mm D i - 1) = ks D (i + 1) by
        rw [hdef]; have : 1 ≤ 2 ^ mm D i := Nat.one_le_two_pow; omega] at this
  intro t ht
  have hkJ := ks_ge D (J - 1)
  by_cases early : t < n - D
  · exact lose u f (R n) 0 (n - D) (fun i hi => hf i hi) t 0 (by omega) |> fun h => by
      simpa using h
  · have last := keep u f (R n) K (n - D - K + (J - 1)) (by omega) (inv (J - 1) (Nat.le_refl _))
      (black (J - 1) (Nat.le_refl _))
    have := lose u f (R n) (K + 1) (n - D - K + (J - 1)) last (t - (K + 1)) 0 (by omega)
    rwa [show K + 1 + (t - (K + 1)) = t by omega] at this

end Rule30DrivenRightCode
end Ruliology.CellularAutomata
