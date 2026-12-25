module

public import Ruliology.CellularAutomata.Rule30NonSyncGenerations
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Common
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Valuation-dependent entropy contraction below λ across all positive time gaps

Let `X` be the non-synchronizing subshift of Rule 30 (`Rule30NonSyncGenerations.NonSyncRow`,
bi-infinite binary rows avoiding `0 1^(3k+1) 0`), whose spatial growth rate is the unique positive
real root `λ ≈ 1.69562077` of `λ^3 = λ^2 + 2`.

For every positive integer time gap `g ≥ 1`, put `m = 2 ^ v₂(g)` (`width g`). Using the first
nonzero binomial coefficient modulo `2` (`first_nonzero_choose`), general time-binomial difference
identities (`binomial_diff_identities`), run-length compression, and a single closed-form rational
super-eigenvector on the compressed window (`scalar_slack_iff`), we prove that there exist natural
numbers `p, q` with `0 < q` and

`p / q ≤ λ - (1 / 10) * λ ^ (-2 * m)`

such that every finite-history valid word count satisfies
`q^n * (validWords g hist r s (n + 1)).length ≤ 20 * p^n` (`all_gap_quantitative`, with
duplicate-free word lists by `words_nodup`), and the finset `globalFactors g (n + 1)` of
length-`(n + 1)` words occurring in Rule 30 rows `x` with `NonSyncRow x` and
`NonSyncRow (evol x g)` (`mem_globalFactors`) satisfies
`q^n * (globalFactors g (n + 1)).card ≤ 180 * 4^g * p^n` (`global_factor_word_count`).
-/

@[expose] public section

namespace Rule30Equivalents.AllGapContraction

def stepC (x : Int → Bool) (i : Int) : Bool := xor (x i) (x (i - 1) || x (i - 2))

def iterC : Nat → (Int → Bool) → (Int → Bool)
  | 0, x => x
  | n + 1, x => iterC n (stepC x)

def flipAt (x : Int → Bool) (j i : Int) : Bool := if i = j then !x i else x i
def diff (F : (Int → Bool) → Bool) (j : Int) (x : Int → Bool) : Bool :=
  xor (F (flipAt x j)) (F x)

private theorem iterC_succ (g : Nat) (x : Int → Bool) : iterC (g + 1) x = stepC (iterC g x) := by
  induction g generalizing x with
  | zero => rfl
  | succ g ih => exact ih (stepC x)

private theorem iterC_congr_left (g : Nat) {x y : Int → Bool} {i : Int}
    (h : ∀ j, j ≤ i → x j = y j) : iterC g x i = iterC g y i := by
  induction g generalizing i with
  | zero => exact h i le_rfl
  | succ g ih =>
    rw [iterC_succ, iterC_succ, stepC, stepC, ih (i := i) h,
      ih (i := i - 1) (fun j hj => h j (by omega)),
      ih (i := i - 2) (fun j hj => h j (by omega))]

/-! ## Time-binomial differences -/

def chooseMod2 (n k : Nat) : Bool := (Nat.choose n k % 2) == 1

def timeXor : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, F => xor (F 0) (timeXor n (fun t => F (t + 1)))

def B (g k : Nat) (i : Int) (x : Int → Bool) : Bool :=
  match k with
  | 0 => iterC g x i
  | l + 1 => timeXor g (fun t => chooseMod2 (g - (t + 1)) l && iterC t x i)

theorem first_nonzero_choose (g a : Nat) (hgap : g % 2 ^ (a + 1) = 2 ^ a) :
    (∀ k, 1 ≤ k → k < 2 ^ a → chooseMod2 g k = false) ∧ chooseMod2 g (2 ^ a) = true := by
  induction a generalizing g with
  | zero =>
    change g % 2 = 1 at hgap
    rw [pow_zero]
    exact ⟨fun k hk he => False.elim (by omega), by simp [chooseMod2, Nat.choose_one_right, hgap]⟩
  | succ a ih =>
    rw [pow_succ 2 (a + 1)] at hgap
    have he : g % 2 = 0 := by
      rw [← Nat.mod_mul_left_mod g (2 ^ (a + 1)) 2, hgap, pow_succ, Nat.mul_mod_left]
    have hd : g / 2 % 2 ^ (a + 1) = 2 ^ a := by
      rw [← Nat.mod_mul_left_div_self, hgap, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    obtain ⟨hz, ho⟩ := ih _ hd
    have lucas (k : Nat) : g.choose k % 2 =
        (Nat.choose 0 (k % 2) * (g / 2).choose (k / 2)) % 2 := by
      rw [← he]
      exact Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := g) (k := k)
    rw [pow_succ 2 a]
    constructor
    · intro k hk he'
      unfold chooseMod2
      rw [lucas]
      rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with e | e
      · rw [e, Nat.choose_zero_right, one_mul]
        exact hz (k / 2) (by omega) (by omega)
      · simp [e]
    · unfold chooseMod2
      rw [lucas, Nat.mul_mod_left, Nat.choose_zero_right, one_mul,
        Nat.mul_div_cancel _ (by decide : 0 < 2)]
      exact ho

private theorem xor_swap : ∀ a b c d : Bool,
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by decide

private theorem choose_zero (g : Nat) : chooseMod2 g 0 = true := by simp [chooseMod2]

private theorem choose_pascal (g k : Nat) :
    chooseMod2 (g + 1) (k + 1) = xor (chooseMod2 g k) (chooseMod2 g (k + 1)) := by
  unfold chooseMod2
  rw [Nat.choose_succ_succ', Nat.add_mod]
  have parity (m : Nat) : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases parity (g.choose k) with h | h <;>
    rcases parity (g.choose (k + 1)) with e | e <;> rw [h, e] <;> decide

private theorem B_head (g k : Nat) (i : Int) (x : Int → Bool) :
    B (g + 1) (k + 1) i x = xor (chooseMod2 g k && x i) (B g (k + 1) i (stepC x)) := by
  simp only [B, timeXor, Nat.add_sub_add_right, Nat.add_sub_cancel, iterC]

private theorem B_pascal (g k : Nat) (i : Int) (x : Int → Bool) :
    B (g + 1) (k + 1) i x = xor (B g k i x) (B g (k + 1) i x) := by
  induction g generalizing x with
  | zero => rw [B_head]; cases k <;> rfl
  | succ g ih =>
    rw [B_head (g + 1), ih, B_head g k i x]
    cases k with
    | zero =>
      rw [choose_zero, choose_zero, Bool.true_and]
      exact Bool.xor_left_comm _ _ _
    | succ k =>
      rw [choose_pascal, B_head g k i x, Bool.and_xor_distrib_right]
      exact xor_swap _ _ _ _

private theorem diff_xor (F G : (Int → Bool) → Bool) (j : Int) (x : Int → Bool) :
    diff (fun y => xor (F y) (G y)) j x = xor (diff F j x) (diff G j x) :=
  xor_swap _ _ _ _

private theorem diff_step (g : Nat) (i j : Int) (x : Int → Bool) :
    diff (B (g + 1) 0 i) j x = xor (diff (B g 0 i) j x)
      (xor (iterC g (flipAt x j) (i - 1) || iterC g (flipAt x j) (i - 2))
        (iterC g x (i - 1) || iterC g x (i - 2))) := by
  simp only [diff, B, iterC_succ, stepC]
  exact xor_swap _ _ _ _

theorem binomial_diff_identities (g k : Nat) (i : Int) (x : Int → Bool) :
    diff (B g k i) i x = chooseMod2 g k ∧
    diff (B g k i) (i - 1) x = xor (chooseMod2 g (k + 1)) (B g (k + 1) (i - 2) x) := by
  induction g generalizing k i with
  | zero =>
    cases k with
    | zero =>
      change xor (flipAt x i i) (x i) = true ∧ xor (flipAt x (i - 1) i) (x i) = false
      simp [flipAt, show i ≠ i - 1 by omega]
    | succ k => exact ⟨rfl, rfl⟩
  | succ g ih =>
    cases k with
    | zero =>
      have left (j t : Int) (h : t < j) : iterC g (flipAt x j) t = iterC g x t :=
        iterC_congr_left g (fun z hz => ite_eq_right (show z ≠ j by omega))
      have flip := (ih 0 (i - 1)).1
      rw [choose_zero] at flip
      change xor (iterC g (flipAt x (i - 1)) (i - 1)) (iterC g x (i - 1)) = true at flip
      have gate : ∀ a b c : Bool, xor a b = true →
          xor (a || c) (b || c) = xor true c := by decide
      rw [diff_step, diff_step, left i (i - 1) (by omega), left i (i - 2) (by omega),
        left (i - 1) (i - 2) (by omega), Bool.xor_self, Bool.xor_false,
        gate _ _ _ flip, (ih 0 i).1, (ih 0 i).2, choose_pascal g 0, B_pascal g 0]
      constructor
      · rw [choose_zero, choose_zero]
      · rw [choose_zero, Bool.xor_comm]
        exact xor_swap _ _ _ _
    | succ k =>
      rw [funext (B_pascal g k i), diff_xor, diff_xor, (ih k i).1, (ih (k + 1) i).1,
        (ih k i).2, (ih (k + 1) i).2, choose_pascal g k, choose_pascal g (k + 1),
        B_pascal g (k + 1)]
      exact ⟨rfl, xor_swap _ _ _ _⟩

private theorem diff_same_B (g k : Nat) (i : Int) (x : Int → Bool) :
    diff (B g k i) i x = chooseMod2 g k := (binomial_diff_identities g k i x).1

private theorem diff_prev_B (g k : Nat) (i : Int) (x : Int → Bool) :
    diff (B g k i) (i - 1) x = xor (chooseMod2 g (k + 1)) (B g (k + 1) (i - 2) x) :=
  (binomial_diff_identities g k i x).2

/-! ## The partial automaton on finite intervals -/

private def SyncAt (x : Int → Bool) (a : Int) (k : Nat) : Prop :=
  x a = false ∧ (∀ j : Nat, 1 ≤ j → j ≤ 3 * k + 1 → x (a + j) = true) ∧
  x (a + ↑(3 * k + 2)) = false

private def NoSync (x : Int → Bool) : Prop := ∀ a k, ¬ SyncAt x a k

private def NoSyncOn (x : Int → Bool) (l h : Int) : Prop :=
  ∀ a k, l ≤ a → a + ↑(3 * k + 2 : Nat) < h → ¬ SyncAt x a k

def phase (m : Nat) : Fin 3 := ⟨m % 3, Nat.mod_lt _ (by decide)⟩
private theorem phase_zero : phase 0 = 0 := rfl

def tau (r : Fin 3) (b : Bool) : Option (Fin 3) :=
  if b then some (phase (r.val + 1)) else if r.val = 1 then none else some 0

private theorem tau_phase (m : Nat) : tau (phase m) true = some (phase (m + 1)) :=
  congrArg some (show phase (m % 3 + 1) = phase (m + 1) from Fin.ext (Nat.mod_add_mod m 3 1))

private def Reads (x : Int → Bool) : Int → Fin 3 → Nat → Prop
  | _, _, 0 => True
  | i, r, n + 1 => ∃ s, tau r (x i) = some s ∧ Reads x (i + 1) s n

private theorem reads_of_noSyncOn {x : Int → Bool} {l h : Int} (hx : NoSyncOn x l h)
    (i : Int) (n : Nat) (hi : l ≤ i) (hn : i + n ≤ h) : ∃ r, Reads x i r n := by
  -- Once a zero has been read, the phase is forced by the trailing ones.
  have afterZero (t : Nat) (a : Int) (m : Nat) (ha : l ≤ a) (hz : x a = false)
      (ho : ∀ j : Nat, 1 ≤ j → j ≤ m → x (a + j) = true) (he : a + m + 1 + t ≤ h) :
      Reads x (a + m + 1) (phase m) t := by
    induction t generalizing a m with
    | zero => exact True.intro
    | succ t ih =>
      rw [Reads]
      cases e : x (a + m + 1) with
      | false =>
        have hm : m % 3 ≠ 1 := by
          intro eq
          obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
          apply hx a k ha (by omega)
          exact ⟨hz, ho, by rwa [show a + ↑(3 * k + 2) = a + ↑(3 * k + 1) + 1 by omega]⟩
        refine ⟨0, by simp [tau, phase, hm], ?_⟩
        simpa only [Int.natCast_zero, Int.add_zero, phase_zero] using
          ih (a + m + 1) 0 (by omega) e (by intros; omega) (by omega)
      | true =>
        refine ⟨phase (m + 1), tau_phase m, ?_⟩
        rw [show a + m + 1 + 1 = a + ↑(m + 1) + 1 by omega]
        refine ih a (m + 1) ha hz ?_ (by omega)
        intro j hj hj'
        by_cases hle : j ≤ m
        · exact ho j hj hle
        · rwa [show a + j = a + m + 1 by omega]
  induction n generalizing i with
  | zero => exact ⟨0, True.intro⟩
  | succ n ih =>
    cases e : x i with
    | false =>
      refine ⟨0, 0, by rw [e]; rfl, ?_⟩
      simpa only [Int.natCast_zero, Int.add_zero, phase_zero] using
        afterZero n i 0 hi e (by intros; omega) (by omega)
    | true =>
      obtain ⟨s, hs⟩ := ih (i + 1) (by omega) (by omega)
      have pred : ∀ s : Fin 3, ∃ r, tau r true = some s := by decide
      obtain ⟨r, hr⟩ := pred s
      exact ⟨r, s, by rwa [e], hs⟩


/-! ## Dependence on the strict past -/

def put (x : Int → Bool) (i : Int) (b : Bool) (j : Int) := if j = i then b else x j

private theorem put_self (x : Int → Bool) (i : Int) : put x i (x i) = x := by
  funext j
  by_cases e : j = i <;> simp [put, e]

private theorem put_agree {x y : Int → Bool} {i : Int} (h : ∀ j, j < i → x j = y j) (b : Bool) :
    ∀ j, j ≤ i → put x i b j = put y i b j := by
  intro j hj
  by_cases e : j = i
  · simp [put, e]
  · simp [put, e, h j (by omega)]

private theorem affine (F : (Int → Bool) → Bool) (x : Int → Bool) (i : Int) (b : Bool) :
    F (put x i b) = xor (F (put x i false)) (b && diff F i x) := by
  have flip : put x i (!x i) = flipAt x i := by
    funext j
    by_cases e : j = i <;> simp [put, flipAt, e]
  have pair : diff F i x = xor (F (put x i true)) (F (put x i false)) := by
    rw [diff, ← flip, ← congrArg F (put_self x i)]
    cases x i
    · rfl
    · exact Bool.xor_comm _ _
  rw [pair]
  cases b with
  | false => rw [Bool.false_and, Bool.xor_false]
  | true => rw [Bool.true_and, Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]

def f₀ (g : Nat) (i : Int) (x : Int → Bool) : Bool := xor (x i) (iterC g x i)

private theorem iterC_xor_self (g : Nat) (i : Int) (x : Int → Bool) :
    iterC g x i = xor (x i) (f₀ g i x) := by
  rw [f₀, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem B_congr_left (g k : Nat) {x y : Int → Bool} {i : Int}
    (h : ∀ j, j ≤ i → x j = y j) : B g k i x = B g k i y := by
  have eq (t : Nat) := iterC_congr_left t h
  cases k <;> simp only [B, eq]

-- Removing the diagonal term leaves a function of the strict past for every k.
private theorem intercept (g k : Nat) {x y : Int → Bool} {i : Int}
    (h : ∀ j, j < i → x j = y j) :
    xor (x i && chooseMod2 g k) (B g k i x) = xor (y i && chooseMod2 g k) (B g k i y) := by
  have erase (z : Int → Bool) :
      xor (z i && chooseMod2 g k) (B g k i z) = B g k i (put z i false) := by
    have e := affine (B g k i) z i (z i)
    rw [put_self, diff_same_B] at e
    rw [e, Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]
  rw [erase, erase, B_congr_left g k (put_agree h false)]

private theorem f₀_congr_left (g : Nat) {x y : Int → Bool} {i : Int}
    (h : ∀ j, j < i → x j = y j) : f₀ g i x = f₀ g i y := by
  simpa only [choose_zero, Bool.and_true, B, f₀] using intercept g 0 h

/-! ## Scanning a word. The column i is the next position to overwrite. -/

structure Cut where
  x : Int → Bool
  i : Int
  r : Fin 3
  s : Fin 3

def child (g : Nat) : Option Cut → Bool → Option Cut
  | none, _ => none
  | some a, b =>
    match tau a.r b, tau a.s (xor b (f₀ g a.i a.x)) with
    | some p, some q => some ⟨put a.x a.i b, a.i + 1, p, q⟩
    | _, _ => none

def words (g : Nat) : Nat → Option Cut → List (List Bool)
  | 0, none => []
  | 0, some _ => [[]]
  | n + 1, z => (words g n (child g z false)).map (false :: ·) ++
      (words g n (child g z true)).map (true :: ·)

def validWords (g : Nat) (hist : Int → Bool) (r s : Fin 3) (n : Nat) :=
  words g n (some ⟨hist, 0, r, s⟩)

private theorem words_none (g n : Nat) : words g n none = [] := by
  induction n <;> simp [words, child, *]

theorem words_nodup (g n : Nat) (z : Option Cut) : (words g n z).Nodup := by
  induction n generalizing z with
  | zero => cases z <;> simp [words]
  | succ n ih =>
    rw [words, List.nodup_append]
    have inj (b : Bool) : Function.Injective (fun w : List Bool => b :: w) :=
      fun _ _ h => (List.cons.inj h).2
    refine ⟨List.Nodup.map (inj false) (ih _), List.Nodup.map (inj true) (ih _), ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp

private def writeWord : (Int → Bool) → Int → List Bool → (Int → Bool)
  | x, _, [] => x
  | x, i, b :: w => writeWord (put x i b) (i + 1) w

private theorem write_left (x : Int → Bool) (i : Int) (w : List Bool) (j : Int) (hj : j < i) :
    writeWord x i w j = x j := by
  induction w generalizing x i with
  | nil => rfl
  | cons b w ih =>
    rw [writeWord, ih (put x i b) (i + 1) (by omega), put, ite_eq_right (show j ≠ i by omega)]

private def Fits (g : Nat) (a : Cut) (n : Nat) (w : List Bool) : Prop :=
  w.length = n ∧ Reads (writeWord a.x a.i w) a.i a.r n ∧
    Reads (iterC g (writeWord a.x a.i w)) a.i a.s n

private def validWord (g : Nat) (hist : Int → Bool) (r s : Fin 3) (n : Nat) (w : List Bool) : Prop :=
  Fits g ⟨hist, 0, r, s⟩ n w

private theorem mem_words (g n : Nat) (a : Cut) (w : List Bool) :
    w ∈ words g n (some a) ↔ Fits g a n w := by
  induction n generalizing a w with
  | zero => simp [words, Fits, Reads]
  | succ n ih =>
    cases w with
    | nil => simp [words, Fits]
    | cons b w =>
      have head_mem : b :: w ∈ words g (n + 1) (some a) ↔ w ∈ words g n (child g (some a) b) := by
        cases b <;> simp [words]
      let y := writeWord (put a.x a.i b) (a.i + 1) w
      have input : y a.i = b := by
        unfold y
        rw [write_left _ (a.i + 1) w a.i (by omega), put, ite_eq_left rfl]
      have output : iterC g y a.i = xor b (f₀ g a.i a.x) := by
        rw [iterC_xor_self, input, f₀_congr_left g (x := y) (y := a.x) (i := a.i) (by
          intro j hj
          unfold y
          rw [write_left _ (a.i + 1) w j (by omega), put, ite_eq_right (show j ≠ a.i by omega)])]
      unfold y at input output
      rw [head_mem, child]
      cases hr : tau a.r b <;> cases hs : tau a.s (xor b (f₀ g a.i a.x)) <;>
        simp [words_none, ih, Fits, writeWord, Reads, input, output, hr, hs]

private theorem mem_validWords (g : Nat) (hist : Int → Bool) (r s : Fin 3) (n : Nat) (w : List Bool) :
    w ∈ validWords g hist r s n ↔ validWord g hist r s n w :=
  mem_words g n ⟨hist, 0, r, s⟩ w

private def block (x : Int → Bool) : Int → Nat → List Bool
  | _, 0 => []
  | i, n + 1 => x i :: block x (i + 1) n

private theorem block_of_noSyncOn {x : Int → Bool} {g n : Nat}
    (hx : NoSyncOn x 0 n) (hy : NoSyncOn (iterC g x) 0 n) :
    ∃ r s, block x 0 n ∈ validWords g x r s n := by
  obtain ⟨r, hr⟩ := reads_of_noSyncOn hx 0 n le_rfl (by omega)
  obtain ⟨s, hs⟩ := reads_of_noSyncOn hy 0 n le_rfl (by omega)
  have copy (i : Int) (m : Nat) : (block x i m).length = m ∧ writeWord x i (block x i m) = x := by
    induction m generalizing i with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih => simp [block, writeWord, put_self, (ih (i + 1)).1, (ih (i + 1)).2]
  refine ⟨r, s, (mem_validWords _ _ _ _ _ _).mpr ?_⟩
  simpa only [validWord, Fits, (copy 0 n).2] using And.intro (copy 0 n).1 (And.intro hr hs)

/-! ## Terminal cut of a finite word -/

private def finish (g : Nat) : Option Cut → List Bool → Option Cut
  | z, [] => z
  | z, b :: w => finish g (child g z b) w

/-! ## Differential controls and prefix lengths. Only coordinates below m are observed. -/

abbrev Bits := Nat → Bool
private def F (g : Nat) (i : Int) (y : Int → Bool) : Bits
  | 0 => f₀ g i y
  | k + 1 => B g (k + 1) i y
private def D (g : Nat) (i : Int) (y : Int → Bool) (k : Nat) :=
  xor (chooseMod2 g (k + 1)) (B g (k + 1) (i - 1) y)

structure Control (m : Nat) (f d : Bits) (u v : Bool → Bits) : Prop where
  pair : ∀ k, k < m → xor (u false k) (u true k) = d k
  shift : ∀ b k, k + 1 < m → v b k = f (k + 1)
  top : v false (m - 1) ≠ v true (m - 1)

private theorem gap_control_general {g a : Nat} (hgap : g % 2 ^ (a + 1) = 2 ^ a)
    (i : Int) (y : Int → Bool) :
    Control (2 ^ a) (F g i y) (D g i y)
      (fun b => F g (i + 1) (put y i b)) (fun b => D g (i + 1) (put y i b)) := by
  obtain ⟨hz, ho⟩ := first_nonzero_choose g a hgap
  have pair (G : (Int → Bool) → Bool) :
      xor (G (put y i false)) (G (put y i true)) = diff G i y := by
    rw [affine G y i true, Bool.true_and, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  constructor
  · intro k _
    have e := diff_prev_B g k (i + 1) y
    rw [Int.add_sub_cancel, show i + 1 - 2 = i - 1 by omega, ← pair] at e
    cases k with
    | zero =>
      have eq (b : Bool) : put y i b (i + 1) = y (i + 1) := ite_eq_right (by omega)
      simp only [F, f₀, eq]
      rw [xor_swap, Bool.xor_self, Bool.false_xor]
      exact e
    | succ k => exact e
  · intro b k hk
    have e := intercept g (k + 1) (x := put y i b) (y := y) (i := i)
      (fun j hj => ite_eq_right (show j ≠ i by omega))
    have hk' := hz (k + 1) (by omega) hk
    simp only [hk', Bool.and_false, Bool.false_xor] at e
    simp only [D, Int.add_sub_cancel, hk', Bool.false_xor, F, e]
  · have hm : 0 < 2 ^ a := by positivity
    have z := pair (B g (2 ^ a) i)
    rw [diff_same_B, ho] at z
    simp only [D, Int.add_sub_cancel, Nat.sub_add_cancel hm, ho, Bool.true_xor]
    intro he
    have e := Bool.not_inj he
    rw [e, Bool.xor_self] at z
    contradiction

def tail (f : Bits) : Bits := fun k => f (k + 1)
def run (c : Bool) : Nat → Bits → Nat
  | 0, _ => 0
  | m + 1, f => if f 0 = c then run c m (tail f) + 1 else 0

private theorem run_le (c : Bool) (m : Nat) (f : Bits) : run c m f ≤ m := by
  induction m generalizing f with
  | zero => exact le_rfl
  | succ m ih => rw [run]; split <;> first | exact Nat.succ_le_succ (ih _) | omega

-- For any two targets at least one run stops by the first disagreement of their xor.
private theorem run_pair_bound {m : Nat} {u w d : Bits} (p : ∀ k, k < m → xor (u k) (w k) = d k)
    (a b : Bool) : run a m u ≤ run (xor a b) m d ∨ run b m w ≤ run (xor a b) m d := by
  induction m generalizing u w d with
  | zero => exact Or.inl le_rfl
  | succ m ih =>
    simp only [run]
    by_cases ha : u 0 = a
    · by_cases hb : w 0 = b
      · have he := (p 0 (by omega)).symm
        rw [ha, hb] at he
        simpa only [ite_eq_left ha, ite_eq_left hb, ite_eq_left he, Nat.add_le_add_iff_right] using
          ih (u := tail u) (w := tail w) (d := tail d) (fun k hk => p (k + 1) (by omega))
      · exact Or.inr (by rw [ite_eq_right hb]; omega)
    · exact Or.inl (by rw [ite_eq_right ha]; omega)

def tr (m : Nat) (c : Bool) (f : Bits) := run c (m - 1) (tail f)
def sIdx (m i : Nat) := if i + 1 < m then i else m

private theorem extend_run (c : Bool) (n : Nat) (u w : Bits) (p : ∀ k, k < n → u k = w k) :
    run c (n + 1) u = if run c n w < n then run c n w else if u n = c then n + 1 else n := by
  induction n generalizing u w with
  | zero => simp [run]
  | succ n ih =>
    have hw : run c (n+1) w = (if w 0 = c then run c n (tail w) + 1 else 0) := rfl
    rw [run, hw, p 0 (by omega)]
    by_cases he : w 0 = c
    · rw [ite_eq_left he, ite_eq_left he, ih (tail u) (tail w) (fun k hk => p (k+1) (by omega))]
      simp only [tail, Nat.add_lt_add_iff_right]
      by_cases hlt : run c n (tail w) < n
      · simp [hlt]
      · by_cases hu : u (n + 1) = c <;> simp [hlt, hu]
    · simp [he]

private theorem next_run {m : Nat} {f d : Bits} {u v : Bool → Bits}
    (hm : 0 < m) (p : Control m f d u v) (c : Bool) :
    (∀ b, run c m (v b) ≤ sIdx m (tr m c f)) ∧
    (run c m (v false) ≤ tr m c f ∨ run c m (v true) ≤ tr m c f) := by
  cases m with
  | zero => omega
  | succ n =>
    have e (b : Bool) := extend_run c n (v b) (tail f) (fun k hk => p.shift b k (by omega))
    have lt := run_le c n (tail f)
    have ne : v false n ≠ v true n := p.top
    simp only [tr, Nat.add_sub_cancel, sIdx, e, Nat.add_lt_add_iff_right]
    constructor
    · intro b; split_ifs <;> omega
    · by_cases h0 : v false n = c
      · right
        have h1 : v true n ≠ c := fun he => ne (h0.trans he.symm)
        rw [ite_eq_right h1]
        split <;> omega
      · left
        rw [ite_eq_right h0]
        split <;> omega

/-! ## H63-W over the rationals. Index m denotes a complete run. -/

def t (x : ℚ) := 1 / x
def bb (x : ℚ) := 1 / (x ^ 2 - 1)
def aa (x : ℚ) := 1 - 2 * bb x / x
def ee (x : ℚ) := 1 / (x * (x + 1))
def delta (m : Nat) (x : ℚ) :=
  if m = 1 then 0 else (aa x - ee x) * t x ^ (2*m+2) / (1 + t x ^ 3)
def cAt (m : Nat) (x : ℚ) (i : Nat) :=
  if i < m then aa x * t x ^ (2*i+1) - (if i = 0 then 0 else delta m x) else 0
def dAt (m : Nat) (x : ℚ) (i : Nat) :=
  if i < m then aa x * t x ^ (2*i) - (if i < 2 then 0 else t x * delta m x) else 0
def c (m : Nat) (x : ℚ) := cAt m x (m - 1)
def small (m : Nat) (x : ℚ) (i : Nat) := if i < m then ee x * t x ^ (2*i) else 0
def mix (x : ℚ) (k l : Nat) :=
  if k ≤ l then aa x * t x ^ k + ee x * t x ^ l else aa x * t x ^ l + ee x * t x ^ k
def lossMatrix (m : Nat) (x : ℚ) (i j : Nat) :=
  if i < m then (if j < m then mix x (2*i) (2*j+1) else dAt m x i) else cAt m x j

def Scalar (m : Nat) (x : ℚ) := 2 - x^2 * (x - 1) ≤ c m x

private theorem unit_boundary (x : ℚ) : delta 1 x = 0 ∧ c 1 x = aa x * t x := by
  simp [delta, c, cAt]

structure Window (m : Nat) (x : ℚ) : Prop where
  hm : 0 < m
  lo : 166/100 ≤ x
  hi : x ≤ 170/100

variable {m : Nat} {x : ℚ}


namespace Window
variable (h : Window m x)
include h

private theorem xp : 0 < x := by linarith [h.lo]
private theorem den : 0 < x ^ 2 - 1 := by nlinarith [h.lo]
private theorem xt : x * t x = 1 := mul_div_cancel₀ 1 h.xp.ne'
private theorem tb : 1/2 ≤ t x ∧ t x ≤ 61/100 := by
  rw [t, le_div_iff₀ h.xp, div_le_iff₀ h.xp]; constructor <;> linarith [h.lo, h.hi]
private theorem tp : 0 < t x := by linarith [h.tb.1]
private theorem tl : t x < 1 := by linarith [h.tb.2]
private theorem dt : 0 < 1 + t x ^ 3 := by have := h.tp; positivity
private theorem eb : 21/100 ≤ ee x ∧ ee x ≤ 24/100 := by
  have he : 0 < x * (x + 1) := by have := h.xp; positivity
  rw [ee, le_div_iff₀ he, div_le_iff₀ he]; constructor <;> nlinarith [h.lo, h.hi]
private theorem bb_range : 52/100 ≤ bb x ∧ bb x ≤ 58/100 := by
  rw [bb, le_div_iff₀ h.den, div_le_iff₀ h.den]; constructor <;> nlinarith [h.lo, h.hi]
private theorem ab : 30/100 ≤ aa x ∧ aa x ≤ 40/100 := by
  have b := h.bb_range
  have l : 6/10 ≤ 2 * bb x / x := (le_div_iff₀ h.xp).mpr (by linarith [h.hi, b.1])
  have u : 2 * bb x / x ≤ 7/10 := (div_le_iff₀ h.xp).mpr (by linarith [h.lo, b.2])
  unfold aa; constructor <;> linarith
private theorem ep : 0 < ee x := by linarith [h.eb.1]
private theorem ae : 0 < aa x - ee x := by linarith [h.ab.1, h.eb.2]
private theorem ap : 0 < aa x := by linarith [h.ab.1]
private theorem powers {k l : Nat} (hk : k ≤ l) : t x ^ l ≤ t x ^ k :=
  pow_le_pow_of_le_one h.tp.le h.tl.le hk

-- A common stronger bound implies both residual comparisons, including at width one.
private theorem residual {k : Nat} (hk : k < 2*m) :
    0 ≤ delta m x ∧ 4 * delta m x < (aa x - ee x) * t x ^ k := by
  have a := h.ae
  have b := h.tp
  by_cases e : m = 1
  · rw [e, (unit_boundary x).1, mul_zero]
    exact ⟨le_rfl, by positivity⟩
  rw [delta, ite_eq_right e]
  refine ⟨by positivity, ?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ h.dt]
  have pw := h.powers (show k + 3 ≤ 2*m+2 by omega)
  rw [pow_add (t x) k 3] at pw
  have lt : t x ^ 3 < 1/3 := by
    have p := pow_le_pow_left₀ b.le h.tb.2 3
    linarith
  have q : 4 * t x ^ (2*m+2) < t x ^ k * (1 + t x ^ 3) := by
    linarith only [pw, mul_lt_mul_of_pos_left lt (pow_pos b k)]
  linarith only [mul_lt_mul_of_pos_left q a]

private theorem delta0 : 0 ≤ delta m x := (h.residual (k := 0) (by have := h.hm; omega)).1

private theorem edges (i : Nat) (hi : i < m) :
    (aa x * t x ^ (2*i+1) - delta m x ≤ cAt m x i ∧ cAt m x i ≤ aa x * t x ^ (2*i+1)) ∧
    (aa x * t x ^ (2*i) - t x * delta m x ≤ dAt m x i ∧ dAt m x i ≤ aa x * t x ^ (2*i)) := by
  have a := h.delta0
  have b := mul_nonneg h.tp.le a
  simp only [cAt, dAt, hi, ite_true]
  split_ifs <;> constructor <;> constructor <;> linarith

private theorem edge_lower (i : Nat) (hi : i < m) :
    ee x * t x ^ (2*i+1) ≤ cAt m x i ∧ ee x * t x ^ (2*i) ≤ dAt m x i := by
  have b := h.edges i hi
  have p := h.residual (k := 2*i+1) (by omega)
  have q := h.residual (k := 2*i) (by omega)
  constructor
  · linarith only [b.1.1, p.1, p.2]
  · linarith only [b.2.1, q.1, q.2, mul_le_of_le_one_left q.1 h.tl.le]

private theorem edge_step {k l : Nat} (kl : k < l) (km : k < 2*m) :
    aa x * t x ^ l ≤ aa x * t x ^ k - delta m x := by
  have b := mul_le_mul_of_nonneg_left (h.powers (show k + 1 ≤ l by omega)) h.ap.le
  rw [pow_succ] at b
  have d := (h.residual km).2
  have a := mul_pos h.ap (pow_pos h.tp k)
  linarith only [b, d, mul_pos h.ep (pow_pos h.tp k), a, mul_le_mul_of_nonneg_left h.tb.2 a.le]

private theorem c0 (i : Nat) : 0 ≤ cAt m x i := by
  by_cases hi : i < m
  · exact le_trans (mul_nonneg h.ep.le (pow_pos h.tp _).le) (h.edge_lower i hi).1
  · simp [cAt, hi]
private theorem small_d (i : Nat) : 0 ≤ small m x i ∧ small m x i ≤ dAt m x i := by
  by_cases hi : i < m
  · rw [small, ite_eq_left hi]
    exact ⟨mul_nonneg h.ep.le (pow_pos h.tp _).le, (h.edge_lower i hi).2⟩
  · simp [small, dAt, hi]

private theorem c_anti : Antitone (cAt m x) := by
  intro i j ij
  rcases ij.eq_or_lt with rfl | lt
  · exact le_rfl
  by_cases hj : j < m
  · have hi := lt.trans hj
    exact (h.edges j hj).1.2.trans ((h.edge_step (k := 2*i+1) (l := 2*j+1) (by omega) (by omega)).trans
      (h.edges i hi).1.1)
  · simpa only [cAt, hj, ite_false] using h.c0 i

private theorem d_anti : Antitone (dAt m x) := by
  intro i j ij
  rcases ij.eq_or_lt with rfl | lt
  · exact le_rfl
  by_cases hj : j < m
  · have hi := lt.trans hj
    refine (h.edges j hj).2.2.trans ((h.edge_step (k := 2*i) (l := 2*j) (by omega) (by omega)).trans ?_)
    exact le_trans (sub_le_sub_left (mul_le_of_le_one_left h.delta0 h.tl.le) _) (h.edges i hi).2.1
  · simpa only [dAt, hj, ite_false] using (h.small_d i).1.trans (h.small_d i).2

private theorem small_anti : Antitone (small m x) := by
  intro i j ij
  by_cases hj : j < m
  · rw [small, ite_eq_left hj, small, ite_eq_left (ij.trans_lt hj)]
    exact mul_le_mul_of_nonneg_left (h.powers (by omega)) h.ep.le
  · rw [small, ite_eq_right hj]
    exact (h.small_d i).1

private theorem mix_ge (k l : Nat) :
    aa x * t x ^ k + ee x * t x ^ l ≤ mix x k l ∧
    aa x * t x ^ l + ee x * t x ^ k ≤ mix x k l := by
  unfold mix
  split_ifs with e
  · exact ⟨le_rfl, by linarith only [mul_le_mul_of_nonneg_left (h.powers e) h.ae.le]⟩
  · exact ⟨by linarith only [mul_le_mul_of_nonneg_left (h.powers (le_of_not_ge e)) h.ae.le], le_rfl⟩

private theorem boundary (i j : Nat) :
    dAt m x i ≤ lossMatrix m x i j ∧ cAt m x j ≤ lossMatrix m x i j := by
  have p := h.c0 j
  have q := (h.small_d i).1.trans (h.small_d i).2
  by_cases hi : i < m
  · by_cases hj : j < m
    · rw [lossMatrix, ite_eq_left hi, ite_eq_left hj]
      have e := h.mix_ge (2*i) (2*j+1)
      constructor
      · linarith only [(h.edges i hi).2.2, e.1, mul_pos h.ep (pow_pos h.tp (2*j+1))]
      · linarith only [(h.edges j hj).1.2, e.2, mul_pos h.ep (pow_pos h.tp (2*i))]
    · simp [lossMatrix, hi, hj, cAt, q]
  · simp [lossMatrix, hi, dAt, p]

private theorem loss_monotone {i j k l : Nat} (ik : i ≤ k) (jl : j ≤ l) :
    lossMatrix m x k l ≤ lossMatrix m x i j := by
  by_cases hk : k < m
  · by_cases hl : l < m
    · rw [lossMatrix, ite_eq_left hk, ite_eq_left hl, lossMatrix, ite_eq_left (ik.trans_lt hk),
        ite_eq_left (jl.trans_lt hl)]
      have b := h.mix_ge (2*i) (2*j+1)
      have pw := h.powers (show 2*i ≤ 2*k by omega)
      have qw := h.powers (show 2*j+1 ≤ 2*l+1 by omega)
      rw [mix]
      split
      · exact (add_le_add (mul_le_mul_of_nonneg_left pw h.ap.le)
          (mul_le_mul_of_nonneg_left qw h.ep.le)).trans b.1
      · exact (add_le_add (mul_le_mul_of_nonneg_left qw h.ap.le)
          (mul_le_mul_of_nonneg_left pw h.ep.le)).trans b.2
    · rw [lossMatrix, ite_eq_left hk, ite_eq_right hl]
      exact (h.d_anti ik).trans (h.boundary i j).1
  · rw [lossMatrix, ite_eq_right hk]
    exact (h.c_anti jl).trans (h.boundary i j).2

private theorem loss_zero (j : Nat) : lossMatrix m x 0 j = aa x + t x * small m x j := by
  rw [lossMatrix, ite_eq_left h.hm]
  by_cases hj : j < m <;> simp [hj, small, dAt, mix, h.hm, pow_succ]; ring

private theorem l_bounds (i j : Nat) : 0 ≤ lossMatrix m x i j ∧ lossMatrix m x i j ≤ 3/5 := by
  refine ⟨(h.c0 j).trans (h.boundary i j).2, (h.loss_monotone (Nat.zero_le i) (Nat.zero_le j)).trans ?_⟩
  rw [h.loss_zero]
  simp only [small, h.hm, ite_true, mul_zero, pow_zero, mul_one]
  linarith only [h.ab.2, mul_le_mul h.tb.2 h.eb.2 h.ep.le (by norm_num : (0:ℚ) ≤ 61/100)]

private theorem c_bounds (i : Nat) : 0 ≤ cAt m x i ∧ cAt m x i ≤ 1/4 := by
  refine ⟨h.c0 i, (h.c_anti (Nat.zero_le i)).trans ?_⟩
  simp only [cAt, h.hm, eq_self, ite_true, mul_zero, zero_add, pow_one, sub_zero]
  linarith only [mul_le_mul h.ab.2 h.tb.2 h.tp.le (by norm_num : (0:ℚ) ≤ 40/100)]

-- Both endpoint comparisons use the same estimate on the interior.
private theorem interior {i j : Nat} (hi : i < m) (hj : j < m) :
    lossMatrix m x i j + 4 * delta m x ≤ aa x * t x ^ (2*i) + aa x * t x ^ (2*j+1) := by
  rw [lossMatrix, ite_eq_left hi, ite_eq_left hj, mix]
  split <;> linarith only [(h.residual (k := 2*i) (by omega)).2,
    (h.residual (k := 2*j+1) (by omega)).2]

private theorem xc_d (j : Nat) : x * cAt m x j ≤ dAt m x j := by
  by_cases hj : j < m
  · have he : x * (aa x * t x ^ (2*j+1)) = aa x * t x ^ (2*j) := by
      rw [pow_succ]
      linear_combination aa x * t x ^ (2*j) * h.xt
    simp only [cAt, dAt, hj, ite_true]
    have q := mul_le_mul_of_nonneg_right (show t x ≤ x by linarith [h.lo, h.tb.2]) h.delta0
    split_ifs <;> first | omega | linarith only [he, q, mul_nonneg h.xp.le h.delta0]
  · simp [cAt, dAt, hj]

private theorem split_loss {i : Nat} (hi : i < m) (j : Nat) :
    lossMatrix m x j i + cAt m x (sIdx m i) ≤ lossMatrix m x j (sIdx m i) + cAt m x i := by
  unfold sIdx
  split
  · exact le_rfl
  · by_cases hj : j < m
    · have low := h.interior hj hi
      rw [show cAt m x m = 0 by simp [cAt], show lossMatrix m x j m = dAt m x j by
        simp [lossMatrix, hj]]
      linarith only [low, (h.edges i hi).1.1, (h.edges j hj).2.1, h.delta0,
        mul_le_of_le_one_left h.delta0 h.tl.le]
    · simp [lossMatrix, hj, add_comm]

private theorem rotate {i : Nat} (hi : i + 1 < m) (j : Nat) :
    x * lossMatrix m x (i+1) j = lossMatrix m x j i := by
  have ii : i < m := by omega
  have shift (k : Nat) : x * t x ^ (k+1) = t x ^ k := by
    rw [pow_succ]; linear_combination t x ^ k * h.xt
  by_cases hj : j < m
  · simp only [lossMatrix, hi, ii, hj, ite_true, mix]
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    split_ifs
    all_goals
      first
      | omega
      | linarith only [congrArg (fun z => aa x * z) (shift (2*i+1)),
          congrArg (fun z => aa x * z) (shift (2*j)),
          congrArg (fun z => ee x * z) (shift (2*i+1)),
          congrArg (fun z => ee x * z) (shift (2*j))]
  · simp only [lossMatrix, hi, hj, ite_true, ite_false, dAt, cAt, ii]
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    split_ifs
    all_goals
      first
      | omega
      | linarith only [congrArg (fun z => aa x * z) (shift (2*i+1)),
          congrArg (fun z => z * delta m x) h.xt]

private theorem turn {i : Nat} (hi : i < m) (j : Nat) :
    x * lossMatrix m x (i+1) j ≤ lossMatrix m x j (sIdx m i) ∧
    x * lossMatrix m x (i+1) j ≤ cAt m x (sIdx m i) + x * cAt m x j := by
  by_cases e : i + 1 < m
  · rw [h.rotate e, sIdx, ite_eq_left e]
    refine ⟨le_rfl, ?_⟩
    by_cases hj : j < m
    · have q := mul_le_mul_of_nonneg_left (h.edges j hj).1.1 h.xp.le
      rw [pow_succ] at q
      have r := congrArg (· * (aa x * t x ^ (2*j))) h.xt
      linarith only [h.interior hj hi, (h.edges i hi).1.1, q, r, h.delta0,
        mul_le_mul_of_nonneg_right h.hi h.delta0]
    · simp [lossMatrix, hj, cAt]
  · rw [lossMatrix, ite_eq_right e, sIdx, ite_eq_right e]
    exact ⟨(h.xc_d j).trans (h.boundary j m).1, le_add_of_nonneg_left (h.c0 m)⟩

-- The last column determines every live 11 row.
private theorem last_column {i : Nat} (hi : i < m) :
    lossMatrix m x (sIdx m i) (m-1) = c m x + x^3 * cAt m x (i+1) := by
  have hm := h.hm
  have hn : m - 1 < m := by omega
  by_cases e : i + 1 < m
  · have ne : m ≠ 1 := by omega
    have r : delta m x * (1 + t x ^ 3) =
        (aa x - ee x) * (t x ^ (2*(m-1)+1) * t x ^ 3) := by
      rw [delta, ite_eq_right ne, div_mul_cancel₀ _ h.dt.ne', ← pow_add,
        show 2*(m-1)+1+3 = 2*m+2 by omega]
    have eq : t x ^ 3 * (lossMatrix m x (sIdx m i) (m-1) - c m x) = cAt m x (i+1) := by
      simp only [sIdx, e, ite_true, lossMatrix, hi, hn, mix, show 2*i ≤ 2*(m-1)+1 by omega,
        c, cAt, show m - 1 ≠ 0 by omega, Nat.succ_ne_zero, ite_false]
      rw [show 2*(i+1)+1 = 2*i+3 by omega, pow_add (t x) (2*i) 3]
      linarith only [r]
    rw [← eq, ← mul_assoc, ← mul_pow, h.xt, one_pow, one_mul]
    ring
  · simp [sIdx, e, lossMatrix, c, cAt]

end Window

/-! ## The six compressed rows. The minimum in row 02 compares the two control directions. -/

def A (m : Nat) (x : ℚ) (i j : Nat) := 1 - lossMatrix m x i j
def B₁ (m : Nat) (x : ℚ) (i : Nat) := bb x - small m x i
def H (m : Nat) (x : ℚ) (i : Nat) := x - 1 - x * cAt m x i
def C (m : Nat) (x : ℚ) (i j : Nat) :=
  t x * (2 - lossMatrix m x j i - cAt m x (sIdx m i))
def D₂ (m : Nat) (x : ℚ) (i j : Nat) :=
  t x * (1 + bb x - min (lossMatrix m x j (sIdx m i)) (cAt m x (sIdx m i) + small m x j))

inductive State where
  | zz (i j : Nat) | zo (i : Nat) | zt (i j : Nat) | oo (i : Nat)
  | ot (i : Nat) | tt (i j : Nat) | dead

private def live (m : Nat) : State → Prop
  | .zz i j => i ≤ m ∧ j ≤ m
  | .zo i => i ≤ m
  | .zt i j | .tt i j => i < m ∧ j ≤ m
  | .oo i | .ot i => i < m
  | .dead => False

def rawWeight (m : Nat) (x : ℚ) : State → ℚ
  | .zz i j => A m x i j
  | .zo i => B₁ m x i
  | .zt i j => D₂ m x i j
  | .oo i => H m x (i+1)
  | .ot i => B₁ m x (i+1)
  | .tt i j => C m x i j
  | .dead => 0

def compress (m : Nat) (r s : Fin 3) (f d : Bits) : State :=
  match r.val, s.val with
  | 0, 0 => .zz (run false m f) (run false m d)
  | 0, 1 | 1, 0 => .zo (run true m f)
  | 0, 2 | 2, 0 => .zt (tr m false f) (run true m d)
  | 1, 1 => if f 0 then .dead else .oo (tr m false f)
  | 1, 2 | 2, 1 => .ot (tr m true f)
  | _, _ => .tt (tr m false f) (run false m d)

def weight (m : Nat) (x : ℚ) (r s : Fin 3) (f d : Bits) :=
  rawWeight m x (compress m r s f d)

private def minW : ℚ := 1/5
private def maxW : ℚ := 2

namespace Window
variable (h : Window m x)
include h

private theorem B_bounds (i : Nat) : minW ≤ B₁ m x i ∧ B₁ m x i ≤ bb x := by
  have q := h.small_anti (Nat.zero_le i)
  simp only [small, h.hm, ite_true, mul_zero, pow_zero, mul_one] at q
  have s : small m x i ≤ ee x := by simpa [small] using q
  unfold minW B₁
  constructor <;> linarith only [s, h.eb.2, h.bb_range.1, (h.small_d i).1]

private theorem H_bounds (i : Nat) : minW ≤ H m x i ∧ H m x i ≤ maxW := by
  unfold minW maxW H
  constructor <;> linarith only [h.lo, h.hi, mul_nonneg h.xp.le (h.c0 i),
    mul_le_mul h.hi (h.c_bounds i).2 (h.c0 i) (by norm_num : (0:ℚ) ≤ 170/100)]

private theorem compressed_weight_bound (st : State) (hl : live m st) :
    0 < minW ∧ minW ≤ rawWeight m x st ∧ rawWeight m x st ≤ maxW := by
  have bs (i : Nat) : minW ≤ B₁ m x i ∧ B₁ m x i ≤ maxW :=
    ⟨(h.B_bounds i).1, (h.B_bounds i).2.trans (by unfold maxW; linarith [h.bb_range.2])⟩
  have scaled (y : ℚ) (lo : 4/10 ≤ y) (hi : y ≤ 2) :
      minW ≤ t x * y ∧ t x * y ≤ maxW := by
    unfold minW maxW
    exact ⟨by linarith only [mul_le_mul h.tb.1 lo (by norm_num) h.tp.le],
      by linarith only [mul_le_mul h.tb.2 hi (by linarith) (by norm_num)]⟩
  refine ⟨by norm_num [minW], ?_⟩
  cases st with
  | dead => exact False.elim hl
  | zz i j =>
    change minW ≤ A m x i j ∧ A m x i j ≤ maxW
    unfold A minW maxW
    constructor <;> linarith [(h.l_bounds i j).1, (h.l_bounds i j).2]
  | zo i => exact bs _
  | oo i => exact h.H_bounds _
  | ot i => exact bs _
  | tt i j =>
    refine scaled (2 - lossMatrix m x j i - cAt m x (sIdx m i)) ?_ ?_
    · linarith only [(h.l_bounds j i).2, (h.c_bounds (sIdx m i)).2]
    · linarith only [(h.l_bounds j i).1, h.c0 (sIdx m i)]
  | zt i j =>
    refine scaled (1 + bb x - min (lossMatrix m x j (sIdx m i))
      (cAt m x (sIdx m i) + small m x j)) ?_ ?_
    · linarith only [min_le_left (lossMatrix m x j (sIdx m i))
        (cAt m x (sIdx m i) + small m x j), (h.l_bounds j (sIdx m i)).2, h.bb_range.1]
    · linarith only [le_min (h.l_bounds j (sIdx m i)).1
        (add_nonneg (h.c0 (sIdx m i)) (h.small_d j).1), h.bb_range.2]

end Window


/-! ## Bellman inequalities for arbitrary admissible controls -/

def stepWeight (m : Nat) (x : ℚ) (r s : Fin 3) (z : Bool) (u v : Bool → Bits) (b : Bool) :=
  match tau r b, tau s (xor b z) with
  | some r', some s' => weight m x r' s' (u b) (v b)
  | _, _ => (0 : ℚ)

def Bellman (m : Nat) (x : ℚ) : Prop :=
  ∀ (r s : Fin 3) (f d : Bits) (u v : Bool → Bits), Control m f d u v →
    stepWeight m x r s (f 0) u v false + stepWeight m x r s (f 0) u v true ≤
      x * weight m x r s f d

private theorem tr_lt (hm : 0 < m) (b : Bool) (f : Bits) : tr m b f < m := by
  unfold tr; have := run_le b (m-1) (tail f); omega

private theorem run_head (hm : 0 < m) (b : Bool) (f : Bits) :
    run b m f = if f 0 = b then tr m b f + 1 else 0 := by
  cases m with
  | zero => omega
  | succ m => rfl

private theorem phases : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide

namespace Window
variable (h : Window m x)
include h

private theorem cancel (y : ℚ) : x * (t x * y) = y := by rw [← mul_assoc, h.xt, one_mul]

private theorem row00_one {a b j : Nat} (p : a ≤ j ∨ b ≤ j) :
    B₁ m x a + B₁ m x b ≤ x * A m x 0 j := by
  have e : x * (1 - aa x) = 2 * bb x := by
    unfold aa; field_simp [h.xp.ne']; ring
  unfold A B₁
  rw [h.loss_zero]
  rcases p with p | p <;>
    linarith only [e, h.cancel (small m x j), h.small_anti p, (h.small_d a).1, (h.small_d b).1]

private theorem row00_zero {i j a b k : Nat} (hi : i < m) (p : a ≤ j ∨ b ≤ j)
    (q : k ≤ sIdx m i) (f d : Bits) (hb : run false m f = b) :
    A m x a k + weight m x 1 1 f d ≤ x * A m x (i+1) j := by
  have bd : weight m x 1 1 f d ≤ H m x b := by
    change rawWeight m x (if f 0 then .dead else .oo (tr m false f)) ≤ _
    cases e : f 0
    · rw [run_head h.hm, ite_eq_left e] at hb
      rw [← hb]; exact le_rfl
    · exact le_trans (by norm_num [minW] : (0 : ℚ) ≤ minW) (h.H_bounds b).1
  refine (add_le_add le_rfl bd).trans ?_
  unfold A H
  rcases p with p | p
  · linarith only [(h.turn hi j).1, h.loss_monotone p q, mul_nonneg h.xp.le (h.c0 b)]
  · linarith only [(h.turn hi j).2, (h.boundary a k).2, h.c_anti q,
      mul_le_mul_of_nonneg_left (h.c_anti p) h.xp.le]

private theorem row02 {i j a b k : Nat} (p : a ≤ j ∨ b ≤ j) (q : k ≤ sIdx m i) :
    A m x a k + B₁ m x b ≤ x * D₂ m x i j := by
  unfold A B₁ D₂
  rw [h.cancel]
  have s : min (lossMatrix m x j (sIdx m i)) (cAt m x (sIdx m i) + small m x j) ≤
      lossMatrix m x a k + small m x b := by
    rcases p with p | p
    · exact (min_le_left _ _).trans ((h.loss_monotone p q).trans
        (le_add_of_nonneg_right (h.small_d b).1))
    · exact (min_le_right _ _).trans
        (add_le_add ((h.c_anti q).trans (h.boundary a k).2) (h.small_anti p))
  linarith only [s]

private theorem row01 (i : Nat) : B₁ m x i ≤ x * B₁ m x 0 := by
  refine (h.B_bounds i).2.trans (le_of_eq ?_)
  have hp : 0 < x + 1 := by linarith [h.xp]
  simp only [B₁, small, h.hm, ite_true, mul_zero, pow_zero, mul_one, bb, ee]
  field_simp [h.xp.ne', h.den.ne', hp.ne']; ring

private theorem row12 {i k : Nat} (hi : i < m) (q : k ≤ sIdx m i) (j : Nat) :
    D₂ m x j k ≤ x * B₁ m x (i+1) := by
  have e : x * bb x = t x * (1 + bb x) := by
    unfold bb t; field_simp [h.xp.ne', h.den.ne']; ring
  have f : x * small m x (i+1) = t x * small m x (sIdx m i) := by
    by_cases he : i + 1 < m
    · simp only [sIdx, he, hi, small, ite_true]
      rw [show 2*(i+1) = 2*i+2 by omega, pow_add]
      linear_combination ee x * t x ^ (2*i) * t x * h.xt
    · simp [sIdx, he, small]
  unfold D₂ B₁
  rw [mul_sub x, e, f, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ h.tp.le
  exact sub_le_sub_left ((h.small_anti q).trans (le_min
    ((h.small_d k).2.trans (h.boundary k (sIdx m j)).1)
    (le_add_of_nonneg_left (h.c0 (sIdx m j))))) _

private theorem row11 (sc : Scalar m x) {i j k : Nat} (hi : i < m) (hj : j < m)
    (q : k ≤ sIdx m i) : C m x j k ≤ x * H m x (i+1) := by
  have a := h.loss_monotone q (show j ≤ m - 1 by omega)
  rw [h.last_column hi] at a
  apply (mul_le_mul_iff_right₀ h.xp).mp
  unfold C H
  rw [h.cancel]
  unfold Scalar at sc
  linarith only [a, sc, h.c0 (sIdx m j)]

private theorem row22 {i j a b k l : Nat} (hi : i < m) (p : a ≤ j ∨ b ≤ j)
    (q : k ≤ sIdx m i) (r : l ≤ sIdx m i) (w : k ≤ i ∨ l ≤ i) :
    A m x a k + A m x b l ≤ x * C m x i j := by
  unfold A C
  rw [h.cancel]
  rcases p with p | p <;> rcases w with w | w
  · linarith only [h.loss_monotone p w, (h.boundary b l).2, h.c_anti r]
  · linarith only [h.split_loss hi j, h.loss_monotone p q, (h.boundary b l).2, h.c_anti w]
  · linarith only [h.split_loss hi j, h.loss_monotone p r, (h.boundary a k).2, h.c_anti w]
  · linarith only [h.loss_monotone p w, (h.boundary a k).2, h.c_anti q]

private theorem bellman (sc : Scalar m x) : Bellman m x := by
  intro r s f d u v p
  have z := run_pair_bound p.pair false false
  have o := run_pair_bound p.pair true true
  have zo := run_pair_bound p.pair false true
  have oz := (run_pair_bound p.pair true false).symm
  obtain ⟨q, w⟩ := next_run h.hm p false
  have l := (next_run h.hm p true).1
  have ti := tr_lt h.hm false f
  have tj := tr_lt h.hm true f
  have b01 : B₁ m x (tr m true (u true) + 1) ≤ x * B₁ m x 0 := h.row01 _
  have b12 (b : Bool) := h.row12 tj (l b) (tr m false (u b))
  have b02 := h.row02 zo (q false)
  have b20 := h.row02 oz (q true)
  rcases phases r with rfl | rfl | rfl <;> rcases phases s with rfl | rfl | rfl
  · change _ ≤ x * A m x (run false m f) (run false m d)
    rw [run_head h.hm false f]
    cases f 0
    · exact h.row00_zero ti z (q false) (u true) (v true) rfl
    · exact h.row00_one o
  · change _ ≤ x * B₁ m x (run true m f)
    rw [run_head h.hm true f]
    cases f 0
    · exact (zero_add _).le.trans b01
    · exact (add_zero _).le.trans (b12 false)
  · cases f 0 <;> exact b02
  · change _ ≤ x * B₁ m x (run true m f)
    rw [run_head h.hm true f]
    cases f 0
    · exact (zero_add _).le.trans b01
    · exact (zero_add _).le.trans (b12 true)
  · change _ ≤ x * rawWeight m x (if f 0 then .dead else .oo (tr m false f))
    cases f 0
    · exact (zero_add _).le.trans (h.row11 sc ti (tr_lt h.hm false (u true)) (q true))
    · change (0:ℚ) + 0 ≤ x * 0
      simp
  · cases f 0 <;> exact (zero_add _).le.trans (b12 true)
  · cases f 0
    · exact b02
    · exact (add_comm _ _).le.trans b20
  · cases f 0
    · exact (zero_add _).le.trans (b12 true)
    · exact (add_zero _).le.trans (b12 false)
  · cases f 0 <;> exact h.row22 ti z (q false) (q true) w

end Window

private theorem full_run (n : Nat) : run false n (fun _ => false) = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

-- In the reverse direction use a real 11 control. Branch zero is forbidden,
-- branch one has the full zero run in its new d vector.
theorem scalar_slack_iff (h : Window m x) : Scalar m x ↔ Bellman m x := by
  refine ⟨h.bellman, fun cert => ?_⟩
  let z : Bits := fun _ => false
  let v : Bool → Bits := fun b k => if k = m-1 then !b else false
  have ctrl : Control m z z (fun _ => z) v := by
    constructor
    · intros; rfl
    · intro b k hk; simp [v, z, show k ≠ m-1 by omega]
    · simp [v]
  have e := cert 1 1 z z _ _ ctrl
  change (0:ℚ) + C m x (tr m false z) (run false m (v true)) ≤
    x * H m x (tr m false z + 1) at e
  have hm := h.hm
  have vt : v true = z := by funext k; simp [v, z]
  have tz : tr m false z = m - 1 := full_run _
  rw [zero_add, tz, vt, show run false m z = m from full_run _, Nat.sub_add_cancel hm] at e
  have q := mul_le_mul_of_nonneg_left e h.xp.le
  rw [C, h.cancel, H] at q
  simp only [lossMatrix, lt_irrefl, ite_false, sIdx, Nat.sub_add_cancel hm,
    show cAt m x m = 0 by simp [cAt]] at q
  unfold Scalar c
  linarith only [q]

/-! ## Contraction on the actual tree -/

def width (g : Nat) := 2 ^ padicValNat 2 g

private theorem width_gap {g : Nat} (hg : 1 ≤ g) : g % 2 ^ (padicValNat 2 g + 1) = width g := by
  have hd : width g ∣ g := (padicValNat_dvd_iff_le (p := 2) (a := g) (by omega)).mpr le_rfl
  have hn := pow_succ_padicValNat_not_dvd (p := 2) (n := g) (by omega)
  rw [pow_succ] at hn ⊢
  change ¬width g * 2 ∣ g at hn
  change g % (width g * 2) = width g
  rw [Nat.mod_mul, Nat.mod_eq_zero_of_dvd hd, zero_add]
  have p : g / width g % 2 ≠ 0 := by
    intro he
    apply hn
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.mod_mul, Nat.mod_eq_zero_of_dvd hd, he, mul_zero, add_zero])
  rw [show g / width g % 2 = 1 by omega, mul_one]

private def potential (x : ℚ) (g : Nat) : Option Cut → ℚ
  | none => 0
  | some a => weight (width g) x a.r a.s (F g a.i a.x) (D g a.i a.x)

private def total (x : ℚ) (g n : Nat) (z : Option Cut) : ℚ :=
  ((words g n z).map (fun w => potential x g (finish g z w))).sum

private theorem total_zero (x : ℚ) (g : Nat) (z : Option Cut) : total x g 0 z = potential x g z := by
  cases z <;> simp [total, words, finish, potential]

private theorem total_succ (x : ℚ) (g n : Nat) (z : Option Cut) :
    total x g (n+1) z = total x g n (child g z false) + total x g n (child g z true) := by
  simp only [total, words, List.map_append, List.sum_append, List.map_map, Function.comp_def, finish]

variable {g p q : Nat}

private theorem contract (hg : 1 ≤ g) (h : Window (width g) x) (sc : Scalar (width g) x)
    (z : Option Cut) :
    potential x g (child g z false) + potential x g (child g z true) ≤ x * potential x g z := by
  cases z with
  | none => simp [child, potential]
  | some a =>
    let u := fun b => F g (a.i+1) (put a.x a.i b)
    let v := fun b => D g (a.i+1) (put a.x a.i b)
    have edge (b : Bool) : potential x g (child g (some a) b) =
        stepWeight (width g) x a.r a.s (f₀ g a.i a.x) u v b := by
      rw [child, stepWeight]
      cases tau a.r b <;> cases tau a.s (xor b (f₀ g a.i a.x)) <;> rfl
    rw [edge, edge]
    exact (scalar_slack_iff h).mp sc a.r a.s _ _ u v (gap_control_general (width_gap hg) a.i a.x)

private theorem weight_cases (h : Window m x) (r s : Fin 3) (f d : Bits) :
    (weight m x r s f d = 0 ∧ r = 1 ∧ s = 1 ∧ f 0 = true) ∨
    (minW ≤ weight m x r s f d ∧ weight m x r s f d ≤ maxW) := by
  by_cases bad : r = 1 ∧ s = 1 ∧ f 0 = true
  · obtain ⟨rfl, rfl, hf⟩ := bad
    left
    change rawWeight m x (if f 0 then .dead else .oo (tr m false f)) = 0 ∧ _
    rw [ite_eq_left hf]
    exact ⟨rfl, rfl, rfl, hf⟩
  · right
    have hl : live m (compress m r s f d) := by
      rcases phases r with rfl | rfl | rfl <;> rcases phases s with rfl | rfl | rfl <;>
        cases he : f 0 <;> simp [compress, live, he, run_le, tr_lt h.hm] at bad ⊢
    exact (h.compressed_weight_bound _ hl).2

private theorem upper (h : Window (width g) x) (z : Option Cut) : potential x g z ≤ maxW := by
  cases z with
  | none => norm_num [potential, maxW]
  | some a =>
    rcases weight_cases h a.r a.s (F g a.i a.x) (D g a.i a.x) with e | e
    · rw [potential, e.1]; norm_num [maxW]
    · exact e.2

private theorem last_bit (h : Window (width g) x) (z : Option Cut) (b : Bool) :
    minW * (words g 0 (child g z b)).length ≤ potential x g z := by
  cases z with
  | none => simp [words, child, potential]
  | some a =>
    rw [potential]
    rcases weight_cases h a.r a.s (F g a.i a.x) (D g a.i a.x) with ⟨e, r, s, f⟩ | e
    · change f₀ g a.i a.x = true at f
      rw [e, child, r, s, f]
      cases b <;> norm_num [tau, words]
    · refine le_trans ?_ e.1
      cases child g (some a) b <;> norm_num [words, minW]

private theorem length_cost (h : Window (width g) x) (n : Nat) (z : Option Cut) :
    minW * (words g (n+1) z).length ≤ 2 * total x g n z := by
  have splitLen (k : Nat) (y : Option Cut) : (words g (k+1) y).length =
      (words g k (child g y false)).length + (words g k (child g y true)).length := by
    rw [words, List.length_append, List.length_map, List.length_map]
  induction n generalizing z with
  | zero =>
    rw [splitLen, Nat.cast_add, mul_add, total_zero, two_mul]
    exact add_le_add (last_bit h z false) (last_bit h z true)
  | succ n ih =>
    rw [splitLen, Nat.cast_add, mul_add, total_succ, mul_add]
    exact add_le_add (ih _) (ih _)

private theorem weighted_contraction (hg : 1 ≤ g) (hq : 0 < q)
    (h : Window (width g) ((p : ℚ) / q)) (sc : Scalar (width g) ((p : ℚ) / q))
    (n : Nat) (z : Option Cut) :
    (q : ℚ)^n * total ((p : ℚ) / q) g n z ≤ (p : ℚ)^n * total ((p : ℚ) / q) g 0 z := by
  simp only [total_zero]
  have qp : 0 < (q : ℚ) := by exact_mod_cast hq
  induction n generalizing z with
  | zero => simp [total_zero]
  | succ n ih =>
    have s := add_le_add (ih (child g z false)) (ih (child g z true))
    rw [← mul_add, ← mul_add, ← total_succ] at s
    have step := mul_le_mul_of_nonneg_left s qp.le
    rw [← mul_assoc, ← pow_succ', mul_left_comm (q : ℚ) ((p : ℚ)^n)] at step
    refine step.trans ?_
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (contract hg h sc z) qp.le).trans (le_of_eq ?_)
    rw [← mul_assoc, mul_div_cancel₀ _ qp.ne']

private theorem all_gap_word_count (hg : 1 ≤ g) (hq : 0 < q)
    (h : Window (width g) ((p : ℚ) / q)) (sc : Scalar (width g) ((p : ℚ) / q))
    (hist : Int → Bool) (r s : Fin 3) (n : Nat) :
    minW * (q : ℚ)^n * (validWords g hist r s (n+1)).length ≤ (2 * maxW) * (p : ℚ)^n := by
  let z : Option Cut := some ⟨hist, 0, r, s⟩
  have e := weighted_contraction hg hq h sc n z
  rw [total_zero] at e
  calc
    _ = (q : ℚ)^n * (minW * (words g (n+1) z).length) := by unfold validWords z; ring
    _ ≤ (q : ℚ)^n * (2 * total ((p : ℚ) / q) g n z) :=
      mul_le_mul_of_nonneg_left (length_cost h n z) (by positivity)
    _ = 2 * ((q : ℚ)^n * total ((p : ℚ) / q) g n z) := mul_left_comm _ _ _
    _ ≤ 2 * ((p : ℚ)^n * maxW) := mul_le_mul_of_nonneg_left
      (e.trans (mul_le_mul_of_nonneg_left (upper h z) (by positivity))) (by norm_num)
    _ = _ := by ring

private theorem word_count_nat (hg : 1 ≤ g) (hq : 0 < q)
    (h : Window (width g) ((p : ℚ) / q)) (sc : Scalar (width g) ((p : ℚ) / q))
    (hist : Int → Bool) (r s : Fin 3) (n : Nat) :
    q^n * (validWords g hist r s (n+1)).length ≤ 20 * p^n := by
  have e := all_gap_word_count hg hq h sc hist r s n
  unfold minW maxW at e
  have b : (q : ℚ)^n * (validWords g hist r s (n+1)).length ≤ 20 * (p : ℚ)^n := by
    linarith only [e]
  exact_mod_cast b

/-! ## A quantitative gap below the positive cubic root -/

private theorem bracket (n : Nat) :
    ∃ x y : ℚ, 168/100 ≤ x ∧ x ≤ y ∧ y ≤ 170/100 ∧ x^2*(x-1) < 2 ∧
      2 ≤ y^2*(y-1) ∧ y - x ≤ (1/2)^n := by
  induction n with
  | zero => exact ⟨168/100, 170/100, by norm_num⟩
  | succ n ih =>
    obtain ⟨x, y, l, e, r, a, b, w⟩ := ih
    rw [pow_succ (1/2 : ℚ) n]
    by_cases p : ((x+y)/2)^2 * ((x+y)/2 - 1) < 2
    · exact ⟨(x+y)/2, y, by linarith, by linarith, r, p, b, by linarith⟩
    · exact ⟨x, (x+y)/2, l, by linarith, by linarith, a, le_of_not_gt p, by linarith⟩


-- Move the lower endpoint u down by a tenth of its inverse power.
private theorem quantitative_root (hm : 0 < m) :
    ∃ z u : ℚ, Window m z ∧ Scalar m z ∧ 1 ≤ u ∧ u^2 * (u-1) < 2 ∧
      z ≤ u - 1/10 * t u ^ (2*m) := by
  by_cases he : m = 1
  · subst m
    refine ⟨83/50, 339/200, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [Scalar, c, cAt, aa, bb, t]
  obtain ⟨u, y, l, e, r, a, b, w⟩ := bracket (2*m+11)
  have yl : 16955/10000 ≤ y := by
    by_contra! hy
    have sq := pow_le_pow_left₀ (show 0 ≤ y by linarith) hy.le 2
    linarith only [b, hy, mul_le_mul_of_nonneg_right sq (show 0 ≤ y-1 by linarith)]
  have ul : 16953/10000 ≤ u := by
    linarith only [yl, w, pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1/2)
      (by norm_num) (show 15 ≤ 2*m+11 by omega)]
  have U : Window m u := ⟨hm, by linarith, e.trans r⟩
  set z := u - 1/10 * t u ^ (2*m) with hz
  have zu : z ≤ u := sub_le_self u (mul_nonneg (by norm_num) (pow_pos U.tp (2*m)).le)
  have zl : 1683/1000 ≤ z := by
    have tu : t u ≤ 59/100 := by rw [t, div_le_iff₀ U.xp]; linarith only [ul]
    linarith only [hz, ul, U.powers (show 4 ≤ 2*m by omega), pow_le_pow_left₀ U.tp.le tu 4]
  have h : Window m z := ⟨hm, by linarith, zu.trans (e.trans r)⟩
  refine ⟨z, u, h, ?_, by linarith, a, hz.le⟩
  -- The residual consumes at most a quarter of the difference between the two edges.
  have az : 35/100 ≤ aa z := by
    have bz : bb z ≤ 546/1000 := by rw [bb, div_le_iff₀ h.den]; nlinarith only [zl]
    rw [aa, le_sub_comm, div_le_iff₀ h.xp]
    linarith only [bz, zl]
  have lower : 53/100 * t z ^ (2*m) ≤ c m z := by
    have tz : 53/100 * t z ≤ 315/1000 := by
      rw [t, ← mul_div_assoc, div_le_iff₀ h.xp]
      linarith only [zl]
    have pk := (pow_pos h.tp (2*(m-1)+1)).le
    rw [show 2*m = 2*(m-1)+1+1 by omega, pow_succ, c]
    linarith only [(h.edges (m-1) (by omega)).1.1, (h.residual (k := 2*(m-1)+1) (by omega)).2,
      mul_le_mul_of_nonneg_right az pk, mul_le_mul_of_nonneg_right h.eb.1 pk,
      mul_le_mul_of_nonneg_right tz pk]
  have slope : y^2 + z*y + z^2 - y - z ≤ 527/100 := by
    nlinarith only [zl, h.hi, yl, r]
  have tu : t u ≤ t z := one_div_le_one_div_of_le h.xp zu
  rw [pow_add] at w
  unfold Scalar
  linarith only [b, w, hz, lower, mul_le_mul_of_nonneg_left slope (sub_nonneg.mpr (zu.trans e)),
    pow_le_pow_left₀ (by norm_num) h.tb.1 (2*m), pow_le_pow_left₀ U.tp.le tu (2*m),
    pow_pos h.tp (2*m)]

theorem all_gap_quantitative (g : Nat) (hg : 1 ≤ g) :
    ∃ p q : Nat, 0 < q ∧ Scalar (width g) ((p : ℚ) / q) ∧
      (∀ lam : ℝ, 0 < lam → lam^3 = lam^2 + 2 →
        (p : ℝ) / q ≤ lam - (1/10 : ℝ) * (lam⁻¹) ^ (2 * width g)) ∧
      ∀ (hist : Int → Bool) (r s : Fin 3) (n : Nat),
        q^n * (validWords g hist r s (n+1)).length ≤ 20 * p^n := by
  obtain ⟨z, u, h, sc, hu, a, d⟩ := quantitative_root (m := width g) (by unfold width; positivity)
  have e : (z.num.toNat : ℚ) / z.den = z := by
    rw [Rat.natCast_div_eq_divInt, Int.toNat_of_nonneg (Rat.num_nonneg.mpr h.xp.le), Rat.num_divInt_den]
  rw [← e] at h sc d
  refine ⟨z.num.toNat, z.den, z.pos, sc, ?_, word_count_nat hg z.pos h sc⟩
  intro lam hl root
  rw [t, one_div u] at d
  have gap := (Rat.cast_le (K := ℝ)).mpr d
  have cubic := (Rat.cast_lt (K := ℝ)).mpr a
  push_cast at gap cubic
  have u1 : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  have le : (u : ℝ) ≤ lam := by
    by_contra! bad
    linarith only [cubic, root, mul_le_mul_of_nonneg_left bad.le (sq_nonneg lam),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le bad.le 2) (sub_nonneg.mpr u1)]
  have hi := inv_anti₀ (show 0 < (u : ℝ) by linarith only [u1]) le
  exact gap.trans (sub_le_sub le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hl.le) hi (2 * width g)) (by norm_num)))

/-! ## Finite histories and factors of the two-sided shift -/

private theorem iterC_congr_window (g : Nat) {x y : Int → Bool} {i : Int}
    (h : ∀ j, i - 2 * (g : Int) ≤ j → j ≤ i → x j = y j) : iterC g x i = iterC g y i := by
  induction g generalizing x y with
  | zero => exact h i (by omega) le_rfl
  | succ g ih =>
    rw [iterC, iterC]
    apply ih
    intro j hj hi
    rw [stepC, stepC, h j (by omega) hi, h (j-1) (by omega) (by omega),
      h (j-2) (by omega) (by omega)]

private theorem words_congr_window (g n : Nat) {x y : Int → Bool} {i : Int}
    (h : ∀ j, i - 2 * (g : Int) ≤ j → j < i → x j = y j) (r s : Fin 3) :
    words g n (some ⟨x, i, r, s⟩) = words g n (some ⟨y, i, r, s⟩) := by
  induction n generalizing x y i r s with
  | zero => rfl
  | succ n ih =>
    have agree (b : Bool) : ∀ j, i - 2 * (g : Int) ≤ j → j ≤ i → put x i b j = put y i b j := by
      intro j hj hi
      by_cases e : j = i
      · simp [put, e]
      · simp [put, e, h j hj (by omega)]
    have hf : f₀ g i x = f₀ g i y := by
      have erase (z : Int → Bool) : f₀ g i z = f₀ g i (put z i false) :=
        f₀_congr_left g (fun j hj => by simp [put, hj.ne])
      rw [erase x, erase y, f₀, f₀, agree false i (by omega) le_rfl, iterC_congr_window g (agree false)]
    have branch (b : Bool) : words g n (child g (some ⟨x, i, r, s⟩) b) =
        words g n (child g (some ⟨y, i, r, s⟩) b) := by
      simp only [child, hf]
      cases tau r b <;> cases tau s (xor b (f₀ g i y)) <;> try rfl
      apply ih
      exact fun j hj hi => agree b j (by omega) (by omega)
    rw [words, words, branch false, branch true]

private theorem validWords_congr_window (g : Nat) {x y : Int → Bool}
    (h : ∀ j, -2 * (g : Int) ≤ j → j < 0 → x j = y j) (r s : Fin 3) (n : Nat) :
    validWords g x r s n = validWords g y r s n :=
  words_congr_window g n (i := 0) (fun j hj => h j (by omega)) r s

section
open Ruliology.CellularAutomata

private def reflect (x : Int → Bool) (i : Int) : Bool := x (-i)

private theorem stepC_reflect (x : Int → Bool) (i : Int) :
    stepC (reflect x) i = reflect (Rule30SidewaysSynchronization.step30 x) (i - 1) := by
  unfold stepC reflect Rule30SidewaysSynchronization.step30 Rule30Realization.evol Rule30Jen.rule
  have h0 : -(i - 1) - 1 = -i := by omega
  have h2 : -(i - 1) + 1 = -(i - 2) := by omega
  rw [h0, h2]
  rfl

private theorem stepC_shift (x : Int → Bool) (d i : Int) :
    stepC (fun j => x (j - d)) i = stepC x (i - d) := by
  unfold stepC
  dsimp only
  have h1 : i - 1 - d = i - d - 1 := by omega
  have h2 : i - 2 - d = i - d - 2 := by omega
  rw [h1, h2]

private theorem iterC_reflect_eq_evol (g : Nat) (x : Int → Bool) (i : Int) :
    iterC g (reflect x) i = reflect (Rule30Realization.evol x g) (i - (g : Int)) := by
  induction g generalizing x i with
  | zero =>
    simp [iterC, Rule30Realization.evol, reflect]
  | succ g ih =>
    rw [iterC_succ]
    have hfun : iterC g (reflect x) = fun j => reflect (Rule30Realization.evol x g) (j - (g : Int)) := by
      funext j
      exact ih x j
    rw [hfun, stepC_shift, stepC_reflect]
    have hev : Rule30SidewaysSynchronization.step30 (Rule30Realization.evol x g) =
        Rule30Realization.evol x (g + 1) := by
      funext p
      rfl
    rw [hev]
    unfold reflect
    congr 1
    omega

private theorem noSync_reflect_iff (x : Int → Bool) :
    NoSync (reflect x) ↔ Rule30NonSyncGenerations.NoForbiddenBlock x := by
  constructor
  · intro h p k ⟨hp0, hones, hpe⟩
    refine h (-p) k ⟨?_, ?_, ?_⟩
    · simpa [reflect] using hp0
    · intro j hj1 hj2
      dsimp only [reflect]
      convert hones j hj1 hj2 using 2
      omega
    · dsimp only [reflect]
      convert hpe using 2
      omega
  · intro h a k ⟨ha0, hones, hae⟩
    refine h (-a) k ⟨?_, ?_, ?_⟩
    · simpa [reflect] using ha0
    · intro j hj1 hj2
      dsimp only [reflect] at hones
      convert hones j hj1 hj2 using 2
      omega
    · dsimp only [reflect] at hae
      convert hae using 2
      omega

private theorem noSync_shift (x : Int → Bool) (d : Int) :
    NoSync (fun j => x (j - d)) ↔ NoSync x := by
  constructor
  · intro h a k ⟨ha0, hones, hae⟩
    refine h (a + d) k ⟨?_, ?_, ?_⟩
    · convert ha0 using 2; omega
    · intro j hj1 hj2
      convert hones j hj1 hj2 using 2; omega
    · convert hae using 2; omega
  · intro h a k ⟨ha0, hones, hae⟩
    refine h (a - d) k ⟨?_, ?_, ?_⟩
    · exact ha0
    · intro j hj1 hj2
      convert hones j hj1 hj2 using 2; omega
    · convert hae using 2; omega

private theorem noSync_iterC_reflect_iff (g : Nat) (x : Int → Bool) :
    NoSync (iterC g (reflect x)) ↔
      Rule30NonSyncGenerations.NonSyncRow (Rule30Realization.evol x g) := by
  have hfun : iterC g (reflect x) = fun i => reflect (Rule30Realization.evol x g) (i - (g : Int)) :=
    funext (iterC_reflect_eq_evol g x)
  rw [hfun, noSync_shift, noSync_reflect_iff,
    ← Rule30NonSyncGenerations.nonSyncRow_iff_noForbidden]

private theorem evol_shift (x : Int → Bool) (d : Int) : ∀ (t : Nat) (p : Int),
    Rule30Realization.evol (fun q => x (q + d)) t p = Rule30Realization.evol x t (p + d)
  | 0, _ => rfl
  | t + 1, p => by
    show Rule30Jen.rule (Rule30Realization.evol (fun q => x (q + d)) t (p - 1))
                        (Rule30Realization.evol (fun q => x (q + d)) t p)
                        (Rule30Realization.evol (fun q => x (q + d)) t (p + 1)) =
         Rule30Jen.rule (Rule30Realization.evol x t (p + d - 1))
                        (Rule30Realization.evol x t (p + d))
                        (Rule30Realization.evol x t (p + d + 1))
    rw [evol_shift x d t (p - 1), evol_shift x d t p, evol_shift x d t (p + 1)]
    congr 1 <;> congr 1 <;> omega

private theorem nonSyncRow_shift (x : Int → Bool) (d : Int) :
    Rule30NonSyncGenerations.NonSyncRow (fun q => x (q + d)) ↔
      Rule30NonSyncGenerations.NonSyncRow x := by
  rw [Rule30NonSyncGenerations.nonSyncRow_iff_noForbidden,
      Rule30NonSyncGenerations.nonSyncRow_iff_noForbidden,
      ← noSync_reflect_iff, ← noSync_reflect_iff]
  have hfun : reflect (fun q => x (q + d)) = fun i => reflect x (i - d) := by
    funext i; dsimp only [reflect]; congr 1; omega
  rw [hfun, noSync_shift]

private theorem block_succ_right (y : Int → Bool) (i : Int) (n : Nat) :
    block y i (n + 1) = block y i n ++ [y (i + (n : Int))] := by
  induction n generalizing i with
  | zero => simp [block]
  | succ n ih =>
    show y i :: block y (i + 1) (n + 1) =
      (y i :: block y (i + 1) n) ++ [y (i + ((n + 1 : Nat) : Int))]
    rw [ih (i + 1), List.cons_append]
    rw [show i + 1 + (n : Int) = i + ((n + 1 : Nat) : Int) by omega]

private theorem eastWord_reverse_eq_block (x : Int → Bool) (p : Int) (n : Nat) :
    (Rule30NonSyncGenerations.eastWord x p n).reverse =
      block (fun i => x (p + (n : Int) - 1 - i)) 0 n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Rule30NonSyncGenerations.eastWord, List.reverse_cons, ih (p + 1), block_succ_right]
    have hfun : (fun i : Int => x (p + 1 + (n : Int) - 1 - i)) =
        fun i : Int => x (p + ((n + 1 : Nat) : Int) - 1 - i) := by
      funext i; congr 1; omega
    rw [hfun]
    rw [show p + ((n + 1 : Nat) : Int) - 1 - (0 + (n : Int)) = p by omega]

/-- Words of length `n` occurring in bi-infinite Rule 30 rows `x` that stay non-synchronizing
both at time `0` and after `g` steps of `Rule30Realization.evol`. -/
def InGlobalFactor (g n : Nat) (w : List Bool) : Prop :=
  ∃ (x : Int → Bool) (p : Int),
    Rule30NonSyncGenerations.NonSyncRow x ∧
    Rule30NonSyncGenerations.NonSyncRow (Rule30Realization.evol x g) ∧
    Rule30NonSyncGenerations.eastWord x p n = w

/-- The finite set of length-`n` words occurring in Rule 30 rows `x` with `NonSyncRow x` and
`NonSyncRow (evol x g)`. -/
noncomputable def globalFactors (g n : Nat) : Finset (List Bool) := by
  classical
  exact ((Finset.univ.biUnion fun z : (Fin (2 * g) → Bool) × Fin 3 × Fin 3 =>
    (validWords g (fun j =>
      if h : -2 * (g : Int) ≤ j ∧ j < 0 then z.1 ⟨(-1 - j).toNat, by omega⟩ else false)
      z.2.1 z.2.2 n).toFinset).image List.reverse).filter (InGlobalFactor g n)

theorem mem_globalFactors {g n : Nat} {w : List Bool} :
    w ∈ globalFactors g n ↔ InGlobalFactor g n w := by
  classical
  unfold globalFactors
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hw => ⟨?_, hw⟩⟩
  obtain ⟨x, p, hx, hgx, rfl⟩ := hw
  let d : Int := p + (n : Int) - 1
  let x' : Int → Bool := fun q => x (q + d)
  let y : Int → Bool := reflect x'
  have hy : NoSync y := by
    rw [noSync_reflect_iff, ← Rule30NonSyncGenerations.nonSyncRow_iff_noForbidden]
    exact (nonSyncRow_shift x d).mpr hx
  have hgy : NoSync (iterC g y) := by
    rw [noSync_iterC_reflect_iff]
    have hev : Rule30Realization.evol x' g = fun q => Rule30Realization.evol x g (q + d) :=
      funext (evol_shift x d g)
    rw [hev]
    exact (nonSyncRow_shift (Rule30Realization.evol x g) d).mpr hgx
  obtain ⟨r, s, mem⟩ := block_of_noSyncOn (x := y) (g := g) (n := n)
    (fun a k _ _ => hy a k) (fun a k _ _ => hgy a k)
  let code : Fin (2 * g) → Bool := fun i => y (-1 - (i.val : Int))
  let ch : Int → Bool := fun j =>
    if h : -2 * (g : Int) ≤ j ∧ j < 0 then code ⟨(-1 - j).toNat, by omega⟩ else false
  have hc : ∀ j, -2 * (g : Int) ≤ j → j < 0 → y j = ch j := by
    intro j hj hi
    dsimp only [ch]
    rw [dite_eq_left (And.intro hj hi)]
    change y j = y (-1 - ((-1 - j).toNat : Int))
    exact congrArg y (by omega)
  rw [validWords_congr_window g hc r s n] at mem
  have hblk : block y 0 n = (Rule30NonSyncGenerations.eastWord x p n).reverse := by
    rw [eastWord_reverse_eq_block]
    have hfun : (fun i : Int => x (p + (n : Int) - 1 - i)) = y := by
      funext i; dsimp only [y, reflect, x', d]; congr 1; omega
    rw [hfun]
  rw [hblk] at mem
  refine Finset.mem_image.mpr ⟨(Rule30NonSyncGenerations.eastWord x p n).reverse, ?_, List.reverse_reverse _⟩
  exact Finset.mem_biUnion.mpr ⟨(code, r, s), Finset.mem_univ _, List.mem_toFinset.mpr mem⟩

theorem global_factor_word_count (g : Nat) (hg : 1 ≤ g) :
    ∃ p q : Nat, 0 < q ∧
      (∀ lam : ℝ, 0 < lam → lam^3 = lam^2 + 2 →
        (p : ℝ) / q ≤ lam - (1/10 : ℝ) * (lam⁻¹) ^ (2 * width g)) ∧
      ∀ n : Nat, q^n * (globalFactors g (n+1)).card ≤ 180 * 4^g * p^n := by
  classical
  obtain ⟨p, q, hq, _, gap, count⟩ := all_gap_quantitative g hg
  refine ⟨p, q, hq, gap, fun n => ?_⟩
  unfold globalFactors
  refine (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _)).trans ?_
  refine (Nat.mul_le_mul_left _ Finset.card_image_le).trans ?_
  refine (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (20 * p^n) ?_).trans ?_
  · intro z _
    exact (Nat.mul_le_mul_left _ (List.toFinset_card_le _)).trans
      (count _ z.2.1 z.2.2 n)
  · rw [smul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, pow_mul, show (2 : Nat)^2 = 4 by rfl]
    exact le_of_eq (by ring)

end

end Rule30Equivalents.AllGapContraction
