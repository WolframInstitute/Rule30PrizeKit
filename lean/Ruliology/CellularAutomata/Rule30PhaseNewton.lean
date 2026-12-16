module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30MahlerLucasEastAlgebra

/-!
Phase-restricted Newton support on actual Rule 30 right diagonals. Combines the
dyadic support calculus and binomial decimation of Tigran Nersissian
(https://doi.org/10.5281/zenodo.22747739, https://doi.org/10.5281/zenodo.22747521), the lifted
Boolean evaluations of Castronuovo, Dennunzio and Margara (https://arxiv.org/abs/2610.34096, §6),
and the phase clocks of Jimmy Söderman, *To Commit Is to Forget*
(https://doi.org/10.5281/zenodo.25199385), over the kit's `Rule30MahlerLucasEastAlgebra`.
No fixed-center claim.
-/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30PhaseNewton

inductive Bits : Nat → Type where
  | nil : Bits 0
  | cons : Bool → Bits n → Bits (n+1)
  deriving DecidableEq

def sub : {n : Nat} → Bits n → Bits n → Prop
  | 0, .nil, .nil => True
  | _+1, .cons a x, .cons b y => (a = true → b = true) ∧ sub x y

def zeta : {n : Nat} → (Bits n → Bool) → Bits n → Bool
  | 0, c, .nil => c .nil
  | _+1, c, .cons b t =>
    zeta (fun s => c (.cons false s)) t ^^
      (b && zeta (fun s => c (.cons true s)) t)

theorem zeta_xor : ∀ {n} (x y : Bits n → Bool) (r : Bits n),
    zeta (fun q => x q ^^ y q) r = (zeta x r ^^ zeta y r)
  | 0, _, _, .nil => rfl
  | _+1, x, y, .cons b r => by
    simp only [zeta]
    rw [zeta_xor, zeta_xor]
    generalize zeta (fun q => x (.cons false q)) r = a
    generalize zeta (fun q => y (.cons false q)) r = c
    generalize zeta (fun q => x (.cons true q)) r = d
    generalize zeta (fun q => y (.cons true q)) r = e
    cases b <;> cases a <;> cases c <;> cases d <;> cases e <;> rfl

theorem zeta_twice : ∀ {n} (x : Bits n → Bool) (r : Bits n), zeta (zeta x) r = x r
  | 0, _, .nil => rfl
  | _+1, x, .cons false r => by
    simp only [zeta, Bool.false_and, Bool.xor_false]
    exact zeta_twice _ r
  | _+1, x, .cons true r => by
    simp only [zeta, Bool.false_and, Bool.true_and, Bool.xor_false]
    rw [zeta_xor]; simp only [zeta_twice]
    cases x (.cons false r) <;> cases x (.cons true r) <;> rfl

theorem zeta_local : ∀ {n} {x y : Bits n → Bool} (r : Bits n),
    (∀ q, sub q r → x q = y q) → zeta x r = zeta y r
  | 0, _, _, .nil, h => h .nil trivial
  | _+1, x, y, .cons false r, h => by
    simp only [zeta, Bool.false_and, Bool.xor_false]
    exact zeta_local r (fun q hq => h (.cons false q) ⟨by decide, hq⟩)
  | _+1, x, y, .cons true r, h => by
    simp only [zeta, Bool.true_and]
    rw [zeta_local r (fun q hq => h (.cons false q) ⟨by decide, hq⟩),
        zeta_local r (fun q hq => h (.cons true q) ⟨by decide, hq⟩)]

def Downward {n : Nat} (S : Bits n → Prop) : Prop :=
  ∀ r q, S r → sub q r → S q

def Agree {n : Nat} (S : Bits n → Prop) (x y : Bits n → Bool) : Prop :=
  ∀ r, S r → x r = y r

/-- On a downward-closed set of phases, observed values and Newton blocks
determine exactly the same information. -/
theorem down_iff {n : Nat} {S : Bits n → Prop} (d : Downward S)
    (x y : Bits n → Bool) :
    Agree S (zeta x) (zeta y) ↔ Agree S x y := by
  constructor
  · intro h r hr
    have e := zeta_local r (fun q hq => h q (d r q hr hq))
    simpa only [zeta_twice] using e
  · intro h r hr
    exact zeta_local r (fun q hq => h q (d r q hr hq))

/-- If the possible support is covered by a downward-closed list of allowed
phases, then agreement on those phases forces full block agreement. -/
theorem covered_support_detects {n : Nat} {S : Bits n → Prop} (d : Downward S)
    (x y : Bits n → Bool) (hx : ∀ r, ¬ S r → x r = y r)
    (h : Agree S (zeta x) (zeta y)) : x = y := by
  classical
  funext r
  by_cases hr : S r
  · exact (down_iff d x y).mp h r hr
  · exact hx r hr

/-- For unrestricted Newton blocks, any omitted phase yields an explicit
nonzero block invisible on every observed phase. -/
theorem invisible_if_missing {n : Nat} (S : Bits n → Prop) (r : Bits n) (hr : ¬ S r) :
    ∃ x : Bits n → Bool, (∃ i, x i = true) ∧ ∀ q, S q → zeta x q = false := by
  let spike : Bits n → Bool := fun q => decide (q=r)
  let x := zeta spike
  refine ⟨x, ?_, ?_⟩
  · apply Classical.byContradiction
    intro hn
    have hzero (i : Bits n) : x i = false := by
      cases hi : x i
      · rfl
      · exact False.elim (hn ⟨i,hi⟩)
    have e := zeta_local (x := x) (y := fun _ => false) r (fun q _ => hzero q)
    have hz : ∀ {m} (q : Bits m), zeta (fun _ => false) q = false := by
      intro m q
      induction q with
      | nil => rfl
      | cons b q ih =>
        cases b <;> simp [zeta,ih]
    rw [hz] at e
    change zeta (zeta spike) r = false at e
    simp [zeta_twice,spike] at e
  · intro q hq
    have he : q ≠ r := fun eq => hr (eq ▸ hq)
    change zeta (zeta spike) q = false
    simp [zeta_twice,spike,he]

def xorSum : {n : Nat} → (Bits n → Bool) → Bool
  | 0, c => c .nil
  | _+1, c => xorSum (fun s => c (.cons false s)) ^^ xorSum (fun s => c (.cons true s))

def subb : {n : Nat} → Bits n → Bits n → Bool
  | 0, .nil, .nil => true
  | _+1, .cons a x, .cons b y => (!a || b) && subb x y

theorem subb_spec : ∀ {n} (q r : Bits n), subb q r = true ↔ sub q r
  | 0, .nil, .nil => by simp [sub,subb]
  | _+1, .cons a q, .cons b r => by
    cases a <;> cases b <;> simp [subb,sub,subb_spec]

theorem xorSum_zero : ∀ {n}, xorSum (n := n) (fun _ => false) = false
  | 0 => rfl
  | n+1 => by simp [xorSum, xorSum_zero (n := n)]

/-- The matrix entry is the binary submask indicator, as in Lucas's theorem. -/
theorem zeta_sum : ∀ {n} (x : Bits n → Bool) (r : Bits n),
    zeta x r = xorSum (fun q => subb q r && x q)
  | 0, _, .nil => rfl
  | _+1, x, .cons false r => by
    simp only [zeta,xorSum,subb,Bool.not_false,Bool.true_or,Bool.true_and,
      Bool.not_true,Bool.false_or,Bool.false_and,Bool.xor_false]
    rw [xorSum_zero, Bool.xor_false]
    exact zeta_sum _ r
  | _+1, x, .cons true r => by
    simp only [zeta,xorSum,subb,Bool.not_false,Bool.true_or,Bool.true_and,
      Bool.not_true,Bool.false_or]
    rw [zeta_sum (fun q => x (.cons false q)) r,zeta_sum (fun q => x (.cons true q)) r]

/-- Every observation table is achieved by exactly one unrestricted block.
The free missing phase values parametrize the entire invisible space. -/
theorem table_unique {n : Nat} (y : Bits n → Bool) :
    ∃ x : Bits n → Bool, zeta x = y ∧
      ∀ x' : Bits n → Bool, zeta x' = y → x' = x := by
  refine ⟨zeta y, ?_, ?_⟩
  · funext r
    exact zeta_twice y r
  · intro x' hx
    funext r
    rw [← hx]
    exact (zeta_twice x' r).symm


def foldAxis {n : Nat} (b : Bool) (x : Bits (n+1) → Bool) : Bits n → Bool :=
  if b then fun q => x (.cons false q) ^^ x (.cons true q)
  else fun q => x (.cons false q)

/-- A fixed zero phase bit drops the upper coefficient layer; a fixed one
phase bit XORs the two layers. -/
theorem fixed_axis {n : Nat} (b : Bool) (x : Bits (n+1) → Bool) (r : Bits n) :
    zeta x (.cons b r) = zeta (foldAxis b x) r := by
  cases b
  · simp [foldAxis,zeta]
  · simp only [zeta, Bool.true_and, foldAxis, ite_true]
    exact (zeta_xor _ _ r).symm

/-- Two blocks are observationally identical on a whole face if and only
if the corresponding folded coefficient blocks agree. -/
theorem fixed_axis_iff {n : Nat} (b : Bool) (x y : Bits (n+1) → Bool) :
    (∀ r, zeta x (.cons b r) = zeta y (.cons b r)) ↔ foldAxis b x = foldAxis b y := by
  constructor
  · intro h
    have e : zeta (foldAxis b x) = zeta (foldAxis b y) := by
      funext r
      simpa only [fixed_axis] using h r
    funext r
    exact (zeta_twice _ r).symm.trans ((congrArg (fun f => zeta f r) e).trans (zeta_twice _ r))
  · intro h r
    rw [fixed_axis, fixed_axis, h]


open Rule30MahlerLucasEastAlgebra (binom2 subset_bits eval U diagonal_recurrence)
open Rule30FiniteDiagonals (Rd)

def decimBit (b : Bool) : List Nat → List Nat
  | [] => []
  | a :: xs => if b || decide (a%2=0) then a/2 :: decimBit b xs else decimBit b xs

theorem binom_phase_bit (n a : Nat) (b : Bool) :
    binom2 (2*n+b.toNat) a = ((b || decide (a%2=0)) && binom2 n (a/2)) := by
  have hh (t : Nat) : binom2 t a =
      (decide (a%2=0 ∨ t%2=1) && binom2 (t/2) (a/2)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,subset_bits]
    constructor
    · intro h
      refine ⟨?_,?_⟩
      · by_cases x : a%2=0
        · exact Or.inl x
        · exact Or.inr (Nat.mod_two_eq_one_iff_testBit_zero.mpr
            (h 0 (Nat.mod_two_eq_one_iff_testBit_zero.mp (by omega))))
      · intro j aBit
        rw [Nat.testBit_div_two]
        exact h (j+1) (by simpa only [Nat.testBit_div_two] using aBit)
    · rintro ⟨lo,hi⟩ j aBit
      cases j with
      | zero =>
        rcases lo with even | odd
        · have e := Nat.mod_two_eq_zero_iff_testBit_zero.mp even
          rw [e] at aBit
          cases aBit
        · exact Nat.mod_two_eq_one_iff_testBit_zero.mp odd
      | succ j =>
        simpa only [Nat.testBit_div_two] using hi j
          (by simpa only [Nat.testBit_div_two] using aBit)
  rw [hh]
  cases b
  · simp
  · simp [show (2*n+1)/2=n by omega]

theorem eval_decim_bit (xs : List Nat) (b : Bool) (n : Nat) :
    eval xs (2*n+b.toNat) = eval (decimBit b xs) n := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [eval, binom_phase_bit, ih]
    cases h : b || decide (a%2=0) <;> simp [decimBit,h,eval]

def index {n : Nat} : Bits n → Nat
  | .nil => 0
  | .cons b t => 2 * index t + b.toNat

def decim {n : Nat} : Bits n → List Nat → List Nat
  | .nil, xs => xs
  | .cons b t, xs => decim t (decimBit b xs)

theorem eval_decim {k : Nat} (r : Bits k) (xs : List Nat) (t : Nat) :
    eval xs (2^k*t+index r) = eval (decim r xs) t := by
  induction r generalizing xs with
  | nil => simp [index,decim]
  | @cons k b r ih =>
    rw [show 2^(k+1)*t + index (.cons b r) =
      2*(2^k*t+index r)+b.toNat by
        rw [index,Nat.pow_succ,Nat.mul_right_comm (2^k) 2 t]
        omega]
    rw [eval_decim_bit, ih]; rfl

/-- All dyadic phases of the actual right diagonals use the restricted
Newton support. Repeated indices in the projected list cancel in XOR. -/
theorem diagonal_decim (x : Int → Bool) (M : Int)
    (rightVacuum : ∀ p : Int, M < p → x p = false) (d : Nat)
    {k : Nat} (r : Bits k) (t : Nat) :
    Rd x M d (2^k*t+index r) = eval (decim r (U x M d)) t := by
  rw [← diagonal_recurrence x M rightVacuum, eval_decim]
end Ruliology.CellularAutomata.Rule30PhaseNewton
