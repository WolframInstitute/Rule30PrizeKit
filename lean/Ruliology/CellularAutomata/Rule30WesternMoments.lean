module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Zero-wall western Lucas moments and island-parity laws for Rule 30

For the zero-boundary integer Rule 30 map `S b n = (n >>> 1) ^^^ (n ||| (2 * n + b.toNat))`
(`S_bit_zero`, `S_bit_succ`), define the mod-2 Pascal binomial moments
`moment a N r = xorRange N (fun i => a i && pascal i r)` over bit-vectors `a : Nat → Bool`,
together with the horizontal bond indicator `bonds a i = a i && shift a i` and island-start
indicator `islands a i = a i && !(shift a i)`.

This module establishes:
- **Linearity, extension, and shift laws (`moment_add`, `moment_extend`, `moment_shift_zero`,
  `moment_shift_succ`):** `moment` is linear over `xor` and obeys Pascal's shift recurrence.
- **Island-parity identity (`island_parity`):** for every `n < 2 ^ W` and boundary bit `b`, the
  zeroth moment of `S b n` equals the XOR of the `0`-th and `1`-st moments of `n` and `islands`,
  plus `b`.
- **Zero-wall Lucas moment law (`zero_wall_lucas_moments`):** exact closed-form relation for
  every higher Lucas moment `j` of the zero-wall Rule 30 image `S b n`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WesternMoments

open Ruliology.CellularAutomata Rule30Jen Rule30ZeroBoundary

def xorRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorRange n f) (f n)

private theorem xorRange_zero (n : Nat) (f : Nat → Bool) (h : ∀ i, i < n → f i = false) :
    xorRange n f = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorRange, ih (fun i hi => h i (by omega)), h n (by omega)]; rfl

private theorem xorRange_congr (n : Nat) (f g : Nat → Bool) (h : ∀ i, i < n → f i = g i) :
    xorRange n f = xorRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorRange, xorRange, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem xorRange_xor (n : Nat) (f g : Nat → Bool) :
    xor (xorRange n f) (xorRange n g) = xorRange n (fun i => xor (f i) (g i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [xorRange, xorRange, xorRange, ←ih]
    cases xorRange n f <;> cases xorRange n g <;> cases f n <;> cases g n <;> rfl

def S (b : Bool) (n : Nat) : Nat := (n >>> 1) ^^^ (n ||| (2 * n + b.toNat))

theorem S_bit_zero (b : Bool) (n : Nat) :
    (S b n).testBit 0 = rule (n.testBit 1) (n.testBit 0) b := by
  unfold S rule
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.add_zero]
  rw [IntegerForm.testBit_two_mul_add_zero _ _ (by cases b <;> decide)]
  cases b <;> rfl

theorem S_bit_succ (b : Bool) (n j : Nat) :
    (S b n).testBit (j + 1) = rule (n.testBit (j + 2)) (n.testBit (j + 1)) (n.testBit j) := by
  unfold S rule
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
  rw [IntegerForm.testBit_two_mul_add_succ _ _ _ (by cases b <;> decide)]
  rw [show 1 + (j + 1) = j + 2 by omega]

abbrev Bits := Nat→Bool

def add (a b : Bits) (i : Nat) : Bool := xor (a i) (b i)
def shift (a : Bits) : Bits
  | 0 => false
  | i+1 => a i

def impulse (b : Bool) : Bits
  | 0 => b
  | _+1 => false

def bonds (a : Bits) (i : Nat) : Bool := a i && shift a i
def islands (a : Bits) (i : Nat) : Bool := a i && !(shift a i)

def pascal : Nat→Nat→Bool
  | 0, r => (r==0)
  | n+1, 0 => pascal n 0
  | n+1, r+1 => xor (pascal n (r+1)) (pascal n r)

def moment (a : Bits) (N r : Nat) : Bool := xorRange N fun i=>a i && pascal i r

private theorem pascal_zero (i : Nat) : pascal i 0=true := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

private theorem head_xor_range (a : Bits) (N : Nat) :
    xorRange (N+1) a=xor (a 0) (xorRange N (fun i=>a (i+1))) := by
  induction N with
  | zero => simp [xorRange]
  | succ N ih =>
    rw [xorRange,ih,xorRange]
    cases a 0 <;> cases a (N+1) <;> cases xorRange N (fun i=>a (i+1)) <;> rfl

theorem moment_add (a b : Bits) (N r : Nat) :
    moment (add a b) N r=xor (moment a N r) (moment b N r) := by
  unfold moment
  rw [xorRange_xor]
  apply xorRange_congr
  intro i _
  unfold add
  cases a i <;> cases b i <;> cases pascal i r <;> decide

theorem moment_extend {a : Bits} {N M r : Nat} (order : N≤M)
    (clear : ∀ i,N≤i → a i=false) : moment a M r=moment a N r := by
  have same : ∀ p,moment a (N+p) r=moment a N r := by
    intro p
    induction p with
    | zero => rfl
    | succ p ih =>
      unfold moment at *
      rw [show N+(p+1)=N+p+1 by omega,xorRange,ih,clear _ (by omega)]
      simp
  exact (show N+(M-N)=M by omega) ▸ same (M-N)

theorem moment_shift_zero (a : Bits) (N : Nat) : moment (shift a) (N+1) 0=moment a N 0 := by
  unfold moment
  rw [head_xor_range]
  simp only [shift,Bool.false_xor,pascal_zero,Bool.and_true]

theorem moment_shift_succ (a : Bits) (N r : Nat) : moment (shift a) (N+1) (r+1)=
    xor (moment a N (r+1)) (moment a N r) := by
  unfold moment
  rw [head_xor_range,xorRange_xor]
  simp only [shift,Bool.false_and,Bool.false_xor,pascal]
  apply xorRange_congr
  intro i _
  cases a i <;> cases pascal i (r+1) <;> cases pascal i r <;> decide

private theorem moment_impulse (b : Bool) (N r : Nat) :
    moment (impulse b) (N+1) r=(b && (r==0)) := by
  unfold moment
  rw [head_xor_range]
  rw [xorRange_zero N _ (by intro i _; rfl)]
  simp [impulse,pascal]

private theorem moment_zero_read (a : Bits) (N : Nat) : moment a N 0=xorRange N a := by
  unfold moment
  apply xorRange_congr
  intro i _
  simp [pascal_zero]

private theorem shift_law (n : Nat) (b : Bool) :
    shift (S b n).testBit=
      add (add (add n.testBit (shift n.testBit)) (shift (shift n.testBit)))
        (add (impulse (n.testBit 0))
          (shift (add (impulse (b && !n.testBit 0)) (bonds n.testBit)))) := by
  funext j
  rcases j with _|_|j
  · simp [shift,add,impulse]
  · change (S b n).testBit 0=_
    rw [S_bit_zero]
    simp only [add,shift,impulse,bonds,rule]
    cases n.testBit 0 <;> cases n.testBit 1 <;> cases b <;> decide
  · change (S b n).testBit (j+1)=_
    rw [S_bit_succ]
    simp only [add,shift,impulse,bonds,rule]
    cases n.testBit j <;> cases n.testBit (j+1) <;> cases n.testBit (j+2) <;> decide

private theorem support {n W : Nat} (fit : n<2^W) : ∀ i,W≤i → n.testBit i=false :=
  fun i hi=>Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) hi))

private theorem sweep {n W : Nat} (fit : n<2^W) (b : Bool) (r : Nat) :
    moment (shift (S b n).testBit) (W+2) r =
      xor (xor (xor (moment n.testBit W r) (moment (shift n.testBit) (W+1) r))
        (moment (shift (shift n.testBit)) (W+2) r))
      (xor (moment (impulse (n.testBit 0)) (W+2) r)
        (moment (shift (add (impulse (b && !n.testBit 0)) (bonds n.testBit))) (W+2) r)) := by
  rw [shift_law]
  simp only [moment_add]
  rw [moment_extend (a:=n.testBit) (show W≤W+2 by omega) (support fit),
    moment_extend (a:=shift n.testBit) (show W+1≤W+2 by omega) (by
      intro i hi
      obtain ⟨j,rfl⟩ : ∃ j : Nat,i=j+1 := ⟨i-1,by omega⟩
      exact support fit j (by omega))]

private theorem bonds_supported {n W : Nat} (fit : n<2^W) : ∀ i,W≤i → bonds n.testBit i=false := by
  intro i hi
  simp [bonds,support fit i hi]

private theorem boundary_zero {n W : Nat} (fit : n<2^W) (b : Bool) :
    moment (add (impulse (b && !n.testBit 0)) (bonds n.testBit)) (W+1) 0 =
      xor (b && !n.testBit 0) (moment (bonds n.testBit) W 0) := by
  rw [moment_add,moment_impulse,moment_extend (by omega : W≤W+1) (bonds_supported fit)]
  simp

theorem island_parity {n W : Nat} (fit : n<2^W) (b : Bool) :
    xorRange (W+1) (S b n).testBit =
      xor (xorRange W (islands n.testBit)) (n.testBit 0 || b) := by
  have exacted := sweep fit b 0
  rw [moment_shift_zero,moment_shift_zero,moment_shift_zero,moment_shift_zero,
    moment_impulse,moment_shift_zero,boundary_zero fit] at exacted
  simp only [moment_zero_read] at exacted
  have rel : xorRange W (islands n.testBit)=xor (xorRange W n.testBit) (xorRange W (bonds n.testBit)) := by
    rw [xorRange_xor]
    apply xorRange_congr
    intro i _
    unfold islands bonds
    cases n.testBit i <;> cases shift n.testBit i <;> decide
  rw [rel,exacted]
  cases xorRange W n.testBit <;> cases xorRange W (bonds n.testBit) <;>
    cases n.testBit 0 <;> cases b <;> decide

def delta (n W r : Nat) : Bool :=
  xor (moment (S false n).testBit (W+1) r)
    (xor (moment n.testBit W r) (moment (bonds n.testBit) W r))

private theorem without_center {n W : Nat} (fit : n<2^W) (r : Nat) :
    moment (shift (add (impulse ((false : Bool) && !n.testBit 0)) (bonds n.testBit))) (W+2) r=
      moment (shift (bonds n.testBit)) (W+1) r := by
  have e : add (impulse ((false : Bool) && !n.testBit 0)) (bonds n.testBit)=bonds n.testBit := by
    funext i
    cases i <;> simp [add,impulse]
  rw [e]
  apply moment_extend (by omega)
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=j+1 := ⟨i-1,by omega⟩
  exact bonds_supported fit j (by omega)

private theorem delta_zero {n W : Nat} (fit : n<2^W) : delta n W 0=n.testBit 0 := by
  have h := sweep fit false 0
  rw [without_center fit, moment_impulse,moment_shift_zero,moment_shift_zero,moment_shift_zero,
    moment_shift_zero,moment_shift_zero] at h
  unfold delta
  rw [h]
  cases n.testBit 0 <;> cases moment n.testBit W 0 <;> cases moment (bonds n.testBit) W 0 <;> decide

private theorem delta_one {n W : Nat} (fit : n<2^W) : delta n W 1=delta n W 0 := by
  have h := sweep fit false 1
  rw [without_center fit,moment_impulse,moment_shift_succ,moment_shift_succ,moment_shift_succ,
    moment_shift_succ,moment_shift_zero,moment_shift_succ] at h
  unfold delta
  have algebra : ∀ a b c d e f : Bool,
      xor a b=xor (xor (xor c (xor c d)) (xor (xor c d) d)) (xor false (xor e f)) →
      xor a (xor c e)=xor b (xor d f) := by decide +kernel
  exact algebra _ _ _ _ _ _ (by simpa only [Nat.zero_add,show ((1:Nat)==0)=false by decide,Bool.and_false] using h)

private theorem delta_succ_succ {n W : Nat} (fit : n<2^W) (r : Nat) :
    delta n W (r+2)=xor (delta n W (r+1)) (moment n.testBit W r) := by
  have h := sweep fit false (r+2)
  rw [without_center fit,moment_impulse,moment_shift_succ,moment_shift_succ,moment_shift_succ,
    moment_shift_succ,moment_shift_succ,moment_shift_succ] at h
  have algebra : ∀ a b c d e f g : Bool,
      xor a b=xor (xor (xor c (xor c d)) (xor (xor c d) (xor d e))) (xor false (xor f g)) →
      xor a (xor c f)=xor (xor b (xor d g)) e := by decide +kernel
  unfold delta
  exact algebra _ _ _ _ _ _ _ (by simpa only [show ((r+2:Nat)==0)=false by exact beq_eq_false_iff_ne.mpr (by omega),Bool.and_false] using h)

theorem zero_wall_lucas_moments {n W : Nat} (fit : n<2^W) (j : Nat) :
    delta n W (j+1)=xor (n.testBit 0) (xorRange j (fun r=>moment n.testBit W r)) := by
  induction j with
  | zero =>
    rw [delta_one fit,delta_zero fit,xorRange]
    cases n.testBit 0 <;> rfl
  | succ k ih =>
    rw [delta_succ_succ fit,ih,xorRange]
    cases n.testBit 0 <;> cases xorRange k (fun r=>moment n.testBit W r) <;>
      cases moment n.testBit W k <;> rfl

end Ruliology.CellularAutomata.Rule30WesternMoments
