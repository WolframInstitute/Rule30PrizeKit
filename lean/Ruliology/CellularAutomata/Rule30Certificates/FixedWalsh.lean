module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Certificate for the twelve-site Rule 30 score

The six-bit transforms are checked on the official Rule 30 update.
An exact butterfly recombination certifies zero coefficients for all
masks of weight below four. The parent module connects this calculation
to arbitrary intervals of the single-seed evolution.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FixedWalsh

open Rule30Prize Rule30Jen

/-- An ordered binary word. The last bit is its furthest-right input. -/
inductive Word : Nat → Type
  | empty : Word 0
  | snoc {n : Nat} (initial : Word n) (last : Bool) : Word (n+1)
  deriving DecidableEq

def sum : {n : Nat} → (Word n → Int) → Int
  | 0, f => f .empty
  | _+1, f => sum (fun w => f (.snoc w false)) + sum (fun w => f (.snoc w true))

theorem sum_zero (n : Nat) : sum (fun _ : Word n => (0:Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sum,ih]

def character : {n : Nat} → Word n → Word n → Int
  | 0, .empty, .empty => 1
  | _+1, .snoc m a, .snoc w b => (if a && b then -1 else 1)*character m w

def coefficient {n : Nat} (f : Word n → Int) (m : Word n) : Int :=
  sum (fun w => character m w * f w)

private theorem add (n : Nat) (f g : Word n → Int) :
    sum (fun w=>f w+g w)=sum f+sum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sum (fun w=>f (.snoc w false)+g (.snoc w false)) +
      sum (fun w=>f (.snoc w true)+g (.snoc w true)) = _
    rw [ih,ih]
    change _ = (_+_)+(_+_)
    omega

private theorem mul (n : Nat) (a : Int) (f : Word n → Int) :
    sum (fun w=>a*f w)=a*sum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change sum (fun w=>a*f (.snoc w false))+sum (fun w=>a*f (.snoc w true))=a*(_+_)
    rw [ih,ih,Int.mul_add]

private theorem coefficient_step (n : Nat) (f : Word (n+1) → Int) (m : Word n) (b : Bool) :
    coefficient f (.snoc m b) =
      coefficient (fun w=>f (.snoc w false)+(if b then -1 else 1)*f (.snoc w true)) m := by
  unfold coefficient
  rw [show (sum fun w : Word (n+1) => character (.snoc m b) w*f w) =
    sum (fun w=>character (.snoc m b) (.snoc w false)*f (.snoc w false))+
    sum (fun w=>character (.snoc m b) (.snoc w true)*f (.snoc w true)) by rfl]
  rw [←add]
  congr 1
  funext w
  cases b <;> simp [character] <;> grind

/-- Polarized integer Walsh Parseval. -/
theorem inner (n : Nat) (f g : Word n → Int) :
    sum (fun m=>coefficient f m * coefficient g m) =
      (2:Int)^n * sum (fun w=>f w*g w) := by
  induction n with
  | zero => simp [sum,coefficient,character]
  | succ n ih =>
    change sum (fun m=>coefficient f (.snoc m false)*coefficient g (.snoc m false)) +
      sum (fun m=>coefficient f (.snoc m true)*coefficient g (.snoc m true)) = _
    simp only [coefficient_step,Bool.false_eq_true,ite_false,ite_true,Int.one_mul,Int.neg_mul]
    rw [ih,ih,←Int.mul_add,←add]
    have combine (w : Word n) :
        (f (.snoc w false)+f (.snoc w true))*(g (.snoc w false)+g (.snoc w true)) +
        (f (.snoc w false) + -(f (.snoc w true)))*(g (.snoc w false) + -(g (.snoc w true))) =
        2*(f (.snoc w false)*g (.snoc w false)+f (.snoc w true)*g (.snoc w true)) := by grind
    simp only [combine]
    rw [mul,add,Int.pow_succ]
    change _ = _*(_+_)
    grind

private theorem pointSum {n : Nat} (v : Word n) (a : Int) :
    sum (fun w => if w=v then a else 0) = a := by
  induction v with
  | empty => simp [sum]
  | snoc v b ih =>
    cases b <;> simp [sum,ih,sum_zero]

private theorem against_point (n : Nat) (w : Word n) (f : Word n → Int) :
    sum (fun z => f z*(if z=w then 1 else 0))=f w := by
  have term (z : Word n) : f z*(if z=w then 1 else 0)=(if z=w then f w else 0) := by
    by_cases h : z=w <;> simp [h]
  simp only [term,pointSum]

/-- The unnormalized inverse transform reconstructs each observable at each word. -/
theorem inversion (n : Nat) (f : Word n → Int) (w : Word n) :
    sum (fun m=>coefficient f m*character m w)=(2:Int)^n*f w := by
  have h := inner n f (fun z=>if z=w then 1 else 0)
  have single (m : Word n) : coefficient (fun z=>if z=w then 1 else 0) m=character m w :=
    against_point n w (character m)
  simpa only [single,against_point] using h

def updateRay (x : Nat → Bool) (i : Nat) : Bool := x i ^^ (x (i+1) || x (i+2))

def readBit : {n : Nat} → Word n → Nat → Bool
  | 0, .empty, _ => false
  | n+1, .snoc w b, i => if i=n then b else readBit w i

def window (x : Nat → Bool) : (n : Nat) → Word n
  | 0 => .empty
  | n+1 => .snoc (window x n) (x n)

def order : {n : Nat} → Word n → Nat
  | 0, .empty => 0
  | _+1, .snoc m b => order m + b.toNat

def sample (t j i : Nat) : Bool := cell t (-(j:Int)+(i:Int))

def timeSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => timeSum f n + f n

def spin (b : Bool) : Int := if b then -1 else 1


set_option maxHeartbeats 0
set_option maxRecDepth 65536

private inductive Table : Nat → Type where
  | leaf : Int → Table 0
  | branch {n : Nat} : Table n → Table n → Table (n+1)
  deriving DecidableEq

private def lookup : {n : Nat} → Table n → Word n → Int
  | 0, .leaf v, .empty => v
  | _+1, .branch lo hi, .snoc w b => if b then lookup hi w else lookup lo w

private def tabulate : (n : Nat) → (Word n → Int) → Table n
  | 0, f => .leaf (f .empty)
  | n+1, f => .branch (tabulate n (fun w => f (.snoc w false)))
                       (tabulate n (fun w => f (.snoc w true)))

private theorem lookup_tabulate {n : Nat} (f : Word n → Int) (w : Word n) :
    lookup (tabulate n f) w = f w := by
  induction w with
  | empty => rfl
  | snoc w b ih => cases b <;> exact ih _

private def zipper (op : Int → Int → Int) : {n : Nat} → Table n → Table n → Table n
  | 0, .leaf a, .leaf b => .leaf (op a b)
  | _+1, .branch a b, .branch c d => .branch (zipper op a c) (zipper op b d)

private def transform : {n : Nat} → Table n → Table n
  | 0, .leaf a => .leaf a
  | _+1, .branch a b =>
    let u := transform a
    let v := transform b
    .branch (zipper (·+·) u v) (zipper (·-·) u v)

private theorem lookup_zipper {n : Nat} (op : Int → Int → Int)
    (a b : Table n) (w : Word n) :
    lookup (zipper op a b) w = op (lookup a w) (lookup b w) := by
  induction w with
  | empty => cases a; cases b; rfl
  | snoc w bit ih => cases a; cases b; cases bit <;> exact ih _ _

private theorem sum_neg {n : Nat} (f : Word n → Int) :
    sum (fun w => -(f w)) = - sum f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih]; omega

private theorem split_coeff {n : Nat} (f : Word (n+1) → Int) (m : Word n) (b : Bool) :
    coefficient f (.snoc m b) = if b then
      coefficient (fun w => f (.snoc w false)) m - coefficient (fun w => f (.snoc w true)) m
    else coefficient (fun w => f (.snoc w false)) m + coefficient (fun w => f (.snoc w true)) m := by
  cases b <;> simp only [coefficient,sum,character,Bool.and_false,
    Bool.and_true,Bool.false_eq_true,ite_false,ite_true,Int.one_mul,Int.neg_mul,sum_neg] <;> omega

private theorem lookup_transform {n : Nat} (a : Table n) (m : Word n) :
    lookup (transform a) m = coefficient (lookup a) m := by
  induction m with
  | empty => cases a; simp [lookup,transform,coefficient,sum,character]
  | snoc m b ih =>
    cases a; rename_i lo hi
    rw [split_coeff]
    cases b <;> simp only [transform,lookup,ite_true,ite_false,Bool.false_eq_true,lookup_zipper,ih]

private def low : {n : Nat} → Nat → Table n → Bool
  | _, 0, _ => true
  | 0, _+1, .leaf x => x == 0
  | _+1, r+1, .branch a b => low (r+1) a && low r b

private theorem low_spec {n r : Nat} (a : Table n) (test : low r a = true)
    (m : Word n) (small : order m < r) : lookup a m = 0 := by
  induction m generalizing r with
  | empty => cases a; cases r with
             | zero => omega
             | succ r => exact eq_of_beq test
  | snoc m b ih =>
    cases a; rename_i lo hi
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp test
      cases b
      · exact ih lo h₀ (by simpa [order] using small)
      · exact ih hi h₁ (by simp [order] at small; omega)

/-- Integer values of the eight-spin potential at an even word. Bit zero
changes the sign; sites one through seven select the displayed row. -/
def evenPotential (x : Nat → Bool) : Int :=
(if x 7 then (if x 6 then
    (if x 5 then (if x 4 then (if x 3 then (if x 2 then (if x 1 then -72 else 12) else (if x 1 then 12 else -4)) else (if x 2 then (if x 1 then 34 else 74) else (if x 1 then 6 else 34))) else (if x 3 then (if x 2 then (if x 1 then -26 else 42) else (if x 1 then 30 else -42)) else (if x 2 then (if x 1 then -52 else -4) else (if x 1 then 28 else -24)))) else (if x 4 then (if x 3 then (if x 2 then (if x 1 then 46 else -14) else (if x 1 then -42 else 6)) else (if x 2 then (if x 1 then -60 else 12) else (if x 1 then 20 else -64))) else (if x 3 then (if x 2 then (if x 1 then 12 else -16) else (if x 1 then 24 else 16)) else (if x 2 then (if x 1 then 30 else -34) else (if x 1 then 10 else 38))))) else
    (if x 5 then (if x 4 then (if x 3 then (if x 2 then (if x 1 then -16 else 20) else (if x 1 then 28 else 12)) else (if x 2 then (if x 1 then 10 else -14) else (if x 1 then -58 else -14))) else (if x 3 then (if x 2 then (if x 1 then 46 else -46) else (if x 1 then -66 else 22)) else (if x 2 then (if x 1 then 28 else -20) else (if x 1 then 4 else 48)))) else (if x 4 then (if x 3 then (if x 2 then (if x 1 then -10 else 42) else (if x 1 then 22 else -26)) else (if x 2 then (if x 1 then 36 else -20) else (if x 1 then -20 else 40))) else (if x 3 then (if x 2 then (if x 1 then -4 else 16) else (if x 1 then 32 else -24)) else (if x 2 then (if x 1 then 14 else -34) else (if x 1 then -14 else -2)))))) else (if x 6 then
    (if x 5 then (if x 4 then (if x 3 then (if x 2 then (if x 1 then 30 else -38) else (if x 1 then 26 else 26)) else (if x 2 then (if x 1 then 8 else -8) else (if x 1 then -12 else -64))) else (if x 3 then (if x 2 then (if x 1 then -4 else 40) else (if x 1 then -4 else -28)) else (if x 2 then (if x 1 then 2 else -38) else (if x 1 then -6 else 54)))) else (if x 4 then (if x 3 then (if x 2 then (if x 1 then 8 else 20) else (if x 1 then 0 else -16)) else (if x 2 then (if x 1 then 14 else -2) else (if x 1 then 14 else 26))) else (if x 3 then (if x 2 then (if x 1 then -34 else 42) else (if x 1 then 10 else -30)) else (if x 2 then (if x 1 then -16 else 24) else (if x 1 then -4 else -8))))) else
    (if x 5 then (if x 4 then (if x 3 then (if x 2 then (if x 1 then 2 else -18) else (if x 1 then 14 else -2)) else (if x 2 then (if x 1 then 28 else -20) else (if x 1 then -8 else 4))) else (if x 3 then (if x 2 then (if x 1 then -8 else 4) else (if x 1 then 24 else 16)) else (if x 2 then (if x 1 then 22 else 14) else (if x 1 then -18 else -6)))) else (if x 4 then (if x 3 then (if x 2 then (if x 1 then -44 else -16) else (if x 1 then 12 else 12)) else (if x 2 then (if x 1 then -14 else 2) else (if x 1 then 18 else 30))) else (if x 3 then (if x 2 then (if x 1 then 10 else 6) else (if x 1 then -26 else -2)) else (if x 2 then (if x 1 then 12 else 4) else (if x 1 then -24 else 4)))))))

def potential (x : Nat → Bool) : Int :=
  if x 0 then -evenPotential x else evenPotential x

/-- With x at site -2, the twelve inputs occupy the fixed interval [-2,9]. -/
def observable (x : Nat → Bool) : Int :=
  potential (updateRay (updateRay x)) - potential (fun i => x (i+2)) + spin (x 2)

theorem fixed_window (x : Nat → Bool) :
    observable (readBit (window x 12)) = observable x := rfl


private def stage (n : Nat) (f : Word n → Int) := transform (tabulate n f)

private def join {n : Nat} (u v : Table n) : Table (n+1) :=
  .branch (zipper (·+·) u v) (zipper (·-·) u v)

private theorem stage_succ (n : Nat) (f : Word (n+1) → Int) :
    stage (n+1) f = join (stage n (fun w => f (.snoc w false)))
                         (stage n (fun w => f (.snoc w true))) := rfl

/-- Sixteen-bit lanes hold each signed butterfly entry after addition of 32768. -/
private def unpack : (n : Nat) → Nat → Table n
  | 0, z => .leaf ((z % 65536 : Nat) - (32768 : Int))
  | n+1, z => .branch (unpack n z) (unpack n (z >>> (16 * 2^n)))

private def physical (w : Word 12) := observable (readBit w)

/--
Unpack the word once. Each valid updated bit is a tree of three calls
to the official Rule 30 rule. This evaluator is used only for the finite
certificate. The lemma below proves equality to the stated observable.
-/
private def quick : Word 12 → Int
  | (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc (.snoc .empty a) b) c) d) e) f) g) h) i) j) k) l) =>
    potential (fun n => match n with
      | 0 => (rule (rule a b c) (rule b c d) (rule c d e)) | 1 => (rule (rule b c d) (rule c d e) (rule d e f)) | 2 => (rule (rule c d e) (rule d e f) (rule e f g)) | 3 => (rule (rule d e f) (rule e f g) (rule f g h)) | 4 => (rule (rule e f g) (rule f g h) (rule g h i)) | 5 => (rule (rule f g h) (rule g h i) (rule h i j)) | 6 => (rule (rule g h i) (rule h i j) (rule i j k)) | 7 => (rule (rule h i j) (rule i j k) (rule j k l)) | _ => false) -
    potential (fun n => match n with | 0 => c | 1 => d | 2 => e | 3 => f | 4 => g | 5 => h | 6 => i | 7 => j | _ => false) + spin c

private theorem physical_quick : physical = quick := by
  funext w
  cases w with | snoc w l =>
  cases w with | snoc w k =>
  cases w with | snoc w j =>
  cases w with | snoc w i =>
  cases w with | snoc w h =>
  cases w with | snoc w g =>
  cases w with | snoc w f =>
  cases w with | snoc w e =>
  cases w with | snoc w d =>
  cases w with | snoc w c =>
  cases w with | snoc w b =>
  cases w with | snoc w a =>
  cases w
  rfl


private def row0 : Table 6 := unpack 6 0x8070800080407fc07f0080007f10800080b080007f407fc0822080007fb080007f7080007ee080007fa080008110800080b080007ea07fc07f4080007fb080008110800080007e008040800080708000801080007f808280812080007fd080007fd0800080607ec080608000803080008010800080e080c07f8080007fd08000
private theorem chk0 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc false).snoc false).snoc false).snoc false)) = row0 := by decide +kernel

private def row1 : Table 6 := unpack 6 0x8060800082107f407fe080007e50800081e08000805080c07ea080008050800081a08000815080007fe0800080508000806080007fd07dc07fa0800080508000820080007e1081008020800080f08000810080007f907b8083608000803080007f80800080907e4080a080007eb0800080808000801080408020800080308000
private theorem chk1 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc false).snoc false).snoc false).snoc false)) = row1 := by decide +kernel

private def row2 : Table 6 := unpack 6 0x7e7080007de07ec080008000819080007eb08000808083407e2080007ed08000813080007f8080007f6080007fd080007e708000826080c07fc080007ed080007fb0800081e080008040800081d080007ef080007cc0808081e080007fd080007eb080007fc07fc080a08000815080007fb080007f207ec0804080007fd08000
private theorem chk2 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc false).snoc false).snoc false).snoc false)) = row2 := by decide +kernel

private def row3 : Table 6 := unpack 6 0x8000800081607e407ef080007f7080007f4080007d208140813080007ef08000824080007de08000807080007f3080008000800080207fc07eb080007ef080007f00800081807e008050800082f080007e40800083807f807e908000803080007f8080007cc0824080d0800082708000808080007f0080407ed0800080308000
private theorem chk3 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc false).snoc false).snoc false).snoc false)) = row3 := by decide +kernel

private def row4 : Table 6 := unpack 6 0x7ff080007f507dc07e1080008050800080f080007f907fc07ef0800080308000817080007ef0800081f080007f9080008030800080b07fc07ed0800080308000809080007ff08500803080007fb0800080d08000803081807fd080007fd080007fd0800080507dc07f90800080b0800080108000805080c0807080007fd08000
private theorem chk4 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc true).snoc false).snoc false).snoc false)) = row4 := by decide +kernel

private def row5 : Table 6 := unpack 6 0x806080007da07e407fb08000811080008120800080207dc082f08000805080007fa08000812080008030800080508000806080007fa07ec07f708000805080008200800082808000805080007e30800081c080007fc080807f108000803080008180800080c08040805080007eb080008080800080407e408050800080308000
private theorem chk5 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc true).snoc false).snoc false).snoc false)) = row5 := by decide +kernel

private def row6 : Table 6 := unpack 6 0x7e7080007de07ac080008000819080007eb0800080807b407e2080007ed08000813080007f8080007f6080007fd080007e70800082607fc07fc080007ed080007fb0800081e07f008040800081d080007ef080007cc07f8081e080007fd080007eb080007fc07ec080a08000815080007fb080007f207fc0804080007fd08000
private theorem chk6 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc true).snoc false).snoc false).snoc false)) = row6 := by decide +kernel

private def row7 : Table 6 := unpack 6 0x824080007e208340817080007e7080008180800082e084407f308000817080007f00800080a0800082f0800081b08000814080007f6083c081308000817080008240800080e07f007f7080007df08000830080007f6080807db08000803080007f408000812084407df080007ef08000804080007f6081407ff0800080308000
private theorem chk7 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc true).snoc false).snoc false).snoc false)) = row7 := by decide +kernel

private def row8 : Table 6 := unpack 6 0x7ff0800081c07bc07f408000805080008030800080407fc08020800080f080008270800081608000812080007e50800081b080007ea081c08180800080f080007fd080007f6080807de0800080f0800080d080008260800081008000805080008110800080c08240804080007eb080008050800080c080c08020800080508000
private theorem chk8 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc false).snoc true).snoc false).snoc false)) = row8 := by decide +kernel

private def row9 : Table 6 := unpack 6 0x802080007f907940806080007f1080008020800080507ec0802080007f9080007ee0800080d080007e60800081108000802080007ed07fc0812080007f9080008080800081107f8081a08000807080007f80800080908100806080007fb080007f80800080907fc07f208000803080007f80800081107e40802080007fb08000
private theorem chk9 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc false).snoc true).snoc false).snoc false)) = row9 := by decide +kernel

private def row10 : Table 6 := unpack 6 0x7e7080007de082c080008000819080007eb0800080807d407e2080007ed08000813080007f8080007f6080007fd080007e70800082607cc07fc080007ed080007fb0800081e077808040800081d080007ef080007cc0800081e080007fd080007eb080007fc0804080a08000815080007fb080007f207fc0804080007fd08000
private theorem chk10 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc false).snoc true).snoc false).snoc false)) = row10 := by decide +kernel

private def row11 : Table 6 := unpack 6 0x824080007e207c40817080007e7080008180800082e083407f308000817080007f00800080a0800082f0800081b08000814080007f6083c081308000817080008240800080e07f807f7080007df08000830080007f6081007db08000803080007f40800081207ec07df080007ef08000804080007f6081407ff0800080308000
private theorem chk11 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc false).snoc true).snoc false).snoc false)) = row11 := by decide +kernel

private def row12 : Table 6 := unpack 6 0x7ff080007f507dc07e1080008050800080f080007f907fc07ef0800080308000817080007ef0800081f080007f9080008030800080b07fc07ed0800080308000809080007ff07c80803080007fb0800080d0800080307d007fd080007fd080007fd08000805082407f90800080b080008010800080507dc0807080007fd08000
private theorem chk12 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc true).snoc true).snoc false).snoc false)) = row12 := by decide +kernel

private def row13 : Table 6 := unpack 6 0x806080007da088407fb08000811080008120800080207dc082f08000805080007fa08000812080008030800080508000806080007fa082c07f708000805080008200800082808180805080007e30800081c080007fc082007f108000803080008180800080c080c0805080007eb0800080808000804083408050800080308000
private theorem chk13 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc true).snoc true).snoc false).snoc false)) = row13 := by decide +kernel

private def row14 : Table 6 := unpack 6 0x81b080007f607ec08100800080d08000817080007d807d4080208000819080007e7080008280800080e080007d90800081b08000806081c080c08000819080007eb080007da087807f0080007dd0800082f0800080807f008120800080d0800081b080007e0080407ee080007ed08000803080007fe081c07d80800080d08000
private theorem chk14 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc true).snoc true).snoc false).snoc false)) = row14 := by decide +kernel

private def row15 : Table 6 := unpack 6 0x7d8080007f207d407f7080007f3080007e4080007f6084407db080007eb0800080408000832080007ff0800080f080007e8080007fe079c07f3080007eb080007ec080007fa0838080b0800080f080007d808000812080007ff080007f3080007fc080007f607bc081308000807080007e40800081207d4081b080007f308000
private theorem chk15 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc true).snoc true).snoc false).snoc false)) = row15 := by decide +kernel

private def row16 : Table 6 := unpack 6 0x7eb0800082c07fc081a08000823080007ef0800081407fc080808000809080008330800080a08000808080007fb0800081f080007ee07fc07f6080008090800081f080007e407e007fa080007f30800080708000844082807d4080007fd08000803080007ee07ec07e80800080f08000807080007e6080c0806080007fd08000
private theorem chk16 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc false).snoc false).snoc true).snoc false)) = row16 := by decide +kernel

private def row17 : Table 6 := unpack 6 0x7fc080007c107f407f6080008070800081408000821080c07e2080007f30800081808000815080007f6080007ff080007fc0800082107dc07f2080007f30800081008000801081007fa0800080b08000818080007e507b8081e08000803080007f00800081907e4080a0800081708000810080007ed080407fa0800080308000
private theorem chk17 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc false).snoc false).snoc true).snoc false)) = row17 := by decide +kernel

private def row18 : Table 6 := unpack 6 0x7ff080007fa07ec0802080007eb080007fb08000804083407f0080007fb080007fb080008180800080408000807080007ff080007f6080c080e080007fb08000805080008120800081608000801080007f108000808080807f4080007fd080008050800081407fc0810080007f9080007f50800081a07ec07fe080007fd08000
private theorem chk18 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc false).snoc false).snoc true).snoc false)) = row18 := by decide +kernel

private def row19 : Table 6 := unpack 6 0x806080007da07e407fb0800081108000812080008020814082f08000805080007fa08000812080008030800080508000806080007fa07fc07f708000805080008200800082807e00805080007e30800081c080007fc07f807f108000803080008180800080c08240805080007eb0800080808000804080408050800080308000
private theorem chk19 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc false).snoc false).snoc true).snoc false)) = row19 := by decide +kernel

private def row20 : Table 6 := unpack 6 0x7ff080007f507dc07e1080008050800080f080007f907fc07ef0800080308000817080007ef0800081f080007f9080008030800080b07fc07ed0800080308000809080007ff08500803080007fb0800080d08000803081807fd080007fd080007fd0800080507dc07f90800080b0800080108000805080c0807080007fd08000
private theorem chk20 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc true).snoc false).snoc true).snoc false)) = row20 := by decide +kernel

private def row21 : Table 6 := unpack 6 0x806080007da07e407fb08000811080008120800080207dc082f08000805080007fa08000812080008030800080508000806080007fa07ec07f708000805080008200800082808000805080007e30800081c080007fc080807f108000803080008180800080c08040805080007eb080008080800080407e408050800080308000
private theorem chk21 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc true).snoc false).snoc true).snoc false)) = row21 := by decide +kernel

private def row22 : Table 6 := unpack 6 0x81b080007f607ac08100800080d08000817080007d807b4080208000819080007e7080008280800080e080007d90800081b0800080607fc080c08000819080007eb080007da07f007f0080007dd0800082f0800080807f808120800080d0800081b080007e007ec07ee080007ed08000803080007fe07fc07d80800080d08000
private theorem chk22 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc true).snoc false).snoc true).snoc false)) = row22 := by decide +kernel

private def row23 : Table 6 := unpack 6 0x7d8080007f2083407f7080007f3080007e4080007f6084407db080007eb0800080408000832080007ff0800080f080007e8080007fe083c07f3080007eb080007ec080007fa07f0080b0800080f080007d808000812080807ff080007f3080007fc080007f60844081308000807080007e4080008120814081b080007f308000
private theorem chk23 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc true).snoc false).snoc true).snoc false)) = row23 := by decide +kernel

private def row24 : Table 6 := unpack 6 0x7ff0800081c07bc07f408000805080008030800080407fc08020800080f080008270800081608000812080007e50800081b080007ea081c08180800080f080007fd080007f6080807de0800080f0800080d080008260800081008000805080008110800080c08240804080007eb080008050800080c080c08020800080508000
private theorem chk24 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc false).snoc true).snoc true).snoc false)) = row24 := by decide +kernel

private def row25 : Table 6 := unpack 6 0x802080007f907940806080007f1080008020800080507ec0802080007f9080007ee0800080d080007e60800081108000802080007ed07fc0812080007f9080008080800081107f8081a08000807080007f80800080908100806080007fb080007f80800080907fc07f208000803080007f80800081107e40802080007fb08000
private theorem chk25 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc false).snoc true).snoc true).snoc false)) = row25 := by decide +kernel

private def row26 : Table 6 := unpack 6 0x7e7080007de082c080008000819080007eb0800080807d407e2080007ed08000813080007f8080007f6080007fd080007e70800082607cc07fc080007ed080007fb0800081e077808040800081d080007ef080007cc0800081e080007fd080007eb080007fc0804080a08000815080007fb080007f207fc0804080007fd08000
private theorem chk26 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc false).snoc true).snoc true).snoc false)) = row26 := by decide +kernel

private def row27 : Table 6 := unpack 6 0x824080007e207c40817080007e7080008180800082e083407f308000817080007f00800080a0800082f0800081b08000814080007f6083c081308000817080008240800080e07f807f7080007df08000830080007f6081007db08000803080007f40800081207ec07df080007ef08000804080007f6081407ff0800080308000
private theorem chk27 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc false).snoc true).snoc true).snoc false)) = row27 := by decide +kernel

private def row28 : Table 6 := unpack 6 0x813080007fd07dc080f080007fb080007fb080007f907fc07f1080007fd080007fb0800080b080007f1080007f708000807080007df07fc07fb080007fd08000823080007b307c80815080007e70800080f0800080707d0080b080007fd080008070800082d08240807080007e7080007fb080007f507dc0801080007fd08000
private theorem chk28 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc true).snoc true).snoc true).snoc false)) = row28 := by decide +kernel

private def row29 : Table 6 := unpack 6 0x80008000816088407ef080007f7080007f4080007d207dc0813080007ef08000824080007de08000807080007f30800080008000802082c07eb080007ef080007f008000818081808050800082f080007e408000838082007e908000803080007f8080007cc080c080d0800082708000808080007f0083407ed0800080308000
private theorem chk29 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc true).snoc true).snoc true).snoc false)) = row29 := by decide +kernel

private def row30 : Table 6 := unpack 6 0x7f70800082e07ec0802080007e7080007fb080007f807d407d0080007ff08000813080007ec080007fc0800081b080007f708000802081c07fe080007ff08000811080007ee0878080608000811080007ed080007ec07f0081c080007fd080007f1080007e00804080808000801080007f908000806081c0806080007fd08000
private theorem chk30 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc true).snoc true).snoc true).snoc false)) = row30 := by decide +kernel

private def row31 : Table 6 := unpack 6 0x80e080007fe07d407fb0800080d08000802080007fe0844080f080008010800080a0800080e080007e3080007f1080007fe080007fe079c081708000801080007fc080007ea083807fb0800081308000800080007e6080007f708000803080007fc080007f607bc080b0800080b080008040800080607d408030800080308000
private theorem chk31 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc true).snoc true).snoc true).snoc false)) = row31 := by decide +kernel

private def row32 : Table 6 := unpack 6 0x81f080007f807fc07fe080007ef0800080b0800080807fc07f4080007fd080007ff080007de080007ec080007e7080007f30800083a07fc07e2080007fd080007f7080007fc07e00802080007f30800080f080007cc082807fc0800080d080008130800081e07ec0800080007ff0800080708000806080c081e0800080d08000
private theorem chk32 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc false).snoc false).snoc false).snoc true)) = row32 := by decide +kernel

private def row33 : Table 6 := unpack 6 0x8100800082507f4080a0800082b080007e0080007ed080c07f6080007ff080007f4080007f90800081a0800080308000810080007fd07dc0806080007ff080007e008000809081007ea080007fb080007f80800081d07b80806080007f308000828080007b107e407fa08000817080007f8080007f5080407d2080007f308000
private theorem chk33 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc false).snoc false).snoc false).snoc true)) = row33 := by decide +kernel

private def row34 : Table 6 := unpack 6 0x7ff080007fa07ec0802080007eb080007fb08000804083407f0080007fb080007fb080008180800080408000807080007ff080007f6080c080e080007fb08000805080008120800081608000801080007f108000808080807f4080007fd080008050800081407fc0810080007f9080007f50800081a07ec07fe080007fd08000
private theorem chk34 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc false).snoc false).snoc false).snoc true)) = row34 := by decide +kernel

private def row35 : Table 6 := unpack 6 0x806080007da07e407fb0800081108000812080008020814082f08000805080007fa08000812080008030800080508000806080007fa07fc07f708000805080008200800082807e00805080007e30800081c080007fc07f807f108000803080008180800080c08240805080007eb0800080808000804080408050800080308000
private theorem chk35 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc false).snoc false).snoc false).snoc true)) = row35 := by decide +kernel

private def row36 : Table 6 := unpack 6 0x7ff080007f507dc07e1080008050800080f080007f907fc07ef0800080308000817080007ef0800081f080007f9080008030800080b07fc07ed0800080308000809080007ff08500803080007fb0800080d08000803081807fd080007fd080007fd0800080507dc07f90800080b0800080108000805080c0807080007fd08000
private theorem chk36 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc true).snoc false).snoc false).snoc true)) = row36 := by decide +kernel

private def row37 : Table 6 := unpack 6 0x806080007da07e407fb08000811080008120800080207dc082f08000805080007fa08000812080008030800080508000806080007fa07ec07f708000805080008200800082808000805080007e30800081c080007fc080807f108000803080008180800080c08040805080007eb080008080800080407e408050800080308000
private theorem chk37 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc true).snoc false).snoc false).snoc true)) = row37 := by decide +kernel

private def row38 : Table 6 := unpack 6 0x7e7080007de07ac080008000819080007eb0800080807b407e2080007ed08000813080007f8080007f6080007fd080007e70800082607fc07fc080007ed080007fb0800081e07f008040800081d080007ef080007cc07f8081e080007fd080007eb080007fc07ec080a08000815080007fb080007f207fc0804080007fd08000
private theorem chk38 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc true).snoc false).snoc false).snoc true)) = row38 := by decide +kernel

private def row39 : Table 6 := unpack 6 0x824080007e208340817080007e7080008180800082e084407f308000817080007f00800080a0800082f0800081b08000814080007f6083c081308000817080008240800080e07f007f7080007df08000830080007f6080807db08000803080007f408000812084407df080007ef08000804080007f6081407ff0800080308000
private theorem chk39 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc true).snoc false).snoc false).snoc true)) = row39 := by decide +kernel

private def row40 : Table 6 := unpack 6 0x7ff0800081c07bc07f408000805080008030800080407fc08020800080f080008270800081608000812080007e50800081b080007ea081c08180800080f080007fd080007f6080807de0800080f0800080d080008260800081008000805080008110800080c08240804080007eb080008050800080c080c08020800080508000
private theorem chk40 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc false).snoc true).snoc false).snoc true)) = row40 := by decide +kernel

private def row41 : Table 6 := unpack 6 0x802080007f907940806080007f1080008020800080507ec0802080007f9080007ee0800080d080007e60800081108000802080007ed07fc0812080007f9080008080800081107f8081a08000807080007f80800080908100806080007fb080007f80800080907fc07f208000803080007f80800081107e40802080007fb08000
private theorem chk41 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc false).snoc true).snoc false).snoc true)) = row41 := by decide +kernel

private def row42 : Table 6 := unpack 6 0x7e7080007de082c080008000819080007eb0800080807d407e2080007ed08000813080007f8080007f6080007fd080007e70800082607cc07fc080007ed080007fb0800081e077808040800081d080007ef080007cc0800081e080007fd080007eb080007fc0804080a08000815080007fb080007f207fc0804080007fd08000
private theorem chk42 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc false).snoc true).snoc false).snoc true)) = row42 := by decide +kernel

private def row43 : Table 6 := unpack 6 0x824080007e207c40817080007e7080008180800082e083407f308000817080007f00800080a0800082f0800081b08000814080007f6083c081308000817080008240800080e07f807f7080007df08000830080007f6081007db08000803080007f40800081207ec07df080007ef08000804080007f6081407ff0800080308000
private theorem chk43 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc false).snoc true).snoc false).snoc true)) = row43 := by decide +kernel

private def row44 : Table 6 := unpack 6 0x813080007fd07dc080f080007fb080007fb080007f907fc07f1080007fd080007fb0800080b080007f1080007f708000807080007df07fc07fb080007fd08000823080007b307c80815080007e70800080f0800080707d0080b080007fd080008070800082d08240807080007e7080007fb080007f507dc0801080007fd08000
private theorem chk44 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc true).snoc true).snoc false).snoc true)) = row44 := by decide +kernel

private def row45 : Table 6 := unpack 6 0x80008000816088407ef080007f7080007f4080007d207dc0813080007ef08000824080007de08000807080007f30800080008000802082c07eb080007ef080007f008000818081808050800082f080007e408000838082007e908000803080007f8080007cc080c080d0800082708000808080007f0083407ed0800080308000
private theorem chk45 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc true).snoc true).snoc false).snoc true)) = row45 := by decide +kernel

private def row46 : Table 6 := unpack 6 0x7f70800082e07ec0802080007e7080007fb080007f807d407d0080007ff08000813080007ec080007fc0800081b080007f708000802081c07fe080007ff08000811080007ee0878080608000811080007ed080007ec07f0081c080007fd080007f1080007e00804080808000801080007f908000806081c0806080007fd08000
private theorem chk46 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc true).snoc true).snoc false).snoc true)) = row46 := by decide +kernel

private def row47 : Table 6 := unpack 6 0x80e080007fe07d407fb0800080d08000802080007fe0844080f080008010800080a0800080e080007e3080007f1080007fe080007fe079c081708000801080007fc080007ea083807fb0800081308000800080007e6080007f708000803080007fc080007f607bc080b0800080b080008040800080607d408030800080308000
private theorem chk47 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc true).snoc true).snoc false).snoc true)) = row47 := by decide +kernel

private def row48 : Table 6 := unpack 6 0x7eb0800082c07fc081a08000823080007ef0800081407fc080808000809080008330800080a08000808080007fb0800081f080007ee07fc07f6080008090800081f080007e407e007fa080007f30800080708000844082807d4080007fd08000803080007ee07ec07e80800080f08000807080007e6080c0806080007fd08000
private theorem chk48 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc false).snoc false).snoc true).snoc true)) = row48 := by decide +kernel

private def row49 : Table 6 := unpack 6 0x7fc080007c107f407f6080008070800081408000821080c07e2080007f30800081808000815080007f6080007ff080007fc0800082107dc07f2080007f30800081008000801081007fa0800080b08000818080007e507b8081e08000803080007f00800081907e4080a0800081708000810080007ed080407fa0800080308000
private theorem chk49 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc false).snoc false).snoc true).snoc true)) = row49 := by decide +kernel

private def row50 : Table 6 := unpack 6 0x7ff080007fa07ec0802080007eb080007fb08000804083407f0080007fb080007fb080008180800080408000807080007ff080007f6080c080e080007fb08000805080008120800081608000801080007f108000808080807f4080007fd080008050800081407fc0810080007f9080007f50800081a07ec07fe080007fd08000
private theorem chk50 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc false).snoc false).snoc true).snoc true)) = row50 := by decide +kernel

private def row51 : Table 6 := unpack 6 0x806080007da07e407fb0800081108000812080008020814082f08000805080007fa08000812080008030800080508000806080007fa07fc07f708000805080008200800082807e00805080007e30800081c080007fc07f807f108000803080008180800080c08240805080007eb0800080808000804080408050800080308000
private theorem chk51 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc false).snoc false).snoc true).snoc true)) = row51 := by decide +kernel

private def row52 : Table 6 := unpack 6 0x7ff080007f507dc07e1080008050800080f080007f907fc07ef0800080308000817080007ef0800081f080007f9080008030800080b07fc07ed0800080308000809080007ff08500803080007fb0800080d08000803081807fd080007fd080007fd0800080507dc07f90800080b0800080108000805080c0807080007fd08000
private theorem chk52 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc true).snoc false).snoc true).snoc true)) = row52 := by decide +kernel

private def row53 : Table 6 := unpack 6 0x806080007da07e407fb08000811080008120800080207dc082f08000805080007fa08000812080008030800080508000806080007fa07ec07f708000805080008200800082808000805080007e30800081c080007fc080807f108000803080008180800080c08040805080007eb080008080800080407e408050800080308000
private theorem chk53 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc true).snoc false).snoc true).snoc true)) = row53 := by decide +kernel

private def row54 : Table 6 := unpack 6 0x81b080007f607ac08100800080d08000817080007d807b4080208000819080007e7080008280800080e080007d90800081b0800080607fc080c08000819080007eb080007da07f007f0080007dd0800082f0800080807f808120800080d0800081b080007e007ec07ee080007ed08000803080007fe07fc07d80800080d08000
private theorem chk54 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc true).snoc false).snoc true).snoc true)) = row54 := by decide +kernel

private def row55 : Table 6 := unpack 6 0x7d8080007f2083407f7080007f3080007e4080007f6084407db080007eb0800080408000832080007ff0800080f080007e8080007fe083c07f3080007eb080007ec080007fa07f0080b0800080f080007d808000812080807ff080007f3080007fc080007f60844081308000807080007e4080008120814081b080007f308000
private theorem chk55 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc true).snoc false).snoc true).snoc true)) = row55 := by decide +kernel

private def row56 : Table 6 := unpack 6 0x7ff0800081c07bc07f408000805080008030800080407fc08020800080f080008270800081608000812080007e50800081b080007ea081c08180800080f080007fd080007f6080807de0800080f0800080d080008260800081008000805080008110800080c08240804080007eb080008050800080c080c08020800080508000
private theorem chk56 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc false).snoc true).snoc true).snoc true)) = row56 := by decide +kernel

private def row57 : Table 6 := unpack 6 0x802080007f907940806080007f1080008020800080507ec0802080007f9080007ee0800080d080007e60800081108000802080007ed07fc0812080007f9080008080800081107f8081a08000807080007f80800080908100806080007fb080007f80800080907fc07f208000803080007f80800081107e40802080007fb08000
private theorem chk57 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc false).snoc true).snoc true).snoc true)) = row57 := by decide +kernel

private def row58 : Table 6 := unpack 6 0x7e7080007de082c080008000819080007eb0800080807d407e2080007ed08000813080007f8080007f6080007fd080007e70800082607cc07fc080007ed080007fb0800081e077808040800081d080007ef080007cc0800081e080007fd080007eb080007fc0804080a08000815080007fb080007f207fc0804080007fd08000
private theorem chk58 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc false).snoc true).snoc true).snoc true)) = row58 := by decide +kernel

private def row59 : Table 6 := unpack 6 0x824080007e207c40817080007e7080008180800082e083407f308000817080007f00800080a0800082f0800081b08000814080007f6083c081308000817080008240800080e07f807f7080007df08000830080007f6081007db08000803080007f40800081207ec07df080007ef08000804080007f6081407ff0800080308000
private theorem chk59 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc false).snoc true).snoc true).snoc true)) = row59 := by decide +kernel

private def row60 : Table 6 := unpack 6 0x813080007fd07dc080f080007fb080007fb080007f907fc07f1080007fd080007fb0800080b080007f1080007f708000807080007df07fc07fb080007fd08000823080007b307c80815080007e70800080f0800080707d0080b080007fd080008070800082d08240807080007e7080007fb080007f507dc0801080007fd08000
private theorem chk60 : stage 6 (fun w => quick ((((((w.snoc false).snoc false).snoc true).snoc true).snoc true).snoc true)) = row60 := by decide +kernel

private def row61 : Table 6 := unpack 6 0x80008000816088407ef080007f7080007f4080007d207dc0813080007ef08000824080007de08000807080007f30800080008000802082c07eb080007ef080007f008000818081808050800082f080007e408000838082007e908000803080007f8080007cc080c080d0800082708000808080007f0083407ed0800080308000
private theorem chk61 : stage 6 (fun w => quick ((((((w.snoc true).snoc false).snoc true).snoc true).snoc true).snoc true)) = row61 := by decide +kernel

private def row62 : Table 6 := unpack 6 0x7f70800082e07ec0802080007e7080007fb080007f807d407d0080007ff08000813080007ec080007fc0800081b080007f708000802081c07fe080007ff08000811080007ee0878080608000811080007ed080007ec07f0081c080007fd080007f1080007e00804080808000801080007f908000806081c0806080007fd08000
private theorem chk62 : stage 6 (fun w => quick ((((((w.snoc false).snoc true).snoc true).snoc true).snoc true).snoc true)) = row62 := by decide +kernel

private def row63 : Table 6 := unpack 6 0x80e080007fe07d407fb0800080d08000802080007fe0844080f080008010800080a0800080e080007e3080007f1080007fe080007fe079c081708000801080007fc080007ea083807fb0800081308000800080007e6080007f708000803080007fc080007f607bc080b0800080b080008040800080607d408030800080308000
private theorem chk63 : stage 6 (fun w => quick ((((((w.snoc true).snoc true).snoc true).snoc true).snoc true).snoc true)) = row63 := by decide +kernel

private def upper0 : Table 9 := (.branch (.branch (.branch (unpack 6 0x804080007a8076007d0080007fc0800082c08000804082007f4080007e80800085c080007dc0800083c0800081c080007fc08000830080007c8080007e8080008640800086a080008120800083c0800082c080007b60800083608000800080007cc080007f60800080e0800082408000814080007e2080007fa0800080008000) (unpack 6 0x7a4080007c2078007d208000854080007b4080007f607a007b6080007c80800080c080007be080007ce080007ec080007bc08000852080007ea080007c8080007bc0800080c0840080c0800083c080007ac0800077008800860080007e8080007d408000810076008180800084c080007dc0800080c08000814080007e808000)) (.branch (unpack 6 0x82008000840080007c4080007dc08000868080007e407a0086008000828080007e80800082c080007f80800080c08000838080007a8078007dc0800082808000850080007a60880080a080007ac080008480800082a0800083608000800080008480800084a0760080e080007a4080008100800084e080008120800080008000) (unpack 6 0x8500800083a088007de080007ac08000820080007d60880083a08000820080007e8080007ae080008620800081408000848080007aa086007f608000820080007f8080007e0080007f4080007e4080008180800089c088007700800080008000800080007dc086007c8080008240800080808000810086007dc0800080008000))) (.branch (.branch (unpack 6 0x7e40800088a082007ea080007d0080007e4080007a20880080e080007d008000834080007d6080007ae080007f0080007f4080007ee07c007e2080007d0080007d4080007c407a0080c080008880800079c0800083407c0086808000800080007e4080007b807e00840080008300800080408000800080007dc0800080008000) (unpack 6 0x82c0800079408a0083408000808080008140800085408800858080008200800078c0800082808000808080008400800081c080007d00860082c080008200800083c0800083e07a007f6080007900800084c080007b6088007c2080008000800081c0800084a086007da080007c0080007fc0800081207e008060800080008000)) (.branch (unpack 6 0x82c080008220840083a080007b00800082c0800085a07e007ce08000820080007cc0800082e080007fe080008400800081c080007d608200832080008200800083c080007b007a007f0080007e808000834080007b007c0084c08000800080007dc08000844080007e4080007c0080007fc0800080c084008000800080008000) (unpack 6 0x7e4080007fc078007e408000828080007cc0800079c07200898080007d0080007f4080007d0080007b8080007f0080007f4080007e807c007dc080007d0080007d4080008520760081208000830080007b40800083a084007de0800080008000824080007be0800083608000830080008040800080607e007e20800080008000))))
private theorem cert0 : stage 9 (fun w => quick (((w.snoc false).snoc false).snoc false)) = upper0 := by
  rw [stage_succ 8]
  simp only [stage_succ 7,stage_succ 6,chk0,chk1,chk2,chk3,chk4,chk5,chk6,chk7]
  decide +kernel

private def upper1 : Table 9 := (.branch (.branch (.branch (unpack 6 0x8040800078c076007f40800080c080008240800080807e007d40800081808000814080008800800084c080007f408000824080007fc0800081c08000818080008240800082e080007f6080007dc080008540800080a0800080e08000800080008140800080a080007de080007dc080007ec0800081e080008060800080008000) (unpack 6 0x7fc0800083e080007d60800085408000804080007b2076007d6080008180800085c080007ca0800081e080007740800081c08000846080007fe08000818080007b4080007ac078007b40800082c0800081c080007f00780086c0800081808000814080007d008a0080c080008140800081c080007e4080007c40800081808000)) (.branch (unpack 6 0x8080800083c080007b80800080c080008280800080007a008700800080808000838080007c8080007e8080007f408000828080007bc0880080008000808080008380800082e07c0080a0800080c0800080808000852080007fa08000800080008280800084208a0080a080007ec080008200800082e0800081a0800080008000) (unpack 6 0x7f00800083e070007d2080007bc080007f80800083a090007aa080008100800085008000802080008720800081c08000810080007d607e007fa0800081008000808080007cc080007d008000814080007f00800085807c007c0080007f0080007e80800082807e00800080007fc080007f00800081407a00840080007f008000))) (.branch (.branch (unpack 6 0x8140800081e0720082e080007e0080007ec08000876080007de080008000800081c080007ca080007ee080008280800080c080007ea0840085608000800080008240800083806e007f008000848080007f4080007d80840081008000800080007bc0800083c082007e0080008080800080c080007ec080008080800080008000) (unpack 6 0x78408000800092007d808000838080007a40800080008000808080007c00800085c08000824080007c8080007f8080007bc08000814076007e0080007c0080007e40800083e07a007ee080008600800078c080007f60840082e080007f00800080c0800080a07e0086e08000808080007ec0800080a08200846080007f008000)) (.branch (unpack 6 0x7e40800086e06c0080e080007e0080007dc080007a6082007ee08000800080007ec0800087a080007be080007c80800081c080007ba07a00836080008000800079408000788096007f008000828080007c40800088808000840080008000800082c080007cc07c00810080007e8080007dc0800083c07c007e80800080008000) (unpack 6 0x884080008100880083808000808080008640800081007e0087808000870080007dc0800083408000858080007c80800087c080007c4094008400800087008000834080007de0920079e08000780080008bc08000836084007ce080008300800085c0800080a084007ce080007880800083c080007ea08e007b60800083008000))))
private theorem cert1 : stage 9 (fun w => quick (((w.snoc true).snoc false).snoc false)) = upper1 := by
  rw [stage_succ 8]
  simp only [stage_succ 7,stage_succ 6,chk8,chk9,chk10,chk11,chk12,chk13,chk14,chk15]
  decide +kernel

private def upper2 : Table 9 := (.branch (.branch (.branch (unpack 6 0x7e408000778076007f00800083c0800082c0800080408200804080008080800083c080008a408000834080007ec0800082c08000808080007d008000808080008540800081a08000812080007ac0800085c08000846080007d6080008000800083c0800080e08000806080007f4080008040800080a080008020800080008000) (unpack 6 0x824080008aa0780082a08000804080007f4080007ce07a007ce080008380800081c080007ce0800083e080007bc0800084c080007e20800082a08000838080007dc08000784084007f4080007ec0800080c08000868088007d80800080808000804080007c0076007b80800080c080007fc080007fc080007c40800080808000)) (.branch (unpack 6 0x7f408000800080007e8080008440800081c0800085c07a0080c080008000800087c0800079c0800080c080008040800081c08000820078007c8080008000800085c080007fe088007e60800080c080008340800080a080007ea08000800080007d408000822076007da080008440800083c080007ae080008160800080008000) (unpack 6 0x7ac08000862088007ea0800081c080007bc08000806088007fe080007f008000854080007d60800081e08000824080007f4080007da086007ca080007f008000814080007f00800080808000814080007b408000864088007ac080007e0080007ec080007dc086007ec08000824080007e4080007f808600858080007e008000))) (.branch (.branch (unpack 6 0x7f40800080a0820082a08000810080007f4080008720880080e080007f008000844080007ee080007d60800082008000814080007f607c0080a080007f0080008540800082407a0080c08000818080007fc0800081407c007d808000800080007e40800084007e008080800082008000824080007d8080008040800080008000) (unpack 6 0x7ac0800086c08a0082c080007e8080007940800081c08800800080007e00800081c08000828080007e808000840080007ec080007b00860080c080007e00800080c0800081607a0082e080008200800077c0800086e0880079a080007e0080007fc080007fa0860081a08000800080007cc0800082207e00846080007e008000)) (.branch (unpack 6 0x7d0080008320840083e08000818080007d00800080207e0078a080007f8080008300800084e080007e2080007d8080008100800081e082007fe080007f8080007b80800075807a007cc08000828080007f00800084007c0083008000800080007d8080007ac080007e008000840080007f8080007bc084007e40800080008000) (unpack 6 0x84008000834078008500800086808000828080007dc072008cc08000850080007e00800080808000804080007d008000860080007c807c00810080008500800084008000802076007d6080007800800088008000842084007ba0800082008000860080007be080007ba080007b008000830080007ce07e007ce0800082008000))))
private theorem cert2 : stage 9 (fun w => quick (((w.snoc false).snoc true).snoc false)) = upper2 := by
  rw [stage_succ 8]
  simp only [stage_succ 7,stage_succ 6,chk16,chk17,chk18,chk19,chk20,chk21,chk22,chk23]
  decide +kernel

private def upper3 : Table 9 := (.branch (.branch (.branch (unpack 6 0x824080008140760080c080007dc080007f40800080007e007bc080007f80800085408000808080007f40800080408000814080007d408000834080007f808000844080007d60800080e0800084c08000804080008020800081608000800080007d4080007f2080008060800080c080007fc080007f6080007fe0800080008000) (unpack 6 0x7bc08000836080007fe08000824080007d4080007fa0760078e080007f80800083c08000802080007f6080007e4080007ec0800080e080007e6080007f80800081408000794078007ec080007fc080007ec080007c807800894080007f8080008140800083808a00834080007c4080007ec080007fc0800081c080007f808000)) (.branch (unpack 6 0x8040800083c080007e4080007f4080007f4080007a807a00854080007f00800081408000810080007ec080007bc080008340800079c088007ec080007f0080007ec080007ce07c008160800080c080007ec080008da080007fe080008000800083c0800082a08a0080e080007ec080008040800080e080007e60800080008000) (unpack 6 0x864080007de0700081e0800080c0800083c080008520900082e08000850080007e40800086a08000836080007cc08000854080007a607e00846080008500800083c0800076c080007bc08000784080008940800081007c007c4080008100800083c0800089007e007e40800078c080008140800080407a0080c0800081008000))) (.branch (.branch (unpack 6 0x7f40800079607200816080008100800081c0800087e080007f608000820080007dc0800084208000846080008180800081c080008120840083e08000820080008040800089006e007d8080007d808000844080007e00840080808000800080007fc08000854082007b8080007d8080007fc08000814080008100800080008000) (unpack 6 0x7c408000808092007b008000868080007d4080007b808000850080007e00800087c080007ec080007f008000788080007ec0800084c076007f8080007e0080007840800085607a007b608000890080007bc0800081e08400806080008100800080c080007a207e00846080008580800081c080007f2082007ee0800081008000)) (.branch (unpack 6 0x7e80800086e06c007e2080007f808000810080007fe0820080a080008180800081008000832080007ba0800080008000810080007da07a0084a08000818080007e0080007e8096007e408000828080007e0080008000800083c0800080008000818080007e407c0080c080007e8080007f80800085c07c0081c0800080008000) (unpack 6 0x81008000870088007ec080007b808000820080007f807e007f40800083008000848080007cc080008940800081808000838080007f4094007f408000830080008000800083e092007b208000810080008180800087e084007ca0800081008000808080007a2084007ea080007f808000818080007fa08e007ea0800081008000))))
private theorem cert3 : stage 9 (fun w => quick (((w.snoc true).snoc true).snoc false)) = upper3 := by
  rw [stage_succ 8]
  simp only [stage_succ 7,stage_succ 6,chk24,chk25,chk26,chk27,chk28,chk29,chk30,chk31]
  decide +kernel

private def upper4 : Table 9 := (.branch (.branch (.branch (unpack 6 0x84408000780076007f80800082c0800081c0800082c082007fc08000808080007fc08000804080008540800080c0800080c08000848080007e00800080808000844080008920800080a080007ac0800085c080007ae080007ce080008000800084c0800080e080007f6080007f4080008040800080a080008020800080008000) (unpack 6 0x7c40800080a078007ca080007c4080007e4080007ee07a0076e080007c80800084c080007b6080007b6080007bc080007ac0800087a080007d2080007c8080007bc080007c4084008340800086c0800079c080007980880084808000808080007b408000858076008300800083c080007ec080008240800084c0800080808000)) (.branch (unpack 6 0x82408000858080007d008000834080007fc080007b407a00814080008000800080c080007ac080007fc080007c40800080c08000830078007b808000800080007bc080007c6088007de080007ec0800080408000822080008120800080008000854080007b2076007fa080008240800080c080007fe080007f60800080008000) (unpack 6 0x84c080007d2088007ea080007ac0800086c080008360880080e0800083008000804080007ce08000826080007f40800081408000822086007d20800083008000844080007d0080007f8080007b408000874080007d4088007bc08000820080007ec08000874086007c4080007d40800082408000800086008500800082008000))) (.branch (.branch (unpack 6 0x824080008620820081208000800080007d4080007ca08800816080007f0080007d4080007fe080007c6080007e0080008040800080607c007fa080007f0080007b4080007ec07a00804080007f8080007cc0800082c07c008000800080008000864080007d007e0082808000800080007f408000828080007e40800080008000) (unpack 6 0x84c080007dc08a0082c08000778080008440800084c0880081008000820080007cc08000820080007f0080008100800080c080007f808600814080008200800083c080007f607a0081e080007c00800083c080007de088007aa08000820080007fc08000892086007f2080007b00800080c0800082a07e0083e0800082008000)) (.branch (unpack 6 0x8300800083a0840084608000808080007c00800082a07e00782080007f8080007f0080007ae08000802080007f8080007f00800085e0820080e080007f8080007a8080007d007a007c408000828080007f0080007a807c0082808000800080007e8080007ac080007d008000840080007f8080007bc084007e40800080008000) (unpack 6 0x7e008000794078007f00800082808000818080007fc0720086c080007e008000810080007f00800077c080007d0080007c00800086007c007b8080007e00800082008000842076008160800080008000810080007720840082a08000820080008100800085608000832080007e008000820080007f607e008560800082008000))))
private theorem cert4 : stage 9 (fun w => quick (((w.snoc false).snoc false).snoc true)) = upper4 := by
  rw [stage_succ 8]
  simp only [stage_succ 7,stage_succ 6,chk32,chk33,chk34,chk35,chk36,chk37,chk38,chk39]
  decide +kernel

private def upper5 : Table 9 := (.branch (.branch (.branch (unpack 6 0x824080008140760080c080007dc080007f40800080007e007bc080007f80800085408000808080007f40800080408000814080007d408000834080007f808000844080007d60800080e0800084c08000804080008020800081608000800080007d4080007f2080008060800080c080007fc080007f6080007fe0800080008000) (unpack 6 0x7bc08000836080007fe08000824080007d4080007fa0760078e080007f80800083c08000802080007f6080007e4080007ec0800080e080007e6080007f80800081408000794078007ec080007fc080007ec080007c807800894080007f8080008140800083808a00834080007c4080007ec080007fc0800081c080007f808000)) (.branch (unpack 6 0x8040800083c080007e4080007f4080007f4080007a807a00854080007f00800081408000810080007ec080007bc080008340800079c088007ec080007f0080007ec080007ce07c008160800080c080007ec080008da080007fe080008000800083c0800082a08a0080e080007ec080008040800080e080007e60800080008000) (unpack 6 0x864080007de0700081e0800080c0800083c080008520900082e08000850080007e40800086a08000836080007cc08000854080007a607e00846080008500800083c0800076c080007bc08000784080008940800081007c007c4080008100800083c0800089007e007e40800078c080008140800080407a0080c0800081008000))) (.branch (.branch (unpack 6 0x7f40800079607200816080008100800081c0800087e080007f608000820080007dc0800084208000846080008180800081c080008120840083e08000820080008040800089006e007d8080007d808000844080007e00840080808000800080007fc08000854082007b8080007d8080007fc08000814080008100800080008000) (unpack 6 0x7c408000808092007b008000868080007d4080007b808000850080007e00800087c080007ec080007f008000788080007ec0800084c076007f8080007e0080007840800085607a007b608000890080007bc0800081e08400806080008100800080c080007a207e00846080008580800081c080007f2082007ee0800081008000)) (.branch (unpack 6 0x7e80800086e06c007e2080007f808000810080007fe0820080a080008180800081008000832080007ba0800080008000810080007da07a0084a08000818080007e0080007e8096007e408000828080007e0080008000800083c0800080008000818080007e407c0080c080007e8080007f80800085c07c0081c0800080008000) (unpack 6 0x81008000870088007ec080007b808000820080007f807e007f40800083008000848080007cc080008940800081808000838080007f4094007f408000830080008000800083e092007b208000810080008180800087e084007ca0800081008000808080007a2084007ea080007f808000818080007fa08e007ea0800081008000))))
private theorem cert5 : stage 9 (fun w => quick (((w.snoc true).snoc false).snoc true)) = upper5 := by
  rw [stage_succ 8]
  simp only [stage_succ 7,stage_succ 6,chk40,chk41,chk42,chk43,chk44,chk45,chk46,chk47]
  decide +kernel

private def upper6 : Table 9 := (.branch (.branch (.branch (unpack 6 0x7e408000778076007f00800083c0800082c0800080408200804080008080800083c080008a408000834080007ec0800082c08000808080007d008000808080008540800081a08000812080007ac0800085c08000846080007d6080008000800083c0800080e08000806080007f4080008040800080a080008020800080008000) (unpack 6 0x824080008aa0780082a08000804080007f4080007ce07a007ce080008380800081c080007ce0800083e080007bc0800084c080007e20800082a08000838080007dc08000784084007f4080007ec0800080c08000868088007d80800080808000804080007c0076007b80800080c080007fc080007fc080007c40800080808000)) (.branch (unpack 6 0x7f408000800080007e8080008440800081c0800085c07a0080c080008000800087c0800079c0800080c080008040800081c08000820078007c8080008000800085c080007fe088007e60800080c080008340800080a080007ea08000800080007d408000822076007da080008440800083c080007ae080008160800080008000) (unpack 6 0x7ac08000862088007ea0800081c080007bc08000806088007fe080007f008000854080007d60800081e08000824080007f4080007da086007ca080007f008000814080007f00800080808000814080007b408000864088007ac080007e0080007ec080007dc086007ec08000824080007e4080007f808600858080007e008000))) (.branch (.branch (unpack 6 0x7f40800080a0820082a08000810080007f4080008720880080e080007f008000844080007ee080007d60800082008000814080007f607c0080a080007f0080008540800082407a0080c08000818080007fc0800081407c007d808000800080007e40800084007e008080800082008000824080007d8080008040800080008000) (unpack 6 0x7ac0800086c08a0082c080007e8080007940800081c08800800080007e00800081c08000828080007e808000840080007ec080007b00860080c080007e00800080c0800081607a0082e080008200800077c0800086e0880079a080007e0080007fc080007fa0860081a08000800080007cc0800082207e00846080007e008000)) (.branch (unpack 6 0x7d0080008320840083e08000818080007d00800080207e0078a080007f8080008300800084e080007e2080007d8080008100800081e082007fe080007f8080007b80800075807a007cc08000828080007f00800084007c0083008000800080007d8080007ac080007e008000840080007f8080007bc084007e40800080008000) (unpack 6 0x84008000834078008500800086808000828080007dc072008cc08000850080007e00800080808000804080007d008000860080007c807c00810080008500800084008000802076007d6080007800800088008000842084007ba0800082008000860080007be080007ba080007b008000830080007ce07e007ce0800082008000))))
private theorem cert6 : stage 9 (fun w => quick (((w.snoc false).snoc true).snoc true)) = upper6 := by
  rw [stage_succ 8]
  simp only [stage_succ 7,stage_succ 6,chk48,chk49,chk50,chk51,chk52,chk53,chk54,chk55]
  decide +kernel

private def upper7 : Table 9 := (.branch (.branch (.branch (unpack 6 0x824080008140760080c080007dc080007f40800080007e007bc080007f80800085408000808080007f40800080408000814080007d408000834080007f808000844080007d60800080e0800084c08000804080008020800081608000800080007d4080007f2080008060800080c080007fc080007f6080007fe0800080008000) (unpack 6 0x7bc08000836080007fe08000824080007d4080007fa0760078e080007f80800083c08000802080007f6080007e4080007ec0800080e080007e6080007f80800081408000794078007ec080007fc080007ec080007c807800894080007f8080008140800083808a00834080007c4080007ec080007fc0800081c080007f808000)) (.branch (unpack 6 0x8040800083c080007e4080007f4080007f4080007a807a00854080007f00800081408000810080007ec080007bc080008340800079c088007ec080007f0080007ec080007ce07c008160800080c080007ec080008da080007fe080008000800083c0800082a08a0080e080007ec080008040800080e080007e60800080008000) (unpack 6 0x864080007de0700081e0800080c0800083c080008520900082e08000850080007e40800086a08000836080007cc08000854080007a607e00846080008500800083c0800076c080007bc08000784080008940800081007c007c4080008100800083c0800089007e007e40800078c080008140800080407a0080c0800081008000))) (.branch (.branch (unpack 6 0x7f40800079607200816080008100800081c0800087e080007f608000820080007dc0800084208000846080008180800081c080008120840083e08000820080008040800089006e007d8080007d808000844080007e00840080808000800080007fc08000854082007b8080007d8080007fc08000814080008100800080008000) (unpack 6 0x7c408000808092007b008000868080007d4080007b808000850080007e00800087c080007ec080007f008000788080007ec0800084c076007f8080007e0080007840800085607a007b608000890080007bc0800081e08400806080008100800080c080007a207e00846080008580800081c080007f2082007ee0800081008000)) (.branch (unpack 6 0x7e80800086e06c007e2080007f808000810080007fe0820080a080008180800081008000832080007ba0800080008000810080007da07a0084a08000818080007e0080007e8096007e408000828080007e0080008000800083c0800080008000818080007e407c0080c080007e8080007f80800085c07c0081c0800080008000) (unpack 6 0x81008000870088007ec080007b808000820080007f807e007f40800083008000848080007cc080008940800081808000838080007f4094007f408000830080008000800083e092007b208000810080008180800087e084007ca0800081008000808080007a2084007ea080007f808000818080007fa08e007ea0800081008000))))
private theorem cert7 : stage 9 (fun w => quick (((w.snoc true).snoc true).snoc true)) = upper7 := by
  rw [stage_succ 8]
  simp only [stage_succ 7,stage_succ 6,chk56,chk57,chk58,chk59,chk60,chk61,chk62,chk63]
  decide +kernel

private theorem spectrum_check : low 4 (transform (tabulate 12 physical)) = true := by
  change low 4 (stage 12 physical) = true
  rw [physical_quick]
  rw [stage_succ 11]
  simp only [stage_succ 10,stage_succ 9,cert0,cert1,cert2,cert3,cert4,cert5,cert6,cert7]
  decide +kernel

theorem support (m : Word 12) (small : order m < 4) :
    coefficient (fun w : Word 12 => observable (readBit w)) m = 0 := by
  have h := low_spec _ spectrum_check m small
  have tab : lookup (tabulate 12 physical) = physical := funext (lookup_tabulate _)
  rw [lookup_transform,tab] at h
  exact h

end Ruliology.CellularAutomata.Rule30FixedWalsh
