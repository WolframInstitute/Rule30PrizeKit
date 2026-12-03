module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Signed cluster coefficients and predecessor bijection

The integer cluster identity holds coefficient by coefficient and, for finite rows, at every
integer evaluation point, including the balances at `1` and `-1`. The moving-index bit update
is a bijection from signed integer rows in two's complement to natural output rows.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SignedClusterInverse
open Ruliology.CellularAutomata Rule30ZeroBoundary IntegerForm

def lag (f : Nat→Bool) (d i : Nat) : Bool := decide (d≤i) && f (i-d)
def move (f : Nat→Bool) (i : Nat) : Bool := xor (f i) (lag f 1 i || lag f 2 i)
def cover (f : Nat→Bool) (i : Nat) : Bool := f i || lag f 1 i || lag f 2 i
def clusterTop (f : Nat→Bool) (i : Nat) : Bool := f i && !(f (i+1) || f (i+2))

def integerBit (b : Bool) : Int := b.toNat

theorem coefficient_table : ∀ a b c d : Bool,
    integerBit (xor a (b||c)) + integerBit a =
      2*integerBit (a||b||c)-integerBit (b||c||d)+integerBit (d && !(b||c)) := by
  decide +kernel

theorem cluster_coefficients (f : Nat→Bool) (i : Nat) :
    integerBit (move f i)+integerBit (f i)=
      integerBit (lag (clusterTop f) 3 i)+2*integerBit (cover f i)-
        integerBit (lag (cover f) 1 i) := by
  rcases i with _|_|_|i
  · have core := coefficient_table (f 0) false false false
    simpa [move,lag,cover,clusterTop,integerBit] using core
  · have core := coefficient_table (f 1) (f 0) false false
    simpa [move,lag,cover,clusterTop,integerBit] using core
  · have core := coefficient_table (f 2) (f 1) (f 0) false
    simpa [move,lag,cover,clusterTop,integerBit] using core
  · have core := coefficient_table (f (i+3)) (f (i+2)) (f (i+1)) (f i)
    simp only [move,cover,clusterTop,lag,show 1≤i+1+1+1 by omega,show 2≤i+1+1+1 by omega,
      show 3≤i+1+1+1 by omega,decide_true,Bool.true_and,
      show i+1+1+1-1=i+2 by omega,show i+1+1+1-2=i+1 by omega,show i+1+1+1-3=i by omega,
      show 1≤i+2 by omega,show 2≤i+2 by omega,show i+2-1=i+1 by omega,show i+2-2=i by omega,
      show i+1+1+1=i+3 by omega]
    rw [core, Bool.or_comm (f (i+2)) (f (i+1))]
    omega

/-- Evaluation of the first `n` integer coefficients in increasing degree. -/
def evaluate (x : Int) (f : Nat→Bool) (n : Nat) : Int :=
  match n with
  | 0 => 0
  | n+1 => evaluate x f n + integerBit (f n)*x^n

theorem evaluate_extend {x : Int} {f : Nat→Bool} {n m : Nat}
    (fit : n≤m) (off : ∀ i, n≤i → i<m → f i=false) :
    evaluate x f m=evaluate x f n := by
  induction m with
  | zero => cases (show n=0 by omega); rfl
  | succ m ih =>
    by_cases same : n=m+1
    · rw [same]
    · rw [evaluate, off m (by omega) (by omega), ih (by omega) (by
          intro i lower upper
          exact off i lower (by omega))]
      simp [integerBit]

theorem evaluate_lag (x : Int) (f : Nat→Bool) (d n : Nat) :
    evaluate x (lag f d) (n+d)=x^d*evaluate x f n := by
  induction n with
  | zero =>
    have empty : evaluate x (lag f d) d=evaluate x (lag f d) 0 := by
      apply evaluate_extend (Nat.zero_le _)
      intro i _ before
      simp [lag, show ¬d≤i by omega]
    simpa [evaluate] using empty
  | succ n ih =>
    rw [show n+1+d=n+d+1 by omega,evaluate,ih,evaluate,Int.mul_add]
    simp only [lag,show d≤n+d by omega,decide_true,Bool.true_and,Nat.add_sub_cancel]
    rw [Int.pow_add]
    congr 1
    ac_rfl

theorem evaluate_balance (x : Int) (f : Nat→Bool) (m : Nat) :
    evaluate x (move f) m+evaluate x f m=
      evaluate x (lag (clusterTop f) 3) m+2*evaluate x (cover f) m-
        evaluate x (lag (cover f) 1) m := by
  induction m with
  | zero => simp [evaluate]
  | succ m ih =>
    have degree := congrArg (fun v : Int => v*x^m) (cluster_coefficients f m)
    simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc] at degree
    simp only [evaluate,Int.mul_add]
    omega

/-- The complete integer polynomial balance, evaluated at any integer base. -/
theorem cluster_evaluation (x : Int) (f : Nat→Bool) (n : Nat)
    (off : ∀ i, n≤i → f i=false) :
    evaluate x (move f) (n+2)+evaluate x f n=
      x^3*evaluate x (clusterTop f) n+(2-x)*evaluate x (cover f) (n+2) := by
  have boundary := evaluate_balance x f (n+3)
  rw [evaluate_lag, show n+3=n+2+1 by omega, evaluate_lag,
    evaluate_extend (f:=cover f) (n:=n+2) (by omega),
    evaluate_extend (f:=move f) (n:=n+2) (by omega),
    evaluate_extend (f:=f) (n:=n) (by omega)] at boundary
  · simpa only [Int.sub_mul,Int.pow_one,Int.add_sub_assoc] using boundary
  · intro i lower _
    exact off i lower
  · intro i lower _
    simp [move,lag,off i (by omega),off (i-1) (by omega),off (i-2) (by omega)]
  · intro i lower _
    simp [cover,lag,off i (by omega),off (i-1) (by omega),off (i-2) (by omega)]

def inverse (g : Nat→Bool) : Nat→Bool
  | 0 => g 0
  | 1 => xor (g 1) (g 0)
  | n+2 => xor (g (n+2)) (inverse g (n+1) || inverse g n)

theorem xor_cancel (a b : Bool) : xor (xor a b) b=a := by cases a <;> cases b <;> rfl

theorem inverse_correct (g : Nat→Bool) : move (inverse g)=g := by
  funext i
  rcases i with _|_|i
  · simp [move,lag,inverse]
  · simp [move,lag,inverse]
  · simp only [move,lag,show 1≤i+1+1 by omega,show 2≤i+1+1 by omega,decide_true,
      Bool.true_and,show i+1+1-1=i+1 by omega,show i+1+1-2=i by omega]
    rw [inverse,xor_cancel]

theorem move_injective {a b : Nat→Bool} (same : move a=move b) : a=b := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have e := congrFun same i
    have read := (by decide : ∀ a b c : Bool,xor a c=xor b c → a=b)
    unfold move at e
    rcases i with _|_|j
    · simp [lag] at e
      exact e
    · simp only [lag,show 1-1=0 by decide,show (1:Nat)≤1 by decide,
        show ¬(2:Nat)≤1 by decide,decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.or_false] at e
      rw [ih 0 (by decide)] at e
      exact read _ _ _ e
    · simp only [lag,show 1≤j+1+1 by omega,show 2≤j+1+1 by omega,decide_true,Bool.true_and,
        show j+1+1-1=j+1 by omega,show j+1+1-2=j by omega,ih (j+1) (by omega),ih j (by omega)] at e
      exact read _ _ _ e

def signedBit : Int → Nat → Bool
  | .ofNat n, i => n.testBit i
  | .negSucc n, i => !n.testBit i

theorem nat_bits_eventually_zero (n : Nat) : ∀ i,n≤i → n.testBit i=false := by
  intro i late
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (Nat.lt_two_pow_self (n:=n)) (Nat.pow_le_pow_right (by decide) late)

theorem pack_zero_tail (f : Nat→Bool) (W : Nat) (off : ∀ i,W≤i → f i=false) :
    ∃ n : Nat,∀ i,n.testBit i=f i := by
  refine ⟨natOfRow (fun j=>f (j-1)) W,fun i=>?_⟩
  rw [testBit_natOfRow]
  by_cases h : i<W
  · simp [h]
  · simp [h,off i (by omega)]

theorem eventual_tail_has_signed_value (f : Nat→Bool) (W : Nat) (v : Bool)
    (eventual : ∀ i,W≤i → f i=v) : ∃ z, signedBit z=f := by
  cases v
  · obtain ⟨n,code⟩ := pack_zero_tail f W eventual
    exact ⟨Int.ofNat n,funext code⟩
  · obtain ⟨n,code⟩ := pack_zero_tail (fun i=> !f i) W
      (fun i late=>by rw [eventual i late]; rfl)
    refine ⟨Int.negSucc n,funext fun i=>?_⟩
    change (!n.testBit i)=f i
    rw [code]
    cases f i <;> rfl

theorem signedBit_injective {z z' : Int} (same : signedBit z=signedBit z') : z=z' := by
  cases z with
  | ofNat n =>
    cases z' with
    | ofNat m =>
      have eq : n=m := Nat.eq_of_testBit_eq (fun i=>congrFun same i)
      rw [eq]
    | negSucc m =>
      have a := congrFun same (max n m)
      change n.testBit (max n m)= !(m.testBit (max n m)) at a
      rw [nat_bits_eventually_zero n _ (by omega),nat_bits_eventually_zero m _ (by omega)] at a
      contradiction
  | negSucc n =>
    cases z' with
    | ofNat m =>
      have a := congrFun same (max n m)
      change (!n.testBit (max n m))=m.testBit (max n m) at a
      rw [nat_bits_eventually_zero n _ (by omega),nat_bits_eventually_zero m _ (by omega)] at a
      contradiction
    | negSucc m =>
      have eq : n=m := by
        apply Nat.eq_of_testBit_eq
        intro i
        have e := congrFun same i
        change (!n.testBit i)=(!m.testBit i) at e
        simpa only [Bool.not_not] using congrArg (!·) e
      rw [eq]

theorem inverse_constant {g : Nat→Bool} {W : Nat}
    (off : ∀ i,W≤i → g i=false) :
    ∃ T v,∀ i,T≤i → inverse g i=v := by
  have law (i : Nat) (late : W≤i) : inverse g (i+2)=(inverse g (i+1) || inverse g i) := by
    rw [inverse,off _ (by omega),Bool.false_xor]
  have constant (t : Nat) (late : W≤t) (v : Bool)
      (first : inverse g t=v) (next : inverse g (t+1)=v) :
      ∀ i,t≤i → inverse g i=v := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro bound
      by_cases e : i=t
      · simpa [e] using first
      by_cases e' : i=t+1
      · simpa [e'] using next
      obtain ⟨j,rfl⟩ : ∃ j : Nat,i=j+2 := ⟨i-2,by omega⟩
      rw [law _ (by omega),ih j (by omega) (by omega),ih (j+1) (by omega) (by omega),Bool.or_self]
  by_cases pair0 : inverse g W=false ∧ inverse g (W+1)=false
  · exact ⟨W,false,constant W (by omega) false pair0.1 pair0.2⟩
  · have a : inverse g (W+2)=true := by
      rw [law _ (by omega)]
      cases p : inverse g W <;> cases q : inverse g (W+1) <;> simp_all
    have b : inverse g (W+2+1)=true := by
      rw [show W+2+1=(W+1)+2 by omega,law _ (by omega),a,Bool.true_or]
    exact ⟨W+2,true,constant (W+2) (by omega) true a b⟩

theorem signed_predecessor_bijection (n : Nat) :
    ∃ z : Int, move (signedBit z)=n.testBit ∧
      ∀ z' : Int, move (signedBit z')=n.testBit → z'=z := by
  obtain ⟨T,v,off⟩ := inverse_constant (nat_bits_eventually_zero n)
  obtain ⟨z,view⟩ := eventual_tail_has_signed_value _ T v off
  have correct : move (signedBit z)=n.testBit := view ▸ inverse_correct n.testBit
  exact ⟨z,correct,fun z' back => signedBit_injective (move_injective (back.trans correct.symm))⟩

theorem signed_forward_is_finite (z : Int) : ∃ n : Nat, move (signedBit z)=n.testBit := by
  have source : ∃ T b,∀ i,T≤i → signedBit z i=b := by
    cases z with
    | ofNat n => exact ⟨n,false,nat_bits_eventually_zero n⟩
    | negSucc n =>
      refine ⟨n,true,fun i hi=>?_⟩
      change (!n.testBit i)=true
      rw [nat_bits_eventually_zero n i hi]
      rfl
  obtain ⟨T,b,h⟩ := source
  have off (i : Nat) (hi : T+2≤i) : move (signedBit z) i=false := by
    simp only [move,lag,show 1≤i by omega,show 2≤i by omega,decide_true,Bool.true_and,
      h _ (by omega : T≤i),h _ (by omega : T≤i-1),h _ (by omega : T≤i-2)]
    cases b <;> decide
  obtain ⟨n,code⟩ := pack_zero_tail _ _ off
  exact ⟨n,(funext code).symm⟩

end Ruliology.CellularAutomata.Rule30SignedClusterInverse
