module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Exact contraction and dihedral prefix arithmetic for the three-state section scan

Statements about finite words over the three-letter section alphabet `{c, b, a}`:

- `section_pair_contract` and `iterated_pair_contract`: two scans gain one extra bit
  of matching prefix independently of their initial carries, leading to `extinction`
  of every length-`N` word after `2N` scans.
- `first_active_advances` and `pair_contraction_sharp`: the prefix-dependence bound
  is sharp at every depth before extinction.
- `normalized_pair_scan`, `advance_is_affine`, `product_append`,
  `all_eight_carry_products`, `carry_product_four`, `normalized_prefix_product`,
  and `normalized_collision`: the normalized pair scan is driven by the eight-element
  affine carry group (every element of order dividing 4), yet the word map itself
  collides already at width two.

Partial structural result; no prize problem is claimed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30DualSectionArithmetic

set_option autoImplicit false

inductive Letter where
  | c | b | a
  deriving DecidableEq, BEq, Repr

open Letter

def active : Letter → Bool
  | c => false
  | _ => true

def heavy : Letter → Bool
  | a => true
  | _ => false

def emit (p : Bool) (x : Letter) : Letter :=
  if p then a else if heavy x then b else c

def scan (p : Bool) : List Letter → List Letter
  | [] => []
  | x::xs => emit p x :: scan (p ^^ active x) xs

def project (p q : Bool) : Letter :=
  if q then a else if p then b else c

private theorem double_emit : ∀ (p q : Bool) (x : Letter),
    emit q (emit p x) = project p q := by
  intro p q x
  cases p <;> cases q <;> cases x <;> rfl

theorem section_length (p : Bool) (w : List Letter) : (scan p w).length = w.length := by
  induction w generalizing p with
  | nil => rfl
  | cons x xs ih => simp [scan,ih]

/-- Two scans gain one extra bit of matching prefix, independently of
their initial carries. -/
theorem section_pair_contract (n : Nat) (p q : Bool) (w v : List Letter)
    (len : w.length = v.length) (agreePrefix : w.take n = v.take n) :
    (scan q (scan p w)).take (n+1) = (scan q (scan p v)).take (n+1) := by
  induction n generalizing p q w v with
  | zero =>
    cases w <;> cases v <;> simp_all [scan, double_emit]
  | succ n ih =>
    cases w with
    | nil => cases v <;> simp_all
    | cons x xs =>
      cases v with
      | nil => simp at len
      | cons y ys =>
        simp only [List.take_succ_cons,List.cons.injEq] at agreePrefix
        obtain ⟨rfl,agree⟩ := agreePrefix
        simp only [scan,List.take_succ_cons,List.cons.injEq,true_and]
        exact ih (p ^^ active x) (q ^^ active (emit p x)) xs ys (by simpa using len) agree

def pairs : Nat → List Letter → List Letter
  | 0, w => w
  | k+1, w => scan false (scan false (pairs k w))

theorem pairs_length (k : Nat) (w : List Letter) : (pairs k w).length = w.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pairs,section_length,ih]

theorem iterated_pair_contract (k n : Nat) (w v : List Letter)
    (len : w.length = v.length) (agreePrefix : w.take n = v.take n) :
    (pairs k w).take (n+k) = (pairs k v).take (n+k) := by
  induction k with
  | zero => exact agreePrefix
  | succ k ih =>
    exact section_pair_contract (n+k) false false _ _ (by simpa [pairs_length] using len) ih

private theorem zeros_fixed (n : Nat) :
    scan false (List.replicate n c) = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change c :: scan false (List.replicate n c) = _
    rw [ih]

/-- Every length-`N` word is extinguished after `2N` individual scans. -/
theorem extinction (w : List Letter) : pairs w.length w = List.replicate w.length c := by
  have fixes (k : Nat) : pairs k (List.replicate w.length c) = List.replicate w.length c := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pairs,ih,zeros_fixed,zeros_fixed]
  have contract := iterated_pair_contract w.length 0 w (List.replicate w.length c) (by simp) (by simp)
  have lengthW := pairs_length w.length w
  simpa [fixes,List.take_of_length_le (Nat.le_of_eq lengthW)] using contract

private theorem scan_zero_prefix (i : Nat) (w : List Letter) :
    scan false (List.replicate i c ++ w) = List.replicate i c ++ scan false w := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [List.replicate_succ,List.cons_append]
    change c :: scan false (List.replicate i c ++ w) = _
    rw [ih]

private theorem double_a (x : Letter) (w : List Letter) :
    ∃ tail, scan false (scan false (a::x::w)) = c::a::tail ∧ tail.length = w.length := by
  let tail := (scan false (scan false (a::x::w))).drop 2
  refine ⟨tail,?_⟩
  have form : scan false (scan false (a::x::w)) =
      c::a::scan false (scan (true ^^ active x) w) := rfl
  rw [form]
  exact ⟨rfl, by simp [tail,form,section_length]⟩

private theorem replicate_snoc (k : Nat) :
    List.replicate (k+1) c = List.replicate k c ++ [c] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change c::List.replicate (k+1) c = (c::List.replicate k c) ++ [c]
    rw [ih]
    rfl

/-- The first active letter a advances exactly one place per pair of scans
until it reaches the end of the word. -/
theorem first_active_advances (k : Nat) (w : List Letter) (fit : k ≤ w.length) :
    ∃ tail, pairs k (a::w) = List.replicate k c ++ a::tail ∧
      tail.length = w.length-k := by
  induction k with
  | zero => exact ⟨w,rfl,by omega⟩
  | succ k ih =>
    obtain ⟨tail,shape,len⟩ := ih (by omega)
    cases tail with
    | nil => simp at len; omega
    | cons x xs =>
      obtain ⟨nextTail,move,l⟩ := double_a x xs
      refine ⟨nextTail,?_,by simp at len; omega⟩
      rw [pairs,shape,scan_zero_prefix,scan_zero_prefix,move]
      rw [replicate_snoc,List.append_assoc]
      rfl

private theorem pairs_zero_prefix (k i : Nat) (w : List Letter) :
    pairs k (List.replicate i c ++ w) = List.replicate i c ++ pairs k w := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pairs,ih,scan_zero_prefix,scan_zero_prefix,pairs]

/-- At any depth before extinction, the prefix-dependence bound is sharp
even for the last letter alone. The comparison words differ initially in
just one letter. -/
theorem pair_contraction_sharp (i k : Nat) :
    let w := List.replicate i c ++ a::List.replicate k c
    let v := List.replicate i c ++ c::List.replicate k c
    w.take i = v.take i ∧ (pairs k w).getLast? = some a ∧ (pairs k v).getLast? = some c := by
  dsimp only
  constructor
  · rw [List.take_left' (by simp),List.take_left' (by simp)]
  · have move := first_active_advances k (List.replicate k c) (by simp)
    obtain ⟨tail,shape,len⟩ := move
    have empty : tail=[] := List.length_eq_zero_iff.mp (by simpa using len)
    rw [empty] at shape
    rw [pairs_zero_prefix, pairs_zero_prefix,shape]
    have zero : ∀ n k, pairs k (List.replicate n c) = List.replicate n c := by
      intro n k
      induction k with
      | zero => rfl
      | succ k ih => rw [pairs,ih,zeros_fixed,zeros_fixed]
    rw [←List.replicate_succ,zero]
    rw [replicate_snoc k]
    simp [List.getLast?_append]

def advance (x : Letter) (p q : Bool) : Bool × Bool :=
  (p ^^ active x, q ^^ (p || heavy x))

def cascade (p q : Bool) : List Letter → List Letter
  | [] => []
  | x::xs => let (p',q') := advance x p q
            project p' q' :: cascade p' q' xs

private theorem active_emit : ∀ (p : Bool) (x : Letter), active (emit p x) = (p || heavy x) := by
  intro p x
  cases p <;> cases x <;> rfl

/-- Pair scanning and discarding the initial output is exactly the
two-carry prefix-product scan. The appended letter is immaterial. -/
theorem normalized_pair_scan (p q : Bool) (w : List Letter) (last : Letter) :
    (scan q (scan p (w++[last]))).drop 1 = cascade p q w := by
  induction w generalizing p q with
  | nil => rfl
  | cons x xs ih =>
    change scan (q ^^ active (emit p x)) (scan (p ^^ active x) (xs++[last])) = _
    rw [active_emit]
    let p' := p ^^ active x
    let q' := q ^^ (p || heavy x)
    change scan q' (scan p' (xs++[last])) = project p' q' :: cascade p' q' xs
    have h := ih p' q'
    cases xs with
    | nil => simp [scan,double_emit,cascade]
    | cons y zs =>
      change emit q' (emit p' y) ::
        scan (q' ^^ active (emit p' y)) (scan (p' ^^ active y) (zs++[last])) = _
      rw [double_emit]
      exact congrArg (List.cons (project p' q')) h

structure Affine where
  a : Bool
  b : Bool
  g : Bool
  deriving DecidableEq

def Affine.run (f : Affine) (p q : Bool) : Bool × Bool :=
  (p ^^ f.a, q ^^ f.b ^^ (f.g && p))

def Affine.comp (g f : Affine) : Affine :=
  ⟨f.a ^^ g.a, f.b ^^ g.b ^^ (g.g && f.a), f.g ^^ g.g⟩

theorem affine_composition (g f : Affine) (p q : Bool) :
    (g.comp f).run p q = g.run (f.run p q).1 (f.run p q).2 := by
  obtain ⟨ga,gb,gg⟩ := g
  obtain ⟨fa,fb,fg⟩ := f
  cases ga <;> cases gb <;> cases gg <;> cases fa <;> cases fb <;> cases fg <;>
    cases p <;> cases q <;> rfl

def generator : Letter → Affine
  | c => ⟨false,false,true⟩
  | b => ⟨true,false,true⟩
  | a => ⟨true,true,false⟩

theorem advance_is_affine (l : Letter) (p q : Bool) :
    advance l p q = (generator l).run p q := by
  cases l <;> cases p <;> cases q <;> rfl

def product : List Letter → Affine
  | [] => ⟨false,false,false⟩
  | x::xs => (product xs).comp (generator x)

theorem product_append (xs ys : List Letter) (p q : Bool) :
    (product (xs++ys)).run p q =
      (product ys).run ((product xs).run p q).1 ((product xs).run p q).2 := by
  induction xs generalizing p q with
  | nil => cases p <;> cases q <;> rfl
  | cons x xs ih =>
    simp only [List.cons_append,product,affine_composition]
    exact ih _ _

def representatives : List (List Letter) :=
  [[],[c],[b],[a],[c,b],[c,a],[b,b],[b,a]]

/-- Every affine carry action occurs among these eight block products. -/
theorem all_eight_carry_products : ∀ (u v w : Bool),
    (representatives.map product).contains (⟨u,v,w⟩ : Affine) = true := by decide

/-- The fourth power of every product acts as the identity on the pair of
carries. This does not give a four-step order for the normalized word map. -/
theorem carry_product_four (word : List Letter) (p q : Bool) :
    let g := product word
    let g2 := g.comp g
    (g2.comp g2).run p q = (p,q) := by
  obtain ⟨u,v,w⟩ := product word
  cases u <;> cases v <;> cases w <;> cases p <;> cases q <;> rfl

theorem normalized_prefix_product (word : List Letter) (p q : Bool) (x : Letter) :
    cascade p q (word++[x]) =
      cascade p q word ++
        [project ((product (word++[x])).run p q).1 ((product (word++[x])).run p q).2] := by
  induction word generalizing p q with
  | nil => simp [cascade,product,Affine.comp,Affine.run,advance_is_affine]
  | cons x₀ xs ih =>
    simp only [List.cons_append, cascade, product, affine_composition]
    rw [←advance_is_affine]
    exact congrArg (List.cons _) (ih _ _)

/-- The normalized word map is not a permutation even at width two,
although every generator on the hidden carry pair is a permutation. -/
theorem normalized_collision :
    cascade false false [b,c] = cascade false false [b,b] ∧
    ([b,c] : List Letter) ≠ [b,b] := by decide

end Ruliology.CellularAutomata.Rule30DualSectionArithmetic
