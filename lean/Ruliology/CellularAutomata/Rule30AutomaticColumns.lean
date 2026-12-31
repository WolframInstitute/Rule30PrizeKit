module

public import Ruliology.CellularAutomata.Rule30Problem3
public import Ruliology.CellularAutomata.Rule30TwoKernelCartier
public import Ruliology.CellularAutomata.Rule30UniversalRadixAutomaticity

/-!
# Automaticity between two Rule 30 columns and to their west

If traces at i < j are automatic in the same base b ≥ 2, the trace at
each fixed site x ≤ j is automatic in base b. The gap is arbitrary, and
the two observed sites may both lie east of zero. The strip lemma applies
to every Rule 30 evolution. For the single seed and b = 2, when j ≥ 0
a three-symbol one-tape machine computes the center in at most the binary
width plus one step. The existence of such a pair and Problem 3 remain open.

The proof composes updates of an arbitrarily wide intervening strip in
chronological order. The finite state keeps prefix transformations for
all assignments of a transition to each boundary state. Solving the local
rule for the western input extends automaticity one site at a time.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AutomaticColumns
open Ruliology.CellularAutomata Rule30Jen Rule30Problem3 Rule30Prize

/-- A finite enumeration with a distinguished element for building tables. -/
structure Roster (A : Type) where
  point : A
  values : List A
  all : ∀a,a∈values

def bools : Roster Bool := ⟨false,[false,true],fun b=>by cases b <;> simp⟩

def pairs {A B : Type} (a : Roster A) (b : Roster B) : Roster (A×B) :=
  ⟨(a.point,b.point),a.values.flatMap (fun x=>b.values.map (fun y=>(x,y))),
   fun ⟨x,y⟩=>List.mem_flatMap.mpr ⟨x,a.all x,List.mem_map.mpr ⟨y,b.all y,rfl⟩⟩⟩

noncomputable def tables {A B : Type} [DecidableEq A] (b : Roster B) :
    List A → List (A→B)
  | []=>[fun _=>b.point]
  | x::xs=>(tables b xs).flatMap (fun h=>b.values.map (fun v a=>if a=x then v else h a))

noncomputable def maps {A B : Type} (a : Roster A) (b : Roster B) : Roster (A→B) := by
  classical
  refine ⟨fun _=>b.point,tables b a.values,?_⟩
  intro f
  have produce (xs : List A) : ∃h∈tables b xs, ∀x∈xs,h x=f x := by
    induction xs with
    | nil=>exact ⟨fun _=>b.point,by simp [tables],by simp⟩
    | cons x xs ih=>
      obtain ⟨h,mem,ok⟩:=ih
      refine ⟨fun y=>if y=x then f x else h y,List.mem_flatMap.mpr ⟨h,mem,
        List.mem_map.mpr ⟨f x,b.all _,rfl⟩⟩,?_⟩
      intro y hy
      by_cases e:y=x
      · simp [e]
      · simp [e,ok y ((List.mem_cons.mp hy).resolve_left e)]
  obtain ⟨h,mem,ok⟩:=produce a.values
  exact (funext (fun x=>ok x (a.all x))) ▸ mem

namespace Fold
variable {S : Type}

/-- Chronological composition of time-indexed transformations. -/
def fold (steps : Nat→S→S) (s : S) : Nat→S
  | 0 => s
  | n+1 => steps n (fold steps s n)

theorem fold_add (steps : Nat→S→S) (s : S) (m n : Nat) :
    fold steps s (m+n)=fold (fun d=>steps (m+d)) (fold steps s m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (steps (m+n)) ih

theorem fold_eq (a b : Nat→S→S) (s : S) (n : Nat) (same : ∀d,d<n→a d=b d) :
    fold a s n=fold b s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fold,fold,same n (by omega),ih (fun d hd=>same d (by omega))]

end Fold

structure Word (b : Nat) (A : Type) where
  atTime : Nat → A
  child : Nat → A → A
  descend : ∀ n d,d<b → atTime (n*b+d)=child d (atTime n)

def Automatic (b : Nat) (f : Nat→Bool) :=
  ∃ (A : Type) (_ : Roster A) (u : Word b A) (o : A→Bool), ∀ n,f n=o (u.atTime n)

variable {A B X : Type} {b : Nat}

def zip (u : Word b A) (v : Word b B) : Word b (A×B) where
  atTime n := (u.atTime n,v.atTime n)
  child d x := (u.child d x.1,v.child d x.2)
  descend n d bound := by rw [u.descend n d bound,v.descend n d bound]

/-- Chronological composition over the first n letters of the word. -/
def foldTime (u : Word b A) (h : A→X→X) (n : Nat) (x : X) :=
  Fold.fold (fun t=>h (u.atTime t)) x n

/-- Transform the strip by the first d descendants of one symbol, in digit order. -/
def sub (u : Word b A) (h : A→X→X) (d : Nat) (s : A) (x : X) :=
  Fold.fold (fun j=>h (u.child j s)) x d

private theorem append_sub (u : Word b A) (h : A→X→X) (n d : Nat) (ok : d≤b) (x : X) :
    foldTime u h (n*b+d) x = sub u h d (u.atTime n) (foldTime u h (n*b) x) := by
  unfold foldTime sub
  rw [Fold.fold_add]
  apply Fold.fold_eq
  intro j small
  rw [u.descend n j (by omega)]

theorem full_blocks (u : Word b A) (h : A→X→X) (n : Nat) (x : X) :
    foldTime u h (n*b) x = foldTime u (sub u h b) n x := by
  induction n with
  | zero => simp only [Nat.zero_mul];rfl
  | succ n ih =>
    rw [Nat.succ_mul,append_sub u h n b (Nat.le_refl b),ih]
    rfl

/-- A single finite word contains all chronological prefix transformations simultaneously. -/
def accumulated (u : Word b A) : Word b (A × ((A→X→X)→X→X)) where
  atTime n := (u.atTime n,fun h=>foldTime u h n)
  child d s := (u.child d s.1,fun h=>sub u h d s.1 ∘ s.2 (sub u h b))
  descend n d hd := by
    apply Prod.ext
    · exact u.descend n d hd
    · funext h x
      simpa only [Function.comp_apply,full_blocks] using
        append_sub u h n d (by omega) x

theorem finite_scan (a : Roster A) (x : Roster X) (u : Word b A)
    (update : A→X→X) (out : A→X→Bool) (initial : X) :
    Automatic b (fun n=>out (u.atTime n) (foldTime u update n initial)) := by
  let m:=maps x x
  exact ⟨_,pairs a (maps (maps a m) m),accumulated u,fun s=>out s.1 (s.2 update initial),fun _=>rfl⟩

/-- A synchronized reader of the current and following symbol. -/
def after (hb : 2≤b) (u : Word b A) : Word b (A×A) where
  atTime n := (u.atTime n,u.atTime (n+1))
  child d s := (u.child d s.1,if d+1<b then u.child (d+1) s.1 else u.child 0 s.2)
  descend n d hd := by
    apply Prod.ext
    · exact u.descend n d hd
    · by_cases small : d+1<b
      · rw [ite_eq_left small]
        exact u.descend n (d+1) small
      · rw [ite_eq_right small,show n*b+d+1=(n+1)*b+0 by rw [Nat.succ_mul];omega]
        exact u.descend (n+1) 0 (by omega)

theorem next {f : Nat→Bool} (hb : 2≤b) (hf : Automatic b f) : Automatic b (fun n=>f (n+1)) := by
  obtain ⟨A,a,u,o,e⟩ := hf
  exact ⟨_,pairs a a,after hb u,fun s=>o s.2,fun n=>e (n+1)⟩

theorem gate {f g : Nat→Bool} (hf : Automatic b f) (hg : Automatic b g) (op : Bool→Bool→Bool) :
    Automatic b (fun n=>op (f n) (g n)) := by
  obtain ⟨A,a,u,x,ex⟩:=hf
  obtain ⟨B,c,v,y,ey⟩:=hg
  exact ⟨_,pairs a c,zip u v,fun s=>op (x s.1) (y s.2),fun n=>by
    change op (f n) (g n)=op (x (u.atTime n)) (y (v.atTime n))
    rw [ex n,ey n]⟩

open Rule30UniversalRadixAutomaticity

/-- A section state records a stream. Read in the opposite direction by
tracking the vector of all state outputs on the high digits seen so far. -/
theorem kernel_iff (hb : 2 ≤ b) {f : Nat → Bool} :
    HasFiniteRadixKernel b hb f ↔ Automatic b f := by
  constructor
  · rintro ⟨m,start,G,tr,base,step⟩
    let states : Roster (Fin (m+1)) := ⟨0,List.finRange _,List.mem_finRange⟩
    let w : Word b (Fin (m+1) → Bool) := {
      atTime := fun n s => G s n
      child := fun d v s => if h : d < b then v (tr s ⟨d,h⟩) else false
      descend := by
        intro n d hd
        funext s
        rw [Nat.mul_comm n b,dite_eq_left hd]
        exact step s ⟨d,hd⟩ n
    }
    exact ⟨_,maps states bools,w,fun v=>v start,fun n=>(base n).symm⟩
  · rintro ⟨A,a,u,o,h⟩
    let tab := (maps a bools).values
    let ix (g : A → Bool) : Fin tab.length :=
      Classical.choose (List.get_of_mem ((maps a bools).all g))
    have recover (g : A → Bool) : tab.get (ix g)=g :=
      Classical.choose_spec (List.get_of_mem ((maps a bools).all g))
    let read : Fin (tab.length+1) → A → Bool := Fin.cases o tab.get
    let tr (q : Fin (tab.length+1)) (d : Fin b) :=
      (ix (fun x => read q (u.child d.val x))).succ
    refine ⟨tab.length,0,(fun q n=>read q (u.atTime n)),tr,fun n=>(h n).symm,?_⟩
    intro s d n
    dsimp only
    rw [Nat.mul_comm b n,u.descend n d.val d.isLt]
    simp only [tr,read,Fin.cases_succ,recover]


/-- The strip transfer works for arbitrary initial conditions. -/
def Evolves (X : Nat → Int → Bool) : Prop :=
  ∀ n i, X (n+1) i = rule (X n (i-1)) (X n i) (X n (i+1))

namespace Strip
variable {X : Nat → Int → Bool} (evol : Evolves X)
include evol

theorem inverse (n : Nat) (i : Int) :
    xor (X (n+1) i) (X n i || X n (i+1)) = X n (i-1) := by
  rw [evol]
  simp [rule]

abbrev Interior (d : Nat) := Fin (d+1)→Bool

def memory (X : Nat → Int → Bool) (i : Int) (d n : Nat) : Interior d := fun k=>
  if k.val=0 then false else X n (i+k.val)

def getCell {d : Nat} (b c : Bool) (x : Interior d) (k : Nat) : Bool :=
  if k=0 then b else if h:k<d+1 then x ⟨k,h⟩ else c

def update {d : Nat} (b c : Bool) (x : Interior d) : Interior d := fun k=>
  if k.val=0 then false else
    rule (getCell b c x (k.val-1)) (getCell b c x k.val) (getCell b c x (k.val+1))

omit evol in
theorem read_cell (i : Int) (d n k : Nat) (bound : k≤d+1) :
    getCell (X n i) (X n (i+((d+1:Nat):Int))) (memory X i d n) k=X n (i+k) := by
  by_cases z:k=0
  · simp [z,getCell]
  by_cases inside:k<d+1
  · simp [getCell,memory,z,inside]
  · have eq:k=d+1:=by omega
    simp [getCell,eq]

theorem next_memory (i : Int) (d n : Nat) :
    update (X n i) (X n (i+((d+1:Nat):Int))) (memory X i d n)=memory X i d (n+1) := by
  funext k
  by_cases z:k.val=0
  · simp [memory,update,z]
  simp only [update,memory,z,↓reduceIte]
  rw [evol]
  change rule (getCell _ _ (memory X i d n) _) (getCell _ _ (memory X i d n) _)
    (getCell _ _ (memory X i d n) _) = rule _ _ _
  rw [read_cell _ _ _ _ (by omega),read_cell _ _ _ _ (by omega),read_cell _ _ _ _ (by omega)]
  congr 2 <;> omega

def Auto (X : Nat → Int → Bool) (b : Nat) (i : Int) := Automatic b (fun n=>X n i)

theorem left_automatic (hb : 2≤b) (i : Int) (hi : Auto X b i) (hr : Auto X b (i+1)) :
    Auto X b (i-1) := by
  have result:=gate (next hb hi) (gate hi hr (· || ·)) xor
  change Automatic b (fun n=>X n (i-1))
  simpa only [inverse evol] using result

/-- Two observed boundary words in one fixed radix determine every intermediate column in
that same radix by chronological finite-state composition. -/
theorem inside (i : Int) (d k : Nat) (bound : k≤d+1) (hl : Auto X b i)
    (hr : Auto X b (i+((d+1:Nat):Int))) : Auto X b (i+k) := by
  obtain ⟨A,a,u,l,lo⟩:=hl
  obtain ⟨B,c,v,r,hi⟩:=hr
  let pair:=zip u v
  let step (s:A×B) : Interior d → Interior d := update (l s.1) (r s.2)
  have actual (n : Nat) : foldTime pair step n (memory X i d 0)=memory X i d n := by
    induction n with
    | zero=>rfl
    | succ n ih=>
      change step (u.atTime n,v.atTime n) (foldTime pair step n (memory X i d 0))=_
      rw [ih];dsimp [step];rw [←lo,←hi,next_memory evol]
  let ix : Roster (Fin (d+1)) := ⟨0,List.finRange _,List.mem_finRange⟩
  let readout (s:A×B) (x:Interior d) := getCell (l s.1) (r s.2) x k
  have reader:=finite_scan (pairs a c) (maps ix bools) pair step readout (memory X i d 0)
  have eq (n : Nat) : readout (pair.atTime n) (foldTime pair step n (memory X i d 0)) =
      X n (i+k) := by
    rw [actual];dsimp [readout,pair,zip];rw [←lo,←hi,read_cell (X:=X) _ _ _ _ bound]
  change Automatic b (fun n=>X n (i+k))
  simpa only [eq] using reader

theorem west (hb : 2≤b) (i : Int) (d : Nat) (a : Auto X b i) (c : Auto X b (i+1)) :
    Auto X b (i-(d:Int)) := by
  have pair (k : Nat) : Auto X b (i-(k:Int)) ∧ Auto X b ((i-(k:Int))+1) := by
    induction k with
    | zero=>simpa using And.intro a c
    | succ k ih=>
      have prev:=left_automatic evol hb _ ih.1 ih.2
      have eq:i-((k+1:Nat):Int)=i-(k:Int)-1:=by omega
      rw [eq];exact ⟨prev,by simpa using ih.1⟩
  exact (pair d).1

/-- Two distinct b-automatic physical columns force b-automaticity at every site up to the
rightmost observation, without any assumption on which side of the seed it lies. -/
theorem western_half (hb : 2≤b) {i j x : Int} (ordered : i<j) (hx : x≤j)
    (a : Auto X b i) (c : Auto X b j) : Auto X b x := by
  let d:=(j-i-1).toNat
  have edge:i+((d+1:Nat):Int)=j:=by dsimp [d];omega
  have c':Auto X b (i+((d+1:Nat):Int)):=edge ▸ c
  by_cases east:i≤x
  · have mid:=inside evol i d (x-i).toNat (by dsimp [d];omega) a c'
    rwa [show i+((x-i).toNat:Int)=x by omega] at mid
  · have second:=inside evol i d 1 (by omega) a c'
    have result:=west evol hb i (i-x).toNat a (by simpa using second)
    rwa [show i-((i-x).toNat:Int)=x by omega] at result

end Strip

/-- Uniform in the initial row and in the separation of the endpoints. -/
theorem columns {X : Nat → Int → Bool} (evol : Evolves X) (hb : 2 ≤ b)
    {i j x : Int} (ij : i < j) (hx : x ≤ j)
    (hi : HasFiniteRadixKernel b hb (fun t => X t i))
    (hj : HasFiniteRadixKernel b hb (fun t => X t j)) :
    HasFiniteRadixKernel b hb (fun t => X t x) :=
  (kernel_iff hb).mpr
    (Strip.western_half evol hb ij hx ((kernel_iff hb).mp hi) ((kernel_iff hb).mp hj))

/-- Every individual site up through j is automatic in the same radix.
The finite state space may depend on the site. -/
theorem singleton_columns (hb : 2 ≤ b) {i j x : Int} (ij : i < j) (hx : x ≤ j)
    (hi : HasFiniteRadixKernel b hb (fun t => cell t i))
    (hj : HasFiniteRadixKernel b hb (fun t => cell t j)) :
    HasFiniteRadixKernel b hb (fun t => cell t x) :=
  columns (X:=cell) (fun _ _ => rfl) hb ij hx hi hj

open Rule30TwoKernelCartier

/-- Use Boolean digit labels for the two sections of a binary kernel. -/
theorem cartier_of_binary_kernel {f : Nat → Bool}
    (h : HasFiniteRadixKernel 2 (by decide) f) : HasFiniteCartierClosure f := by
  obtain ⟨m, start, G, tr, base, step⟩ := h
  let digit (d : Bool) : Fin 2 := if d then 1 else 0
  refine ⟨m, start, G, fun s d => tr s (digit d), base, ?_⟩
  intro s d n
  cases d
  · exact step s 0 n
  · exact step s 1 n

/-- A finite binary kernel yields a one-tape machine computing `f n` in `bitLen n + 1` steps. -/
theorem computes_of_hasFiniteRadixKernel {f : Nat → Bool}
    (h : HasFiniteRadixKernel 2 (by decide) f) :
    ∃ M : Machine, M.s = 0 ∧ Computes M f (fun n => bitLen n + 1) := by
  obtain ⟨A, hA⟩ := (cobham_lsb_automatic_iff_finite_two_kernel f).1.mpr (cartier_of_binary_kernel h)
  refine ⟨lsbAutoMachine A, rfl, ?_⟩
  have hcomp := lsb_automaton_turing_compiler_and_strict_separation.1 A
  rw [show A.eval = f from funext hA] at hcomp
  exact hcomp

/-- The singleton center can be read in one binary scan, even for 0 < i < j.
The final step reads the blank, which is the first symbol at time zero. -/
theorem center_scan {i j : Int} (ij : i < j) (reach : 0 ≤ j)
    (hi : HasFiniteRadixKernel 2 (by decide) (fun t => cell t i))
    (hj : HasFiniteRadixKernel 2 (by decide) (fun t => cell t j)) :
    ∃ M : Machine, M.s = 0 ∧ Computes M center (fun n => bitLen n + 1) :=
  computes_of_hasFiniteRadixKernel (singleton_columns (by decide) ij reach hi hj)

/-- For every initial row, two separated base-b readers suffice for any fixed site x ≤ j. -/
theorem automatic_columns {X : Nat → Int → Bool} (evol : Evolves X) (hb : 2 ≤ b)
    {i j x : Int} (ij : i < j) (hx : x ≤ j)
    (hi : IsRadixAutomatic b hb (fun t => X t i))
    (hj : IsRadixAutomatic b hb (fun t => X t j)) :
    IsRadixAutomatic b hb (fun t => X t x) := by
  have reader (f : Nat → Bool) := (finite_radix_kernel_characterization_for_all_bases b hb f).1
  exact (reader _).mpr (columns evol hb ij hx ((reader _).mp hi) ((reader _).mp hj))

/-- Even when both readers are strictly east, the induced center reader
can use the binary short-division compiler on the original tape. -/
theorem center_machine (hb : 2 ≤ b) {i j : Int} (ij : i < j) (reach : 0 ≤ j)
    (hi : IsRadixAutomatic b hb (fun t => cell t i))
    (hj : IsRadixAutomatic b hb (fun t => cell t j)) :
    ∃ M : Machine, M.s = 0 ∧ Computes M center
      (fun n => (2 * bitLenUr n + 2) * (bitLenUr n + 1) + 1) := by
  have mid : IsRadixAutomatic b hb center :=
    automatic_columns (X:=cell) (fun _ _=>rfl) hb ij reach hi hj
  obtain ⟨A,hA⟩:=mid
  obtain ⟨size,ok⟩:=in_place_binary_short_division_radix_compiler hb A
  rw [show A.eval hb = center from funext hA] at ok
  exact ⟨_,size,ok⟩

/-- The weakest reference lower bound suffices. Each radix is tested
separately and the two readers have to use that same radix. -/
theorem isolated_radix (hard : Problem3Robust) (hb : 2 ≤ b)
    {i j : Int} (reach : 0 ≤ j)
    (hi : IsRadixAutomatic b hb (fun t => cell t i))
    (hj : IsRadixAutomatic b hb (fun t => cell t j)) : i = j := by
  have no := (problem3_hierarchy_excludes_all_radix_automatic_and_kernels.1 hard b hb).1
  rcases Int.lt_trichotomy i j with lt|eq|gt
  · exact False.elim (no (automatic_columns (X:=cell) (fun _ _=>rfl) hb lt reach hi hj))
  · exact eq
  · exact False.elim (no (automatic_columns (X:=cell) (fun _ _=>rfl) hb gt
      (x:=0) (by omega) hj hi))

end Ruliology.CellularAutomata.Rule30AutomaticColumns
