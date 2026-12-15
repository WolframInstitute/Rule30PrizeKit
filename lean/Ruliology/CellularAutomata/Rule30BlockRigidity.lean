module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Equal-scale binary block emulations of Rule 30

If N cells encode one bit and N steps implement one step of an elementary
rule, then for N > 1 that rule is 240, 15, 60 or 195. In particular Rule 30
does not emulate itself, Rule 90 or Rule 150 in this sense.

We use the full-line equation of Cappallo and Claude, Rule30Emulation
(PR 616), rather than a search on block widths. A right input that matters
forces persistent common black sites, preventing a periodic collision that
every such binary rule admits. No claim is made about the singleton center.

Trevor Cappallo and OpenAI Codex, following Hudcová and Mikolov (2021).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30BlockRigidity

open Rule30Jen (rule)
open Rule30Realization (evol)

abbrev Row := Int → Bool
abbrev Local := Bool → Bool → Bool → Bool

def tick (g : Local) (x : Row) (j : Int) := g (x (j-1)) (x j) (x (j+1))

/-- Two distinct words, read from the west. Only indices below N are used.
The equality at time N is the usual E ∘ G = F^N ∘ E on all binary rows. -/
structure Code (N : Nat) (g : Local) where
  bit : Bool → Nat → Bool
  different : ∃ p, p < N ∧ bit false p ≠ bit true p
  tile : Row → Row
  read : ∀ x j i, i < N → tile x ((N:Int)*j+i) = bit (x j) i
  step : ∀ x, evol (tile x) N = tile (tick g x)

def Emulates (N : Nat) (g : Local) := Nonempty (Code N g)

variable {N : Nat} {g : Local}

private theorem cover (pos : 0 < N) (z : Int) :
    ∃ (j : Int) (i : Nat), i < N ∧ z = (N:Int)*j+i := by
  have h := Int.emod_nonneg z (show (N:Int) ≠ 0 by omega)
  have t := Int.emod_lt_of_pos z (show (0:Int) < N by omega)
  have e := Int.mul_ediv_add_emod z N
  exact ⟨z/N,(z%N).toNat,by omega,by omega⟩

private theorem read_eq (C : Code N g) {p : Nat} (h : C.bit false p ≠ C.bit true p)
    {a b : Bool} (eq : C.bit a p = C.bit b p) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem untile (C : Code N g) {x y : Row} (h : C.tile x = C.tile y) :
    x = y := by
  obtain ⟨p,hp,hd⟩ := C.different
  funext j
  apply read_eq C hd
  rw [←C.read x j p hp,←C.read y j p hp,h]

private theorem invert (x : Row) (t : Nat) (i : Int) :
    evol x t (i-1) = xor (evol x (t+1) i) (evol x t i || evol x t (i+1)) := by
  rw [evol]
  cases evol x t (i-1) <;> cases evol x t i <;> cases evol x t (i+1) <;> rfl

/-- A last difference moves one site east at every tick. -/
private theorem east {x y : Row} (b : Int) (hd : x b ≠ y b)
    (he : ∀ i > b, x i = y i) (t : Nat) :
    evol x t (b+t) ≠ evol y t (b+t) ∧
      ∀ i > b+t, evol x t i = evol y t i := by
  induction t with
  | zero => simpa [evol] using And.intro hd he
  | succ t ih =>
    constructor
    · intro h
      have h' := invert x t (b+↑(t+1 : Nat))
      rw [h,ih.2 (b+↑(t+1 : Nat)) (by omega),ih.2 (b+↑(t+1 : Nat)+1) (by omega),←invert,
        show b+↑(t+1 : Nat)-1 = b+t by omega] at h'
      exact ih.1 h'
    intro i hi
    rw [evol,evol,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)]

private theorem minimum {Q : Nat → Prop} {n : Nat} (h : Q n) :
    ∃ p, Q p ∧ ∀ i < p, ¬ Q i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ i < n, Q i
    · obtain ⟨i,hi,hei⟩ := e
      exact ih i hi hei
    exact ⟨n,h,fun i hi b => e ⟨i,hi,b⟩⟩

private theorem last_bit (C : Code N g) :
    ∃ p, p < N ∧ C.bit false p ≠ C.bit true p ∧
      ∀ i, p < i → i < N → C.bit false i = C.bit true i := by
  obtain ⟨p,hp,ne⟩ := C.different
  obtain ⟨d,⟨hd,h⟩,first⟩ := minimum (Q:=fun k => k < N ∧
    C.bit false (N-1-k) ≠ C.bit true (N-1-k)) (n:=N-1-p)
      ⟨by omega,by simpa [show N-1-(N-1-p)=p by omega] using ne⟩
  refine ⟨N-1-d,by omega,h,?_⟩
  intro i hi hn
  apply Classical.byContradiction
  intro diff
  exact first (N-1-i) (by omega) ⟨by omega,by simpa [show N-1-(N-1-i)=i by omega] using diff⟩

/-- The previously known left-input condition, here obtained directly on rows. -/
theorem left_permutive (em : Emulates N g) (a b : Bool) :
    g false a b ≠ g true a b := by
  obtain ⟨C⟩ := em
  obtain ⟨p,hp,diff,last⟩ := last_bit C
  let row := fun (l : Bool) (j : Int) => if j = 0 then l else if j = 1 then a else b
  have init : C.tile (row false) p ≠ C.tile (row true) p := by
    simpa [row] using (show C.tile (row false) ((N:Int)*0+p) ≠
      C.tile (row true) ((N:Int)*0+p) by rw [C.read _ _ _ hp,C.read _ _ _ hp]; exact diff)
  have tail : ∀ z > (p:Int), C.tile (row false) z = C.tile (row true) z := by
    intro z hz
    obtain ⟨j,i,hi,rfl⟩ := cover (by omega : 0 < N) z
    rw [C.read _ _ _ hi,C.read _ _ _ hi]
    by_cases h : j = 0
    · subst j
      rw [Int.mul_zero] at hz
      exact last i (by omega) hi
    simp [row,h]
  have meet := (east p init tail N).1
  rw [C.step,C.step,show (p:Int)+N = (N:Int)*1+p by omega,C.read _ _ _ hp,
    C.read _ _ _ hp] at meet
  change C.bit (g false a b) p ≠ C.bit (g true a b) p at meet
  exact fun e => meet (congrArg (fun v => C.bit v p) e)

private theorem perm (C : Code N g) (l a b : Bool) :
    g (!l) a b = !(g l a b) := by
  have e := left_permutive ⟨C⟩ a b
  cases l <;> simp only [Bool.not_false,Bool.not_true] <;> revert e <;> cases g false a b <;> cases g true a b <;> decide

/-- Follow a left-moving difference at speed one. A black immediately to
its west on any earlier date would have destroyed the difference. -/
private theorem passage {x y : Row} {z : Int} (shared : ∀ i < z, x i = y i)
    {t : Nat} (diff : evol x t (z-t) ≠ evol y t (z-t)) :
    ∀ k < t, evol x k (z-k-1) = false := by
  have agree : ∀ k : Nat, ∀ i < z-k, evol x k i = evol y k i := by
    intro k
    induction k with
    | zero => simpa [evol] using shared
    | succ k ih =>
      intro i hi
      rw [evol,evol,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
  induction t with
  | zero => intro k hk; omega
  | succ t ih =>
    rw [show z-↑(t+1 : Nat) = z-t-1 by omega,evol,evol,
      agree t _ (by omega),agree t _ (by omega),show z-t-1+1 = z-t by omega] at diff
    have next : evol x t (z-t) ≠ evol y t (z-t) := by
      intro h
      exact diff (by rw [h])
    intro k hk
    by_cases h : k < t
    · exact ih next k h
    have : k=t := by omega
    subst k
    rw [agree t _ (by omega)]
    cases e : evol y t (z-t-1) with
    | false => rfl
    | true => exact False.elim (diff (by simp [rule,e]))

private theorem carry {x : Row} {z : Int}
    (pass : ∀ k < N, evol x k (z-k-1) = false) {t : Nat} (ht : t ≤ N)
    (start : x (z+1) = true ∨ (0 < t ∧ x z = true)) :
    evol x t (z+1-t) = true := by
  induction t with
  | zero => simpa [evol] using start
  | succ t ih =>
    rw [show z+1-↑(t+1 : Nat) = z-t by omega,evol,pass t (by omega)]
    cases t with
    | zero =>
      simp only [evol,Int.natCast_zero,Int.sub_zero,rule]
      rcases start with a | ⟨_,a⟩ <;> simp [a]
    | succ t =>
      have h := ih (by omega) (by
        rcases start with a | ⟨_,a⟩
        · exact Or.inl a
        exact Or.inr ⟨by omega,a⟩)
      rw [show z-↑(t+1 : Nat)+1 = z+1-↑(t+1 : Nat) by omega,h]
      simp [rule]

private theorem pass_code (C : Code N g) {p : Nat} (hp : p < N)
    (diff : C.bit false p ≠ C.bit true p)
    (first : ∀ i < p, C.bit false i = C.bit true i)
    {a : Bool} (sens : g false a false ≠ g false a true)
    (x : Row) (j : Int) (ha : x (j-1) = a) :
    ∀ t < N, evol (C.tile x) t ((N:Int)*j+p-t-1) = false := by
  let y : Row := fun i => if i = j then !(x i) else x i
  apply passage (y:=C.tile y)
  · intro z hz
    obtain ⟨k,i,hi,rfl⟩ := cover (by omega : 0 < N) z
    rw [C.read _ _ _ hi,C.read _ _ _ hi]
    by_cases h : k = j
    · subst k
      have e := first i (by omega)
      simp only [y,ite_true]
      cases x j <;> simp [e]
    simp [y,h]
  rw [C.step,C.step,show (N:Int)*j+p-N = N*(j-1)+↑p by rw [Int.mul_sub,Int.mul_one];omega,
    C.read _ _ _ hp,C.read _ _ _ hp]
  intro e
  have f := read_eq C diff e
  simp only [tick,y,show j-1-1 ≠ j by omega,show j-1 ≠ j by omega,
    show j-1+1 = j by omega,ite_false,ite_true,ha] at f
  have e : ∀ l, g l a false ≠ g l a true := by
    intro l
    cases l
    · exact sens
    have h1 := perm C false a false
    have h2 := perm C false a true
    simp only [Bool.not_false] at h1 h2
    rw [h1,h2]
    revert sens
    cases g false a false <;> cases g false a true <;> decide
  cases hx : x j
  · rw [hx,Bool.not_false] at f
    exact e _ f
  · rw [hx,Bool.not_true] at f
    exact e _ f.symm

/-- A driven mark is forced even when the first different bit is the last
in its block. Then the mark lands at the next block's common first bit. -/
private theorem forced (C : Code N g) (wide : 1 < N) {p : Nat} (hp : p < N)
    (diff : C.bit false p ≠ C.bit true p)
    (first : ∀ i < p, C.bit false i = C.bit true i)
    {a : Bool} (sens : g false a false ≠ g false a true) (x : Row) (j : Int) :
    C.tile x ((N:Int)*j+p+1) = true := by
  obtain ⟨b,hb⟩ : ∃ b, C.bit b p = true := by
    cases h : C.bit false p with
    | true => exact ⟨false,h⟩
    | false =>
      exact ⟨true,by cases e : C.bit true p <;> simp_all⟩
  let test := fun (l : Bool) (i : Int) => if i = -2 then l else if i = -1 then a else b
  have mark : ∀ l, C.tile (tick g (test l)) (↑p+1-N) = true := by
    intro l
    have gate := pass_code C hp diff first sens (test l) 0 rfl
    have init : C.tile (test l) ((N:Int)*0+p) = true := by
      rw [C.read _ _ _ hp]
      exact hb
    have h := carry gate (Nat.le_refl N) (Or.inr ⟨by omega,init⟩)
    simpa only [C.step,Int.mul_zero,Int.zero_add] using h
  by_cases inside : p+1 < N
  · have m : ∀ l, C.bit (g l a b) (p+1) = true := by
      intro l
      have h := mark l
      rw [show (p:Int)+1-N = N*(-1)+↑(p+1 : Nat) by omega,C.read _ _ _ inside] at h
      exact h
    rw [show (N:Int)*j+p+1 = N*j+↑(p+1 : Nat) by omega,C.read _ _ _ inside]
    have e := left_permutive ⟨C⟩ a b
    have h0 := m false
    have h1 := m true
    revert e h0 h1
    cases g false a b <;> cases g true a b <;> cases x j <;> simp <;> exact fun h _ => h
  have zero : 0 < N := by omega
  have bits : ∀ v, C.bit v 0 = C.bit false 0 := by
    intro v
    cases v
    · rfl
    exact (first 0 (by omega)).symm
  have e := mark false
  rw [show (p:Int)+1-N = N*(0:Int)+↑(0:Nat) by omega,C.read _ _ _ zero,bits] at e
  rw [show (N:Int)*j+p+1 = N*(j+1)+↑(0:Nat) by rw [Int.mul_add,Int.mul_one];omega,
    C.read _ _ _ zero,bits,e]

def Common (x y : Row) (a : Bool) : Prop :=
  ∀ i : Int, ∃ j ≥ i, x j = a ∧ y j = a

/-- A shared black bit recovers the bit to its west. Equal successors
and unbounded common black sites determine the whole predecessor. -/
theorem common_black {x y : Row} {t : Nat}
    (eq : evol x (t+1) = evol y (t+1))
    (marks : Common (evol x t) (evol y t) true) : evol x t = evol y t := by
  funext i
  obtain ⟨j,hi,bx,by'⟩ := marks i
  have both : ∀ d : Nat, evol x t (j-d) = evol y t (j-d) ∧
      evol x t (j-d-1) = evol y t (j-d-1) := by
    intro d
    induction d with
    | zero =>
      simp only [Int.natCast_zero,Int.sub_zero]
      refine ⟨bx.trans by'.symm,?_⟩
      rw [invert,invert y,eq,bx,by']
      simp
    | succ d ih =>
      rw [show j-↑(d+1 : Nat) = j-d-1 by omega]
      refine ⟨ih.2,?_⟩
      rw [invert,invert y,eq,ih.2,show j-d-1+1 = j-d by omega,ih.1]
  simpa only [show j-↑(j-i).toNat = i by omega] using (both (j-i).toNat).1

private theorem lift_collision (C : Code N g) (wide : 1 < N) {a : Bool}
    (sens : g false a false ≠ g false a true) {x y : Row}
    (marks : Common x y a) (eq : tick g x = tick g y) : x = y := by
  obtain ⟨i,hi,ne⟩ := C.different
  obtain ⟨p,diff,sm⟩ := minimum (Q:=fun k => C.bit false k ≠ C.bit true k) (n:=i) ne
  have hp : p < N := by
    by_cases e : i < p
    · exact False.elim (sm i e ne)
    omega
  have first : ∀ k < p, C.bit false k = C.bit true k :=
    fun k hk => Classical.byContradiction (sm k hk)
  have keep (v : Row) (j : Int) (hv : v (j-1) = a) (t : Nat) (ht : t ≤ N) :
      evol (C.tile v) t ((N:Int)*j+p+1-t) = true :=
    carry (pass_code C hp diff first sens v j hv) ht
      (Or.inl (forced C wide hp diff first sens v j))
  have back : ∀ t, t ≤ N → evol (C.tile x) t = evol (C.tile y) t → C.tile x = C.tile y := by
    intro t
    induction t with
    | zero => intro _ h; exact funext fun i => congrFun h i
    | succ t ih =>
      intro ht h
      apply ih (by omega)
      apply common_black h
      intro b
      obtain ⟨r,hr,hx,hy⟩ := marks (max 0 (b+t))
      have big := Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ N by omega)
        (show 0 ≤ r+1 by omega)
      rw [Int.one_mul] at big
      refine ⟨(N:Int)*(r+1)+p+1-t,by omega,?_,?_⟩
      · exact keep x (r+1) (by simpa using hx) t (by omega)
      · exact keep y (r+1) (by simpa using hy) t (by omega)
  exact untile C (back N (Nat.le_refl N) (by rw [C.step,C.step,eq]))

private theorem opposite {v w : Bool} (h : v ≠ w) : w = !v := by
  revert h
  cases v <;> cases w <;> decide

/-- In both cases the two symbolic rows agree at multiples of the
period, and both successors are constant. -/
private theorem short_collision (C : Code N g) (a : Bool)
    (sens : g false a false ≠ g false a true) :
    ∃ x y, Common x y a ∧ tick g x = tick g y ∧ x ≠ y := by
  have right : g a a (!a) = !(g a a a) := by
    cases a
    · exact opposite sens
    · have p := perm C false true false
      have q := perm C false true true
      simp only [Bool.not_false] at p q
      rw [Bool.not_true,p,q,opposite sens,Bool.not_not]
  have left := perm C a a a
  by_cases same : g a (!a) a = g a a a
  · let x : Row := fun _ => a
    let y : Row := fun i => if i%2 = 0 then a else !a
    have ends : g (!a) a (!a) = g a a a := by rw [perm C,right,Bool.not_not]
    refine ⟨x,y,?_,?_,?_⟩
    · intro i
      refine ⟨2*max 0 i,by omega,rfl,?_⟩
      simp [y]
    · funext i
      by_cases e : i%2 = 0
      · simp only [tick,x,y,e,show (i-1)%2 ≠ 0 by omega,show (i+1)%2 ≠ 0 by omega,
          ite_true,ite_false,ends]
      simp only [tick,x,y,e,show (i-1)%2 = 0 by omega,show (i+1)%2 = 0 by omega,
        ite_true,ite_false,same]
    · intro eq
      have h : a = !a := congrFun eq 1
      cases a <;> contradiction
  · let x : Row := fun i => if i%3 = 2 then !a else a
    let y : Row := fun i => x (i+1)
    have middle := opposite (Ne.symm same)
    have out : ∀ i, tick g x i = !(g a a a) := by
      intro i
      by_cases e : i%3 = 2
      · simp only [tick,x,e,show (i-1)%3 ≠ 2 by omega,show (i+1)%3 ≠ 2 by omega,
          ite_true,ite_false,middle]
      by_cases f : (i-1)%3 = 2
      · simp only [tick,x,e,f,show (i+1)%3 ≠ 2 by omega,ite_true,ite_false,left]
      simp only [tick,x,e,f,show (i+1)%3 = 2 by omega,ite_true,ite_false,right]
    refine ⟨x,y,?_,?_,?_⟩
    · intro i
      let j := 3*max 0 i
      have h0 : j%3 ≠ 2 := by unfold j; omega
      have h1 : (j+1)%3 ≠ 2 := by unfold j; omega
      exact ⟨j,by unfold j; omega,by simp [x,h0],by simp [y,x,h1]⟩
    · funext i
      rw [out]
      unfold tick y
      rw [show i-1+1 = i+1-1 by omega]
      exact (out (i+1)).symm
    · intro eq
      have h : a = !a := congrFun eq 1
      cases a <;> contradiction

/-- In equal-scale binary block emulations the right symbol is inessential. -/
theorem no_right_input (wide : 1 < N) (em : Emulates N g) (l a : Bool) :
    g l a false = g l a true := by
  obtain ⟨C⟩ := em
  have base : g false a false = g false a true := by
    apply Classical.byContradiction
    intro sens
    obtain ⟨x,y,marks,eq,ne⟩ := short_collision C a sens
    exact ne (lift_collision C wide sens marks eq)
  cases l
  · exact base
  · have h := perm C false a false
    have k := perm C false a true
    simp only [Bool.not_false] at h k
    rw [h,k,base]

/-- In Wolfram numbering these four rules are 240, 15, 60 and 195.
This is a necessary condition. -/
theorem four_candidates (wide : 1 < N) (em : Emulates N g) :
    g = (fun l _ _ => l) ∨ g = (fun l _ _ => !l) ∨
    g = (fun l m _ => xor l m) ∨ g = (fun l m _ => !(xor l m)) := by
  have form : ∀ l m r, g l m r = xor l (g false m false) := by
    intro l m r
    have eq : g l m r = g l m false := by
      cases r
      · rfl
      exact (no_right_input wide em l m).symm
    rw [eq]
    cases l
    · simp
    · rw [opposite (left_permutive em m false)]
      simp
  cases h0 : g false false false <;> cases h1 : g false true false
  · left
    funext l m r
    rw [form]
    cases m <;> simp [h0,h1]
  · right; right; left
    funext l m r
    rw [form]
    cases m <;> simp [h0,h1]
  · right; right; right
    funext l m r
    rw [form]
    cases m <;> cases l <;> simp [h0,h1]
  · right; left
    funext l m r
    rw [form]
    cases m <;> simp [h0,h1]

theorem no_self (wide : 1 < N) : ¬Emulates N rule := by
  intro h
  have e : false = true := no_right_input wide h false false
  contradiction

theorem no_rule90 (wide : 1 < N) : ¬Emulates N (fun l _ r => xor l r) := by
  intro h
  have e : false = true := no_right_input wide h false false
  contradiction

theorem no_rule150 (wide : 1 < N) : ¬Emulates N (fun l m r => xor (xor l m) r) := by
  intro h
  have e : false = true := no_right_input wide h false false
  contradiction

end Ruliology.CellularAutomata.Rule30BlockRigidity
