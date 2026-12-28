module
public import Ruliology.CellularAutomata.Rule30FiniteStrips
public import Ruliology.CellularAutomata.Rule30FastImage

/-! A six-cell strip can be followed under arbitrary exterior inputs.
A pass optionally certifies identical masked outputs on two traversals. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Mixed1011
open Rule30Realization Rule30FiniteStrips Rule30FastImage Rule30FiniteMaskedJen
abbrev Word := List Bool

def reads (x : Int → Bool) (i : Int) (t : Nat) (w : Word) :=
  ∀ j, j < w.length → evol x (t+j) i = w.getD j false

def sees (x : Int → Bool) (i : Int) (t S : Nat) :=
  ∃ r, Enc x 6 t i r ∧ S.testBit r = true

def Pass (sync : Bool) (X Y : Nat) (w : Word) : Prop :=
  ∀ (x : Int → Bool) (i : Int) (t : Nat), reads x i t w → sees x i t X →
    sees x i (t+w.length) Y ∧
    (sync = true → ∀ u, reads x i u w → sees x i u X →
      ∀ j, j < w.length → orCol x i (t+j) = orCol x i (u+j))

theorem splitRead {x i t} {a b : Word} (h : reads x i t (a++b)) :
    reads x i t a ∧ reads x i (t+a.length) b := by
  constructor
  · intro j hj
    rw [h j (by simp;omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hj]
  · intro j hj
    rw [Nat.add_assoc,h _ (by simp;omega)]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

theorem Pass.join {s X Y Z} {a b : Word} (f : Pass s X Y a) (g : Pass s Y Z b) :
    Pass s X Z (a++b) := by
  intro x i t h ht
  obtain ⟨ha,hb⟩ := splitRead h
  obtain ⟨mid,p⟩ := f x i t ha ht
  obtain ⟨en,q⟩ := g x i _ hb mid
  rw [List.length_append,← Nat.add_assoc]
  refine ⟨en,?_⟩
  intro hs u hu su j hj
  obtain ⟨ua,ub⟩ := splitRead hu
  by_cases e : j<a.length
  · exact p hs u ua su j e
  · have v := q hs _ ub (f x i u ua su).1 (j-a.length) (by omega)
    rwa [Nat.add_assoc,Nat.add_assoc u, Nat.add_sub_of_le (by omega : a.length ≤ j)] at v

def sub (X Y : Nat) := X &&& Y == X
theorem incl {X Y r : Nat} (e : sub X Y = true) (h : X.testBit r = true) : Y.testBit r = true := by
  have a : X &&& Y = X := eq_of_beq e
  have := congrArg (fun z : Nat => z.testBit r) a
  simpa [Nat.testBit_and,h] using this

theorem weaken {x i t X Y} (e : sub X Y = true) (h : sees x i t X) : sees x i t Y := by
  obtain ⟨r,v,a⟩ := h
  exact ⟨r,v,incl e a⟩

def constantBit (X : Nat) : Bool :=
  sub X (bm 0 6) || (X &&& bm 0 6 == 0)

theorem same {X : Nat} (h : constantBit X = true) {x i t u}
    (a : sees x i t X) (b : sees x i u X) : evol x t (i+1) = evol x u (i+1) := by
  obtain ⟨r,e,hr⟩ := a
  obtain ⟨s,f,hs⟩ := b
  have v := e.2 0 (by decide)
  have w := f.2 0 (by decide)
  have rr := e.1
  have ss := f.1
  simp only [Int.natCast_zero,Int.add_zero] at v w
  rcases Bool.or_eq_true_iff.mp h with l|l
  · have ra := incl l hr
    have sa := incl l hs
    simp [testBit_bm,rr,ss,v,w] at ra sa
    exact ra.trans sa.symm
  · have z : X &&& bm 0 6 = 0 := eq_of_beq l
    have ra := congrArg (fun n : Nat => n.testBit r) z
    have sa := congrArg (fun n : Nat => n.testBit s) z
    simp [Nat.testBit_and,testBit_bm,rr,ss,hr,hs,v,w] at ra sa
    exact ra.trans sa.symm

def check (s : Bool) (X Y : Nat) : Word → Bool
  | [] => sub X Y
  | c::w => (!s || c || constantBit X) && check s (fimage 6 c X) Y w

theorem checked {s X Y} {w : Word} (h : check s X Y w = true) : Pass s X Y w := by
  induction w generalizing X with
  | nil =>
    intro x i t _ ht
    exact ⟨weaken h ht, by simp⟩
  | cons c w ih =>
    simp only [check,Bool.and_eq_true] at h
    have step : Pass s X (fimage 6 c X) [c] := by
      intro x i t ht a
      have e : evol x t i = c := by simpa using ht 0 (by simp)
      constructor
      · obtain ⟨r,v,z⟩ := a
        have next := enc_step v
        rw [e] at next
        exact ⟨_, next, fimage_mem v.1 z _⟩
      · intro hs u hu b j hj
        have eu : evol x u i = c := by simpa using hu 0 (by simp)
        have je : j=0 := by simpa using hj
        subst j
        cases c
        · have cc : constantBit X = true := by simpa [hs] using h.1
          simp [orCol,e,eu,same cc a b]
        · simp [orCol,e,eu]
    exact step.join (ih h.2)

theorem repeatPass {s X c} (h : Pass s X X [c]) (n : Nat) :
    Pass s X X (List.replicate n c) := by
  induction n with
  | zero => apply checked; simp [check,sub]
  | succ n ih => rw [List.replicate_succ]; exact h.join ih

end Ruliology.CellularAutomata.Rule30Mixed1011
