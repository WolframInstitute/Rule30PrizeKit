module

public import Ruliology.CellularAutomata.Rule30Jen

/-! A pair of temporally periodic windows next to a Rule 30 west determines
a doubly periodic Rule 30 carpet on an explicit interval of its initial row. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenWindow.Carpet

open Ruliology.CellularAutomata.Rule30Jen (rule pigeonhole)

abbrev History := Nat → Int → Bool

def West (h : History) : Prop :=
  ∀ t i, i ≤ 0 → h (t+1) i = rule (h t (i-1)) (h t i) (h t (i+1))

def Window (h : History) (i : Int) (a b p : Nat) : Prop :=
  ∀ t, a ≤ t → t+p < b → h (t+p) i = h t i

private def columns {p : Nat} (hp : 0 < p) (east centre : Fin p → Bool) :
    Nat → Fin p → Bool
  | 0 => east
  | 1 => centre
  | d+2 => fun r => xor (columns hp east centre (d+1) ⟨(r.val+1)%p,Nat.mod_lt _ hp⟩)
               (columns hp east centre (d+1) r || columns hp east centre d r)

private theorem residual {h : History} {i : Int} {a b p : Nat} (hp : 0 < p)
    (hw : Window h i a b p) (u : Nat) (hu : a+u < b) :
    h (a+u%p) i = h (a+u) i := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases small : u < p
    · rw [Nat.mod_eq_of_lt small]
    · have back := ih (u-p) (by omega) (by omega)
      rw [Nat.mod_eq_sub_mod (by omega : p ≤ u), back]
      exact (by simpa [show a+(u-p)+p = a+u by omega] using
        (hw (a+(u-p)) (by omega) (by omega)).symm)

private theorem agrees {h : History} (west : West h) {a b p : Nat} (hp : 0 < p)
    (e : Window h 1 a b p) (c : Window h 0 a b p) :
    let f := columns hp (fun r => h (a+r.val) 1) (fun r => h (a+r.val) 0)
    ∀ d u : Nat, a+u+d < b → f d ⟨u%p,Nat.mod_lt _ hp⟩ = h (a+u) (1-(d : Int)) := by
  dsimp only
  intro d
  induction d using Nat.strongRecOn with
  | ind d ind =>
   match d with
   | 0 => intro u hu; simpa [columns] using residual hp e u (by omega)
   | 1 => intro u hu; simpa [columns] using residual hp c u (by omega)
   | d+2 =>
    have ih := ind d (by omega)
    have jh := ind (d+1) (by omega)
    intro u hu
    dsimp only [columns]
    have shift : (u%p+1)%p = (u+1)%p := Nat.mod_add_mod _ _ _
    simp only [shift, jh (u+1) (by omega), jh u (by omega), ih u (by omega)]
    have step := west (a+u) (1-((d+1 : Nat) : Int)) (by omega)
    rw [show a+(u+1) = a+u+1 by omega, step]
    have e1 : 1-((d+1 : Nat) : Int)-1 = 1-((d+2 : Nat) : Int) := by omega
    have e2 : 1-((d+1 : Nat) : Int)+1 = 1-(d : Int) := by omega
    simp only [e1,e2,rule,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

private theorem cycle {p : Nat} (hp : 0 < p) (east centre : Fin p → Bool) :
    let f := columns hp east centre
    ∃ m q : Nat, 0 < q ∧ m+q ≤ 2^(2*p) ∧ ∀ n, f (m+n+q) = f (m+n) := by
  let f := columns hp east centre
  let word (d : Nat) := List.ofFn fun r : Fin (2*p) =>
    if h : r.val < p then f d ⟨r.val,h⟩ else f (d+1) ⟨r.val-p,by omega⟩
  obtain ⟨m,n,lt,le,eq⟩ := pigeonhole (2*p) word (by simp [word])
  have e0 : f m = f n := by
    funext r
    have hh := congrArg (fun l : List Bool => l[r.val]?) eq
    simpa [word,List.getElem?_ofFn, r.isLt, show r.val < 2*p by omega] using hh
  have e1 : f (m+1) = f (n+1) := by
    funext r
    have hh := congrArg (fun l : List Bool => l[p+r.val]?) eq
    simpa [word,List.getElem?_ofFn,show p+r.val < 2*p by omega,
      show ¬p+r.val < p by omega] using hh
  have onward (u : Nat) : f (m+u) = f (n+u) ∧ f (m+u+1) = f (n+u+1) := by
    induction u with
    | zero => simpa using And.intro e0 e1
    | succ u ih =>
      refine ⟨by simpa [Nat.add_assoc] using ih.2, ?_⟩
      change f (m+u+2) = f (n+u+2)
      funext r
      change xor (f (m+u+1) _) (f (m+u+1) r || f (m+u) r) =
        xor (f (n+u+1) _) (f (n+u+1) r || f (n+u) r)
      rw [ih.1,ih.2]
  exact ⟨m,n-m,by omega,by omega,fun u => by
    simpa [show m+u+(n-m) = n+u by omega] using (onward u).1.symm⟩




private def depth (m q : Nat) (i : Int) : Nat := m+((i-m)%q).toNat

private def phase (p : Nat) (hp : 0<p) (v : Int) : Fin p :=
  ⟨(v%p).toNat,by have := Int.emod_lt_of_pos v (show 0 < (p : Int) by omega); omega⟩

private theorem phase_succ (p : Nat) (hp : 0<p) (v : Int) :
    phase p hp (v+1) = ⟨((phase p hp v).val+1)%p,Nat.mod_lt _ hp⟩ := by
  apply Fin.ext
  change ((v+1)%(p : Int)).toNat = ((v%(p : Int)).toNat+1)%p
  rw [← Int.emod_add_emod]
  have nv := Int.emod_nonneg v (by omega : (p : Int) ≠ 0)
  rw [← Int.toNat_of_nonneg nv]
  rfl

private theorem fold {α : Type} {f : Nat → α} {m q : Nat} (hq : 0<q)
    (per : ∀ n, f (m+n+q) = f (m+n)) (n : Nat) :
    f (m+n%q) = f (m+n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n<q
    · rw [Nat.mod_eq_of_lt h]
    · rw [Nat.mod_eq_sub_mod (by omega : q ≤ n),ih (n-q) (by omega)]
      have eq := per (n-q)
      rw [show m+(n-q)+q = m+n by omega] at eq
      exact eq.symm

private theorem fold_lift {α : Type} {f : Nat → α} {m q : Nat} (hq : 0<q)
    (per : ∀ n, f (m+n+q) = f (m+n)) (i : Int) (k : Nat) :
    f (depth m q (i+k)) = f (depth m q i+k) := by
  have r := Int.emod_nonneg (i-(m:Int)) (show (q:Int) ≠ 0 by omega)
  let u := ((i-(m:Int))%q).toNat
  have cast : (u:Int) = (i-m)%q := Int.toNat_of_nonneg r
  have off : ((i+(k:Int)-m)%q).toNat = (u+k)%q := by
    rw [show i+(k:Int)-m = (i-m)+k by omega,← Int.emod_add_emod,← cast]
    rfl
  simpa only [depth,off,← Nat.add_assoc] using fold hq per (u+k)

private theorem fold_nat {α : Type} {f : Nat → α} {m q : Nat} (hq : 0<q)
    (per : ∀ n, f (m+n+q) = f (m+n)) (d : Nat) (ge : m≤d) :
    f (depth m q d) = f d := by
  have := fold hq per (d-m)
  have sub : (d:Int)-m = ((d-m : Nat):Int) := by omega
  unfold depth
  rw [sub]
  change f (m + (d-m)%q) = f d
  simpa [Nat.add_sub_cancel' ge] using this

/-- A west governed by Rule 30 reconstructs a periodic carpet when the centre
and its east neighbour share a period on a finite time interval. The global
coordinate of the first row is the given age, even when the window starts far
from age zero. -/
theorem periodic_carpet {h : History} (west : West h) {a b p : Nat} (hp : 0 < p)
    (e : Window h 1 a b p) (c : Window h 0 a b p) :
    ∃ q : Nat, 0 < q ∧ q ≤ 2^(2*p) ∧ ∃ y : History,
      (∀ t i, y (t+1) i = rule (y t (i-2)) (y t (i-1)) (y t i)) ∧
      (∀ t i, y t (i+q) = y t i) ∧ (∀ t i, y (t+p*q) i = y t i) ∧
      (∀ i : Int, 2*(a:Int)+2-b ≤ i → i ≤ (a:Int)+1-(2^(2*p) : Nat) →
        h a (i-a) = y a i) := by
  let east (r : Fin p) := h (a+r.val) 1
  let centre (r : Fin p) := h (a+r.val) 0
  let f := columns hp east centre
  obtain ⟨m,q,hq,bound,per⟩ := cycle hp east centre
  change ∀ n, f (m+n+q) = f (m+n) at per
  let z (d v : Int) := f (depth m q d) (phase p hp v)
  have step (d v : Int) : z (d+1) (v+1) = rule (z (d+2) v) (z (d+1) v) (z d v) := by
    have l1 : f (depth m q (d+1)) = f (depth m q d+1) := fold_lift hq per d 1
    have l2 : f (depth m q (d+2)) = f (depth m q d+2) := fold_lift hq per d 2
    simp only [z,l1,l2,phase_succ]
    change _ = xor (xor _ _) _
    rw [Bool.xor_assoc, Bool.xor_self,Bool.xor_false]
  let y (t : Nat) (i : Int) := z (1+t-i) ((t:Int)-a)
  refine ⟨q,hq,by omega,y,?_,?_,?_,?_⟩
  · intro t i
    dsimp only [y]
    rw [show 1+((t+1:Nat):Int)-i = (1+t-i)+1 by omega,
      show ((t+1:Nat):Int)-a = ((t:Int)-a)+1 by omega,
      show 1+(t:Int)-(i-2) = (1+t-i)+2 by omega,
      show 1+(t:Int)-(i-1) = (1+t-i)+1 by omega]
    exact step _ _
  · intro t i
    dsimp [y,z,depth]
    rw [show 1+(t:Int)-(i+q)-m = (1+t-i-m)-q by omega, Int.sub_emod_right]
  · intro t i
    dsimp [y,z,depth,phase]
    change f (m+((1+((t:Int)+p*q)-i-m)%q).toNat) (phase p hp ((t:Int)+p*q-a)) = _
    unfold phase
    rw [show 1+((t:Int)+p*q)-i-m = (1+t-i-m)+p*q by omega,
      show (t:Int)+p*q-a = (t-a)+p*q by omega]
    simp
  · intro i lo hi
    let d := (1+(a:Int)-i).toNat
    have nz : 0 ≤ 1+(a:Int)-i := by omega
    have de : (d:Int) = 1+a-i := Int.toNat_of_nonneg nz
    have ge : m ≤ d := by omega
    have room : a+0+d < b := by omega
    have he := agrees west hp e c d 0 room
    have fdep := fold_nat hq per d ge
    change h a (i-a) = f (depth m q (1+(a:Int)-i)) (phase p hp ((a:Int)-a))
    rw [← de,fdep]
    simpa [f,east,centre,phase,show 1-(d:Int)=i-a by omega] using he.symm

end Ruliology.CellularAutomata.Rule30DrivenWindow.Carpet
