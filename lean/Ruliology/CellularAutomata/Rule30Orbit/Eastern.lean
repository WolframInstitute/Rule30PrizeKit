module

public import Ruliology.CellularAutomata.Rule30Orbit.Flux
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Rule 30 orbit comparisons — Eastern

Encode eastern words by bits and scan them against the local transition.
Bound the number of distinguishable observations under periodicity.
-/

@[expose] public section

/-!
Compression of the eastern spatial prefix given past center readings.
At a reset the row being encoded changes date. The next digit records
which choice was made, so the decoder follows the same dates.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.EastCode
open Rule30Jen Rule30Prize
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 5000

abbrev Row := Nat → Nat → Bool

def Law (x : Row) := ∀ t j, x (t+1) (j+1) = rule (x t j) (x t (j+1)) (x t (j+2))

def digit (a b c d : Bool) : Nat :=
  if !b && c && !d then 14 else
  a.toNat + 2 * (if b then 3 + 2*c.toNat + d.toNat else 2*c.toNat+d.toNat - (c && d).toNat)

private theorem digit_lt : ∀ a b c d, digit a b c d < 15 := by decide

private theorem digit_decode : ∀ a b c d a' b' c' d',
    digit a b c d = digit a' b' c' d' →
    b=b' ∧ c=c' ∧ d=d' ∧
    (digit a b c d=14 → b=false ∧ c=true ∧ d=false) ∧
    (digit a b c d≠14 → a=a') := by decide

/-- Inverse of the three outer observations does not need any further bit. -/
theorem reset : ∀ a b c d e : Bool,
    rule a b c=false → rule b c d=true → rule c d e=false → a=true := by decide

def top (x : Row) (k t : Nat) :=
  digit (x t (4*k+1)) (x t (4*k+2)) (x t (4*k+3)) (x t (4*k+4))

def prev (x : Row) (k t : Nat) := if top x k t=14 then t-1 else t

def pack (x : Row) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, t => 15 * pack x k (prev x k t) + top x k t

theorem pack_lt (x : Row) (k t : Nat) : pack x k t < 15^k := by
  induction k generalizing t with
  | zero => simp [pack]
  | succ k ih =>
    have h : top x k t < 15 := digit_lt _ _ _ _
    have := ih (prev x k t)
    rw [pack,Nat.pow_succ]
    omega

theorem force {x : Row} (h : Law x) {t k : Nat} (old : 0<t)
    (eq : top x k t=14) : x (t-1) (4*k+1)=true := by
  have z := (digit_decode _ _ _ _ _ _ _ _
    (show top x k t=top x k t from rfl)).2.2.2.1 eq
  have law (n : Nat) : x t (n+1)=rule (x (t-1) n) (x (t-1) (n+1)) (x (t-1) (n+2)) :=
    (congrArg (fun u => x u (n+1)) (show t=t-1+1 by omega)).trans (h _ _)
  exact reset _ _ _ _ _ ((law (4*k+1)).symm.trans z.1)
    ((law (4*k+2)).symm.trans z.2.1) ((law (4*k+3)).symm.trans z.2.2)

theorem recover {x y : Row} (hx : Law x) (hy : Law y) {k t s : Nat} (tk:k≤t) (sk:k≤s)
    (past : ∀ i, i<k → x (t-(i+1)) 0 = y (s-(i+1)) 0)
    (same : pack x k t=pack y k s) (j : Nat) (hj:j<4*k) : x t (j+1) = y s (j+1) := by
  induction k generalizing t s j with
  | zero => omega
  | succ k ih =>
    rw [pack,pack] at same
    have la : top x k t < 15 := digit_lt _ _ _ _
    have lb : top y k s < 15 := digit_lt _ _ _ _
    have eq : top x k t=top y k s := by omega
    have tail : pack x k (prev x k t)=pack y k (prev y k s) := by omega
    obtain ⟨b,c,d,_,a⟩ := digit_decode _ _ _ _ _ _ _ _ eq
    by_cases short : j≤4*k
    case neg =>
      rcases (show j+1=4*k+2 ∨ j+1=4*k+3 ∨ j+1=4*k+4 by omega) with u|u|u
      · rw [u]; exact b
      · rw [u]; exact c
      · rw [u]; exact d
    by_cases hit : top x k t=14
    · have hit' := eq.symm.trans hit
      simp only [prev, hit, hit', ite_true] at tail
      have down (i : Nat) (hi:i<k) : x (t-1-(i+1)) 0 = y (s-1-(i+1)) 0 := by
        rw [show t-1-(i+1)=t-(i+1+1) by omega,show s-1-(i+1)=s-(i+1+1) by omega]
        exact past _ (by omega)
      have core (r : Nat) (hr:r≤4*k+1) : x (t-1) r = y (s-1) r := by
        by_cases e : r=4*k+1
        · rw [e, force hx (by omega) hit,force hy (by omega) hit']
        cases r with
        | zero => exact past 0 (by omega)
        | succ r => exact ih (by omega) (by omega) down tail r (by omega)
      have u := hx (t-1) j
      have v := hy (s-1) j
      rw [show t-1+1=t by omega] at u
      rw [show s-1+1=s by omega] at v
      rw [u,v,core j (by omega),core (j+1) (by omega)]
      by_cases endpt : j=4*k
      · rw [endpt,force hy (by omega) hit']
        simp [rule]
      rw [core (j+2) (by omega)]
    · have miss : top y k s≠14 := fun h => hit (eq.trans h)
      simp only [prev, hit, miss, ite_false] at tail
      by_cases e : j=4*k
      · rw [e]; exact a hit
      exact ih (by omega) (by omega) (fun i h => past i (by omega)) tail j (by omega)

def actual : Row := fun t j => cell t (j:Int)

theorem actual_law : Law actual := by
  intro t j
  unfold actual
  rw [cell,show ((j+1:Nat):Int)-1=j by omega,show ((j+1:Nat):Int)+1=((j+2:Nat):Int) by omega]

def code (k t : Nat) := pack actual k t

theorem lt (k t : Nat) : code k t < 15^k := pack_lt actual k t

theorem equal {k t s : Nat} (tk:k≤t) (sk:k≤s)
    (past:∀ i, i<k → center (t-(i+1)) = center (s-(i+1)))
    (same:code k t=code k s) (j : Nat) (hj:j<4*k) :
    cell t ((j:Int)+1)=cell s ((j:Int)+1) := by
  simpa only [actual, Int.natCast_add, Int.natCast_one] using
    recover actual_law actual_law tk sk past same j hj

end Ruliology.CellularAutomata.Rule30Orbit.EastCode

/-!
The base-15 code depends only on the present eastern word. Its digits
equal to 14 count the required previous center readings exactly.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.Canonical
open Rule30Jen Rule30Prize EastCode
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 5000

def Agree (x y : Row) (t s n : Nat) :=
  ∀ i, i<n → x t (i+1)=y s (i+1)

def Past (x y : Row) (t s n : Nat) :=
  ∀ i, i<n → x (t-(i+1)) 0 = y (s-(i+1)) 0

/-- Count the digits equal to 14 in the k-digit base-15 representation. -/
def count : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, z => count k (z/15) + if z%15=14 then 1 else 0

theorem count_le (k z : Nat) : count k z≤k := by
  induction k generalizing z with
  | zero => simp [count]
  | succ k ih => rw [count]; have := ih (z/15);split <;> omega

private theorem step {x : Row} (hx : Law x) {t : Nat} (old : 0<t) (j : Nat) :
    x t (j+1) = rule (x (t-1) j) (x (t-1) (j+1)) (x (t-1) (j+2)) := by
  simpa only [show t-1+1=t by omega] using hx (t-1) j

/-- If a common black predecessor is known at site m, every predecessor
between site m and the center is determined by the present sites 1..m. -/
theorem backward {x y : Row} (hx : Law x) (hy : Law y) {t s m : Nat}
    (tx : 0<t) (sy : 0<s) (u : Agree x y t s m)
    (bx : x (t-1) m=true) (bY : y (s-1) m=true) :
    ∀ j, j≤m → x (t-1) j = y (s-1) j := by
  have go (l : Nat) : ∀ j, j≤m → m=j+l → x (t-1) j=y (s-1) j := by
    induction l using Nat.strongRecOn with
    | ind l ih =>
      intro j hj bound
      by_cases z : j=m
      · rw [z,bx,bY]
      have h := u j (by omega)
      rw [step hx tx,step hy sy,ih (l-1) (by omega) (j+1) (by omega) (by omega)] at h
      by_cases b : j+1=m
      · rw [b,bY] at h
        exact (show ∀ a b c d : Bool, rule a true b=rule c true d → a=c by decide)
          _ _ _ _ h
      rw [ih (l-2) (by omega) (j+2) (by omega) (by omega)] at h
      exact (show ∀ a b c d : Bool, rule a b c=rule d b c → a=d by decide) _ _ _ _ h
  exact fun j hj => go (m-j) j hj (by omega)

/-- A common present prefix through m+3, with 010 at m+1..m+3,
determines the entire preceding row through site m, including site 0. -/
theorem packet {x y : Row} (hx : Law x) (hy : Law y) {t s m : Nat}
    (tx : 0<t) (sy : 0<s) (u : Agree x y t s (m+3))
    (a : x t (m+1)=false) (b : x t (m+2)=true) (c : x t (m+3)=false) :
    x (t-1) m=true ∧ ∀ j, j≤m → x (t-1) j=y (s-1) j := by
  have hit {r : Row} (hr : Law r) {w : Nat} (old : 0<w)
      (p : r w (m+1)=false) (q : r w (m+2)=true) (z : r w (m+3)=false) :
      r (w-1) m=true := by
    exact reset _ _ _ _ _ ((step hr old m).symm.trans p)
      ((step hr old (m+1)).symm.trans q) ((step hr old (m+2)).symm.trans z)
  have l := hit hx tx a b c
  have r := hit hy sy ((u m (by omega)).symm.trans a)
    ((u (m+1) (by omega)).symm.trans b) ((u (m+2) (by omega)).symm.trans c)
  exact ⟨l,backward hx hy tx sy (fun j hj => u j (by omega)) l r⟩

-- This local copy is definitionally checked against the imported private digit.
private def digit (a b c d : Bool) : Nat :=
  if !b && c && !d then 14 else
  a.toNat + 2 * (if b then 3 + 2*c.toNat + d.toNat else 2*c.toNat+d.toNat - (c && d).toNat)

private theorem top_lt (x : Row) (k t : Nat) : top x k t<15 :=
  (show ∀ a b c d, digit a b c d<15 by decide) (x t (4*k+1)) (x t (4*k+2))
    (x t (4*k+3)) (x t (4*k+4))

private theorem decode {x y : Row} {k t s : Nat}
    (e : top x k t=top y k s) :
    x t (4*k+2)=y s (4*k+2) ∧ x t (4*k+3)=y s (4*k+3) ∧
    x t (4*k+4)=y s (4*k+4) ∧ (top x k t≠14 → x t (4*k+1)=y s (4*k+1)) :=
  (show ∀ a b c d a' b' c' d', digit a b c d=digit a' b' c' d' →
      b=b' ∧ c=c' ∧ d=d' ∧ (digit a b c d≠14 → a=a') by decide)
    (x t (4*k+1)) _ _ _ (y s (4*k+1)) _ _ _ e

/-- A shared reset digit changes the date. Matching the newly exposed
center and the shorter previous prefix is both necessary and sufficient. -/
theorem peel {x y : Row} (hx : Law x) (hy : Law y) {k t s : Nat}
    (tx0 : top x k t=14 → 0<t) (sy0 : top y k s=14 → 0<s) :
    Agree x y t s (4*(k+1)) ↔
      top x k t=top y k s ∧ Agree x y (prev x k t) (prev y k s) (4*k) ∧
      (top x k t=14 → x (t-1) 0=y (s-1) 0) := by
  constructor
  · intro u
    have e : top x k t=top y k s := by
      unfold top
      rw [u (4*k) (by omega),u (4*k+1) (by omega),u (4*k+2) (by omega),u (4*k+3) (by omega)]
    refine ⟨e,?_⟩
    by_cases hit : top x k t=14
    · have hit' := e.symm.trans hit
      have tx := tx0 hit
      have sy := sy0 hit'
      have z := backward hx hy tx sy (m:=4*k+1) (fun i hi => u i (by omega))
        (force hx tx hit) (force hy sy hit')
      simp only [prev,hit,hit',ite_true]
      exact ⟨fun j hj => z _ (by omega),fun _ => z 0 (by omega)⟩
    · have miss : top y k s≠14 := fun h => hit (e.trans h)
      simp only [prev,hit,miss,ite_false]
      exact ⟨fun j hj => u _ (by omega),fun h => False.elim h⟩
  · rintro ⟨e,u,v⟩ j hj
    obtain ⟨b,c,d,a⟩ := decode e
    by_cases edge : j≤4*k
    case neg =>
      rcases (show j+1=4*k+2 ∨ j+1=4*k+3 ∨ j+1=4*k+4 by omega) with h|h|h
      · rw [h];exact b
      · rw [h];exact c
      · rw [h];exact d
    by_cases hit : top x k t=14
    · have hit' := e.symm.trans hit
      have tx := tx0 hit
      have sy := sy0 hit'
      simp only [prev, hit, hit', ite_true] at u
      have core (r : Nat) (hr:r≤4*k+1) : x (t-1) r = y (s-1) r := by
        by_cases z : r=4*k+1
        · rw [z,force hx tx hit,force hy sy hit']
        cases r with
        | zero => exact v hit
        | succ r => exact u r (by omega)
      rw [step hx tx,step hy sy,core j (by omega),core (j+1) (by omega)]
      by_cases last : j=4*k
      · rw [last,force hy sy hit']
        simp [rule]
      rw [core (j+2) (by omega)]
    · have miss : top y k s≠14 := fun h => hit (e.trans h)
      simp only [prev, hit, miss, ite_false] at u
      by_cases z : j=4*k
      · rw [z]; exact a hit
      exact u j (by omega)

private theorem past_step {x y : Row} {t s r : Nat} :
    Past x y t s (r+1) ↔ Past x y (t-1) (s-1) r ∧ x (t-1) 0=y (s-1) 0 := by
  constructor
  · intro v
    refine ⟨fun i hi => ?_,v 0 (by omega)⟩
    rw [show t-1-(i+1)=t-(i+1+1) by omega,show s-1-(i+1)=s-(i+1+1) by omega]
    exact v _ (by omega)
  · rintro ⟨u,w⟩ i h
    cases i with
    | zero => exact w
    | succ i =>
      rw [show t-(i+1+1)=t-1-(i+1) by omega,show s-(i+1+1)=s-1-(i+1) by omega]
      exact u _ (by omega)

private theorem pack_step {x y : Row} {k t s : Nat} :
    pack x (k+1) t=pack y (k+1) s ↔
    top x k t=top y k s ∧ pack x k (prev x k t)=pack y k (prev y k s) := by
  rw [pack,pack]
  have := top_lt x k t
  have := top_lt y k s
  omega

private theorem count_step (x : Row) (k t : Nat) :
    count (k+1) (pack x (k+1) t)=count k (pack x k (prev x k t)) +
      if top x k t=14 then 1 else 0 := by
  rw [pack,count]
  have := top_lt x k t
  rw [show (15*pack x k (prev x k t)+top x k t)/15=pack x k (prev x k t) by omega,
      show (15*pack x k (prev x k t)+top x k t)%15=top x k t by omega]

/-- The eastern word alone determines the code and r earlier center
readings, where r is the number of resets in the code. This information
alone also determines the eastern word. -/
theorem general {x y : Row} (hx : Law x) (hy : Law y) {k t s : Nat}
    (tx : k≤t ∨ ∀ j, top x j 0≠14) (sy : k≤s ∨ ∀ j, top y j 0≠14) :
    Agree x y t s (4*k) ↔ pack x k t=pack y k s ∧
      Past x y t s (count k (pack x k t)) := by
  induction k generalizing t s with
  | zero => simp [pack,count,Agree,Past]
  | succ k ih =>
    have good {r : Row} {v : Nat} (z : k+1≤v ∨ ∀ j, top r j 0≠14) :
        top r k v=14 → 0<v := by
      intro h
      cases v with
      | zero => exact False.elim (z.resolve_left (by omega) k h)
      | succ v => omega
    rw [peel hx hy (good tx) (good sy),pack_step,count_step]
    have a : k≤prev x k t ∨ ∀ j, top x j 0≠14 := tx.imp_left fun _ => by unfold prev;split <;> omega
    have b : k≤prev y k s ∨ ∀ j, top y j 0≠14 := sy.imp_left fun _ => by unfold prev;split <;> omega
    rw [ih a b]
    by_cases h : top x k t=top y k s
    · by_cases hit : top x k t=14
      · have hit' := h.symm.trans hit
        simp only [prev,hit,hit',ite_true,past_step]
        simp [and_assoc]
      · have miss : top y k s≠14 := fun u => hit (h.trans u)
        simp [prev,h,miss]
    · simp [h]

theorem exact_iff {x y : Row} (hx : Law x) (hy : Law y) {k t s : Nat}
    (tx : k≤t) (sy : k≤s) :
    Agree x y t s (4*k) ↔ pack x k t=pack y k s ∧
      Past x y t s (count k (pack x k t)) :=
  general hx hy (Or.inl tx) (Or.inl sy)

theorem canonical {x y : Row} (hx : Law x) (hy : Law y) {k t s : Nat}
    (tx : k≤t) (sy : k≤s) (u : Agree x y t s (4*k)) :
    pack x k t=pack y k s := ((exact_iff hx hy tx sy).mp u).1

theorem empty_base (k : Nat) : top actual k 0≠14 := by
  have z (n : Nat) : actual 0 (n+1)=false := by simp [actual,cell];omega
  unfold top
  rw [z (4*k), z (4*k+1), z (4*k+2), z (4*k+3)]
  decide

theorem available (k t : Nat) : count k (code k t)≤t := by
  unfold code
  induction k generalizing t with
  | zero => simp [count]
  | succ k ih =>
    rw [count_step]
    have z := ih (prev actual k t)
    by_cases h : top actual k t=14
    · have old : 0<t := by
        cases t with
        | zero => exact False.elim (empty_base k h)
        | succ t => omega
      simp only [prev, h, ite_true] at z ⊢
      omega
    simp only [prev, h, ite_false] at z ⊢
    omega

/-- No age assumption is needed for the actual singleton. Its all-white
eastern row at age zero cannot request an earlier reading. -/
theorem singleton (k t s : Nat) :
    (∀ i, i<4*k → cell t ((i:Int)+1)=cell s ((i:Int)+1)) ↔
    code k t=code k s ∧
      ∀ i, i<count k (code k t) → center (t-(i+1))=center (s-(i+1)) := by
  simpa only [code,Agree,Past,actual,center,Int.natCast_add,Int.natCast_one,Int.natCast_zero] using
    general (k:=k) (t:=t) (s:=s) actual_law actual_law (Or.inr empty_base) (Or.inr empty_base)

end Ruliology.CellularAutomata.Rule30Orbit.Canonical

/-!
Variable-length east-to-west inverse scan. The state refers to the two
predecessor cells at and just beyond the next target. On a forced black
the code switches to the predecessor row and skips one more bit.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.EastScan
open Rule30Jen Rule30Prize
open EastCode (Row Law actual actual_law)
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 5000

inductive Mode where | A | B | C | D deriving DecidableEq
open Mode

def valid (q : Mode) (b c : Bool) : Prop :=
  match q with
  | A => True
  | B => b=true ∨ c=false
  | C => b≠c
  | D => b=false

def nextMode (q : Mode) (z : Bool) : Mode :=
  match q with
  | A => if z then A else B
  | B => if z then C else B
  | C => if z then D else A
  | D => B

def jump (q : Mode) (z : Bool) : Bool := decide (q=C) && !z

theorem transition {q : Mode} {a b c : Bool} (st : valid q b c) :
    valid (nextMode q (rule a b c)) a b ∧
    (jump q (rule a b c)=true → a=true) := by
  cases q <;> cases a <;> cases b <;> cases c <;>
    simp_all [valid, nextMode, rule, jump]

def size : Nat → Mode → Nat
  | 0, _ => 1
  | 1, q => if q=C then 1 else 2
  | n+2, q =>
    (if q=C then size n A else size (n+1) (nextMode q false)) +
     size (n+1) (nextMode q true)

def cost (n : Nat) := size n A

def pack (x : Row) : Nat → Mode → Nat → Nat
  | 0, _, _ => 0
  | 1, q, t => if q=C then 0 else (x t 1).toNat
  | n+2, q, t =>
    if x t (n+2) then
      (if q=C then size n A else size (n+1) (nextMode q false)) +
       pack x (n+1) (nextMode q true) t
    else if q=C then pack x n A (t-1) else pack x (n+1) (nextMode q false) t

theorem pack_lt (x : Row) (n : Nat) (q : Mode) (t : Nat) : pack x n q t < size n q := by
  induction n using Nat.strongRecOn generalizing q t with
  | ind n ih =>
    match n with
    | 0 => simp [pack,size]
    | 1 => rw [pack,size]; split <;> cases x t 1 <;> decide
    | n+2 =>
      have r := ih (n+1) (by omega) (nextMode q true) t
      have l := ih (n+1) (by omega) (nextMode q false) t
      have j := ih n (by omega) A (t-1)
      rw [pack,size]
      split <;> split <;> omega

private theorem step {x : Row} (hx : Law x) {t : Nat} (old : 0<t) (j : Nat) :
    x t (j+1) = rule (x (t-1) j) (x (t-1) (j+1)) (x (t-1) (j+2)) := by
  simpa only [show t-1+1=t by omega] using hx (t-1) j

private theorem doneC {x : Row} (hx : Law x) {t : Nat} (old : 0<t)
    (st : valid C (x (t-1) 1) (x (t-1) 2)) : x t 1= !(x (t-1) 0) := by
  rw [step hx old 0]
  exact (show ∀ a b c : Bool, b≠c → rule a b c= !a by decide) _ _ _ st

private theorem next {x : Row} (hx : Law x) {n t : Nat} (old : 0<t) {q : Mode}
    (st : valid q (x (t-1) (n+2)) (x (t-1) (n+3))) :
    valid (nextMode q (x t (n+2))) (x (t-1) (n+1)) (x (t-1) (n+2)) ∧
    (jump q (x t (n+2))=true → x (t-1) (n+1)=true) := by
  rw [step hx old (n+1)]
  exact transition st

theorem recover {x y : Row} (hx : Law x) (hy : Law y) {n t s : Nat} {q : Mode}
    (tn:n≤t) (sn:n≤s)
    (past : ∀ i, i<n → x (t-(i+1)) 0 = y (s-(i+1)) 0)
    (vx : valid q (x (t-1) n) (x (t-1) (n+1)))
    (vy : valid q (y (s-1) n) (y (s-1) (n+1)))
    (same : pack x n q t=pack y n q s) (j : Nat) (hj:j<n) :
    x t (j+1) = y s (j+1) := by
  induction n using Nat.strongRecOn generalizing t s j q with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 =>
      rw [show j=0 by omega]
      by_cases c : q=C
      · subst q
        rw [doneC hx (by omega) vx, doneC hy (by omega) vy, past 0 (by omega)]
      · simp only [pack, c, ite_false] at same
        exact (show ∀ a b : Bool, a.toNat=b.toNat → a=b by decide) _ _ same
    | n+2 =>
      obtain ⟨ax,bx⟩ := next hx (by omega) vx
      obtain ⟨ay,byy⟩ := next hy (by omega) vy
      rw [pack,pack] at same
      have e : x t (n+2)=y s (n+2) := by
        have lx := pack_lt x (n+1) (nextMode q false) t
        have ly := pack_lt y (n+1) (nextMode q false) s
        have jx := pack_lt x n A (t-1)
        have jy := pack_lt y n A (s-1)
        by_cases c : q=C <;> cases ex : x t (n+2) <;> cases ey : y s (n+2) <;>
          simp only [ex, ey, c, ite_false, ite_true, Bool.false_eq_true] at same ⊢ <;> omega
      by_cases endpt : j=n+1
      · rw [endpt]; exact e
      have prevPast (i : Nat) (hi : i<n+1) : x (t-(i+1)) 0 = y (s-(i+1)) 0 :=
        past i (by omega)
      rw [←e] at ay byy same
      cases f : x t (n+2) with
      | true =>
        simp only [f, ite_true, Nat.add_left_cancel_iff] at same ax ay
        exact ih (n+1) (by omega) (by omega) (by omega) prevPast ax ay same j (by omega)
      | false =>
        simp only [f, Bool.false_eq_true, ite_false] at same ax ay bx byy
        by_cases c : q=C
        case neg =>
          rw [ite_eq_right c,ite_eq_right c] at same
          exact ih (n+1) (by omega) (by omega) (by omega) prevPast ax ay same j (by omega)
        subst q
        rw [ite_eq_left rfl,ite_eq_left rfl] at same
        have px := bx rfl
        have py := byy rfl
        have down (i : Nat) (hi:i<n) : x (t-1-(i+1)) 0 = y (s-1-(i+1)) 0 := by
          rw [show t-1-(i+1)=t-(i+1+1) by omega,show s-1-(i+1)=s-(i+1+1) by omega]
          exact past _ (by omega)
        have core (r : Nat) (hr:r≤n+1) : x (t-1) r = y (s-1) r := by
          by_cases last : r=n+1
          · rw [last,px,py]
          cases r with
          | zero => exact past 0 (by omega)
          | succ r =>
            exact ih n (by omega) (q:=A) (by omega) (by omega) down trivial trivial same r (by omega)
        rw [step hx (by omega),step hy (by omega),core j (by omega),core (j+1) (by omega)]
        by_cases last : j=n
        · rw [last,py]
          simp [rule]
        rw [core (j+2) (by omega)]

def code (n t : Nat) := pack actual n A t

theorem lt (n t : Nat) : code n t < cost n := pack_lt actual n A t

theorem equal {n t s : Nat} (tn:n≤t) (sn:n≤s)
    (past:∀ i, i<n → center (t-(i+1)) = center (s-(i+1)))
    (same:code n t=code n s) (j : Nat) (hj:j<n) :
    cell t ((j:Int)+1)=cell s ((j:Int)+1) := by
  simpa only [actual, Int.natCast_add, Int.natCast_one] using
    recover actual_law actual_law (q:=A) tn sn past trivial trivial same j hj

def weight : Mode → Nat
  | A => 127
  | B => 112
  | C => 99
  | D => 119

theorem bound (n : Nat) (q : Mode) :
    99 * size n q * 250^n ≤ weight q * 471^n := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    match n with
    | 0 => cases q <;> decide
    | 1 => cases q <;> decide
    | n+2 =>
      have l := ih n (by omega) A
      have r := ih (n+1) (by omega) (nextMode q true)
      have u := ih (n+1) (by omega) (nextMode q false)
      rw [size]
      cases q <;>
        simp only [nextMode, weight, ite_true, ite_false, Bool.false_eq_true,
          reduceCtorEq, Nat.pow_succ, Nat.mul_add,
          Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] at l r u ⊢ <;> omega

/-- At most 1.884 choices per site up to a fixed initial factor. -/
theorem rate (n : Nat) : 99 * cost n * 250^n ≤ 127 * 471^n := bound n A

end Ruliology.CellularAutomata.Rule30Orbit.EastScan

/-!
Each rewind recovers a previous head. Ask for k consecutive past heads as
well as the current spatial prefix. Pay the extra bits only when too few
rewinds have occurred. Decoding uses the ordinary update at the reset.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.PastScan
open Rule30Jen Rule30Prize
open EastCode (Row Law actual actual_law)
open EastScan (Mode valid jump nextMode transition)
open EastScan.Mode
set_option maxHeartbeats 4000000

def history (x : Row) (t : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2*history x t k + (x (t-(k+1)) 1).toNat

theorem history_lt (x : Row) (t k : Nat) : history x t k < 2^k := by
  induction k with
  | zero => simp [history]
  | succ k ih =>
    rw [history, Nat.pow_succ]
    cases x (t-(k+1)) 1 <;> simp <;> omega

private theorem digit {a b : Nat} {x y : Bool} (e : 2*a+x.toNat=2*b+y.toNat) :
    a=b ∧ x=y := by
  cases x <;> cases y <;> simp at e ⊢ <;> omega

theorem history_eq {x y : Row} {t s k : Nat} (eq : history x t k = history y s k) :
    ∀ i, i<k → x (t-(i+1)) 1=y (s-(i+1)) 1 := by
  induction k with
  | zero => intros;omega
  | succ k ih =>
    rw [history,history] at eq
    have both : history x t k=history y s k ∧ x (t-(k+1)) 1=y (s-(k+1)) 1 := by
      exact digit eq
    intro i le
    by_cases p : i=k
    · subst i; exact both.2
    exact ih both.1 i (by omega)

def size : Nat → Mode → Nat → Nat
  | 0, _, k => 2^k
  | 1, q, k => if q=C then 2^k else 2*2^k
  | n+2, q, k =>
    (if q=C then size n A (k-1) else size (n+1) (nextMode q false) k) +
     size (n+1) (nextMode q true) k

def cost (n k : Nat) := size n A k

def pack (x : Row) : Nat → Mode → Nat → Nat → Nat
  | 0, _, t, k => history x t k
  | 1, q, t, k => if q=C then history x t k else 2*history x t k + (x t 1).toNat
  | n+2, q, t, k =>
    if x t (n+2) then
      (if q=C then size n A (k-1) else size (n+1) (nextMode q false) k) +
       pack x (n+1) (nextMode q true) t k
    else if q=C then pack x n A (t-1) (k-1) else pack x (n+1) (nextMode q false) t k

theorem pack_lt (x : Row) (n : Nat) (q : Mode) (t k : Nat) : pack x n q t k < size n q k := by
  induction n using Nat.strongRecOn generalizing q t k with
  | ind n ih =>
    match n with
    | 0 => exact history_lt x t k
    | 1 =>
      have := history_lt x t k
      rw [pack,size]
      split <;> cases x t 1 <;> simp <;> omega
    | n+2 =>
      have r := ih (n+1) (by omega) (nextMode q true) t k
      have l := ih (n+1) (by omega) (nextMode q false) t k
      have j := ih n (by omega) A (t-1) (k-1)
      rw [pack,size]
      split <;> split <;> omega

private theorem step {x : Row} (hx : Law x) {t : Nat} (old : 0<t) (j : Nat) :
    x t (j+1) = rule (x (t-1) j) (x (t-1) (j+1)) (x (t-1) (j+2)) := by
  simpa only [show t-1+1=t by omega] using hx (t-1) j

private theorem doneC {x : Row} (hx : Law x) {t : Nat} (old : 0<t)
    (st : valid C (x (t-1) 1) (x (t-1) 2)) : x t 1= !(x (t-1) 0) := by
  rw [step hx old 0]
  exact (show ∀ a b c : Bool, b≠c → rule a b c= !a by decide) _ _ _ st

private theorem next {x : Row} (hx : Law x) {n t : Nat} (old : 0<t) {q : Mode}
    (st : valid q (x (t-1) (n+2)) (x (t-1) (n+3))) :
    valid (nextMode q (x t (n+2))) (x (t-1) (n+1)) (x (t-1) (n+2)) ∧
    (jump q (x t (n+2))=true → x (t-1) (n+1)=true) := by
  rw [step hx old (n+1)]
  exact transition st

theorem recover {x y : Row} (hx : Law x) (hy : Law y) {n t s k : Nat} {q : Mode}
    (tn:n≤t) (sn:n≤s)
    (past : ∀ i, i<n → x (t-(i+1)) 0 = y (s-(i+1)) 0)
    (vx : valid q (x (t-1) n) (x (t-1) (n+1)))
    (vy : valid q (y (s-1) n) (y (s-1) (n+1)))
    (same : pack x n q t k=pack y n q s k) :
    (∀ j, j<n → x t (j+1)=y s (j+1)) ∧ (∀ i, i<k → x (t-(i+1)) 1=y (s-(i+1)) 1) := by
  induction n using Nat.strongRecOn generalizing t s q k with
  | ind n ih =>
    match n with
    | 0 => exact ⟨by intros;omega,history_eq same⟩
    | 1 =>
      by_cases c : q=C
      · subst q
        simp only [pack, ite_true] at same
        refine ⟨fun j p => ?_,history_eq same⟩
        rw [show j=0 by omega,doneC hx (by omega) vx, doneC hy (by omega) vy, past 0 (by omega)]
      · simp only [pack,c,ite_false] at same
        have both : history x t k=history y s k ∧ x t 1=y s 1 := by
          exact digit same
        refine ⟨fun j p => ?_,history_eq both.1⟩
        rw [show j=0 by omega];exact both.2
    | n+2 =>
      obtain ⟨ax,bx⟩ := next hx (by omega) vx
      obtain ⟨ay,byy⟩ := next hy (by omega) vy
      rw [pack,pack] at same
      have e : x t (n+2)=y s (n+2) := by
        have lx := pack_lt x (n+1) (nextMode q false) t k
        have ly := pack_lt y (n+1) (nextMode q false) s k
        have jx := pack_lt x n A (t-1) (k-1)
        have jy := pack_lt y n A (s-1) (k-1)
        by_cases c : q=C <;> cases ex : x t (n+2) <;> cases ey : y s (n+2) <;>
          simp only [ex, ey, c, ite_false, ite_true, Bool.false_eq_true] at same ⊢ <;> omega
      have extend (p : ∀ j, j<n+1 → x t (j+1)=y s (j+1)) :
          ∀ j, j<n+2 → x t (j+1)=y s (j+1) := by
        intro j hj
        by_cases endpt : j=n+1
        · rw [endpt]; exact e
        exact p j (by omega)
      have prevPast (i : Nat) (hi : i<n+1) : x (t-(i+1)) 0 = y (s-(i+1)) 0 :=
        past i (by omega)
      rw [←e] at ay byy same
      cases f : x t (n+2) with
      | true =>
        simp only [f, ite_true, Nat.add_left_cancel_iff] at same ax ay
        have h := ih (n+1) (by omega) (by omega) (by omega) prevPast ax ay same
        exact ⟨extend h.1,h.2⟩
      | false =>
        simp only [f, Bool.false_eq_true, ite_false] at same ax ay bx byy
        by_cases c : q=C
        case neg =>
          rw [ite_eq_right c,ite_eq_right c] at same
          have h := ih (n+1) (by omega) (by omega) (by omega) prevPast ax ay same
          exact ⟨extend h.1,h.2⟩
        subst q
        rw [ite_eq_left rfl,ite_eq_left rfl] at same
        have px := bx rfl
        have py := byy rfl
        have down (i : Nat) (hi:i<n) : x (t-1-(i+1)) 0 = y (s-1-(i+1)) 0 := by
          rw [show t-1-(i+1)=t-(i+1+1) by omega,show s-1-(i+1)=s-(i+1+1) by omega]
          exact past _ (by omega)
        have h := ih n (by omega) (q:=A) (by omega) (by omega) down trivial trivial same
        have core (r : Nat) (hr:r≤n+1) : x (t-1) r = y (s-1) r := by
          by_cases last : r=n+1
          · rw [last,px,py]
          cases r with
          | zero => exact past 0 (by omega)
          | succ r => exact h.1 r (by omega)
        refine ⟨extend (fun j hj => ?_),fun i hi => ?_⟩
        · rw [step hx (by omega),step hy (by omega),core j (by omega),core (j+1) (by omega)]
          by_cases last : j=n
          · rw [last,py]
            simp [rule]
          rw [core (j+2) (by omega)]
        · cases i with
          | zero => exact core 1 (by omega)
          | succ i =>
            rw [show t-(i+1+1)=t-1-(i+1) by omega,show s-(i+1+1)=s-1-(i+1) by omega]
            exact h.2 i (by omega)

def code (n k t : Nat) := pack actual n A t k

theorem lt (n k t : Nat) : code n k t < cost n k := pack_lt actual n A t k

theorem equal {n t s k : Nat} (tn:n≤t) (sn:n≤s)
    (past:∀ i, i<n → center (t-(i+1)) = center (s-(i+1)))
    (same:code n k t=code n k s) :
    (∀ j, j<n → cell t ((j:Int)+1)=cell s ((j:Int)+1)) ∧
    (∀ i, i<k → cell (t-(i+1)) 1=cell (s-(i+1)) 1) := by
  simpa only [actual, Int.natCast_add, Int.natCast_one] using
    recover actual_law actual_law (q:=A) tn sn past trivial trivial same

theorem plain (n : Nat) (q : Mode) : size n q 0 = EastScan.size n q := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => cases q <;> rfl
    | n+2 =>
      rw [size,EastScan.size,show 0-1=0 by rfl,ih n (by omega),ih (n+1) (by omega),
        ih (n+1) (by omega)]

def weight : Mode → Nat
  | A => 45
  | B => 36
  | C => 29
  | D => 40

def power (n k : Nat) := 181^n * 2^k
theorem power_up (n k : Nat) : power (n+1) k = 181 * power n k := by
  simp [power,Nat.pow_succ,Nat.mul_left_comm,Nat.mul_comm]
theorem power_extra (n k : Nat) : power n (k+1) = 2 * power n k := by
  simp [power,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm]

theorem overhead (n k : Nat) (q : Mode) :
    29 * size n q k * 100^n ≤ 29 * EastScan.size n q * 100^n +
        weight q * power n k := by
  induction n using Nat.strongRecOn generalizing q k with
  | ind n ih =>
    cases k with
    | zero => rw [plain];omega
    | succ k =>
      match n with
      | 0 => cases q <;> simp [size,weight,EastScan.size,power] <;> omega
      | 1 => cases q <;> simp [size,weight,EastScan.size,power] <;> omega
      | n+2 =>
        have l := ih n (by omega) k A
        have r := ih (n+1) (by omega) (k+1) (nextMode q true)
        have u := ih (n+1) (by omega) (k+1) (nextMode q false)
        rw [size,EastScan.size,show k+1-1=k by omega]
        cases q <;>
          simp only [power_up,power_extra,nextMode,weight,ite_true,ite_false,Bool.false_eq_true,reduceCtorEq,
            Nat.pow_succ,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] at l r u ⊢ <;> omega

private theorem slope {n k : Nat} (h : 18*k≤n) : 905^n*2^k ≤ 942^n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one]
    exact Nat.pow_le_pow_left (by decide) _
  | succ k ih =>
    have z := Nat.mul_le_mul (ih (n:=n-18) (by omega))
      (show 905^18*2 ≤ 942^18 by decide)
    rw [Nat.mul_mul_mul_comm, ←Nat.pow_add, ←Nat.pow_succ, ←Nat.pow_add,
      show n-18+18=n by omega] at z
    exact z

/-- A positive fraction of the preceding head readings costs no increase
in the exponential base of the eastern-prefix bound. -/
theorem rate {n k : Nat} (h : 18*k≤n) : cost n k * 500^n ≤ 3 * 942^n := by
  have a : 99*EastScan.cost n * 500^n ≤ 127*942^n := by
    have z := Nat.mul_le_mul_right (2^n) (EastScan.rate n)
    rw [Nat.mul_assoc (99*_),(Nat.mul_assoc 127),←Nat.mul_pow,←Nat.mul_pow] at z
    exact z
  have b : 29*cost n k * 500^n ≤ 29*EastScan.cost n * 500^n + 45*(905^n*2^k) := by
    have z := Nat.mul_le_mul_right (5^n) (overhead n k A)
    unfold power at z
    rw [Nat.add_mul,Nat.mul_assoc (29*_),(Nat.mul_assoc (29*_)),(Nat.mul_assoc (weight A)),
      Nat.mul_right_comm (181^n),←Nat.mul_pow,←Nat.mul_pow] at z
    exact z
  have c := slope h
  rw [Nat.mul_assoc] at a
  rw [Nat.mul_assoc 29, Nat.mul_assoc 29] at b
  omega

end Ruliology.CellularAutomata.Rule30Orbit.PastScan

/-!
An exact finite test for the scheduling predicate on the actual singleton.
No eventual periodicity is assumed, and no infinite center comparison is used.
-/
namespace Ruliology.CellularAutomata.Rule30Orbit.LocalEvent
open Rule30Jen Rule30Prize Sight Flux Phase Black WestTree
set_option maxHeartbeats 2000000

def Centers (x y b : Nat) :=
    ∀ t, t≤b → center (x+t)=center (y+t)

def East (x y N : Nat) :=
    ∀ j, j<N → E x (j+1) 0=E y (j+1) 0

def Test (k h N x y d : Nat) :=
    x<y ∧ h ∣ y-x ∧ y-x≤k ∧ d<y ∧ d≤2*k ∧ splitAt orbit x y d ∧
      East x y N ∧ Centers x y (d+1)

/-- When the centers match through d, the first western spatial mismatch
at distance d+1 is equivalent to the first temporal mismatch at tick d. -/
theorem transport {x y d : Nat} (c : Centers x y d) :
    splitAt orbit x y d ↔ Split a x y d := by
  have b (n : Nat) (l : n≤d+1) :
      low x n=low y n ↔ ∀ k, k<n → a (x+k)=a (y+k) := by
    apply Relay.view
    intro i bound
    rw [Local.center_drive,Local.center_drive,c i (by omega),Nat.add_assoc x i 1,
      Nat.add_assoc y i 1,c (i+1) (by omega)]
  rw [←fork_iff,Depth.Fork,b d (by omega),Ne,b (d+1) (by omega)]
  constructor
  · rintro ⟨same,diff⟩
    refine ⟨same,fun z => diff (fun i l => ?_)⟩
    by_cases u : i=d
    · subst i;exact z
    exact same i (by omega)
  · rintro ⟨same,diff⟩
    exact ⟨same,fun z => diff (z d (by omega))⟩

/-- A mismatching pair of western inputs admits the gate exactly when
the equal center readings extend by the extra tick. -/
theorem gate_iff {x y d : Nat} (a0 : a (x+d)≠a (y+d)) :
    Gate x y 0 d ↔ Centers x y (d+1) := by
  have extend : center (x+d)=center (y+d) →
      (center (x+d)=false ∧ e (x+d)≠e (y+d) ↔
        center (x+(d+1))=center (y+(d+1))) := by
    intro eq
    rw [←Nat.add_assoc,←Nat.add_assoc]
    change _ ↔ rule (a (x+d)) (center (x+d)) (e (x+d))=
      rule (a (y+d)) (center (y+d)) (e (y+d))
    rw [←eq]
    exact (show ∀ a b l r c : Bool, a≠b →
      (c=false ∧ l≠r ↔ rule a c l=rule b c r) by decide) _ _ _ _ _ a0
  constructor
  · intro g t l
    by_cases u : t≤d
    · exact g.1 0 (by omega) t u
    rw [show t=d+1 by omega]
    exact (extend (g.1 0 (by omega) d (by omega))).mp g.2
  · intro c
    refine ⟨?_,(extend (c d (by omega))).mpr (c (d+1) (by omega))⟩
    intro i hi t ht
    rw [show i=0 by omega]
    exact c t (by omega)

private theorem firstEast {x y t : Nat} (z : E x (t+1) 0≠E y (t+1) 0) :
    ∃ n, n≤t ∧ East x y n ∧ E x (n+1) 0≠E y (n+1) 0 := by
  induction t using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j<k ∧ E x (j+1) 0≠E y (j+1) 0
    · obtain ⟨j,u,v⟩ := h
      obtain ⟨n,l,q,z⟩ := ih j u v
      exact ⟨n,by omega,q,z⟩
    exact ⟨k,by omega,fun j u => Classical.byContradiction (fun e => h ⟨j,u,e⟩),z⟩

theorem gate_east {x y d : Nat} (g : Gate x y 0 d) :
    ∃ n, n≤d ∧ East x y n ∧ E x (n+1) 0≠E y (n+1) 0 := by
  have hit : ∃ i, i≤d ∧ E x (i+1) 0≠E y (i+1) 0 := by
    apply Classical.byContradiction
    intro no
    obtain ⟨f,h,u,_⟩ := climb g (d+1) (fun j z =>
      Classical.byContradiction (fun e => no ⟨j,by omega,e⟩))
    have := (u (d+1) (by omega)).1
    omega
  obtain ⟨i,hi,b⟩ := hit
  obtain ⟨n,l,q,z⟩ := firstEast b
  exact ⟨n,by omega,q,z⟩

/-- No gate schedule needs guessing. The first two horizontal splits
and the common finite center prefix already encode the full chain. -/
theorem two_iff {x y m n d : Nat} :
    TwoSided x y m n d ↔
    d+m<y ∧ splitAt orbit x y d ∧ East x y n ∧ E x (n+1) 0≠E y (n+1) 0 ∧
      Centers x y (d+1) := by
  constructor
  · rintro ⟨l,_,s,w,u,v,f,r,g,_⟩
    have a0 := (g 0 (by omega)).2.2
    rw [r] at a0
    exact ⟨l,w,u,v,(gate_iff s.2).mp a0⟩
  · rintro ⟨l,w,u,v,c⟩
    have s := (transport (d:=d) (fun t ht => c t (by omega))).mp w
    have g := (gate_iff s.2).mpr c
    have ch := climb g n u
    have b : n≤d := by
      obtain ⟨f,h,q,_⟩ := ch
      have := (q n (by omega)).1
      omega
    exact ⟨l,b,s,w,u,v,ch⟩

theorem exact_iff {k h N x y d : Nat} :
    (∃ n, Schedule.Event k h N x y n d) ↔ Test k h N x y d := by
  constructor
  · rintro ⟨n,lt,dv,lag,lo,hi,z⟩
    obtain ⟨l,w,u,_,c⟩ := two_iff.mp z
    exact ⟨lt,dv,lag,l,hi,w,fun j hj => u j (by omega),c⟩
  · rintro ⟨lt,dv,lag,l,hi,w,u,c⟩
    have s := (transport (d:=d) (fun t ht => c t (by omega))).mp w
    obtain ⟨n,_,a,b⟩ := gate_east ((gate_iff s.2).mpr c)
    have low : N≤n := Nat.le_of_not_gt (fun bad => b (u n bad))
    exact ⟨n,lt,dv,lag,low,hi,two_iff.mpr ⟨l,w,a,b,c⟩⟩

theorem zero_iff {k h x y d : Nat} :
    (∃ n, Schedule.Event k h 0 x y n d) ↔
    x<y ∧ h ∣ y-x ∧ y-x≤k ∧ d<y ∧ d≤2*k ∧ splitAt orbit x y d ∧
      Centers x y (d+1) := by
  rw [exact_iff,Test]
  simp [East]

/-- At threshold zero only the two temporal traces at sites 0 and -1
are needed. The test need not read either half of the initial rows. -/
theorem traces_iff {k h x y d : Nat} :
    (∃ n, Schedule.Event k h 0 x y n d) ↔
    x<y ∧ h ∣ y-x ∧ y-x≤k ∧ d<y ∧ d≤2*k ∧ Split a x y d ∧
      Centers x y (d+1) := by
  rw [zero_iff]
  constructor
  · rintro ⟨l,b,q,u,v,w,c⟩
    exact ⟨l,b,q,u,v,(transport (fun t ht => c t (by omega))).mp w,c⟩
  · rintro ⟨l,b,q,u,v,w,c⟩
    exact ⟨l,b,q,u,v,(transport (fun t ht => c t (by omega))).mpr w,c⟩

end Ruliology.CellularAutomata.Rule30Orbit.LocalEvent

namespace Ruliology.CellularAutomata.Rule30Orbit.Short
open Rule30Jen Rule30Prize WestTree Sight Flux LocalEvent Coupling Black
set_option maxHeartbeats 2800000

/-- The entire west comparison ends by the later age. This uses
the singleton's actual exterior and moving left edge via Depth.first. -/
theorem collision {x y N : Nat} (p : x<y) (s : Same x y) (e : East x y N) :
    ∃ n d, N≤n ∧ TwoSided x y 0 n d := by
  have z : low x 0 = low y 0 := by simp [low,Nat.mod_one]
  obtain ⟨d,_,b,w⟩ := Depth.first p z
  have u := (fork_iff _ _ _).mp w
  have v := (transport (d:=d) (x:=x) (y:=y) (fun i _ => s i)).mp u
  obtain ⟨n,_,a,r⟩ := gate_east ((gate_iff v.2).mpr (fun i _ => s i))
  exact ⟨n,d,Nat.le_of_not_gt (fun f => r (e n f)),
    two_iff.mpr ⟨b,u,a,r,fun i _ => s i⟩⟩

/-- An arbitrary code for the N eastern bits. It needs to decode only
on starts in the same phase in the given tail. -/
def Codec (h A N M : Nat) (c : Nat → Nat) :=
    (∀ t, A≤t → c t<M) ∧
    ∀ x y, A≤x → x<y → x%h=y%h → c x=c y → East x y N

def Pair (h N K t x y n d : Nat) :=
    t≤x ∧ x<y ∧ y≤t+K ∧ h ∣ y-x ∧ N≤n ∧ TwoSided x y 0 n d

def Cover (h N K A : Nat) :=
    ∀ t, A≤t → ∃ x y n d, Pair h N K t x y n d

theorem cover {h T N M A : Nat} (pos : 0<h) (rep : Regular h T) (age : T≤A)
    {c : Nat → Nat} (code : Codec h A N M c) : Cover h N (M*h) A := by
  intro t l
  let f := fun i => c (t+i*h)
  have coll : ∃ i j, i<j ∧ j≤M ∧ f i=f j := by
    apply Classical.byContradiction
    intro no
    have b := Rule30LeftUnbounded.pigeonhole M (M+1) f
      (fun i _ => code.1 _ (by omega))
      (fun i j r u e => by
        rcases Nat.lt_trichotomy i j with v|v|v
        · exact False.elim (no ⟨i,j,v,by omega,e⟩)
        · exact v
        · exact False.elim (no ⟨j,i,v,by omega,e.symm⟩))
    omega
  obtain ⟨i,j,b,r,e⟩ := coll
  have u := Nat.mul_lt_mul_of_pos_right b pos
  have d := Nat.mul_le_mul_right h r
  have m : (t+i*h)%h=(t+j*h)%h := by rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
  have same := aligned rep (by omega : T≤t+i*h) (by omega : T≤t+j*h) m rfl
  obtain ⟨n,w,g,v⟩ := collision (by omega) same (code.2 _ _ (by omega) (by omega) m e)
  refine ⟨t+i*h,t+j*h,n,w,by omega,by omega,by omega,⟨j-i,?_⟩,g,v⟩
  rw [Nat.mul_comm h,Nat.sub_mul];omega

/-- A second pair ending just before the first split must itself
split soon. No asymptotic or large-age hypothesis. -/
theorem deadline {h N K A : Nat} (r : Cover h N K A) :
    ∃ x y n d, A≤x ∧ y≤2*A+K ∧ y+d<2*(A+K) ∧ Schedule.Event K h N x y n d := by
  obtain ⟨x,y,n,d,l,b,u,v,p,g⟩ := r A (Nat.le_refl _)
  have f : d<y := g.1
  by_cases w : d≤2*K
  · exact ⟨x,y,n,d,l,by omega,by omega,b,v,by omega,p,w,g⟩
  let t := y+d-2*K
  have z : t+2*K=y+d ∧ A≤t ∧ t<2*A := by unfold t;omega
  obtain ⟨X,Y,a,D,L,B,U,V,P,G⟩ := r t z.2.1
  suffices h1 : Y+D≤y+d from
    ⟨X,Y,a,D,by omega,by omega,by omega,B,V,by omega,P,by omega,G⟩
  apply Classical.byContradiction
  intro high
  let q := Y-X
  have k0 : 0<q ∧ q≤K := by unfold q;omega
  have eq (j : Nat) (lo : x+d≤j) (hi : j≤y+d) : Sight.a (j-q)=Sight.a j := by
    have a1 := G.2.2.1.1 (j-Y) (by omega)
    rwa [show X+(j-Y)=j-q by unfold q;omega,show Y+(j-Y)=j by omega] at a1
  have c := g.2.2.1.1 (d-q) (by omega)
  rw [show x+(d-q)=x+d-q by omega,show y+(d-q)=y+d-q by omega] at c
  exact g.2.2.1.2 ((eq _ (by omega) (by omega)).symm.trans
    (c.trans (eq _ (by omega) (by omega))))

theorem raw (h A N : Nat) :
    Codec h A N (2^N) (fun t => Rule30LeftUnbounded.code (fun j => E t (j+1) 0) N) :=
  ⟨fun _ _ => Rule30LeftUnbounded.code_lt _ _,fun x y _ _ _ z =>
    Rule30LeftUnbounded.code_inj (fun j => E x (j+1) 0) (fun j => E y (j+1) 0) N z⟩

theorem no_wait {h T : Nat} (pos : 0<h) (rep : Regular h T) (N A : Nat) (old : T≤A) :
    ∃ x y n d, A≤x ∧ y≤2*A+2^N*h ∧ y+d<2*(A+2^N*h) ∧
      Schedule.Event (2^N*h) h N x y n d :=
  deadline (cover pos rep old (raw _ _ _))

end Ruliology.CellularAutomata.Rule30Orbit.Short

namespace Ruliology.CellularAutomata.Rule30Orbit.Greater
open Rule30Jen Rule30Prize WestTree Short Flux LocalEvent Coupling
set_option maxHeartbeats 2000000

def Past (k x y : Nat) := ∀ i, i<k → center (x-(i+1))=center (y-(i+1))

theorem past {h T k x y : Nat} (r : Regular h T)
    (l : T+k≤x) (u : x<y) (m : x%h=y%h) : Past k x y := by
  intro i b
  have a := Nat.mod_add_div x h
  have b' := Nat.mod_add_div y h
  rw [Nat.mul_comm h] at a b'
  have z : x-(i+1)+y/h*h=y-(i+1)+x/h*h := by omega
  rw [←periodic_mul (f:=center) r (y/h) (x-(i+1)) (by omega),z,periodic_mul (f:=center) r _ _ (by omega)]

theorem codec {h T k A : Nat} (r : Regular h T) (old : T+k≤A) :
    Codec h A k (EastScan.cost k) (EastScan.code k) := by
  refine ⟨fun t _ => EastScan.lt _ _,fun x y b l m e j v => ?_⟩
  unfold E
  simpa using EastScan.equal (by omega : k≤x) (by omega : k≤y)
    (past r (by omega) l m) e j v

theorem deadline {h T k A : Nat} (hp : 0<h) (r : Regular h T) (old : T+k≤A) :
    ∃ x y n d, A≤x ∧ y≤2*A+(EastScan.cost k)*h ∧ y+d<2*(A+(EastScan.cost k)*h) ∧
      Schedule.Event ((EastScan.cost k)*h) h k x y n d :=
  Short.deadline (cover hp r (by omega) (codec r old))

/-- An entirely finite relation on two actual ages. No assumed phase
and no bound on the lag except what the ages themselves impose. -/
def Joined (k x y : Nat) :=
    x<y ∧ Past k x y ∧ ∃ n d, k≤n ∧ TwoSided x y 0 n d

theorem join {h T k x y : Nat} (r : Regular h T) (l : T+k≤x)
    (u : x<y) (m : x%h=y%h) (e : EastScan.code k x=EastScan.code k y) :
    Joined k x y := by
  refine ⟨u,past r l u m,?_⟩
  have s := aligned r (by omega : T≤x) (by omega : T≤y) m rfl
  exact collision u s ((codec r l).2 _ _ (by omega) u m e)

theorem window {x y k : Nat} (p : Joined k x y) :
    ∀ i : Int, -↑(k:Nat)≤i → i≤↑(k:Nat) → cell x i=cell y i := by
  obtain ⟨_,_,n,d,g,z⟩ := p
  have nd := z.2.1
  obtain ⟨_,w,b,_,c⟩ := two_iff.mp z
  intro i l u
  rcases Int.lt_trichotomy i 0 with h|h|h
  · have a := w.1 ((-i).toNat-1) (by omega)
    unfold Black.orbit at a
    rwa [show -(↑((-i).toNat-1+1:Nat):Int)=i by omega] at a
  · subst i; exact c 0 (by omega)
  · have a := b (i.toNat-1) (by omega)
    unfold E at a
    rwa [show (↑(i.toNat-1+1:Nat):Int)=i by omega] at a

/-- No q distinct earlier ages making the required observations with y. -/
def Poor (k q y : Nat) :=
    ¬∃ f : Nat → Nat, (∀ i, i<q → Joined k (f i) y) ∧
      ∀ i j, i<j → j<q → f i<f j

private def bucket (h k x : Nat) := (EastScan.code k x)*h + x%h

private theorem digit_lt {b m u v : Nat} (a : u<m) (c : v<b) :
    u*b+v<m*b := by
  have t := Nat.mul_le_mul_right b (show u+1≤m by omega)
  rw [Nat.succ_mul] at t;omega

private theorem digits {b u v i j : Nat} (a : i<b) (c : j<b) (e : u*b+i=v*b+j) :
    u=v ∧ i=j := by
  rcases Nat.lt_trichotomy u v with l|l|l
  · have := digit_lt l a;omega
  · subst v;exact ⟨rfl,by omega⟩
  · have := digit_lt l c;omega

/-- Number of earlier visits to b after the cutoff, before age y. -/
private def rank (a : Nat → Nat) (T b : Nat) : Nat → Nat
  | 0 => 0
  | y+1 => rank a T b y + if T≤y ∧ a y=b then 1 else 0

private theorem listVisits (a : Nat → Nat) (T b y : Nat) :
    ∃ f : Nat → Nat, (∀ i, i<rank a T b y → T≤f i ∧ f i<y ∧ a (f i)=b) ∧
      ∀ i j, i<j → j<rank a T b y → f i<f j := by
  induction y with
  | zero => exact ⟨fun _ => 0,by simp [rank],by simp [rank]⟩
  | succ y ih =>
    obtain ⟨f,v,m⟩ := ih
    rw [rank]
    by_cases e : T≤y ∧ a y=b
    · rw [ite_eq_left e]
      refine ⟨fun i => if i=rank a T b y then y else f i,?_,?_⟩
      · intro i l
        dsimp only
        split
        · exact ⟨e.1,by omega,e.2⟩
        obtain ⟨g,h,d⟩ := v i (by omega)
        exact ⟨g,by omega,d⟩
      · intro i j l h
        dsimp only
        rw [ite_eq_right (by omega)]
        split
        · exact (v i (by omega)).2.1
        exact m i j l (by omega)
    rw [ite_eq_right e,Nat.add_zero]
    refine ⟨f,fun i l => ?_,m⟩
    obtain ⟨g,h,d⟩ := v i l
    exact ⟨g,by omega,d⟩

private theorem visits_grow {a : Nat → Nat} {T b x y : Nat} (l : T≤x) (u : x<y) (e : a x=b) :
    rank a T b x<rank a T b y := by
  induction y with
  | zero => omega
  | succ y ih =>
    rw [rank]
    by_cases h : x=y
    · subst y;rw [ite_eq_left ⟨l,e⟩];omega
    have := ih (by omega)
    omega

/-- A label for y consisting of its phase, its eastern code, and
the number of earlier visits to that class. Give exceptional early
ages their own labels. -/
private def label (T h k q y : Nat) :=
  if y<T+k then y else
    T+k + (bucket h k y * q + rank (bucket h k) (T+k) (bucket h k y) y)

private theorem rank_small {T h k q y : Nat} (p : 0<h) (r : Regular h T)
    (b : Poor k q y) :
    rank (bucket h k) (T+k) (bucket h k y) y < q := by
  apply Classical.byContradiction
  intro z
  obtain ⟨f,a,l⟩ := listVisits (bucket h k) (T+k) (bucket h k y) y
  apply b
  refine ⟨f,fun i v => ?_,fun i j u g => l i j u (by omega)⟩
  obtain ⟨c,d,e⟩ := a i (by omega)
  have m := digits (Nat.mod_lt _ p) (Nat.mod_lt _ p) e
  exact join r c d m.2 m.1

private theorem limit {T h k q y : Nat} (p : 0<h) (r : Regular h T)
    (b : Poor k q y) : label T h k q y<T+k+(EastScan.cost k)*h*q := by
  have m : bucket h k y<(EastScan.cost k)*h := digit_lt (EastScan.lt k y) (Nat.mod_lt _ p)
  have a := digit_lt m (rank_small p r b)
  unfold label;split <;> omega

private theorem separate {T h k q x y : Nat} (p : 0<h) (r : Regular h T)
    (c : Poor k q x) (d : Poor k q y) (l : x<y) :
    label T h k q x ≠ label T h k q y := by
  unfold label
  split <;> split <;> intro e <;> try omega
  have m := digits (rank_small p r c) (rank_small p r d) (Nat.add_left_cancel e)
  have z := visits_grow (T:=T+k) (by omega) l m.1
  rw [m.1] at m
  omega

/-- For fixed k,q, across the *entire* orbit there are at most
T+k+q·h·(EastScan.cost k) ages with fewer than q earlier cancellation partners. -/
theorem budget {T h k q L : Nat} (p : 0<h) (r : Regular h T)
    (y : Nat → Nat) (s : ∀ i j, i<j → j<L → y i<y j)
    (b : ∀ i, i<L → Poor k q (y i)) :
    L≤T+k+(EastScan.cost k)*h*q := by
  apply Rule30LeftUnbounded.pigeonhole _ _ (fun i => label T h k q (y i))
    (fun i v => limit p r (b i v))
  intro i j u v e
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (separate p r (b i u) (b j v) (s i j l v) e)
  · exact l
  · exact False.elim (separate p r (b j v) (b i u) (s j i l u) e.symm)

/-- This is a sufficient condition without a candidate period or onset
in the test. The chosen widths, ages and quotas may depend on C. -/
def Excess :=
  ∀ C : Nat, ∃ k q L : Nat, 0<q ∧ C+k+(EastScan.cost k)*C*q<L ∧ ∃ y : Nat → Nat,
    (∀ i j, i<j → j<L → y i<y j) ∧ ∀ i, i<L → Poor k q (y i)

theorem problem1_of_excess (v : Excess) : Problem1 := by
  rintro ⟨T,h,p,r⟩
  obtain ⟨k,q,L,_,a,y,s,b⟩ := v (T+h)
  have u := budget p r y s b
  have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left (EastScan.cost k) (show h≤T+h by omega))
  omega

end Ruliology.CellularAutomata.Rule30Orbit.Greater

namespace Ruliology.CellularAutomata.Rule30Orbit.Rates
open Rule30Jen Rule30Prize WestTree Sight Flux Phase Coupling Greater Cluster
set_option maxHeartbeats 2500000

/-- Any uniform cover forces arbitrarily late pairs in it with the
smaller delay bound K, by the aperiodicity of the west head. -/
theorem tight {h T N K A₀ : Nat} (hp : 0<h) (q : Regular h T)
    (r : Short.Cover h N K A₀) (A : Nat) :
    ∃ x p n d, A≤x ∧ T≤x ∧ 0<p ∧ h ∣ p ∧ p≤K ∧ N≤n ∧ n≤d ∧
      d≤K ∧ TwoSided x (x+p) 0 n d := by
  have ne : ¬EventuallyPeriodic a := fun s =>
    not_adjacent (-1) s (show EventuallyPeriodic center from ⟨T,h,hp,q⟩)
  obtain ⟨t,l,o⟩ := distinct ne (A+T+A₀) K
  obtain ⟨x,y,n,d,b,g,u,f,j,z⟩ := r t (by omega)
  refine ⟨x,y-x,n,d,by omega,by omega,by omega,f,by omega,j,z.2.1,?_,?_⟩
  · apply Classical.byContradiction
    intro bad
    apply o (y-t) (y-x)
    refine ⟨by omega,by omega,by omega,fun i v => ?_⟩
    rw [show t+(y-t)-(y-x)=x by omega, show t+(y-t)=y by omega]
    exact z.2.2.1.1 i (by omega)
  rwa [show x+(y-x)=y by omega]

/- Selection proof adapted from the frozen Cluster module. -/
private theorem select {q : Nat → Nat → Prop} (k : Nat)
    (every : ∀ A, ∃ i, i≤k ∧ ∃ x, A≤x ∧ q i x) :
    ∃ i, i≤k ∧ ∀ A, ∃ x, A≤x ∧ q i x := by
  induction k with
  | zero =>
    refine ⟨0,by omega,fun A => ?_⟩
    obtain ⟨i,u,e⟩ := every A
    rwa [show i=0 by omega] at e
  | succ k ih =>
    by_cases b : ∀ A, ∃ x, A≤x ∧ q (k+1) x
    · exact ⟨_,Nat.le_refl _,b⟩
    obtain ⟨A,z⟩ := Classical.not_forall.mp b
    have small (B : Nat) : ∃ i, i≤k ∧ ∃ x, B≤x ∧ q i x := by
      obtain ⟨i,u,x,l,g⟩ := every (A+B)
      by_cases e : i=k+1
      · subst i; exact False.elim (z ⟨x,by omega,g⟩)
      exact ⟨i,by omega,x,by omega,g⟩
    obtain ⟨i,l,v⟩ := ih small
    exact ⟨i,by omega,v⟩

/-- The same three numbers work for all lower age cutoffs and for
every required margin inside both original light cones. -/
theorem recurring {h T : Nat} (hp : 0<h) (q : Coupling.Regular h T) (N : Nat) :
    ∃ p n d, 0<p ∧ h ∣ p ∧ p≤EastScan.cost N*h ∧ N≤n ∧ n≤d ∧ d≤EastScan.cost N*h ∧
      ∀ A m, ∃ x, T≤x ∧ A≤x ∧ d+m<x ∧ TwoSided x (x+p) m n d := by
  let k := EastScan.cost N*h
  obtain ⟨p,bp,P⟩ := select (q:=fun p x => ∃ n d, n≤k ∧ d≤k ∧ Good h T N p n d x) k
    (fun A => by
      obtain ⟨x,p,n,d,g,a,b,c,z,u,v,w,r⟩ := tight hp q (Short.cover hp q (by omega) (codec q (Nat.le_refl (T+N)))) A
      exact ⟨p,z,x,g,n,d,Nat.le_trans v w,w,a,b,c,u,v,r⟩)
  obtain ⟨n,_,Q⟩ := select (q:=fun n x => ∃ d, d≤k ∧ Good h T N p n d x) k
    (fun A => by
      obtain ⟨x,l,n,d,g,t,y⟩ := P A
      exact ⟨n,g,x,l,d,t,y⟩)
  obtain ⟨d,bd,R⟩ := select (q:=fun d x => Good h T N p n d x) k (fun A => by
    obtain ⟨x,l,d,g,y⟩ := Q A
    exact ⟨d,g,x,l,y⟩)
  obtain ⟨_,_,_,a,b,c,e,_⟩ := R 0
  refine ⟨p,n,d,a,b,bp,c,e,bd,fun A m => ?_⟩
  obtain ⟨x,l,u,_,_,_,_,v⟩ := R (A+m+d+1)
  exact ⟨x,u,by omega,by omega,by omega,v.2⟩

end Ruliology.CellularAutomata.Rule30Orbit.Rates
