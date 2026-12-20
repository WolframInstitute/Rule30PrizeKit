module

public import Ruliology.CellularAutomata.Rule30EdgeLocation

/-!
# Distinct interior observations in the Rule 30 singleton

For every positive q, read the pair at x-1,x for 6q dates, at each x from
0 through q. A single list of q+1 start dates works simultaneously for all
sites, with all (q+1)^2 words different. The dates start at or after 2q,
are spaced either one or q+1 apart, and end by q^2+5q+1.

Use Rule30EdgeLocation in the part of the moving left edge that already
cycles. At the first prefix without an early short cycle we can instead
distinguish nearby dates by the whole prefix state. No assumed bounds
on periods of the edge, on their onsets, or on the center.

Trevor Cappallo and OpenAI Codex.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30InteriorGrid

open Rule30Jen Rule30EdgeLocation

/-- The right site is x, so at zero the pair contains the center and its
western neighbor. -/
def pairAt (t x : Nat) := (cell t ((x : Int)-1), cell t x)

def Match (n s x u y : Nat) : Prop :=
  ∀ v < n, pairAt (s+v) x = pairAt (u+v) y

/-- A vertical match gives a common row segment, measured from the
respective right sites. The sites need not be equal. -/
theorem row_of_match {n s x u y : Nat} (h : Match n s x u y)
    (hn : 0 < n) :
    SameWord (frame s) (frame u) (↑(s+x)) (↑(u+y)) (n+1) := by
  have aux : ∀ d v : Nat, d+v < n →
      cell (s+v) ((x:Int)-d-1) = cell (u+v) ((y:Int)-d-1) ∧
      cell (s+v) ((x:Int)-d) = cell (u+v) ((y:Int)-d) := by
    intro d
    induction d with
    | zero =>
      intro v hv
      simpa [pairAt] using h v (by omega)
    | succ d ih =>
      intro v hv
      have a := ih v (by omega)
      have b := ih (v+1) (by omega)
      rw [show (x:Int)-↑(d+1 : Nat) = (x:Int)-d-1 by omega,
          show (y:Int)-↑(d+1 : Nat) = (y:Int)-d-1 by omega]
      refine ⟨?_, a.1⟩
      rw [cell_left,cell_left (u+v),Nat.add_assoc,Nat.add_assoc,
          show (x:Int)-d-1+1 = (x:Int)-d by omega,
          show (y:Int)-d-1+1 = (y:Int)-d by omega,b.1,a.1,a.2]
  intro i hi
  simp only [frame,Nat.add_zero]
  cases i with
  | zero =>
    rw [show (↑(s+x : Nat):Int)-↑(0:Nat)-s = x-↑(0:Nat) by omega,
        show (↑(u+y : Nat):Int)-↑(0:Nat)-u = y-↑(0:Nat) by omega]
    exact (aux 0 0 hn).2
  | succ i =>
    rw [show (↑(s+x : Nat):Int)-↑(i+1:Nat)-s = (x:Int)-i-1 by omega,
        show (↑(u+y : Nat):Int)-↑(i+1:Nat)-u = (y:Int)-i-1 by omega]
    exact (aux i 0 (by omega)).1

private def Short (q k : Nat) : Prop :=
  ∃ p : Nat, 0 < p ∧ p ≤ q ∧ ∀ t : Nat, k+q ≤ t →
    ∀ i : Int, i ≤ k → frame (t+p) 0 i = frame t 0 i

/-- Returning to a prefix state makes its whole subsequent orbit repeat. -/
private theorem repeat_prefix {s u k : Nat}
    (h : ∀ i : Int, i ≤ k → frame s 0 i = frame u 0 i) (v : Nat) :
    ∀ i : Int, i ≤ k → frame (s+v) 0 i = frame (u+v) 0 i := by
  suffices ht : ∀ i : Int, i ≤ k → frame s v i = frame u v i by
    simpa [frame] using ht
  induction v with
  | zero => exact h
  | succ v ih =>
    intro i hi
    rw [frame_law,frame_law u, ih _ (by omega), ih _ (by omega), ih _ hi]

private theorem no_repeat {q l s u k : Nat} (bad : ¬Short q l)
    (a : l ≤ s) (b : s ≤ l+q) (c : l ≤ u) (d : u ≤ l+q) (e : l ≤ k)
    (h : ∀ i : Int, i ≤ k → frame s 0 i = frame u 0 i) : s = u := by
  have ordered : ∀ v w : Nat, l ≤ v → v < w → w ≤ l+q →
      (∀ i : Int, i ≤ k → frame v 0 i = frame w 0 i) → False := by
    intro v w hv lt hw eq
    apply bad
    refine ⟨w-v, by omega, by omega, ?_⟩
    intro t ht i hi
    have z := repeat_prefix eq (t-v) i (by omega)
    rw [show v+(t-v) = t by omega, show w+(t-v) = t+(w-v) by omega] at z
    exact z.symm
  by_cases su : s < u
  · exact (ordered s u a su d h).elim
  by_cases us : u < s
  · exact (ordered u s c us b (fun i hi => (h i hi).symm)).elim
  omega

/-- A period of a larger prefix also works back to the earlier cycling
date of a smaller one. No common numerical period estimate is needed. -/
private theorem earlier {q a b p : Nat} (ha : Short q a) (ab : a ≤ b)
    (tail : ∀ t : Nat, b+q ≤ t →
       ∀ i : Int, i ≤ b → frame (t+p) 0 i = frame t 0 i)
    (s : Nat) (hs : a+q ≤ s) (i : Int) (hi : i ≤ a) :
    frame (s+p) 0 i = frame s 0 i := by
  obtain ⟨d,hd,_,r⟩ := ha
  suffices h : ∀ n t : Nat, a+q ≤ t → b+q ≤ t+n →
      frame (t+p) 0 i = frame t 0 i from h (b+q) s hs (by omega)
  intro n
  induction n with
  | zero =>
    intro t _ ht
    exact tail t ht i (by omega)
  | succ n ih =>
    intro t ht hn
    have h := ih (t+d) (by omega) (by omega)
    rw [show t+d+p = t+p+d by omega, r (t+p) (by omega) i hi, r t ht i hi] at h
    exact h

private theorem to_cycles {a s p : Nat}
    (h : ∀ t : Nat, s ≤ t → ∀ i : Int, i ≤ a → frame (t+p) 0 i = frame t 0 i) :
    Cycles (frame s) a p := by
  intro v
  simpa only [frame,Nat.add_zero,Nat.add_assoc] using
    And.intro (h (s+v) (by omega) a (by omega))
              (h (s+v) (by omega) (↑a-1) (by omega))

private theorem common {q a b s u : Nat} (ha : Short q a) (hb : Short q b)
    (hs : a+q ≤ s) (hu : b+q ≤ u) :
    ∃ p : Nat, 0 < p ∧ p ≤ q ∧ Cycles (frame s) a p ∧ Cycles (frame u) b p := by
  by_cases h : a ≤ b
  · obtain ⟨p,hp,pq,r⟩ := hb
    exact ⟨p,hp,pq,to_cycles (fun t ht => earlier ha h r t (by omega)),
      to_cycles (fun t ht => r t (by omega))⟩
  · obtain ⟨p,hp,pq,r⟩ := ha
    exact ⟨p,hp,pq,to_cycles (fun t ht => r t (by omega)),
      to_cycles (fun t ht => earlier hb (by omega) r t (by omega))⟩

/-- When the observed row reaches the edge, the black at index zero
already locates it. -/
private theorem padded {s u a b n : Nat} (ha : a ≤ n) (hb : b ≤ n)
    (eq : SameWord (frame s) (frame u) a b (n+1)) :
    a = b ∧ ∀ i : Int, i ≤ a → frame s 0 i = frame u 0 i := by
  have ab : a = b := by
    by_cases h : b < a
    · have e := eq a (by omega)
      rw [show (a:Int)-a = 0 by omega,(frame_edge s).1,(frame_edge u).2 _ (by omega)] at e
      contradiction
    by_cases h : a < b
    · have e := eq b (by omega)
      rw [show (b:Int)-b = 0 by omega,(frame_edge u).1,(frame_edge s).2 _ (by omega)] at e
      contradiction
    omega
  refine ⟨ab, ?_⟩
  intro i hi
  by_cases neg : i < 0
  · rw [(frame_edge s).2 _ neg, (frame_edge u).2 _ neg]
  have e := eq ((a:Int)-i).toNat (by omega)
  rwa [show (a:Int)-↑((a:Int)-i).toNat = i by omega,
       show (b:Int)-↑((a:Int)-i).toNat = i by omega] at e

/-- Look 2q+1 cells west. If both prefixes there already cycle, recover
the entire row to the west as well as the location. -/
private theorem anchor {q s u a b k j : Nat}
    (ak : a = k+2*q+1) (bj : b = j+2*q+1)
    (hk : Short q k) (hj : Short q j) (hs : k+q ≤ s) (hu : j+q ≤ u)
    (eq : SameWord (frame s) (frame u) a b (6*q+1)) :
    a = b ∧ ∀ i : Int, i ≤ a → frame s 0 i = frame u 0 i := by
  obtain ⟨p,hp,pq,ps,pu⟩ := common hk hj hs hu
  have seg : SameWord (frame s) (frame u) k j (2*p) := by
    intro i hi
    have e := eq (2*q+1+i) (by omega)
    rwa [show (a:Int)-↑(2*q+1+i:Nat) = (k:Int)-i by omega,
         show (b:Int)-↑(2*q+1+i:Nat) = (j:Int)-i by omega] at e
  have kj := locate (frame_law s) (frame_law u) (frame_edge s) (frame_edge u)
      (by omega) hp ps pu seg
  refine ⟨by omega, ?_⟩
  intro i hi
  by_cases ik : i ≤ k
  · have e := recover (frame_law s) (frame_law u) hp ps pu seg ((k:Int)-i).toNat 0
    rwa [show (k:Int)-↑((k:Int)-i).toNat = i by omega,
         show (j:Int)-↑((k:Int)-i).toNat = i by omega] at e
  have e := eq ((a:Int)-i).toNat (by omega)
  rwa [show (a:Int)-↑((a:Int)-i).toNat = i by omega,
       show (b:Int)-↑((a:Int)-i).toNat = i by omega] at e


/-- The dates and sites are both identified by the observed word. -/
def Distinct (q start step : Nat) : Prop :=
  ∀ i ≤ q, ∀ j ≤ q, ∀ x ≤ q, ∀ y ≤ q,
    Match (6*q) (start + i*step) x (start + j*step) y → i = j ∧ x = y

private theorem consecutive {q l : Nat} (hq : 0 < q)
    (bad : ¬Short q l) (before : ∀ k, 2*q ≤ k → k < l → Short q k) :
    Distinct q l 1 := by
  intro i hi j hj x hx y hy eq
  simp only [Nat.mul_one] at eq
  have row := row_of_match eq (by omega)
  let s := l+i
  let u := l+j
  have known : s+x = u+y ∧
      ∀ z : Int, z ≤ ↑(s+x) → frame s 0 z = frame u 0 z := by
    by_cases early : l ≤ 4*q
    · exact padded (by omega) (by omega) row
    let k := s+x-(2*q+1)
    let h := u+y-(2*q+1)
    have ks := before k (by omega) (by omega)
    have hu := before h (by omega) (by omega)
    exact anchor (by omega) (by omega) ks hu (by omega) (by omega) row
  have same := no_repeat (s:=s) (u:=u) (k:=s+x) bad (by omega)
      (by omega) (by omega) (by omega) (by omega) known.2
  have := known.1
  constructor <;> omega

private theorem spread {q : Nat} (hq : 0 < q)
    (good : ∀ k, 2*q ≤ k → k ≤ q*q+4*q → Short q k) :
    Distinct q (4*q+1) (q+1) := by
  intro i hi j hj x hx y hy eq
  have row := row_of_match eq (by omega)
  let k := 2*q+i*(q+1)+x
  let h := 2*q+j*(q+1)+y
  have cap : q*(q+1) = q*q+q := by rw [Nat.mul_add,Nat.mul_one]
  have ic := Nat.mul_le_mul_right (q+1) hi
  have jc := Nat.mul_le_mul_right (q+1) hj
  have ks := good k (by omega) (by omega)
  have hu := good h (by omega) (by omega)
  have ij := (anchor (a:=4*q+1+i*(q+1)+x) (b:=4*q+1+j*(q+1)+y)
    (s:=4*q+1+i*(q+1)) (u:=4*q+1+j*(q+1))
    (by omega) (by omega) ks hu (by omega) (by omega) row).1
  have sep : ∀ r v : Nat, r < v → r*(q+1)+q < v*(q+1) := by
    intro r v lt
    have lim := Nat.mul_le_mul_right (q+1) lt
    rw [Nat.succ_mul] at lim
    omega
  have e : i = j := by
    by_cases t : i < j
    · have := sep i j t
      omega
    by_cases t : j < i
    · have := sep j i t
      omega
    omega
  subst j
  exact ⟨rfl, by omega⟩

private theorem first {q m : Nat} (bad : ¬Short q m) (lo : 2*q ≤ m) :
    ∃ l, 2*q ≤ l ∧ l ≤ m ∧ ¬Short q l ∧
      ∀ k, 2*q ≤ k → k < l → Short q k := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∀ k, 2*q ≤ k → k < m → Short q k
    · exact ⟨m,lo,Nat.le_refl m,bad,h⟩
    apply Classical.byContradiction
    intro no
    apply h
    intro k hk km
    apply Classical.byContradiction
    intro miss
    obtain ⟨l,a,b,c,d⟩ := ih k km miss hk
    exact no ⟨l,a,by omega,c,d⟩

/-- A quadratic number of distinct pair words, all starting well inside
the singleton and using the very same q+1 dates at all q+1 sites. -/
theorem interior_grid (q : Nat) (hq : 0 < q) :
    ∃ start step : Nat, 2*q ≤ start ∧ (step = 1 ∨ step = q+1) ∧
      start + q*step ≤ q*q+5*q+1 ∧ Distinct q start step := by
  by_cases good : ∀ k, 2*q ≤ k → k ≤ q*q+4*q → Short q k
  · refine ⟨4*q+1,q+1,by omega,Or.inr rfl,?_,spread hq good⟩
    rw [Nat.mul_add,Nat.mul_one]
    omega
  apply Classical.byContradiction
  intro no
  apply good
  intro m hm cap
  apply Classical.byContradiction
  intro bad
  obtain ⟨l,a,b,c,d⟩ := first bad hm
  apply no
  refine ⟨l,1,a,Or.inl rfl,?_,consecutive hq c d⟩
  rw [Nat.mul_one]
  omega

end Ruliology.CellularAutomata.Rule30InteriorGrid
