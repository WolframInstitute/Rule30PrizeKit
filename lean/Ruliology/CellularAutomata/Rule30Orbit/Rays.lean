module

public import Ruliology.CellularAutomata.Rule30LeftUnbounded
public import Ruliology.CellularAutomata.Rule30Orbit.Ancestry
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization

/-!
# Rule 30 orbit comparisons — Rays

Propagate observations within light cones. Turn diagonal bias and missed
ray deadlines into obstructions to a common period.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Diamond
open Rule30Jen Rule30Realization
set_option maxHeartbeats 2500000

def tile (a : Fin 5) (b : Fin 8) : Bool :=
  ([7,19,123,18,126].getD a.val 0 : Nat).testBit b.val

def B (t : Nat) (i : Int) : Bool :=
  tile ⟨t%5,by omega⟩ ⟨((i+t)%8).toNat,by omega⟩

private theorem table : ∀ (a : Fin 5) (b : Fin 8),
    tile (a+1) (b+2) = rule (tile a b) (tile a (b+1)) (tile a (b+2)) := by decide

theorem law (t : Nat) (i : Int) :
    B (t+1) i = rule (B t (i-1)) (B t i) (B t (i+1)) := by
  let a : Fin 5 := ⟨t%5,by omega⟩
  let b : Fin 8 := ⟨((i-1+t)%8).toNat,by omega⟩
  have a1 : (⟨(t+1)%5, by omega⟩ : Fin 5)=a+1 := by
    apply Fin.ext;change (t+1)%5=(t%5+1)%5;omega
  have b1 : (⟨((i+t)%8).toNat, by omega⟩ : Fin 8)=b+1 := by
    apply Fin.ext;change ((i+t)%8).toNat=(((i-1+t)%8).toNat+1)%8;omega
  have b2 : (⟨((i+1+t)%8).toNat, by omega⟩ : Fin 8)=b+2 := by
    apply Fin.ext;change ((i+1+t)%8).toNat=(((i-1+t)%8).toNat+2)%8;omega
  simp only [B,a1,show i+↑(t+1:Nat)=i+1+t by omega,b1,b2]
  exact table a b

theorem white {t : Nat} {i : Int} (w : (i+t)%8=7) : B t i=false := by
  have h : (⟨((i+t)%8).toNat,by omega⟩ : Fin 8)=7 := Fin.ext (by simp [w];rfl)
  unfold B; rw [h];exact (show ∀ a : Fin 5, tile a 7=false by decide) _

theorem clock (t : Nat) (i : Int) : B (t+40) i=B t i := by
  unfold B
  congr 1 <;> apply Fin.ext <;> dsimp <;> omega

def seedAt (M : Nat) := conf
    (fun i => if i<(M:Int) then B 0 i else if i=M then !B 0 i else false)
    (fun t => B t 0)

abbrev F (M : Nat) := evol (seedAt M)
theorem wall (M t : Nat) : F M t 0=B t 0 := (realize _ _).2 t

theorem cutoff {M : Nat} {i : Int} (l : (M:Int)<i) : seedAt M i=false := by
  unfold seedAt
  rw [(realize _ _).1 i (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

theorem inside {t M : Nat} {i : Int} (u : 0≤i) (b : i+t<M) : F M t i=B t i := by
  induction t generalizing i with
  | zero =>
    by_cases e : i=0
    · subst i;exact wall _ _
    change seedAt M i=_
    unfold seedAt; rw [(realize _ _).1 i (by omega),ite_eq_left (by omega)]
  | succ t ih =>
    by_cases e : i=0
    · subst i;exact wall _ _
    rw [law]
    change rule (F M t (i-1)) (F M t i) (F M t (i+1))=_
    rw [ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]

theorem incoming {M t : Nat} (div : M%8=0) {i : Int} (u : 0<i) (b : i+t=M) :
    F M t i≠B t i := by
  induction t generalizing i with
  | zero =>
    change seedAt M i≠_
    unfold seedAt
    rw [(realize _ _).1 i (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    exact (show ∀ x : Bool, (!x)≠x by decide) _
  | succ t ih =>
    rw [law]
    change rule (F M t (i-1)) (F M t i) (F M t (i+1))≠_
    rw [inside (by omega) (by omega),inside (by omega) (by omega),white (i:=i) (t:=t) (by omega)]
    exact (show ∀ a b c : Bool, b≠c → rule a false b ≠ rule a false c by decide)
      _ _ _ (ih (by omega) (by omega))

private theorem westlink {M t : Nat} {i : Int}
    (a : F M t i=B t i) (b : F M t (i+1)=B t (i+1)) :
    F M t (i-1)=B t (i-1) ↔ F M (t+1) i=B (t+1) i := by
  rw [law]
  change _ ↔ rule (F M t (i-1)) (F M t i) (F M t (i+1))=_
  rw [a,b]
  exact (show ∀ x y z w : Bool, x=y ↔ rule x z w=rule y z w by decide) _ _ _ _

theorem within {M t r : Nat} (b : t+r<M) {i : Int} (lo : -(r:Int)≤i) (hi : i≤0) :
    F M t i=B t i := by
  induction r generalizing t i with
  | zero =>
    rw [show i=0 by omega];exact wall _ _
  | succ r ih =>
    by_cases h : i=0
    · subst i;exact wall _ _
    have a : F M t (i+1) = B t (i+1) := ih (by omega) (by omega) (by omega)
    have c : F M t (i+1+1) = B t (i+1+1) := by
      by_cases e : i+1+1≤0
      · exact ih (by omega) (by omega) e
      exact inside (by omega) (by omega)
    have u := (westlink a c).mpr (ih (by omega) (by omega) (by omega))
    rwa [show i+1-1=i by omega] at u

theorem outgoing {M t r : Nat} (div : M%8=0) (b : t+r+1=M) :
    F M t (-(r:Int)-1)≠B t (-(r:Int)-1) := by
  induction r generalizing t with
  | zero =>
    change F M t (0-1)≠B t (0-1)
    have q := wall M (t+1)
    rw [law] at q
    change rule (F M t (0-1)) (F M t 0) (F M t (0+1))=_ at q
    rw [wall,white (i:=0) (t:=t) (by omega)] at q
    exact (show ∀ x y z w : Bool, rule x false z=rule y false w → z≠w → x≠y by decide)
      _ _ _ _ q (incoming div (by omega) (by omega))
  | succ r ih =>
    have a : F M t (-(↑(r+1:Nat):Int))=B t (-(↑(r+1:Nat):Int)) :=
      within (r:=r+1) (by omega) (by omega) (by omega)
    have c : F M t (-(↑(r+1:Nat):Int)+1)=B t (-(↑(r+1:Nat):Int)+1) :=
      within (r:=r+1) (by omega) (by omega) (by omega)
    intro e
    have q := (westlink a c).mp e
    rw [show -(↑(r+1:Nat):Int)=-(r:Int)-1 by omega] at q
    exact ih (by omega) q

/-- A single Rule 30 orbit for each prescribed time and radius. The center
has period 40 for all time and takes both values. The initial east half
has finite support. At times A and A+40 exact first differences occur
at both signs of radius n+1, and approach the center one cell per tick. -/
theorem sharp (A N : Nat) :
    ∃ (s : Int → Bool) (n M : Nat), N≤n ∧ n≤N+7 ∧ M=A+41+n ∧
      (∀ i, (M:Int)<i → s i=false) ∧
      (∀ t, evol s (t+40) 0=evol s t 0) ∧ evol s 0 0≠evol s 2 0 ∧
      ∀ k, k≤n → ∀ i : Int, -(↑(n-k:Nat):Int)≤i → i≤(↑(n-k:Nat):Int) →
        evol s (A+k) i=evol s (A+40+k) i ∧
        evol s (A+k) (-(↑(n-k:Nat):Int)-1)≠evol s (A+40+k) (-(↑(n-k:Nat):Int)-1) ∧
        evol s (A+k) (↑(n-k:Nat)+1)≠evol s (A+40+k) (↑(n-k:Nat)+1) ∧
        evol s (A+k) (↑(n-k:Nat))=false := by
  let M := 8*((A+N+40)/8+1)
  let n := M-(A+41)
  have d : M%8=0 := by unfold M;omega
  have h : A+41+n=M ∧ N≤n := by unfold n M;omega
  refine ⟨seedAt M,n,M,h.2,by unfold M at *;omega,h.1.symm,fun i b => cutoff b, fun t => ?_,?_,?_⟩
  · exact (wall _ _).trans ((clock t 0).trans (wall _ _).symm)
  · change F M 0 0≠F M 2 0
    rw [wall,wall];decide
  intro k u i l b
  have same (p : Int) (x : -(↑(n-k:Nat):Int)-1≤p) (y : p≤(↑(n-k:Nat):Int)+1) :
      F M (A+k) p=B (A+40+k) p := by
    rw [show A+40+k=A+k+40 by omega,clock]
    by_cases j : p≤0
    · exact within (r:=n-k+1) (by omega) (by omega) j
    exact inside (by omega) (by omega)
  refine ⟨(same i (by omega) (by omega)).trans (Eq.symm ?_),?_,?_,?_⟩
  · by_cases e : i≤0
    · exact within (r:=n-k) (by omega) l e
    exact inside (by omega) (by omega)
  · exact fun z => outgoing (M:=M) (r:=n-k) (t:=A+40+k) d (by omega)
      (z.symm.trans (same _ (by omega) (by omega)))
  · exact fun z => incoming (M:=M) (t:=A+40+k) (i:=(↑(n-k:Nat):Int)+1) d
      (by omega) (by omega) (z.symm.trans (same _ (by omega) (by omega)))
  · exact (same _ (by omega) (by omega)).trans (white (by omega))

end Ruliology.CellularAutomata.Rule30Orbit.Diamond

namespace Ruliology.CellularAutomata.Rule30Orbit.Diamond
open Rule30Jen Rule30Realization
set_option maxHeartbeats 2500000

def truncate (s : Int → Bool) (W : Nat) (i : Int) := if i < -(W:Int) then false else s i

theorem keep (s : Int → Bool) (W t : Nat) (i : Int) (h : (t:Int)-W≤i) :
    evol (truncate s W) t i=evol s t i := by
  induction t generalizing i with
  | zero => simp only [evol,truncate,ite_eq_right (by omega : ¬i < -(W:Int))]
  | succ t ih =>
    rw [evol,evol,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

/-- Finite rows can reproduce the entire cancellation and any requested
number K of subsequent successful updates at the center. -/
theorem finite (A N K : Nat) :
    ∃ (s : Int → Bool) (n : Nat), N≤n ∧ n≤N+7 ∧
      (∀ i, (i:Int)< -↑(A+41+n+K:Nat) ∨ ↑(A+41+n:Nat)<i → s i=false) ∧
      (∀ t, t+40≤A+41+n+K → evol s (t+40) 0=evol s t 0) ∧ evol s 0 0≠evol s 2 0 ∧
      ∀ k, k≤n → ∀ i : Int, -(↑(n-k:Nat):Int)≤i → i≤(↑(n-k:Nat):Int) →
        evol s (A+k) i=evol s (A+40+k) i ∧
        evol s (A+k) (-(↑(n-k:Nat):Int)-1)≠evol s (A+40+k) (-(↑(n-k:Nat):Int)-1) ∧
        evol s (A+k) (↑(n-k:Nat)+1)≠evol s (A+40+k) (↑(n-k:Nat)+1) ∧
        evol s (A+k) (↑(n-k:Nat))=false := by
  obtain ⟨s,n,M,l,h,e,b,c,w,q⟩ := sharp A N
  let W := A+41+n+K
  refine ⟨truncate s W,n,l,h,fun i d => ?_,fun t r => ?_,?_,fun k u i j v => ?_⟩
  · unfold truncate
    split
    · rfl
    exact b i (by omega)
  · rw [keep _ _ _ _ (by unfold W;omega),keep _ _ _ _ (by unfold W;omega),c]
  · rw [keep _ _ _ _ (by unfold W;omega),keep _ _ _ _ (by unfold W;omega)]
    exact w
  · have r (t : Nat) (p : Int) (z : (t:Int)-W≤p) := keep s W t p z
    unfold W at *
    repeat rw [r _ _ (by omega)]
    exact q k u i j v

end Ruliology.CellularAutomata.Rule30Orbit.Diamond

namespace Ruliology.CellularAutomata.Rule30Orbit.Endpoint
open Rule30Jen Rule30Prize
set_option maxHeartbeats 1300000

/-- At arbitrarily late times a bounded positive multiple of the chosen lag
matches the open strip but disagrees at its left endpoint. -/
theorem split {j k : Int} (lt : j < k) {T P : Nat} (hp : 0 < P)
    (wall : ∀ t, T ≤ t → cell (t + P) k = cell t k) (N : Nat) :
    ∃ t m : Nat, N ≤ t ∧ T ≤ t ∧ 0 < m ∧ m ≤ 2 ^ (k-j-1).toNat ∧
      cell t j ≠ cell (t + m*P) j ∧
      ∀ i, j < i → i ≤ k → cell t i = cell (t + m*P) i := by
  let B := max N T
  obtain ⟨a,b,hab,hb,e⟩ := pigeonhole (k-j-1).toNat (fun a => strip j k (B+a*P))
    (fun a => by simp [strip])
  let L := B+a*P
  let m := b-a
  have hL : N ≤ L ∧ T ≤ L := by unfold L B; omega
  have em : L + m*P = B+b*P := by
    unfold L m
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right P (Nat.le_of_lt hab)
    omega
  have eq : ∀ i, j < i → i < k → cell L i = cell (L+m*P) i := by
    intro i lo hi
    have h := congrArg (fun l => l.getD (i-j-1).toNat false) e
    simp only [strip, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show (i-j-1).toNat < (k-j-1).toNat by omega),
      Option.map_some, Option.getD_some] at h
    rw [em]
    rwa [show j+1+((i-j-1).toNat : Int) = i by omega] at h
  have hm : 0 < m ∧ m ≤ 2 ^ (k-j-1).toNat := by unfold m; omega
  have ek : ∀ t, T ≤ t → cell t k = cell (t + m*P) k :=
    fun t h => (periodic_mul (f := fun t => cell t k) wall m t h).symm
  apply Classical.byContradiction
  intro fail
  have all : ∀ d : Nat, ∀ i, j ≤ i → i ≤ k →
      cell (L+d) i = cell (L+d+m*P) i := by
    intro d
    induction d with
    | zero =>
      have h : ∀ i, j < i → i ≤ k → cell L i = cell (L+m*P) i := by
        intro i lo hi
        by_cases h : i = k
        · subst i; exact ek L hL.2
        · exact eq i lo (by omega)
      intro i lo hi
      by_cases hh : j = i
      · subst i
        exact Classical.byContradiction fun ne =>
          fail ⟨L,m,hL.1,hL.2,hm.1,hm.2,ne,h⟩
      · exact h i (by omega) hi
    | succ d ih =>
      have h : ∀ i, j < i → i ≤ k →
          cell (L+(d+1)) i = cell (L+(d+1)+m*P) i := by
        intro i lo hi
        by_cases h : i = k
        · subst i; exact ek _ (by omega)
        rw [show L+(d+1)+m*P = L+d+m*P+1 by omega]
        change rule (cell (L+d) (i-1)) (cell (L+d) i) (cell (L+d) (i+1)) = _
        conv => rhs; rw [cell]
        rw [ih (i-1) (by omega) (by omega),
          ih i (by omega) (by omega), ih (i+1) (by omega) (by omega)]
      intro i lo hi
      by_cases hh : j = i
      · subst i
        exact Classical.byContradiction fun ne =>
          fail ⟨L+(d+1),m,by omega,by omega,hm.1,hm.2,ne,h⟩
      · exact h i (by omega) hi
  apply jen j k (by omega)
  refine ⟨⟨L,m*P,Nat.mul_pos hm.1 hp,?_⟩,⟨T,P,hp,wall⟩⟩
  intro t ht
  have hh := all (t-L) j (by omega) (by omega)
  rw [show L+(t-L) = t by omega] at hh
  exact hh.symm

/-- A discrepancy moves right one cell per step until the wall.
The wall signal absorbs all inputs to its right. -/
theorem ray {j k : Int} {t u : Nat}
    (endpt : cell t j ≠ cell u j)
    (eq : ∀ i, j < i → i ≤ k → cell t i = cell u i)
    (wall : ∀ d, cell (t+d) k = cell (u+d) k) (d : Nat) (valid : j+d < k) :
    cell (t+d) (j+d) ≠ cell (u+d) (j+d) ∧
    ∀ i, j+d < i → i ≤ k → cell (t+d) i = cell (u+d) i := by
  induction d with
  | zero => simpa using And.intro endpt eq
  | succ d ih =>
    obtain ⟨ne,e⟩ := ih (by omega)
    constructor
    · intro he
      apply ne
      let i := j+((d+1:Nat) : Int)
      have em := e i (by unfold i; omega) (by unfold i; omega)
      have er := e (i+1) (by unfold i; omega) (by unfold i; omega)
      rw [show j+(d:Int) = i-1 by unfold i; omega, cell_left, cell_left (u+d), em, er]
      rw [show cell (t+d+1) i = cell (u+d+1) i from he]
    · intro i lo hi
      by_cases h : i = k
      · subst i; exact wall _
      change rule (cell (t+d) (i-1)) (cell (t+d) i) (cell (t+d) (i+1)) =
        rule (cell (u+d) (i-1)) (cell (u+d) i) (cell (u+d) (i+1))
      rw [e (i-1) (by omega) (by omega), e i (by omega) (by omega),
        e (i+1) (by omega) (by omega)]

/-- A sample uses its initial leftmost input position, time delay and integer
weight. Thus (r,d,w) contributes w times the bit at (t+d,r+d). -/
abbrev Entry := Int × Nat × Int

def cost (l : List Entry) (t : Nat) : Int :=
  match l with
  | [] => 0
  | (r,d,w)::xs => (if cell (t+d) (r+d) then w else 0) + cost xs t

/-- Can the weights on initial tip j be signed independently to sum to n?
Ignore all terms with other tips. -/
def signed (j : Int) (l : List Entry) (n : Int) : Prop :=
  match l with
  | [] => n = 0
  | (r,_,w)::xs =>
    if r = j then signed j xs (n - w) ∨ signed j xs (n + w)
    else signed j xs n

def inside (j k : Int) (x : Entry) := j ≤ x.1 ∧ x.1+x.2.1 < k

theorem costDifference {j k : Int} {t u : Nat} {l : List Entry}
    (ok : ∀ x ∈ l, inside j k x)
    (endpt : cell t j ≠ cell u j)
    (eq : ∀ i, j < i → i ≤ k → cell t i = cell u i)
    (wall : ∀ d, cell (t+d) k = cell (u+d) k) :
    signed j l (cost l t - cost l u) := by
  induction l with
  | nil => simp [signed,cost]
  | cons x xs ih =>
    obtain ⟨r,d,w⟩ := x
    have h : j ≤ r ∧ r+(d:Int) < k := ok (r,d,w) (by simp)
    have tail := ih (fun y hy => ok _ (by simp [hy]))
    obtain ⟨ne,e⟩ := ray endpt eq wall d (by omega)
    rw [signed,cost,cost]
    by_cases hr : r = j
    · subst r
      simp only [ite_true]
      cases et : cell (t+d) (j+d) <;> cases eu : cell (u+d) (j+d)
      · exact False.elim (ne (et.trans eu.symm))
      · right
        simp only [Bool.false_eq_true, ite_false, ite_true]
        rw [show 0 + cost xs t - (w + cost xs u) + w = cost xs t - cost xs u by omega]
        exact tail
      · left
        simp only [Bool.false_eq_true, ite_false, ite_true]
        rw [show w + cost xs t - (0 + cost xs u) - w = cost xs t - cost xs u by omega]
        exact tail
      · exact False.elim (ne (et.trans eu.symm))
    · simp only [hr, ite_false, e (r+d) (by omega) (by omega)]
      have gg (a : Int) : a + cost xs t - (a + cost xs u) = cost xs t - cost xs u := by omega
      rw [gg]
      exact tail

/-- If the fixed wall and the observed weighted stencil are each eventually
periodic, its leftmost-input coefficients must admit exact signed cancellation. -/
theorem forcesCancellation {j k : Int} (lt : j < k) {l : List Entry}
    (ok : ∀ x ∈ l, inside j k x)
    (wall : EventuallyPeriodic fun t => cell t k)
    (mask : ∃ U Q : Nat, 0 < Q ∧ ∀ t, U ≤ t → cost l (t+Q) = cost l t) :
    signed j l 0 := by
  obtain ⟨T,P,hp,h⟩ := wall
  obtain ⟨U,Q,hq,g⟩ := mask
  obtain ⟨t,m,ht,ht',_,_,ne,e⟩ := split lt (Nat.mul_pos hq hp)
    (T:=T) (fun t ht => periodic_mul (f:=fun t => cell t k) h Q t ht) U
  have eq : ∀ d, cell (t+d) k = cell (t+m*(Q*P)+d) k := by
    intro d
    rw [show t+m*(Q*P)+d = t+d+(m*Q)*P by rw [Nat.mul_assoc]; omega]
    exact (periodic_mul (f:=fun t => cell t k) h _ _ (by omega)).symm
  have gm : ∀ n : Nat, cost l (t+n*Q) = cost l t := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul,←Nat.add_assoc,g _ (by omega),ih]
  have a := costDifference ok ne e eq
  rw [Nat.mul_comm Q P, ←Nat.mul_assoc, gm, Int.sub_self] at a
  exact a

/-- A ray parallel to the fastest right-moving signal. -/
def diag (t : Nat) (j : Int) (a n : Nat) : Bool := cell (t+n) (j+((a+n : Nat) : Int))

theorem diag_next (t : Nat) (j : Int) (a n : Nat) :
    diag t j a (n+1) = rule (diag t j a n) (diag t j (a+1) n) (diag t j (a+2) n) := by
  unfold diag
  rw [show t+(n+1) = t+n+1 by omega,cell]
  congr 2 <;> omega

abbrev alternatingCenter (a b c d e : Bool) : Prop := a = b ∧ b ≠ c ∧ c ≠ d ∧ d = e

set_option maxRecDepth 5000 in
private theorem finiteLaw : ∀ a b c d e f g h i : Bool,
    let a1 := rule a b c
    let b1 := rule b c d
    let c1 := rule c d e
    let d1 := rule d e f
    let e1 := rule e f g
    let f1 := rule f g h
    let g1 := rule g h i
    let a2 := rule a1 b1 c1
    let b2 := rule b1 c1 d1
    let c2 := rule c1 d1 e1
    let d2 := rule d1 e1 f1
    let e2 := rule e1 f1 g1
    let a3 := rule a2 b2 c2
    let b3 := rule b2 c2 d2
    let c3 := rule c2 d2 e2
    ¬ alternatingCenter a a1 a2 a3 (rule a3 b3 c3) := by decide

/-- No right-moving diagonal contains 00100 or 11011. -/
theorem noZig (t : Nat) (j : Int) :
    ¬ alternatingCenter (diag t j 0 0) (diag t j 0 1) (diag t j 0 2)
         (diag t j 0 3) (diag t j 0 4) := by
  simp only [diag_next, Nat.reduceAdd]
  exact finiteLaw _ _ _ _ _ _ _ _ _

/-- A balanced stencil with no signed-cancellation obstruction on its
coefficients alone. The dynamic obstruction is noZig. -/
def score (a b c d e : Bool) : Nat :=
  a.toNat + b.toNat + 4*c.toNat + d.toNat + e.toNat

private theorem injectThird : ∀ a b c d e f g h i l : Bool,
    ¬ alternatingCenter a b c d e → ¬ alternatingCenter f g h i l →
    score a b c d e = score f g h i l → c = h := by decide

def stencil (t : Nat) (j : Int) : Nat :=
  score (diag t j 0 0) (diag t j 0 1) (diag t j 0 2) (diag t j 0 3) (diag t j 0 4)

/-- Any time-independent function of the open strip may be added to the
balanced stencil without permitting simultaneous periodicity with the wall. -/
theorem balanced {j k : Int} (lt : j+4 < k) (f : List Bool → Nat)
    (wall : EventuallyPeriodic fun t => cell t k) :
    ¬ ∃ U Q : Nat, 0 < Q ∧ ∀ t, U ≤ t →
      stencil (t+Q) j + f (strip j k (t+Q)) = stencil t j + f (strip j k t) := by
  rintro ⟨U,Q,hq,g⟩
  obtain ⟨T,P,hp,h⟩ := wall
  obtain ⟨t,m,ht,ht',_,_,ne,e⟩ := split (show j < k by omega) (Nat.mul_pos hq hp)
    (T:=T) (fun t ht => periodic_mul (f:=fun t => cell t k) h Q t ht) U
  have eq : ∀ d, cell (t+d) k = cell (t+m*(Q*P)+d) k := by
    intro d
    rw [show t+m*(Q*P)+d = t+d+(m*Q)*P by rw [Nat.mul_assoc]; omega]
    exact (periodic_mul (f:=fun t => cell t k) h _ _ (by omega)).symm
  have gm : ∀ n : Nat, stencil (t+n*Q) j + f (strip j k (t+n*Q)) =
      stencil t j + f (strip j k t) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,g _ (by omega),ih]
  have ee : strip j k t = strip j k (t+m*(Q*P)) := by
    unfold strip
    apply List.map_congr_left
    intro r hr
    have hr' := List.mem_range.mp hr
    exact e _ (by omega) (by omega)
  have same : stencil t j = stencil (t+m*(Q*P)) j := by
    apply Nat.add_right_cancel (m:=f (strip j k t))
    conv => rhs; rw [ee,Nat.mul_comm Q P,← Nat.mul_assoc,gm]
  have hh := injectThird _ _ _ _ _ _ _ _ _ _ (noZig t j) (noZig (t+m*(Q*P)) j) same
  exact (ray ne e eq 2 (by omega)).1 hh

end Ruliology.CellularAutomata.Rule30Orbit.Endpoint

namespace Ruliology.CellularAutomata.Rule30Orbit.Rays
open Rule30Jen Rule30Prize Rule30Diagonals Rule30LeftReset Rule30LeftUnbounded
open Balance Clocks
set_option maxHeartbeats 1800000

/-- Three synchronized launches from the same singleton row. -/
def Beacon (p j A : Nat) :=
  2≤j ∧ ∀ u, A≤u → D (j-1) u=false ∧ D (j+1) u=true ∧ D j (u+p)= !D j u

private theorem broken (p : Nat) : ∀ m, ¬EvPer (D m) p →
    ∃ i, i+2≤m ∧ EvPer (D i) p ∧ EvPer (D (i+1)) p ∧ ¬EvPer (D (i+2)) p
  | 0,g => False.elim (g (D_zero_evper p))
  | 1,g => False.elim (g (D_one_evper p))
  | i+2,g => by
    by_cases a : EvPer (D i) p
    · by_cases b : EvPer (D (i+1)) p
      · exact ⟨i,by omega,a,b,g⟩
      · obtain ⟨w,x,y⟩ := broken p (i+1) b
        exact ⟨w,by omega,y⟩
    · obtain ⟨w,x,y⟩ := broken p i a
      exact ⟨w,by omega,y⟩

/-- Same first period failure used in the kit's Rule30LeftAntiPeriod.
An old equality would repeat forever under the two periodic drivers. -/
theorem beacon {p : Nat} (hp : 0<p) :
    ∃ j A, j≤2^(2*p) ∧ Beacon p j A := by
  obtain ⟨m,h,ne⟩ := D_period_unbounded p hp
  obtain ⟨i,w,a,b,e⟩ := broken p m ne
  have white := (D_evper_or_evwhite a b).resolve_left e
  obtain ⟨U,black⟩ := D_black_after_white white
  obtain ⟨V,zero⟩ := white
  obtain ⟨T,r⟩ := a
  obtain ⟨S,q⟩ := b
  refine ⟨i+2,U+V+T+S,by omega,by omega,fun u hu =>
    ⟨zero _ (by omega),black _ (by omega),?_⟩⟩
  have diff : D (i+2) (u+p)≠D (i+2) u := by
    intro f
    apply e
    refine ⟨u,fun t ht => ?_⟩
    obtain ⟨k,rfl⟩ : ∃ k, t=u+k := ⟨t-u,by omega⟩
    induction k with
    | zero => exact f
    | succ k ih =>
      rw [show u+(k+1)+p=u+k+p+1 by omega,←Nat.add_assoc u k 1,
        D_step,D_step i (u+k),r _ (by omega),q _ (by omega),ih (by omega)]
  exact (show ∀ x y : Bool, x≠y → x= !y by decide) _ _ diff

/-- Parity of the OR gates strictly to the right of a ray of length n
starting at position −n. No ray-site input from the same time is included. -/
def gates (u n : Nat) : Nat → Bool
  | 0 => false
  | i+1 => xor (gates u n i)
      (cell (u+i) (-(n:Int)+i+1) || cell (u+i) (-(n:Int)+i+2))

theorem transport (u n i : Nat) :
    cell (u+i) (-(n:Int)+i)=xor (cell u (-(n:Int))) (gates u n i) := by
  induction i with
  | zero => simp [gates]
  | succ i ih =>
    rw [←Nat.add_assoc,cell,show -(n:Int)+((i+1:Nat):Int)-1= -(n:Int)+i by omega,
      show -(n:Int)+((i+1:Nat):Int)+1= -(n:Int)+i+2 by omega,
      show -(n:Int)+((i+1:Nat):Int)= -(n:Int)+i+1 by omega,ih,gates,rule]
    exact (show ∀ a b c : Bool, xor (xor a b) c=xor a (xor b c) by decide) _ _ _

def interior (j u : Nat) := gates u (u-j) (u-j)

theorem read {j u : Nat} (h : j≤u) :
    center (2*u-j)=xor (D j u) (interior j u) := by
  have k := transport u (u-j) (u-j)
  rw [show u+(u-j)=2*u-j by omega,show -((u-j:Nat):Int)+((u-j:Nat):Int)=0 by omega,
    show -((u-j:Nat):Int)=(j:Int)-u by omega] at k
  exact k

theorem triple {p j A u : Nat} (r : Beacon p j A) (age : A≤u) (deep : j<u) :
    interior (j+1) u= !center (2*u-j-1) ∧
    interior j u=xor (D j u) (center (2*u-j)) ∧
    interior (j-1) u=center (2*u-j+1) := by
  obtain ⟨a,b,_⟩ := r.2 u age
  have g := r.1
  rw [show 2*u-j-1=2*u-(j+1) by omega,
    show 2*u-j+1=2*u-(j-1) by omega,
    read (by omega : j+1≤u),read (by omega : j≤u),read (by omega : j-1≤u),a,b]
  simp

def rayScore (j p u i : Nat) := sign false (interior j (u+i*p))

private theorem stableSign {p j A u d : Nat} (hp : 0<p) (r : Beacon p j A)
    (age : A≤u) (g : Gap (2*p) d) (t i : Nat) :
    sign (R d (t+i*(2*p))) (D j (u+i*p))=sign (R d t) (D j u) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have toggleR := toggle (by omega : 0<2*p) g 0 (t+i*(2*p))
    rw [show (2*0+1)*(2*p)=2*p by omega] at toggleR
    rw [Nat.succ_mul i (2*p),Nat.succ_mul i p,←Nat.add_assoc,←Nat.add_assoc,toggleR,
      (r.2 (u+i*p) (by omega)).2.2,←ih]
    exact (show ∀ a b : Bool, sign (!a) (!b)=sign a b by decide) _ _

theorem point {p j A u d : Nat} (hp : 0<p) (r : Beacon p j A)
    (age : A≤u) (deep : j≤u) (g : Gap (2*p) d) (i : Nat) :
    observe (2*p) d (2*u-j) i =
      sign (R d (2*u-j)) (D j u) * rayScore j p u i := by
  unfold observe rayScore
  rw [←stableSign hp r age g (2*u-j) i,
    show 2*u-j+i*(2*p)=2*(u+i*p)-j by rw [show i*(2*p)=2*(i*p) by ac_rfl];omega,
    read (by omega : j≤u+i*p)]
  exact (show ∀ a b c : Bool, sign a (xor b c)=sign a b * sign false c by decide) _ _ _

theorem sum {p j A u d : Nat} (hp : 0<p) (r : Beacon p j A)
    (age : A≤u) (deep : j≤u) (g : Gap (2*p) d) (a n : Nat) :
    tally (observe (2*p) d (2*u-j)) a n =
      sign (R d (2*u-j)) (D j u) * tally (rayScore j p u) a n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [tally,tally,ih,point hp r age deep g,Int.mul_add]

/-- Stop every ray at the same site, s steps before arrival at zero. -/
def cut (s j u : Nat) := gates u (u-j) (u-j-s)
def pattern (s p j u : Nat) :=
  cut s (j+1) (u+p)=cut s (j+1) u ∧
  cut s j (u+p)= !cut s j u ∧
  cut s (j-1) (u+p)=cut s (j-1) u

theorem cut_read {j u s : Nat} (h : j+s≤u) :
    cell (2*u-j-s) (-(s:Int))=xor (D j u) (cut s j u) := by
  have k := transport u (u-j) (u-j-s)
  rw [show u+(u-j-s)=2*u-j-s by omega,show -((u-j:Nat):Int)+((u-j-s:Nat):Int)= -(s:Int) by omega,
    show -((u-j:Nat):Int)=(j:Int)-u by omega] at k
  exact k

def agree (s p t : Nat) := cell (t+2*p) (-(s:Int))=cell t (-(s:Int))

private theorem testRay {s p j u : Nat} (deep : j+s≤u) :
    agree s p (2*u-j-s) ↔
     xor (D j (u+p)) (cut s j (u+p))=xor (D j u) (cut s j u) := by
  unfold agree
  rw [show 2*u-j-s+2*p=2*(u+p)-j-s by omega, cut_read (by omega : j+s≤u+p),cut_read deep]

theorem pattern_iff {s p j A u : Nat} (r : Beacon p j A) (age : A≤u) (deep : j+s<u) :
    pattern s p j u ↔
      agree s p (2*u-j-s-1) ∧ agree s p (2*u-j-s) ∧ agree s p (2*u-j-s+1) := by
  have base := r.1
  obtain ⟨a,b,c⟩ := r.2 _ age
  obtain ⟨a',b',_⟩ := r.2 (u+p) (by omega)
  rw [show 2*u-j-s-1=2*u-(j+1)-s by omega,
      show 2*u-j-s+1=2*u-(j-1)-s by omega,
      testRay (by omega : j+1+s≤u),testRay (by omega : j+s≤u),
      testRay (by omega : j-1+s≤u),a,b,c,a',b']
  unfold pattern
  have flip : ∀ a b c : Bool, (xor (!a) b=xor a c) ↔ b= !c := by decide
  rw [flip]
  simp

/-- Exact period, including both parities and arbitrary onset. -/
theorem lock_iff {s p j A : Nat} (r : Beacon p j A) :
    (∃ U, ∀ u, U≤u → pattern s p j u) ↔ ∃ T, ∀ t, T≤t → agree s p t := by
  constructor
  · rintro ⟨U,b⟩
    refine ⟨2*(U+A+j+s+2),fun t g => ?_⟩
    let u := (t+j+s)/2
    have h : 2*u-j-s=t ∨ 2*u-j-s+1=t := by unfold u;omega
    have w := (pattern_iff (s:=s) (u:=u) r (by unfold u;omega)
      (by unfold u;omega)).mp (b u (by unfold u;omega))
    rcases h with a|a
    · rw [←a];exact w.2.1
    · rw [←a];exact w.2.2
  · rintro ⟨T,g⟩
    refine ⟨A+j+s+T+1,fun u b => ?_⟩
    exact (pattern_iff r (by omega) (by omega)).mpr
      ⟨g _ (by omega),g _ (by omega),g _ (by omega)⟩

def Lock (s : Nat) := ∃ p j A, 0<p ∧ Beacon p j A ∧ ∃ U, ∀ u, U≤u → pattern s p j u

theorem characterization (s : Nat) :
    Lock s ↔ EventuallyPeriodic (fun t => cell t (-(s:Int))) := by
  constructor
  · rintro ⟨p,j,A,hp,r,g⟩
    obtain ⟨T,t⟩ := (lock_iff r).mp g
    exact ⟨T,2*p,by omega,t⟩
  · rintro ⟨T,p,hp,g⟩
    obtain ⟨j,A,_,r⟩ := beacon hp
    refine ⟨p,j,A,hp,r,(lock_iff r).mpr ⟨T,fun t b => ?_⟩⟩
    unfold agree
    rw [Nat.two_mul,←Nat.add_assoc]
    exact (g (t+p) (by omega)).trans (g t b)

theorem unique {s t : Nat} (a : Lock s) (b : Lock t) : s=t := by
  have v := periodic_column_unique (-(s:Int)) (-(t:Int)) ((characterization s).mp a)
    ((characterization t).mp b)
  omega

theorem problem1_iff : Problem1 ↔ ¬Lock 0 := by
  rw [characterization]
  simp only [Int.ofNat_zero, Int.neg_zero]
  rfl

theorem puncture (ep : EventuallyPeriodic center) {s p j A : Nat}
    (pos : 0<s) (hp : 0<p) (r : Beacon p j A) (N : Nat) :
    ∃ u, N≤u ∧ ¬pattern s p j u := by
  have c : Lock 0 := Classical.byContradiction (fun b => problem1_iff.mpr b ep)
  apply Classical.byContradiction
  intro h
  have z : Lock s := ⟨p,j,A,hp,r,N,fun u l =>
    Classical.byContradiction (fun a => h ⟨u,l,a⟩)⟩
  exact Nat.ne_of_gt pos (unique z c)

theorem problem1_of_rayBias (b : ∀ M : Nat, ∃ p j A u a n,
    0<p ∧ 2^M ∣ p ∧ Beacon p j A ∧ A≤u ∧ j≤u ∧ 4*p≤2*u-j ∧
    ((M:Int)<tally (rayScore j p u) a n ∨ tally (rayScore j p u) a n< -(M:Int))) :
    Problem1 := by
  apply problem1_of_bias
  intro M
  obtain ⟨p,j,A,u,a,n,pos,div,r,age,deep,far,f⟩ := b M
  have k : 2^M ∣ 2*p := Nat.dvd_trans div (Nat.dvd_mul_left p 2)
  obtain ⟨d,_,bd,g,_⟩ := transfer (by omega : 0<2*p) k
  refine ⟨2*p,d,2*u-j,a,n,by omega,k,g,by omega,?_⟩
  rw [sum pos r age deep g]
  unfold sign
  split <;> simp only [Int.one_mul,Int.neg_mul] <;> omega

end Ruliology.CellularAutomata.Rule30Orbit.Rays

namespace Ruliology.CellularAutomata.Rule30Orbit.Deadline
open Rule30Jen Rule30Prize Rule30Diagonals Rays
set_option maxHeartbeats 1600000

theorem lift {p s t : Nat} (a : agree s p t) (b : agree (s+1) p t)
    (c : agree (s+1) p (t+1)) : agree (s+2) p t := by
  unfold agree at *
  rw [show t+1+2*p=t+2*p+1 by omega] at c
  rw [show -((s+2:Nat):Int)= -((s+1:Nat):Int)-1 by omega,cell_left,cell_left t,
      show -((s+1:Nat):Int)+1= -(s:Int) by omega,a,b,c]

theorem descend {p s : Nat} (m t : Nat)
    (a : ∀ i, i≤m → agree s p (t+i))
    (b : ∀ i, i≤m → agree (s+1) p (t+i)) : agree (s+m+1) p t := by
  induction m generalizing s with
  | zero => exact b 0 (by omega)
  | succ m ih =>
    rw [show s+(m+1)+1=(s+1)+m+1 by omega]
    refine ih (s:=s+1) (fun i h => b _ (by omega)) (fun i h => ?_)
    apply lift (a i (by omega)) (b i (by omega))
    rw [Nat.add_assoc]
    exact b _ (by omega)

theorem cannot {p s t : Nat} (pos : 0<p) (d : s≤t)
    (a : ∀ i, i≤t+2*p-s-1 → agree s p (t+i))
    (b : ∀ i, i≤t+2*p-s-1 → agree (s+1) p (t+i)) : False := by
  have e := descend (t+2*p-s-1) t a b
  rw [show s+(t+2*p-s-1)+1=t+2*p by omega] at e
  unfold agree at e
  rw [cell_left_edge,cell_eq_false_of_lt t _ (by omega)] at e
  contradiction

private theorem window {s p j A U V : Nat} (r : Beacon p j A)
    (age : A≤U) (deep : j+s<U) (h : ∀ u, U≤u → u≤V → pattern s p j u)
    (t : Nat) (a : 2*U≤t+j+s) (b : t+j+s≤2*V+1) : agree s p t := by
  let u := (t+j+s)/2
  have l : U≤u := by unfold u;omega
  have e : 2*u-j-s=t ∨ 2*u-j-s+1=t := by unfold u;omega
  have z := (pattern_iff (u:=u) r (by omega) (by omega)).mp
      (h u l (by unfold u;omega))
  rcases e with e|e
  · rw [←e];exact z.2.1
  · rw [←e];exact z.2.2

/-- No two adjacent cuts maintain the parity pattern through a doubling
of the launch age plus p, even without assuming periodicity. -/
theorem deadline {p s j A U : Nat} (pos : 0<p) (r : Beacon p j A)
    (age : A≤U) (deep : j+s+1<U) :
    ∃ u, U≤u ∧ u≤2*U+p ∧ (¬pattern s p j u ∨ ¬pattern (s+1) p j u) := by
  apply Classical.byContradiction
  intro g
  have a : ∀ u, U≤u → u≤2*U+p → pattern s p j u := by
    intro u b c
    exact Classical.byContradiction (fun e => g ⟨u,b,c,Or.inl e⟩)
  have b : ∀ u, U≤u → u≤2*U+p → pattern (s+1) p j u := by
    intro u b c
    exact Classical.byContradiction (fun e => g ⟨u,b,c,Or.inr e⟩)
  apply cannot (p:=p) (s:=s) (t:=2*U-j-s) pos (by omega)
  · intro i h
    exact window r age (by omega) a _ (by omega) (by omega)
  · intro i h
    exact window r age deep b _ (by omega) (by omega)

theorem breach {p s j A U : Nat} (pos : 0<p) (r : Beacon p j A)
    (age : A≤U) (deep : j+s+1<U)
    (g : ∀ u, U≤u → u≤2*U+p → pattern s p j u) :
    ∃ u, U≤u ∧ u≤2*U+p ∧ ¬pattern (s+1) p j u := by
  obtain ⟨u,b,c,e⟩ := deadline pos r age deep
  exact ⟨u,b,c,e.resolve_left (fun z => z (g u b c))⟩

end Ruliology.CellularAutomata.Rule30Orbit.Deadline
