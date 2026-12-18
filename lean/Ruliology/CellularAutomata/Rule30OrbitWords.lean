module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30DrivenLeft
public import Ruliology.CellularAutomata.Rule30Certificates.MirrorPairs

/-!
# A finite linear gap for factor counts

The singleton pair (−1, 0) has at least ⌊8n/7⌋ joint factors at
starts through ⌊16n/7⌋. The vector of mirror comparisons at radii 1..4
has at least ⌊8n/7⌋ − c factors for a fixed, non-effective c.
The proof uses western reconstruction, a bound on successive match
lengths and a strengthened check of the Rule30MirrorPairs rank.

The key hypothesis on a word x is that a repeated length-n block starting
at i < j has n ≤ j + c. We produce at least ⌊8n/7⌋ − c distinct length-n
factors with starting positions at most ⌊16n/7⌋. No recurrence is assumed.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OrbitWords

open Rule30DrivenLeft (exists_least_nat)

variable {α : Type} {x : Nat → α} {c : Nat}

/-- Agreement of the two length-n words. -/
def Match (x : Nat → α) (i j n : Nat) : Prop :=
  ∀ r, r < n → x (i+r) = x (j+r)

/-- A restriction on how early two equal words can occur. -/
def Bound (x : Nat → α) (c : Nat) : Prop :=
  ∀ {i j n : Nat}, i < j → Match x i j n → n ≤ j+c

/-- At least K distinct n-factors starting at positions in [0,W]. -/
def Many (x : Nat → α) (n K W : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < K → f i ≤ W) ∧
    ∀ i j, i < K → j < K → Match x (f i) (f j) n → i = j

private theorem readback {p b h : Nat} (hp : p ≤ b) (m : Match x (b-p) b h)
    {s : Nat} (lo : b ≤ s) (hi : s < b+h) : x s = x (s-p) := by
  simpa only [show b+(s-b)=s by omega, show b-p+(s-b)=s-p by omega] using
    (m (s-b) (by omega)).symm

/-- Two overlapping copies. The first stops at its next letter. -/
theorem jump (bound : Bound x c) {p q b j h : Nat}
    (pp : 0 < p) (pq : 0 < q) (pb : p ≤ b) (qj : q ≤ j) (lt : b < j)
    (old : Match x (b-p) b h) (stop : x (b-p+h) ≠ x (b+h))
    (next : Match x (j-q) j (h+1)) : 7*h < 6*(j+c) := by
  by_cases easy : 7*h < 6*(j+c)
  · exact easy
  let a := j+c-h
  have base : h ≤ b+c := bound (by omega) old
  have ha : j-b ≤ a := by unfold a; omega
  have big : 6*a ≤ h := by unfold a; omega
  have cross : x (b+h) = x (b+h-q) := readback qj next (by omega) (by omega)
  have ne : p ≠ q := by
    intro e
    exact stop (by rw [show b-p+h=b+h-q by omega]; exact cross.symm)
  have short : p ≤ 2*a ∨ q ≤ 2*a := by
    have common : Match x (j-p) (j-q) (h-(j-b)) := by
      intro r hr
      rw [show j-p+r=j+r-p by omega, show j-q+r=j+r-q by omega,
        ← readback pb old (s:=j+r) (by omega) (by omega),
        ← readback qj next (s:=j+r) (by omega) (by omega)]
    by_cases hpq : p < q
    · have bd := bound (i:=j-q) (j:=j-p) (n:=h-(j-b)) (by omega)
        (fun r hr => (common r hr).symm)
      left; unfold a; omega
    · have bd := bound (by omega) common
      right; unfold a; omega
  have both : p ≤ h-(j-b) ∧ q ≤ h := by
    rcases short with sp | sq
    · have m : Match x (j-q) (j-q+p) (h-(j-b)-p) := by
        intro r hr
        rw [show j-q+p+r=j-q+(p+r) by omega, next r (by omega),
          next (p+r) (by omega), readback pb old (s:=j+(p+r)) (by omega) (by omega),
          show j+(p+r)-p=j+r by omega]
      have z := bound (by omega) m
      unfold a at *; omega
    · have m : Match x (b-p+2*a-q) (b-p+2*a) (h-2*a) := by
        intro r hr
        rw [show b-p+2*a-q+r=b-p+(2*a-q+r) by omega,
          show b-p+2*a+r=b-p+(2*a+r) by omega,
          old (2*a-q+r) (by omega), old (2*a+r) (by omega),
          readback qj next (s:=b+(2*a+r)) (by omega) (by omega),
          show b+(2*a+r)-q=b+(2*a-q+r) by omega]
      have z := bound (by omega) m
      unfold a at *; omega
  apply False.elim
  apply stop
  rw [show b-p+h=b+h-p by omega, readback qj next (s:=b+h-p) (by omega) (by omega),
    cross, readback pb old (s:=b+h-q) (by omega) (by omega),
    show b+h-p-q=b+h-q-p by omega]

private theorem trunc {i j m n : Nat} (h : Match x i j n) (hm : m ≤ n) :
    Match x i j m := fun r hr => h r (by omega)

private theorem grow {k d W u v : Nat} (m : Many x k d W)
    (hu : u ≤ W) (hv : v ≤ W) (h : Match x u v k) (diff : x (u+k) ≠ x (v+k)) :
    Many x (k+1) (d+1) W := by
  classical
  obtain ⟨f,w,inj⟩ := m
  have fresh : ∃ a ≤ W, ∀ i, i < d → ¬Match x (f i) a (k+1) := by
    by_cases e : ∃ i < d, Match x (f i) u (k+1)
    · obtain ⟨i,hi,mi⟩ := e
      refine ⟨v,hv,fun j hj mj => ?_⟩
      have ij : i=j := inj _ _ hi hj fun r hr =>
        (mi r (by omega)).trans ((h r hr).trans (mj r (by omega)).symm)
      subst j
      exact diff ((mi k (by omega)).symm.trans (mj k (by omega)))
    · exact ⟨u,hu,fun i hi h' => e ⟨i,hi,h'⟩⟩
  obtain ⟨a,wa,fa⟩ := fresh
  refine ⟨fun i => if i < d then f i else a, fun i hi => ?_, fun i j hi hj q => ?_⟩
  · dsimp only
    split
    · exact w i (by omega)
    · exact wa
  · dsimp only at q
    split at q <;> split at q
    · exact inj _ _ (by omega) (by omega) (trunc q (by omega))
    · exact False.elim (fa i (by omega) q)
    · exact False.elim (fa j (by omega) fun r hr => (q r hr).symm)
    · omega

private theorem rise {i j k n W d : Nat} (bound : Bound x c) (lt : i < j)
    (rpt : Match x i j n) (hw : 2*j+c ≤ W) (hk : k ≤ n) (m : Many x k d W) :
    Many x n (d+(n-k)) W := by
  classical
  have exd : ∃ a, x (i+a) ≠ x (j+a) := by
    by_cases h : ∃ a, x (i+a) ≠ x (j+a)
    · exact h
    · have same : Match x i j (j+c+1) := fun r _ =>
        Classical.byContradiction fun z => h ⟨r,z⟩
      have := bound lt same
      omega
  obtain ⟨s,hs,prev⟩ := exists_least_nat exd
  have sn : n ≤ s := Nat.le_of_not_gt fun h => hs (rpt s h)
  have sc : s ≤ j+c := bound lt fun r hr => Classical.byContradiction (prev r hr)
  have aux : ∀ r, k+r ≤ n → Many x (k+r) (d+r) W := by
    intro r
    induction r with
    | zero => exact fun _ => m
    | succ r ih =>
      intro hr
      let a := s-(k+r)
      apply grow (u:=i+a) (v:=j+a) (ih (by omega)) (by unfold a; omega) (by unfold a; omega)
      · intro t ht
        rw [Nat.add_assoc, Nat.add_assoc]
        exact Classical.byContradiction (prev _ (by unfold a; omega))
      · rwa [Nat.add_assoc, Nat.add_assoc, show a+(k+r)=s by unfold a; omega]
  simpa only [show k+(n-k)=n by omega] using aux (n-k) (by omega)

theorem Many.weaken {n a b V W : Nat} (h : Many x n a V)
    (hb : b ≤ a) (hw : V ≤ W) : Many x n b W := by
  obtain ⟨f,w,inj⟩ := h
  exact ⟨f,fun i hi => Nat.le_trans (w _ (by omega : i < a)) hw,
    fun i j hi hj => inj i j (by omega) (by omega)⟩

private def Initial (x : Nat → α) (n j : Nat) : Prop :=
  ∀ i b, i < b → b < j → ¬Match x i b n

private theorem from_initial {n j W : Nat} (h : Initial x n j) (w : j ≤ W) :
    Many x n j W := by
  refine ⟨id, fun i hi => show i ≤ W from by omega, fun i b hi hb t => ?_⟩
  by_cases lt : i < b
  · exact False.elim (h _ _ lt hb t)
  by_cases gt : b < i
  · exact False.elim (h _ _ gt hi fun r hr => (t r hr).symm)
  omega

/-- Initial distinctness at length k and a repeat at every shorter length. -/
private theorem optimal {i j n : Nat} (bound : Bound x c) (lt : i < j)
    (m : Match x i j n) (hd : Initial x n j) :
    ∃ k, k ≤ n ∧ Initial x k j ∧ 7*k ≤ 6*(j+c)+6 := by
  classical
  obtain ⟨k,hk,prev⟩ := exists_least_nat (P:=fun k => Initial x k j) ⟨n,hd⟩
  have le : k ≤ n := Nat.le_of_not_gt fun h => prev n h hd
  refine ⟨k,le,hk,?_⟩
  cases k with
  | zero => omega
  | succ h =>
    have ex : ∃ a b, a < b ∧ b < j ∧ Match x a b h := by
      by_cases t : ∃ a b, a < b ∧ b < j ∧ Match x a b h
      · exact t
      · exact False.elim (prev h (by omega) (fun a b l z v => t ⟨a,b,l,z,v⟩))
    obtain ⟨a,b,ab,bj,old⟩ := ex
    have stop : x (a+h) ≠ x (b+h) := by
      intro e
      apply hk a b ab bj
      intro r hr
      by_cases hr' : r=h
      · exact hr' ▸ e
      · exact old r (by omega)
    have jb := jump bound (p:=b-a) (q:=j-i) (b:=b) (j:=j) (h:=h) (by omega)
      (by omega) (by omega) (by omega) bj
      (by rwa [show b-(b-a)=a by omega]) (by rwa [show b-(b-a)=a by omega])
      (by rw [show j-(j-i)=i by omega]; exact trunc m le)
    omega

/-- A strict linear improvement over n+O(1), with a uniform finite prefix. -/
theorem factor_gap (bound : Bound x c) (n : Nat) :
    Many x n (8*n/7-c) (16*n/7) := by
  classical
  let K := 8*n/7-c
  let W := 16*n/7
  by_cases e : ∃ j, j < K ∧ ∃ i < j, Match x i j n
  · obtain ⟨j,⟨hj,i,lt,m⟩,prev⟩ := exists_least_nat e
    have bd : n ≤ j+c := bound lt m
    have h : Initial x n j :=
      fun a b ab bj v => prev b bj ⟨by omega,a,ab,v⟩
    obtain ⟨k,le,a,s⟩ := optimal bound lt m h
    have w : 2*j+c ≤ W := by unfold K at hj; unfold W; omega
    exact (rise bound lt m w le (from_initial a (by omega))).weaken (by omega) (Nat.le_refl _)
  · apply from_initial _ (by omega)
    exact fun i j ij hj v => e ⟨j,hj,i,ij,v⟩

theorem shift_bound (bound : Bound x c) (t : Nat) : Bound (fun i => x (t+i)) (t+c) := by
  intro i j n ij h
  have v : Match x (t+i) (t+j) n := by
    intro r hr
    rw [Nat.add_assoc,Nat.add_assoc]
    exact h r hr
  have := bound (by omega) v
  omega

/-- Observation in packets of p ticks, starting at date t. -/
def packets (x : Nat → α) (t p : Nat) (k : Nat) (r : Fin p) : α :=
  x (t+k*p+r.val)

/-- An aligned packet bound needs only a repeat estimate at aligned dates. -/
theorem packet_gap (t p : Nat) (hp : 0 < p) (m : Nat)
    (b : ∀ i j n, i < j → Match x (t+i*p) (t+j*p) (n*p) → n*p ≤ t+j*p+m)
    (n : Nat) : Many (packets x t p) n (8*n/7-(t+m)/p) (16*n/7) := by
  apply factor_gap
  intro i j l lt h
  have w : Match x (t+i*p) (t+j*p) (l*p) := by
    intro r hr
    have hl : r / p < l := (Nat.div_lt_iff_lt_mul hp).mpr hr
    have e := congrFun (h _ hl) ⟨r%p,Nat.mod_lt r hp⟩
    simp only [packets, Nat.add_mul] at e
    have u : r/p*p+r%p = r := by
      rw [Nat.mul_comm (r/p) p, Nat.add_comm, Nat.mod_add_div]
    simpa only [Nat.add_assoc,u] using e
  have z := b i j l lt w
  have u : (l-j)*p ≤ t+m := by rw [Nat.sub_mul]; omega
  have := (Nat.le_div_iff_mul_le hp).mpr u
  omega

section Physical

open Rule30Jen (cell cell_left cell_left_edge cell_eq_false_of_lt)
open Rule30DrivenLeft (L L_left L_col0 edge)

/-- Any left half with an advancing leftmost one. The driver at depth zero is free. -/
structure West (w : Nat → Nat → Bool) (m : Nat) : Prop where
  tip : ∀ t, w t (m+t) = true
  vacuum : ∀ t d, m+t < d → w t d = false
  lift : ∀ t d, w t (d+2) = xor (w (t+1) (d+1)) (w t (d+1) || w t d)

def pair (w : Nat → Nat → Bool) (t : Nat) := (w t 1,w t 0)

theorem pair_bound {w : Nat → Nat → Bool} {m : Nat} (e : West w m) :
    Bound (pair w) m := by
  intro i j n lt h
  have eq : ∀ d t, t+d ≤ n → t < n → w (i+t) d = w (j+t) d := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro t td tn
      match d with
      | 0 => exact congrArg Prod.snd (h t tn)
      | 1 => exact congrArg Prod.fst (h t tn)
      | k+2 =>
        rw [e.lift,e.lift, Nat.add_assoc, Nat.add_assoc j t 1,
          ih (k+1) (by omega) (t+1) (by omega) (by omega),
          ih (k+1) (by omega) t (by omega) (by omega),
          ih k (by omega) t (by omega) (by omega)]
  by_cases hn : n ≤ j+m
  · exact hn
  have z := eq (m+j) 0 (by omega) (by omega)
  simp [e.vacuum i (m+j) (by omega), e.tip] at z

theorem driven {s : Int → Bool} {m : Nat} (wall : Nat → Bool)
    (hs : ∀ p : Int, p < -(m : Int) → s p = false) (hm : s (-(m : Int)) = true)
    (pos : 0 < m) : West (fun t d => L wall s t (-(d : Int))) m where
  tip t := (edge (c:=wall) hs hm pos t).2
  vacuum t d h := (edge (c:=wall) hs hm pos t).1 _ (by omega)
  lift t d := by
    rw [show -((↑(d+2 : Nat)) : Int) = -((↑(d+1 : Nat)) : Int)-1 by omega,
      L_left t (by omega), show -((↑(d+1 : Nat)) : Int)+1 = -(d : Int) by omega]

theorem driven_pair_gap {s : Int → Bool} {m : Nat} (wall : Nat → Bool)
    (hs : ∀ p : Int, p < -(m : Int) → s p = false) (hm : s (-(m : Int)) = true)
    (pos : 0 < m) (n : Nat) :
    Many (fun t => (L wall s t (-1), wall t)) n (8*n/7-m) (16*n/7) := by
  have h := factor_gap (pair_bound (driven wall hs hm pos)) n
  unfold pair at h
  simpa only [Int.natCast_one, Int.natCast_zero, Int.neg_zero, L_col0] using h

/-- A single binary head suffices when reading aligned periods of a periodic wall. -/
theorem periodic_wall_gap {s : Int → Bool} {m : Nat} {wall : Nat → Bool}
    (hs : ∀ z : Int, z < -(m : Int) → s z = false) (hm : s (-(m : Int)) = true)
    (pos : 0 < m) (t p : Nat) (hp : 0 < p)
    (per : ∀ a, t ≤ a → wall (a+p) = wall a) (n : Nat) :
    Many (packets (fun a => L wall s a (-1)) t p) n (8*n/7-(t+m)/p) (16*n/7) := by
  apply packet_gap _ _ hp m
  intro i j l lt g
  have wp : ∀ r k, wall (t+k*p+r) = wall (t+r) := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, show t+(k*p+p)+r=t+k*p+r+p by omega, per _ (by omega), ih]
  apply pair_bound (driven wall hs hm pos) (i:=t+i*p) (j:=t+j*p)
    (by have := Nat.mul_lt_mul_of_pos_right lt hp; omega)
  intro r hr
  simp only [pair, Int.natCast_one, Int.natCast_zero, Int.neg_zero, L_col0, wp]
  exact Prod.ext (g _ hr) rfl

theorem constant_wall_gap {s : Int → Bool} {m : Nat} {wall : Nat → Bool}
    (hs : ∀ z : Int, z < -(m : Int) → s z = false) (hm : s (-(m : Int)) = true)
    (pos : 0 < m) (t : Nat) (b : Bool)
    (const : ∀ a, t ≤ a → wall a = b) (n : Nat) :
    Many (fun i => L wall s (t+i) (-1)) n (8*n/7-(t+m)) (16*n/7) := by
  apply factor_gap
  intro i j l lt h
  apply shift_bound (pair_bound (driven wall hs hm pos)) t lt
  intro r hr
  simp only [pair, Int.natCast_one, Int.natCast_zero, Int.neg_zero, L_col0,
    const (t+(i+r)) (by omega), const (t+(j+r)) (by omega)]
  exact Prod.ext (h r hr) rfl

theorem actual : West (fun t d => cell t (-(d:Int))) 0 where
  tip t := by simpa using cell_left_edge t
  vacuum t d h := cell_eq_false_of_lt _ _ (by omega)
  lift t d := by
    rw [show -((↑(d+2 : Nat)) : Int) = -((↑(d+1 : Nat)) : Int)-1 by omega,
      cell_left, show -((↑(d+1 : Nat)) : Int)+1 = -(d : Int) by omega]

theorem actual_bound : Bound (fun t => (cell t (-1),cell t 0)) 0 := by
  exact pair_bound actual

theorem actual_gap (n : Nat) :
    Many (fun t => (cell t (-1),cell t 0)) n (8*n/7) (16*n/7) :=
  factor_gap actual_bound n


/-- The white-phase view of the eastern neighbor. All black phases are erased. -/
def visible (a : Nat) : Bool := !cell a 0 && cell a 1

theorem visible_packet_gap (T p : Nat) (hp : 0 < p)
    (per : ∀ a, T ≤ a → cell (a+p) 0 = cell a 0) (n : Nat) :
    Many (packets visible T p) n (8*n/7-T/p) (16*n/7) := by
  apply packet_gap _ _ hp 0
  intro i j l lt h
  apply actual_bound (i:=T+i*p) (j:=T+j*p)
    (by have := Nat.mul_lt_mul_of_pos_right lt hp; omega)
  have wp : ∀ r k, cell (T+k*p+r) 0 = cell (T+r) 0 := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, show T+(k*p+p)+r=T+k*p+r+p by omega, per _ (by omega), ih]
  intro r hr
  have z := h r hr
  unfold visible at z
  rw [wp,wp] at z
  have west : ∀ a, cell a (-1) = xor (cell (a+1) 0) (cell a 0 || cell a 1) := by
    intro a
    simpa using cell_left a 0
  dsimp only
  rw [west,west,show T+i*p+r+1=T+i*p+(r+1) by omega,
    show T+j*p+r+1=T+j*p+(r+1) by omega,wp,wp,wp,wp]
  cases e : cell (T+r) 0 <;> simp [e] at z ⊢
  exact z

/-- If no two center blacks are consecutive after T, a head block by itself
    reconstructs westward. This uses no periodicity of the center. -/
theorem isolated_gap (T : Nat)
    (iso : ∀ a, T ≤ a → cell a 0 = true → cell (a+1) 0 = false) (n : Nat) :
    Many (fun i => cell (T+i) (-1)) n (8*n/7-T) (16*n/7) := by
  let w := fun (a d : Nat) => if d=0 then false else cell (T+a) (-(d:Int))
  have shield : ∀ t, T ≤ t → (cell t (-1) || cell t 0) = cell t (-1) := by
    intro t ht
    cases b : cell t 0 with
    | false => simp
    | true =>
      have z : cell t (-1) = xor (cell (t+1) 0) (cell t 0 || cell t 1) := cell_left t 0
      simp [iso t ht b,b] at z
      simp [z]
  have v : ∀ a d, w a (d+2) = xor (w (a+1) (d+1)) (w a (d+1) || w a d) := by
    intro a d
    have h := actual.lift (T+a) d
    cases d with
    | zero =>
      change cell (T+a) (-2) = xor (cell (T+a+1) (-1)) (cell (T+a) (-1) || cell (T+a) 0) at h
      rw [shield _ (by omega)] at h
      change cell (T+a) (-2) = xor (cell (T+a+1) (-1)) (cell (T+a) (-1) || false)
      simpa using h
    | succ d => exact h
  by_cases hl : 0 < T
  · have b : West w T := by
      refine ⟨?_,?_,v⟩
      · intro t
        simp only [w,ite_eq_right (by omega : T+t ≠ 0),cell_left_edge]
      · intro t d hd
        simp only [w,ite_eq_right (by omega : d ≠ 0)]
        exact cell_eq_false_of_lt _ _ (by omega)
    apply factor_gap
    intro i j k ij e
    apply pair_bound b ij
    exact fun r hr => Prod.ext (e r hr) rfl
  · -- The singleton begins with two black center ticks.
    have zero : T = 0 := by omega
    have := iso 0 (by omega) rfl
    exact False.elim (Bool.noConfusion this)

end Physical
end Ruliology.CellularAutomata.Rule30OrbitWords

namespace Ruliology.CellularAutomata.Rule30OrbitWords
open Rule30Jen

/- Radius-four rank argument using the table from
   Rule30Certificates.MirrorPairs. The edge check now also proves strict descent
   outside ranks 10 and 11, and distinct packed rows at a rank-10 tie. -/

structure Row where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool
  i : Bool
  deriving DecidableEq

def pack (x : Row) : Nat :=
  x.a.toNat + 2*x.b.toNat + 4*x.c.toNat + 8*x.d.toNat + 16*x.e.toNat +
  32*x.f.toNat + 64*x.g.toNat + 128*x.h.toNat + 256*x.i.toNat

def read (n : Nat) : Row :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4, n.testBit 5,
    n.testBit 6, n.testBit 7, n.testBit 8⟩

def tick (x : Row) (l r : Bool) : Row :=
  ⟨rule l x.a x.b, rule x.a x.b x.c, rule x.b x.c x.d, rule x.c x.d x.e,
   rule x.d x.e x.f, rule x.e x.f x.g, rule x.f x.g x.h, rule x.g x.h x.i, rule x.h x.i r⟩

def middle (x : Row) := (xor x.d x.f, xor x.c x.g, xor x.b x.h)

def outer (x : Row) := xor x.a x.i

def same (x y : Row) : Prop := middle x = middle y ∧ outer x = outer y

def partner (x : Row) (m : Nat) : Row :=
  let a := m.testBit 0
  let b := m.testBit 1
  let c := m.testBit 2
  let d := m.testBit 3
  let e := m.testBit 4
  ⟨xor x.a a, xor x.b b, xor x.c c, xor x.d d, xor x.e e, xor x.f d,
    xor x.g c, xor x.h b, xor x.i a⟩

open Rule30Certificates.MirrorPairs (table)

def rank (x y : Row) : Nat :=
  let u := pack x
  (table >>> (5 * (u + 512 * ((u ^^^ pack y) % 32)))) % 32

def follow (n : Nat) : Nat :=
  match n with
  | 170 => 170 | 341 => 341
  | 34 => 375 | 375 => 273 | 273 => 443 | 443 => 136
  | 136 => 477 | 477 => 68 | 68 => 238 | 238 => 34
  | _ => 0

def legal (x y u v : Row) : Bool :=
  let r := rank x y
  let s := rank u v
  decide (s < r) || ((s == r) &&
    (if r == 11 then x.d == y.d && x.e == y.e else
       r == 10 && pack u == follow (pack x) && pack x != pack y))

def both (p : Bool → Bool) : Bool := p false && p true

def check (i m : Nat) : Bool :=
  let x := read i
  let y := partner x m
  if middle (tick x false false) == middle (tick y false false) then
    both fun a => both fun b => both fun c => both fun d =>
      let u := tick x a b
      let v := tick y c d
      outer u != outer v || legal x y u v
  else true

def allN (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allN p n

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem verified : allN (fun i => allN (check i) 32) 512 = true := by decide +kernel

private theorem allN_get {p : Nat → Bool} {n : Nat} (h : allN p n = true) (i : Nat)
    (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e ▸ h.1
    exact ih h.2 (by omega)

private theorem both_get {p : Bool → Bool} (h : both p = true) (x : Bool) : p x = true := by
  rw [both, Bool.and_eq_true] at h
  cases x
  · exact h.1
  · exact h.2

private theorem encoding (x : Row) : pack x < 512 ∧ read (pack x) = x := by
  have tab : ∀ a b c d e f g h i, let u : Row := ⟨a,b,c,d,e,f,g,h,i⟩
    pack u < 512 ∧ read (pack u) = u := by decide +kernel
  cases x
  exact tab _ _ _ _ _ _ _ _ _

private theorem represent (x y : Row) (h : same x y) : ∃ m, m < 32 ∧ partner x m = y := by
  let q : Row := ⟨xor x.a y.a, xor x.b y.b, xor x.c y.c, xor x.d y.d, xor x.e y.e,
    false, false, false, false⟩
  refine ⟨pack q, ?_, ?_⟩
  · exact (by decide : ∀ a b c d e, pack ⟨a,b,c,d,e,false,false,false,false⟩ < 32) _ _ _ _ _
  have recover : ∀ a b c d : Bool, xor a b = xor c d → xor b (xor a c) = d := by decide
  have cancel : ∀ a b : Bool, xor a (xor a b) = b := by decide
  have r := (encoding q).2
  simp only [read, q, Row.mk.injEq] at r
  simp only [same, middle, outer, Prod.mk.injEq] at h
  obtain ⟨ra,rb,rc,rd,re,_⟩ := r
  obtain ⟨⟨hd,hc,hb⟩,ha⟩ := h
  simp only [partner, q, ra, rb, rc, rd, re, cancel, recover _ _ _ _ ha,
    recover _ _ _ _ hb, recover _ _ _ _ hc, recover _ _ _ _ hd]

theorem step (x y : Row) (a b c d : Bool) (h : same x y)
    (h' : same (tick x a b) (tick y c d)) : legal x y (tick x a b) (tick y c d) = true := by
  obtain ⟨m,hm,rfl⟩ := represent x y h
  have e := encoding x
  have g := allN_get (allN_get verified (pack x) e.1) m hm
  have mid : middle (tick x false false) = middle (tick (partner x m) false false) := h'.1
  simp only [check, e.2, mid, BEq.rfl, ite_true] at g
  have ok := both_get (both_get (both_get (both_get g a) b) c) d
  simpa only [h'.2, bne_self_eq_false, Bool.false_or] using ok

def row (t : Nat) : Row :=
  ⟨cell t (-4), cell t (-3), cell t (-2), cell t (-1), cell t 0,
   cell t 1, cell t 2, cell t 3, cell t 4⟩

theorem evolve (t : Nat) : row (t+1) = tick (row t) (cell t (-5)) (cell t 5) := rfl

def repeatFollow (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => follow (repeatFollow x n)

private theorem nine (t : Nat) :
    repeatFollow (pack (row t)) 9 = repeatFollow (pack (row t)) 1 :=
  (by decide +kernel : ∀ i : Fin 512, repeatFollow i.val 9 = repeatFollow i.val 1)
    ⟨_, (encoding (row t)).1⟩

open Rule30DrivenLeft (exists_least_nat)

private theorem pack_inj {a b : Row} (h : pack a = pack b) : a=b :=
  (encoding a).2.symm.trans ((congrArg read h).trans (encoding b).2)

/-- The mirror observations at distances 1 through 4, in that order. -/
def mirror (t : Nat) :=
  ((xor (cell t (-1)) (cell t 1), xor (cell t (-2)) (cell t 2),
     xor (cell t (-3)) (cell t 3)), xor (cell t (-4)) (cell t 4))

def score (i j r : Nat) := rank (row (i+r)) (row (j+r))

def Quiet (a n : Nat) : Prop := ∀ r, r < n → mirror (a+r) = mirror (a+r+8)

section Common
variable {i j n : Nat} (h : Match mirror i j n)
include h

private theorem control {r : Nat} (hr : r+1 < n) :
    score i j (r+1) < score i j r ∨
    (score i j (r+1) = score i j r ∧
    ((score i j r = 11 ∧ (cell (i+r) (-1),cell (i+r) 0) =
      (cell (j+r) (-1),cell (j+r) 0)) ∨
     (score i j r = 10 ∧ pack (row (i+(r+1))) = follow (pack (row (i+r))) ∧
       pack (row (i+r)) ≠ pack (row (j+r))))) := by
  have d : ∀ k, k < n → same (row (i+k)) (row (j+k)) :=
    fun k hk => ⟨congrArg Prod.fst (h k hk),congrArg Prod.snd (h k hk)⟩
  have z := step _ _ (cell (i+r) (-5)) (cell (i+r) 5) (cell (j+r) (-5))
    (cell (j+r) 5) (d r (by omega)) (d (r+1) hr)
  change legal (row (i+r)) (row (j+r)) (row (i+(r+1))) (row (j+(r+1))) = true at z
  simp only [legal,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,beq_iff_eq] at z
  rcases z with l | ⟨e,v⟩
  · exact Or.inl l
  refine Or.inr ⟨e,?_⟩
  split at v
  · rename_i q
    simp only [Bool.and_eq_true,beq_iff_eq] at v
    exact Or.inl ⟨by simpa [score] using q, Prod.ext v.1 v.2⟩
  · simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at v
    exact Or.inr ⟨v.1.1,v.1.2,v.2⟩

private theorem descend {r s : Nat} (lo : r ≤ s) (hi : s < n) :
    score i j s ≤ score i j r := by
  induction lo with
  | refl => omega
  | step v ih =>
    exact Nat.le_trans (show score i j _ ≤ _ from (control h hi).elim Nat.le_of_lt (fun e => Nat.le_of_eq e.1)) (ih (by omega))

private theorem upper {r : Nat} (hr : r < n) : score i j r ≤ 11 ∨ score i j r + r ≤ 31 := by
  induction r with
  | zero =>
    right
    unfold score rank
    dsimp only
    omega
  | succ r ih =>
    have := ih (by omega)
    rcases control h hr with lt | ⟨eq,⟨e,_⟩ | ⟨e,_⟩⟩ <;> omega

private theorem lower (k : Nat) {r : Nat} (hr : r+k < n) : 10 ≤ score i j r ∨ k ≤ score i j r := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    have := ih (r:=r+1) (by omega)
    rcases control h (r:=r) (by omega) with lt | ⟨eq,⟨e,_⟩ | ⟨e,_⟩⟩ <;> omega

private theorem late (lt : i < j) {r : Nat} (lo : j+43 ≤ r) (hi : r+10 < n) :
    score i j r = 10 := by
  have up : score i j r ≤ 11 := by have := upper h (r:=r) (by omega); omega
  have dn := lower h 10 hi
  by_cases e : score i j r = 11
  · have stable : ∀ s, 21 ≤ s → s ≤ r → score i j s = 11 := by
      intro s hs sr
      have := descend h sr (by omega)
      have := upper h (r:=s) (by omega)
      omega
    have z : Match (fun t => (cell t (-1),cell t 0)) (i+21) (j+21) (r-21) := by
      intro k hk
      have a := stable (21+k) (by omega) (by omega)
      have b := stable (21+k+1) (by omega) (by omega)
      rw [Nat.add_assoc,Nat.add_assoc]
      rcases control h (r:=21+k) (by omega) with v | ⟨_,⟨_,v⟩ | ⟨u,_⟩⟩
      · omega
      · exact v
      · omega
    have := actual_bound (by omega) z
    omega
  omega

private theorem forced (lt : i < j) {r : Nat} (lo : j+43 ≤ r) (hi : r+11 < n) :
    pack (row (i+(r+1))) = follow (pack (row (i+r))) ∧
    pack (row (i+r)) ≠ pack (row (j+r)) := by
  have := late h lt lo (by omega)
  have := late h lt (r:=r+1) (by omega) hi
  rcases control h (r:=r) (by omega) with v | ⟨_,⟨e,_⟩ | ⟨_,v⟩⟩
  · omega
  · omega
  · exact v

private theorem flat (lt : i < j) {r : Nat} (lo : j+44 ≤ r) (hi : r+18 < n) :
    row (i+r) = row (i+r+8) := by
  let b := r-1
  have z : ∀ k, k ≤ 9 →
      pack (row (i+(b+k))) = repeatFollow (pack (row (i+b))) k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [← Nat.add_assoc b k 1, (forced h lt (r:=b+k) (by unfold b; omega) (by unfold b; omega)).1,
        repeatFollow, ih (by omega)]
  apply pack_inj
  rw [show i+r=i+(b+1) by unfold b; omega, show i+(b+1)+8=i+(b+9) by omega, z 1 (by omega),
    z 9 (by omega), nine]

theorem suffix (lt : i < j) {r : Nat} (lo : j+44 ≤ r) (hi : r+18 < n) :
    mirror (i+r) = mirror (i+r+8) :=
  congrArg (fun a => (middle a,outer a)) (flat h lt lo hi)
end Common

/-- No long mirror agreement at lag eight can start too early. -/
theorem quiet_limit {a k : Nat} (q : Quiet a k) : k ≤ a+70 := by
  by_cases e : k ≤ a+70
  · exact e
  have m : Match mirror a (a+8) k := by
    intro r hr
    rw [show a+8+r=a+r+8 by omega]
    exact q _ hr
  have f := flat m (by omega) (r:=a+52) (by omega) (by omega)
  have d := (forced m (by omega) (r:=a+52) (by omega) (by omega)).2
  exact False.elim (d (congrArg pack (f.trans (by rw [show a+(a+52)+8=a+8+(a+52) by omega]))))

/-- A repeat with a long overlap forces the lag-eight agreement back to its start. -/
theorem early {i j n : Nat} (lt : i < j) (m : Match mirror i j n) : n ≤ 2*j+100 := by
  by_cases e : n ≤ 2*j+100
  · exact e
  have backwards : ∀ a r, a+r = n-19 →
      mirror (i+r) = mirror (i+r+8) := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro r hr
      by_cases l : j+44 ≤ r
      · exact suffix m lt l (by omega)
      · have z := ih (a-(j-i)) (by omega) (r+(j-i)) (by omega)
        rw [m r (by omega), Nat.add_assoc, m (r+8) (by omega)]
        rwa [show j+r=i+(r+(j-i)) by omega, show j+(r+8)=i+(r+(j-i))+8 by omega]
  have q : Quiet i (n-18) := fun r hr => backwards (n-19-r) r (by omega)
  have := quiet_limit q
  omega

theorem bounded_quiet {k : Nat} (q : ∀ a, ¬ Quiet a k) :
    Bound mirror (k+62) := by
  intro i j n lt m
  by_cases e : n ≤ j+(k+62)
  · exact e
  apply False.elim
  apply q (i+(j+44))
  intro r hr
  rw [Nat.add_assoc]
  exact suffix m lt (by omega) (by omega)

def Still (u : Nat) := mirror u = mirror (u+8)

private theorem copy {a b n : Nat} (m : Match mirror a b n) (r : Nat) (hr : r+8 < n) :
    Still (a+r) ↔ Still (b+r) := by
  unfold Still
  rw [m r (by omega),Nat.add_assoc,m _ hr, Nat.add_assoc]

private theorem opposite {a b n : Nat} (m : Match mirror a b n) : Match mirror b a n :=
  fun _ h => (m _ h).symm

def LongQuiet := ∀ n, ∃ a, Quiet a n

/-- A block of agreements bounded on each side by a disagreement. -/
private theorem ends (hs : LongQuiet) (l : Nat) :
    (∃ b, l ≤ b ∧ ¬Still b ∧ ∀ u, u < b → b ≤ u+l → Still u) ∧
    (∃ a, l ≤ a ∧ ¬Still a ∧ ∀ u, a < u → u ≤ a+l → Still u) := by
  obtain ⟨s,q,first⟩ := exists_least_nat (hs (l+100))
  have le := quiet_limit q
  constructor
  · have ex : ∃ b, s ≤ b ∧ ¬Still b := by
      by_cases h : ∃ b, s ≤ b ∧ ¬Still b
      · exact h
      · have w : Quiet s (s+71) := fun r _ => Classical.byContradiction
          fun p => h ⟨s+r,by omega,p⟩
        have := quiet_limit w
        omega
    obtain ⟨b,⟨sb,nb⟩,min⟩ := exists_least_nat ex
    have bnd : s+l ≤ b := by
      by_cases u : b < s+l
      · have := q (b-s) (by omega)
        rw [show s+(b-s)=b by omega] at this
        exact False.elim (nb this)
      · omega
    exact ⟨b,by omega,nb,fun u hu w => Classical.byContradiction
      fun p => min u hu ⟨by omega,p⟩⟩
  · refine ⟨s-1,by omega,?_,?_⟩
    · intro b
      apply first (s-1) (by omega)
      intro r hr
      cases r with
      | zero => exact b
      | succ r =>
        rw [show s-1+(r+1)=s+r by omega]
        exact q _ (by omega)
    · intro u hu hw
      have := q (u-s) (by omega)
      rw [show s+(u-s)=u by omega] at this
      exact this

private theorem gap_quiet (hs : LongQuiet) {k n : Nat} (size : 4*k+400 ≤ n) :
    ∃ W, Many mirror n (5*k) W := by
  obtain ⟨⟨b,bigB,notB,pre⟩,⟨a,bigA,notA,post⟩⟩ := ends hs n
  let u := fun i => 5*k+111-i
  let f := fun i => if i < 2*k then i else if i < 4*k then b-(i+130) else a-u i
  have first : ∀ i, i < 2*k → f i = i := fun i hi => ite_eq_left hi
  have mid : ∀ i, 2*k ≤ i → i < 4*k → f i = b-(i+130) := by
    intro i lo hi
    simp only [f,ite_eq_right (by omega : ¬i < 2*k),ite_eq_left hi]
  have last : ∀ i, 4*k ≤ i → f i = a-u i := by
    intro i lo
    simp only [f,ite_eq_right (by omega : ¬i < 2*k),ite_eq_right (by omega : ¬i < 4*k)]
  have before : ∀ i, 2*k ≤ i → i < 4*k → ∀ r, r < i+130 → Still (f i+r) := by
    intro i lo hi r hr
    rw [mid _ lo hi]
    exact pre _ (by omega) (by omega)
  have after : ∀ i, 4*k ≤ i → i < 5*k → ∀ r, u i < r → r+8 < n → Still (f i+r) := by
    intro i lo hi r l hr
    rw [last _ lo]
    unfold u at *
    exact post _ (by omega) (by omega)
  have diff : ∀ i j, i < j → j < 5*k → ¬Match mirror (f i) (f j) n := by
    intro i j ij hi m
    by_cases fi : i < 2*k
    · rw [first _ fi] at m
      by_cases fj : j < 2*k
      · rw [first _ fj] at m
        have := early ij m
        omega
      by_cases mj : j < 4*k
      · have q : Quiet i (j+130) := fun r hr =>
          (copy m r (by omega)).mpr (before j (by omega) mj _ hr)
        have := quiet_limit q
        omega
      · have ju : u j ≤ k+111 := by unfold u; omega
        have q : Quiet (i+(u j+1)) (n-9-u j) := by
          intro r hr
          rw [Nat.add_assoc]
          exact (copy m (u j+1+r) (by omega)).mpr (after j (by omega) hi _ (by omega) (by omega))
        have := quiet_limit q
        omega
    by_cases mi : i < 4*k
    · apply notB
      suffices Still (f i+(i+130)) by rwa [mid i (by omega) mi, show b-(i+130)+(i+130)=b by omega] at this
      apply (copy m (i+130) (by omega)).mpr
      by_cases mj : j < 4*k
      · exact before j (by omega) mj _ (by omega)
      · exact after j (by omega) hi _ (by unfold u; omega) (by omega)
    · have ui : u i ≤ k+111 := by unfold u; omega
      apply notA
      suffices Still (f i+u i) by rwa [last i (by omega), show a-u i+u i=a by omega] at this
      exact (copy m (u i) (by omega)).mpr (after j (by omega) hi _ (by unfold u; omega) (by omega))
  refine ⟨n+a+b,f,?_,?_⟩
  · intro i hi
    unfold f
    split
    · omega
    · split <;> omega
  · intro i j hi hj m
    by_cases l : i < j
    · exact False.elim (diff i j l hj m)
    by_cases g : j < i
    · exact False.elim (diff j i g hi (opposite m))
    omega

theorem unbounded_quiet (hs : LongQuiet) (n : Nat) :
    ∃ W, Many mirror n (5*n/4-504) W := by
  by_cases sz : n < 400
  · exact ⟨0, id,fun i hi => by omega, fun _ _ hi _ _ => by omega⟩
  obtain ⟨W,h⟩ := gap_quiet hs (k:=(n-400)/4) (n:=n) (by omega)
  exact ⟨W,h.weaken (by omega) (Nat.le_refl _)⟩

/-- Linear factor excess for the original four fixed mirror discrepancies.
    The additive constant is uniform over n. -/
theorem mirror_gap : ∃ c, ∀ n, ∃ W, Many mirror n (8*n/7-c) W := by
  by_cases hs : LongQuiet
  · refine ⟨504,?_⟩
    intro n
    obtain ⟨W,h⟩ := unbounded_quiet hs n
    exact ⟨W,h.weaken (by omega) (Nat.le_refl _)⟩
  · have t : ∃ k, ∀ a, ¬ Quiet a k := by
      apply Classical.byContradiction
      intro no
      exact hs fun k => Classical.byContradiction fun p => no ⟨k,fun a ha => p ⟨a,ha⟩⟩
    obtain ⟨k,hk⟩ := t
    exact ⟨k+62,fun n => ⟨_,factor_gap (bounded_quiet hk) n⟩⟩
end Ruliology.CellularAutomata.Rule30OrbitWords
