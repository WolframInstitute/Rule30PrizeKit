module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30DrivenLeft
public import Ruliology.CellularAutomata.Rule30MirrorRecovery
public import Ruliology.CellularAutomata.Rule30RepeatRecurrence
public import Ruliology.CellularAutomata.Rule30MaskedPacking

/-!
# Factor counts for adjacent columns, wall traces and mirror comparisons

Western reconstruction bounds the length of a repeat in the single seed's
columns (−1, 0) by the later start. Rule30MaskedPacking.packing then gives
at least ⌊6n/5⌋ distinct length-n factors with starts through 2n. For a wall
or a grouped observation, an error E in the repeat bound gives
⌊6n/5⌋ − E factors with starts through 2n + E.

Trevor Cappallo's Rule30MirrorRecovery.mirror_bound gives the strict
bound n < j + 70 for a mirror repeat with later start j. The resulting
error 69 gives an explicit deadline for all four mirror readings together.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30OrbitWords

open Rule30RepeatRecurrence (Match Bound)
open Rule30MaskedPacking (Packed packing)

variable {α : Type} {x : Nat → α} {c : Nat}

theorem shift_bound (bound : Bound x c) (t : Nat) : Bound (fun i => x (t+i)) (t+c) := by
  intro i j n ij h
  have v : Match x (t+i) (t+j) n := by
    intro r hr
    rw [Nat.add_assoc,Nat.add_assoc]
    exact h r hr
  have := bound (t+i) (t+j) n (by omega) v
  omega

/-- Observation in packets of p ticks, starting at date t. -/
def packets (x : Nat → α) (t p : Nat) (k : Nat) (r : Fin p) : α :=
  x (t+k*p+r.val)

/-- An aligned packet bound needs only a repeat estimate at aligned dates. -/
theorem packet_gap (t p : Nat) (hp : 0 < p) (m : Nat)
    (b : ∀ i j n, i < j → Match x (t+i*p) (t+j*p) (n*p) → n*p ≤ t+j*p+m)
    (n : Nat) : Packed (packets x t p) n (n+n/5-(t+m)/p) (2*n+(t+m)/p) := by
  apply packing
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
    Packed (fun t => (L wall s t (-1), wall t)) n (n+n/5-m) (2*n+m) := by
  have h := packing (pair_bound (driven wall hs hm pos)) n
  unfold pair at h
  simpa only [Int.natCast_one, Int.natCast_zero, Int.neg_zero, L_col0] using h

/-- A single binary head suffices when reading aligned periods of a periodic wall. -/
theorem periodic_wall_gap {s : Int → Bool} {m : Nat} {wall : Nat → Bool}
    (hs : ∀ z : Int, z < -(m : Int) → s z = false) (hm : s (-(m : Int)) = true)
    (pos : 0 < m) (t p : Nat) (hp : 0 < p)
    (per : ∀ a, t ≤ a → wall (a+p) = wall a) (n : Nat) :
    Packed (packets (fun a => L wall s a (-1)) t p) n (n+n/5-(t+m)/p) (2*n+(t+m)/p) := by
  apply packet_gap _ _ hp m
  intro i j l lt g
  have wp : ∀ r k, wall (t+k*p+r) = wall (t+r) := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, show t+(k*p+p)+r=t+k*p+r+p by omega, per _ (by omega), ih]
  apply pair_bound (driven wall hs hm pos) (t+i*p) (t+j*p) (l*p)
    (by have := Nat.mul_lt_mul_of_pos_right lt hp; omega)
  intro r hr
  simp only [pair, Int.natCast_one, Int.natCast_zero, Int.neg_zero, L_col0, wp]
  exact Prod.ext (g _ hr) rfl

theorem constant_wall_gap {s : Int → Bool} {m : Nat} {wall : Nat → Bool}
    (hs : ∀ z : Int, z < -(m : Int) → s z = false) (hm : s (-(m : Int)) = true)
    (pos : 0 < m) (t : Nat) (b : Bool)
    (const : ∀ a, t ≤ a → wall a = b) (n : Nat) :
    Packed (fun i => L wall s (t+i) (-1)) n (n+n/5-(t+m)) (2*n+(t+m)) := by
  apply packing
  intro i j l lt h
  apply shift_bound (pair_bound (driven wall hs hm pos)) t i j l lt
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

/-- The adjacent columns have ⌊6n/5⌋ distinct length-n factors by start 2n. -/
theorem actual_gap (n : Nat) :
    Packed (fun t => (cell t (-1),cell t 0)) n (n+n/5) (2*n) := by
  simpa only [Nat.sub_zero, Nat.add_zero] using packing actual_bound n

/-- The white-phase view of the eastern neighbor. All black phases are erased. -/
def visible (a : Nat) : Bool := !cell a 0 && cell a 1

theorem visible_packet_gap (T p : Nat) (hp : 0 < p)
    (per : ∀ a, T ≤ a → cell (a+p) 0 = cell a 0) (n : Nat) :
    Packed (packets visible T p) n (n+n/5-T/p) (2*n+T/p) := by
  apply packet_gap _ _ hp 0
  intro i j l lt h
  apply actual_bound (T+i*p) (T+j*p) (l*p)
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
    Packed (fun i => cell (T+i) (-1)) n (n+n/5-T) (2*n+T) := by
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
    apply packing
    intro i j k ij e
    apply pair_bound b i j k ij
    exact fun r hr => Prod.ext (e r hr) rfl
  · -- The singleton begins with two black center ticks.
    have zero : T = 0 := by omega
    have := iso 0 (by omega) rfl
    exact False.elim (Bool.noConfusion this)

end Physical

open Rule30Jen (cell)
open Rule30MirrorRecovery (mirrors)

/-- The joint mirror readings at radii 1 through 4 have at least
    ⌊6n/5⌋ − 69 distinct length-n factors with starts through 2n + 69. -/
theorem mirror_gap (n : Nat) :
    Packed (mirrors cell) n (n+n/5-69) (2*n+69) := by
  apply packing
  intro i j d lt h
  have := Rule30MirrorRecovery.mirror_bound (n := d) lt h
  omega

end Ruliology.CellularAutomata.Rule30OrbitWords
