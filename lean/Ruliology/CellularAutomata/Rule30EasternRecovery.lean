module

public import Ruliology.CellularAutomata.Rule30CoincidentForks
public import Ruliology.CellularAutomata.Rule30RightPeriods
public import Ruliology.CellularAutomata.Rule30SidewaysSynchronization

/-!
# Recover earlier columns from a proper part of the singleton east

Every arithmetic progression of single-seed ages contains a subprogression
on which sites 1 through t-L determine the previous k center readings,
even against arbitrary Rule 30 histories. Both k and L are arbitrary.
One subprogression can serve all offsets up to a prescribed bound. Including
site zero also recovers the earlier western neighbors.

The reset 010 at the left edge erases the unknown inverse state. Copy
it at the same depth from the right edge by diagonal periodicity. Further
refinements put each next copy inside the part already reconstructed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EasternRecovery
open Rule30Jen Rule30Diagonals Rule30RightPeriods
open Rule30CoincidentForks (IsR30)
open Rule30SidewaysSynchronization (sync_010 singleton_crystal_has_010 crystal010Offset)

/-- Inside every progression, choose one right depth that works throughout
a subprogression. The whole reset avoids the omitted tip. -/
private theorem copied (a d L : Nat) (hd : 0 < d) :
    ∃ b q r : Nat, 0 < q ∧ L+2 ≤ r ∧ ∀ n : Nat,
      let t := a+d*(b+q*n)
      r+2 ≤ t ∧ cell t ((t:Int)-r+2) = false ∧
      cell t ((t:Int)-r+1) = true ∧ cell t ((t:Int)-r) = false := by
  let A := a+d*(L+20)
  let u := crystal010Offset (A % 4)
  let r := 2*A-u
  let q := 2^r
  have hA : L+20 ≤ A := Nat.le_trans (Nat.le_mul_of_pos_left _ hd) (Nat.le_add_left _ _)
  obtain ⟨hu,h0,h1,h2⟩ := singleton_crystal_has_010 (a := A) (by omega)
  change u+2 < 20 at hu
  have hr : L+2 ≤ r := by unfold r; omega
  have hq : 0 < q := Nat.pow_pos (by decide)
  refine ⟨L+20+q*(r+2),q,r,hq,hr,?_⟩
  intro n
  let t := a+d*(L+20+q*(r+2)+q*n)
  have ht : t = A+d*(r+2+n)*q := by
    unfold t A
    rw [Nat.mul_comm q (r+2), Nat.mul_comm q n]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  refine ⟨?_,?_⟩
  · change r+2 ≤ t
    rw [ht]
    have h := Nat.le_mul_of_pos_left (r+2+n) hd
    have h' := Nat.le_mul_of_pos_right (d*(r+2+n)) hq
    omega
  have equal (j : Nat) (hj : j ≤ 2) : cell t ((t:Int)-r+j) = cell A (-(A:Int) + ((u+j:Nat):Int)) := by
    calc
      _ = R (r-j) t := by unfold R; congr 1; omega
      _ = R (r-j) A := by
        rw [ht]
        exact ((per_R_periodic (r-j)).pow_mono (show r-j ≤ r by omega)).mul (d*(r+2+n)) A
      _ = _ := by unfold R r; congr 1; omega
  refine ⟨(equal 2 (by decide)).trans h0, (equal 1 (by decide)).trans h1, ?_⟩
  simpa only [Int.add_zero, Int.ofNat_zero, Nat.add_zero] using (equal 0 (by decide)).trans h2

/-- A comparison with any other history of sufficient age. Start the
known interval at 1 for center recovery or at 0 for western recovery. -/
def Reads (k L t : Nat) : Prop :=
  k ≤ t ∧ ∀ (X : Nat → Int → Bool), IsR30 X → ∀ s : Nat, k ≤ s →
    ∀ lo : Int, 0 ≤ lo → lo ≤ 1 →
    (∀ j : Int, lo ≤ j → j ≤ (t:Int)-L → cell t j = X s j) →
    ∀ h : Nat, 0 < h → h ≤ k → cell (t-h) (lo-1) = X (s-h) (lo-1)

private theorem descend (k L r t : Nat) (hr : L+2 ≤ r) (ht : r+2 ≤ t)
    (hm : cell t ((t:Int)-r+2) = false ∧
      cell t ((t:Int)-r+1) = true ∧ cell t ((t:Int)-r) = false) (prev : Reads k r (t-1)) :
    Reads (k+1) L t := by
  cases t with
  | zero => omega
  | succ t =>
    change Reads k r t at prev
    obtain ⟨hk,lower⟩ := prev
    refine ⟨by omega,?_⟩
    intro X hx s hs lo hl hu eq h hh hh'
    cases s with
    | zero => omega
    | succ s =>
      let p : Int := ↑(t+1)-r+2
      have same := sync_010 (cell t) (X s) (q := lo) (p := p)
        (fun j hj hj' => (eq j hj (by unfold p at hj'; omega)).trans (hx s j))
        (by unfold p; omega) hm.1
        (by rw [show p-1 = (↑(t+1):Int)-r+1 by unfold p; omega]; exact hm.2.1)
        (by rw [show p-2 = (↑(t+1):Int)-r by unfold p; omega]; exact hm.2.2)
      cases h with
      | zero => omega
      | succ h =>
        rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
        by_cases hz : h = 0
        · subst h
          exact same _ (by omega) (by unfold p; omega)
        · exact lower X hx s (by omega) lo hl hu
            (fun j hj hj' => same j (by omega) (by unfold p; omega)) h (by omega) (by omega)

/-- Every positive-step progression contains a positive-step subprogression. -/
def Frequent (P : Nat → Prop) : Prop :=
  ∀ a d : Nat, 0 < d → ∃ b q : Nat, 0 < q ∧ ∀ n, P (a+d*(b+q*n))

private theorem compose (a d b q c e n : Nat) :
    a+d*(b+q*c+q*e*n) = a+d*b+d*q*(c+e*n) := by
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- The omitted tip in the next induction step can be as large as the
depth just chosen. This puts the next reset inside the decoded interval. -/
theorem recover_on_progression (k L : Nat) : Frequent (Reads k L) := by
  induction k generalizing L with
  | zero =>
    intro a d hd
    refine ⟨0,1,by decide,fun n => ⟨Nat.zero_le _,?_⟩⟩
    intro X hx s hs lo hl hu eq h hh hh'
    omega
  | succ k ih =>
    intro a d hd
    obtain ⟨b,q,r,hq,hr,m⟩ := copied a d L hd
    have pos := (m 0).1
    simp only [Nat.mul_zero, Nat.add_zero] at pos
    obtain ⟨c,e,he,g⟩ := ih r (a+d*b-1) (d*q) (Nat.mul_pos hd hq)
    refine ⟨b+q*c,q*e,Nat.mul_pos hq he,?_⟩
    intro n
    have atn := m (c+e*n)
    rw [compose, show a+d*b+d*q*(c+e*n) = a+d*(b+q*(c+e*n)) by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]]
    apply descend k L r _ hr atn.1 atn.2
    rw [show a+d*(b+q*(c+e*n)) = a+d*b+d*q*(c+e*n) by
      simp only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc],
      show a+d*b+d*q*(c+e*n)-1 = a+d*b-1+d*q*(c+e*n) by omega]
    exact g n

private theorem joint {P Q : Nat → Prop} (hp : Frequent P) (hq : Frequent Q) :
    Frequent (fun t => P t ∧ Q t) := by
  intro a d hd
  obtain ⟨b,q,hq',f⟩ := hp a d hd
  obtain ⟨c,e,he,g⟩ := hq (a+d*b) (d*q) (Nat.mul_pos hd hq')
  refine ⟨b+q*c,q*e,Nat.mul_pos hq' he,?_⟩
  intro n
  rw [compose]
  refine ⟨?_,g n⟩
  simpa only [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using f (c+e*n)

/-- All offsets in a bounded interval can be requested at once.
A common translation handles any finite list of signed offsets. -/
theorem simultaneous_recovery (k L m : Nat) :
    Frequent (fun t => ∀ i : Nat, i ≤ m → Reads k L (t+i)) := by
  induction m with
  | zero =>
    intro a d hd
    obtain ⟨b,q,hq,f⟩ := recover_on_progression k L a d hd
    refine ⟨b,q,hq,?_⟩
    intro n i hi
    rw [show i = 0 by omega]
    exact f n
  | succ m ih =>
    have hp : Frequent (fun t => Reads k L (t+(m+1))) := by
      intro a d hd
      obtain ⟨b,q,hq,f⟩ := recover_on_progression k L (a+(m+1)) d hd
      refine ⟨b,q,hq,?_⟩
      intro n
      rw [Nat.add_right_comm]
      exact f n
    intro a d hd
    obtain ⟨b,q,hq,f⟩ := joint ih hp a d hd
    refine ⟨b,q,hq,?_⟩
    intro n i hi
    by_cases h : i ≤ m
    · exact (f n).1 i h
    · rw [show i = m+1 by omega]
      exact (f n).2

/-- With the current center included, recover both earlier columns. -/
theorem western_recovery {k L t s : Nat} {X : Nat → Int → Bool}
    (ht : Reads k L t) (hx : IsR30 X) (hs : k ≤ s)
    (eq : ∀ j : Int, 0 ≤ j → j ≤ (t:Int)-L → cell t j = X s j)
    (h : Nat) (hpos : 0 < h) (hk : h ≤ k) :
    cell (t-h) 0 = X (s-h) 0 ∧ cell (t-h) (-1) = X (s-h) (-1) :=
  ⟨ht.2 X hx s hs 1 (by decide) (by decide) (fun j hj => eq j (by omega)) h hpos hk,
   ht.2 X hx s hs 0 (by decide) (by decide) eq h hpos hk⟩

end Ruliology.CellularAutomata.Rule30EasternRecovery
