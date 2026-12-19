module

public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# Recover earlier columns from a proper part of the singleton east

Every arithmetic progression of single-seed ages contains a subprogression
on which sites 1 through t-L determine the previous k center readings,
even against arbitrary Rule 30 histories. Both k and L are arbitrary.
One subprogression can serve all offsets up to a prescribed bound. Including
site zero also recovers the earlier western neighbors.

A six-cell word at the left edge erases the unknown inverse state. Copy
it at the same depth from the right edge by diagonal periodicity. Further
refinements put each next copy inside the part already reconstructed.

Trevor Cappallo with OpenAI Codex, December 2026.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EasternRecovery
open Rule30Jen Rule30Diagonals Rule30RightPeriods

/-- No boundary restriction on the competing history. -/
def Evolution (X : Nat → Int → Bool) : Prop :=
  ∀ s i, X (s+1) i = rule (X s (i-1)) (X s i) (X s (i+1))

private theorem seed : Evolution cell := fun _ _ => rfl

/-- The two possible words are 001000 and 011110, in physical order. -/
def Mark (f : Nat → Bool) : Prop :=
  ∃ b, f 0 = false ∧ f 1 = b ∧ f 2 = true ∧ f 3 = b ∧ f 4 = b ∧ f 5 = false

private theorem west (a : Nat) (ha : 4 ≤ a) : Mark (fun j => D (2+j) a) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ha
  induction n with
  | zero => exact ⟨false, by decide⟩
  | succ n ih =>
    let a := 4+n
    specialize ih (by omega)
    have ha : 4 ≤ a := by unfold a; omega
    obtain ⟨b,h2,h3,h4,h5,h6,h7⟩ := ih
    have h1 : D 1 a = true := by
      rw [show a = a - 1 + 1 by omega]
      exact D_one _
    change D 2 a = false at h2
    change D 3 a = b at h3
    change D 4 a = true at h4
    change D 5 a = b at h5
    change D 6 a = b at h6
    change D 7 a = false at h7
    refine ⟨!b, ?_⟩
    change D 2 (a+1) = false ∧ D 3 (a+1) = !b ∧ D 4 (a+1) = true ∧
      D 5 (a+1) = !b ∧ D 6 (a+1) = !b ∧ D 7 (a+1) = false
    rw [D_step 0, D_step 1, D_step 2, D_step 3, D_step 4, D_step 5]
    simp only [Nat.reduceAdd, D_zero, h1,h2,h3,h4,h5,h6,h7]
    cases b <;> decide

private def state (f : Int → Bool) (i : Int) := (f i, f i || f (i+1))
private def scan (c : Bool) (s : Bool × Bool) := (xor c s.2, xor c s.2 || s.1)

private theorem back {X : Nat → Int → Bool} (hx : Evolution X) (s : Nat) (i : Int) :
    state (X s) (i-1) = scan (X (s+1) i) (state (X s) i) := by
  rw [hx]
  simp only [state,scan,rule,Int.sub_add_cancel]
  cases X s (i-1) <;> cases X s i <;> cases X s (i+1) <;> rfl

private theorem erase (b u v : Bool) :
    scan false (scan b (scan true (scan b (scan b (scan false (u, u || v)))))) =
      (true,true) := by cases b <;> cases u <;> cases v <;> rfl

private theorem reset {X : Nat → Int → Bool} (hx : Evolution X) (s : Nat) (i : Int)
    (hm : Mark (fun j => X (s+1) (i+j))) : state (X s) (i-1) = (true,true) := by
  obtain ⟨b,h0,h1,h2,h3,h4,h5⟩ := hm
  change X (s+1) (i+0) = false at h0
  rw [Int.add_zero] at h0
  change X (s+1) (i+1) = b at h1
  change X (s+1) (i+2) = true at h2
  change X (s+1) (i+3) = b at h3
  change X (s+1) (i+4) = b at h4
  change X (s+1) (i+5) = false at h5
  rw [back hx s i]
  have step (j : Int) : state (X s) j = scan (X (s+1) (j+1)) (state (X s) (j+1)) := by
    simpa only [Int.add_sub_cancel] using back hx s (j+1)
  rw [step i, step (i+1), step (i+1+1), step (i+1+1+1), step (i+1+1+1+1)]
  simp only [Int.add_assoc, Int.reduceAdd, h0,h1,h2,h3,h4,h5]
  exact erase b (X s (i+5)) (X s (i+5+1))

/-- Common child cells and a reset imply a common reconstructed interval. -/
theorem recover_step {X Y : Nat → Int → Bool} (hx : Evolution X) (hy : Evolution Y)
    (t s : Nat) (lo i : Int) (hl : lo ≤ i)
    (hm : Mark (fun j => X (t+1) (i+j)))
    (eq : ∀ j, lo ≤ j → j ≤ i+5 → X (t+1) j = Y (s+1) j) :
    ∀ j, lo-1 ≤ j → j ≤ i-1 → X t j = Y s j := by
  have he : state (X t) (i-1) = state (Y s) (i-1) := by
    rw [reset hx t i hm, reset hy s i]
    obtain ⟨b,h0,h1,h2,h3,h4,h5⟩ := hm
    exact ⟨b,(eq _ (by omega) (by omega)).symm.trans h0,
      (eq _ (by omega) (by omega)).symm.trans h1,(eq _ (by omega) (by omega)).symm.trans h2,
      (eq _ (by omega) (by omega)).symm.trans h3,(eq _ (by omega) (by omega)).symm.trans h4,
      (eq _ (by omega) (by omega)).symm.trans h5⟩
  have sweep (n : Nat) (hn : lo + (n:Int) ≤ i) :
      state (X t) (i-1-n) = state (Y s) (i-1-n) := by
    induction n with
    | zero => simpa using he
    | succ n ih =>
      rw [show i - 1 - (↑(n+1):Int) = i - 1 - n - 1 by omega,
        back hx, back hy, eq _ (by omega) (by omega), ih (by omega)]
  intro j hj hj'
  have h := sweep (i-1-j).toNat (by omega)
  rw [show i-1-((i-1-j).toNat:Int) = j by omega] at h
  exact congrArg Prod.fst h



/-- Inside every progression, choose one right depth that works throughout
a subprogression. The whole six-cell word avoids the omitted tip. -/
private theorem copied (a d L : Nat) (hd : 0 < d) :
    ∃ b q r : Nat, 0 < q ∧ L+5 ≤ r ∧ ∀ n : Nat,
      let t := a+d*(b+q*n)
      r+2 ≤ t ∧ Mark (fun j => cell t ((t:Int)-r+j)) := by
  let A := a+d*(L+8)
  let r := 2*A-2
  let q := 2^r
  have hA : L+8 ≤ A := Nat.le_trans (Nat.le_mul_of_pos_left _ hd) (Nat.le_add_left _ _)
  have hr : L+5 ≤ r := by unfold r; omega
  have hq : 0 < q := Nat.pow_pos (by decide)
  refine ⟨L+8+q*(r+2),q,r,hq,hr,?_⟩
  intro n
  let t := a+d*(L+8+q*(r+2)+q*n)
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
  have equal (j : Nat) (hj : j ≤ 5) : cell t ((t:Int)-r+j) = D (2+j) A := by
    calc
      _ = R (r-j) t := by unfold R; congr 1; omega
      _ = R (r-j) A := by
        rw [ht]
        exact ((per_R_periodic (r-j)).pow_mono (show r-j ≤ r by omega)).mul (d*(r+2+n)) A
      _ = _ := by unfold R D r; congr 1; omega
  obtain ⟨b,h⟩ := west A (by omega)
  refine ⟨b,?_⟩
  dsimp only
  rw [equal 0 (by decide),equal 1 (by decide),equal 2 (by decide),
    equal 3 (by decide),equal 4 (by decide),equal 5 (by decide)]
  exact h



/-- A comparison with any other history of sufficient age. Start the
known interval at 1 for center recovery or at 0 for western recovery. -/
def Reads (k L t : Nat) : Prop :=
  k ≤ t ∧ ∀ (X : Nat → Int → Bool), Evolution X → ∀ s : Nat, k ≤ s →
    ∀ lo : Int, 0 ≤ lo → lo ≤ 1 →
    (∀ j : Int, lo ≤ j → j ≤ (t:Int)-L → cell t j = X s j) →
    ∀ h : Nat, 0 < h → h ≤ k → cell (t-h) (lo-1) = X (s-h) (lo-1)

private theorem descend (k L r t : Nat) (hr : L+5 ≤ r) (ht : r+2 ≤ t)
    (hm : Mark (fun j => cell t ((t:Int)-r+j))) (prev : Reads k r (t-1)) :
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
      have same := recover_step seed hx t s lo ((↑(t+1):Int)-r) (by omega) hm
        (fun j hj hj' => eq j hj (by omega))
      cases h with
      | zero => omega
      | succ h =>
        rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
        by_cases hz : h = 0
        · subst h
          exact same _ (by omega) (by omega)
        · exact lower X hx s (by omega) lo hl hu
            (fun j hj hj' => same j (by omega) (by omega)) h (by omega) (by omega)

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
    (ht : Reads k L t) (hx : Evolution X) (hs : k ≤ s)
    (eq : ∀ j : Int, 0 ≤ j → j ≤ (t:Int)-L → cell t j = X s j)
    (h : Nat) (hpos : 0 < h) (hk : h ≤ k) :
    cell (t-h) 0 = X (s-h) 0 ∧ cell (t-h) (-1) = X (s-h) (-1) :=
  ⟨ht.2 X hx s hs 1 (by decide) (by decide) (fun j hj => eq j (by omega)) h hpos hk,
   ht.2 X hx s hs 0 (by decide) (by decide) eq h hpos hk⟩

end Ruliology.CellularAutomata.Rule30EasternRecovery
