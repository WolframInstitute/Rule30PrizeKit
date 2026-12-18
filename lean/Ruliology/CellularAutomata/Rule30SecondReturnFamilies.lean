module

public import Ruliology.CellularAutomata.Rule30MultipulseReturns
public import Ruliology.CellularAutomata.Rule30DrivenRightCode

/-!
# Second-return mod-16 vanishing, consecutive first-return misses, and prefix-test criteria

Explains multi-return double-pulse (`0^q 11`) delays: when both boundary bits of `x` vanish,
both boundary bits of `F_1^2 x` vanish iff `x ≡ 4 (mod 16)` (`pump_low_zero_iff`,
`sampled_pump_bound`), classifies arbitrary-length runs of consecutive first-return misses
`exits (q + j) 1 = false` (`misses_from_iff`, `after_exit_run_iff`), and reduces second-return
survival `exits q 2 = false` to two low-prefix white-flight tests (`second_exit_iff_near_wall`,
`second_miss_iff_prefix_tests`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SecondReturnFamilies
open Rule30PeriodicRestartFamilies Rule30MultipulseReturns Rule30DoublePulseReturns
open Rule30DrivenRightCode (Agree)
open Rule30PeriodTwoLadder (L orb orb_succ testBit_L rn)

def east (b : Bool) (a : Nat → Bool) : Nat → Bool
  | 0 => b
  | j+1 => a j

def tick (b : Bool) (a : Nat → Bool) (i : Nat) :=
  a (i+1) ^^ (a i || east b a i)

theorem tick_bits (b : Bool) (x i : Nat) : (L b x).testBit i = tick b x.testBit i := by
  rw [testBit_L]
  cases i <;> rfl

theorem tick_prefix_iff {b n a c} (atWall : a 0 = c 0) :
    Agree n (tick b a) (tick b c) ↔ Agree (n+1) a c := by
  constructor
  · intro after i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      cases i with
      | zero => exact atWall
      | succ j =>
        have h := after j (by omega)
        have mid := ih j (by omega) (by omega)
        have right : east b a j = east b c j := by
          cases j with
          | zero => rfl
          | succ k => exact ih k (by omega) (by omega)
        unfold tick at h
        rw [mid,right] at h
        exact Bool.xor_left_inj.mp h
  · intro before i hi
    unfold tick
    rw [before (i+1) (by omega),before i (by omega)]
    cases i with
    | zero => rfl
    | succ j => simp only [east,before j (by omega)]

def ternary (i : Nat) : Bool := decide (i % 3 = 2)

theorem ternary_black : tick true ternary = fun _ => true := by
  funext i
  cases i with
  | zero => decide
  | succ i =>
    rcases (by omega : i%3=0 ∨ i%3=1 ∨ i%3=2) with h | h | h
    all_goals simp [tick,east,ternary,show (i+1)%3 = (i%3+1)%3 by omega,
      show (i+1+1)%3 = (i%3+2)%3 by omega,h]

theorem ones_black : tick true (fun _ => true) = fun _ => false := by
  funext i
  cases i <;> rfl

theorem pump_prefix_iff {x : Nat} (h0 : x.testBit 0 = false) (h1 : x.testBit 1 = false)
    (n : Nat) :
    Agree n (L true (L true x)).testBit (fun _ => false) ↔ Agree (n+2) x.testBit ternary := by
  have wall : (L true x).testBit 0 = true := by rw [tick_bits]; simp [tick,east,h1]
  calc
    _ ↔ Agree n (tick true (L true x).testBit) (tick true (fun _ => true)) := by
      simp only [ones_black,Agree,tick_bits]
    _ ↔ Agree (n+1) (L true x).testBit (fun _ => true) := tick_prefix_iff wall
    _ ↔ Agree (n+1) (tick true x.testBit) (tick true ternary) := by
      simp only [ternary_black,Agree,tick_bits]
    _ ↔ _ := tick_prefix_iff (c:=ternary) h0

theorem pump_low_zero_iff {x : Nat} (h0 : x.testBit 0 = false) (h1 : x.testBit 1 = false) :
    ((L true (L true x)).testBit 0 || (L true (L true x)).testBit 1) = false ↔
      x.testBit 2 = true ∧ x.testBit 3 = false := by
  obtain ⟨a,b⟩ := double_black_low_bits h0 h1
  rw [a,b]
  cases x.testBit 2 <;> cases x.testBit 3 <;> decide

theorem pump_front {x k : Nat} (h0 : x.testBit 0 = false) (h1 : x.testBit 1 = false)
    (pre : Agree (k+2) x.testBit ternary) (flip : x.testBit (k+2) ≠ ternary (k+2)) :
    Front false (L true (L true x)) k := by
  have eq := (pump_prefix_iff h0 h1 k).2 pre
  refine ⟨?_,fun i hi => eq i hi⟩
  intro same
  have extend : Agree (k+1) (L true (L true x)).testBit (fun _ => false) := by
    intro i hi
    by_cases e : i=k
    · subst i; exact same
    · exact eq i (by omega)
  exact flip ((pump_prefix_iff h0 h1 (k+1)).1 extend (k+2) (by omega))

theorem pumped_white_flight {x k : Nat} (h0 : x.testBit 0 = false) (h1 : x.testBit 1 = false)
    (pre : Agree (k+2) x.testBit ternary) (flip : x.testBit (k+2) ≠ ternary (k+2))
    (t : Nat) (ht : t ≤ k) :
    Front false (returnRow t x) (k-t) := front_at (pump_front h0 h1 pre flip) t ht

theorem sampled_pump_bound {q : Nat} (miss : exits q 1 = false) :
    nu (L true (L true (sample q 1))) + 2 ≤ q+1 := by
  let z := sample q 1
  let y := L true (L true z)
  obtain ⟨h0,h1⟩ := Bool.or_eq_false_iff.mp miss
  have pre := (pump_prefix_iff h0 h1 (nu y)).1 (by
    intro i hi
    exact (nu_front (pump_nonzero z)).2 i hi)
  have pair := top_two_first q
  change nu y + 2 ≤ q+1
  apply Nat.le_of_not_gt
  intro gt
  have a := pre q (by omega)
  have b := pre (q+1) (by omega)
  rw [pair.1] at a
  rw [pair.2] at b
  unfold ternary at a b
  have a' := of_decide_eq_true a.symm
  have b' := of_decide_eq_true b.symm
  omega

theorem row_next (q : Nat) : sample (q+1) 1 = L false (sample q 1) := by
  rw [first_return,first_return,orb_succ]

theorem white_zero_preimage (x n : Nat) :
    Agree n (L false x).testBit (fun _ => false) ↔
      Agree (n+1) x.testBit (fun _ => x.testBit 0) := by
  have steady : tick false (fun _ => x.testBit 0) = fun _ => false := by
    funext i
    cases i <;> cases x.testBit 0 <;> rfl
  have iff := tick_prefix_iff (b:=false) (n:=n) (a:=x.testBit) (c:=fun _ => x.testBit 0) rfl
  simpa only [steady,Agree,tick_bits] using iff

theorem misses_from_iff (q r : Nat) :
    (∀ j, j ≤ r → exits (q+j) 1 = false) ↔
      Agree (r+2) (sample q 1).testBit (fun _ => false) := by
  induction r generalizing q with
  | zero =>
    simp only [Nat.le_zero,Nat.add_zero,forall_eq,exits,Bool.or_eq_false_iff]
    constructor
    · intro h i hi
      obtain rfl | rfl : i=0 ∨ i=1 := by omega
      · exact h.1
      · exact h.2
    · intro h
      exact ⟨h 0 (by decide), h 1 (by decide)⟩
  | succ r ih =>
    have tail : (∀ j, j ≤ r+1 → exits (q+j) 1 = false) ↔
        exits q 1 = false ∧ ∀ j, j ≤ r → exits (q+1+j) 1 = false := by
      constructor
      · intro h
        exact ⟨h 0 (by omega),fun j hj => by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using h (j+1) (by omega)⟩
      · rintro ⟨h,t⟩ (_|j) hj
        · exact h
        · exact (by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using t j (by omega))
    rw [tail,ih (q+1),row_next,white_zero_preimage]
    constructor
    · rintro ⟨h,pre⟩
      have z := (Bool.or_eq_false_iff.mp h).1
      intro i hi
      exact (pre i (by omega)).trans z
    · intro h
      have z := h 0 (by omega)
      exact ⟨Bool.or_eq_false_iff.mpr ⟨z,h 1 (by omega)⟩,fun i hi => (h i (by omega)).trans z.symm⟩

theorem after_exit_run_iff {q : Nat} (hit : exits q 1 = true) (r : Nat) :
    (∀ j, j ≤ r → exits (q+1+j) 1 = false) ↔
      Agree (r+3) (sample q 1).testBit (fun _ => true) := by
  rw [misses_from_iff,row_next,white_zero_preimage]
  constructor
  · intro h
    have on : (sample q 1).testBit 0 = true := by
      have b := h 1 (by omega)
      change (_ || _) = true at hit
      cases e : (sample q 1).testBit 0 <;> simp_all
    simpa only [on] using h
  · intro h i hi
    exact (h i hi).trans (h 0 (by omega)).symm

theorem second_exit_iff_near_wall (q : Nat) :
    exits (q+1) 2 = false ↔
      Agree 3 (returnRow q (sample (q+1) 1)).testBit
        (fun _ => (returnRow q (sample (q+1) 1)).testBit 0) := by
  let y := returnRow q (sample (q+1) 1)
  change ((L false y).testBit 0 || (L false y).testBit 1) = false ↔ _
  rw [← white_zero_preimage y 2, Bool.or_eq_false_iff]
  constructor
  · intro h i hi
    obtain rfl | rfl : i=0 ∨ i=1 := by omega
    · exact h.1
    · exact h.2
  · intro h
    exact ⟨h 0 (by decide),h 1 (by decide)⟩

theorem white_agree {x v n : Nat} (pre : Agree (n+1) x.testBit v.testBit) :
    Agree n (L false x).testBit (L false v).testBit := by
  intro i hi
  rw [tick_bits,tick_bits]
  unfold tick
  rw [pre (i+1) (by omega),pre i (by omega)]
  cases i with
  | zero => rfl
  | succ j => simp only [east,pre j (by omega)]

def white (x t : Nat) := orb (fun _ => false) x t

theorem white_first (x t : Nat) : white x (t+1) = white (L false x) t := by
  rw [white,Nat.add_comm t 1,advance (fun _ => false) (fun _ => false) x 1 t (fun _ _ => rfl)]
  rfl

theorem white_pivot (t i x v : Nat) (pre : Agree (i+t) x.testBit v.testBit) :
    ((white x t).testBit i ^^ (white v t).testBit i) =
      (x.testBit (i+t) ^^ v.testBit (i+t)) := by
  induction t generalizing x v i with
  | zero => rfl
  | succ t ih =>
    rw [white_first,white_first,ih i (L false x) (L false v) (white_agree pre)]
    rw [tick_bits,tick_bits]
    unfold tick
    rw [pre (i+t) (by omega)]
    have e : east false x.testBit (i+t) = east false v.testBit (i+t) := by
      cases h : i+t with
      | zero => rfl
      | succ j => exact pre j (by omega)
    rw [e]
    change ((_ ^^ _) ^^ (_ ^^ _)) = (_ ^^ _)
    cases x.testBit (i+t+1) <;> cases v.testBit (i+t+1) <;>
      cases (v.testBit (i+t) || east false v.testBit (i+t)) <;> rfl

theorem white_read (t i x : Nat) :
    (white x t).testBit i =
      (x.testBit (i+t) ^^ (white (x % 2^(i+t)) t).testBit i) := by
  let k := i+t
  have h := white_pivot t i x (x%2^k) (by
    intro j hj
    rw [Nat.testBit_mod_two_pow]
    simp [k, hj])
  have off : (x%2^k).testBit k = false := Nat.testBit_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos _))
  change ((_ ^^ _) = (x.testBit k ^^ (x%2^k).testBit k)) at h
  rw [off,Bool.xor_false] at h
  change (white x t).testBit i = (x.testBit k ^^ (white (x%2^k) t).testBit i)
  rw [← h]; cases (white x t).testBit i <;> cases (white (x%2^k) t).testBit i <;> rfl

theorem second_miss_iff_prefix_tests (q : Nat) :
    let y := L true (L true (sample q 1))
    exits q 2 = false ↔
      y.testBit q = (white (y % 2^q) q).testBit 0 ∧
      y.testBit (q+1) = (white (y % 2^(q+1)) q).testBit 1 := by
  intro y
  change ((white y q).testBit 0 || (white y q).testBit 1) = false ↔ _
  rw [Bool.or_eq_false_iff,white_read q 0 y,white_read q 1 y,Nat.zero_add,Nat.add_comm 1 q]
  cases y.testBit q <;> cases (white (y%2^q) q).testBit 0 <;>
    cases y.testBit (q+1) <;> cases (white (y%2^(q+1)) q).testBit 1 <;> decide


end Ruliology.CellularAutomata.Rule30SecondReturnFamilies
