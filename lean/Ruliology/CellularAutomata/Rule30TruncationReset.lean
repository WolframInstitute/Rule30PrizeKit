module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30TruncationPeriods

/-!
A one-discrepancy readout for the unsettled suffix of an actual Rule 30
truncation. Trevor Cappallo's sparse period test (`Rule30TruncationPeriods`) uses the
binomial reconstruction of Tigran Nersissian (`Rule30RecordTruncations`). This module uses
the actual diagonal recurrence (`Rule30Diagonals.D_step`).
When the two older diagonals already agree across the chosen jump, a black
bit on the nearer older diagonal resets the last discrepancy. Reading the
reset mask and establishing the hypothesis are separate costs.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30TruncationReset
open Rule30Diagonals (D D_step)
open Rule30TruncationPeriods (A V error test sparse order last_spec)

def U (j i : Nat) : Bool := D j (j+2+i)

def OlderAgree (j l m : Nat) : Prop :=
  ∀ i ≥ m, error (V (j+2)) l i = false ∧ error (U j) l i = false

open Rule30RecordTruncations (shared peak)

/-- For each cutoff the older-pair hypothesis holds from a common offset for
all sufficiently large dyadic jumps. This is a promise on actual diagonals. -/
theorem older_agree_eventually (j : Nat) :
    ∃ m, ∀ l, peak (j+2) ≤ l → OlderAgree j l m := by
  obtain ⟨mv,hv⟩ := shared (j+2) (j+1) (by omega)
  obtain ⟨mu,hu⟩ := shared (j+2) j (by omega)
  refine ⟨mv+mu, fun l le i hi => ?_⟩
  have pow : 2^l = 2^(peak (j+2))*2^(l-peak (j+2)) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le le]
  have vv : D (j+1) (2^l+(j+2+i)) = D (j+1) (j+2+i) := by
    have loop (n : Nat) : D (j+1) ((j+2+i)+n*2^peak (j+2)) = D (j+1) (j+2+i) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show (j+2+i)+(n+1)*2^peak (j+2) =
          ((j+2+i)+n*2^peak (j+2))+2^peak (j+2) by rw [Nat.add_mul,Nat.one_mul]; omega]
        exact (hv _ (by omega)).trans ih
    simpa only [pow,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      loop (2^(l-peak (j+2)))
  have uu : D j (2^l+(j+2+i)) = D j (j+2+i) := by
    have loop (n : Nat) : D j ((j+2+i)+n*2^peak (j+2)) = D j (j+2+i) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show (j+2+i)+(n+1)*2^peak (j+2) =
          ((j+2+i)+n*2^peak (j+2))+2^peak (j+2) by rw [Nat.add_mul,Nat.one_mul]; omega]
        exact (hu _ (by omega)).trans ih
    simpa only [pow,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      loop (2^(l-peak (j+2)))
  change (D (j+1) (j+2+i) ^^ D (j+1) (j+2+(2^l+i))) = false ∧
    (D j (j+2+i) ^^ D j (j+2+(2^l+i))) = false
  rw [show j+2+(2^l+i)=2^l+(j+2+i) by omega, vv,uu]
  simp

theorem terminal_step (j i : Nat) :
    A (j+2) (i+1) = (U j i ^^ (V (j+2) i || A (j+2) i)) := by
  change D (j+2) (j+2+(i+1)) =
    (D j (j+2+i) ^^ (D (j+1) (j+2+i) || D (j+2) (j+2+i)))
  exact D_step j (j+2+i)

private theorem eq_of_xor_false (a b : Bool) (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The newer error is held on white and erased on black. This is an exact
identity on the Kit's two original diagonal reads at the two physical ages. -/
theorem error_reset (j l i : Nat)
    (hv : error (V (j+2)) l i = false)
    (hu : error (U j) l i = false) :
    error (A (j+2)) l (i+1) =
      (!V (j+2) i && error (A (j+2)) l i) := by
  have v := eq_of_xor_false _ _ hv
  have u := eq_of_xor_false _ _ hu
  change V (j+2) i = V (j+2) (2^l+i) at v
  change U j i = U j (2^l+i) at u
  unfold error
  rw [show 2^l+(i+1)=(2^l+i)+1 from rfl, terminal_step,terminal_step,← v,← u]
  cases U j i <;> cases V (j+2) i <;>
    cases A (j+2) i <;> cases A (j+2) (2^l+i) <;> rfl

theorem test_reads_A {j l m i : Nat} (old : OlderAgree j l m) (hi : m ≤ i) :
    test (j+2) l i = error (A (j+2)) l i := by
  unfold test
  suffices ∀ b, sparse (error (A (j+2)) l) (error (V (j+2)) l) i b =
       error (A (j+2)) l i from this _
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [sparse,ih,(old _ (by omega)).1, Bool.xor_false]

theorem zero_stays_zero {j l m : Nat} (old : OlderAgree j l m)
    (zero : error (A (j+2)) l m = false) :
    ∀ d, error (A (j+2)) l (m+d) = false := by
  intro d
  induction d with
  | zero => exact zero
  | succ d ih =>
    obtain ⟨hv,hu⟩ := old (m+d) (by omega)
    rw [show m+(d+1)=(m+d)+1 from rfl,error_reset _ _ _ hv hu,ih]
    simp

/-- Once the older pair agrees, a single newer-diagonal discrepancy suffices
to decide whether the sparse order exceeds m. This does not assume that
checking the older diagonals or forming a discrepancy is free. -/
theorem order_le_one_read {j l m : Nat} (old : OlderAgree j l m) (hm : m < 2^l) :
    order (j+2) l ≤ m ↔ error (A (j+2)) l m = false := by
  rw [order,last_spec]
  constructor
  · intro h
    rw [← test_reads_A old (Nat.le_refl _)]
    exact h m (Nat.le_refl _) hm
  · intro z i hi _
    rw [test_reads_A old hi, show i=m+(i-m) by omega]
    exact zero_stays_zero old z (i-m)

/-- If a discrepancy is present and the first black reset occurs before the
end of the lookup window, that reset index determines the exact sparse order. -/
theorem order_first_reset {j l m d : Nat} (old : OlderAgree j l m)
    (hm : m+d < 2^l) (one : error (A (j+2)) l m = true)
    (white : ∀ i < d, V (j+2) (m+i) = false)
    (black : V (j+2) (m+d) = true) :
    order (j+2) l = m+d+1 := by
  have pulse : ∀ i ≤ d, error (A (j+2)) l (m+i) = true := by
    intro i
    induction i with
    | zero => intro _; exact one
    | succ i ih =>
      intro hi
      obtain ⟨hv,hu⟩ := old (m+i) (by omega)
      rw [show m+(i+1)=(m+i)+1 from rfl,error_reset _ _ _ hv hu,
        ih (by omega),white i (by omega)]
      rfl
  have upper : order (j+2) l ≤ m+d+1 := by
    obtain ⟨hv,hu⟩ := old (m+d) (by omega)
    have z : error (A (j+2)) l (m+d+1) = false := by
      rw [error_reset _ _ _ hv hu,black]; rfl
    have old' : OlderAgree j l (m+d+1) := fun i hi => old i (by omega)
    rw [order,last_spec]
    intro i hi _
    rw [test_reads_A old (by omega), show i=m+d+1+(i-(m+d+1)) by omega]
    exact zero_stays_zero old' z _
  have lower : ¬ order (j+2) l ≤ m+d := by
    intro low
    have z := (order_le_one_read (j := j) (l := l) (m := m+d)
      (fun i hi => old i (by omega)) hm).mp low
    rw [pulse d (Nat.le_refl _)] at z
    contradiction
  omega

end Ruliology.CellularAutomata.Rule30TruncationReset
