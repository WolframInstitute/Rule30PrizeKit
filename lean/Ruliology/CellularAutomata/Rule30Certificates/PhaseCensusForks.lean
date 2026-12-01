module

public import Ruliology.CellularAutomata.Rule30TerminalHearing

/-! Finite candidate-specific and critical-margin refinements of the terminal census. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PhaseCensus

open Rule30TerminalCensus Rule30TerminalHearing Rule30HorizontalDiversity

/-- A single list of spatial forks, observed after T, at ages separated by
a multiple of the candidate period P. The same list can serve at all depths. -/
structure PhaseForks (s N T P : Nat) where
  pairs : List (Nat × Nat)
  disjoint : (endpoints pairs).Nodup
  within : ∀ t ∈ endpoints pairs, t + s ≤ N
  split : ∀ e ∈ pairs, Fork s e.1 e.2
  phase : ∀ e ∈ pairs, T ≤ e.1 ∧ ∃ k, e.2 = e.1 + P*k

private theorem period_steps {T P : Nat}
    (per : ∀ t, T ≤ t → bit (t+P) 0 = bit t 0) {t : Nat} (ht : T≤t) (k : Nat) :
    bit (t+P*k) 0 = bit t 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,per _ (by omega),ih]

def toCensus {s N T P : Nat} (f : PhaseForks s N T P)
    (per : ∀ t, T ≤ t → bit (t+P) 0 = bit t 0) : Census s N where
  pairs := fun _ => f.pairs
  disjoint := fun _ _ => f.disjoint
  within := by
    intro r hr t ht
    have := f.within t ht
    omega
  split := fun _ _ => f.split
  future := by
    intro r hr e he i _ _
    obtain ⟨ht,k,eq⟩ := f.phase e he
    rw [eq,show e.1+P*k+i=e.1+i+P*k by omega]
    exact (period_steps per (by omega) k).symm

private theorem count_constant (ps : List (Nat × Nat)) (s : Nat) :
    pairSum (fun _ => ps) s = s * ps.length := by
  induction s with
  | zero => simp [pairSum]
  | succ s ih => simp [pairSum,ih,Nat.succ_mul]

/-- A spatial list tests a specified onset and period with no future
centre observations and no separate lists at the transport depths. -/
theorem phase_fork_budget {s N T P : Nat} (hp : 0<P) (f : PhaseForks s N T P)
    (per : ∀ t, T≤t → Rule30Jen.cell (t+P) 0=Rule30Jen.cell t 0) :
    4^(s*f.pairs.length) ≤ (T+P*(9*39^s/32^s))^N := by
  have e : ∀ t, T≤t → bit (t+P) 0=bit t 0 := per
  have b := vocabulary_budget (toCensus f e)
  change 4^(pairSum (fun _ => f.pairs) s) ≤ _ at b
  rw [count_constant] at b
  exact Nat.le_trans b (Nat.pow_le_pow_left (five_cell_count hp per s) N)

/-- For each candidate, even one suitable finite data set suffices. -/
theorem problem1_of_phase_forks
    (evidence : ∀ T P : Nat, 0<P → ∃ s N, ∃ f : PhaseForks s N T P,
      (T+P*(9*39^s/32^s))^N < 4^(s*f.pairs.length)) : Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨s,N,f,large⟩ := evidence T P hp
  exact (Nat.not_lt_of_ge (phase_fork_budget hp f per)) large

/-- Replace a fixed density gap by unbounded multiplicative excess over the
hearing cap. Equivalently, an unbounded additive log-margin per age suffices. -/
theorem problem1_of_critical_census {K p q : Nat} (hpq : q ≤ p)
    (cap : HorizontalCap K p q)
    (excess : ∀ A : Nat, ∃ s N, ∃ c : Census s N,
      (A*p^s)^N < 4^(pairSum c.pairs s) * (q^s)^N) : Rule30Prize.Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨s,N,c,large⟩ := excess (T+P*K)
  have bound : H s*q^s ≤ (T+P*K)*p^s := calc
    _ ≤ (T+P*(K*p^s/q^s))*q^s := Nat.mul_le_mul_right _ (cap hp per s)
    _ = T*q^s + P*((K*p^s/q^s)*q^s) := by rw [Nat.add_mul,Nat.mul_assoc]
    _ ≤ T*p^s + P*(K*p^s) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq s))
      (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
    _ = _ := by rw [Nat.add_mul,Nat.mul_assoc]
  have b := Nat.mul_le_mul_right ((q^s)^N) (vocabulary_budget c)
  rw [← Nat.mul_pow] at b
  exact (Nat.not_lt_of_ge (Nat.le_trans b (Nat.pow_le_pow_left bound N))) large

/-- The triangular bit identity that carries the entropy argument. The old
western bit is recovered from the two nearer bits and the new western bit. -/
theorem recover_west_bit (t j : Nat) (hj : 0<j) :
    bit t (j+1) = xor (bit (t+1) j) (bit t j || bit t (j-1)) := by
  have localRule : bit (t+1) j = Rule30Jen.rule (bit t (j+1)) (bit t j) (bit t (j-1)) := by
    unfold bit; rw [Rule30Jen.cell]; congr 2 <;> omega
  rw [localRule]
  cases bit t (j+1) <;> cases bit t j <;> cases bit t (j-1) <;> rfl

end Ruliology.CellularAutomata.Rule30PhaseCensus
