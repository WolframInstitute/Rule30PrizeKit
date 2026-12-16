module

public import Ruliology.CellularAutomata.Rule30RecordTruncations
public import Ruliology.CellularAutomata.Rule30SettledBarrierEffective

/-!
# Effective periods and onset for left-record truncations

Make the period-growth picture of *Diagonal Periods and Newton Supports
of Rules 30, 86 and 135* (https://arxiv.org/abs/2609.25077) quantitative
for the center-reconstructing truncations. The transfer uses the existing
`Rule30RecordTruncations.Slices` identities twice at the same dyadic
shift, and `Rule30FrontLaw.frontBound_le_periodSum` controls the onset.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RecordTruncationDyadicOnset
open Rule30Diagonals Rule30RecordTruncations
open Rule30RecordTruncations.Slices

/-- If D m is white from m+H and D (m+1) is H-periodic from m+1+H,
with H=2^k, the center-reconstructing truncation G(m+1) is 3H-periodic
from m+1+H, without a second period-recovery multiplier. -/
theorem period_from_dyadic_settlement (m k : Nat)
    (white : ∀ t ≥ m+2^k, D m t = false)
    (rep : ∀ t ≥ m+1+2^k, D (m+1) (t+2^k) = D (m+1) t) :
    ∀ t ≥ m+1+2^k, G (m+1) (t+3*2^k) = G (m+1) t := by
  let H := 2^k
  let F := dropN (G (m+1)) (m+1)
  let u := dropN (b (m+1)) H
  have ext : M F H = B u := by
    refine extract m k ?_
    intro i
    unfold b
    change D m (m+(i+H)) = false
    exact white _ (by omega)
  have repeatu : dropN u H = u := by
    funext i
    unfold u dropN b
    rw [show m+1+(i+H+H)=m+1+(i+H)+H by omega]
    exact rep _ (by omega)
  have fix : M (M F H) H = M F H := by
    rw [ext]
    have hjump : M (B u) H = B (dropN u H) := jump u k
    rw [hjump,repeatu]
  rw [doubled] at fix
  intro t ht
  let i := t-(m+1+H)
  have hi : t = i+H+(m+1) := by dsimp [i]; omega
  have e := congrFun fix i
  unfold M at e
  have c0 : i+H*2 = i+H+H := by omega
  have c1 : i+H*2+H*2 = (i+H)+3*H := by omega
  rw [c1,c0] at e
  have fperiod : F ((i+H)+3*H) = F (i+H) := by
    exact (show ∀ a b c : Bool, (a ^^ b) = (c ^^ a) → b=c by decide) _ _ _ e
  unfold F dropN at fperiod
  rwa [show i+H+3*H+(m+1)=t+3*H by omega, ← hi] at fperiod

/-- The left settle time up to depth m+1 is bounded by the previous period record,
not by 2^(m+1): the front bound charges only earlier depths. -/
theorem frontBound_from_record_prefix (m j : Nat) (hj : j ≤ m+1) :
    Rule30FrontLaw.frontBound j ≤ 1 + j * Q m := by
  let f := fun i : Nat => if i ≤ m then Q m else 2^i
  have pos (i : Nat) : 0 < f i := by
    unfold f
    split
    · exact Nat.two_pow_pos _
    · exact Nat.two_pow_pos _
  have per (i : Nat) : Tail (D i) (f i) := by
    unfold f
    split
    · rename_i h
      exact shared m i h
    · exact D_periodic i
  have a := Rule30FrontLaw.frontBound_le_periodSum pos per j
  have b (k : Nat) (hk : k ≤ m+1) : Rule30FrontLaw.periodSum f k = 1 + k*Q m := by
    induction k with
    | zero => simp [Rule30FrontLaw.periodSum]
    | succ k ih =>
      rw [Rule30FrontLaw.periodSum,ih (by omega),show f k = Q m by simp [f,show k ≤ m by omega],Nat.succ_mul]
      omega
  rwa [b j hj] at a

/-- At every left-diagonal period record, a period of its center-reconstructing
truncation is at most 6(m+1)Q(m), with onset no later than m+1+2(m+1)Q(m).
The explicit period is 3*2^(peak(m)+1+floor(log₂(m+1))). -/
theorem effective_record_truncation (m : Nat) (h : Q m < Q (m+1)) :
    let k := peak m + 1 + Nat.log2 (m+1)
    let H := 2^k
    (H ≤ 2*(m+1)*Q m) ∧
    ∀ t ≥ m+1+H, G (m+1) (t+3*H) = G (m+1) t := by
  let N := Nat.log2 (m+1)
  let k := peak m + 1 + N
  let H := 2^k
  change H ≤ 2*(m+1)*Q m ∧ _
  have eH : H = (2^N * 2)*Q m := by
    dsimp [H,k,Q]
    rw [Nat.pow_add,Nat.pow_succ]
    ac_rfl
  have hlo : 2^N ≤ m+1 := Nat.log2_self_le (by omega)
  have hhi : m+1 < 2^N * 2 := by
    simpa [N,Nat.pow_succ] using (Nat.lt_log2_self (n := m+1))
  have qpos : 0 < Q m := Nat.two_pow_pos _
  have hlow : 1 + (m+1)*Q m ≤ H := by
    rw [eH]
    have hh := Nat.mul_lt_mul_of_pos_right hhi qpos
    omega
  refine ⟨?_,period_from_dyadic_settlement m k ?_ ?_⟩
  · rw [eH, Nat.mul_comm (2^N) 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)
  · intro t ht
    apply Rule30SettledBarrierEffective.white_from_frontBound (reset m h)
    have hfr := frontBound_from_record_prefix m m (by omega)
    have hmul := Nat.mul_le_mul_right (Q m) (show m ≤ m+1 by omega)
    omega
  · obtain ⟨T, hp⟩ := (newLeast m h).2.1
    rw [record m h] at hp
    have d : Q m * 2 ∣ H := by
      refine ⟨2^N,?_⟩
      rw [eH]
      ac_rfl
    obtain ⟨T', hP⟩ := Rule30LeftUnbounded.EvPer.of_dvd ⟨T,hp⟩ d
    intro t ht
    apply Rule30FrontLaw.D_period_from_frontBound hP
    have hfr := frontBound_from_record_prefix m (m+1) (by omega)
    omega

end Ruliology.CellularAutomata.Rule30RecordTruncationDyadicOnset
