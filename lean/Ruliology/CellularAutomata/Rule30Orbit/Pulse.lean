module

public import Ruliology.CellularAutomata.Rule30ConstantWallComplexity

/-!
# Rule 30 orbit comparisons — Pulse

For the 011 clock, assume the head of a western row next to a white wall
emits the gate in triples `[b, b, !b]` after the first sample. Grouping
length-3n factors by their starting phase transfers unbounded additive
factor complexity from the head to the gate.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Orbit.Rule30PulseComplexity

open Rule30ZeroWallDiagonals
open Rule30ConstantWallComplexity (head head_complexity factorCount_shift_le)
open Rule30DrivenLeft (L L_add edge)


def triple (b : Nat → Bool) (t : Nat) : Bool :=
  xor (b (t/3)) (decide (t%3=2))

private theorem factorCover (b : Nat → Bool) (n : Nat) :
    ∃ g : Nat → Nat, ∀ i, ∃ k < factorCount b n,
      ∀ j < n, b (g k + j) = b (i+j) := by
  classical
  let rank := fun c => countBelow (Occurs b n) c
  let present := fun k => ∃ i, rank (blk b i n)=k
  let g := fun k => if p : present k then Classical.choose p else 0
  refine ⟨g, fun i => ?_⟩
  let c := blk b i n
  have occurs : Occurs b n c := ⟨i,rfl⟩
  have small := countBelow_lt_of (blk_lt b i n) occurs
  have witness : present (rank c) := ⟨i,rfl⟩
  refine ⟨rank c, small, (blk_eq_iff b _ _ n).mp ?_⟩
  rw [show g (rank c)=Classical.choose witness by simp [g,witness]]
  have same := Classical.choose_spec witness
  change rank (blk b (Classical.choose witness) n)=rank c at same
  have other : Occurs b n (blk b (Classical.choose witness) n) := ⟨_,rfl⟩
  rcases Nat.lt_trichotomy (blk b (Classical.choose witness) n) c with lt | eq | gt
  · have strict := countBelow_lt_of lt other
    change rank (blk b (Classical.choose witness) n) < rank c at strict
    omega
  · exact eq
  · have strict := countBelow_lt_of gt occurs
    change rank c < rank (blk b (Classical.choose witness) n) at strict
    omega

/-- Every factor of length 3*n-2 of the triple code is specified by
one phase and one length-n factor of its source. -/
theorem triple_factor_upper (b : Nat → Bool) (n : Nat) :
    factorCount (triple b) (3*n-2) ≤ 3*factorCount b n := by
  obtain ⟨g, covers⟩ := factorCover b n
  apply factorCount_le _ _ _ (fun z => 3*g (z/3)+z%3)
  intro i
  obtain ⟨k, hk, same⟩ := covers (i/3)
  refine ⟨3*k+i%3, by omega, ?_⟩
  intro j hj
  have key : (i%3+j)/3<n := by omega
  have offset (q : Nat) : (3*q+i%3+j)/3=q+(i%3+j)/3 := by omega
  have phase (q : Nat) : (3*q+i%3+j)%3=(i%3+j)%3 := by omega
  have orig : i+j=3*(i/3)+i%3+j := by omega
  rw [show (3*k+i%3)/3=k by omega, show (3*k+i%3)%3=i%3 by omega]
  unfold triple
  rw [orig, offset, offset, phase, phase, same _ key]

private theorem shifted_head (h b : Nat → Bool)
    (code : ∀ k, [h (3*k+1), h (3*k+2), h (3*k+3)] = [b k, b k, !b k]) :
    (fun t => h (1+t)) = triple b := by
  funext t
  have matchCode := code (t/3)
  simp only [List.cons.injEq, and_true] at matchCode
  rcases matchCode with ⟨zero, one, two⟩
  unfold triple
  by_cases phaseZero : t%3=0
  · rw [show 1+t=3*(t/3)+1 by omega, zero]
    simp [show t%3≠2 by omega]
  · by_cases phaseOne : t%3=1
    · rw [show 1+t=3*(t/3)+2 by omega, one]
      simp [show t%3≠2 by omega]
    · rw [show 1+t=3*(t/3)+3 by omega, two]
      cases b (t/3) <;> simp [show t%3=2 by omega]

/-- The row has its leftmost black cell at `−(T−2)`. With a white boundary,
site `−1` reads `[b, b, !b]` at times `3k+1, 3k+2, 3k+3` for each
`b = gate (k+1)`. The initial sample `gate 0` is unrestricted. -/
def Cut (T : Nat) (gate : Nat → Bool) : Prop :=
  ∃ s : Int → Bool,
    s (-((T - 2 : Nat) : Int)) = true ∧
    (∀ p < -((T - 2 : Nat) : Int), s p = false) ∧
    ∀ k,
      let trace := fun t => L (fun _ => false) s t (-1)
      let b := gate (k + 1)
      [trace (3 * k + 1), trace (3 * k + 2), trace (3 * k + 3)] = [b, b, !b]

/-- Unbounded additive factor excess after dropping the first sample. -/
theorem gate_shift_excess {T : Nat} (old : 3≤T) {gate : Nat → Bool} (w : Cut T gate) (K : Nat) :
    ∃ N, ∀ n≥N,
      n+K < factorCount (fun k => gate (k+1)) n := by
  obtain ⟨s, black, beyond, words⟩ := w
  let s₁ := L (fun _ => false) s 1
  have growth := edge (c:=fun _ => false) beyond black (by omega) 1
  have headCode : head (fun _ => false) s₁ = triple (fun k => gate (k+1)) := by
    rw [← shifted_head (head (fun _ => false) s) _ words]
    funext t
    unfold head s₁
    rw [L_add _ _ _ _ _ (by omega)]
  obtain ⟨N, excess⟩ := head_complexity growth.1 growth.2 (by omega) (3*K+2)
  refine ⟨N+1, fun n hn => ?_⟩
  have west := excess (3*n-2) (by omega)
  rw [headCode] at west
  have upper := triple_factor_upper (fun k => gate (k+1)) n
  omega

theorem gate_excess {T : Nat} (old : 3≤T) {gate : Nat → Bool} (w : Cut T gate) (K : Nat) :
    ∃ N, ∀ n≥N, n+K < factorCount gate n := by
  obtain ⟨N, h⟩ := gate_shift_excess old w K
  refine ⟨N, fun n hn => Nat.lt_of_lt_of_le (h n hn) ?_⟩
  simpa only [Nat.add_comm 1] using factorCount_shift_le (gate) 1 n

end Ruliology.CellularAutomata.Rule30Orbit.Rule30PulseComplexity
