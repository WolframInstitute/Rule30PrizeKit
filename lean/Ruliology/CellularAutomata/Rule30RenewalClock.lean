module

public import Ruliology.CellularAutomata.Rule30DrivenEdgeRepetition

/-!
A positive finite row with a zero boundary has a parity trace with an
unbounded additive deficit for repeated factors. Suppose a suffix of this
trace is a concatenation of nonempty Boolean words, one for each letter of
a directive sequence. Equal directive factors then give equal parity factors
whose physical length is the sum of their tile lengths.

`weighted_repeat_deficit` bounds this physical length by the later starting
clock, with arbitrarily large additive room as the directive length grows.
`balanced_repeat_deficit` gives the corresponding bound in tile counts when
tile lengths are bounded and the physical span of the first n tiles exceeds
the span of any other n tiles by at most a fixed constant.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RenewalClock
open Ruliology.CellularAutomata.Rule30DrivenLeftComplexity
open Ruliology.CellularAutomata.Rule30DrivenEdgeRepetition

variable {α : Type} (a : Nat → α) (code : α → List Bool)

/-- Physical time of a tile boundary, relative to tile zero. -/
def clock : Nat → Nat
  | 0 => 0
  | n+1 => clock n + (code (a n)).length

/-- Physical trace of n complete tiles beginning at i. -/
def chunk (i : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => code (a i) ++ chunk (i+1) n

private theorem splitSeg (f : Nat → Bool) (s m n : Nat) :
    seg f s (m+n) = seg f s m ++ seg f (s+m) n := by
  induction m generalizing s with
  | zero => simp [seg]
  | succ m ih =>
    simp only [Nat.succ_add, seg, ih (s+1), List.cons_append]
    rfl

/-- Starting at physical time A, the trace reads each tile at its clock boundary. -/
def Fitted (f : Nat → Bool) (A : Nat) : Prop :=
  ∀ i, seg f (A + clock a code i) (code (a i)).length = code (a i)

private theorem readsChunk {f : Nat → Bool} {A : Nat} (fit : Fitted a code f A)
    (i n : Nat) :
    seg f (A + clock a code i) (chunk a code i n).length = chunk a code i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [chunk, List.length_append, splitSeg, fit i]
    rw [show A + clock a code i + (code (a i)).length = A + clock a code (i+1) by
      simp [clock, Nat.add_assoc], ih]

private theorem equalChunk {i j n : Nat}
    (h : ∀ u < n, a (i+u) = a (j+u)) :
    chunk a code i n = chunk a code j n := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    have head := h 0 (by omega)
    simp only [Nat.add_zero] at head
    have tail : ∀ u < n, a (i+1+u) = a (j+1+u) := by
      intro u hu
      simpa only [show i+1+u=i+(u+1) by omega, show j+1+u=j+(u+1) by omega]
        using h (u+1) (by omega)
    simp only [chunk, head, ih tail]

private theorem chunkWidth (pos : ∀ x, 0 < (code x).length) (i n : Nat) :
    n ≤ (chunk a code i n).length := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [chunk, List.length_append]
    have := pos (a i)
    have := ih (i+1)
    omega

private theorem clockIncr (pos : ∀ x, 0 < (code x).length) {i j : Nat}
    (h : i < j) : clock a code i < clock a code j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have := pos (a j)
    simp only [clock]
    by_cases e : i=j
    · subst i; omega
    · have := ih (by omega); omega

/-- A repeated directive block must fit strictly inside its later starting
clock, with arbitrarily large additive room at large block lengths. -/
theorem weighted_repeat_deficit {L k A : Nat} (lo : 2^k ≤ L) (hi : L < 2^(k+1))
    (pos : ∀ x, 0 < (code x).length)
    (fit : Fitted a code (drivenParity L (fun _ => false)) A) (D : Nat) :
    ∃ N, ∀ n ≥ N, ∀ i j, i < j → (∀ u < n, a (i+u) = a (j+u)) →
      (chunk a code i n).length + D ≤ clock a code j := by
  obtain ⟨N, bound⟩ := driven_factor_repetition_deficit lo hi (fun _ => false) A D
  refine ⟨N, fun n hn i j hij agree => ?_⟩
  have w := chunkWidth a code pos i n
  have c := clockIncr a code pos hij
  have same := equalChunk a code agree
  have physical : seg (drivenParity L (fun _ => false)) (A+clock a code i)
      (chunk a code i n).length =
      seg (drivenParity L (fun _ => false)) (A+clock a code j) (chunk a code i n).length := by
    rw [readsChunk a code fit i n, same, readsChunk a code fit j n]
  have := bound (chunk a code i n).length (by omega)
    (A+clock a code i) (A+clock a code j) (by omega) (by omega)
    (fun _ _ => rfl) physical
  omega

private theorem clockBound (maxLen : Nat) (cap : ∀ x, (code x).length ≤ maxLen)
    (n h : Nat) : clock a code (n+h) ≤ clock a code n + h*maxLen := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show n+(h+1)=(n+h)+1 by omega, clock, Nat.succ_mul]
    have := cap (a (n+h))
    omega

/-- For bounded-length codes with bounded discrepancies in physical spans of
equal-size directive blocks, the additive deficit also holds in tile counts. -/
theorem balanced_repeat_deficit {L k A : Nat} (lo : 2^k ≤ L) (hi : L < 2^(k+1))
    (pos : ∀ x, 0 < (code x).length)
    (fit : Fitted a code (drivenParity L (fun _ => false)) A)
    (B M : Nat) (cap : ∀ x, (code x).length ≤ M)
    (balance : ∀ i n, clock a code n ≤ (chunk a code i n).length+B)
    (K : Nat) : ∃ N, ∀ n ≥ N, ∀ i j, i < j →
      (∀ u < n, a (i+u) = a (j+u)) → n+K < j := by
  obtain ⟨N, pay⟩ := weighted_repeat_deficit a code lo hi pos fit (B+K*M+1)
  refine ⟨N, fun n hn i j hij same => ?_⟩
  have := pay n hn i j hij same
  have := balance i n
  have := clockBound a code M cap n K
  apply Classical.byContradiction
  intro bad
  by_cases eq : j=n+K
  · subst j; omega
  · have := clockIncr a code pos (show j<n+K by omega); omega

end Ruliology.CellularAutomata.Rule30RenewalClock
