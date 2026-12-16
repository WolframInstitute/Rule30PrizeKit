module
public import Ruliology.CellularAutomata.Rule30Prize

/-!
For Trevor Cappallo's sparse order test (WolframInstitute/Rule30PrizeKit#693),
building on Tigran Nersissian's Rule 30 binomial reconstruction (#676), the
suffix bit-query lower bound is exact in worst case in the independent-bit model.
The lower bound allows deterministic adaptive queries, and concerns only the
decision that the suffix is nonzero. No bound on computing actual diagonals is claimed.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SparseOrderQueries

abbrev Stream := Nat → Bool

/-! ## Exact relevant coordinates in Cappallo's sparse order test (PR #693) -/
def sparse (a c : Stream) (i : Nat) : Nat → Bool
  | 0 => a i
  | b+1 => sparse a c i b ^^ c (i+(2^b-1))

/-- The suffix of the test depends only on the same suffix of the input streams. -/
theorem sparse_suffix (a c a' c' : Stream) (Q : Nat)
    (ha : ∀ i ≥ Q, a i = a' i) (hc : ∀ i ≥ Q, c i = c' i)
    (i b : Nat) (hi : Q ≤ i) :
    sparse a c i b = sparse a' c' i b := by
  induction b with
  | zero => exact ha i hi
  | succ b ih =>
    rw [sparse, sparse, ih, hc _ (by omega)]

def zero : Stream := fun _ => false
def spike (j : Nat) : Stream := fun i => decide (i = j)

theorem zero_sparse (i b : Nat) : sparse zero zero i b = false := by
  induction b with
  | zero => rfl
  | succ b ih => rw [sparse, ih]; rfl

/-- At the index of a spike in the first stream, the test detects it. -/
theorem spike_left (j b : Nat) : sparse (spike j) zero j b = true := by
  induction b with
  | zero => simp [sparse, spike]
  | succ b ih => rw [sparse, ih]; rfl

/-- At the index of a spike in the second stream, only its zero-offset term enters. -/
theorem spike_right (j b : Nat) : sparse zero (spike j) j (b+1) = true := by
  induction b with
  | zero => simp [sparse, spike, zero]
  | succ b ih =>
    rw [sparse, ih]
    have hp : 1 < 2^(b+1) := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos b
      omega
    simp [spike, show 2^(b+1)-1 ≠ 0 by omega]

/-- Every single coordinate in either suffix is essential even on the all-zero
input: changing it alone flips a test at a relevant index. This is the
adversary lemma behind the deterministic 2*(L-Q) bit-query lower bound. -/
theorem relevant_coordinate (Q j L ell : Nat) (hq : Q ≤ j) (hl : j < L) :
    (∃ i, Q ≤ i ∧ i < L ∧ sparse zero zero i (ell+1) ≠
      sparse (spike j) zero i (ell+1)) ∧
    (∃ i, Q ≤ i ∧ i < L ∧ sparse zero zero i (ell+1) ≠
      sparse zero (spike j) i (ell+1)) := by
  constructor
  · exact ⟨j,hq,hl,by rw [zero_sparse,spike_left]; decide⟩
  · exact ⟨j,hq,hl,by rw [zero_sparse,spike_right]; decide⟩


/-! ## Exact worst-case cost for deterministic adaptive queries -/
inductive QueryTree where
  | answer (bit : Bool)
  | ask (coordinate : Nat) (no yes : QueryTree)

def QueryTree.run : QueryTree → Stream → Bool
  | .answer b, _ => b
  | .ask j no yes, x => if x j then yes.run x else no.run x

def QueryTree.zeroPath : QueryTree → List Nat
  | .answer _ => []
  | .ask j no _ => j :: no.zeroPath

theorem QueryTree.agreeOnZeroPath (tree : QueryTree) (x : Stream)
    (h : ∀ i ∈ tree.zeroPath, x i = false) : tree.run x = tree.run zero := by
  induction tree with
  | answer b => rfl
  | ask j no yes ihNo _ =>
    have hj : x j = false := h j (by simp [zeroPath])
    have hn : ∀ i ∈ no.zeroPath, x i = false := fun i hi =>
      h i (by simp [zeroPath, hi])
    simpa [run, hj, zero] using ihNo hn

def suffixNonzero (Q L ell : Nat) (x : Stream) : Prop :=
  ∃ i, Q ≤ i ∧ i < L ∧
    sparse (fun k => x (2*k)) (fun k => x (2*k+1)) i (ell+1) = true

/-- With both tails known zero, reading the two finite suffixes suffices. -/
theorem finite_suffix_suffices (Q L ell : Nat) (x y : Stream)
    (hx : ∀ j ≥ 2*L, x j = false) (hy : ∀ j ≥ 2*L, y j = false)
    (h : ∀ j, 2*Q ≤ j → j < 2*L → x j = y j) :
    suffixNonzero Q L ell x ↔ suffixNonzero Q L ell y := by
  have he (j : Nat) (hj : 2*Q ≤ j) : x j = y j := by
    by_cases hlt : j < 2*L
    · exact h j hj hlt
    · rw [hx j (by omega), hy j (by omega)]
  have hs (i : Nat) (hi : Q ≤ i) :
      sparse (fun k => x (2*k)) (fun k => x (2*k+1)) i (ell+1) =
      sparse (fun k => y (2*k)) (fun k => y (2*k+1)) i (ell+1) :=
    sparse_suffix _ _ _ _ Q (fun k hk => he _ (by omega))
      (fun k hk => he _ (by omega)) i _ hi
  constructor
  · rintro ⟨i, hi, hL, hv⟩
    exact ⟨i, hi, hL, (hs i hi) ▸ hv⟩
  · rintro ⟨i, hi, hL, hv⟩
    exact ⟨i, hi, hL, (hs i hi).symm ▸ hv⟩

theorem zero_not_suffix (Q L ell : Nat) : ¬ suffixNonzero Q L ell zero := by
  rintro ⟨i, _, _, h⟩
  change sparse zero zero i (ell+1) = true at h
  simp [zero_sparse] at h

theorem spike_suffix (Q L ell j : Nat) (lo : 2*Q ≤ j) (hi : j < 2*L) :
    suffixNonzero Q L ell (spike j) := by
  let k := j / 2
  have hk : Q ≤ k ∧ k < L := by dsimp [k]; omega
  have parity : j = 2*k ∨ j = 2*k+1 := by dsimp [k]; omega
  refine ⟨k, hk.1, hk.2, ?_⟩
  rcases parity with he | ho
  · have ea : (fun i => spike j (2*i)) = spike k := by
      funext i
      have hh : (2*i = j) ↔ i = k := by omega
      simp [spike, hh]
    have ec : (fun i => spike j (2*i+1)) = zero := by
      funext i
      have hh : 2*i+1 ≠ j := by omega
      simp [spike, zero, hh]
    rw [ea, ec, spike_left]
  · have ea : (fun i => spike j (2*i)) = zero := by
      funext i
      have hh : 2*i ≠ j := by omega
      simp [spike, zero, hh]
    have ec : (fun i => spike j (2*i+1)) = spike k := by
      funext i
      have hh : (2*i+1 = j) ↔ i = k := by omega
      simp [spike, hh]
    rw [ea, ec, spike_right]

/-- Every correct deterministic query tree reads all suffix coordinates on its
all-zero input. The inputs here are independently supplied discrepancies. -/
theorem adaptive_query_lower (Q L ell : Nat) (tree : QueryTree)
    (correct : ∀ x, (∀ j ≥ 2*L, x j = false) →
      (tree.run x = true ↔ suffixNonzero Q L ell x)) :
    2*(L-Q) ≤ tree.zeroPath.length := by
  let required := List.range' (2*Q) (2*(L-Q))
  have distinct : required.Nodup := List.nodup_range' 1
  have queried : required ⊆ tree.zeroPath := by
    intro j hj
    have memb : j ∈ List.range' (2*Q) (2*(L-Q)) := hj
    obtain ⟨i, il, ij⟩ := List.mem_range'.mp memb
    have hq : 2*Q ≤ j := by omega
    have hl : j < 2*L := by omega
    apply Classical.byContradiction
    intro absent
    have eq := tree.agreeOnZeroPath (spike j) (by
      intro k hk
      have kn : k ≠ j := by intro e; exact absent (e ▸ hk)
      simp [spike, kn])
    have tail : ∀ k ≥ 2*L, spike j k = false := by
      intro k hk
      simp [spike, show k ≠ j by omega]
    have on := (correct (spike j) tail).mpr (spike_suffix Q L ell j hq hl)
    have off := zero_not_suffix Q L ell
    exact off ((correct zero (by intros; rfl)).mp (eq ▸ on))
  simpa [required] using distinct.length_le_of_subset queried


end Ruliology.CellularAutomata.Rule30SparseOrderQueries
