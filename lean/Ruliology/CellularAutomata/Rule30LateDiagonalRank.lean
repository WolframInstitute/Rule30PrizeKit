module

public import Ruliology.CellularAutomata.Rule30RightPeriods

/-!
# Late dyadic difference observations of the right edge

Select the first diagonal at each new dyadic period. Its half-period
complements its value at every age, by
`Rule30RightPeriods.leastExp_antiperiod`. The same shift fixes every
selected diagonal with lower period. Differences from a common late age
therefore give a triangular observation system without reading entry cells.
The age may be taken past every selected diagonal's entry by any margin.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30LateDiagonalRank
open Rule30Diagonals Rule30RightPeriods

private theorem jump_below (e J : Nat) (h : e < leastExp J) :
    ∃ j < J, leastExp j = e ∧ leastExp (j+1) = leastExp j + 1 := by
  induction J with
  | zero => rw [leastExp_zero] at h; omega
  | succ J ih =>
    by_cases small : e < leastExp J
    · obtain ⟨j,hj,h0,h1⟩ := ih small
      exact ⟨j,by omega,h0,h1⟩
    · rcases leastExp_succ_cases J with same | jump
      · omega
      · exact ⟨J,by omega,by omega,jump⟩

/-- Every dyadic exponent has a jump at a depth below twice its old period. -/
theorem jump_exists (e : Nat) :
    ∃ j < 2 * 2^e, leastExp j = e ∧ leastExp (j+1) = leastExp j + 1 := by
  let J := 2 * 2^e
  have p := Nat.two_pow_pos e
  have h := period_gt (j:=J) (P:=2 ^ leastExp J)
    (by dsimp [J]; omega) (Nat.two_pow_pos _) (leastExp_spec J).1
  have q : (J+1)/2=2^e := by dsimp [J]; omega
  rw [q] at h
  have big : e < leastExp J := by
    by_cases z : e < leastExp J
    · exact z
    · have hp := Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
        (show leastExp J ≤ e by omega)
      omega
  exact jump_below e J big

/-- Predecessor of a diagonal whose least dyadic exponent jumps from e to e+1. -/
noncomputable def jumpBase (e : Nat) : Nat := Classical.choose (jump_exists e)

/-- Bound, old exponent and new exponent of the selected right edge jump. -/
theorem jumpBase_spec (e : Nat) :
    jumpBase e < 2*2^e ∧ leastExp (jumpBase e) = e ∧
      leastExp (jumpBase e+1) = e+1 := by
  obtain ⟨h,a,b⟩ := Classical.choose_spec (jump_exists e)
  exact ⟨h,a,b.trans (congrArg (·+1) a)⟩

/-- The selected right diagonal with full period 2^(e+1). -/
noncomputable def ray (e : Nat) : Nat := jumpBase e + 1

/-- Difference of one selected diagonal between age t and t+2^row. -/
noncomputable def matrix (t row col : Nat) : Bool :=
  R (ray col) (t+2^row) ^^ R (ray col) t

/-- At every age, the row-e difference detects the new half-period. -/
theorem matrix_diag (t e : Nat) : matrix t e e = true := by
  obtain ⟨_,h0,h1⟩ := jumpBase_spec e
  have hj : leastExp (jumpBase e+1) = leastExp (jumpBase e)+1 := by rw [h0,h1]
  have h := leastExp_antiperiod hj t
  rw [h0] at h
  unfold matrix ray
  rw [h]
  cases R (jumpBase e+1) t <;> decide

/-- Lower-period columns cancel in the row-e difference. -/
theorem matrix_below (t row col : Nat) (h : col < row) : matrix t row col = false := by
  have h1 := (jumpBase_spec col).2.2
  have hp := (leastExp_spec (ray col)).1
  rw [show leastExp (ray col) = col+1 from h1] at hp
  unfold matrix
  rw [hp.pow_mono (by omega : col+1 ≤ row) t]
  cases R (ray col) t <;> decide

/-- XOR mixture of selected right diagonals at one age. -/
noncomputable def mix : List Nat → (Nat → Bool) → Nat → Bool
  | [], _, _ => false
  | c::cs, a, t => (a c && R (ray c) t) ^^ mix cs a t

/-- The difference observation of an XOR mixture in matrix form. -/
noncomputable def readout (t row : Nat) : List Nat → (Nat → Bool) → Bool
  | [], _ => false
  | c::cs, a => (a c && matrix t row c) ^^ readout t row cs a

/-- Matrix differences are actual pairs of samples of the mixed diagonals. -/
theorem readout_samples (t row : Nat) (cs : List Nat) (a : Nat → Bool) :
    readout t row cs a = (mix cs a (t+2^row) ^^ mix cs a t) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [readout,mix,ih,matrix]
    cases a c <;> cases R (ray c) (t+2^row) <;> cases R (ray c) t <;>
      cases mix cs a (t+2^row) <;> cases mix cs a t <;> decide

private theorem readout_congr (t r : Nat) (cs : List Nat) (a b : Nat → Bool)
    (h : ∀ i ∈ cs, a i = b i) : readout t r cs a = readout t r cs b := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [readout,readout,h c (by simp),ih (fun i hi => h i (by simp [hi]))]

/-- Every prescribed difference word has a realization, at every common age.
This is backward substitution in the period-pivot matrix. -/
theorem interpolate (t : Nat) (cs : List Nat) (ord : cs.Pairwise (· < ·))
    (y : Nat → Bool) : ∃ a, ∀ e ∈ cs, readout t e cs a = y e := by
  induction cs with
  | nil => exact ⟨fun _ => false, by simp⟩
  | cons c cs ih =>
    rw [List.pairwise_cons] at ord
    obtain ⟨a,ha⟩ := ih ord.2
    let b := fun i => if i=c then y c ^^ readout t c cs a else a i
    have same (r : Nat) : readout t r cs b = readout t r cs a := by
      apply readout_congr
      intro i hi
      have ne : i ≠ c := by have q := ord.1 i hi; omega
      simp [b,ne]
    refine ⟨b,?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [readout,matrix_diag,same]
      simp only [b,ite_true,Bool.and_true]
      cases y e <;> cases readout t e cs a <;> rfl
    · rw [readout,matrix_below _ _ _ (ord.1 e he),same]
      simpa using ha e he

/-- Equal difference observations force equal coefficients on all selected
diagonals, with no restriction on the common observation age. -/
theorem unique (t : Nat) (cs : List Nat) (ord : cs.Pairwise (· < ·))
    (a b : Nat → Bool) (eq : ∀ e ∈ cs, readout t e cs a = readout t e cs b) :
    ∀ e ∈ cs, a e = b e := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.pairwise_cons] at ord
    have tail (e : Nat) (he : e ∈ cs) : readout t e cs a = readout t e cs b := by
      have h := eq e (by simp [he])
      simpa [readout,matrix_below _ _ _ (ord.1 e he)] using h
    have agree := ih ord.2 tail
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · have h := eq e (by simp)
      rw [readout,readout,matrix_diag,readout_congr _ _ _ _ _ agree] at h
      have cancel (x y z : Bool) : ((x && true) ^^ z) = ((y && true) ^^ z) → x = y := by
        cases x <;> cases y <;> cases z <;> decide
      exact cancel _ _ _ h
    · exact agree e he

/-- The half-period difference system can be realized arbitrarily deep inside
the cone: for any lower age and any number of consecutive levels, all
reads can be made past entry by the prescribed margin. -/
theorem arbitrarilyLate (start n margin : Nat) (y : Nat → Bool) :
    ∃ t a, margin ≤ t ∧
      (∀ e ∈ List.range' start n, ray e + margin ≤ t) ∧
      ∀ e ∈ List.range' start n,
        (mix (List.range' start n) a (t+2^e) ^^ mix (List.range' start n) a t) = y e := by
  let t := margin + 2*2^(start+n)
  obtain ⟨a,h⟩ := interpolate t (List.range' start n) List.pairwise_lt_range' y
  refine ⟨t,a,by dsimp [t]; omega,?_,?_⟩
  · intro e he
    obtain ⟨i,hi,ef⟩ := List.mem_range'.mp he
    have eb : e ≤ start+n := by simp at ef; omega
    have p := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) eb
    have b := (jumpBase_spec e).1
    unfold ray
    dsimp [t]
    omega
  · intro e he
    rw [← readout_samples]
    exact h e he


/-- The common baseline age and one half-period shift per selected level
suffice to distinguish coefficient lists. The statement holds at any age,
including every age past all the diagonals' entry times. -/
theorem unique_of_same_samples (t : Nat) (cs : List Nat) (ord : cs.Pairwise (· < ·))
    (a b : Nat → Bool) (atBase : mix cs a t = mix cs b t)
    (atShift : ∀ e ∈ cs, mix cs a (t+2^e) = mix cs b (t+2^e)) :
    ∀ e ∈ cs, a e = b e := by
  apply unique t cs ord a b
  intro e he
  rw [readout_samples,readout_samples,atBase,atShift e he]


end Ruliology.CellularAutomata.Rule30LateDiagonalRank

