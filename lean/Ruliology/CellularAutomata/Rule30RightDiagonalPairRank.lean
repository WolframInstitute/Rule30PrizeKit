module

public import Ruliology.CellularAutomata.Rule30WhiteSpacing

/-!
# Paired right-diagonal observations in the singleton Rule 30 orbit

At any increasing list of even ages, two neighboring right diagonals per
age can be read at that age and the next. The light-cone zeroes and the
first four left diagonals give invertible two-by-two blocks, which yield
independence and interpolation for the complete observation system.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30RightDiagonalPairRank
open Rule30Jen Rule30Diagonals Rule30WhiteSpacing

/-- Left diagonal three is white at each even age from age two. -/
theorem D_three_even (k : Nat) : D 3 (2*k+2) = false := by
  induction k with
  | zero => decide
  | succ k h =>
    rw [show 2*(k+1)+2 = (2*k+2+1)+1 by omega,
      D_three_succ _ (by omega), D_three_succ _ (by omega), h]
    rfl

/-- Right diagonals 2d and 2d−1 read 11 at time d and 01 at d+1, in that order. -/
theorem pairPivot (d : Nat) (hd : 2 ≤ d) (he : d%2 = 0) :
    R (2*d) d = true ∧ R (2*d-1) d = true ∧
    R (2*d) (d+1) = false ∧ R (2*d-1) (d+1) = true := by
  have h0 := D_zero d
  have h1 : D 1 d = true := by
    have e := D_one (d-1)
    rwa [show d-1+1 = d by omega] at e
  have h2 := D_two_eq_false d hd
  have h3 : D 3 d = false := by
    have e := D_three_even (d/2-1)
    rwa [show 2*(d/2-1)+2 = d by omega] at e
  have pivot0 : R (2*d) d = D 0 d := by unfold R D; exact cell_congr (by omega)
  have pivot1 : R (2*d-1) d = D 1 d := by unfold R D; exact cell_congr (by omega)
  have next0 : R (2*d) (d+1) = rule (D 0 d) (D 1 d) (D 2 d) := by
    unfold R D
    exact cell_succ' d _ _ _ _ (by omega) (by omega) (by omega)
  have next1 : R (2*d-1) (d+1) = rule (D 1 d) (D 2 d) (D 3 d) := by
    unfold R D
    exact cell_succ' d _ _ _ _ (by omega) (by omega) (by omega)
  rw [pivot0,pivot1,next0,next1,h0,h1,h2,h3]
  decide

/-- A sampled pair vanishes strictly before its first age. -/
theorem pairBefore (d t : Nat) (ht : t < d) :
    R (2*d) t = false ∧ R (2*d-1) t = false := by
  unfold R
  exact ⟨Rule30Jen.cell_eq_false_of_lt _ _ (by omega),
    Rule30Jen.cell_eq_false_of_lt _ _ (by omega)⟩

/-- One packet of the two neighboring right diagonals. -/
def packet (d : Nat) (a b : Bool) (t : Nat) : Bool :=
  xor (a && R (2*d) t) (b && R (2*d-1) t)

/-- Finite XOR of packets at selected ages. -/
def superposition : List Nat → (Nat → Bool) → (Nat → Bool) → Nat → Bool
  | [], _, _, _ => false
  | d :: ds, a, b, t => xor (packet d (a d) (b d) t) (superposition ds a b t)

/-- No packet contributes before its first age. -/
theorem superpositionBefore (ds : List Nat) (a b : Nat → Bool) (t : Nat)
    (lt : ∀ d ∈ ds, t < d) : superposition ds a b t = false := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨h0,h1⟩ := pairBefore d t (lt _ (by simp))
    simp [superposition, packet, h0, h1, ih (fun e he => lt e (by simp [he]))]

/-- The diagonal block at d,d+1 sends (a,b) to (a xor b,b). -/
theorem packetEval (d : Nat) (a b : Bool) (hd : 2 ≤ d) (he : d%2 = 0) :
    packet d a b d = xor a b ∧ packet d a b (d+1) = b := by
  obtain ⟨h0,h1,h2,h3⟩ := pairPivot d hd he
  simp [packet,h0,h1,h2,h3]

/-- Vanishing observations force all coefficients at the selected ages to vanish. -/
theorem independentAtPairs (ds : List Nat)
    (ord : ds.Pairwise (· < ·)) (good : ∀ d ∈ ds, 2 ≤ d ∧ d % 2 = 0)
    (a b : Nat → Bool)
    (zeros : ∀ d ∈ ds, superposition ds a b d = false ∧
      superposition ds a b (d+1) = false) :
    ∀ d ∈ ds, a d = false ∧ b d = false := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.pairwise_cons] at ord
    obtain ⟨hd,he⟩ := good d (by simp)
    have early (e : Nat) (hm : e ∈ ds) : d+1 < e := by
      have h := ord.1 e hm
      have j := (good e (by simp [hm])).2
      omega
    obtain ⟨p,q⟩ := packetEval d (a d) (b d) hd he
    obtain ⟨z0,z1⟩ := zeros d (by simp)
    change xor (packet d (a d) (b d) d) (superposition ds a b d) = false at z0
    change xor (packet d (a d) (b d) (d+1)) (superposition ds a b (d+1)) = false at z1
    rw [p, superpositionBefore ds a b d (fun e hm => by have := early e hm; omega)] at z0
    rw [q, superpositionBefore ds a b (d+1) early] at z1
    have b0 : b d = false := by simpa using z1
    have a0 : a d = false := by simpa [b0] using z0
    have zTail (e : Nat) (hm : e ∈ ds) :
        superposition ds a b e = false ∧ superposition ds a b (e+1) = false := by
      have e0 := zeros e (by simp [hm])
      simpa [superposition, packet, a0,b0] using e0
    intro e hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨a0,b0⟩
    · exact ih ord.2 (fun n hn => good n (by simp [hn])) zTail e hm

/-- Every observation word on the selected paired times has a realization
as an XOR of the corresponding right diagonals. Together with
independentAtPairs this gives an invertible Boolean observation matrix. -/
theorem realizeAtPairs (ds : List Nat)
    (ord : ds.Pairwise (· < ·)) (good : ∀ d ∈ ds, 2 ≤ d ∧ d % 2 = 0)
    (y : Nat → Bool) :
    ∃ a b : Nat → Bool, ∀ d ∈ ds, superposition ds a b d = y d ∧
      superposition ds a b (d+1) = y (d+1) := by
  induction ds generalizing y with
  | nil => exact ⟨fun _ => false, fun _ => false, by simp⟩
  | cons d ds ih =>
    rw [List.pairwise_cons] at ord
    obtain ⟨hd,he⟩ := good d (by simp)
    let ad := xor (y d) (y (d+1))
    let bd := y (d+1)
    let w := packet d ad bd
    obtain ⟨a,b,hw⟩ := ih ord.2 (fun n hn => good n (by simp [hn])) (fun t => xor (w t) (y t))
    let aa := fun n => if n = d then ad else a n
    let bb := fun n => if n = d then bd else b n
    have same : ∀ t, superposition ds aa bb t = superposition ds a b t := by
      intro t
      have nd : d ∉ ds := fun h => (Nat.lt_irrefl d) (ord.1 d h)
      have sim (zs : List Nat) (avoid : d ∉ zs) :
          superposition zs aa bb t = superposition zs a b t := by
        induction zs with
        | nil => rfl
        | cons e zs ih =>
          have et : e ≠ d := by
            intro eq; subst e; exact avoid (by simp)
          have nt : d ∉ zs := fun h => avoid (by simp [h])
          simp [aa,bb,superposition,et,ih nt]
      exact sim ds nd
    refine ⟨aa,bb,?_⟩
    intro e hm
    simp only [List.mem_cons] at hm
    rcases hm with eq | hm
    · subst e
      have early (e : Nat) (hme : e ∈ ds) : d+1 < e := by
        have h := ord.1 e hme
        have j := (good e (by simp [hme])).2
        omega
      obtain ⟨p,q⟩ := packetEval d ad bd hd he
      have hA : aa d = ad := by simp [aa]
      have hB : bb d = bd := by simp [bb]
      change xor (packet d (aa d) (bb d) d) (superposition ds aa bb d) = y d ∧
        xor (packet d (aa d) (bb d) (d+1)) (superposition ds aa bb (d+1)) = y (d+1)
      rw [hA,hB,p,q,same d,same (d+1),superpositionBefore ds a b d (fun e h => by have := early e h; omega),
        superpositionBefore ds a b (d+1) early]
      simp only [Bool.xor_false,ad,bd]
      cases y d <;> cases y (d+1) <;> decide
    · obtain ⟨h0,h1⟩ := hw e hm
      have hA : aa d = ad := by simp [aa]
      have hB : bb d = bd := by simp [bb]
      change xor (packet d (aa d) (bb d) e) (superposition ds aa bb e) = y e ∧
        xor (packet d (aa d) (bb d) (e+1)) (superposition ds aa bb (e+1)) = y (e+1)
      rw [hA,hB,same e,same (e+1),h0,h1]
      change xor (w e) (xor (w e) (y e)) = y e ∧
        xor (w (e+1)) (xor (w (e+1)) (y (e+1))) = y (e+1)
      cases w e <;> cases w (e+1) <;> cases y e <;> cases y (e+1) <;> decide

end Ruliology.CellularAutomata.Rule30RightDiagonalPairRank
