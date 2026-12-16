module
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30DrivenLeft

/-!
The first two decisions after departure from the alternating 2-adic seed 1/3.
Jimmy Söderman, "To Commit Is to Forget", Theorem (leaving 1/3),
https://doi.org/10.5281/zenodo.25199385. The finite-seed consequence is
expressed in the kit's zero-wall integer dynamics, in the coordinates used
by Tigran Nersissian's GE2 return congruences (`Rule30GE2Returns`).
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30ThirdDeparture
open Rule30ZeroBoundary.IntegerForm (F iter)

abbrev Row := Nat → Bool
def wall (x : Row) (i : Nat) : Bool :=
  x (i+1) ^^ (x i || (decide (i ≥ 1) && x (i-1)))
def run (x : Row) : Nat → Row
  | 0 => x
  | n+1 => wall (run x n)

def thirds (t i : Nat) : Bool :=
  if i = 0 then decide (t % 2 = 0) else decide (i % 2 = 1)

theorem thirds_step (t i : Nat) : wall (thirds t) i = thirds (t+1) i := by
  rcases i with _ | _ | i
  · rcases Nat.mod_two_eq_zero_or_one t with h | h <;>
      simp [wall, thirds, h, show (t+1)%2 = (if t%2=0 then 1 else 0) by split <;> omega]
  · simp [wall, thirds]
  · have nz1 : i+2-1 ≠ 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one (i+2) with h | h
    · have h1 : (i+2+1)%2 = 1 := by omega
      change ((thirds t (i+2+1)) ^^ (thirds t (i+2) ||
        (decide (i+2 ≥ 1) && thirds t (i+2-1)))) = thirds (t+1) (i+2)
      simp [thirds, h,h1, show (i+1)%2=1 by omega]
    · have h1 : (i+2+1)%2 = 0 := by omega
      change ((thirds t (i+2+1)) ^^ (thirds t (i+2) ||
        (decide (i+2 ≥ 1) && thirds t (i+2-1)))) = thirds (t+1) (i+2)
      simp [thirds, h,h1]

def Front (x : Row) (t k : Nat) : Prop :=
  (∀ i < k, x i = thirds t i) ∧ x k = !(thirds t k)

theorem front_one {x : Row} {t k : Nat} (h : Front x t (k+1)) :
    Front (wall x) (t+1) k := by
  obtain ⟨hl, he⟩ := h
  constructor
  · intro i hi
    rw [← thirds_step]
    unfold wall
    rw [hl _ (by omega), hl _ (by omega), hl _ (by omega)]
  · rw [← thirds_step]
    unfold wall
    rw [hl k (by omega), hl (k-1) (by omega), he]
    cases thirds t (k+1) <;>
      cases (thirds t k || (decide (k ≥ 1) && thirds t (k-1))) <;> rfl

theorem front_iter {x : Row} {k : Nat} (h : Front x 0 k) :
    ∀ t ≤ k, Front (run x t) t (k-t) := by
  intro t
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    intro ht
    have e : k - t = (k - (t+1))+1 := by omega
    have h' := ih (by omega)
    rw [e] at h'
    exact front_one h'

theorem first_even_departure {x : Row} {k : Nat} (h : Front x 0 (2*k)) :
    run x (2*k) 0 = false := by
  have he := (front_iter h (2*k) (by omega)).2
  simpa [thirds, Nat.mul_mod] using he

theorem bits_of_F (X i : Nat) : (F X).testBit i = wall X.testBit i := by
  rw [show F X = (X >>> 1) ^^^ (X ||| (X <<< 1)) from rfl]
  simp [wall, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    Nat.add_comm]

theorem run_int (X : Nat) (t : Nat) : run X.testBit t = (iter F t X).testBit := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change wall (run X.testBit t) = (F (iter F t X)).testBit
    rw [ih]
    funext j
    exact (bits_of_F _ j).symm


theorem wall_succ (x : Row) (i : Nat) :
    wall x (i+1) = (x (i+2) ^^ (x (i+1) || x i)) := by
  rfl

theorem wall_zero (x : Row) : wall x 0 = (x 1 ^^ x 0) := by
  simp [wall]

/-- At each double step, just behind an odd defect, the first bit flips and
the third is conserved. This is a local identity, uniform over the tail. -/
theorem front_two_bits {x : Row} {t u : Nat} (hu : u % 2 = 0)
    (h : Front x t (u+3)) :
    wall (wall x) (u+2) = !(x (u+4)) ∧ wall (wall x) (u+4) = x (u+6) := by
  obtain ⟨hl, he⟩ := h
  have b1 : x (u+1) = true := by
    rw [hl _ (by omega)]
    simp [thirds, show (u+1)%2=1 by omega]
  have b2 : x (u+2) = false := by
    rw [hl _ (by omega)]
    simp [thirds, show (u+2)%2=0 by omega]
  have b3 : x (u+3) = false := by
    rw [he]
    simp [thirds, show (u+3)%2=1 by omega]
  have w1 : wall x (u+1) = true := by rw [wall_succ,b1,b2]; rfl
  have w2 : wall x (u+2) = true := by
    rw [show u+2=(u+1)+1 by omega, wall_succ]
    change (x (u+3) ^^ (x (u+2) || x (u+1))) = true
    rw [b1,b2,b3]; rfl
  have w3 : wall x (u+3) = x (u+4) := by
    rw [show u+3=(u+2)+1 by omega, wall_succ]
    change (x (u+4) ^^ (x (u+3) || x (u+2))) = x (u+4)
    simp [b2,b3]
  have w4 : wall x (u+4) = (x (u+5) ^^ x (u+4)) := by
    rw [show u+4=(u+3)+1 by omega, wall_succ]
    change (x (u+5) ^^ (x (u+4) || x (u+3))) = _
    simp [b3]
  have w5 : wall x (u+5) = (x (u+6) ^^ (x (u+5) || x (u+4))) := rfl
  constructor
  · rw [show u+2=(u+1)+1 by omega, wall_succ]
    change (wall x (u+3) ^^ (wall x (u+2) || wall x (u+1))) = _
    rw [w1,w2,w3]
    cases x (u+4) <;> rfl
  · rw [show u+4=(u+3)+1 by omega, wall_succ]
    change (wall x (u+5) ^^ (wall x (u+4) || wall x (u+3))) = _
    rw [w3,w4,w5]
    cases x (u+4) <;> cases x (u+5) <;> cases x (u+6) <;> rfl

theorem runWall (x : Row) (t : Nat) : run (wall x) t = run x (t+1) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run] at ih ⊢; rw [ih]

theorem arrive_odd {x : Row} (m : Nat) (h : Front x 0 (2*m+1)) :
    run x (2*m) 2 = (x (2*m+2) ^^ decide (m%2=1)) ∧
    run x (2*m) 4 = x (2*m+4) := by
  induction m generalizing x with
  | zero => simp [run]
  | succ m ih =>
    let y := wall (wall x)
    have hfirst : Front y 2 (2*m+1) := by
      exact front_one (front_one h)
    have hphase : Front y 0 (2*m+1) := by
      simpa [Front, thirds] using hfirst
    have hbits := front_two_bits (x := x) (t := 0) (u := 2*m)
      (by omega) (by rwa [show 2*m+3=2*(m+1)+1 by omega])
    have hh := ih hphase
    have rr : run y (2*m) = run x (2*(m+1)) := by
      dsimp [y]
      rw [runWall, runWall]
      congr 1 <;> omega
    rw [rr] at hh
    change (wall (wall x) (2*m+2) = !(x (2*m+4)) ∧
      wall (wall x) (2*m+4) = x (2*m+6)) at hbits
    dsimp [y] at hh
    rw [hbits.1, hbits.2] at hh
    constructor
    · rw [hh.1, show 2*(m+1)+2=2*m+4 by omega]
      rcases Nat.mod_two_eq_zero_or_one m with e | e
      · rw [e, show (m+1)%2=1 by omega]; cases x (2*m+4) <;> rfl
      · rw [e, show (m+1)%2=0 by omega]; cases x (2*m+4) <;> rfl
    · simpa [show 2*(m+1)+4=2*m+6 by omega] using hh.2

theorem wall_decisions (x : Row) (h0 : x 0 = true) (h1 : x 1 = false) :
    run x 2 0 = x 2 ∧ (x 2 = true → run x 4 0 = x 4) := by
  have w0 : wall x 0 = true := by rw [wall_zero,h0,h1]; rfl
  have w1 : wall x 1 = !(x 2) := by
    rw [show 1=0+1 by rfl, wall_succ,h0,h1]
    cases x 2 <;> rfl
  have w2 : wall x 2 = (x 3 ^^ x 2) := by
    rw [show 2=1+1 by rfl, wall_succ,h1]; simp
  have w3 : wall x 3 = (x 4 ^^ (x 3 || x 2)) := by rw [show 3=2+1 by rfl, wall_succ]
  let w := wall x
  let v := wall w
  have hv0 : v 0 = x 2 := by
    dsimp [v,w]; rw [wall_zero, w0,w1]; cases x 2 <;> rfl
  refine ⟨hv0, ?_⟩
  intro h2
  have hv1 : v 1 = x 3 := by
    dsimp [v,w]; rw [show 1=0+1 by rfl,wall_succ,w0,w1,w2,h2]
    cases x 3 <;> rfl
  have hv2 : v 2 = (x 4 ^^ x 3) := by
    dsimp [v,w]; rw [show 2=1+1 by rfl,wall_succ,w1,w2,w3,h2]
    cases x 3 <;> cases x 4 <;> rfl
  change wall (wall v) 0 = x 4
  rw [wall_zero, wall_zero, show 1=0+1 by rfl, wall_succ,hv0,hv1,hv2,h2]
  cases x 3 <;> cases x 4 <;> rfl

theorem run_add (x : Row) (t n : Nat) :
    run (run x t) n = run x (t+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change wall (run (run x t) n) = wall (run x (t+n))
    rw [ih]

/-- Söderman's first two checks, for any odd departure distance. -/
theorem odd_departure {x : Row} (m : Nat) (h : Front x 0 (2*m+1)) :
    run x (2*m+2) 0 = (x (2*m+2) ^^ decide (m%2=1)) ∧
    (run x (2*m+2) 0 = true → run x (2*m+4) 0 = x (2*m+4)) := by
  have f := front_iter h (2*m) (by omega)
  rw [show 2*m+1-2*m=1 by omega] at f
  have h0 : run x (2*m) 0 = true := by
    rw [f.1 0 (by omega)]
    simp [thirds]
  have h1 : run x (2*m) 1 = false := by simpa [thirds] using f.2
  have hw := wall_decisions (run x (2*m)) h0 h1
  have hb := arrive_odd m h
  rw [run_add, run_add] at hw
  exact ⟨hw.1.trans hb.1, fun hs => (hw.2 (hw.1.symm.trans hs)).trans hb.2⟩

/-- Application to every finite zero-wall seed: survival at all black rows
forces the first defect to be odd and forces the next two deciding seed bits. -/
theorem finite_seed_survivor_bits (X m : Nat) (h : Front X.testBit 0 (2*m+1))
    (survives : ∀ t, (iter F (2*t) X).testBit 0 = true) :
    X.testBit (2*m+2) = !(decide (m%2=1)) ∧ X.testBit (2*m+4) = true := by
  have e := odd_departure m h
  have h2 := survives (m+1)
  have h4 := survives (m+2)
  rw [show 2*(m+1)=2*m+2 by omega, ← run_int] at h2
  rw [show 2*(m+2)=2*m+4 by omega, ← run_int] at h4
  refine ⟨?_, (e.2 h2).symm.trans h4⟩
  have ea := e.1
  rw [h2] at ea
  cases b : X.testBit (2*m+2) <;> cases c : decide (m%2=1) <;> simp [b,c] at ea ⊢


/-- The first departure exists below or at the first odd position beyond the
support; no bound on the width of the finite seed is needed. -/
theorem finite_first (X : Nat) : ∃ k, Front X.testBit 0 k := by
  classical
  have candidate : ∃ k, X.testBit k ≠ thirds 0 k := by
    refine ⟨2*(X+1)+1, ?_⟩
    have le : X < 2^(2*(X+1)+1) := by
      have hh : 2*(X+1)+1 < 2^(2*(X+1)+1) := Nat.lt_two_pow_self
      omega
    rw [Nat.testBit_lt_two_pow le]
    simp [thirds, show (2*(X+1)+1)%2=1 by omega]
  obtain ⟨k, hk, hmin⟩ := Rule30DrivenLeft.exists_least_nat candidate
  refine ⟨k, fun i hi => Classical.byContradiction (hmin i hi), ?_⟩
  cases h₁ : X.testBit k <;> cases h₂ : thirds 0 k <;> simp_all

/-- All finite halves with white positive even-depth cells fail at some black
row of the alternating timetable. Odd-depth cells are arbitrary. This is
Söderman's Gray-fern exclusion, stated directly on the kit's integer orbit. -/
theorem gray_fern_fails (X : Nat)
    (hwhite : ∀ i, X.testBit (2*i+2) = false) :
    ∃ t, (iter F (2*t) X).testBit 0 = false := by
  obtain ⟨k, hk⟩ := finite_first X
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · have eq : k = 2*(k/2) := by omega
    rw [eq] at hk
    exact ⟨k/2, by rw [← run_int]; exact first_even_departure hk⟩
  · let m := k/2
    have eq : k = 2*m+1 := by dsimp [m]; omega
    rw [eq] at hk
    have steps := odd_departure m hk
    by_cases hpass : run X.testBit (2*m+2) 0 = true
    · refine ⟨m+2, ?_⟩
      rw [show 2*(m+2)=2*m+4 by omega, ← run_int, steps.2 hpass]
      exact hwhite (m+1)
    · refine ⟨m+1, ?_⟩
      rw [show 2*(m+1)=2*m+2 by omega, ← run_int]
      cases he : run X.testBit (2*m+2) 0
      · rfl
      · exact False.elim (hpass he)

theorem iter_right (t X : Nat) : iter F (t+1) X = iter F t (F X) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change F (iter F (t+1) X) = F (iter F t (F X))
    rw [ih]

/-- Every trace meeting the black-row requirement of all GE2 prefixes
has a black cell at a positive even depth after its first tick. -/
theorem odd_trace_requires_even_black (X : Nat)
    (hodd : ∀ t, (iter F (2*t+1) X).testBit 0 = true) :
    ∃ i, (F X).testBit (2*i+2) = true := by
  apply Classical.byContradiction
  intro hn
  have hw (i : Nat) : (F X).testBit (2*i+2) = false := by
    cases he : (F X).testBit (2*i+2)
    · rfl
    · exact False.elim (hn ⟨i,he⟩)
  obtain ⟨t, h⟩ := gray_fern_fails (F X) hw
  have e := hodd t
  rw [iter_right,h] at e
  contradiction

end Ruliology.CellularAutomata.Rule30ThirdDeparture
