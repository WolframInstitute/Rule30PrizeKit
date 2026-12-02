module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Sharp initial center-run witnesses for Rule 30

Let `-W` be the leftmost black site of the initial row. The run lengths count
center readings starting at time 0. For black, `black_cap_attained` constructs a
row with a constant prefix of length `W + 2` when `W` is even and `W` when it
is odd. For positive `W`, `white_cap_attained` gives the corresponding white
prefix of length `W + 1` when `W` is even and `W + 2` when it is odd.

The witnesses truncate an infinite constant-trace realization at the prescribed
edge. The proof uses the forced western profile and agreement on each
backward light cone. Together with the upper bounds these witnesses give
the exact maximum lengths.

The endpoint example `endpoint_prefix` uses the two initial rows
`endpointLeft` and `endpointRight`, with black sites `{-4, 4}` and `{5}`.
Their leftmost black sites differ. Their center readings agree through
time 7 and differ at time 8.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SharpConstantRuns

open Ruliology.CellularAutomata Rule30Realization

private def west (x : Int → Bool) (t : Nat) (d : Int) : Bool := evol x t (-d)

private theorem inverse (x : Int → Bool) (t : Nat) (d : Int) :
    west x t (d+1) = (west x (t+1) d ^^ (west x t d || west x t (d-1))) := by
  have h (a b : Bool) : a = ((a ^^ b) ^^ b) := by cases a <;> cases b <;> rfl
  unfold west
  rw [show -(d+1) = -d-1 by omega, show -(d-1) = -d+1 by omega]
  exact h _ _

private def alternate (phase : Bool) (m : Nat) : Bool := if m%2 = 0 then phase else !phase

private theorem alternate_succ (phase : Bool) (m : Nat) : alternate phase (m+1) = !(alternate phase m) := by
  unfold alternate
  by_cases even : m%2 = 0
  · simp [even, show (m+1)%2 ≠ 0 by omega]
  · simp [even, show (m+1)%2 = 0 by omega]

private theorem or_opposite (b : Bool) : ((!b) || b) = true := by cases b <;> rfl

private theorem constant_bridge (x : Int → Bool) (T stop : Nat) (phase : Bool)
    (center : ∀ t, T ≤ t → t < stop → west x t 0 = phase)
    (mask : ∀ t, T ≤ t → t+1 < stop → (west x t 0 || west x t (-1)) = true)
    (m t : Nat) (start : T ≤ t) (window : t+m < stop) : west x t m = alternate phase m := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    cases m with
    | zero => simpa [alternate] using center t start (by omega)
    | succ m =>
      cases m with
      | zero =>
        have h := inverse x t 0
        change west x t 1 = (west x (t+1) 0 ^^ (west x t 0 || west x t (-1))) at h
        rw [center _ (by omega) (by omega), mask _ start (by omega)] at h
        simpa [alternate] using h
      | succ k =>
        have h := inverse x t ((k+1:Nat):Int)
        rw [show ((k+1:Nat):Int)+1 = ((k+1+1:Nat):Int) by omega,
          show ((k+1:Nat):Int)-1 = (k:Int) by omega] at h
        rw [ih (k+1) (by omega) (t+1) (by omega) (by omega),
          ih (k+1) (by omega) t start (by omega), ih k (by omega) t start (by omega)] at h
        simpa [alternate_succ, or_opposite] using h

/-- West profile before a white clock's first eastern black latch. -/
private def whiteProfile (remaining m : Nat) : Bool :=
  if m = remaining+1 then true else if remaining+1 < m then alternate false m else false

private theorem profile_before (f m : Nat) (h : m ≤ f) : whiteProfile f m = false := by
  simp [whiteProfile, show m ≠ f+1 by omega, show ¬ f+1 < m by omega]

private theorem profile_first (f : Nat) : whiteProfile f (f+1) = true := by
  simp [whiteProfile]

private theorem profile_after (f m : Nat) (h : f+1 < m) :
    whiteProfile f m = alternate false m := by
  simp [whiteProfile, show m ≠ f+1 by omega, h]

private theorem profile_zero (m : Nat) : whiteProfile 0 m = alternate false m := by
  by_cases zero : m = 0
  · subst m; decide
  by_cases one : m = 1
  · subst m; decide
  exact profile_after _ _ (by omega)

private theorem profile_next (f m : Nat) : whiteProfile f (m+2) =
    (whiteProfile (f-1) (m+1) ^^ (whiteProfile f m || whiteProfile f (m+1))) := by
  cases f with
  | zero => simp [profile_zero, alternate_succ]
  | succ f =>
    change whiteProfile (f+1) (m+2) =
      (whiteProfile f (m+1) ^^ (whiteProfile (f+1) m || whiteProfile (f+1) (m+1)))
    by_cases before : m < f
    · rw [profile_before (f+1) (m+2) (by omega), profile_before f (m+1) (by omega),
        profile_before (f+1) m (by omega), profile_before (f+1) (m+1) (by omega)]
      rfl
    by_cases first : m=f
    · subst m
      rw [profile_first f, profile_first (f+1), profile_before _ f (by omega),
        profile_before _ (f+1) (by omega)]
      rfl
    by_cases near : m=f+1
    · rw [profile_after (f+1) (m+2) (by omega), profile_after f (m+1) (by omega),
        profile_before (f+1) m (by omega), show m+1=(f+1)+1 by omega, profile_first]
      simp [alternate_succ, show m+2=(f+1)+1+1 by omega]
    by_cases head : m=f+2
    · rw [profile_after (f+1) (m+2) (by omega), profile_after f (m+1) (by omega),
        profile_after (f+1) (m+1) (by omega), show m=(f+1)+1 by omega, profile_first]
      simp [alternate_succ]
    rw [profile_after (f+1) (m+2) (by omega), profile_after f (m+1) (by omega),
      profile_after (f+1) m (by omega), profile_after (f+1) (m+1) (by omega)]
    simp [alternate_succ]

private theorem white_profile (x : Int → Bool) (B L : Nat)
    (center : ∀ t, t < B → west x t 0 = false)
    (east : ∀ t, t+1 < B → west x t (-1) = decide (L≤t))
    (m t : Nat) (fit : t+m < B) : west x t m = whiteProfile (L-t) m := by
  induction m using Nat.strongRecOn generalizing t with
  | ind m ih =>
    cases m with
    | zero => rw [profile_before _ _ (by omega)]; exact center t (by omega)
    | succ m =>
      cases m with
      | zero =>
        have h := inverse x t 0
        change west x t 1 = (west x (t+1) 0 ^^ (west x t 0 || west x t (-1))) at h
        rw [center _ (by omega), center _ (by omega), east _ (by omega)] at h
        by_cases latched : L≤t
        · simpa [whiteProfile, latched, show L-t=0 by omega] using h
        · rw [profile_before _ _ (by omega)]
          simpa [latched] using h
      | succ k =>
        have h := inverse x t ((k+1:Nat):Int)
        rw [show ((k+1:Nat):Int)+1 = ((k+1+1:Nat):Int) by omega,
          show ((k+1:Nat):Int)-1 = (k:Int) by omega] at h
        rw [ih (k+1) (by omega) (t+1) (by omega), ih (k+1) (by omega) t (by omega),
          ih k (by omega) t (by omega), show L-(t+1)=L-t-1 by omega] at h
        rw [profile_next (L-t) k]
        simpa only [Bool.or_comm (whiteProfile (L-t) k)] using h

private theorem agree_cone (x y : Int → Bool) (t : Nat) (p : Int)
    (same : ∀ q, p-t ≤ q → q ≤ p+t → x q = y q) : evol x t p = evol y t p := by
  induction t generalizing p with
  | zero => exact same p (by omega) (by omega)
  | succ t ih =>
    simp only [evol]
    rw [ih (p-1) (fun q h₁ h₂ => same q (by omega) (by omega)),
      ih p (fun q h₁ h₂ => same q (by omega) (by omega)),
      ih (p+1) (fun q h₁ h₂ => same q (by omega) (by omega))]

private def truncate (x : Int → Bool) (W : Nat) (p : Int) : Bool :=
  if p < -(W:Int) then false else if p = -(W:Int) then true else x p

private theorem truncated_edge (x : Int → Bool) (W : Nat) :
    truncate x W (-(W:Int)) = true ∧ ∀ p, p < -(W:Int) → truncate x W p = false := by
  exact ⟨by simp [truncate], fun p before => by simp [truncate,before]⟩

theorem black_cap_attained (W : Nat) :
    ∃ x, (x (-(W:Int)) = true ∧ ∀ p, p < -(W:Int) → x p = false) ∧
      ∀ t, t < (if W%2=0 then W+2 else W) → evol x t 0=true := by
  let x := conf (fun _ => false) (fun _ => true)
  have clock (t : Nat) : evol x t 0 = true := (realize _ _).2 t
  have phase (m : Nat) : x (-(m:Int)) = alternate true m :=
    constant_bridge x 0 (m+1) true (fun t _ _ => clock t)
      (fun t _ _ => by simp [west, clock]) m 0 (by omega) (by omega)
  refine ⟨truncate x W,truncated_edge x W,fun t fit => ?_⟩
  rw [agree_cone (truncate x W) x t 0, clock]
  intro p a b
  unfold truncate
  by_cases even : W%2=0
  · have inside : t<W+2 := by simpa [even] using fit
    by_cases before : p < -(W:Int)
    · rw [ite_eq_left before, show p= -(↑(W+1):Int) by omega, phase (W+1)]
      simp [alternate, show (W+1)%2≠0 by omega]
    · rw [ite_eq_right before]
      by_cases edge : p = -(W:Int)
      · rw [ite_eq_left edge,edge,phase W]
        simp [alternate,even]
      · rw [ite_eq_right edge]
  · have inside : t<W := by simpa [even] using fit
    rw [ite_eq_right (by omega : ¬ p < -(W:Int)), ite_eq_right (by omega : p ≠ -(W:Int))]

private def eastSeed (W : Nat) (p : Int) : Bool := p == (W:Int)

private theorem east_before (W t : Nat) (p : Int) (positive : 1≤p) (before : p+t<W) :
    rh (eastSeed W) (fun _ => false) t p = false := by
  induction t generalizing p with
  | zero => simp [rh,eastSeed,show p≠(W:Int) by omega]
  | succ t ih =>
    have westBit : (if p=1 then false else rh (eastSeed W) (fun _ => false) t (p-1))=false := by
      by_cases head : p=1
      · rw [ite_eq_left head]
      · rw [ite_eq_right head,ih _ (by omega) (by omega)]
    rw [rh,westBit,ih p positive (by omega),ih (p+1) (by omega) (by omega)]
    rfl

private theorem east_at (W t : Nat) (p : Int) (positive : 1≤p) (edge : p+t=W) :
    rh (eastSeed W) (fun _ => false) t p = true := by
  induction t generalizing p with
  | zero => simp [rh,eastSeed,show p=(W:Int) by omega]
  | succ t ih =>
    have westBit : (if p=1 then false else rh (eastSeed W) (fun _ => false) t (p-1))=false := by
      by_cases head : p=1
      · rw [ite_eq_left head]
      · rw [ite_eq_right head,east_before W t _ (by omega) (by omega)]
    rw [rh,westBit,east_before W t p positive (by omega),ih (p+1) (by omega) (by omega)]
    rfl

private theorem reference_profile (W : Nat) (positive : 0<W) (m : Nat) :
    conf (eastSeed W) (fun _ => false) (-(m:Int)) = whiteProfile (W-1) m := by
  let x := conf (eastSeed W) (fun _ => false)
  let L := W-1
  have clock (t : Nat) : evol x t 0=false := (realize _ _).2 t
  have eastAt (s : Nat) : evol x s 1=rh (eastSeed W) (fun _ => false) s 1 := by
    unfold x
    rw [evol_conf,ite_eq_left (by decide : (1:Int)≤1)]
  have latch (k : Nat) : evol x (L+k) 1=true := by
    induction k with
    | zero => rw [Nat.add_zero,eastAt]; exact east_at _ _ _ (by omega) (by omega)
    | succ k ih =>
      change (evol x (L+k) 0 ^^ (evol x (L+k) 1 || evol x (L+k) 2))=true
      rw [clock,ih]
      rfl
  have east (t : Nat) : evol x t 1=decide (L≤t) := by
    by_cases arrived : L≤t
    · rw [decide_eq_true arrived, ← show L+(t-L)=t by omega]
      exact latch _
    · rw [decide_eq_false arrived,eastAt]
      exact east_before W t 1 (by omega) (by omega)
  exact white_profile x (m+1) L (fun t _ => clock t) (fun t _ => east t) m 0 (by omega)

theorem white_cap_attained (W : Nat) (positive : 0<W) :
    ∃ x, (x (-(W:Int)) = true ∧ ∀ p, p < -(W:Int) → x p = false) ∧
      ∀ t, t < (if W%2=0 then W+1 else W+2) → evol x t 0=false := by
  let x := conf (eastSeed W) (fun _ => false)
  have clock (t : Nat) : evol x t 0=false := (realize _ _).2 t
  have profile (m : Nat) : x (-(m:Int)) = whiteProfile (W-1) m := reference_profile W positive m
  refine ⟨truncate x W,truncated_edge x W,fun t fit => ?_⟩
  rw [agree_cone (truncate x W) x t 0, clock]
  intro p a b
  unfold truncate
  by_cases before : p < -(W:Int)
  · have odd : W%2≠0 := by
      intro even
      simp [even] at fit
      omega
    have inside : t<W+2 := by simpa [odd] using fit
    rw [ite_eq_left before, show p= -(↑(W+1):Int) by omega, profile (W+1)]
    simp [whiteProfile,alternate,show W≠W-1 by omega,
      show W-1+1<W+1 by omega,show (W+1)%2=0 by omega]
  · rw [ite_eq_right before]
    by_cases edge : p = -(W:Int)
    · rw [ite_eq_left edge,edge,profile W,whiteProfile,ite_eq_left (show W=W-1+1 by omega)]
    · rw [ite_eq_right edge]

/-- The initial row with black cells at sites `-4` and `4`. -/
def endpointLeft (p : Int) : Bool := p == -4 || p == 4
/-- The initial row with one black cell at site `5`. -/
def endpointRight (p : Int) : Bool := p == 5

theorem endpoint_prefix :
    (endpointLeft (-4) = true ∧ ∀ p, p < -4 → endpointLeft p = false) ∧
    (endpointRight 5 = true ∧ ∀ p, p < 5 → endpointRight p = false) ∧
    (∀ t : Fin 8, evol endpointLeft t.val 0=evol endpointRight t.val 0) ∧
    evol endpointLeft 8 0 ≠ evol endpointRight 8 0 := by
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, by decide +kernel, by decide +kernel⟩
  · intro p before
    simp [endpointLeft,show p ≠ -4 by omega,show p ≠ 4 by omega]
  · intro p before
    simp [endpointRight,show p ≠ 5 by omega]

end Ruliology.CellularAutomata.Rule30SharpConstantRuns
