module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenCarpet
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenFront

/-! Any fixed deficit from doubling is eventually too small for two adjacent
periodic windows on a single-seed Rule 30 west, whatever drives the east. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenWindow

open Ruliology.CellularAutomata.Rule30EffectiveCyclicStrips (History Law Match leftEnd)
open Carpet (West Window)

def moving (h : History) (t : Nat) (i : Int) := h t (i - t)

theorem movingWest {h : History} (law : West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i = 0)) :
    Rule30DrivenWest.West (moving h) := by
  have step (t : Nat) (i : Int) (hi : i ≤ (t : Int) + 1) :
      moving h (t+1) i = Ruliology.CellularAutomata.Rule30Jen.rule
        (moving h t (i-2)) (moving h t (i-1)) (moving h t i) := by
    unfold moving
    rw [law _ _ (by omega)]
    congr 1 <;> congr 1 <;> omega
  have dark (t : Nat) : ∀ i : Int, i < 0 → moving h t i = false := by
    induction t with
    | zero => intro i hi; simpa [moving, show i ≠ 0 by omega] using seed i (by omega)
    | succ t ih =>
      intro i hi
      rw [step _ _ (by omega), ih _ (by omega), ih _ (by omega), ih i hi]
      rfl
  refine ⟨step, dark, ?_⟩
  intro t
  induction t with
  | zero => simpa [moving] using seed 0 (by omega)
  | succ t ih =>
    rw [step _ _ (by omega), dark _ _ (by decide), dark _ _ (by decide), ih]
    rfl

private theorem reach_mono {i j : Nat} (le : i ≤ j) : Rule30DrivenWest.reach i ≤ Rule30DrivenWest.reach j :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) le))

private theorem threshold_mono {i j : Nat} (le : i ≤ j) :
    Rule30DrivenWest.DrivenFront.threshold i ≤ Rule30DrivenWest.DrivenFront.threshold j :=
  Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add_right (reach_mono le) 2)
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ le))) 1

/-- For Q = 4^p, use k = ceil((M+Q+2)/2) restoration steps. At
    n = pQ+k the strip needs k+threshold(n) ticks and reaches depth
    reach(n)+3. The latter must be at most a+1−Q for the carpet to cover it. -/
def margin_deadline (p M : Nat) : Nat :=
  let Q := 2^(2*p)
  let k := (M+Q+3)/2
  let n := p*Q+k
  max (k + Rule30DrivenWest.DrivenFront.threshold n) (Rule30DrivenWest.reach n + Q + 2)

/-- The same numerical deadline works for every eastern history. -/
theorem window_margin_at {h : History} (law : West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i = 0))
    (p M : Nat) (hp : 0 < p) (a b : Nat) (old : margin_deadline p M ≤ a)
    (east : Window h 1 a b p) (centre : Window h 0 a b p) : b+M < 2*a := by
  let Q := 2^(2*p)
  let k := (M+Q+3)/2
  let n := p*Q+k
  change max (k+Rule30DrivenWest.DrivenFront.threshold n) (Rule30DrivenWest.reach n+Q+2) ≤ a at old
  apply Classical.byContradiction
  intro short
  obtain ⟨q,hq,size,y,ly,sy,ty,agree⟩ := Carpet.periodic_carpet law hp east centre
  change q ≤ Q at size
  have prod := Nat.mul_le_mul_left p size
  have le : p*q+k ≤ n := Nat.add_le_add_right prod k
  have ready := threshold_mono le
  have reaches := reach_mono le
  apply Rule30DrivenWest.DrivenFront.no_cyclic_strip (movingWest law seed) q (p*q) k a
    hq (Nat.mul_pos hp hq) (by omega) y ly sy ty
  intro i lo hi
  apply agree i
  · unfold leftEnd at lo
    have : M+Q+2 ≤ 2*k := by dsimp [k]; omega
    omega
  · change i ≤ (a:Int)+1-(Q:Nat)
    omega

theorem window_margin {h : History} (law : West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i = 0))
    (p M : Nat) (hp : 0 < p) :
    ∃ N, ∀ a b, N ≤ a → Window h 1 a b p → Window h 0 a b p →
      b + M < 2*a := ⟨margin_deadline p M, window_margin_at law seed p M hp⟩
/-- The same conclusion holds for the information the centre actually reads.
Writing the masked bit into the eastern neighbour leaves every western update valid. -/
theorem masked_window_margin_at {h : History} (law : West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i = 0))
    (p M : Nat) (hp : 0 < p) :
    ∀ a b, margin_deadline p M ≤ a → Window h 0 a b p →
      (∀ t, a ≤ t → t+p < b → (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) →
      b + M < 2*a := by
  let g : History := fun t i => if i ≤ 0 then h t i else h t 0 || h t 1
  have gw : West g := by
    intro t i hi
    by_cases hz : i = 0
    · subst i
      simp [g, law t 0 (by decide), Ruliology.CellularAutomata.Rule30Jen.rule]
    · have right : i+1 ≤ 0 := by omega
      have left : i-1 ≤ 0 := by omega
      simpa [g, hi, right, left] using law t i hi
  have bound := window_margin_at gw (by intro i hi; simpa [g, hi] using seed i hi) p M hp
  exact fun a b old centre aux => bound a b old
    (by simpa [Carpet.Window, g] using aux) (by simpa [Carpet.Window, g] using centre)

theorem masked_window_margin {h : History} (law : West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i = 0))
    (p M : Nat) (hp : 0 < p) :
    ∃ N, ∀ a b, N ≤ a → Window h 0 a b p →
      (∀ t, a ≤ t → t+p < b → (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) →
      b + M < 2*a := ⟨margin_deadline p M, masked_window_margin_at law seed p M hp⟩

open Ruliology.CellularAutomata.Rule30Jen (cell)

/-- Ordinary singleton Rule 30: a shared period of c and c OR e on [a,b)
    is subject to the uniform deadline. -/
theorem free_masked_margin (p M : Nat) (hp : 0 < p) :
    ∀ a b, margin_deadline p M ≤ a → Window cell 0 a b p →
      (∀ t, a ≤ t → t+p < b → (cell (t+p) 0 || cell (t+p) 1) = (cell t 0 || cell t 1)) →
      b+M < 2*a := masked_window_margin_at (fun _ _ _ => rfl) (fun _ _ => rfl) p M hp

/-- The p-dependent constant in the iterated logarithm bound. -/
def period_offset (p : Nat) : Nat :=
  let Q := 2^(2*p)
  p*Q+(Q+3)/2+3

/-- Margin 2s is available at age 2^(2^(s+period_offset(p))). -/
theorem margin_deadline_dyadic (p s : Nat) (hp : 0 < p) :
    margin_deadline p (2*s) ≤ 2^(2^(s+period_offset p)) := by
  let Q := 2^(2*p)
  let k := (2*s+Q+3)/2
  let n := p*Q+k
  let Z := 2*2^n
  let R := 2^Z
  have eK : k = s+(Q+3)/2 := by dsimp only [k]; omega
  have eN : s+period_offset p = n+3 := by
    change s+(p*Q+(Q+3)/2+3) = p*Q+k+3
    omega
  have eZ : 2^(n+1) = Z := by simp [Z,Nat.pow_succ,Nat.mul_comm]
  have eR : 2^(2^(n+3)) = R^4 := by
    change 2^(2^(n+3)) = (2^Z)^4
    rw [← Nat.pow_mul, Nat.pow_add]
    congr 1
    change 2^n*8 = (2*(2^n))*4
    omega
  have Qn : Q ≤ n := by
    have := Nat.le_mul_of_pos_left Q hp
    dsimp only [n]; omega
  have kn : k ≤ n := Nat.le_add_left _ _
  have nZ : n ≤ Z := by
    have := @Nat.lt_two_pow_self n
    dsimp only [Z]; omega
  have ZR : Z < R := @Nat.lt_two_pow_self Z
  have R2 : 2 ≤ R := by
    have := Nat.two_pow_pos n
    dsimp only [Z] at ZR; omega
  have square : 2*R ≤ R^2 := by
    simpa [Nat.pow_succ] using Nat.mul_le_mul_right R R2
  have first : k+1+(R+2)*Z ≤ (R+2)*(Z+1) := by
    rw [Nat.mul_succ]; omega
  have second : R+Q+2 ≤ (R+2)*(Z+1) := by
    have pos := Nat.two_pow_pos n
    have lower : (R+2)*2 ≤ (R+2)*(Z+1) :=
      Nat.mul_le_mul_left _ (by dsimp only [Z]; omega)
    omega
  have factors := Nat.mul_le_mul (show R+2 ≤ R^2 by omega) (show Z+1 ≤ R^2 by omega)
  have quartic : R^2*R^2 = R^4 := (Nat.pow_add R 2 2).symm
  change max (k+(1+(R+2)*2^(n+1))) (R+Q+2) ≤ _
  rw [eN,eR,eZ]
  rw [quartic] at factors
  exact Nat.le_trans (Nat.max_le.mpr ⟨by omega, second⟩) factors

/-- For a fixed period, the deficit is at least twice floor(log₂ log₂ a)
    up to an additive p-dependent constant. Both logarithms are floored. -/
theorem masked_margin_loglog {h : History} (law : West h)
    (seed : ∀ i ≤ (0 : Int), h 0 i = decide (i = 0))
    {p a b : Nat} (hp : 0 < p) (large : period_offset p ≤ Nat.log2 (Nat.log2 a))
    (ha : 2 ≤ a) (centre : Window h 0 a b p)
    (aux : ∀ t, a ≤ t → t+p < b → (h (t+p) 0 || h (t+p) 1) = (h t 0 || h t 1)) :
    b+2*(Nat.log2 (Nat.log2 a)-period_offset p) < 2*a := by
  let s := Nat.log2 (Nat.log2 a)-period_offset p
  have logpos : 0 < Nat.log2 a := (Nat.le_log2 (by omega)).2 (show 2^1 ≤ a by omega)
  have power1 : 2^Nat.log2 a ≤ a := (Nat.le_log2 (by omega)).1 (Nat.le_refl _)
  have power2 : 2^Nat.log2 (Nat.log2 a) ≤ Nat.log2 a :=
    (Nat.le_log2 (by omega)).1 (Nat.le_refl _)
  have bound := margin_deadline_dyadic p s hp
  have phase : s+period_offset p = Nat.log2 (Nat.log2 a) := Nat.sub_add_cancel large
  rw [phase] at bound
  exact masked_window_margin_at law seed p (2*s) hp a b
    (Nat.le_trans bound (Nat.le_trans (Nat.pow_le_pow_right (by decide) power2) power1)) centre aux

theorem free_masked_margin_loglog {p a b : Nat} (hp : 0 < p)
    (large : period_offset p ≤ Nat.log2 (Nat.log2 a)) (ha : 2 ≤ a)
    (centre : Window cell 0 a b p)
    (aux : ∀ t, a ≤ t → t+p < b → (cell (t+p) 0 || cell (t+p) 1) = (cell t 0 || cell t 1)) :
    b+2*(Nat.log2 (Nat.log2 a)-period_offset p) < 2*a :=
  masked_margin_loglog (fun _ _ _ => rfl) (fun _ _ => rfl) hp large ha centre aux

/-- In ordinary Rule 30, if the centre is periodic on a sufficiently late,
near-doubling window, its eastern neighbour breaks that period at a white
phase within the same window. This only assumes local centre periodicity. -/
theorem free_white_phase_break (p M a b : Nat) (hp : 0 < p)
    (old : margin_deadline p M ≤ a) (long : 2*a ≤ b+M)
    (centre : Carpet.Window cell 0 a b p) :
    ∃ t, a ≤ t ∧ t+p < b ∧ cell t 0 = false ∧ cell (t+p) 1 ≠ cell t 1 := by
  apply Classical.byContradiction
  intro none
  have masked (t : Nat) (lo : a ≤ t) (hi : t+p < b) :
      (cell (t+p) 0 || cell (t+p) 1) = (cell t 0 || cell t 1) := by
    rw [centre t lo hi]
    cases c : cell t 0 with
    | true => rfl
    | false =>
      have agree : cell (t+p) 1 = cell t 1 := Classical.byContradiction
        (fun differ => none ⟨t, lo, hi, c, differ⟩)
      rw [agree]
  have := free_masked_margin p M hp a b old centre masked
  omega

end Ruliology.CellularAutomata.Rule30DrivenWindow
