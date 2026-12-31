module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30CoincidentForks
public import Ruliology.CellularAutomata.Rule30CurtisHedlundShift
public import Ruliology.CellularAutomata.Rule30DrivenRightCode
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate
public import Ruliology.CellularAutomata.Rule30Certificates.EastChannelCapacity

/-!
# The influence of the cell third from the right, and the east boundary

Both results hold for every row, with no assumption on its period or support.

* `fareast_inf_Nm2_exact_physical`: for every `N ≥ 2`, flipping the cell `N - 2` changes the center at
  tick `N` for `(2 N - 1) 2 ^ (N + 1)` of the `2 ^ (2 N + 1)` rows on `[-N, N]`, so the influence of this
  cell is `(2 N - 1) 2 ^ (-N)`. The influences of the cells `-N`, `N` and `N - 1` are `1`, `2 ^ (-N)` and
  `2 ^ (-N)` (`Rule30ChiralConeCircuits`, `Rule30CoincidentForks`, `Rule30ConeNoiseStability`). The flip is
  followed through 28 states whose integer transfer operator `A` satisfies `A ^ 2 (A - 2) ^ 2 r = 0` on the
  read-out vector `r` (`Rule30Certificates/EastChannelCapacity`). A count over the left cells, from
  `Rule30CoincidentForks.westFirstDiff_march`, carries this over to rows.
* `east_boundary_determines_center_column`: the symbols `eastSym X t`, from the two cells `t` and `t + 1`
  at tick `t`, depend on the right half only, and together with the cells at or left of the center they
  determine the center column. This is `Rule30DrivenRightCode.output_eq_of_code` for rows on the whole line.

`Rule30EastEdgeInfluence` continues the influences to the cells `N - 3` and `N - 4`. How many words the
center can show beside a fixed left half is bounded in `Rule30FixedLeftWords`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EastChannelCapacity

open Rule30Jen (rule)
open Rule30Realization (evol)
open Rule30CoincidentForks (IsR30 westFirstDiff westFirstDiff_march)
open Rule30CurtisHedlundShift (flipSite)
open Rule30EvasivenessCertificate (evol_cone)
open Data

/-! ## The east boundary -/

/-- `Rule30Realization.evol x` satisfies `Rule30CoincidentForks.IsR30` for every `x : Int → Bool`. -/
theorem evol_isR30 (x : Int → Bool) : IsR30 (evol x) := by
  intro t p
  rfl

/-- 3-symbol diagonal boundary `s_t ∈ {0, 1, 2}`:
    `2` iff `X t t = true`, `1` iff `X t t = false ∧ X t (t + 1) = true`, `0` otherwise. -/
def eastSym (X : Nat → Int → Bool) (t : Nat) : Nat :=
  if X t (t : Int) then 2
  else if X t ((t : Int) + 1) then 1
  else 0

theorem eastSym_lt_3 (X : Nat → Int → Bool) (t : Nat) : eastSym X t < 3 := by
  unfold eastSym
  split
  · omega
  · split <;> omega

theorem eastSym_eq_iff_bits {X Y : Nat → Int → Bool} {t : Nat}
    (h : eastSym X t = eastSym Y t) :
    X t (t : Int) = Y t (t : Int) ∧
    (X t (t : Int) || X t ((t : Int) + 1)) = (Y t (t : Int) || Y t ((t : Int) + 1)) := by
  unfold eastSym at h
  cases hx0 : X t (t : Int) <;> cases hx1 : X t ((t : Int) + 1) <;>
    cases hy0 : Y t (t : Int) <;> cases hy1 : Y t ((t : Int) + 1) <;>
    simp_all

/-- Light-cone agreement: agreement on `[a, b]` at `t = 0` propagates to `[a + t, b - t]` at time `t`. -/
theorem r30_lightcone_agree {X Y : Nat → Int → Bool} (hX : IsR30 X) (hY : IsR30 Y)
    (a b : Int) (h0 : ∀ x, a ≤ x → x ≤ b → X 0 x = Y 0 x) :
    ∀ (t : Nat) (x : Int), a + (t : Int) ≤ x → x + (t : Int) ≤ b → X t x = Y t x := by
  intro t
  induction t with
  | zero =>
    intro x ha hb
    exact h0 x (by omega) (by omega)
  | succ t ih =>
    intro x ha hb
    rw [hX t x, hY t x]
    rw [ih (x - 1) (by omega) (by omega),
        ih x (by omega) (by omega),
        ih (x + 1) (by omega) (by omega)]

/-- Autonomy of `eastSym`: `eastSym X t` depends only on `X 0 0 .. X 0 (2 * t + 1)`. -/
theorem eastSym_autonomous {X Y : Nat → Int → Bool} (hX : IsR30 X) (hY : IsR30 Y) (t : Nat)
    (h0 : ∀ (j : Nat), j ≤ 2 * t + 1 → X 0 (j : Int) = Y 0 (j : Int)) :
    eastSym X t = eastSym Y t := by
  have hcone := r30_lightcone_agree hX hY 0 ((2 * t + 1 : Nat) : Int)
    (fun x ha hb => by
      have hx : ∃ j : Nat, (j : Int) = x := ⟨x.toNat, by omega⟩
      obtain ⟨j, rfl⟩ := hx
      exact h0 j (by omega))
  unfold eastSym
  rw [hcone t (t : Int) (by omega) (by omega),
      hcone t ((t : Int) + 1) (by omega) (by omega)]

private theorem run_eq_isR30 {X : Nat → Int → Bool} (hX : IsR30 X) :
    ∀ k j : Nat, Rule30DrivenRightCode.run (fun t => X t (-1)) (fun i => X 0 (i : Int)) k j = X k (j : Int)
  | 0, _ => rfl
  | k + 1, j => by
    cases j with
    | zero =>
      show Rule30DrivenRightCode.step (X k (-1)) (Rule30DrivenRightCode.run _ _ k) 0 = X (k + 1) 0
      rw [Rule30DrivenRightCode.step, run_eq_isR30 hX k 0, run_eq_isR30 hX k 1, hX k 0]
      rfl
    | succ j =>
      show Rule30DrivenRightCode.step (X k (-1)) (Rule30DrivenRightCode.run _ _ k) (j + 1) =
        X (k + 1) ((j + 1 : Nat) : Int)
      rw [Rule30DrivenRightCode.step, run_eq_isR30 hX k j, run_eq_isR30 hX k (j + 1),
          run_eq_isR30 hX k (j + 2), hX k ((j + 1 : Nat) : Int)]
      have h1 : ((j + 1 : Nat) : Int) - 1 = (j : Int) := by omega
      have h2 : ((j + 1 : Nat) : Int) + 1 = ((j + 2 : Nat) : Int) := by omega
      rw [h1, h2]; rfl

private theorem drivenCode_eq_eastBits {X : Nat → Int → Bool} (hX : IsR30 X) (k : Nat) :
    Rule30DrivenRightCode.code (fun i => X 0 (i : Int)) (2 * k) = X k (k : Int) ∧
    Rule30DrivenRightCode.code (fun i => X 0 (i : Int)) (2 * k + 1) =
      (X k (k : Int) || X k ((k : Int) + 1)) := by
  rw [Rule30DrivenRightCode.code_even, Rule30DrivenRightCode.code_odd]
  unfold Rule30DrivenRightCode.G Rule30DrivenRightCode.A
  have h0 := Rule30DrivenRightCode.run_indep Rule30DrivenRightCode.zero
    (fun t => X t (-1)) (fun i => X 0 (i : Int)) k k (Nat.le_refl k)
  have h1 := Rule30DrivenRightCode.run_indep Rule30DrivenRightCode.zero
    (fun t => X t (-1)) (fun i => X 0 (i : Int)) k (k + 1) (by omega)
  rw [h0, h1, run_eq_isR30 hX k k, run_eq_isR30 hX k (k + 1)]
  exact ⟨rfl, by rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]⟩

private theorem run_congr_driver (u v f : Nat → Bool) :
    ∀ k j : Nat, (∀ s, s < k → u s = v s) →
      Rule30DrivenRightCode.run u f k j = Rule30DrivenRightCode.run v f k j
  | 0, _, _ => rfl
  | k + 1, j, h => by
    cases j with
    | zero =>
      show Rule30DrivenRightCode.step (u k) (Rule30DrivenRightCode.run u f k) 0 =
        Rule30DrivenRightCode.step (v k) (Rule30DrivenRightCode.run v f k) 0
      rw [Rule30DrivenRightCode.step, Rule30DrivenRightCode.step, h k (by omega),
          run_congr_driver u v f k 0 (fun s hs => h s (by omega)),
          run_congr_driver u v f k 1 (fun s hs => h s (by omega))]
    | succ j =>
      show Rule30DrivenRightCode.step (u k) (Rule30DrivenRightCode.run u f k) (j + 1) =
        Rule30DrivenRightCode.step (v k) (Rule30DrivenRightCode.run v f k) (j + 1)
      rw [Rule30DrivenRightCode.step, Rule30DrivenRightCode.step,
          run_congr_driver u v f k j (fun s hs => h s (by omega)),
          run_congr_driver u v f k (j + 1) (fun s hs => h s (by omega)),
          run_congr_driver u v f k (j + 2) (fun s hs => h s (by omega))]

/-- Autonomous 3-symbol East-to-Center boundary factorization on every `IsR30 X`, derived from
    `Rule30DrivenRightCode.output_eq_of_code`:
    1. `eastSym X t` depends only on `X 0 0 .. X 0 (2 * t + 1)`,
    2. for every `N`, the center column `X 0 0 .. X N 0` is uniquely determined by West+Center
       at `t = 0` together with `(eastSym X t)_{2t+1 ≤ N}` (and `X (N/2) (N/2)` for even `N`). -/
theorem east_boundary_determines_center_column {X Y : Nat → Int → Bool}
    (hX : IsR30 X) (hY : IsR30 Y) :
    (∀ t, (∀ j : Nat, j ≤ 2 * t + 1 → X 0 (j : Int) = Y 0 (j : Int)) → eastSym X t = eastSym Y t) ∧
    (∀ N,
      (∀ x : Int, x ≤ 0 → X 0 x = Y 0 x) →
      (∀ t : Nat, 2 * t + 1 ≤ N → eastSym X t = eastSym Y t) →
      (∀ t : Nat, 2 * t = N → X t (t : Int) = Y t (t : Int)) →
      ∀ t, t ≤ N → X t 0 = Y t 0) := by
  refine ⟨fun t h0 => eastSym_autonomous hX hY t h0, fun N hW hB hEven => ?_⟩
  have hcode : ∀ n, n < N + 1 →
      Rule30DrivenRightCode.code (fun i => X 0 (i : Int)) n =
      Rule30DrivenRightCode.code (fun i => Y 0 (i : Int)) n := by
    intro n hn
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hev | hodd
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      rw [(drivenCode_eq_eastBits hX k).1, (drivenCode_eq_eastBits hY k).1]
      by_cases hlt : 2 * k + 1 ≤ N
      · exact (eastSym_eq_iff_bits (hB k hlt)).1
      · exact hEven k (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [(drivenCode_eq_eastBits hX k).2, (drivenCode_eq_eastBits hY k).2]
      exact (eastSym_eq_iff_bits (hB k (by omega))).2
  have hleft : ∀ t, t ≤ N → ∀ s, s ≤ t → ∀ x : Int, x ≤ 0 → X s x = Y s x := by
    intro t
    induction t with
    | zero =>
      intro _ s hs x hx
      have hs0 : s = 0 := by omega
      subst hs0
      exact hW x hx
    | succ t ih =>
      intro ht s hs x hx
      by_cases hst : s ≤ t
      · exact ih (by omega) s hst x hx
      · have hs' : s = t + 1 := by omega
        subst hs'
        by_cases hx0 : x = 0
        · subst hx0
          have hdrv : ∀ r, r < t + 1 → X r (-1) = Y r (-1) := fun r hr =>
            ih (by omega) r (by omega) (-1) (by omega)
          have h1 := run_eq_isR30 hX (t + 1) 0
          have h2 := run_eq_isR30 hY (t + 1) 0
          have h3 := run_congr_driver (fun r => X r (-1)) (fun r => Y r (-1))
            (fun i => Y 0 (i : Int)) (t + 1) 0 hdrv
          have h4 := Rule30DrivenRightCode.output_eq_of_code (fun r => X r (-1))
            (fun i => X 0 (i : Int)) (fun i => Y 0 (i : Int)) (N + 1) hcode (t + 1) (by omega)
          exact h1.symm.trans (h4.trans (h3.trans h2))
        · rw [hX t x, hY t x]
          rw [ih (by omega) t (Nat.le_refl t) (x - 1) (by omega),
              ih (by omega) t (Nat.le_refl t) x (by omega),
              ih (by omega) t (Nat.le_refl t) (x + 1) (by omega)]
  exact fun t ht => hleft t ht t (Nat.le_refl t) 0 (Int.le_refl 0)

/-! ## The influence of the cell third from the right -/

/-- Scaled Markov sequence `cSeq N = ∑_{s ∈ {16..19}} (A_2^N r)(s) = 4^(N + 1) * Inf_{+(N-2)}(F_N)`. -/
def cSeq (N : Nat) : Int :=
  let v := applyA2Iter N rVec
  v 16 + v 17 + v 18 + v 19

private theorem applyA2_add (u v : Nat → Int) (s : Nat) :
    applyA2 (fun x => u x + v x) s = applyA2 u s + applyA2 v s := by
  dsimp only [applyA2]; omega

private theorem applyA2_sub (u v : Nat → Int) (s : Nat) :
    applyA2 (fun x => u x - v x) s = applyA2 u s - applyA2 v s := by
  dsimp only [applyA2]; omega

private theorem applyA2_mul (c : Int) (v : Nat → Int) (s : Nat) :
    applyA2 (fun x => c * v x) s = c * applyA2 v s := by
  unfold applyA2; rw [Int.mul_add, Int.mul_add, Int.mul_add]

private theorem applyA2_congr (u v : Nat → Int) (h : ∀ s, s < 32 → u s = v s) :
    ∀ s, s < 32 → applyA2 u s = applyA2 v s := by
  intro s hs
  have hlt := List.all_eq_true.mp m2Step_bits_lt_32 s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  unfold applyA2
  rw [h _ hlt.1.1.1, h _ hlt.1.1.2, h _ hlt.1.2, h _ hlt.2]

private theorem applyA2Tab_spec (v : Nat → Int) (tab : List Int)
    (htab : ∀ s, s < 32 → tab.getD s 0 = v s) :
    ∀ s, s < 32 → (applyA2Tab tab).getD s 0 = applyA2 v s := by
  intro s hs
  have hlt := List.all_eq_true.mp m2Step_bits_lt_32 s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
  unfold applyA2Tab applyA2
  have hget : ((List.range 32).map (fun x =>
      tab.getD (m2Step x 0 0) 0 + tab.getD (m2Step x 0 1) 0 +
      tab.getD (m2Step x 1 0) 0 + tab.getD (m2Step x 1 1) 0)).getD s 0 =
      tab.getD (m2Step s 0 0) 0 + tab.getD (m2Step s 0 1) 0 +
      tab.getD (m2Step s 1 0) 0 + tab.getD (m2Step s 1 1) 0 := by
    rw [List.getD_eq_getElem?_getD]; simp [hs]
  rw [hget, htab _ hlt.1.1.1, htab _ hlt.1.1.2, htab _ hlt.1.2, htab _ hlt.2]

private theorem applyA2_rec_zero (s : Nat) (hs : s < 32) :
    applyA2Iter 4 rVec s - 4 * applyA2Iter 3 rVec s + 4 * applyA2Iter 2 rVec s = 0 := by
  have hr0 : ∀ x, x < 32 → rVecTab.getD x 0 = rVec x := by
    intro x hx; unfold rVecTab; rw [List.getD_eq_getElem?_getD]; simp [hx]
  have hr1 : ∀ x, x < 32 → a1Tab.getD x 0 = applyA2Iter 1 rVec x := applyA2Tab_spec _ _ hr0
  have hr2 : ∀ x, x < 32 → a2Tab.getD x 0 = applyA2Iter 2 rVec x := applyA2Tab_spec _ _ hr1
  have hr3 : ∀ x, x < 32 → a3Tab.getD x 0 = applyA2Iter 3 rVec x := applyA2Tab_spec _ _ hr2
  have hr4 : ∀ x, x < 32 → a4Tab.getD x 0 = applyA2Iter 4 rVec x := applyA2Tab_spec _ _ hr3
  have h0 := beq_iff_eq.mp (List.all_eq_true.mp checkA2AnnihilatorTab_true s (List.mem_range.mpr hs))
  rw [hr4 s hs, hr3 s hs, hr2 s hs] at h0
  exact h0

private theorem applyA2Iter_rec_all :
    ∀ k s, s < 32 →
      applyA2Iter (k + 4) rVec s =
        4 * applyA2Iter (k + 3) rVec s - 4 * applyA2Iter (k + 2) rVec s
  | 0, s, hs => by have h := applyA2_rec_zero s hs; simp only [Nat.zero_add]; omega
  | k + 1, s, hs => by
    have h1 : applyA2Iter (k + 1 + 4) rVec s = applyA2 (applyA2Iter (k + 4) rVec) s := rfl
    rw [h1, applyA2_congr _ _ (applyA2Iter_rec_all k) s hs, applyA2_sub, applyA2_mul, applyA2_mul]
    rfl

private theorem cSeq_rec : ∀ n, 2 ≤ n → cSeq (n + 2) = 4 * cSeq (n + 1) - 4 * cSeq n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  dsimp only [cSeq]
  rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega]
  have h16 := applyA2Iter_rec_all k 16 (by omega)
  have h17 := applyA2Iter_rec_all k 17 (by omega)
  have h18 := applyA2Iter_rec_all k 18 (by omega)
  have h19 := applyA2Iter_rec_all k 19 (by omega)
  omega

private theorem cSeq_2 : cSeq 2 = 48 := by decide +kernel
private theorem cSeq_3 : cSeq 3 = 160 := by decide +kernel

/-- Exact closed form `cSeq N = 4 * 2 ^ N * (2 * N - 1)` for all `N ≥ 2`. -/
theorem cSeq_closed_form : ∀ N : Nat, 2 ≤ N → cSeq N = 4 * ((2 ^ N : Nat) : Int) * (2 * (N : Int) - 1) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hN
    cases N with
    | zero => omega
    | succ N1 =>
      cases N1 with
      | zero => omega
      | succ N2 =>
        cases N2 with
        | zero => exact cSeq_2
        | succ N3 =>
          cases N3 with
          | zero => exact cSeq_3
          | succ m =>
            have hrec := cSeq_rec (m + 2) (by omega)
            have ih1 := ih (m + 3) (by omega) (by omega)
            have ih0 := ih (m + 2) (by omega) (by omega)
            rw [show m + 1 + 1 + 1 + 1 = m + 2 + 2 by omega, hrec,
                show m + 2 + 1 = m + 3 by omega, ih1, ih0]
            have hp1 : ((2 ^ (m + 3) : Nat) : Int) = 2 * ((2 ^ (m + 2) : Nat) : Int) := by
              rw [Nat.pow_succ]; omega
            have hp2 : ((2 ^ (m + 2 + 2) : Nat) : Int) = 4 * ((2 ^ (m + 2) : Nat) : Int) := by
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            rw [hp1, hp2]
            generalize ((2 ^ (m + 2) : Nat) : Int) = P
            have hm : ((m + 3 : Nat) : Int) = ((m + 2 : Nat) : Int) + 1 := by omega
            have hm2 : ((m + 2 + 2 : Nat) : Int) = ((m + 2 : Nat) : Int) + 2 := by omega
            rw [hm, hm2]
            generalize ((m + 2 : Nat) : Int) = M
            have hA : 4 * (4 * (2 * P) * (2 * (M + 1) - 1)) = 16 * P * (2 * (2 * M + 1)) := by
              rw [show 2 * (M + 1) - 1 = 2 * M + 1 by omega]
              rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm 2 P, ← Int.mul_assoc 4 4]
              rfl
            have hB : 4 * (4 * P * (2 * M - 1)) = 16 * P * (2 * M - 1) := by
              rw [← Int.mul_assoc 4 (4 * P), ← Int.mul_assoc 4 4 P]; rfl
            rw [hA, hB, ← Int.mul_sub,
                show 2 * (2 * M + 1) - (2 * M - 1) = 2 * (M + 2) - 1 by omega,
                show 4 * (4 * P) = 16 * P by omega]

/-- Decode a `(2 * N + 1)`-bit word `w < 2 ^ (2 * N + 1)` into an initial configuration on `[-N, N]`
    (white outside `[-N, N]`). -/
def cfgOfBits (N w : Nat) : Int → Bool :=
  fun p => if -(N : Int) ≤ p ∧ p ≤ (N : Int) then w.testBit (p + (N : Int)).toNat else false

/-- Exact count of `2 ^ (2 * N + 1)` initial configurations on `[-N, N]` for which flipping site
    `+(N - 2)` flips the center cell `evol x N 0`. -/
def infCountNm2 (N : Nat) : Nat :=
  ((List.range (2 ^ (2 * N + 1))).filter
    (fun w => decide (evol (cfgOfBits N w) N 0 ≠ evol (flipSite ((N : Int) - 2) (cfgOfBits N w)) N 0))).length

/-- Coupled 5-bit state `(d0, d1, d2, x1, x2) < 32` along the eastern boundary of the backward cone
    of `(N, 0)` when comparing `x` against `flipSite (N - 2) x`. -/
def stateM2 (x : Int → Bool) (N t : Nat) : Nat :=
  let y := flipSite ((N : Int) - 2) x
  let d0 := (evol x t ((N : Int) - (t : Int) - 2) ^^ evol y t ((N : Int) - (t : Int) - 2)).toNat
  let d1 := (evol x t ((N : Int) - (t : Int) - 1) ^^ evol y t ((N : Int) - (t : Int) - 1)).toNat
  let d2 := (evol x t ((N : Int) - (t : Int))     ^^ evol y t ((N : Int) - (t : Int))).toNat
  let x1 := (evol x t ((N : Int) - (t : Int) - 1)).toNat
  let x2 := (evol x t ((N : Int) - (t : Int))).toNat
  (d0 <<< 4) ||| (d1 <<< 3) ||| (d2 <<< 2) ||| (x1 <<< 1) ||| x2

private theorem flipSite_left_agree (x : Int → Bool) (N : Nat) :
    ∀ (t : Nat) (p : Int), p < (N : Int) - (t : Int) - 2 →
      evol x t p = evol (flipSite ((N : Int) - 2) x) t p
  | 0, p, hp => by
    dsimp only [evol, flipSite]; simp [show p ≠ (N : Int) - 2 by omega]
  | t + 1, p, hp => by
    rw [evol_isR30 x t p, evol_isR30 _ t p,
        flipSite_left_agree x N t (p - 1) (by omega),
        flipSite_left_agree x N t p (by omega),
        flipSite_left_agree x N t (p + 1) (by omega)]

private theorem stateM2_zero (x : Int → Bool) (N : Nat) :
    stateM2 x N 0 = 16 + 2 * (x ((N : Int) - 1)).toNat + (x (N : Int)).toNat := by
  unfold stateM2 evol flipSite
  simp only [Int.ofNat_zero, Int.sub_zero, ↓reduceIte,
    show (N : Int) - 1 ≠ (N : Int) - 2 by omega,
    show (N : Int) ≠ (N : Int) - 2 by omega]
  cases x ((N : Int) - 2) <;> cases x ((N : Int) - 1) <;> cases x (N : Int) <;> decide

private theorem stateM2_step (x : Int → Bool) (N t : Nat) :
    stateM2 x N (t + 1) =
      m2Step (stateM2 x N t)
        (evol x t ((N : Int) - (t : Int) - 3)).toNat
        (evol x t ((N : Int) - (t : Int) - 2)).toNat := by
  let y := flipSite ((N : Int) - 2) x
  have hL4 : evol x t ((N : Int) - (t : Int) - 4) = evol y t ((N : Int) - (t : Int) - 4) :=
    flipSite_left_agree x N t _ (by omega)
  have hL3 : evol x t ((N : Int) - (t : Int) - 3) = evol y t ((N : Int) - (t : Int) - 3) :=
    flipSite_left_agree x N t _ (by omega)
  unfold stateM2 m2Step
  dsimp only
  rw [show (N : Int) - ((t + 1 : Nat) : Int) - 2 = (N : Int) - (t : Int) - 3 by omega,
      show (N : Int) - ((t + 1 : Nat) : Int) - 1 = (N : Int) - (t : Int) - 2 by omega,
      show (N : Int) - ((t + 1 : Nat) : Int) = (N : Int) - (t : Int) - 1 by omega]
  rw [evol_isR30 x t ((N : Int) - (t : Int) - 3),
      evol_isR30 y t ((N : Int) - (t : Int) - 3),
      evol_isR30 x t ((N : Int) - (t : Int) - 2),
      evol_isR30 y t ((N : Int) - (t : Int) - 2),
      evol_isR30 x t ((N : Int) - (t : Int) - 1),
      evol_isR30 y t ((N : Int) - (t : Int) - 1)]
  rw [show (N : Int) - (t : Int) - 3 - 1 = (N : Int) - (t : Int) - 4 by omega,
      show (N : Int) - (t : Int) - 3 + 1 = (N : Int) - (t : Int) - 2 by omega,
      show (N : Int) - (t : Int) - 2 - 1 = (N : Int) - (t : Int) - 3 by omega,
      show (N : Int) - (t : Int) - 2 + 1 = (N : Int) - (t : Int) - 1 by omega,
      show (N : Int) - (t : Int) - 1 - 1 = (N : Int) - (t : Int) - 2 by omega,
      show (N : Int) - (t : Int) - 1 + 1 = (N : Int) - (t : Int) by omega]
  rw [← hL4, ← hL3]
  generalize evol x t ((N : Int) - (t : Int) - 4) = b4
  generalize evol x t ((N : Int) - (t : Int) - 3) = u
  generalize evol x t ((N : Int) - (t : Int) - 2) = x0
  generalize evol y t ((N : Int) - (t : Int) - 2) = y0
  generalize evol x t ((N : Int) - (t : Int) - 1) = x1
  generalize evol y t ((N : Int) - (t : Int) - 1) = y1
  generalize evol x t ((N : Int) - (t : Int)) = x2
  generalize evol y t ((N : Int) - (t : Int)) = y2
  cases b4 <;> cases u <;> cases x0 <;> cases y0 <;> cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> rfl

private theorem rVec_stateM2_N (x : Int → Bool) (N : Nat) :
    rVec (stateM2 x N N) =
      if evol x N 0 ≠ evol (flipSite ((N : Int) - 2) x) N 0 then 1 else 0 := by
  unfold rVec stateM2
  simp only [Int.sub_self]
  generalize evol x N (0 - 2) = a0; generalize evol (flipSite ((N : Int) - 2) x) N (0 - 2) = b0
  generalize evol x N (0 - 1) = a1; generalize evol (flipSite ((N : Int) - 2) x) N (0 - 1) = b1
  generalize evol x N 0 = a2; generalize evol (flipSite ((N : Int) - 2) x) N 0 = b2
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

/-- Sum `g x` over all `2 ^ k` Boolean assignments to the `k` consecutive sites `[a, a + k - 1]`,
    leaving `f` unchanged outside `[a, a + k - 1]`. -/
def sumOverSites : Nat → Int → (Int → Bool) → ((Int → Bool) → Int) → Int
  | 0, _, f, g => g f
  | k + 1, a, f, g =>
    sumOverSites k (a + 1) (fun p => if p = a then false else f p) g +
    sumOverSites k (a + 1) (fun p => if p = a then true else f p) g

private theorem sumOverSites_congr (k : Nat) (a : Int) (f : Int → Bool) (g1 g2 : (Int → Bool) → Int)
    (h : ∀ x, (∀ p : Int, p < a ∨ a + (k : Int) ≤ p → x p = f p) → g1 x = g2 x) :
    sumOverSites k a f g1 = sumOverSites k a f g2 := by
  induction k generalizing a f with
  | zero =>
    exact h f (fun _ _ => rfl)
  | succ k ih =>
    unfold sumOverSites
    congr 1
    · apply ih (a + 1) _
      intro x hx
      apply h x
      intro p hp
      have hp' : p < a + 1 ∨ a + 1 + (k : Int) ≤ p := by omega
      rw [hx p hp']
      simp [show p ≠ a by omega]
    · apply ih (a + 1) _
      intro x hx
      apply h x
      intro p hp
      have hp' : p < a + 1 ∨ a + 1 + (k : Int) ≤ p := by omega
      rw [hx p hp']
      simp [show p ≠ a by omega]

private theorem sumOverSites_add_const (k : Nat) (a : Int) (f : Int → Bool) (g1 g2 : (Int → Bool) → Int) :
    sumOverSites k a f (fun x => g1 x + g2 x) = sumOverSites k a f g1 + sumOverSites k a f g2 := by
  induction k generalizing a f with
  | zero => rfl
  | succ k ih =>
    unfold sumOverSites
    rw [ih, ih]; omega

private theorem sumOverSites_split (k1 k2 : Nat) (a : Int) (f : Int → Bool) (g : (Int → Bool) → Int) :
    sumOverSites (k1 + k2) a f g =
      sumOverSites k1 a f (fun x => sumOverSites k2 (a + (k1 : Int)) x g) := by
  induction k1 generalizing a f with
  | zero => simp [sumOverSites]
  | succ k1 ih =>
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    unfold sumOverSites
    rw [ih (a + 1), ih (a + 1)]
    simp only [show a + 1 + (k1 : Int) = a + ((k1 + 1 : Nat) : Int) by omega]

private theorem sumOverSites_swap (k : Nat) (a c : Int) (hc : a < c) (b : Bool)
    (f : Int → Bool) (g : (Int → Bool) → Int) :
    sumOverSites k c (fun p => if p = a then b else f p) g =
      sumOverSites k c f (fun x => g (fun p => if p = a then b else x p)) := by
  induction k generalizing c f with
  | zero => rfl
  | succ k ih =>
    unfold sumOverSites
    have hsw : ∀ b1 : Bool,
        (fun p => if p = c then b1 else if p = a then b else f p) =
        (fun p => if p = a then b else if p = c then b1 else f p) := by
      intro b1; funext p
      by_cases h1 : p = c
      · subst p; simp [show c ≠ a by omega]
      · simp [h1]
    rw [hsw false, hsw true, ih (c + 1) (by omega), ih (c + 1) (by omega)]

private theorem stateM2_depends_on_right {x y : Int → Bool} (N : Nat) :
    ∀ t : Nat,
      (∀ q : Int, (N : Int) - 2 * (t : Int) - 1 ≤ q → q ≤ (N : Int) → x q = y q) →
      stateM2 x N t = stateM2 y N t
  | 0, h => by
    rw [stateM2_zero, stateM2_zero, h ((N : Int) - 1) (by omega) (by omega), h (N : Int) (by omega) (by omega)]
  | t + 1, h => by
    rw [stateM2_step, stateM2_step,
        stateM2_depends_on_right N t (fun q hq1 hq2 => h q (by omega) hq2),
        evol_cone t x y ((N : Int) - (t : Int) - 3) (fun q hq1 hq2 => h q (by omega) (by omega)),
        evol_cone t x y ((N : Int) - (t : Int) - 2) (fun q hq1 hq2 => h q (by omega) (by omega))]

private theorem bool_pair_sum_eq_applyA2 (s : Nat) (v : Nat → Int)
    (u0 u1 x00 x01 : Bool) (hu : u0 ≠ u1) (hx : x00 ≠ x01) :
    v (m2Step s u0.toNat x00.toNat) + v (m2Step s u1.toNat x00.toNat) +
    (v (m2Step s u0.toNat x01.toNat) + v (m2Step s u1.toNat x01.toNat)) =
    applyA2 v s := by
  unfold applyA2
  cases u0 <;> cases u1 <;> cases x00 <;> cases x01 <;>
    simp_all <;> omega

private theorem left_flip_shifted (x : Int → Bool) (t : Nat) (p : Int) :
    evol (fun q => if q = p - (t : Int) then false else x q) t p ≠
    evol (fun q => if q = p - (t : Int) then true else x q) t p := by
  cases t with
  | zero =>
    simp [evol]
  | succ k =>
    let u : Nat → Int → Bool :=
      fun s q => evol (fun r => if r = p - ((k + 1 : Nat) : Int) then false else x r) s (q + p)
    let v : Nat → Int → Bool :=
      fun s q => evol (fun r => if r = p - ((k + 1 : Nat) : Int) then true else x r) s (q + p)
    have hu : IsR30 u := fun s q => by
      dsimp only [u]; rw [evol_isR30, show q + p - 1 = q - 1 + p by omega, show q + p + 1 = q + 1 + p by omega]
    have hv : IsR30 v := fun s q => by
      dsimp only [v]; rw [evol_isR30, show q + p - 1 = q - 1 + p by omega, show q + p + 1 = q + 1 + p by omega]
    have hcone := r30_lightcone_agree hu hv (-(k : Int)) ((k + 2 : Nat) : Int)
      (fun q ha _ => by dsimp only [u, v, evol]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])
    have hwd0 : westFirstDiff u v 0 k :=
      ⟨fun j hj1 hjk => by dsimp only [u, v, evol]; rw [ite_eq_right (by omega), ite_eq_right (by omega)],
       by dsimp only [u, v, evol]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]; decide⟩
    have hwdK := westFirstDiff_march u v hu hv k k (Nat.le_refl k) hwd0
      (fun i hi => hcone i 0 (by omega) (by omega))
    have hL : u k (-1) ≠ v k (-1) := by simpa using hwdK.2
    have hC : u k 0 = v k 0 := hcone k 0 (by omega) (by omega)
    have hR : u k 1 = v k 1 := hcone k 1 (by omega) (by omega)
    have hres : u (k + 1) 0 ≠ v (k + 1) 0 := by
      rw [hu k 0, hv k 0, show (0 : Int) - 1 = -1 by omega, show (0 : Int) + 1 = 1 by omega, hC, hR]
      intro hrule
      apply hL
      cases h1 : u k (-1) <;> cases h2 : v k (-1) <;> cases h3 : v k 0 <;> cases h4 : v k 1 <;>
        simp_all [rule]
    simpa [u, v] using hres

/-- Left-permutivity Markov induction: summing `v (stateM2 x N t)` over the `2 * t + 2` sites
    `[N - 2t - 1, N]` equals `∑_{s ∈ {16..19}} (A_2^t v)(s)` for every `t` and every `v`. -/
private theorem sumOverSites_stateM2 (N : Nat) :
    ∀ (t : Nat) (v : Nat → Int) (f : Int → Bool),
      sumOverSites (2 * t + 2) ((N : Int) - 2 * (t : Int) - 1) f (fun x => v (stateM2 x N t)) =
        applyA2Iter t v 16 + applyA2Iter t v 17 + applyA2Iter t v 18 + applyA2Iter t v 19
  | 0, v, f => by
    change sumOverSites 2 ((N : Int) - 1) f (fun x => v (stateM2 x N 0)) =
      v 16 + v 17 + v 18 + v 19
    unfold sumOverSites; unfold sumOverSites; unfold sumOverSites
    simp only [stateM2_zero, show (N : Int) - 1 + 1 = (N : Int) by omega]
    simp only [show (N : Int) - 1 ≠ (N : Int) by omega, ↓reduceIte, Bool.toNat_false, Bool.toNat_true,
               Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.reduceAdd]
    omega
  | t + 1, v, f => by
    let a : Int := (N : Int) - 2 * ((t + 1 : Nat) : Int) - 1
    have ha_eq : a + 2 = (N : Int) - 2 * (t : Int) - 1 := by dsimp only [a]; omega
    have hsplit : sumOverSites (2 * (t + 1) + 2) a f (fun x => v (stateM2 x N (t + 1))) =
        sumOverSites (2 * t + 2) (a + 2) f (fun x =>
          let xF := fun p => if p = a + 1 then false else x p
          let xT := fun p => if p = a + 1 then true else x p
          v (stateM2 (fun p => if p = a then false else xF p) N (t + 1)) +
          v (stateM2 (fun p => if p = a then true else xF p) N (t + 1)) +
          (v (stateM2 (fun p => if p = a then false else xT p) N (t + 1)) +
           v (stateM2 (fun p => if p = a then true else xT p) N (t + 1)))) := by
      have h1 := sumOverSites_split 2 (2 * t + 2) a f (fun x => v (stateM2 x N (t + 1)))
      rw [show 2 + (2 * t + 2) = 2 * (t + 1) + 2 by omega] at h1
      have h2 : sumOverSites 2 a f (fun x => sumOverSites (2 * t + 2) (a + (2 : Nat)) x (fun x => v (stateM2 x N (t + 1)))) =
          (sumOverSites (2 * t + 2) (a + 2) (fun p => if p = a + 1 then false else if p = a then false else f p) (fun x => v (stateM2 x N (t + 1))) +
           sumOverSites (2 * t + 2) (a + 2) (fun p => if p = a + 1 then true else if p = a then false else f p) (fun x => v (stateM2 x N (t + 1)))) +
          (sumOverSites (2 * t + 2) (a + 2) (fun p => if p = a + 1 then false else if p = a then true else f p) (fun x => v (stateM2 x N (t + 1))) +
           sumOverSites (2 * t + 2) (a + 2) (fun p => if p = a + 1 then true else if p = a then true else f p) (fun x => v (stateM2 x N (t + 1)))) := rfl
      rw [h1, h2]
      repeat rw [sumOverSites_swap (2 * t + 2) (a + 1) (a + 2) (by omega)]
      repeat rw [sumOverSites_swap (2 * t + 2) a (a + 2) (by omega)]
      rw [← sumOverSites_add_const, ← sumOverSites_add_const, ← sumOverSites_add_const]
      apply sumOverSites_congr
      intro x _
      have hcomm : ∀ b0 b1 : Bool,
          (fun p => if p = a + 1 then b1 else if p = a then b0 else x p) =
          (fun p => if p = a then b0 else if p = a + 1 then b1 else x p) := by
        intro b0 b1; funext p
        by_cases h1 : p = a + 1
        · subst p; simp [show a + 1 ≠ a by omega]
        · simp [h1]
      rw [hcomm false false, hcomm false true, hcomm true false, hcomm true true]
      dsimp only
      omega
    rw [hsplit, ha_eq]
    have hinner : ∀ x : Int → Bool,
        (let xF := fun p => if p = a + 1 then false else x p
         let xT := fun p => if p = a + 1 then true else x p
         v (stateM2 (fun p => if p = a then false else xF p) N (t + 1)) +
         v (stateM2 (fun p => if p = a then true else xF p) N (t + 1)) +
         (v (stateM2 (fun p => if p = a then false else xT p) N (t + 1)) +
          v (stateM2 (fun p => if p = a then true else xT p) N (t + 1)))) =
        applyA2 v (stateM2 x N t) := by
      intro x
      dsimp only
      rw [stateM2_step, stateM2_step, stateM2_step, stateM2_step]
      have hst : ∀ b0 b1 : Bool,
          stateM2 (fun p => if p = a then b0 else if p = a + 1 then b1 else x p) N t =
          stateM2 x N t := by
        intro b0 b1
        apply stateM2_depends_on_right N t
        intro q hq1 _
        have hne1 : q ≠ a := by dsimp only [a]; omega
        have hne2 : q ≠ a + 1 := by dsimp only [a]; omega
        simp [hne1, hne2]
      have hx0_indep : ∀ b0 b1 : Bool,
          evol (fun p => if p = a then b0 else if p = a + 1 then b1 else x p) t ((N : Int) - (t : Int) - 2) =
          evol (fun p => if p = a + 1 then b1 else x p) t ((N : Int) - (t : Int) - 2) := by
        intro b0 b1
        apply evol_cone t _ _ _
        intro q hq1 _
        have hne : q ≠ a := by dsimp only [a]; omega
        simp [hne]
      rw [hst false false, hst true false, hst false true, hst true true,
          hx0_indep false false, hx0_indep true false, hx0_indep false true, hx0_indep true true]
      have huF :
          evol (fun p => if p = a then false else if p = a + 1 then false else x p) t ((N : Int) - (t : Int) - 3) ≠
          evol (fun p => if p = a then true else if p = a + 1 then false else x p) t ((N : Int) - (t : Int) - 3) := by
        have h := left_flip_shifted (fun p => if p = a + 1 then false else x p) t ((N : Int) - (t : Int) - 3)
        rwa [show (N : Int) - (t : Int) - 3 - (t : Int) = a by dsimp only [a]; omega] at h
      have huT :
          evol (fun p => if p = a then false else if p = a + 1 then true else x p) t ((N : Int) - (t : Int) - 3) ≠
          evol (fun p => if p = a then true else if p = a + 1 then true else x p) t ((N : Int) - (t : Int) - 3) := by
        have h := left_flip_shifted (fun p => if p = a + 1 then true else x p) t ((N : Int) - (t : Int) - 3)
        rwa [show (N : Int) - (t : Int) - 3 - (t : Int) = a by dsimp only [a]; omega] at h
      have hx0_ne :
          evol (fun p => if p = a + 1 then false else x p) t ((N : Int) - (t : Int) - 2) ≠
          evol (fun p => if p = a + 1 then true else x p) t ((N : Int) - (t : Int) - 2) := by
        have h := left_flip_shifted x t ((N : Int) - (t : Int) - 2)
        rwa [show (N : Int) - (t : Int) - 2 - (t : Int) = a + 1 by dsimp only [a]; omega] at h
      have hpair : ∀ (u0 u1 : Bool) (xb : Bool), u0 ≠ u1 →
          v (m2Step (stateM2 x N t) u0.toNat xb.toNat) + v (m2Step (stateM2 x N t) u1.toNat xb.toNat) =
          v (m2Step (stateM2 x N t) 0 xb.toNat) + v (m2Step (stateM2 x N t) 1 xb.toNat) := by
        intro u0 u1 xb hne
        cases u0 <;> cases u1 <;> simp_all <;> omega
      rw [hpair _ _ _ huF, hpair _ _ _ huT]
      exact bool_pair_sum_eq_applyA2 (stateM2 x N t) v false true _ _ (by decide) hx0_ne
    rw [sumOverSites_congr _ _ _ _ (fun x => applyA2 v (stateM2 x N t)) (fun x _ => hinner x)]
    have hrec := sumOverSites_stateM2 N t (applyA2 v) f
    have hiter_shift : ∀ (n : Nat) (w : Nat → Int) (s : Nat),
        applyA2Iter n (applyA2 w) s = applyA2Iter (n + 1) w s := by
      intro n
      induction n with
      | zero => intro _ _; rfl
      | succ n ih =>
        intro w s
        change applyA2 (applyA2Iter n (applyA2 w)) s = applyA2 (applyA2Iter (n + 1) w) s
        congr 1; funext x; exact ih w x
    rw [hrec, hiter_shift, hiter_shift, hiter_shift, hiter_shift]

private theorem sumOverSites_eq_range_bits (N : Nat) :
    sumOverSites (2 * N + 1) (-(N : Int)) (fun _ => false)
      (fun x => if evol x N 0 ≠ evol (flipSite ((N : Int) - 2) x) N 0 then (1 : Int) else 0) =
    (infCountNm2 N : Int) := by
  let g : (Int → Bool) → Bool := fun x =>
    decide (evol x N 0 ≠ evol (flipSite ((N : Int) - 2) x) N 0)
  have hgen : ∀ k (a : Int) (base : Int → Bool),
      sumOverSites k a base (fun x => if g x then (1 : Int) else 0) =
      (((List.range (2 ^ k)).filter (fun w =>
        g (fun p => if a ≤ p ∧ p < a + (k : Int) then w.testBit (p - a).toNat else base p))).length : Int) := by
    intro k
    induction k with
    | zero =>
      intro a base
      unfold sumOverSites
      have hfn : (fun p => if a ≤ p ∧ p < a + ((0 : Nat) : Int) then (0 : Nat).testBit (p - a).toNat else base p) = base := by
        funext p
        have hnot : ¬ (a ≤ p ∧ p < a + ((0 : Nat) : Int)) := by omega
        simp only [hnot, ↓reduceIte]
      have hfilt0 : ((List.range (2 ^ 0)).filter (fun w =>
          g (fun p => if a ≤ p ∧ p < a + ((0 : Nat) : Int) then w.testBit (p - a).toNat else base p))) =
          if g base then [0] else [] := by
        simp only [Nat.pow_zero, List.range_one, List.filter_cons, List.filter_nil, hfn]
      rw [hfilt0]
      dsimp only
      cases g base <;> simp
    | succ k ih =>
      intro a base
      unfold sumOverSites
      rw [ih (a + 1), ih (a + 1)]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      -- Split `List.range (2 ^ (k + 1))` into even (`2 * w`, bit 0 = false) and odd (`2 * w + 1`, bit 0 = true)!
      have hsplit_len : ∀ n (P : Nat → Bool),
          ((List.range (2 * n)).filter P).length =
          ((List.range n).filter (fun w => P (2 * w))).length +
          ((List.range n).filter (fun w => P (2 * w + 1))).length := by
        intro n P
        induction n with
        | zero => rfl
        | succ n ihn =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
              List.range_succ, List.range_succ, List.range_succ,
              List.filter_append, List.filter_append, List.filter_append, List.filter_append,
              List.length_append, List.length_append, List.length_append, List.length_append, ihn]
          simp only [List.filter_cons, List.filter_nil]
          cases P (2 * n) <;> cases P (2 * n + 1) <;> simp <;> omega
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by omega, hsplit_len]
      have heven : ∀ w,
          (fun p => if a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) then (2 * w).testBit (p - a).toNat else base p) =
          (fun p => if a + 1 ≤ p ∧ p < a + 1 + (k : Int) then w.testBit (p - (a + 1)).toNat else
            if p = a then false else base p) := by
        intro w; funext p
        by_cases hpa : p = a
        · subst p
          have h0 : (2 * w).testBit 0 = false := by simp [Nat.testBit_zero]
          have h1 : a ≤ a ∧ a < a + ((k + 1 : Nat) : Int) := by omega
          have h2 : ¬ (a + 1 ≤ a ∧ a < a + 1 + (k : Int)) := by omega
          rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
              ite_eq_right_iff.mpr (fun hp => (h2 hp).elim),
              ite_eq_left_iff.mpr (fun hn => (hn rfl).elim), Int.sub_self, Int.toNat_zero, h0]
        · by_cases hrange : a + 1 ≤ p ∧ p < a + 1 + (k : Int)
          · have hsub : (p - a).toNat = (p - (a + 1)).toNat + 1 := by omega
            have htb : (2 * w).testBit ((p - (a + 1)).toNat + 1) = w.testBit (p - (a + 1)).toNat := by
              rw [show 2 * w = w <<< 1 by rw [Nat.shiftLeft_eq]; omega, Nat.testBit_shiftLeft]; simp
            have h1 : a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) := by omega
            rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
                ite_eq_left_iff.mpr (fun hn => (hn hrange).elim), hsub, htb]
          · have h1 : ¬ (a ≤ p ∧ p < a + ((k + 1 : Nat) : Int)) := by omega
            rw [ite_eq_right_iff.mpr (fun hp => (h1 hp).elim),
                ite_eq_right_iff.mpr (fun hp => (hrange hp).elim),
                ite_eq_right_iff.mpr (fun hp => (hpa hp).elim)]
      have hodd : ∀ w,
          (fun p => if a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) then (2 * w + 1).testBit (p - a).toNat else base p) =
          (fun p => if a + 1 ≤ p ∧ p < a + 1 + (k : Int) then w.testBit (p - (a + 1)).toNat else
            if p = a then true else base p) := by
        intro w; funext p
        by_cases hpa : p = a
        · subst p
          have h0 : (2 * w + 1).testBit 0 = true := by simp [Nat.testBit_zero]
          have h1 : a ≤ a ∧ a < a + ((k + 1 : Nat) : Int) := by omega
          have h2 : ¬ (a + 1 ≤ a ∧ a < a + 1 + (k : Int)) := by omega
          rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
              ite_eq_right_iff.mpr (fun hp => (h2 hp).elim),
              ite_eq_left_iff.mpr (fun hn => (hn rfl).elim), Int.sub_self, Int.toNat_zero, h0]
        · by_cases hrange : a + 1 ≤ p ∧ p < a + 1 + (k : Int)
          · have hsub : (p - a).toNat = (p - (a + 1)).toNat + 1 := by omega
            have htb : (2 * w + 1).testBit ((p - (a + 1)).toNat + 1) = w.testBit (p - (a + 1)).toNat := by
              rw [Nat.testBit_succ, show (2 * w + 1) / 2 = w by omega]
            have h1 : a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) := by omega
            rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
                ite_eq_left_iff.mpr (fun hn => (hn hrange).elim), hsub, htb]
          · have h1 : ¬ (a ≤ p ∧ p < a + ((k + 1 : Nat) : Int)) := by omega
            rw [ite_eq_right_iff.mpr (fun hp => (h1 hp).elim),
                ite_eq_right_iff.mpr (fun hp => (hrange hp).elim),
                ite_eq_right_iff.mpr (fun hp => (hpa hp).elim)]
      have hfe : (fun w => g (fun p => if a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) then (2 * w).testBit (p - a).toNat else base p)) =
          (fun w => g (fun p => if a + 1 ≤ p ∧ p < a + 1 + (k : Int) then w.testBit (p - (a + 1)).toNat else if p = a then false else base p)) :=
        funext fun w => congrArg g (heven w)
      have hfo : (fun w => g (fun p => if a ≤ p ∧ p < a + ((k + 1 : Nat) : Int) then (2 * w + 1).testBit (p - a).toNat else base p)) =
          (fun w => g (fun p => if a + 1 ≤ p ∧ p < a + 1 + (k : Int) then w.testBit (p - (a + 1)).toNat else if p = a then true else base p)) :=
        funext fun w => congrArg g (hodd w)
      rw [hfe, hfo]
      omega
  have h0 := hgen (2 * N + 1) (-(N : Int)) (fun _ => false)
  have hcfg : ∀ w,
      (fun p => if -(N : Int) ≤ p ∧ p < -(N : Int) + ((2 * N + 1 : Nat) : Int) then w.testBit (p - -(N : Int)).toNat else false) =
      cfgOfBits N w := by
    intro w; funext p; unfold cfgOfBits
    by_cases h : -(N : Int) ≤ p ∧ p ≤ (N : Int)
    · have h1 : -(N : Int) ≤ p ∧ p < -(N : Int) + ((2 * N + 1 : Nat) : Int) := by omega
      rw [ite_eq_left_iff.mpr (fun hn => (hn h1).elim),
          ite_eq_left_iff.mpr (fun hn => (hn h).elim),
          show p - -(N : Int) = p + (N : Int) by omega]
    · have h1 : ¬ (-(N : Int) ≤ p ∧ p < -(N : Int) + ((2 * N + 1 : Nat) : Int)) := by omega
      rw [ite_eq_right_iff.mpr (fun hp => (h1 hp).elim),
          ite_eq_right_iff.mpr (fun hp => (h hp).elim)]
  have hfilt : (fun w => g (fun p => if -(N : Int) ≤ p ∧ p < -(N : Int) + ((2 * N + 1 : Nat) : Int) then w.testBit (p - -(N : Int)).toNat else false)) =
      (fun w => g (cfgOfBits N w)) := funext fun w => congrArg g (hcfg w)
  rw [hfilt] at h0
  simpa [g, infCountNm2] using h0

/-- Exact all-`N` third-from-right Boolean influence: Exact third-from-right Boolean influence `Inf_{+(N-2)}(F_N) = (2 * N - 1) * 2^{-N}`
    for every `N ≥ 2`, fully bridged to `Rule30Realization.evol`:
    1. `m2ReachMask` is closed on exactly `28` reachable states,
    2. `A_2 = 4 * M_2` satisfies the exact annihilator `A_2^2 (A_2 - 2 I)^2 r = 0` on all `32` states,
    3. `cSeq N = 4 * 2 ^ N * (2 * N - 1)` for every `N ≥ 2`,
    4. `infCountNm2 N = (2 * N - 1) * 2 ^ (N + 1)` out of `2 ^ (2 * N + 1)` initial configurations
       on `[-N, N]` for every `N ≥ 2`. -/
theorem fareast_inf_Nm2_exact_physical :
    (m2ReachStep m2ReachMask = m2ReachMask ∧ popcount32 m2ReachMask = 28) ∧
    (∀ s, s < 32 → applyA2Iter 4 rVec s - 4 * applyA2Iter 3 rVec s + 4 * applyA2Iter 2 rVec s = 0) ∧
    (∀ N : Nat, 2 ≤ N → cSeq N = 4 * ((2 ^ N : Nat) : Int) * (2 * (N : Int) - 1)) ∧
    (∀ N : Nat, 2 ≤ N → infCountNm2 N = (2 * N - 1) * 2 ^ (N + 1)) := by
  refine ⟨m2_reachable_28_closed, applyA2_rec_zero, cSeq_closed_form, fun N hN => ?_⟩
  have hM := sumOverSites_stateM2 N N rVec (fun _ => false)
  change sumOverSites (2 * N + 2) ((N : Int) - 2 * (N : Int) - 1) (fun _ => false)
    (fun x => rVec (stateM2 x N N)) = cSeq N at hM
  rw [show 2 * N + 2 = (2 * N + 1) + 1 by omega,
      show (N : Int) - 2 * (N : Int) - 1 = -(N : Int) - 1 by omega] at hM
  unfold sumOverSites at hM
  rw [show -(N : Int) - 1 + 1 = -(N : Int) by omega] at hM
  have hindep : ∀ b : Bool,
      sumOverSites (2 * N + 1) (-(N : Int)) (fun p => if p = -(N : Int) - 1 then b else false)
        (fun x => rVec (stateM2 x N N)) =
      sumOverSites (2 * N + 1) (-(N : Int)) (fun _ => false)
        (fun x => if evol x N 0 ≠ evol (flipSite ((N : Int) - 2) x) N 0 then (1 : Int) else 0) := by
    intro b
    rw [sumOverSites_swap (2 * N + 1) (-(N : Int) - 1) (-(N : Int)) (by omega)]
    apply sumOverSites_congr
    intro x _
    rw [rVec_stateM2_N]
    have hx : evol (fun p => if p = -(N : Int) - 1 then b else x p) N 0 = evol x N 0 :=
      evol_cone N _ _ 0 (fun q hq1 _ => by simp [show q ≠ -(N : Int) - 1 by omega])
    have hy : evol (flipSite ((N : Int) - 2) (fun p => if p = -(N : Int) - 1 then b else x p)) N 0 =
        evol (flipSite ((N : Int) - 2) x) N 0 := by
      apply evol_cone N _ _ 0
      intro q hq1 _
      unfold flipSite
      simp [show q ≠ -(N : Int) - 1 by omega]
    rw [hx, hy]
  rw [hindep false, hindep true, sumOverSites_eq_range_bits N, cSeq_closed_form N hN] at hM
  have hsub : (2 * (N : Int) - 1) = ((2 * N - 1 : Nat) : Int) := by omega
  have hcast : ((2 * infCountNm2 N : Nat) : Int) = ((4 * 2 ^ N * (2 * N - 1) : Nat) : Int) := by
    rw [hsub] at hM
    simp only [Int.natCast_mul]
    change (2 : Int) * (infCountNm2 N : Int) = (4 : Int) * ((2 ^ N : Nat) : Int) * ((2 * N - 1 : Nat) : Int)
    omega
  have hnat : 2 * infCountNm2 N = 4 * 2 ^ N * (2 * N - 1) := Int.ofNat.inj hcast
  have hpow : 4 * 2 ^ N * (2 * N - 1) = 2 * ((2 * N - 1) * 2 ^ (N + 1)) := by
    rw [Nat.pow_succ, Nat.mul_comm (2 * N - 1), ← Nat.mul_assoc 2,
        show 2 * (2 ^ N * 2) = 4 * 2 ^ N by omega]
  omega

end Ruliology.CellularAutomata.Rule30EastChannelCapacity

end
