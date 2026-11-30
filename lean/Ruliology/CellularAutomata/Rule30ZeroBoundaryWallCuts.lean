module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# White-wall cuts of the zero-boundary left half

A depth `d` of a run of `Rule30ZeroBoundary.zrow` is a white-wall cut (`WallCut`) when the column
pair `(d, d + 1)` never reads black, white. Rule 30 sees depth `d` from depth `d + 1` only through
`col (d + 1) || col d`, which then equals `col (d + 1)`, so everything deeper than `d` evolves as
the zero-boundary left half of the row read from depth `d` on.

* `zrow_wall_cut`: beyond a white-wall cut, the run equals the run of the dropped row at every tick,
  for every row and every depth.
* `dropRow_theta`: if the column after the cut is black at every even tick and reads `g` at the odd
  ticks, the constrained start `Theta f` read from depth `d` on is `Theta g`.
* `no_finSupp_of_cut_descent`: a class of free-bit streams in which every member has such a cut,
  with image in the class, contains no finitely supported `Theta f`.
* `zbl_dualWall_iff_golden`: depths `1, 2` avoid `00` from tick `S` on iff column `-1` avoids `00`
  from tick `S` on (`col2_eq`).
* `col_drop8`: if the zeros of a column `a` are at least six ticks apart, depth `8` of `lam a` is a
  white-wall cut, column `9` reads `a (t + 4) && a (t + 8)`, and `lam a` read from depth `8` on is
  `lam (fun t => a (t + 4) && a (t + 8))`. No phase is assumed; on constrained starts this is the
  translation of `Rule30SpacingRenormalization.Theta_spaced_translate`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ZeroBoundaryWallCuts

open Rule30ZeroBoundary

/-- The row read from depth `d` on: depth `k` of `dropRow d L` is depth `d + k` of `L`. -/
def dropRow (d : Nat) (L : Nat → Bool) : Nat → Bool := fun k => L (d + k)

/-- A white-wall cut at depth `d` of the run of `L`: the column pair `(d, d + 1)` never reads
`(true, false)`. -/
def WallCut (L : Nat → Bool) (d : Nat) : Prop :=
  ∀ t, zrow L t d = false ∨ zrow L t (d + 1) = true

/-- **Exact white-wall cut conjugacy.** Beyond a white-wall cut at depth `d`, the run of `L`
coincides at every tick with the ZBL run of the dropped row. -/
theorem zrow_wall_cut {L : Nat → Bool} {d : Nat} (hcut : WallCut L d) :
    ∀ t k, 1 ≤ k → zrow L t (d + k) = zrow (dropRow d L) t k := by
  intro t
  induction t with
  | zero =>
    intro k hk
    rw [zrow_zero_of_pos L (by omega), zrow_zero_of_pos (dropRow d L) hk]
    rfl
  | succ t ih =>
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have e1 : zrow L (t + 1) (d + (j + 1)) =
        xor (zrow L t (d + (j + 2))) (zrow L t (d + (j + 1)) || zrow L t (d + j)) :=
      zrow_succ L t (d + j)
    rw [e1, zrow_succ, ih (j + 2) (by omega), ih (j + 1) (by omega)]
    cases j with
    | zero =>
      have h1 := ih 1 (by omega)
      simp only [Nat.add_zero, Nat.zero_add, zrow_wall, Bool.or_false]
      rcases hcut t with h | h
      · rw [h, Bool.or_false]
      · rw [← h1, h, Bool.true_or]
    | succ j =>
      rw [ih (j + 1) (by omega)]

/-- The constrained start `Theta f` is black at depth `1`. -/
theorem theta_one (f : Nat → Bool) : Theta f 1 = true := by
  have h := Theta_col f 0
  rw [zrow_zero_of_pos _ (by omega)] at h
  rw [h]
  simp [alt]

/-- **Cut descent of a constrained start.** If `Theta f` has a white-wall cut at depth `d` whose
next column is black at every even tick and reads `g` at the odd ticks, then `Theta f` read from
depth `d` on is `Theta g`. -/
theorem dropRow_theta {f g : Nat → Bool} {d : Nat}
    (hcut : WallCut (Theta f) d)
    (heven : ∀ s, zrow (Theta f) (2 * s) (d + 1) = true)
    (hodd : ∀ s, zrow (Theta f) (2 * s + 1) (d + 1) = g s) :
    ∀ k, 1 ≤ k → Theta f (d + k) = Theta g k := by
  have hX : InX (dropRow d (Theta f)) := by
    intro s
    rw [← zrow_wall_cut hcut (2 * s) 1 (by omega)]
    exact heven s
  have hf : ∀ s, zrow (dropRow d (Theta f)) (2 * s + 1) 1 = g s := by
    intro s
    rw [← zrow_wall_cut hcut (2 * s + 1) 1 (by omega)]
    exact hodd s
  have hU := Theta_unique hX hf
  intro k hk
  have h := congrFun hU k
  rw [zrow_zero_of_pos _ hk] at h
  exact h

/-- **Descent principle.** Let `C` be a class of free-bit streams such that for every `f ∈ C`
the start `Theta f` has a white-wall cut at some depth `d ≥ 1` whose next column is black at every
even tick and reads some `g ∈ C` at the odd ticks. Then no `f ∈ C` has finitely supported
`Theta f`. -/
theorem no_finSupp_of_cut_descent (C : (Nat → Bool) → Prop)
    (hstep : ∀ f, C f → ∃ d g, 1 ≤ d ∧ WallCut (Theta f) d ∧
      (∀ s, zrow (Theta f) (2 * s) (d + 1) = true) ∧
      (∀ s, zrow (Theta f) (2 * s + 1) (d + 1) = g s) ∧ C g) :
    ∀ f, C f → ¬ FinSupp (Theta f) := by
  have key : ∀ N W, W ≤ N → ∀ f, C f → (∀ k, W < k → Theta f k = false) → False := by
    intro N
    induction N with
    | zero =>
      intro W hW f _ hfin
      have h := hfin 1 (by omega)
      rw [theta_one] at h
      exact absurd h (by decide)
    | succ N ih =>
      intro W hW f hf hfin
      by_cases hW0 : W = 0
      · have h := hfin 1 (by omega)
        rw [theta_one] at h
        exact absurd h (by decide)
      · obtain ⟨d, g, hd, hcut, hev, hod, hg⟩ := hstep f hf
        have hdrop := dropRow_theta hcut hev hod
        apply ih (W - d) (by omega) g hg
        intro k hk
        rw [← hdrop k (by omega)]
        exact hfin (d + k) (by omega)
  intro f hf hfin
  obtain ⟨W, hW⟩ := hfin
  exact key W W (Nat.le_refl W) f hf hW

/-- Column `-2` of any ZBL run is the xor of two consecutive readings of column `-1`. -/
theorem col2_eq (L : Nat → Bool) (t : Nat) :
    zrow L t 2 = xor (zrow L (t + 1) 1) (zrow L t 1) := by
  have h : zrow L (t + 1) 1 = xor (zrow L t 2) (zrow L t 1 || zrow L t 0) := zrow_succ L t 0
  rw [h, zrow_wall, Bool.or_false]
  cases zrow L t 2 <;> cases zrow L t 1 <;> rfl

/-- **ZBL dual wall.** In the zero-boundary left half, depths `1, 2` avoid `00` from tick `S` on
iff column `-1` avoids `00` from tick `S` on. -/
theorem zbl_dualWall_iff_golden (L : Nat → Bool) (S : Nat) :
    (∀ t, S ≤ t → (zrow L t 1 || zrow L t 2) = true) ↔
    (∀ t, S ≤ t → (zrow L t 1 || zrow L (t + 1) 1) = true) := by
  have e : ∀ t, (zrow L t 1 || zrow L t 2) = (zrow L t 1 || zrow L (t + 1) 1) := by
    intro t
    rw [col2_eq]
    cases zrow L t 1 <;> cases zrow L (t + 1) 1 <;> rfl
  constructor
  · intro h t ht
    rw [← e]
    exact h t ht
  · intro h t ht
    rw [e]
    exact h t ht

/-! ### Column-level `drop8` -/

/-- Depths `8` and `9` of `recon a` at tick `0`, computed column by column from `a 0, …, a 8`
(the same recurrence as `Rule30ZeroBoundary.recon`). -/
private def recon89 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Bool × Bool :=
  let c2_0 := xor b1 (b0 || false)
  let c2_1 := xor b2 (b1 || false)
  let c2_2 := xor b3 (b2 || false)
  let c2_3 := xor b4 (b3 || false)
  let c2_4 := xor b5 (b4 || false)
  let c2_5 := xor b6 (b5 || false)
  let c2_6 := xor b7 (b6 || false)
  let c2_7 := xor b8 (b7 || false)
  let c3_0 := xor c2_1 (c2_0 || b0)
  let c3_1 := xor c2_2 (c2_1 || b1)
  let c3_2 := xor c2_3 (c2_2 || b2)
  let c3_3 := xor c2_4 (c2_3 || b3)
  let c3_4 := xor c2_5 (c2_4 || b4)
  let c3_5 := xor c2_6 (c2_5 || b5)
  let c3_6 := xor c2_7 (c2_6 || b6)
  let c4_0 := xor c3_1 (c3_0 || c2_0)
  let c4_1 := xor c3_2 (c3_1 || c2_1)
  let c4_2 := xor c3_3 (c3_2 || c2_2)
  let c4_3 := xor c3_4 (c3_3 || c2_3)
  let c4_4 := xor c3_5 (c3_4 || c2_4)
  let c4_5 := xor c3_6 (c3_5 || c2_5)
  let c5_0 := xor c4_1 (c4_0 || c3_0)
  let c5_1 := xor c4_2 (c4_1 || c3_1)
  let c5_2 := xor c4_3 (c4_2 || c3_2)
  let c5_3 := xor c4_4 (c4_3 || c3_3)
  let c5_4 := xor c4_5 (c4_4 || c3_4)
  let c6_0 := xor c5_1 (c5_0 || c4_0)
  let c6_1 := xor c5_2 (c5_1 || c4_1)
  let c6_2 := xor c5_3 (c5_2 || c4_2)
  let c6_3 := xor c5_4 (c5_3 || c4_3)
  let c7_0 := xor c6_1 (c6_0 || c5_0)
  let c7_1 := xor c6_2 (c6_1 || c5_1)
  let c7_2 := xor c6_3 (c6_2 || c5_2)
  let c8_0 := xor c7_1 (c7_0 || c6_0)
  let c8_1 := xor c7_2 (c7_1 || c6_1)
  let c9_0 := xor c8_1 (c8_0 || c7_0)
  (c8_0, c9_0)

private theorem recon89_eq (g : Nat → Bool) :
    (recon g 8 0, recon g 9 0) = recon89 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8) :=
  rfl

set_option synthInstance.maxSize 4096 in
private theorem coldrop8_check :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      (b0 = false → b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true) →
      (b1 = false → b2 = true ∧ b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true) →
      (b2 = false → b3 = true ∧ b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true) →
      (b3 = false → b4 = true ∧ b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true) →
      (b4 = false → b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true) →
      (b5 = false → b6 = true ∧ b7 = true ∧ b8 = true) →
      (b6 = false → b7 = true ∧ b8 = true) →
      (b7 = false → b8 = true) →
      ((recon89 b0 b1 b2 b3 b4 b5 b6 b7 b8).1 = false ∨
        (recon89 b0 b1 b2 b3 b4 b5 b6 b7 b8).2 = true) ∧
      (recon89 b0 b1 b2 b3 b4 b5 b6 b7 b8).2 = (b4 && b8) := by
  intro b0 b1 b2 b3 b4 b5 b6 b7 b8
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    cases b7 <;> cases b8 <;> decide

/-- Zeros of a column `a` are at least six ticks apart. -/
def Gap6 (a : Nat → Bool) : Prop :=
  ∀ s, a s = false → ∀ j, 1 ≤ j → j ≤ 5 → a (s + j) = true

private theorem coldrop8_local (a : Nat → Bool) (hgap : Gap6 a) (t : Nat) :
    (recon a 8 t = false ∨ recon a 9 t = true) ∧ recon a 9 t = (a (t + 4) && a (t + 8)) := by
  let g : Nat → Bool := fun u => a (u + t)
  have hs8 : recon a 8 t = recon g 8 0 := by
    have := recon_shift a t 8 0; rw [Nat.zero_add] at this; exact this
  have hs9 : recon a 9 t = recon g 9 0 := by
    have := recon_shift a t 9 0; rw [Nat.zero_add] at this; exact this
  have hE := recon89_eq g
  have h8 : recon g 8 0 = (recon89 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8)).1 :=
    congrArg Prod.fst hE
  have h9 : recon g 9 0 = (recon89 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8)).2 :=
    congrArg Prod.snd hE
  have hg : ∀ i j, 1 ≤ j → j ≤ 5 → g i = false → g (i + j) = true := by
    intro i j hj1 hj5 hi
    have := hgap (i + t) hi j hj1 hj5
    show a (i + j + t) = true
    rw [show i + j + t = i + t + j by omega]; exact this
  have hchk := coldrop8_check (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 8)
    (fun h => ⟨hg 0 1 (by omega) (by omega) h, hg 0 2 (by omega) (by omega) h, hg 0 3 (by omega) (by omega) h, hg 0 4 (by omega) (by omega) h, hg 0 5 (by omega) (by omega) h⟩)
    (fun h => ⟨hg 1 1 (by omega) (by omega) h, hg 1 2 (by omega) (by omega) h, hg 1 3 (by omega) (by omega) h, hg 1 4 (by omega) (by omega) h, hg 1 5 (by omega) (by omega) h⟩)
    (fun h => ⟨hg 2 1 (by omega) (by omega) h, hg 2 2 (by omega) (by omega) h, hg 2 3 (by omega) (by omega) h, hg 2 4 (by omega) (by omega) h, hg 2 5 (by omega) (by omega) h⟩)
    (fun h => ⟨hg 3 1 (by omega) (by omega) h, hg 3 2 (by omega) (by omega) h, hg 3 3 (by omega) (by omega) h, hg 3 4 (by omega) (by omega) h, hg 3 5 (by omega) (by omega) h⟩)
    (fun h => ⟨hg 4 1 (by omega) (by omega) h, hg 4 2 (by omega) (by omega) h, hg 4 3 (by omega) (by omega) h, hg 4 4 (by omega) (by omega) h⟩)
    (fun h => ⟨hg 5 1 (by omega) (by omega) h, hg 5 2 (by omega) (by omega) h, hg 5 3 (by omega) (by omega) h⟩)
    (fun h => ⟨hg 6 1 (by omega) (by omega) h, hg 6 2 (by omega) (by omega) h⟩)
    (fun h => hg 7 1 (by omega) (by omega) h)
  rw [hs8, hs9, h8, h9]
  refine ⟨hchk.1, ?_⟩
  rw [hchk.2]
  show (a (4 + t) && a (8 + t)) = (a (t + 4) && a (t + 8))
  rw [Nat.add_comm 4 t, Nat.add_comm 8 t]

/-- **Column-level `drop8`.** If the zeros of a column-`-1` sequence `a` are at least six ticks
apart, then depth `8` of `lam a` is a white-wall cut, column `9` reads `a (t + 4) && a (t + 8)`,
and `lam a` read from depth `8` on is `lam (fun t => a (t + 4) && a (t + 8))`. No phase or
black-at-even-ticks condition is assumed. -/
theorem col_drop8 (a : Nat → Bool) (hgap : Gap6 a) :
    WallCut (lam a) 8 ∧ (∀ t, zrow (lam a) t 9 = (a (t + 4) && a (t + 8))) ∧
    ∀ k, 1 ≤ k → lam a (8 + k) = lam (fun t => a (t + 4) && a (t + 8)) k := by
  have hcut : WallCut (lam a) 8 := by
    intro t
    rw [zrow_lam, zrow_lam]
    exact (coldrop8_local a hgap t).1
  have hcol : ∀ t, zrow (lam a) t 9 = (a (t + 4) && a (t + 8)) := by
    intro t; rw [zrow_lam]; exact (coldrop8_local a hgap t).2
  refine ⟨hcut, hcol, ?_⟩
  have hrun : ∀ t, zrow (dropRow 8 (lam a)) t 1 = (a (t + 4) && a (t + 8)) := by
    intro t
    rw [← zrow_wall_cut hcut t 1 (by omega)]
    exact hcol t
  have hU := (realization (fun t => a (t + 4) && a (t + 8))).2 (dropRow 8 (lam a)) hrun
  intro k hk
  have h := congrFun hU k
  rw [zrow_zero_of_pos _ hk] at h
  exact h

end Ruliology.CellularAutomata.Rule30ZeroBoundaryWallCuts
