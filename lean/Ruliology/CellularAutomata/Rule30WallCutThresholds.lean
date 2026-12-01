module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30ZeroBoundaryWallCuts

/-!
# Sharp gap thresholds, single-column criterion, and impulse exclusions for white-wall cuts

`Rule30ZeroBoundaryWallCuts` introduced white-wall cuts (`WallCut L d`) of the zero-boundary left
half and proved that six-step zero spacing (`Gap6`) forces a cut at depth `8` (`col_drop8`). This
module establishes the single-column criterion for `WallCut L d` at every positive depth `d ≥ 1`,
identifies all four uniform-gap cut depths (`d = 4, 8, 12, 20`) with their sharp minimal zero-spacing
thresholds (`G = 3, 6, 7, 11`), analyzes depth-`4` renormalization on golden (`00`-free) free-bit
streams, and reduces uniform `GapN G` cut existence at depth `d` to the single-zero impulse and a
two-line integer defect recurrence.

* `wallCut_iff_no_adj_black`, `wallCut_add`: at every positive depth `d ≥ 1` and for every start `L`,
  `WallCut L d` holds iff column `d` avoids two consecutive black ticks; cuts compose additively
  via `dropRow`.
* `col_drop4`, `theta_drop4_golden`, `inX_dropRow4_theta_iff`: `GapN 3` forces `WallCut (lam a) 4`
  with exact column-`5` readout `a (t + 2) && (a (t + 1) == a (t + 4))`. Every golden (`00`-free)
  free-bit stream `f` therefore has a depth-`4` cut on `Theta f` reading `f s` on even ticks and
  `f (s + 1) && f (s + 2)` on odd ticks, so `dropRow 4 (Theta f)` lies in `InX` iff
  `∀ s, f s = true`.
* `wallCut4_of_gap3`, `wallCut8_of_gap6`, `wallCut12_of_gap7`, `wallCut20_of_gap11`, `sharp_gap4`,
  `sharp_gap8`, `sharp_gap12`, `sharp_gap20`: because `d < 2 * G` bounds every length-`(d + 1)`
  window to at most two zeros, `GapN 3`, `GapN 6`, `GapN 7`, and `GapN 11` yield cuts at depths
  `4, 8, 12, 20`, while explicit periodic streams refute `GapN 2`, `GapN 5`, `GapN 6`, and
  `GapN 10`.
* `exists_gap_wallCut_iff_impulse`, `wallCut_impulse_even_iff_defectA`: for every `d ≥ 1`, a uniform
  `GapN G` cut exists at depth `d` iff `WallCut (lam (impulse d)) d` holds for the single-zero
  impulse `impulse d`, which at `d = 2 * k` (`k ≥ 1`) holds iff `(defectA k &&& (defectA k <<< 1)) = 0`
  under `A' = (B <<< 1) ^^^ (B ^^^ (B &&& A))`, `B' = (A' <<< 1) ^^^ (B ^^^ (B &&& A'))` from
  `(0, 1)`.
* `no_gap_wallCut_of_mod_four_ne_zero`, `no_gap_wallCut_of_mod_64`, `gap_wallCut_iff_of_le_128`:
  no uniform `GapN G` cut exists at any depth `d` with `d % 4 ≠ 0`, nor at any depth `d` with
  `excludedMod64 d = true`, and across `1 ≤ d ≤ 128` the uniform-gap cut depths are precisely
  `[4, 8, 12, 20]`. Whether `(defectA k &&& (defectA k <<< 1)) ≠ 0` holds along the remaining
  sparse 2-adic cosets `2 * k ≡ 0, 4, 8, 12, 20 (mod 64)` for every `k > 64` is left open
  (verified computationally through `2 * k = 10000`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30WallCutThresholds

open Rule30ZeroBoundary
open Rule30ZeroBoundaryWallCuts

/-! ### 1. Single-column criterion and composition of white-wall cuts -/

/-- At every positive depth `d ≥ 1`, `WallCut L d` holds iff column `d` itself has no two
consecutive black ticks. -/
theorem wallCut_iff_no_adj_black (L : Nat → Bool) {d : Nat} (hd : 1 ≤ d) :
    WallCut L d ↔ ∀ t, ¬(zrow L t d = true ∧ zrow L (t + 1) d = true) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have key : ∀ t, (zrow L t (k + 1) = false ∨ zrow L t (k + 2) = true) ↔
      ¬(zrow L t (k + 1) = true ∧ zrow L (t + 1) (k + 1) = true) := by
    intro t
    rw [zrow_succ L t k]
    cases zrow L t (k + 2) <;> cases zrow L t (k + 1) <;> cases zrow L t k <;> decide
  exact ⟨fun h t => (key t).1 (h t), fun h t => (key t).2 (h t)⟩

/-- Additive composition of white-wall cuts across consecutive depths. -/
theorem wallCut_add {L : Nat → Bool} {d₁ d₂ : Nat}
    (h₁ : WallCut L d₁) (h₂ : WallCut (dropRow d₁ L) d₂) (hd₂ : 1 ≤ d₂) :
    WallCut L (d₁ + d₂) := by
  intro t
  rw [zrow_wall_cut h₁ t d₂ hd₂,
    show d₁ + d₂ + 1 = d₁ + (d₂ + 1) by omega,
    zrow_wall_cut h₁ t (d₂ + 1) (by omega)]
  exact h₂ t

/-! ### 2. Uniform gap streams, linear-time `recon` evaluator, and two-zero window reduction -/

/-- Zeros of `a` are separated by at least `G` ticks (`1 ≤ j < G` after any zero is black). -/
def GapN (G : Nat) (a : Nat → Bool) : Prop :=
  ∀ s, a s = false → ∀ j, 1 ≤ j → j < G → a (s + j) = true

theorem gapN_mono {G₁ G₂ : Nat} (h : G₁ ≤ G₂) {a : Nat → Bool} (ha : GapN G₂ a) : GapN G₁ a :=
  fun s hs j hj1 hj2 => ha s hs j hj1 (by omega)

theorem gapN_shift {G : Nat} {a : Nat → Bool} (ha : GapN G a) (P : Nat) :
    GapN G (fun s => a (s + P)) := by
  intro s hs j hj1 hj2
  have := ha (s + P) hs j hj1 hj2
  rwa [show s + P + j = (s + j) + P by omega] at this

theorem lam_all_true : ∀ k, 1 ≤ k → lam (fun _ => true) k = stripe k := by
  intro k hk
  have h := congrFun ((realization (fun _ => true)).2 stripe (fun t => by rw [zrow_stripe]; rfl)) k
  rw [zrow_zero_of_pos _ hk] at h
  exact h.symm

theorem recon_all_true (k t : Nat) : recon (fun _ => true) k t = stripe k := by
  rw [← zrow_lam]
  have h := zrow_congr lam_all_true t k
  rwa [zrow_stripe] at h

private def genRow (f : Nat → Bool) (t₀ : Nat) : Nat → List Bool
  | 0 => []
  | m + 1 => f t₀ :: genRow f (t₀ + 1) m

private def stepList : List Bool → List Bool → List Bool
  | p0 :: ps, c0 :: c1 :: cs => xor c1 (c0 || p0) :: stepList ps (c1 :: cs)
  | _, _ => []

private def reconDP : Nat → List Bool → List Bool → List Bool
  | 0, _, curr => curr
  | k + 1, prev, curr => reconDP k curr (stepList prev curr)

private theorem stepList_genRow (a : Nat → Bool) (j : Nat) :
    ∀ m r t₀,
      stepList (genRow (recon a j) t₀ (m + r)) (genRow (recon a (j + 1)) t₀ (m + 1)) =
        genRow (recon a (j + 2)) t₀ m
  | 0, r, t₀ => by
      rw [Nat.zero_add]
      cases genRow (recon a j) t₀ r <;> rfl
  | m + 1, r, t₀ => by
      have hp : genRow (recon a j) t₀ (m + 1 + r) =
          recon a j t₀ :: genRow (recon a j) (t₀ + 1) (m + r) := by
        rw [show m + 1 + r = (m + r) + 1 by omega]; rfl
      have hc : genRow (recon a (j + 1)) t₀ (m + 2) =
          recon a (j + 1) t₀ :: recon a (j + 1) (t₀ + 1) ::
            genRow (recon a (j + 1)) (t₀ + 2) m := rfl
      rw [hp, hc]
      simp only [stepList, ← recon_two]
      exact congrArg (recon a (j + 2) t₀ :: ·) (stepList_genRow a j m r (t₀ + 1))

private theorem reconDP_genRow (a : Nat → Bool) :
    ∀ k j m r t₀,
      reconDP k (genRow (recon a j) t₀ (m + k + r)) (genRow (recon a (j + 1)) t₀ (m + k + 1)) =
        genRow (recon a (j + k + 1)) t₀ (m + 1)
  | 0, _, _, _, _ => rfl
  | k + 1, j, m, r, t₀ => by
      simp only [reconDP]
      have hs : stepList (genRow (recon a j) t₀ (m + (k + 1) + r))
          (genRow (recon a (j + 1)) t₀ (m + (k + 1) + 1)) =
          genRow (recon a (j + 2)) t₀ (m + k + 1) := by
        rw [show m + (k + 1) + r = (m + k + 1) + r by omega,
            show m + (k + 1) + 1 = (m + k + 1) + 1 by omega]
        exact stepList_genRow a j (m + k + 1) r t₀
      rw [hs]
      have hcurr : genRow (recon a (j + 1)) t₀ (m + (k + 1) + 1) =
          genRow (recon a (j + 1)) t₀ (m + k + 2) := by
        rw [show m + (k + 1) + 1 = m + k + 2 by omega]
      rw [hcurr]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        reconDP_genRow a k (j + 1) m 2 t₀

private def reconTwoTicks (a : Nat → Bool) (k : Nat) : List Bool :=
  reconDP k (genRow (fun _ => false) 0 (k + 2)) (genRow a 0 (k + 2))

private theorem reconTwoTicks_eq (a : Nat → Bool) (k : Nat) :
    reconTwoTicks a k = [recon a (k + 1) 0, recon a (k + 1) 1] := by
  have key := reconDP_genRow a k 0 1 1 0
  rw [show 1 + k + 1 = k + 2 by omega, show 0 + 1 = 1 by omega,
      show 0 + k + 1 = k + 1 by omega] at key
  exact key

private def findZeroFrom (b : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | s, n + 1 => if b s = false then some s else findZeroFrom b (s + 1) n

private theorem findZeroFrom_none {b : Nat → Bool} :
    ∀ s n, findZeroFrom b s n = none → ∀ t, s ≤ t → t < s + n → b t = true
  | _, 0, _, t, _, ht => absurd ht (by omega)
  | s, n + 1, h, t, ht1, ht2 => by
      unfold findZeroFrom at h
      cases hbs : b s
      · rw [hbs] at h; cases h
      · rw [hbs] at h
        by_cases hts : t = s
        · subst hts; exact hbs
        · exact findZeroFrom_none (s + 1) n h t (by omega) (by omega)

private theorem findZeroFrom_some {b : Nat → Bool} :
    ∀ s n z, findZeroFrom b s n = some z →
      s ≤ z ∧ z < s + n ∧ b z = false ∧ ∀ t, s ≤ t → t < z → b t = true
  | _, 0, _, h => by cases h
  | s, n + 1, z, h => by
      unfold findZeroFrom at h
      cases hbs : b s
      · rw [hbs] at h
        injection h with h
        subst h
        exact ⟨by omega, by omega, hbs, fun t h1 h2 => absurd h1 (by omega)⟩
      · rw [hbs] at h
        obtain ⟨h1, h2, h3, h4⟩ := findZeroFrom_some (s + 1) n z h
        refine ⟨by omega, by omega, h3, fun t ht1 ht2 => ?_⟩
        by_cases hts : t = s
        · subst hts; exact hbs
        · exact h4 t (by omega) ht2

private def twoZeroStream (i j s : Nat) : Bool :=
  decide (s ≠ i ∧ s ≠ j)

private theorem eq_twoZeroStream_iff (x : Bool) (i j s : Nat) :
    (x = twoZeroStream i j s) ↔ (x = true ↔ (s ≠ i ∧ s ≠ j)) := by
  unfold twoZeroStream
  by_cases h : s ≠ i ∧ s ≠ j <;> cases x <;> simp [h]

private theorem exists_twoZero_agree {G d : Nat} {b : Nat → Bool}
    (hgap : GapN G b) (hdG : d < 2 * G) :
    ∃ i j : Fin (d + 2),
      ((i.val = d + 1 ∧ j.val = d + 1) ∨
       (i.val ≤ d ∧ j.val = d + 1) ∨
       (i.val + G ≤ j.val ∧ j.val ≤ d)) ∧
      ∀ s, s ≤ d → b s = twoZeroStream i.val j.val s := by
  cases hz1 : findZeroFrom b 0 (d + 1) with
  | none =>
      let ftop : Fin (d + 2) := ⟨d + 1, by omega⟩
      refine ⟨ftop, ftop, Or.inl ⟨rfl, rfl⟩, fun s hs => ?_⟩
      rw [eq_twoZeroStream_iff]
      have ht := findZeroFrom_none 0 (d + 1) hz1 s (by omega) (by omega)
      have hne : s ≠ d + 1 := by omega
      exact ⟨fun _ => ⟨hne, hne⟩, fun _ => ht⟩
  | some i =>
      obtain ⟨hi0, hi1, hbi, hbefore_i⟩ := findZeroFrom_some 0 (d + 1) i hz1
      let fi : Fin (d + 2) := ⟨i, by omega⟩
      let ftop : Fin (d + 2) := ⟨d + 1, by omega⟩
      cases hz2 : findZeroFrom b (i + 1) (d - i) with
      | none =>
          have hcond : fi.val ≤ d ∧ ftop.val = d + 1 := by
            dsimp [fi, ftop]; omega
          refine ⟨fi, ftop, Or.inr (Or.inl hcond), fun s hs => ?_⟩
          rw [eq_twoZeroStream_iff]
          dsimp [fi, ftop]
          have hne_top : s ≠ d + 1 := by omega
          by_cases hsi : s = i
          · subst hsi
            exact ⟨fun ht => absurd (hbi.symm.trans ht) Bool.noConfusion, fun ⟨h1, _⟩ => absurd rfl h1⟩
          · have hbtrue : b s = true := by
              by_cases hlt : s < i
              · exact hbefore_i s (by omega) hlt
              · exact findZeroFrom_none (i + 1) (d - i) hz2 s (by omega) (by omega)
            exact ⟨fun _ => ⟨hsi, hne_top⟩, fun _ => hbtrue⟩
      | some j =>
          obtain ⟨hj0, hj1, hbj, hbetween⟩ := findZeroFrom_some (i + 1) (d - i) j hz2
          have hijG : i + G ≤ j := by
            refine Nat.le_of_not_lt fun hlt => ?_
            have hbtrue := hgap i hbi (j - i) (by omega) (by omega)
            rw [show i + (j - i) = j by omega, hbj] at hbtrue
            exact Bool.noConfusion hbtrue
          let fj : Fin (d + 2) := ⟨j, by omega⟩
          have hcond : fi.val + G ≤ fj.val ∧ fj.val ≤ d := by
            dsimp [fi, fj]; omega
          refine ⟨fi, fj, Or.inr (Or.inr hcond), fun s hs => ?_⟩
          rw [eq_twoZeroStream_iff]
          dsimp [fi, fj]
          by_cases hsi : s = i
          · subst hsi
            exact ⟨fun ht => absurd (hbi.symm.trans ht) Bool.noConfusion, fun ⟨h1, _⟩ => absurd rfl h1⟩
          · by_cases hsj : s = j
            · subst hsj
              exact ⟨fun ht => absurd (hbj.symm.trans ht) Bool.noConfusion, fun ⟨_, h2⟩ => absurd rfl h2⟩
            · have hbtrue : b s = true := by
                by_cases hlt_i : s < i
                · exact hbefore_i s (by omega) hlt_i
                · by_cases hlt_j : s < j
                  · exact hbetween s (by omega) hlt_j
                  · have ht := hgap j hbj (s - j) (by omega) (by omega)
                    rwa [show j + (s - j) = s by omega] at ht
              exact ⟨fun _ => ⟨hsi, hsj⟩, fun _ => hbtrue⟩

private theorem wallCut_of_gap_cone {G d : Nat} (hd : 1 ≤ d) (hdG : d < 2 * G)
    (hfin : ∀ i j : Fin (d + 2),
      ((i.val = d + 1 ∧ j.val = d + 1) ∨
       (i.val ≤ d ∧ j.val = d + 1) ∨
       (i.val + G ≤ j.val ∧ j.val ≤ d)) →
      reconTwoTicks (twoZeroStream i.val j.val) (d - 1) ≠ [true, true])
    (a : Nat → Bool) (hgap : GapN G a) : WallCut (lam a) d := by
  rw [wallCut_iff_no_adj_black _ hd]
  intro t ⟨ht1, ht2⟩
  rw [zrow_lam] at ht1
  rw [zrow_lam] at ht2
  let b : Nat → Bool := fun s => a (s + t)
  have hb1 : recon b d 0 = true := by
    dsimp [b]; rw [← recon_shift a t d 0, Nat.zero_add]; exact ht1
  have hb2 : recon b d 1 = true := by
    dsimp [b]; rw [← recon_shift a t d 1, show 1 + t = t + 1 by omega]; exact ht2
  obtain ⟨i, j, hcond, hagree⟩ := exists_twoZero_agree (G := G) (d := d) (b := b) (gapN_shift hgap t) hdG
  have hloc0 : recon b d 0 = recon (twoZeroStream i.val j.val) d 0 :=
    recon_local d 0 fun u hu => hagree (0 + u) (by omega)
  have hloc1 : recon b d 1 = recon (twoZeroStream i.val j.val) d 1 :=
    recon_local d 1 fun u hu => hagree (1 + u) (by omega)
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hpair := reconTwoTicks_eq (twoZeroStream i.val j.val) k
  have hbad : reconTwoTicks (twoZeroStream i.val j.val) k = [true, true] := by
    rw [hpair, ← hloc0, ← hloc1, hb1, hb2]
  exact hfin i j hcond hbad

/-- Uniform `GapN 3` white-wall cut at depth `4`. -/
theorem wallCut4_of_gap3 (a : Nat → Bool) (hgap : GapN 3 a) : WallCut (lam a) 4 :=
  wallCut_of_gap_cone (G := 3) (d := 4) (by omega) (by omega) (by decide) a hgap

/-- Uniform `GapN 6` white-wall cut at depth `8`. -/
theorem wallCut8_of_gap6 (a : Nat → Bool) (hgap : GapN 6 a) : WallCut (lam a) 8 :=
  wallCut_of_gap_cone (G := 6) (d := 8) (by omega) (by omega) (by decide) a hgap

/-- Uniform `GapN 7` white-wall cut at depth `12`. -/
theorem wallCut12_of_gap7 (a : Nat → Bool) (hgap : GapN 7 a) : WallCut (lam a) 12 :=
  wallCut_of_gap_cone (G := 7) (d := 12) (by omega) (by omega) (by decide) a hgap

/-- Uniform `GapN 11` white-wall cut at depth `20`. -/
theorem wallCut20_of_gap11 (a : Nat → Bool) (hgap : GapN 11 a) : WallCut (lam a) 20 :=
  wallCut_of_gap_cone (G := 11) (d := 20) (by omega) (by omega) (by decide) a hgap

/-! ### 3. Exact `col_drop4` formula and golden (`00`-free) free-bit renormalization -/

/-- Exact column-`5` readout beyond the depth-`4` white-wall cut under `GapN 3`. -/
def col5Expr (a : Nat → Bool) (t : Nat) : Bool :=
  a (t + 2) && (a (t + 1) == a (t + 4))

private theorem col5_twoZero_eq (i j : Fin 6)
    (hcond : (i.val = 5 ∧ j.val = 5) ∨ (i.val ≤ 4 ∧ j.val = 5) ∨ (i.val + 3 ≤ j.val ∧ j.val ≤ 4)) :
    recon (twoZeroStream i.val j.val) 5 0 = col5Expr (twoZeroStream i.val j.val) 0 := by
  revert i j hcond; decide

private theorem zrow_col5_eq_col5Expr (a : Nat → Bool) (hgap : GapN 3 a) (t : Nat) :
    zrow (lam a) t 5 = col5Expr a t := by
  rw [zrow_lam, ← Nat.zero_add t, recon_shift a t 5 0, Nat.zero_add]
  let b : Nat → Bool := fun s => a (s + t)
  obtain ⟨i, j, hcond, hagree⟩ :=
    exists_twoZero_agree (G := 3) (d := 4) (b := b) (gapN_shift hgap t) (by omega)
  have hloc5 : recon b 5 0 = recon (twoZeroStream i.val j.val) 5 0 :=
    recon_local 5 0 fun u hu => hagree (0 + u) (by omega)
  have hlocE : col5Expr b 0 = col5Expr (twoZeroStream i.val j.val) 0 := by
    unfold col5Expr
    rw [hagree (0 + 2) (by omega), hagree (0 + 1) (by omega), hagree (0 + 4) (by omega)]
  have hbE : col5Expr b 0 = col5Expr a t := by
    unfold col5Expr
    dsimp [b]
    rw [Nat.add_comm 2 t, Nat.add_comm 1 t, Nat.add_comm 4 t]
  change recon b 5 0 = col5Expr a t
  rw [hloc5, col5_twoZero_eq i j hcond, ← hlocE, hbE]

/-- Under `GapN 3`, depth `4` is a white-wall cut, column `5` reads `col5Expr a t` at every tick,
and `lam a` from depth `4` on equals `lam (col5Expr a)`. -/
theorem col_drop4 (a : Nat → Bool) (hgap : GapN 3 a) :
    WallCut (lam a) 4 ∧
    (∀ t, zrow (lam a) t 5 = col5Expr a t) ∧
    ∀ k, 1 ≤ k → lam a (4 + k) = lam (col5Expr a) k := by
  have hcut := wallCut4_of_gap3 a hgap
  refine ⟨hcut, zrow_col5_eq_col5Expr a hgap, fun k hk => ?_⟩
  have hrun : ∀ t, zrow (dropRow 4 (lam a)) t 1 = col5Expr a t := by
    intro t
    rw [← zrow_wall_cut hcut t 1 (by omega)]
    exact zrow_col5_eq_col5Expr a hgap t
  have hU := (realization (col5Expr a)).2 (dropRow 4 (lam a)) hrun
  have h := congrFun hU k
  rw [zrow_zero_of_pos _ hk] at h
  exact h

/-- A free-bit stream `f : Nat → Bool` has no consecutive white bits (`00`). -/
def GoldenFree (f : Nat → Bool) : Prop :=
  ∀ s, f s = false → f (s + 1) = true

theorem gapN4_alt_of_goldenFree {f : Nat → Bool} (hf : GoldenFree f) : GapN 4 (alt f) := by
  intro s hs j hj1 hj2
  by_cases hs2 : s % 2 = 0
  · unfold alt at hs
    rw [ite_eq_left hs2] at hs
    cases hs
  · unfold alt at hs
    rw [ite_eq_right hs2] at hs
    unfold alt
    by_cases hj_mod : (s + j) % 2 = 0
    · rw [ite_eq_left hj_mod]
    · rw [ite_eq_right hj_mod, show (s + j) / 2 = s / 2 + 1 by omega]
      exact hf (s / 2) hs

/-- On any golden (`00`-free) free-bit stream `f`, `Theta f` has a depth-`4` white-wall cut and
column `5` reads `f s` on even ticks and `f (s + 1) && f (s + 2)` on odd ticks. -/
theorem theta_drop4_golden {f : Nat → Bool} (hf : GoldenFree f) :
    WallCut (Theta f) 4 ∧
    (∀ s, zrow (Theta f) (2 * s) 5 = f s) ∧
    ∀ s, zrow (Theta f) (2 * s + 1) 5 = (f (s + 1) && f (s + 2)) := by
  have h3 : GapN 3 (alt f) := gapN_mono (by omega) (gapN4_alt_of_goldenFree hf)
  obtain ⟨hcut, hcol5, _⟩ := col_drop4 (alt f) h3
  refine ⟨hcut, fun s => ?_, fun s => ?_⟩
  · unfold Theta
    rw [hcol5 (2 * s)]
    unfold col5Expr alt
    rw [ite_eq_left (show (2 * s + 2) % 2 = 0 by omega),
        ite_eq_right (show (2 * s + 1) % 2 ≠ 0 by omega),
        ite_eq_left (show (2 * s + 4) % 2 = 0 by omega),
        show (2 * s + 1) / 2 = s by omega]
    cases f s <;> rfl
  · unfold Theta
    rw [hcol5 (2 * s + 1)]
    unfold col5Expr alt
    rw [ite_eq_right (show (2 * s + 1 + 2) % 2 ≠ 0 by omega),
        ite_eq_left (show (2 * s + 1 + 1) % 2 = 0 by omega),
        ite_eq_right (show (2 * s + 1 + 4) % 2 ≠ 0 by omega),
        show (2 * s + 1 + 2) / 2 = s + 1 by omega,
        show (2 * s + 1 + 4) / 2 = s + 2 by omega]
    cases f (s + 1) <;> cases f (s + 2) <;> rfl

/-- Under `GoldenFree f`, `dropRow 4 (Theta f)` belongs to `InX` iff `f` is identically `true`. -/
theorem inX_dropRow4_theta_iff {f : Nat → Bool} (hf : GoldenFree f) :
    InX (dropRow 4 (Theta f)) ↔ ∀ s, f s = true := by
  obtain ⟨hcut, heven, _⟩ := theta_drop4_golden hf
  unfold InX
  constructor
  · intro hInX s
    have h1 := hInX s
    rw [← zrow_wall_cut hcut (2 * s) 1 (by omega)] at h1
    simpa [heven s] using h1
  · intro hall s
    rw [← zrow_wall_cut hcut (2 * s) 1 (by omega), heven s, hall s]

/-! ### 4. Sharpness of `G = 3, 6, 7, 11` at depths `4, 8, 12, 20` -/

private def periodicGapStream (period t : Nat) : Bool :=
  decide (t % period ≠ 0)

private theorem not_wallCut_of_witness (a : Nat → Bool) (d t : Nat)
    (h1 : recon a d t = true) (h2 : recon a (d + 1) t = false) :
    ¬ WallCut (lam a) d := by
  intro hcut
  rcases hcut t with hf | ht
  · rw [zrow_lam] at hf; rw [hf] at h1; exact Bool.noConfusion h1
  · rw [zrow_lam] at ht; rw [ht] at h2; exact Bool.noConfusion h2

/-- `GapN 2` fails to force `WallCut (lam a) 4` (`G = 3` is sharp). -/
theorem sharp_gap4 :
    ∃ a, GapN 2 a ∧ ¬ WallCut (lam a) 4 := by
  refine ⟨periodicGapStream 2, ?_,
    not_wallCut_of_witness (periodicGapStream 2) 4 0 (by decide) (by decide)⟩
  intro s hs j hj1 hj2
  unfold periodicGapStream at hs ⊢
  by_cases h0 : s % 2 = 0
  · exact decide_eq_true (by omega)
  · simp [h0] at hs

/-- `GapN 5` fails to force `WallCut (lam a) 8` (`G = 6` is sharp). -/
theorem sharp_gap8 :
    ∃ a, GapN 5 a ∧ ¬ WallCut (lam a) 8 := by
  refine ⟨periodicGapStream 5, ?_,
    not_wallCut_of_witness (periodicGapStream 5) 8 3 (by decide) (by decide)⟩
  intro s hs j hj1 hj2
  unfold periodicGapStream at hs ⊢
  by_cases h0 : s % 5 = 0
  · exact decide_eq_true (by omega)
  · simp [h0] at hs

/-- `GapN 6` fails to force `WallCut (lam a) 12` (`G = 7` is sharp). -/
theorem sharp_gap12 :
    ∃ a, GapN 6 a ∧ ¬ WallCut (lam a) 12 := by
  refine ⟨periodicGapStream 6, ?_,
    not_wallCut_of_witness (periodicGapStream 6) 12 1 (by decide) (by decide)⟩
  intro s hs j hj1 hj2
  unfold periodicGapStream at hs ⊢
  by_cases h0 : s % 6 = 0
  · exact decide_eq_true (by omega)
  · simp [h0] at hs

/-- `GapN 10` fails to force `WallCut (lam a) 20` (`G = 11` is sharp). -/
theorem sharp_gap20 :
    ∃ a, GapN 10 a ∧ ¬ WallCut (lam a) 20 := by
  refine ⟨periodicGapStream 10, ?_,
    not_wallCut_of_witness (periodicGapStream 10) 20 0 (by decide) (by decide)⟩
  intro s hs j hj1 hj2
  unfold periodicGapStream at hs ⊢
  by_cases h0 : s % 10 = 0
  · exact decide_eq_true (by omega)
  · simp [h0] at hs

/-! ### 5. Single-zero impulse equivalence, 2-line defect recurrence, and exclusions -/

/-- Single-zero stream: `false` at tick `z₀` and `true` everywhere else. -/
def impulse (z₀ t : Nat) : Bool :=
  decide (t ≠ z₀)

theorem gapN_impulse (G z₀ : Nat) : GapN G (impulse z₀) := by
  intro s hs j hj1 _
  unfold impulse at hs ⊢
  by_cases hsz : s = z₀
  · subst hsz
    exact decide_eq_true (by omega)
  · simp [hsz] at hs

private theorem recon_impulse_gt (z₀ d t : Nat) (ht : z₀ < t) :
    recon (impulse z₀) d t = stripe d := by
  rw [← Nat.zero_add t, recon_shift (impulse z₀) t d 0]
  rw [recon_local (b := fun _ => true) d 0 (fun j _ => by
    unfold impulse
    exact decide_eq_true (by omega))]
  exact recon_all_true d 0

private theorem recon_impulse_lt_left (z₀ d t : Nat) (ht : t + d ≤ z₀) :
    recon (impulse z₀) d t = stripe d := by
  rw [← Nat.zero_add t, recon_shift (impulse z₀) t d 0]
  rw [recon_local (b := fun _ => true) d 0 (fun j hj => by
    unfold impulse
    exact decide_eq_true (by omega))]
  exact recon_all_true d 0

/-- For every depth `d ≥ 1`, a uniform `GapN G` white-wall cut exists at depth `d` iff the
single-zero impulse `impulse d` has a white-wall cut at depth `d`. -/
theorem exists_gap_wallCut_iff_impulse {d : Nat} (hd : 1 ≤ d) :
    (∃ G, ∀ a, GapN G a → WallCut (lam a) d) ↔ WallCut (lam (impulse d)) d := by
  constructor
  · rintro ⟨G, hG⟩
    exact hG (impulse d) (gapN_impulse G d)
  · intro himp
    refine ⟨d + 1, fun a ha => ?_⟩
    rw [wallCut_iff_no_adj_black _ hd]
    intro t ⟨ht1, ht2⟩
    rw [zrow_lam] at ht1
    rw [zrow_lam] at ht2
    let b : Nat → Bool := fun s => a (s + t)
    have hb1 : recon b d 0 = true := by
      dsimp [b]; rw [← recon_shift a t d 0, Nat.zero_add]; exact ht1
    have hb2 : recon b d 1 = true := by
      dsimp [b]; rw [← recon_shift a t d 1, show 1 + t = t + 1 by omega]; exact ht2
    have hgap_b : GapN (d + 1) b := gapN_shift ha t
    cases hz1 : findZeroFrom b 0 (d + 1) with
    | none =>
        have hcone0 : ∀ u, u < d → b (0 + u) = (fun _ : Nat => true) (0 + u) := fun u hu =>
          findZeroFrom_none 0 (d + 1) hz1 (0 + u) (by omega) (by omega)
        have h0 : recon b d 0 = stripe d := by
          rw [recon_local (b := fun _ => true) d 0 hcone0, recon_all_true]
        have hodd : d % 2 = 1 := by
          have hstr : stripe d = true := by rw [← h0]; exact hb1
          unfold stripe at hstr
          rcases Nat.mod_two_eq_zero_or_one d with h2 | h2
          · simp [h2] at hstr
          · exact h2
        have hbad1 : recon (impulse d) d (d + 1) = true := by
          rw [recon_impulse_gt d d (d + 1) (by omega), stripe_odd hodd]
        have hbad2 : recon (impulse d) d (d + 2) = true := by
          rw [recon_impulse_gt d d (d + 2) (by omega), stripe_odd hodd]
        exact (wallCut_iff_no_adj_black (lam (impulse d)) hd).1 himp (d + 1)
          ⟨by rw [zrow_lam]; exact hbad1, by rw [zrow_lam]; exact hbad2⟩
    | some i =>
        obtain ⟨hi0, hi1, hbi, hbefore_i⟩ := findZeroFrom_some 0 (d + 1) i hz1
        have huniq : ∀ s, s ≤ d → b s = impulse d (s + (d - i)) := by
          intro s hsd
          unfold impulse
          by_cases hsi : s = i
          · subst hsi
            have hidx : s + (d - s) = d := by omega
            simp [hbi, hidx]
          · have hbtrue : b s = true := by
              by_cases hlt : s < i
              · exact hbefore_i s (by omega) hlt
              · have htr := hgap_b i hbi (s - i) (by omega) (by omega)
                rwa [show i + (s - i) = s by omega] at htr
            rw [hbtrue]
            exact (decide_eq_true (by omega)).symm
        have hloc0 : recon b d 0 = recon (impulse d) d (d - i) := by
          rw [← Nat.zero_add (d - i), recon_shift (impulse d) (d - i) d 0]
          exact recon_local d 0 fun u hu => huniq (0 + u) (by omega)
        have hloc1 : recon b d 1 = recon (impulse d) d ((d - i) + 1) := by
          rw [show (d - i) + 1 = 1 + (d - i) by omega, recon_shift (impulse d) (d - i) d 1]
          exact recon_local d 1 fun u hu => huniq (1 + u) (by omega)
        have hno_imp := (wallCut_iff_no_adj_black (lam (impulse d)) hd).1 himp (d - i)
        exact hno_imp ⟨by rw [zrow_lam, ← hloc0]; exact hb1, by rw [zrow_lam, ← hloc1]; exact hb2⟩

/-- Two-line integer defect recurrence for the single-zero impulse (`A₀ = 0, B₀ = 1`). -/
def defectPair : Nat → Nat × Nat
  | 0 => (0, 1)
  | k + 1 =>
      let (A, B) := defectPair k
      let A' := (B <<< 1) ^^^ (B ^^^ (B &&& A))
      let B' := (A' <<< 1) ^^^ (B ^^^ (B &&& A'))
      (A', B')

def defectA (k : Nat) : Nat := (defectPair k).1
def defectB (k : Nat) : Nat := (defectPair k).2

private theorem testBit_shiftLeft_one_zero (X : Nat) : (X <<< 1).testBit 0 = false := by
  simp

private theorem testBit_shiftLeft_one_succ (X m : Nat) : (X <<< 1).testBit (m + 1) = X.testBit m := by
  simp [Nat.testBit_shiftLeft]

private theorem one_testBit_succ (m : Nat) : (1 : Nat).testBit (m + 1) = false := by
  apply Nat.testBit_lt_two_pow
  have : 2 ^ 1 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem defect_high_zero : ∀ k,
    (∀ u, 2 * k ≤ u → (defectA k).testBit u = false) ∧
    (∀ u, 2 * k + 1 ≤ u → (defectB k).testBit u = false)
  | 0 => by
      refine ⟨fun u _ => by simp [defectA, defectPair], fun u hu => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, u = m + 1 := ⟨u - 1, by omega⟩
      exact one_testBit_succ m
  | k + 1 => by
      obtain ⟨ihA, ihB⟩ := defect_high_zero k
      have hA' : ∀ u, 2 * (k + 1) ≤ u → (defectA (k + 1)).testBit u = false := by
        intro u hu
        obtain ⟨m, rfl⟩ : ∃ m, u = m + 1 := ⟨u - 1, by omega⟩
        have hd : (defectA (k + 1)).testBit (m + 1) =
            (((defectB k) <<< 1) ^^^ ((defectB k) ^^^ ((defectB k) &&& (defectA k)))).testBit (m + 1) := rfl
        rw [hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, testBit_shiftLeft_one_succ,
          ihB m (by omega), ihB (m + 1) (by omega)]
        rfl
      refine ⟨hA', fun u hu => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, u = m + 1 := ⟨u - 1, by omega⟩
      have hd : (defectB (k + 1)).testBit (m + 1) =
          (((defectA (k + 1)) <<< 1) ^^^ ((defectB k) ^^^ ((defectB k) &&& (defectA (k + 1))))).testBit (m + 1) := rfl
      rw [hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, testBit_shiftLeft_one_succ,
        hA' m (by omega), ihB (m + 1) (by omega)]
      rfl

private theorem recon_impulse_eq_defect (z₀ : Nat) :
    ∀ k,
      (∀ u, u ≤ z₀ → recon (impulse z₀) (2 * k) (z₀ - u) = (defectA k).testBit u) ∧
      (∀ u, u ≤ z₀ → recon (impulse z₀) (2 * k + 1) (z₀ - u) = !(defectB k).testBit u)
  | 0 => by
      refine ⟨fun u _ => by simp [defectA, defectPair, recon], fun u _ => ?_⟩
      change impulse z₀ (z₀ - u) = !(1 : Nat).testBit u
      cases u with
      | zero =>
          rw [Nat.sub_zero]
          have h1 : impulse z₀ z₀ = false := by unfold impulse; simp
          have h2 : (!(1 : Nat).testBit 0) = false := by decide
          rw [h1, h2]
      | succ m =>
          rw [one_testBit_succ m]
          unfold impulse
          exact decide_eq_true (by omega)
  | k + 1 => by
      obtain ⟨ihA, ihB⟩ := recon_impulse_eq_defect z₀ k
      have hA1 : ∀ u, u ≤ z₀ → recon (impulse z₀) (2 * (k + 1)) (z₀ - u) = (defectA (k + 1)).testBit u := by
        intro u hu
        rw [show 2 * (k + 1) = (2 * k) + 2 by omega, recon_two, ihB u hu, ihA u hu]
        have hd : (defectA (k + 1)).testBit u =
            (((defectB k) <<< 1) ^^^ ((defectB k) ^^^ ((defectB k) &&& (defectA k)))).testBit u := rfl
        rw [hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and]
        cases u with
        | zero =>
            rw [Nat.sub_zero, recon_impulse_gt z₀ (2 * k + 1) (z₀ + 1) (by omega),
              stripe_odd (show (2 * k + 1) % 2 = 1 by omega), testBit_shiftLeft_one_zero]
            generalize (defectB k).testBit 0 = b0
            generalize (defectA k).testBit 0 = a0
            cases b0 <;> cases a0 <;> rfl
        | succ m =>
            rw [show z₀ - (m + 1) + 1 = z₀ - m by omega, ihB m (by omega), testBit_shiftLeft_one_succ]
            generalize (defectB k).testBit m = bm
            generalize (defectB k).testBit (m + 1) = bm1
            generalize (defectA k).testBit (m + 1) = am1
            cases bm <;> cases bm1 <;> cases am1 <;> rfl
      refine ⟨hA1, fun u hu => ?_⟩
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, recon_two,
        show (2 * k + 1) + 1 = 2 * (k + 1) by omega, hA1 u hu, ihB u hu]
      have hd : (defectB (k + 1)).testBit u =
          (((defectA (k + 1)) <<< 1) ^^^ ((defectB k) ^^^ ((defectB k) &&& (defectA (k + 1))))).testBit u := rfl
      rw [hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and]
      cases u with
      | zero =>
          rw [Nat.sub_zero, recon_impulse_gt z₀ (2 * (k + 1)) (z₀ + 1) (by omega),
            stripe_even (show (2 * (k + 1)) % 2 = 0 by omega), testBit_shiftLeft_one_zero]
          generalize (defectB k).testBit 0 = b0
          generalize (defectA (k + 1)).testBit 0 = a0
          cases b0 <;> cases a0 <;> rfl
      | succ m =>
          rw [show z₀ - (m + 1) + 1 = z₀ - m by omega, hA1 m (by omega), testBit_shiftLeft_one_succ]
          generalize (defectA (k + 1)).testBit m = am
          generalize (defectB k).testBit (m + 1) = bm1
          generalize (defectA (k + 1)).testBit (m + 1) = am1
          cases am <;> cases bm1 <;> cases am1 <;> rfl

private theorem testBit_and_shiftLeft_one_iff_adj (x : Nat) :
    (x &&& (x <<< 1)) = 0 ↔ ∀ u, ¬(x.testBit u = true ∧ x.testBit (u + 1) = true) := by
  constructor
  · intro h0 u ⟨hu, hu1⟩
    have hb : (x &&& (x <<< 1)).testBit (u + 1) = true := by
      rw [Nat.testBit_and, testBit_shiftLeft_one_succ, hu, hu1]
      rfl
    rw [h0, Nat.zero_testBit] at hb
    cases hb
  · intro hno
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
        rw [Nat.testBit_and, testBit_shiftLeft_one_zero, Bool.and_false]
        rfl
    | succ u =>
        rw [Nat.testBit_and, testBit_shiftLeft_one_succ]
        have hn := hno u
        cases h1 : x.testBit u <;> cases h2 : x.testBit (u + 1) <;> simp_all

/-- At even depth `2 * k` (`k ≥ 1`), `WallCut (lam (impulse (2 * k))) (2 * k)` holds iff
`(defectA k &&& (defectA k <<< 1)) = 0`. -/
theorem wallCut_impulse_even_iff_defectA {k : Nat} (hk : 1 ≤ k) :
    WallCut (lam (impulse (2 * k))) (2 * k) ↔ (defectA k &&& (defectA k <<< 1)) = 0 := by
  rw [wallCut_iff_no_adj_black _ (by omega), testBit_and_shiftLeft_one_iff_adj]
  constructor
  · intro hno u ⟨hu, hu1⟩
    have hu1_lt : u + 1 < 2 * k := by
      refine Classical.byContradiction fun hge => ?_
      have hf := (defect_high_zero k).1 (u + 1) (by omega)
      rw [hf] at hu1
      cases hu1
    have ht1 : recon (impulse (2 * k)) (2 * k) (2 * k - (u + 1)) = true := by
      rw [(recon_impulse_eq_defect (2 * k) k).1 (u + 1) (by omega)]
      exact hu1
    have ht2 : recon (impulse (2 * k)) (2 * k) ((2 * k - (u + 1)) + 1) = true := by
      rw [show (2 * k - (u + 1)) + 1 = 2 * k - u by omega,
        (recon_impulse_eq_defect (2 * k) k).1 u (by omega)]
      exact hu
    exact hno (2 * k - (u + 1)) ⟨by rw [zrow_lam]; exact ht1, by rw [zrow_lam]; exact ht2⟩
  · intro hno t ⟨ht1, ht2⟩
    rw [zrow_lam] at ht1
    rw [zrow_lam] at ht2
    by_cases ht_gt : 2 * k < t
    · rw [recon_impulse_gt (2 * k) (2 * k) t ht_gt, stripe_even (by omega)] at ht1
      cases ht1
    · by_cases ht_zero : t = 0
      · subst ht_zero
        rw [recon_impulse_lt_left (2 * k) (2 * k) 0 (by omega), stripe_even (by omega)] at ht1
        cases ht1
      · by_cases ht2_gt : 2 * k < t + 1
        · rw [recon_impulse_gt (2 * k) (2 * k) (t + 1) ht2_gt, stripe_even (by omega)] at ht2
          cases ht2
        · let u := 2 * k - (t + 1)
          have hu_hi : (defectA k).testBit u = true := by
            rw [← (recon_impulse_eq_defect (2 * k) k).1 u (by omega)]
            simpa [u, show 2 * k - (2 * k - (t + 1)) = t + 1 by omega] using ht2
          have hu1_hi : (defectA k).testBit (u + 1) = true := by
            rw [← (recon_impulse_eq_defect (2 * k) k).1 (u + 1) (by omega)]
            simpa [u, show 2 * k - (2 * k - (t + 1) + 1) = t by omega] using ht1
          exact hno u ⟨hu_hi, hu1_hi⟩

/-- No uniform `GapN G` white-wall cut exists at any odd depth `d`. -/
theorem no_gap_wallCut_odd {d : Nat} (hd : d % 2 = 1) :
    ¬ ∃ G, ∀ a, GapN G a → WallCut (lam a) d := by
  rintro ⟨G, hG⟩
  have hcut := hG (impulse d) (gapN_impulse G d)
  have hno := (wallCut_iff_no_adj_black (lam (impulse d)) (by omega)).1 hcut (d + 1)
  apply hno
  refine ⟨?_, ?_⟩
  · rw [zrow_lam, recon_impulse_gt d d (d + 1) (by omega), stripe_odd hd]
  · rw [zrow_lam, recon_impulse_gt d d (d + 2) (by omega), stripe_odd hd]

private theorem defect_top_two : ∀ k, 1 ≤ k →
    (defectA k).testBit (2 * k - 1) = true ∧
    (defectB k).testBit (2 * k) = true ∧
    (defectA k).testBit (2 * k - 2) = decide (k % 2 = 1) ∧
    (defectB k).testBit (2 * k - 1) = decide (k % 2 = 1)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by decide
  | k + 2, _ => by
      obtain ⟨hA1, hB1, hA2, hB2⟩ := defect_top_two (k + 1) (by omega)
      have hz := defect_high_zero (k + 1)
      have hAn1 : (defectA (k + 2)).testBit (2 * (k + 2) - 1) = true := by
        rw [show 2 * (k + 2) - 1 = (2 * (k + 1)) + 1 by omega]
        have hd : (defectA (k + 2)).testBit (2 * (k + 1) + 1) =
            (((defectB (k + 1)) <<< 1) ^^^ ((defectB (k + 1)) ^^^
              ((defectB (k + 1)) &&& (defectA (k + 1))))).testBit (2 * (k + 1) + 1) := rfl
        rw [hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, testBit_shiftLeft_one_succ,
          hB1, hz.2 (2 * (k + 1) + 1) (by omega)]
        rfl
      have hBn1 : (defectB (k + 2)).testBit (2 * (k + 2)) = true := by
        rw [show 2 * (k + 2) = (2 * (k + 2) - 1) + 1 by omega]
        have hd : (defectB (k + 2)).testBit ((2 * (k + 2) - 1) + 1) =
            (((defectA (k + 2)) <<< 1) ^^^ ((defectB (k + 1)) ^^^
              ((defectB (k + 1)) &&& (defectA (k + 2))))).testBit ((2 * (k + 2) - 1) + 1) := rfl
        rw [hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, testBit_shiftLeft_one_succ,
          hAn1, hz.2 ((2 * (k + 2) - 1) + 1) (by omega)]
        rfl
      have hAn2 : (defectA (k + 2)).testBit (2 * (k + 2) - 2) = decide ((k + 2) % 2 = 1) := by
        rw [show 2 * (k + 2) - 2 = (2 * (k + 1) - 1) + 1 by omega]
        have hd : (defectA (k + 2)).testBit ((2 * (k + 1) - 1) + 1) =
            (((defectB (k + 1)) <<< 1) ^^^ ((defectB (k + 1)) ^^^
              ((defectB (k + 1)) &&& (defectA (k + 1))))).testBit ((2 * (k + 1) - 1) + 1) := rfl
        rw [hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, testBit_shiftLeft_one_succ,
          hB2, show (2 * (k + 1) - 1) + 1 = 2 * (k + 1) by omega, hB1,
          hz.1 (2 * (k + 1)) (by omega)]
        rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
        · have m1 : (k + 1) % 2 = 1 := by omega
          have m2 : (k + 2) % 2 = 0 := by omega
          simp [m1, m2]
        · have m1 : (k + 1) % 2 = 0 := by omega
          have m2 : (k + 2) % 2 = 1 := by omega
          simp [m1, m2]
      have hBn2 : (defectB (k + 2)).testBit (2 * (k + 2) - 1) = decide ((k + 2) % 2 = 1) := by
        rw [show 2 * (k + 2) - 1 = (2 * (k + 2) - 2) + 1 by omega]
        have hd : (defectB (k + 2)).testBit ((2 * (k + 2) - 2) + 1) =
            (((defectA (k + 2)) <<< 1) ^^^ ((defectB (k + 1)) ^^^
              ((defectB (k + 1)) &&& (defectA (k + 2))))).testBit ((2 * (k + 2) - 2) + 1) := rfl
        rw [hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, testBit_shiftLeft_one_succ,
          hAn2, hz.2 ((2 * (k + 2) - 2) + 1) (by omega)]
        cases decide ((k + 2) % 2 = 1) <;> rfl
      exact ⟨hAn1, hBn1, hAn2, hBn2⟩

/-- Every depth `d ≥ 1` with `d % 4 ≠ 0` admits no uniform `GapN G` white-wall cut. -/
theorem no_gap_wallCut_of_mod_four_ne_zero {d : Nat} (hd1 : 1 ≤ d) (h4 : d % 4 ≠ 0) :
    ¬ ∃ G, ∀ a, GapN G a → WallCut (lam a) d := by
  rcases Nat.mod_two_eq_zero_or_one d with hev | hodd
  · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
    have hk_odd : k % 2 = 1 := by omega
    rintro ⟨G, hG⟩
    have hcut := hG (impulse (2 * k)) (gapN_impulse G (2 * k))
    have hdef0 := (wallCut_impulse_even_iff_defectA (k := k) (by omega)).1 hcut
    have hno := (testBit_and_shiftLeft_one_iff_adj (defectA k)).1 hdef0 (2 * k - 2)
    obtain ⟨ht1, _, ht2, _⟩ := defect_top_two k (by omega)
    rw [hk_odd] at ht2
    exact hno ⟨ht2, by simpa [show (2 * k - 2) + 1 = 2 * k - 1 by omega] using ht1⟩
  · exact no_gap_wallCut_odd hodd

private structure Vec10 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  b6 : Bool
  b7 : Bool
  b8 : Bool
  b9 : Bool
  deriving DecidableEq

private def andNotB (x y : Bool) : Bool := xor x (x && y)

private def bindB {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | true => k true
  | false => k false

private theorem bindB_eq {α : Type} (b : Bool) (k : Bool → α) : bindB b k = k b := by
  cases b <;> rfl

private def bindVec10 {α : Type} (v : Vec10) (k : Vec10 → α) : α :=
  bindB v.b0 fun x0 => bindB v.b1 fun x1 => bindB v.b2 fun x2 => bindB v.b3 fun x3 =>
  bindB v.b4 fun x4 => bindB v.b5 fun x5 => bindB v.b6 fun x6 => bindB v.b7 fun x7 =>
  bindB v.b8 fun x8 => bindB v.b9 fun x9 => k ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩

private theorem bindVec10_eq {α : Type} (v : Vec10) (k : Vec10 → α) : bindVec10 v k = k v := by
  unfold bindVec10
  simp only [bindB_eq]

private def topStepA (a b : Vec10) : Vec10 := {
  b0 := xor b.b0 (andNotB false false)
  b1 := xor b.b1 (andNotB b.b0 false)
  b2 := xor b.b2 (andNotB b.b1 a.b0)
  b3 := xor b.b3 (andNotB b.b2 a.b1)
  b4 := xor b.b4 (andNotB b.b3 a.b2)
  b5 := xor b.b5 (andNotB b.b4 a.b3)
  b6 := xor b.b6 (andNotB b.b5 a.b4)
  b7 := xor b.b7 (andNotB b.b6 a.b5)
  b8 := xor b.b8 (andNotB b.b7 a.b6)
  b9 := xor b.b9 (andNotB b.b8 a.b7)
}

private def topStepB (b a' : Vec10) : Vec10 := {
  b0 := xor a'.b0 (andNotB false false)
  b1 := xor a'.b1 (andNotB false a'.b0)
  b2 := xor a'.b2 (andNotB b.b0 a'.b1)
  b3 := xor a'.b3 (andNotB b.b1 a'.b2)
  b4 := xor a'.b4 (andNotB b.b2 a'.b3)
  b5 := xor a'.b5 (andNotB b.b3 a'.b4)
  b6 := xor a'.b6 (andNotB b.b4 a'.b5)
  b7 := xor a'.b7 (andNotB b.b5 a'.b6)
  b8 := xor a'.b8 (andNotB b.b6 a'.b7)
  b9 := xor a'.b9 (andNotB b.b7 a'.b8)
}

private def topStep10 (st : Vec10 × Vec10) : Vec10 × Vec10 :=
  bindVec10 st.1 fun a =>
  bindVec10 st.2 fun b =>
  bindVec10 (topStepA a b) fun a' =>
  bindVec10 (topStepB b a') fun b' =>
  (a', b')

private def extractVec10A (k : Nat) : Vec10 :=
  let A := defectA k
  { b0 := A.testBit (2 * k - 1), b1 := A.testBit (2 * k - 2),
    b2 := A.testBit (2 * k - 3), b3 := A.testBit (2 * k - 4),
    b4 := A.testBit (2 * k - 5), b5 := A.testBit (2 * k - 6),
    b6 := A.testBit (2 * k - 7), b7 := A.testBit (2 * k - 8),
    b8 := A.testBit (2 * k - 9), b9 := A.testBit (2 * k - 10) }

private def extractVec10B (k : Nat) : Vec10 :=
  let B := defectB k
  { b0 := B.testBit (2 * k), b1 := B.testBit (2 * k - 1),
    b2 := B.testBit (2 * k - 2), b3 := B.testBit (2 * k - 3),
    b4 := B.testBit (2 * k - 4), b5 := B.testBit (2 * k - 5),
    b6 := B.testBit (2 * k - 6), b7 := B.testBit (2 * k - 7),
    b8 := B.testBit (2 * k - 8), b9 := B.testBit (2 * k - 9) }

private def topIter10 : Nat → Vec10 × Vec10
  | 0 => (extractVec10A 5, extractVec10B 5)
  | m + 1 => topStep10 (topIter10 m)

private theorem step_bitA_eq (k j : Nat) (hk : 5 ≤ k) (hj : j ≤ 9) :
    (defectA (k + 1)).testBit (2 * (k + 1) - 1 - j) =
      xor ((defectB k).testBit (2 * k - j))
        (andNotB
          (if j = 0 then false else (defectB k).testBit (2 * k - (j - 1)))
          (if j ≤ 1 then false else (defectA k).testBit (2 * k - 1 - (j - 2)))) := by
  have hsh_idx : 2 * (k + 1) - 1 - j = (2 * k - j) + 1 := by omega
  rw [hsh_idx]
  have hd : (defectA (k + 1)).testBit ((2 * k - j) + 1) =
      (((defectB k) <<< 1) ^^^ ((defectB k) ^^^ ((defectB k) &&& (defectA k)))).testBit ((2 * k - j) + 1) := rfl
  rw [hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, testBit_shiftLeft_one_succ]
  unfold andNotB
  have hz := defect_high_zero k
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.sub_zero, ite_true, Nat.zero_le, hz.2 (2 * k + 1) (by omega),
      hz.1 (2 * k + 1) (by omega)]
  · by_cases hj1 : j ≤ 1
    · have hj_eq1 : j = 1 := by omega
      subst hj_eq1
      simp only [Nat.reduceEqDiff, ite_false, Nat.le_refl, ite_true, Nat.sub_self, Nat.sub_zero,
        show (2 * k - 1) + 1 = 2 * k by omega, hz.1 (2 * k) (by omega)]
    · simp only [hj0, hj1, ite_false, show (2 * k - j) + 1 = 2 * k - (j - 1) by omega,
        show 2 * k - (j - 1) = 2 * k - 1 - (j - 2) by omega]

private theorem step_bitB_eq (k j : Nat) (hk : 5 ≤ k) (hj : j ≤ 9) :
    (defectB (k + 1)).testBit (2 * (k + 1) - j) =
      xor ((defectA (k + 1)).testBit (2 * (k + 1) - 1 - j))
        (andNotB
          (if j ≤ 1 then false else (defectB k).testBit (2 * k - (j - 2)))
          (if j = 0 then false else (defectA (k + 1)).testBit (2 * (k + 1) - 1 - (j - 1)))) := by
  have hsh_idx : 2 * (k + 1) - j = (2 * (k + 1) - 1 - j) + 1 := by omega
  rw [hsh_idx]
  have hd : (defectB (k + 1)).testBit ((2 * (k + 1) - 1 - j) + 1) =
      (((defectA (k + 1)) <<< 1) ^^^ ((defectB k) ^^^
        ((defectB k) &&& (defectA (k + 1))))).testBit ((2 * (k + 1) - 1 - j) + 1) := rfl
  rw [hd, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, testBit_shiftLeft_one_succ]
  unfold andNotB
  have hz0 := defect_high_zero k
  have hz1 := defect_high_zero (k + 1)
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.sub_zero, ite_true, Nat.zero_le,
      show (2 * (k + 1) - 1) + 1 = 2 * (k + 1) by omega,
      hz0.2 (2 * (k + 1)) (by omega), hz1.1 (2 * (k + 1)) (by omega)]
  · by_cases hj1 : j ≤ 1
    · have hj_eq1 : j = 1 := by omega
      subst hj_eq1
      simp only [Nat.reduceEqDiff, ite_false, Nat.le_refl, ite_true, Nat.sub_self, Nat.sub_zero,
        show (2 * (k + 1) - 1 - 1) + 1 = 2 * (k + 1) - 1 by omega,
        hz0.2 (2 * (k + 1) - 1) (by omega)]
    · simp only [hj0, hj1, ite_false]
      have e1 : (2 * (k + 1) - 1 - j) + 1 = 2 * k - (j - 2) := by omega
      have e2 : (2 * (k + 1) - 1 - j) + 1 = 2 * (k + 1) - 1 - (j - 1) := by omega
      rw [congrArg (defectB k).testBit e1, congrArg (defectA (k + 1)).testBit e2]

private theorem topStepA_eq (k : Nat) (hk : 5 ≤ k) :
    topStepA (extractVec10A k) (extractVec10B k) = extractVec10A (k + 1) := by
  have e0 : xor ((defectB k).testBit (2 * k)) (andNotB false false) =
      (defectA (k + 1)).testBit (2 * (k + 1) - 1) := by
    rw [show 2 * (k + 1) - 1 = 2 * (k + 1) - 1 - 0 by omega, step_bitA_eq k 0 hk (by omega)]; simp
  have e1 : xor ((defectB k).testBit (2 * k - 1)) (andNotB ((defectB k).testBit (2 * k)) false) =
      (defectA (k + 1)).testBit (2 * (k + 1) - 2) := by
    rw [show 2 * (k + 1) - 2 = 2 * (k + 1) - 1 - 1 by omega, step_bitA_eq k 1 hk (by omega)]; simp
  have e2 : xor ((defectB k).testBit (2 * k - 2)) (andNotB ((defectB k).testBit (2 * k - 1)) ((defectA k).testBit (2 * k - 1))) =
      (defectA (k + 1)).testBit (2 * (k + 1) - 3) := by
    rw [show 2 * (k + 1) - 3 = 2 * (k + 1) - 1 - 2 by omega, step_bitA_eq k 2 hk (by omega)]; simp
  have e3 : xor ((defectB k).testBit (2 * k - 3)) (andNotB ((defectB k).testBit (2 * k - 2)) ((defectA k).testBit (2 * k - 2))) =
      (defectA (k + 1)).testBit (2 * (k + 1) - 4) := by
    rw [show 2 * (k + 1) - 4 = 2 * (k + 1) - 1 - 3 by omega, step_bitA_eq k 3 hk (by omega)]; simp [Nat.sub_sub]
  have e4 : xor ((defectB k).testBit (2 * k - 4)) (andNotB ((defectB k).testBit (2 * k - 3)) ((defectA k).testBit (2 * k - 3))) =
      (defectA (k + 1)).testBit (2 * (k + 1) - 5) := by
    rw [show 2 * (k + 1) - 5 = 2 * (k + 1) - 1 - 4 by omega, step_bitA_eq k 4 hk (by omega)]; simp [Nat.sub_sub]
  have e5 : xor ((defectB k).testBit (2 * k - 5)) (andNotB ((defectB k).testBit (2 * k - 4)) ((defectA k).testBit (2 * k - 4))) =
      (defectA (k + 1)).testBit (2 * (k + 1) - 6) := by
    rw [show 2 * (k + 1) - 6 = 2 * (k + 1) - 1 - 5 by omega, step_bitA_eq k 5 hk (by omega)]; simp [Nat.sub_sub]
  have e6 : xor ((defectB k).testBit (2 * k - 6)) (andNotB ((defectB k).testBit (2 * k - 5)) ((defectA k).testBit (2 * k - 5))) =
      (defectA (k + 1)).testBit (2 * (k + 1) - 7) := by
    rw [show 2 * (k + 1) - 7 = 2 * (k + 1) - 1 - 6 by omega, step_bitA_eq k 6 hk (by omega)]; simp [Nat.sub_sub]
  have e7 : xor ((defectB k).testBit (2 * k - 7)) (andNotB ((defectB k).testBit (2 * k - 6)) ((defectA k).testBit (2 * k - 6))) =
      (defectA (k + 1)).testBit (2 * (k + 1) - 8) := by
    rw [show 2 * (k + 1) - 8 = 2 * (k + 1) - 1 - 7 by omega, step_bitA_eq k 7 hk (by omega)]; simp [Nat.sub_sub]
  have e8 : xor ((defectB k).testBit (2 * k - 8)) (andNotB ((defectB k).testBit (2 * k - 7)) ((defectA k).testBit (2 * k - 7))) =
      (defectA (k + 1)).testBit (2 * (k + 1) - 9) := by
    rw [show 2 * (k + 1) - 9 = 2 * (k + 1) - 1 - 8 by omega, step_bitA_eq k 8 hk (by omega)]; simp [Nat.sub_sub]
  have e9 : xor ((defectB k).testBit (2 * k - 9)) (andNotB ((defectB k).testBit (2 * k - 8)) ((defectA k).testBit (2 * k - 8))) =
      (defectA (k + 1)).testBit (2 * (k + 1) - 10) := by
    rw [show 2 * (k + 1) - 10 = 2 * (k + 1) - 1 - 9 by omega, step_bitA_eq k 9 hk (by omega)]; simp [Nat.sub_sub]
  unfold topStepA extractVec10A extractVec10B
  dsimp only
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]

private theorem topStepB_eq (k : Nat) (hk : 5 ≤ k) :
    topStepB (extractVec10B k) (extractVec10A (k + 1)) = extractVec10B (k + 1) := by
  have f0 : xor ((defectA (k + 1)).testBit (2 * (k + 1) - 1)) (andNotB false false) =
      (defectB (k + 1)).testBit (2 * (k + 1)) := by
    rw [show 2 * (k + 1) = 2 * (k + 1) - 0 by omega, step_bitB_eq k 0 hk (by omega)]; simp
  have f1 : xor ((defectA (k + 1)).testBit (2 * (k + 1) - 2)) (andNotB false ((defectA (k + 1)).testBit (2 * (k + 1) - 1))) =
      (defectB (k + 1)).testBit (2 * (k + 1) - 1) := by
    rw [step_bitB_eq k 1 hk (by omega)]; simp [Nat.sub_sub]
  have f2 : xor ((defectA (k + 1)).testBit (2 * (k + 1) - 3)) (andNotB ((defectB k).testBit (2 * k)) ((defectA (k + 1)).testBit (2 * (k + 1) - 2))) =
      (defectB (k + 1)).testBit (2 * (k + 1) - 2) := by
    rw [step_bitB_eq k 2 hk (by omega)]; simp [Nat.sub_sub]
  have f3 : xor ((defectA (k + 1)).testBit (2 * (k + 1) - 4)) (andNotB ((defectB k).testBit (2 * k - 1)) ((defectA (k + 1)).testBit (2 * (k + 1) - 3))) =
      (defectB (k + 1)).testBit (2 * (k + 1) - 3) := by
    rw [step_bitB_eq k 3 hk (by omega)]; simp [Nat.sub_sub]
  have f4 : xor ((defectA (k + 1)).testBit (2 * (k + 1) - 5)) (andNotB ((defectB k).testBit (2 * k - 2)) ((defectA (k + 1)).testBit (2 * (k + 1) - 4))) =
      (defectB (k + 1)).testBit (2 * (k + 1) - 4) := by
    rw [step_bitB_eq k 4 hk (by omega)]; simp [Nat.sub_sub]
  have f5 : xor ((defectA (k + 1)).testBit (2 * (k + 1) - 6)) (andNotB ((defectB k).testBit (2 * k - 3)) ((defectA (k + 1)).testBit (2 * (k + 1) - 5))) =
      (defectB (k + 1)).testBit (2 * (k + 1) - 5) := by
    rw [step_bitB_eq k 5 hk (by omega)]; simp [Nat.sub_sub]
  have f6 : xor ((defectA (k + 1)).testBit (2 * (k + 1) - 7)) (andNotB ((defectB k).testBit (2 * k - 4)) ((defectA (k + 1)).testBit (2 * (k + 1) - 6))) =
      (defectB (k + 1)).testBit (2 * (k + 1) - 6) := by
    rw [step_bitB_eq k 6 hk (by omega)]; simp [Nat.sub_sub]
  have f7 : xor ((defectA (k + 1)).testBit (2 * (k + 1) - 8)) (andNotB ((defectB k).testBit (2 * k - 5)) ((defectA (k + 1)).testBit (2 * (k + 1) - 7))) =
      (defectB (k + 1)).testBit (2 * (k + 1) - 7) := by
    rw [step_bitB_eq k 7 hk (by omega)]; simp [Nat.sub_sub]
  have f8 : xor ((defectA (k + 1)).testBit (2 * (k + 1) - 9)) (andNotB ((defectB k).testBit (2 * k - 6)) ((defectA (k + 1)).testBit (2 * (k + 1) - 8))) =
      (defectB (k + 1)).testBit (2 * (k + 1) - 8) := by
    rw [step_bitB_eq k 8 hk (by omega)]; simp [Nat.sub_sub]
  have f9 : xor ((defectA (k + 1)).testBit (2 * (k + 1) - 10)) (andNotB ((defectB k).testBit (2 * k - 7)) ((defectA (k + 1)).testBit (2 * (k + 1) - 9))) =
      (defectB (k + 1)).testBit (2 * (k + 1) - 9) := by
    rw [step_bitB_eq k 9 hk (by omega)]; simp [Nat.sub_sub]
  unfold topStepB extractVec10A extractVec10B
  dsimp only
  rw [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9]

private theorem topIter10_eq : ∀ m,
    topIter10 m = (extractVec10A (5 + m), extractVec10B (5 + m))
  | 0 => rfl
  | m + 1 => by
      rw [topIter10, topIter10_eq m]
      unfold topStep10
      rw [bindVec10_eq, bindVec10_eq, bindVec10_eq, bindVec10_eq]
      dsimp only
      rw [show 5 + (m + 1) = (5 + m) + 1 by omega,
        topStepA_eq (5 + m) (by omega), topStepB_eq (5 + m) (by omega)]

private theorem topIter10_period32_base : topIter10 32 = topIter10 0 := by decide

private theorem topIter10_add32 : ∀ m, topIter10 (m + 32) = topIter10 m
  | 0 => topIter10_period32_base
  | m + 1 => by
      rw [show (m + 1) + 32 = (m + 32) + 1 by omega, topIter10, topIter10_add32 m, ← topIter10]

private theorem topIter10_add_mul32 (r : Nat) : ∀ q, topIter10 (r + 32 * q) = topIter10 r
  | 0 => by simp
  | q + 1 => by
      rw [show r + 32 * (q + 1) = (r + 32 * q) + 32 by omega, topIter10_add32,
        topIter10_add_mul32 r q]

private theorem topIter10_mod32 (m : Nat) : topIter10 m = topIter10 (m % 32) := by
  conv => lhs; rw [(Nat.mod_add_div m 32).symm]
  exact topIter10_add_mul32 (m % 32) (m / 32)

private def vec10HasAdj (v : Vec10) : Bool :=
  (v.b0 && v.b1) || (v.b1 && v.b2) || (v.b2 && v.b3) || (v.b3 && v.b4) ||
  (v.b4 && v.b5) || (v.b5 && v.b6) || (v.b6 && v.b7) || (v.b7 && v.b8) || (v.b8 && v.b9)

private theorem defectA_nonzero_of_vec10HasAdj {k : Nat} (hk : 5 ≤ k)
    (h : vec10HasAdj (extractVec10A k) = true) :
    (defectA k &&& (defectA k <<< 1)) ≠ 0 := by
  intro h0
  have hno := (testBit_and_shiftLeft_one_iff_adj (defectA k)).1 h0
  unfold vec10HasAdj extractVec10A at h
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
  · exact hno (2 * k - 2) ⟨h.2, by simpa [show (2 * k - 2) + 1 = 2 * k - 1 by omega] using h.1⟩
  · exact hno (2 * k - 3) ⟨h.2, by simpa [show (2 * k - 3) + 1 = 2 * k - 2 by omega] using h.1⟩
  · exact hno (2 * k - 4) ⟨h.2, by simpa [show (2 * k - 4) + 1 = 2 * k - 3 by omega] using h.1⟩
  · exact hno (2 * k - 5) ⟨h.2, by simpa [show (2 * k - 5) + 1 = 2 * k - 4 by omega] using h.1⟩
  · exact hno (2 * k - 6) ⟨h.2, by simpa [show (2 * k - 6) + 1 = 2 * k - 5 by omega] using h.1⟩
  · exact hno (2 * k - 7) ⟨h.2, by simpa [show (2 * k - 7) + 1 = 2 * k - 6 by omega] using h.1⟩
  · exact hno (2 * k - 8) ⟨h.2, by simpa [show (2 * k - 8) + 1 = 2 * k - 7 by omega] using h.1⟩
  · exact hno (2 * k - 9) ⟨h.2, by simpa [show (2 * k - 9) + 1 = 2 * k - 8 by omega] using h.1⟩
  · exact hno (2 * k - 10) ⟨h.2, by simpa [show (2 * k - 10) + 1 = 2 * k - 9 by omega] using h.1⟩

/-- Residue test excluding the five surviving cosets `{0, 4, 8, 12, 20}` modulo `64`. -/
def excludedMod64 (d : Nat) : Bool :=
  decide (d % 64 ≠ 0 ∧ d % 64 ≠ 4 ∧ d % 64 ≠ 8 ∧ d % 64 ≠ 12 ∧ d % 64 ≠ 20)

private theorem topIter10_excluded_adj :
    ∀ r : Fin 32, excludedMod64 (2 * (5 + r.val)) = true →
      vec10HasAdj (topIter10 r.val).1 = true := by decide

/-- No uniform `GapN G` white-wall cut exists at any depth `d ≥ 1` with `excludedMod64 d = true`. -/
theorem no_gap_wallCut_of_mod_64 {d : Nat} (hd1 : 1 ≤ d) (hex : excludedMod64 d = true) :
    ¬ ∃ G, ∀ a, GapN G a → WallCut (lam a) d := by
  by_cases h4 : d % 4 ≠ 0
  · exact no_gap_wallCut_of_mod_four_ne_zero hd1 h4
  · have hd4 : d % 4 = 0 := by omega
    by_cases hlt10 : d < 10
    · unfold excludedMod64 at hex
      have hbad : d = 4 ∨ d = 8 := by omega
      rcases hbad with rfl | rfl <;> simp at hex
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
      have hk5 : 5 ≤ k := by omega
      let m := k - 5
      have hm_eq : k = 5 + m := by omega
      let r : Fin 32 := ⟨m % 32, Nat.mod_lt m (by omega)⟩
      have hex_r : excludedMod64 (2 * (5 + r.val)) = true := by
        unfold excludedMod64 at hex ⊢
        have hmod : (2 * (5 + r.val)) % 64 = (2 * k) % 64 := by
          dsimp [r]; omega
        rw [hmod]
        exact hex
      have hadj_r := topIter10_excluded_adj r hex_r
      have hadj_m : vec10HasAdj (extractVec10A k) = true := by
        rw [hm_eq]
        have heq : (topIter10 m).1 = extractVec10A (5 + m) := congrArg Prod.fst (topIter10_eq m)
        rw [← heq, topIter10_mod32 m]
        exact hadj_r
      have hnz := defectA_nonzero_of_vec10HasAdj hk5 hadj_m
      rintro ⟨G, hG⟩
      have hcut := hG (impulse (2 * k)) (gapN_impulse G (2 * k))
      exact hnz ((wallCut_impulse_even_iff_defectA (k := k) (by omega)).1 hcut)

private theorem defectA_nonzero_fin65 :
    ∀ k : Fin 65, 1 ≤ k.val → 2 * k.val ∉ [4, 8, 12, 20] →
      (defectA k.val &&& (defectA k.val <<< 1)) ≠ 0 := by decide

/-- Complete classification across the first two 64-periods (`1 ≤ d ≤ 128`): a uniform `GapN G`
white-wall cut exists at depth `d` iff `d ∈ [4, 8, 12, 20]`. -/
theorem gap_wallCut_iff_of_le_128 {d : Nat} (hd1 : 1 ≤ d) (hd128 : d ≤ 128) :
    (∃ G, ∀ a, GapN G a → WallCut (lam a) d) ↔ d ∈ [4, 8, 12, 20] := by
  constructor
  · intro hexists
    rcases Nat.mod_two_eq_zero_or_one d with hev | hodd
    · obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k := ⟨d / 2, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hk65 : k < 65 := by omega
      refine Classical.byContradiction fun hmem => ?_
      rcases hexists with ⟨G, hG⟩
      have hcut := hG (impulse (2 * k)) (gapN_impulse G (2 * k))
      have h0 := (wallCut_impulse_even_iff_defectA (k := k) hk1).1 hcut
      exact defectA_nonzero_fin65 ⟨k, hk65⟩ hk1 hmem h0
    · exact absurd hexists (no_gap_wallCut_odd hodd)
  · intro hmem
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨3, fun a ha => wallCut4_of_gap3 a ha⟩
    · exact ⟨6, fun a ha => wallCut8_of_gap6 a ha⟩
    · exact ⟨7, fun a ha => wallCut12_of_gap7 a ha⟩
    · exact ⟨11, fun a ha => wallCut20_of_gap11 a ha⟩

/-! ### 6. Bitwise alignment, nonlinear `11`-commutator, 5-state minimal image DFA, and quarter-speed self-healing soliton -/

/-- One step `(A, B) ↦ (A', B')` of the single-zero impulse defect recurrence. -/
def defectStep (A B : Nat) : Nat × Nat :=
  let A' := (B <<< 1) ^^^ (B ^^^ (B &&& A))
  let B' := (A' <<< 1) ^^^ (B ^^^ (B &&& A'))
  (A', B')

theorem defectA_succ_eq (k : Nat) :
    defectA (k + 1) = (defectB k <<< 1) ^^^ (defectB k ^^^ (defectB k &&& defectA k)) := rfl

theorem defectB_succ_eq (k : Nat) :
    defectB (k + 1) = (defectA (k + 1) <<< 1) ^^^ (defectB k ^^^ (defectB k &&& defectA (k + 1))) := rfl

theorem defectPair_succ_eq_step (k : Nat) :
    defectPair (k + 1) = defectStep (defectA k) (defectB k) := rfl

private theorem sol_shiftLeft_zero (x : Nat) : (x <<< 1).testBit 0 = false := by
  simp

private theorem sol_shiftLeft_succ (x u : Nat) : (x <<< 1).testBit (u + 1) = x.testBit u := by
  simp [Nat.testBit_shiftLeft]

private theorem sol_one_testBit_succ (u : Nat) : (1 : Nat).testBit (u + 1) = false := by
  apply Nat.testBit_lt_two_pow
  have : 2 ^ 1 ≤ 2 ^ (u + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem defectStep_snd_and_fst (A B : Nat) :
    (defectStep A B).2 &&& (defectStep A B).1 = ((defectStep A B).1 <<< 1) &&& (defectStep A B).1 := by
  unfold defectStep
  dsimp only
  generalize (B <<< 1) ^^^ (B ^^^ (B &&& A)) = A'
  apply Nat.eq_of_testBit_eq
  intro u
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and]
  cases (A' <<< 1).testBit u <;> cases B.testBit u <;> cases A'.testBit u <;> rfl

/-- Exact bitwise alignment of `(defectA k, defectB k)`: on every `1`-bit of `defectA k`,
`defectB k` agrees with `defectA k <<< 1`. -/
theorem defectB_and_defectA_eq (k : Nat) :
    defectB k &&& defectA k = (defectA k <<< 1) &&& defectA k := by
  cases k with
  | zero => decide
  | succ m => exact defectStep_snd_and_fst (defectA m) (defectB m)

/-- Exact nonlinear `11`-commutator law: `defectA (k + 1)` equals the discrete derivative
`(defectB k <<< 1) ^^^ defectB k` XORed with the adjacent-one overlap `defectA k &&& (defectA k <<< 1)`. -/
theorem defectA_succ_commutator (k : Nat) :
    defectA (k + 1) = ((defectB k <<< 1) ^^^ defectB k) ^^^ (defectA k &&& (defectA k <<< 1)) := by
  rw [defectA_succ_eq]
  apply Nat.eq_of_testBit_eq
  intro u
  have halign := congrArg (fun x => x.testBit u) (defectB_and_defectA_eq k)
  rw [Nat.testBit_and, Nat.testBit_and] at halign
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and,
      Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, halign]
  cases (defectB k <<< 1).testBit u <;> cases (defectB k).testBit u <;>
    cases (defectA k).testBit u <;> cases (defectA k <<< 1).testBit u <;> rfl

private theorem sol_and_shiftLeft_iff (x : Nat) :
    (x &&& (x <<< 1)) = 0 ↔ ∀ u, ¬(x.testBit u = true ∧ x.testBit (u + 1) = true) := by
  constructor
  · intro h0 u ⟨hu, hu1⟩
    have hb : (x &&& (x <<< 1)).testBit (u + 1) = true := by
      rw [Nat.testBit_and, sol_shiftLeft_succ, hu, hu1]; rfl
    rw [h0, Nat.zero_testBit] at hb
    cases hb
  · intro hno
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => rw [Nat.testBit_and, sol_shiftLeft_zero, Bool.and_false]; rfl
    | succ u =>
        rw [Nat.testBit_and, sol_shiftLeft_succ]
        have hn := hno u
        cases h1 : x.testBit u <;> cases h2 : x.testBit (u + 1) <;> simp_all

private theorem sol_recon_impulse_gt (z₀ d t : Nat) (ht : z₀ < t) :
    recon (impulse z₀) d t = stripe d := by
  rw [← Nat.zero_add t, recon_shift (impulse z₀) t d 0]
  rw [recon_local (b := fun _ => true) d 0 (fun j _ => by
    unfold impulse; exact decide_eq_true (by omega))]
  exact recon_all_true d 0

private theorem sol_defect_high_zero : ∀ k,
    (∀ u, 2 * k ≤ u → (defectA k).testBit u = false) ∧
    (∀ u, 2 * k + 1 ≤ u → (defectB k).testBit u = false)
  | 0 => by
      refine ⟨fun u _ => by simp [defectA, defectPair], fun u hu => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, u = m + 1 := ⟨u - 1, by omega⟩
      exact sol_one_testBit_succ m
  | k + 1 => by
      obtain ⟨ihA, ihB⟩ := sol_defect_high_zero k
      have hA' : ∀ u, 2 * (k + 1) ≤ u → (defectA (k + 1)).testBit u = false := by
        intro u hu
        obtain ⟨m, rfl⟩ : ∃ m, u = m + 1 := ⟨u - 1, by omega⟩
        rw [defectA_succ_eq, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and,
            sol_shiftLeft_succ, ihB m (by omega), ihB (m + 1) (by omega)]
        rfl
      refine ⟨hA', fun u hu => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, u = m + 1 := ⟨u - 1, by omega⟩
      rw [defectB_succ_eq, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and,
          sol_shiftLeft_succ, hA' m (by omega), ihB (m + 1) (by omega)]
      rfl

private theorem sol_recon_impulse_eq_defect (z₀ : Nat) :
    ∀ k,
      (∀ u, u ≤ z₀ → recon (impulse z₀) (2 * k) (z₀ - u) = (defectA k).testBit u) ∧
      (∀ u, u ≤ z₀ → recon (impulse z₀) (2 * k + 1) (z₀ - u) = !(defectB k).testBit u)
  | 0 => by
      refine ⟨fun u _ => by simp [defectA, defectPair, recon], fun u _ => ?_⟩
      change impulse z₀ (z₀ - u) = !(1 : Nat).testBit u
      cases u with
      | zero =>
          rw [Nat.sub_zero]
          have h1 : impulse z₀ z₀ = false := by unfold impulse; simp
          have h2 : (!(1 : Nat).testBit 0) = false := by decide
          rw [h1, h2]
      | succ m =>
          rw [sol_one_testBit_succ m]
          unfold impulse; exact decide_eq_true (by omega)
  | k + 1 => by
      obtain ⟨ihA, ihB⟩ := sol_recon_impulse_eq_defect z₀ k
      have hA1 : ∀ u, u ≤ z₀ → recon (impulse z₀) (2 * (k + 1)) (z₀ - u) = (defectA (k + 1)).testBit u := by
        intro u hu
        rw [show 2 * (k + 1) = (2 * k) + 2 by omega, recon_two, ihB u hu, ihA u hu,
            defectA_succ_eq, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and]
        cases u with
        | zero =>
            rw [Nat.sub_zero, sol_recon_impulse_gt z₀ (2 * k + 1) (z₀ + 1) (by omega),
                stripe_odd (show (2 * k + 1) % 2 = 1 by omega), sol_shiftLeft_zero]
            generalize (defectB k).testBit 0 = b0
            generalize (defectA k).testBit 0 = a0
            cases b0 <;> cases a0 <;> rfl
        | succ m =>
            rw [show z₀ - (m + 1) + 1 = z₀ - m by omega, ihB m (by omega), sol_shiftLeft_succ]
            generalize (defectB k).testBit m = bm
            generalize (defectB k).testBit (m + 1) = bm1
            generalize (defectA k).testBit (m + 1) = am1
            cases bm <;> cases bm1 <;> cases am1 <;> rfl
      refine ⟨hA1, fun u hu => ?_⟩
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, recon_two,
          show (2 * k + 1) + 1 = 2 * (k + 1) by omega, hA1 u hu, ihB u hu,
          defectB_succ_eq, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and]
      cases u with
      | zero =>
          rw [Nat.sub_zero, sol_recon_impulse_gt z₀ (2 * (k + 1)) (z₀ + 1) (by omega),
              stripe_even (show (2 * (k + 1)) % 2 = 0 by omega), sol_shiftLeft_zero]
          generalize (defectB k).testBit 0 = b0
          generalize (defectA (k + 1)).testBit 0 = a0
          cases b0 <;> cases a0 <;> rfl
      | succ m =>
          rw [show z₀ - (m + 1) + 1 = z₀ - m by omega, hA1 m (by omega), sol_shiftLeft_succ]
          generalize (defectA (k + 1)).testBit m = am
          generalize (defectB k).testBit (m + 1) = bm1
          generalize (defectA (k + 1)).testBit (m + 1) = am1
          cases am <;> cases bm1 <;> cases am1 <;> rfl

/-- At every even white-wall cut depth `2 * k` (`k ≥ 1`), `defectB k` and `defectA k` have
disjoint `1`-supports (`defectB k &&& defectA k = 0`). -/
theorem defectB_disjoint_of_wallCut {k : Nat} (hk : 1 ≤ k)
    (hcut : WallCut (lam (impulse (2 * k))) (2 * k)) :
    defectB k &&& defectA k = 0 := by
  have hno_adj : ∀ u, ¬((defectA k).testBit u = true ∧ (defectA k).testBit (u + 1) = true) := by
    intro u ⟨hu, hu1⟩
    have hu1_lt : u + 1 < 2 * k := by
      refine Classical.byContradiction fun hge => ?_
      have hf := (sol_defect_high_zero k).1 (u + 1) (by omega)
      rw [hf] at hu1; cases hu1
    have ht1 : recon (impulse (2 * k)) (2 * k) (2 * k - (u + 1)) = true := by
      rw [(sol_recon_impulse_eq_defect (2 * k) k).1 (u + 1) (by omega)]; exact hu1
    have ht2 : recon (impulse (2 * k)) (2 * k) ((2 * k - (u + 1)) + 1) = true := by
      rw [show (2 * k - (u + 1)) + 1 = 2 * k - u by omega,
          (sol_recon_impulse_eq_defect (2 * k) k).1 u (by omega)]; exact hu
    exact (wallCut_iff_no_adj_black (lam (impulse (2 * k))) (by omega)).1 hcut (2 * k - (u + 1))
      ⟨by rw [zrow_lam]; exact ht1, by rw [zrow_lam]; exact ht2⟩
  have h0 : (defectA k &&& (defectA k <<< 1)) = 0 := (sol_and_shiftLeft_iff (defectA k)).2 hno_adj
  apply Nat.eq_of_testBit_eq
  intro u
  have hu0 := congrArg (fun x => x.testBit u) h0
  rw [Nat.testBit_and, Nat.zero_testBit] at hu0
  rw [defectB_and_defectA_eq, Nat.testBit_and, Bool.and_comm, hu0, Nat.zero_testBit]

/-- Three-cell Garden-of-Eden law: whenever `(defectA k)[u + 1] = false`,
`(defectA k)[u + 2] = false`, and `(defectB k)[u + 2] = false` (`k ≥ 1`), backward reconstruction
forces `(defectB k)[u + 1] = (defectA k)[u]`. -/
theorem defect_three_cell_goe (k u : Nat) (hk : 1 ≤ k)
    (ha1 : (defectA k).testBit (u + 1) = false)
    (ha2 : (defectA k).testBit (u + 2) = false)
    (hb2 : (defectB k).testBit (u + 2) = false) :
    (defectB k).testBit (u + 1) = (defectA k).testBit u := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have eA2 : (defectA (m + 1)).testBit (u + 2) =
      xor ((defectB m).testBit (u + 1))
        (xor ((defectB m).testBit (u + 2)) ((defectB m).testBit (u + 2) && (defectA m).testBit (u + 2))) := by
    rw [defectA_succ_eq, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, sol_shiftLeft_succ]
  have eB2 : (defectB (m + 1)).testBit (u + 2) =
      xor ((defectA (m + 1)).testBit (u + 1))
        (xor ((defectB m).testBit (u + 2)) ((defectB m).testBit (u + 2) && (defectA (m + 1)).testBit (u + 2))) := by
    rw [defectB_succ_eq, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, sol_shiftLeft_succ]
  have eB1 : (defectB (m + 1)).testBit (u + 1) =
      xor ((defectA (m + 1)).testBit u)
        (xor ((defectB m).testBit (u + 1)) ((defectB m).testBit (u + 1) && (defectA (m + 1)).testBit (u + 1))) := by
    rw [defectB_succ_eq, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, sol_shiftLeft_succ]
  rw [ha1, ha2, hb2] at eB2
  have hb_prev2 : (defectB m).testBit (u + 2) = false := by
    revert eB2; cases (defectB m).testBit (u + 2) <;> decide
  rw [ha2, hb_prev2, Bool.false_and] at eA2
  have hb_prev1 : (defectB m).testBit (u + 1) = false := by
    revert eA2; cases (defectB m).testBit (u + 1) <;> decide
  rw [eB1, hb_prev1, ha1]
  cases (defectA (m + 1)).testBit u <;> rfl

/-- Transition function of the 5-state LSB-first image DFA of `defectStep`
(state `0` is both the start state and the unique accepting state; state `3` is the dead sink). -/
def defectImgStep (st : Fin 5) (ap bp : Bool) : Fin 5 :=
  match st.val, ap, bp with
  | 0, false, false => ⟨0, by omega⟩
  | 0, false, true  => ⟨1, by omega⟩
  | 0, true,  false => ⟨2, by omega⟩
  | 1, false, true  => ⟨1, by omega⟩
  | 1, true,  false => ⟨4, by omega⟩
  | 2, false, false => ⟨1, by omega⟩
  | 2, true,  true  => ⟨4, by omega⟩
  | 4, false, false => ⟨1, by omega⟩
  | 4, false, true  => ⟨0, by omega⟩
  | 4, true,  true  => ⟨4, by omega⟩
  | _, _,     _     => ⟨3, by omega⟩

/-- State reached by the 5-state image DFA after reading bits `0 .. n - 1` of `(Ap, Bp)`. -/
def defectImgRun (Ap Bp : Nat) : Nat → Fin 5
  | 0 => ⟨0, by omega⟩
  | u + 1 => defectImgStep (defectImgRun Ap Bp u) (Ap.testBit u) (Bp.testBit u)

private def carryMemB (st : Fin 5) (cb cap : Bool) : Bool :=
  match st.val with
  | 0 => !cb && !cap
  | 1 => cb && !cap
  | 2 => cb && cap
  | 3 => false
  | _ => cap

private theorem carryMemB_sound :
    ∀ (st : Fin 5) (cb cap a b : Bool),
      carryMemB st cb cap = true →
      carryMemB
        (defectImgStep st (xor cb (xor b (b && a)))
          (xor cap (xor b (b && xor cb (xor b (b && a))))))
        b (xor cb (xor b (b && a))) = true := by decide

private theorem carryMemB_zero_zero_iff :
    ∀ st : Fin 5, carryMemB st false false = true ↔ st = ⟨0, by omega⟩ := by decide

private theorem defectImgStep_two_zeros_eq_zero_iff :
    ∀ st : Fin 5,
      defectImgStep (defectImgStep st false false) false false = ⟨0, by omega⟩ ↔
        st = ⟨0, by omega⟩ := by decide

private theorem defectStep_fst_testBit (A B u : Nat) :
    (defectStep A B).1.testBit u =
      xor (if u = 0 then false else B.testBit (u - 1))
        (xor (B.testBit u) (B.testBit u && A.testBit u)) := by
  unfold defectStep; dsimp only
  cases u with
  | zero =>
      rw [ite_eq_left rfl, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, sol_shiftLeft_zero]
  | succ m =>
      rw [ite_eq_right (by omega), Nat.add_sub_cancel,
          Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, sol_shiftLeft_succ]

private theorem defectStep_snd_testBit (A B u : Nat) :
    (defectStep A B).2.testBit u =
      xor (if u = 0 then false else (defectStep A B).1.testBit (u - 1))
        (xor (B.testBit u) (B.testBit u && (defectStep A B).1.testBit u)) := by
  cases u with
  | zero =>
      rw [ite_eq_left rfl]
      unfold defectStep; dsimp only
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, sol_shiftLeft_zero]
  | succ m =>
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
      change (((defectStep A B).1 <<< 1) ^^^ (B ^^^ (B &&& (defectStep A B).1))).testBit (m + 1) = _
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, sol_shiftLeft_succ]

private theorem defectA_succ_testBit (k u : Nat) :
    (defectA (k + 1)).testBit u =
      xor (if u = 0 then false else (defectB k).testBit (u - 1))
        (xor ((defectB k).testBit u) ((defectB k).testBit u && (defectA k).testBit u)) :=
  defectStep_fst_testBit (defectA k) (defectB k) u

private theorem defectB_succ_testBit (k u : Nat) :
    (defectB (k + 1)).testBit u =
      xor (if u = 0 then false else (defectA (k + 1)).testBit (u - 1))
        (xor ((defectB k).testBit u) ((defectB k).testBit u && (defectA (k + 1)).testBit u)) :=
  defectStep_snd_testBit (defectA k) (defectB k) u

private theorem carryMemB_defectImgRun (A B : Nat) :
    ∀ u,
      carryMemB (defectImgRun (defectStep A B).1 (defectStep A B).2 u)
        (if u = 0 then false else B.testBit (u - 1))
        (if u = 0 then false else (defectStep A B).1.testBit (u - 1)) = true
  | 0 => rfl
  | u + 1 => by
      have ih := carryMemB_defectImgRun A B u
      rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel,
          defectImgRun, defectStep_snd_testBit A B u, defectStep_fst_testBit A B u]
      exact carryMemB_sound (defectImgRun (defectStep A B).1 (defectStep A B).2 u)
        (if u = 0 then false else B.testBit (u - 1))
        (if u = 0 then false else (defectStep A B).1.testBit (u - 1))
        (A.testBit u) (B.testBit u) ih

private theorem defectImgRun_add_zeros (Ap Bp N : Nat)
    (hzero : ∀ u, N ≤ u → Ap.testBit u = false ∧ Bp.testBit u = false)
    (h0 : defectImgRun Ap Bp N = ⟨0, by omega⟩) :
    ∀ d, defectImgRun Ap Bp (N + d) = ⟨0, by omega⟩
  | 0 => by simpa using h0
  | d + 1 => by
      rw [show N + (d + 1) = (N + d) + 1 by omega, defectImgRun,
          defectImgRun_add_zeros Ap Bp N hzero h0 d,
          (hzero (N + d) (by omega)).1, (hzero (N + d) (by omega)).2]
      rfl

/-- Every output pair `(X, Y) = defectStep A B` returns `defectImgRun X Y N = 0` at every index `N`
above the `1`-bits of `X` and `Y`. -/
theorem defectImgRun_of_defectStep (A B N : Nat)
    (hzero : ∀ u, N ≤ u → (defectStep A B).1.testBit u = false ∧ (defectStep A B).2.testBit u = false) :
    defectImgRun (defectStep A B).1 (defectStep A B).2 N = ⟨0, by omega⟩ := by
  have hBM : ∀ u, B ≤ u → B.testBit u = false := by
    intro u hu
    apply Nat.testBit_lt_two_pow
    have hpow : ∀ n, n < 2 ^ n := by
      intro n; induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ 2 n]; omega
    exact Nat.lt_of_le_of_lt hu (hpow u)
  have hcbM : B.testBit (N + B + 1) = false := hBM (N + B + 1) (by omega)
  have hcapM : (defectStep A B).1.testBit (N + B + 1) = false := (hzero (N + B + 1) (by omega)).1
  have hmem := carryMemB_defectImgRun A B (N + B + 2)
  rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show N + B + 2 - 1 = N + B + 1 by omega, hcbM, hcapM] at hmem
  have hrunM : defectImgRun (defectStep A B).1 (defectStep A B).2 (N + B + 2) = ⟨0, by omega⟩ :=
    (carryMemB_zero_zero_iff _).1 hmem
  suffices hback : ∀ d, defectImgRun (defectStep A B).1 (defectStep A B).2 (N + d) = ⟨0, by omega⟩ →
      defectImgRun (defectStep A B).1 (defectStep A B).2 N = ⟨0, by omega⟩ by
    exact hback (B + 2) (by rwa [show N + (B + 2) = N + B + 2 by omega])
  intro d
  induction d with
  | zero => intro h; simpa using h
  | succ d ih =>
      intro hd1
      apply ih
      have hz_curr := hzero (N + d) (by omega)
      have hz_next := hzero (N + (d + 1)) (by omega)
      have hd2 : defectImgRun (defectStep A B).1 (defectStep A B).2 (N + d + 2) = ⟨0, by omega⟩ := by
        rw [show N + d + 2 = (N + (d + 1)) + 1 by omega, defectImgRun, hd1, hz_next.1, hz_next.2]
        rfl
      have e1 : defectImgRun (defectStep A B).1 (defectStep A B).2 (N + d + 2) =
          defectImgStep (defectImgStep
            (defectImgRun (defectStep A B).1 (defectStep A B).2 (N + d)) false false) false false := by
        rw [show N + d + 2 = (N + (d + 1)) + 1 by omega, defectImgRun, hz_next.1, hz_next.2,
            show N + (d + 1) = (N + d) + 1 by omega, defectImgRun, hz_curr.1, hz_curr.2]
      rw [e1] at hd2
      exact (defectImgStep_two_zeros_eq_zero_iff _).1 hd2

private def prevChoice (st : Fin 5) (ap bp cbNext _capNext : Bool) : Bool × Bool × Bool :=
  let cands : List (Bool × Bool × Bool) := [
    (false, false, false), (false, false, true), (false, true, false), (false, true, true),
    (true, false, false), (true, false, true), (true, true, false), (true, true, true)
  ]
  match cands.find? (fun t =>
    carryMemB st t.1 t.2.1 &&
    (xor t.1 (xor cbNext (cbNext && t.2.2)) == ap) &&
    (xor t.2.1 (xor cbNext (cbNext && ap)) == bp)) with
  | some t => t
  | none => (false, false, false)

private theorem prevChoice_spec :
    ∀ (st : Fin 5) (ap bp cbNext capNext : Bool),
      carryMemB (defectImgStep st ap bp) cbNext capNext = true →
      carryMemB st (prevChoice st ap bp cbNext capNext).1 (prevChoice st ap bp cbNext capNext).2.1 = true ∧
      capNext = ap ∧
      xor (prevChoice st ap bp cbNext capNext).1
        (xor cbNext (cbNext && (prevChoice st ap bp cbNext capNext).2.2)) = ap ∧
      xor (prevChoice st ap bp cbNext capNext).2.1
        (xor cbNext (cbNext && ap)) = bp := by decide

private structure DecState where
  a : Nat
  b : Nat
  cb0 : Bool
  cap0 : Bool

private def decodeBackward (Ap Bp : Nat) : Nat → Bool → Bool → DecState
  | 0, cb, cap => ⟨0, 0, cb, cap⟩
  | u + 1, cbNext, capNext =>
      let t := prevChoice (defectImgRun Ap Bp u) (Ap.testBit u) (Bp.testBit u) cbNext capNext
      let r0 := decodeBackward Ap Bp u t.1 t.2.1
      ⟨if t.2.2 then r0.a ||| (1 <<< u) else r0.a,
       if cbNext then r0.b ||| (1 <<< u) else r0.b,
       r0.cb0, r0.cap0⟩

private theorem testBit_one_shiftLeft (u i : Nat) :
    (1 <<< u).testBit i = decide (u = i) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

private theorem testBit_or_one_shiftLeft_lt {x u i : Nat} (hi : i < u) :
    (x ||| (1 <<< u)).testBit i = x.testBit i := by
  rw [Nat.testBit_or, testBit_one_shiftLeft, decide_eq_false (by omega), Bool.or_false]

private theorem testBit_or_one_shiftLeft_self {x u : Nat} (hx : x < 2 ^ u) :
    (x ||| (1 <<< u)).testBit u = true := by
  rw [Nat.testBit_or, Nat.testBit_lt_two_pow hx, testBit_one_shiftLeft,
      decide_eq_true rfl, Bool.false_or]

private theorem cond_or_shift_lt {x u : Nat} (b : Bool) (hx : x < 2 ^ u) :
    (if b then x ||| (1 <<< u) else x) < 2 ^ (u + 1) := by
  have hpow : 2 ^ u < 2 ^ (u + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hsh : (1 : Nat) <<< u = 2 ^ u := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  cases b
  · rw [ite_eq_right (by decide)]; omega
  · rw [ite_eq_left rfl, hsh]
    exact Nat.or_lt_two_pow (by omega) hpow

private theorem decodeBackward_lt (Ap Bp : Nat) :
    ∀ u cb cap,
      (decodeBackward Ap Bp u cb cap).a < 2 ^ u ∧
      (decodeBackward Ap Bp u cb cap).b < 2 ^ u
  | 0, _, _ => by simp [decodeBackward]
  | u + 1, cbNext, capNext => by
      dsimp only [decodeBackward]
      obtain ⟨hA, hB⟩ := decodeBackward_lt Ap Bp u
        (prevChoice (defectImgRun Ap Bp u) (Ap.testBit u) (Bp.testBit u) cbNext capNext).1
        (prevChoice (defectImgRun Ap Bp u) (Ap.testBit u) (Bp.testBit u) cbNext capNext).2.1
      exact ⟨cond_or_shift_lt _ hA, cond_or_shift_lt _ hB⟩

private theorem decodeBackward_spec (Ap Bp : Nat) :
    ∀ u cbNext capNext,
      carryMemB (defectImgRun Ap Bp u) cbNext capNext = true →
      (decodeBackward Ap Bp u cbNext capNext).cb0 = false ∧
      (decodeBackward Ap Bp u cbNext capNext).cap0 = false ∧
      (∀ i, i < u →
        xor (if i = 0 then false else (decodeBackward Ap Bp u cbNext capNext).b.testBit (i - 1))
          (xor ((decodeBackward Ap Bp u cbNext capNext).b.testBit i)
            ((decodeBackward Ap Bp u cbNext capNext).b.testBit i &&
             (decodeBackward Ap Bp u cbNext capNext).a.testBit i)) = Ap.testBit i ∧
        xor (if i = 0 then false else Ap.testBit (i - 1))
          (xor ((decodeBackward Ap Bp u cbNext capNext).b.testBit i)
            ((decodeBackward Ap Bp u cbNext capNext).b.testBit i && Ap.testBit i)) = Bp.testBit i) ∧
      (if u = 0 then false else (decodeBackward Ap Bp u cbNext capNext).b.testBit (u - 1)) = cbNext ∧
      (if u = 0 then false else Ap.testBit (u - 1)) = capNext
  | 0, cbNext, capNext, hmem => by
      rw [defectImgRun] at hmem
      have hc : cbNext = false ∧ capNext = false := by
        revert hmem; cases cbNext <;> cases capNext <;> decide
      rcases hc with ⟨rfl, rfl⟩
      simp [decodeBackward]
  | u + 1, cbNext, capNext, hmem => by
      rw [defectImgRun] at hmem
      have hp := prevChoice_spec (defectImgRun Ap Bp u) (Ap.testBit u) (Bp.testBit u) cbNext capNext hmem
      obtain ⟨t1, ht1⟩ : ∃ t1, t1 = (prevChoice (defectImgRun Ap Bp u) (Ap.testBit u) (Bp.testBit u) cbNext capNext).1 := ⟨_, rfl⟩
      obtain ⟨t2, ht2⟩ : ∃ t2, t2 = (prevChoice (defectImgRun Ap Bp u) (Ap.testBit u) (Bp.testBit u) cbNext capNext).2.1 := ⟨_, rfl⟩
      obtain ⟨t3, ht3⟩ : ∃ t3, t3 = (prevChoice (defectImgRun Ap Bp u) (Ap.testBit u) (Bp.testBit u) cbNext capNext).2.2 := ⟨_, rfl⟩
      rw [← ht1, ← ht2, ← ht3] at hp
      have ih := decodeBackward_spec Ap Bp u t1 t2 hp.1
      obtain ⟨hAlo, hBlo⟩ := decodeBackward_lt Ap Bp u t1 t2
      have hres_a : (decodeBackward Ap Bp (u + 1) cbNext capNext).a =
          (if t3 then (decodeBackward Ap Bp u t1 t2).a ||| (1 <<< u) else (decodeBackward Ap Bp u t1 t2).a) := by
        dsimp [decodeBackward]; rw [← ht1, ← ht2, ← ht3]
      have hres_b : (decodeBackward Ap Bp (u + 1) cbNext capNext).b =
          (if cbNext then (decodeBackward Ap Bp u t1 t2).b ||| (1 <<< u) else (decodeBackward Ap Bp u t1 t2).b) := by
        dsimp [decodeBackward]; rw [← ht1, ← ht2]
      have hres_cb0 : (decodeBackward Ap Bp (u + 1) cbNext capNext).cb0 = (decodeBackward Ap Bp u t1 t2).cb0 := by
        dsimp [decodeBackward]; rw [← ht1, ← ht2]
      have hres_cap0 : (decodeBackward Ap Bp (u + 1) cbNext capNext).cap0 = (decodeBackward Ap Bp u t1 t2).cap0 := by
        dsimp [decodeBackward]; rw [← ht1, ← ht2]
      have hbitA_lt : ∀ i, i < u →
          (decodeBackward Ap Bp (u + 1) cbNext capNext).a.testBit i =
            (decodeBackward Ap Bp u t1 t2).a.testBit i := by
        intro i hi; rw [hres_a]
        cases t3
        · rfl
        · exact testBit_or_one_shiftLeft_lt hi
      have hbitB_lt : ∀ i, i < u →
          (decodeBackward Ap Bp (u + 1) cbNext capNext).b.testBit i =
            (decodeBackward Ap Bp u t1 t2).b.testBit i := by
        intro i hi; rw [hres_b]
        cases cbNext
        · rfl
        · exact testBit_or_one_shiftLeft_lt hi
      have hbitA_eq : (decodeBackward Ap Bp (u + 1) cbNext capNext).a.testBit u = t3 := by
        rw [hres_a]
        cases t3
        · exact Nat.testBit_lt_two_pow hAlo
        · exact testBit_or_one_shiftLeft_self hAlo
      have hbitB_eq : (decodeBackward Ap Bp (u + 1) cbNext capNext).b.testBit u = cbNext := by
        rw [hres_b]
        cases cbNext
        · exact Nat.testBit_lt_two_pow hBlo
        · exact testBit_or_one_shiftLeft_self hBlo
      refine ⟨by rw [hres_cb0]; exact ih.1, by rw [hres_cap0]; exact ih.2.1, ?_, ?_, ?_⟩
      · intro i hi
        by_cases hiu : i < u
        · have hi_prev : (if i = 0 then false else
              (decodeBackward Ap Bp (u + 1) cbNext capNext).b.testBit (i - 1)) =
              (if i = 0 then false else (decodeBackward Ap Bp u t1 t2).b.testBit (i - 1)) := by
            by_cases hi0 : i = 0
            · rw [ite_eq_left hi0, ite_eq_left hi0]
            · rw [ite_eq_right hi0, ite_eq_right hi0, hbitB_lt (i - 1) (by omega)]
          rw [hi_prev, hbitA_lt i hiu, hbitB_lt i hiu]
          exact ih.2.2.1 i hiu
        · have hi_eq : i = u := by omega
          rw [hi_eq]
          have hcb_prev : (if u = 0 then false else
              (decodeBackward Ap Bp (u + 1) cbNext capNext).b.testBit (u - 1)) = t1 := by
            by_cases hu0 : u = 0
            · rw [ite_eq_left hu0]
              have h0 := ih.2.2.2.1
              rwa [ite_eq_left hu0] at h0
            · rw [ite_eq_right hu0, hbitB_lt (u - 1) (by omega)]
              have h0 := ih.2.2.2.1
              rwa [ite_eq_right hu0] at h0
          rw [hcb_prev, ih.2.2.2.2, hbitA_eq, hbitB_eq]
          exact ⟨hp.2.2.1, hp.2.2.2⟩
      · rw [ite_eq_right (by omega), Nat.add_sub_cancel, hbitB_eq]
      · rw [ite_eq_right (by omega), Nat.add_sub_cancel, hp.2.1]

/-- Exact 5-state DFA characterization of the `Nat × Nat` image of `defectStep`: `(Ap, Bp)` equals
`defectStep A B` for some `A, B : Nat` iff `defectImgRun Ap Bp N = 0` at an upper bit bound `N` of
`(Ap, Bp)`. -/
theorem exists_defectStep_iff_dfa (Ap Bp : Nat) :
    (∃ A B : Nat, defectStep A B = (Ap, Bp)) ↔
    ∃ N : Nat, (∀ u, N ≤ u → Ap.testBit u = false ∧ Bp.testBit u = false) ∧
      defectImgRun Ap Bp N = ⟨0, by omega⟩ := by
  constructor
  · rintro ⟨A, B, hAB⟩
    let N := Ap + Bp + 1
    have hpow : ∀ n, n < 2 ^ n := by
      intro n; induction n with
      | zero => decide
      | succ n ih => rw [Nat.pow_succ 2 n]; omega
    have hz : ∀ u, N ≤ u → Ap.testBit u = false ∧ Bp.testBit u = false := by
      intro u hu
      have hpA : 2 ^ Ap ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by dsimp [N] at hu; omega)
      have hpB : 2 ^ Bp ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by dsimp [N] at hu; omega)
      exact ⟨Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hpow Ap) hpA),
             Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hpow Bp) hpB)⟩
    refine ⟨N, hz, ?_⟩
    have hAB1 : (defectStep A B).1 = Ap := congrArg Prod.fst hAB
    have hAB2 : (defectStep A B).2 = Bp := congrArg Prod.snd hAB
    rw [← hAB1, ← hAB2]
    exact defectImgRun_of_defectStep A B N (by simpa [hAB1, hAB2] using hz)
  · rintro ⟨N, hz, hrun0⟩
    have hrun2 : defectImgRun Ap Bp (N + 2) = ⟨0, by omega⟩ :=
      defectImgRun_add_zeros Ap Bp N hz hrun0 2
    have hmem : carryMemB (defectImgRun Ap Bp (N + 2)) false false = true := by
      rw [hrun2]; rfl
    have hspec := decodeBackward_spec Ap Bp (N + 2) false false hmem
    obtain ⟨hA_lt, hB_lt⟩ := decodeBackward_lt Ap Bp (N + 2) false false
    let A := (decodeBackward Ap Bp (N + 2) false false).a
    let B := (decodeBackward Ap Bp (N + 2) false false).b
    have hX_eq : (defectStep A B).1 = Ap := by
      apply Nat.eq_of_testBit_eq
      intro u
      rw [defectStep_fst_testBit]
      by_cases hu : u < N + 2
      · exact (hspec.2.2.1 u hu).1
      · have hB_prev : B.testBit (u - 1) = false := by
          by_cases heq : u = N + 2
          · rw [heq]
            have hb_end := hspec.2.2.2.1
            rw [ite_eq_right (by omega), show N + 2 - 1 = N + 1 by omega] at hb_end
            simpa [show N + 2 - 1 = N + 1 by omega] using hb_end
          · have hp_le : 2 ^ (N + 2) ≤ 2 ^ (u - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hB_lt hp_le)
        have hp_curr : 2 ^ (N + 2) ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
        have hB_curr : B.testBit u = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hB_lt hp_curr)
        rw [ite_eq_right (by omega), hB_prev, hB_curr, (hz u (by omega)).1]
        rfl
    refine ⟨A, B, Prod.ext hX_eq ?_⟩
    apply Nat.eq_of_testBit_eq
    intro u
    rw [defectStep_snd_testBit, hX_eq]
    by_cases hu : u < N + 2
    · exact (hspec.2.2.1 u hu).2
    · have hAp_prev : Ap.testBit (u - 1) = false := (hz (u - 1) (by omega)).1
      have hp_curr : 2 ^ (N + 2) ≤ 2 ^ u := Nat.pow_le_pow_right (by omega) (by omega)
      have hB_curr : B.testBit u = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hB_lt hp_curr)
      rw [ite_eq_right (by omega), hAp_prev, hB_curr, (hz u (by omega)).2]
      rfl

/-- Multi-symbol transition of `defectImgStep` along a suffix word `w : List (Bool × Bool)`. -/
def defectImgRunWord (st : Fin 5) : List (Bool × Bool) → Fin 5
  | [] => st
  | p :: ps => defectImgRunWord (defectImgStep st p.1 p.2) ps

private def mnWitnesses : List (List (Bool × Bool)) :=
  [[], [(false, true)], [(true, false), (false, true)], [(true, true), (false, true)]]

private theorem mnWitnesses_distinguish :
    ∀ s₁ s₂ : Fin 5, s₁ ≠ s₂ →
      mnWitnesses.any (fun w =>
        decide (w.length ≤ 2) &&
        ((defectImgRunWord s₁ w == ⟨0, by omega⟩) != (defectImgRunWord s₂ w == ⟨0, by omega⟩))) = true := by
  decide

/-- Myhill-Nerode minimality of the 5-state image DFA: every pair of distinct states `s₁ ≠ s₂` is
distinguished wrt accepting state `0` by a suffix word of length at most `2`. -/
theorem defectImgDFA_minimal (s₁ s₂ : Fin 5) (hne : s₁ ≠ s₂) :
    ∃ w : List (Bool × Bool), w.length ≤ 2 ∧
      ((defectImgRunWord s₁ w == ⟨0, by omega⟩) ≠ (defectImgRunWord s₂ w == ⟨0, by omega⟩)) := by
  have h := mnWitnesses_distinguish s₁ s₂ hne
  obtain ⟨w, _, hw⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hw
  exact ⟨w, hw.1, hw.2⟩

/-! ### Quarter-speed self-healing soliton and zero-boundary impulse healing wedge -/

private def SolitonEven (s : Nat) : Prop :=
  (∀ u, u < s + 4 → (defectA (2 * s)).testBit u = false ∧ (defectB (2 * s)).testBit u = false) ∧
  (defectA (2 * s)).testBit (s + 4) = false ∧
  (defectB (2 * s)).testBit (s + 4) = true ∧
  (defectA (2 * s)).testBit (s + 5) = true ∧
  (defectB (2 * s)).testBit (s + 5) = false ∧
  (defectB (2 * s)).testBit (s + 6) = true

private theorem solitonEven_base : SolitonEven 4 := by
  have hlow : ∀ u : Fin 8,
      (defectA 8).testBit u.val = false ∧ (defectB 8).testBit u.val = false := by decide
  have hfront :
      (defectA 8).testBit 8 = false ∧
      (defectB 8).testBit 8 = true ∧
      (defectA 8).testBit 9 = true ∧
      (defectB 8).testBit 9 = false ∧
      (defectB 8).testBit 10 = true := by decide
  refine ⟨fun u hu => hlow ⟨u, hu⟩, hfront.1, hfront.2.1, hfront.2.2.1, hfront.2.2.2.1, hfront.2.2.2.2⟩

private theorem soliton_odd_from_even {s : Nat} (hs : SolitonEven s) :
    (∀ u, u < s + 4 →
      (defectA (2 * s + 1)).testBit u = false ∧ (defectB (2 * s + 1)).testBit u = false) ∧
    (defectA (2 * s + 1)).testBit (s + 4) = true ∧
    (defectB (2 * s + 1)).testBit (s + 4) = false ∧
    (defectA (2 * s + 1)).testBit (s + 5) = true ∧
    (defectB (2 * s + 1)).testBit (s + 5) = true ∧
    (defectA (2 * s + 1)).testBit (s + 6) = !(defectA (2 * s)).testBit (s + 6) ∧
    (defectB (2 * s + 1)).testBit (s + 6) = !(defectA (2 * s)).testBit (s + 6) := by
  obtain ⟨hlow, hA4, hB4, hA5, hB5, hB6⟩ := hs
  have hlow1 : ∀ u, u < s + 4 →
      (defectA (2 * s + 1)).testBit u = false ∧ (defectB (2 * s + 1)).testBit u = false := by
    intro u hu
    have hA_u : (defectA (2 * s + 1)).testBit u = false := by
      rw [defectA_succ_testBit (2 * s) u, (hlow u hu).2]
      by_cases hu0 : u = 0
      · simp [hu0]
      · simp [hu0, (hlow (u - 1) (by omega)).2]
    refine ⟨hA_u, ?_⟩
    rw [defectB_succ_testBit (2 * s) u, (hlow u hu).2]
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hAp : (defectA (2 * s + 1)).testBit (u - 1) = false := by
        rw [defectA_succ_testBit (2 * s) (u - 1), (hlow (u - 1) (by omega)).2]
        by_cases h1 : u - 1 = 0
        · simp [h1]
        · simp [h1, (hlow (u - 1 - 1) (by omega)).2]
      simp [hu0, hAp]
  have hA1_4 : (defectA (2 * s + 1)).testBit (s + 4) = true := by
    rw [defectA_succ_testBit (2 * s) (s + 4), ite_eq_right (by omega),
        show s + 4 - 1 = s + 3 by omega, (hlow (s + 3) (by omega)).2, hB4, hA4]; rfl
  have hB1_4 : (defectB (2 * s + 1)).testBit (s + 4) = false := by
    rw [defectB_succ_testBit (2 * s) (s + 4), ite_eq_right (by omega),
        show s + 4 - 1 = s + 3 by omega, (hlow1 (s + 3) (by omega)).1, hB4, hA1_4]; rfl
  have hA1_5 : (defectA (2 * s + 1)).testBit (s + 5) = true := by
    rw [defectA_succ_testBit (2 * s) (s + 5), ite_eq_right (by omega),
        show s + 5 - 1 = s + 4 by omega, hB4, hB5]; rfl
  have hB1_5 : (defectB (2 * s + 1)).testBit (s + 5) = true := by
    rw [defectB_succ_testBit (2 * s) (s + 5), ite_eq_right (by omega),
        show s + 5 - 1 = s + 4 by omega, hA1_4, hB5]; rfl
  have hA1_6 : (defectA (2 * s + 1)).testBit (s + 6) = !(defectA (2 * s)).testBit (s + 6) := by
    rw [defectA_succ_testBit (2 * s) (s + 6), ite_eq_right (by omega),
        show s + 6 - 1 = s + 5 by omega, hB5, hB6]
    cases (defectA (2 * s)).testBit (s + 6) <;> rfl
  have hB1_6 : (defectB (2 * s + 1)).testBit (s + 6) = !(defectA (2 * s)).testBit (s + 6) := by
    rw [defectB_succ_testBit (2 * s) (s + 6), ite_eq_right (by omega),
        show s + 6 - 1 = s + 5 by omega, hA1_5, hB6, hA1_6]
    cases (defectA (2 * s)).testBit (s + 6) <;> rfl
  exact ⟨hlow1, hA1_4, hB1_4, hA1_5, hB1_5, hA1_6, hB1_6⟩

private theorem solitonEven_step {s : Nat} (hs : SolitonEven s) : SolitonEven (s + 1) := by
  obtain ⟨hlow1, hA1_4, hB1_4, hA1_5, hB1_5, hA1_6, hB1_6⟩ := soliton_odd_from_even hs
  obtain ⟨_, _, _, _, _, hB0_6⟩ := hs
  have hk2 : 2 * (s + 1) = (2 * s + 1) + 1 := by omega
  have eA2 : ∀ u, (defectA (2 * (s + 1))).testBit u =
      xor (if u = 0 then false else (defectB (2 * s + 1)).testBit (u - 1))
        (xor ((defectB (2 * s + 1)).testBit u)
          ((defectB (2 * s + 1)).testBit u && (defectA (2 * s + 1)).testBit u)) := by
    intro u; rw [hk2]; exact defectA_succ_testBit (2 * s + 1) u
  have eB2 : ∀ u, (defectB (2 * (s + 1))).testBit u =
      xor (if u = 0 then false else (defectA (2 * (s + 1))).testBit (u - 1))
        (xor ((defectB (2 * s + 1)).testBit u)
          ((defectB (2 * s + 1)).testBit u && (defectA (2 * (s + 1))).testBit u)) := by
    intro u; rw [hk2]; exact defectB_succ_testBit (2 * s + 1) u
  have hA2_lt4 : ∀ u, u < s + 4 → (defectA (2 * (s + 1))).testBit u = false := by
    intro u hu
    rw [eA2 u, (hlow1 u hu).2]
    by_cases hu0 : u = 0
    · simp [hu0]
    · simp [hu0, (hlow1 (u - 1) (by omega)).2]
  have hA2_4 : (defectA (2 * (s + 1))).testBit (s + 4) = false := by
    rw [eA2 (s + 4), ite_eq_right (by omega), show s + 4 - 1 = s + 3 by omega,
        (hlow1 (s + 3) (by omega)).2, hB1_4]; rfl
  have hlow2 : ∀ u, u < (s + 1) + 4 →
      (defectA (2 * (s + 1))).testBit u = false ∧ (defectB (2 * (s + 1))).testBit u = false := by
    intro u hu
    have hAu : (defectA (2 * (s + 1))).testBit u = false := by
      by_cases hlt : u < s + 4
      · exact hA2_lt4 u hlt
      · have heq : u = s + 4 := by omega
        rw [heq]; exact hA2_4
    refine ⟨hAu, ?_⟩
    rw [eB2 u]
    have hBu1 : (defectB (2 * s + 1)).testBit u = false := by
      by_cases hlt : u < s + 4
      · exact (hlow1 u hlt).2
      · have heq : u = s + 4 := by omega
        rw [heq]; exact hB1_4
    rw [hBu1]
    by_cases hu0 : u = 0
    · simp [hu0]
    · simp [hu0, hA2_lt4 (u - 1) (by omega)]
  have hA2_5 : (defectA (2 * (s + 1))).testBit ((s + 1) + 4) = false := by
    rw [show (s + 1) + 4 = s + 5 by omega, eA2 (s + 5), ite_eq_right (by omega),
        show s + 5 - 1 = s + 4 by omega, hB1_4, hB1_5, hA1_5]; rfl
  have hB2_5 : (defectB (2 * (s + 1))).testBit ((s + 1) + 4) = true := by
    rw [show (s + 1) + 4 = s + 5 by omega, eB2 (s + 5), ite_eq_right (by omega),
        show s + 5 - 1 = s + 4 by omega, hA2_4, hB1_5]
    rw [show s + 5 = (s + 1) + 4 by omega, hA2_5]; rfl
  have hA2_6 : (defectA (2 * (s + 1))).testBit ((s + 1) + 5) = true := by
    rw [show (s + 1) + 5 = s + 6 by omega, eA2 (s + 6), ite_eq_right (by omega),
        show s + 6 - 1 = s + 5 by omega, hB1_5, hB1_6, hA1_6]
    cases (defectA (2 * s)).testBit (s + 6) <;> rfl
  have hB2_6 : (defectB (2 * (s + 1))).testBit ((s + 1) + 5) = false := by
    rw [show (s + 1) + 5 = s + 6 by omega, eB2 (s + 6), ite_eq_right (by omega),
        show s + 6 - 1 = s + 5 by omega]
    rw [show s + 5 = (s + 1) + 4 by omega, hA2_5, hB1_6]
    rw [show s + 6 = (s + 1) + 5 by omega, hA2_6]
    cases (defectA (2 * s)).testBit (s + 6) <;> rfl
  have hA1_7 : (defectA (2 * s + 1)).testBit (s + 7) =
      xor true (xor ((defectB (2 * s)).testBit (s + 7))
        ((defectB (2 * s)).testBit (s + 7) && (defectA (2 * s)).testBit (s + 7))) := by
    rw [defectA_succ_testBit (2 * s) (s + 7), ite_eq_right (by omega),
        show s + 7 - 1 = s + 6 by omega, hB0_6]
  have hB1_7 : (defectB (2 * s + 1)).testBit (s + 7) =
      xor (!(defectA (2 * s)).testBit (s + 6))
        (xor ((defectB (2 * s)).testBit (s + 7))
          ((defectB (2 * s)).testBit (s + 7) && (defectA (2 * s + 1)).testBit (s + 7))) := by
    rw [defectB_succ_testBit (2 * s) (s + 7), ite_eq_right (by omega),
        show s + 7 - 1 = s + 6 by omega, hA1_6]
  have hB2_7 : (defectB (2 * (s + 1))).testBit ((s + 1) + 6) = true := by
    have hidx7 : (s + 1) + 6 = s + 7 := by omega
    have hidx6 : s + 7 - 1 = (s + 1) + 5 := by omega
    rw [hidx7, eB2 (s + 7), ite_eq_right (by omega), hidx6, hA2_6,
        eA2 (s + 7), ite_eq_right (by omega), show s + 7 - 1 = s + 6 by omega,
        hB1_6, hB1_7, hA1_7]
    generalize (defectA (2 * s)).testBit (s + 6) = a6
    generalize (defectA (2 * s)).testBit (s + 7) = a7
    generalize (defectB (2 * s)).testBit (s + 7) = b7
    cases a6 <;> cases a7 <;> cases b7 <;> rfl
  exact ⟨hlow2, hA2_5, hB2_5, hA2_6, hB2_6, hB2_7⟩

private theorem solitonEven_all {s : Nat} (hs : 4 ≤ s) : SolitonEven s := by
  have hd : ∀ d, SolitonEven (4 + d) := by
    intro d
    induction d with
    | zero => exact solitonEven_base
    | succ d ih =>
        rw [show 4 + (d + 1) = (4 + d) + 1 by omega]
        exact solitonEven_step ih
  simpa [show 4 + (s - 4) = s by omega] using hd (s - 4)

/-- Exact quarter-speed self-healing soliton at even steps `k = 2 * s` (`s ≥ 4`): all bits strictly
below `s + 4` vanish in both `defectA (2 * s)` and `defectB (2 * s)`, while
`(defectA[s+4..s+5]) = (false, true)` and `(defectB[s+4..s+6]) = (true, false, true)`. -/
theorem defect_soliton_even {s : Nat} (hs : 4 ≤ s) :
    (∀ u, u < s + 4 → (defectA (2 * s)).testBit u = false ∧ (defectB (2 * s)).testBit u = false) ∧
    (defectA (2 * s)).testBit (s + 4) = false ∧
    (defectB (2 * s)).testBit (s + 4) = true ∧
    (defectA (2 * s)).testBit (s + 5) = true ∧
    (defectB (2 * s)).testBit (s + 5) = false ∧
    (defectB (2 * s)).testBit (s + 6) = true :=
  solitonEven_all hs

/-- Exact quarter-speed self-healing soliton at odd steps `k = 2 * s + 1` (`s ≥ 4`): all bits
strictly below `s + 4` vanish, `(defectA[s+4..s+5]) = (true, true)`, and
`(defectB[s+4..s+5]) = (false, true)`. -/
theorem defect_soliton_odd {s : Nat} (hs : 4 ≤ s) :
    (∀ u, u < s + 4 →
      (defectA (2 * s + 1)).testBit u = false ∧ (defectB (2 * s + 1)).testBit u = false) ∧
    (defectA (2 * s + 1)).testBit (s + 4) = true ∧
    (defectB (2 * s + 1)).testBit (s + 4) = false ∧
    (defectA (2 * s + 1)).testBit (s + 5) = true ∧
    (defectB (2 * s + 1)).testBit (s + 5) = true := by
  obtain ⟨hlow, h1, h2, h3, h4, _, _⟩ := soliton_odd_from_even (solitonEven_all hs)
  exact ⟨hlow, h1, h2, h3, h4⟩

/-- Exact zero-boundary quarter-cone healing of a single white impulse: for every `s ≥ 4` and
`z₀ ≥ s + 5`, column `4 * s` of `zrow (lam (impulse z₀))` reads `true` at exact frontier tick
`z₀ - (s + 5)` and permanently heals back to `false` (`stripe (4 * s)`) at every tick `t > z₀ - (s + 5)`. -/
theorem zrow_impulse_heals_quarter_cone {s z₀ : Nat} (hs : 4 ≤ s) (hz : s + 5 ≤ z₀) :
    zrow (lam (impulse z₀)) (z₀ - (s + 5)) (4 * s) = true ∧
    ∀ t, z₀ - (s + 5) < t → zrow (lam (impulse z₀)) t (4 * s) = false := by
  have hsol := solitonEven_all hs
  have h4s : 4 * s = 2 * (2 * s) := by omega
  refine ⟨?_, fun t ht => ?_⟩
  · rw [zrow_lam, h4s, (sol_recon_impulse_eq_defect z₀ (2 * s)).1 (s + 5) hz]
    exact hsol.2.2.2.1
  · rw [zrow_lam]
    by_cases hgt : z₀ < t
    · rw [sol_recon_impulse_gt z₀ (4 * s) t hgt, stripe_even (by omega)]
    · rw [h4s]
      have hu_le : z₀ - t ≤ z₀ := by omega
      have heq_t : t = z₀ - (z₀ - t) := by omega
      rw [heq_t, (sol_recon_impulse_eq_defect z₀ (2 * s)).1 (z₀ - t) hu_le]
      by_cases hlt4 : z₀ - t < s + 4
      · exact (hsol.1 (z₀ - t) hlt4).1
      · have heq4 : z₀ - t = s + 4 := by omega
        rw [heq4]
        exact hsol.2.1

end Ruliology.CellularAutomata.Rule30WallCutThresholds
