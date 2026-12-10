module

public import Ruliology.CellularAutomata.Rule30HorizontalVocabulary

/-!
# Variable-cutoff bands: the cofinal coefficient 85/72

`Rule30HorizontalVocabulary.BandRate` proves the cofinal lower coefficient `117/100` for the
centered vocabulary `H w` of the single seed (words on sites `0, -1, ..., -w` over all ages). Its
band argument freezes one black-slab cutoff for every width of the band.

Here the cutoff varies with the width: `k w = ⌊w/12⌋`, `n w = ⌊7w/72⌋ - 1`, `c w = k w + n w`,
`h w = 2 k w`. Two solid black intervals whose ages differ by at most `q` and which share `2q + 1`
common cells have equal ages (`lock`), even with different cutoffs. Along a band of adjacent
widths every putative early collision therefore has one physical age, and the two ends of the
band have disjoint age budgets.

* `band`: there is `D` such that every band `[L, ⌈7L/5⌉]`, `L ≥ max 72 D`, contains a width with
  `w + ⌊w/12⌋ + ⌊7w/72⌋ + 1 ≤ H w + D`.
* `cofinal_85_over_72`: `∃ C, ∀ M, ∃ w ≥ M, 85 w ≤ 72 H w + C`. Since `85/72 > 117/100`, this
  improves the cofinal coefficient.

The single-seed input enters only through the kit theorems `recurrent_almost_full_linear`,
`vocabulary_or_black`, `twin_sample` and `shortfall_time`.

Contributed by Katip Kurtuluş with Claude (Anthropic), ChatGPT (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30VariableBands

open Ruliology.CellularAutomata Rule30Jen Rule30HorizontalDiversity Rule30HorizontalVocabulary
open FlexibleSpacing FiniteCarpet

def k (w : Nat) := w / 12
def n (w : Nat) := 7 * w / 72 - 1
def c (w : Nat) := k w + n w
def h (w : Nat) := 2 * k w

/-- **Variable-cutoff lock.** Two solid black intervals with possibly different cutoffs, ages at
most `span` apart and `2 span + 1` common cells have equal ages. -/
theorem lock {x y span c₁ c₂ C u v a b : Nat}
    (A : Solid x (-(u:Int)+a) (-(c₁:Int)-2)) (B : Solid y (-(v:Int)+b) (-(c₂:Int)-2))
    (hc₁ : c₁ ≤ C) (hc₂ : c₂ ≤ C)
    (nearX : x ≤ y+span) (nearY : y ≤ x+span)
    (roomX : C+2+a+2*span ≤ u) (roomY : C+2+b+2*span ≤ v) : x=y := by
  let p := -(C:Int)-2-(span:Int)
  have notEarlier {U V a' b' c' c'' t s : Nat} (old : Solid t (-(U:Int)+a') (-(c':Int)-2))
      (later : Solid s (-(V:Int)+b') (-(c'':Int)-2)) (h1 : c' ≤ C) (h2 : c'' ≤ C)
      (lt : t < s) (near : s ≤ t+span)
      (ro : C+2+a'+2*span ≤ U) (rl : C+2+b'+2*span ≤ V) : False := by
    have off := BlackSpacing.white_after old (s-t-1) p (by dsimp [p]; omega) (by dsimp [p]; omega)
    have on := later p (by dsimp [p]; omega) (by dsimp [p]; omega)
    rw [show t+(s-t-1+1)=s by omega,on] at off
    contradiction
  exact Nat.le_antisymm
    (Nat.le_of_not_lt (fun lt => notEarlier B A hc₂ hc₁ lt nearX roomY roomX))
    (Nat.le_of_not_lt (fun lt => notEarlier A B hc₁ hc₂ lt nearY roomX roomY))

theorem room (w : Nat) (large : 72 ≤ w) :
    c (w+1)+2+n w+2*(1+h (w+1)+n w+n (w+1)) ≤ w ∧
    c (w+1)+2+n (w+1)+2*(1+h (w+1)+n w+n (w+1)) ≤ w+1 := by
  dsimp [c, k, n, h]; omega

/-- Collision ages at adjacent widths coincide. -/
theorem adjacent {w x y : Nat} (large : 72 ≤ w)
    (a : TimeAt w (c w) (n w) (h w) x) (b : TimeAt (w+1) (c (w+1)) (n (w+1)) (h (w+1)) y) :
    x = y := by
  obtain ⟨xl,xh,A⟩ := a
  obtain ⟨yl,yh,B⟩ := b
  obtain ⟨r1,r2⟩ := room w large
  have mono : c w ≤ c (w+1) := by dsimp [c, k, n]; omega
  have hmono : h w ≤ h (w+1) := by dsimp [h, k]; omega
  exact lock (span := 1+h (w+1)+n w+n (w+1)) (C := c (w+1)) A B mono (Nat.le_refl _)
    (by omega) (by omega) r1 r2

theorem ends (L : Nat) (large : 72 ≤ L) :
    L + h L + n L + n ((7*L+4)/5) < (7*L+4)/5 := by
  dsimp [h, k, n]; omega

/-- **Variable bands.** Every sufficiently large band `[L, ⌈7L/5⌉]` contains a width with
`w + ⌊w/12⌋ + ⌊7w/72⌋ + 1 ≤ H w + D`. -/
theorem band : ∃ D : Nat, ∀ L : Nat, 72 ≤ L → D ≤ L →
    ∃ w, L ≤ w ∧ w ≤ (7*L+4)/5 ∧ w + c w + 2 ≤ H w + D := by
  obtain ⟨D0,base⟩ := TemporalRank.recurrent_almost_full_linear
  refine ⟨D0+1, fun L large dl => ?_⟩
  refine Classical.byContradiction fun none => ?_
  have small : ∀ w, L ≤ w → w ≤ (7*L+4)/5 → H w + (D0+1) < w + c w + 2 := fun w lo hi =>
    Nat.lt_of_not_le fun ok => none ⟨w, lo, hi, ok⟩
  have collide : ∀ w, L ≤ w → w ≤ (7*L+4)/5 → ∃ t, TimeAt w (c w) (n w) (h w) t := by
    intro w lo hi
    have sm := small w lo hi
    have fits : c w < w := by dsimp [c, k, n]; omega
    rcases vocabulary_or_black fits with many | often
    · have bound := base w (by omega)
      omega
    obtain ⟨T, old, black⟩ := often (n w)
    obtain ⟨ages, size, age, nd⟩ := TwinRepair.twin_sample (w := w) (k := k w) (by dsimp [k]; omega)
    have cat : Catalogue w (k w) (h w) := ⟨ages, by omega, by simpa [h] using age, nd⟩
    exact shortfall_time black old (by dsimp [c, k, n]; omega) (Nat.le_refl w)
      (by dsimp [c]; omega) cat (by dsimp [c] at sm; omega)
  obtain ⟨t, init⟩ := collide L (Nat.le_refl L) (by omega)
  have propagate (m : Nat) : L+m ≤ (7*L+4)/5 → TimeAt (L+m) (c (L+m)) (n (L+m)) (h (L+m)) t := by
    induction m with
    | zero => intro _; simpa using init
    | succ m ih =>
      intro fit
      obtain ⟨s, ev⟩ := collide (L+(m+1)) (by omega) fit
      have atNext : TimeAt (L+m+1) (c (L+m+1)) (n (L+m+1)) (h (L+m+1)) s := ev
      have same := adjacent (by omega) (ih (by omega)) atNext
      exact same ▸ ev
  have right := propagate ((7*L+4)/5 - L) (by omega)
  rw [show L+((7*L+4)/5-L) = (7*L+4)/5 by omega] at right
  have a := init.2.1
  have b := right.1
  have e := ends L large
  omega

/-- **The cofinal coefficient 85/72.** -/
theorem cofinal_85_over_72 : ∃ C : Nat, ∀ M : Nat, ∃ w ≥ M, 85*w ≤ 72*H w+C := by
  obtain ⟨D,rich⟩ := band
  refine ⟨72*D+65, fun M => ?_⟩
  obtain ⟨w,lower,_,large⟩ := rich (M+D+72) (by omega) (by omega)
  refine ⟨w, by omega, ?_⟩
  dsimp [c, k, n] at large
  omega

end Ruliology.CellularAutomata.Rule30VariableBands
