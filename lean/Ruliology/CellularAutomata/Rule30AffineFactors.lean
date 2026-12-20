module

public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30FiniteRoots
public import Ruliology.CellularAutomata.Rule30EvasivenessCertificate

/-!
# Rule 30 factor maps on the full shift

Read a block code `PiB B Φ`: a window `Φ` of minimal width `w` (`MinimalSpan`), read at stride `B`,
after every `k` steps of Rule 30, with `w`, `B`, `k` positive. When can the observed sequence
evolve by its own map `G`?

* **The map must see both sides** (`factor_window_bounds`, `factor_window_bounds_pair`,
  `factor_window_two_sided`). A window `[uB, vB]` of `G` has `uB * B ≤ -k` and `k ≤ vB * B`,
  sharpened to `-k - 1` for pair codes that ignore their left cell for some right cell.
* **The map is not eventually trivial** (`factor_not_eventually_shift_periodic`,
  `factor_not_eventually_constant`), and reading one cell out of every `B ≥ 2` gives no factor at
  all (`no_single_cell_decimation_factor`).
* **No affine factor** (`no_affine_factor`, `no_short_sum_factor`). An alternating sum over a cube
  of perturbations along a white causal diagonal (`mobius_diagonal_collapse`) excludes affine
  updates over any abelian group, and more generally any `G` with an iterate that is a sum of parts
  each reading few cells. Unlike the nonconstant scalar binary affine case covered by
  `Rule30ElementaryFactors.no_xor_last`, a rightmost endomorphism here can have a nontrivial kernel.

Encoded subspaces are outside the hypotheses.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30AffineFactors

open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30EvasivenessCertificate (evol_cone)

theorem iter_succ (t : Nat) (u : Int → Bool) (x : Int) :
    evol u (t+1) x = rule (evol u t (x-1)) (evol u t x) (evol u t (x+1)) := rfl

def flipSite (p : Int) (u : Int → Bool) (x : Int) : Bool :=
  if x == p then !(u x) else u x

def setSite (p : Int) (b : Bool) (u : Int → Bool) (x : Int) : Bool :=
  if x == p then b else u x

def zeroCfg (_x : Int) : Bool := false
def singlePulse (p : Int) (x : Int) : Bool := x == p
def iterFn {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => f (iterFn n f x)

/-- Local `B`-block map `(PiB B Φ x) I = Φ (fun j : Fin w => x (B * I + j))`. -/
def PiB {A : Type} {w : Nat} (B : Nat) (Φ : (Fin w → Bool) → A) (x : Int → Bool) (I : Int) : A :=
  Φ (fun j => x ((B : Int) * I + (j.val : Int)))

/-- A local CA `G : (Int → A) → (Int → A)` has reading window `[u, v]` if `(G y) 0` depends
only on `y I` for `u ≤ I ≤ v`. -/
def HasWindow {A : Type} (G : (Int → A) → (Int → A)) (u v : Int) : Prop :=
  ∀ y1 y2 : Int → A, (∀ I : Int, u ≤ I → I ≤ v → y1 I = y2 I) → G y1 0 = G y2 0

/-- Minimal span `[0, w-1]`: `Φ` genuinely depends on coordinate `0` and coordinate `w - 1`. -/
def MinimalSpan {A : Type} {w : Nat} (_hw : 1 ≤ w) (Φ : (Fin w → Bool) → A) : Prop :=
  (∃ u1 u2 : Fin w → Bool, (∀ j : Fin w, j.val ≠ 0 → u1 j = u2 j) ∧ Φ u1 ≠ Φ u2) ∧
  (∃ v1 v2 : Fin w → Bool, (∀ j : Fin w, j.val ≠ w - 1 → v1 j = v2 j) ∧ Φ v1 ≠ Φ v2)

theorem bool_not_eq_of_neq {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

theorem bool_eq_of_neq_both {a b c : Bool} (hab : a ≠ b) (hcb : c ≠ b) : a = c := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact absurd rfl hab | exact absurd rfl hcb

/-! ## Light-cone lemmas -/

def gp (p : Nat) (u : Int → Bool) (x : Int) : Bool :=
  xor (evol u p x) (u (x - (p : Int)))

theorem evol_eq_xor_gp (p : Nat) (u : Int → Bool) (x : Int) :
    evol u p x = xor (u (x - (p : Int))) (gp p u x) := by
  unfold gp; cases evol u p x <;> cases u (x - (p : Int)) <;> rfl

theorem gp_depends_only_right (p : Nat) (u v : Int → Bool) (x : Int)
    (h : ∀ y : Int, x - (p : Int) + 1 ≤ y → y ≤ x + (p : Int) → u y = v y) :
    gp p u x = gp p v x := by
  induction p generalizing x with
  | zero =>
    unfold gp evol; rw [show x - ((0 : Nat) : Int) = x by omega]
    cases u x <;> cases v x <;> rfl
  | succ p ih =>
    unfold gp
    have hsu : evol u (p + 1) x = xor (evol u p (x - 1)) (evol u p x || evol u p (x + 1)) := rfl
    have hsv : evol v (p + 1) x = xor (evol v p (x - 1)) (evol v p x || evol v p (x + 1)) := rfl
    rw [hsu, hsv]
    have hmid := evol_cone p u v x (fun y h1 h2 => h y (by omega) (by omega))
    have hrgt := evol_cone p u v (x + 1) (fun y h1 h2 => h y (by omega) (by omega))
    have hlgp := ih (x - 1) (fun y h1 h2 => h y (by omega) (by omega))
    rw [evol_eq_xor_gp p u (x - 1), evol_eq_xor_gp p v (x - 1),
        show x - 1 - (p : Int) = x - ((p + 1 : Nat) : Int) by omega, hmid, hrgt, hlgp]
    cases u (x - ((p + 1 : Nat) : Int)) <;> cases v (x - ((p + 1 : Nat) : Int)) <;>
    cases gp p v (x - 1) <;> cases (evol v p x || evol v p (x + 1)) <;> rfl

/-- Flipping the cell `p` changes nothing right of `p + t` after `t` steps and flips the cell `p + t`. -/
theorem flip_right_edge (t : Nat) (p : Int) (u : Int → Bool) :
    (∀ m : Int, p + (t : Int) < m → evol (flipSite p u) t m = evol u t m) ∧
    evol (flipSite p u) t (p + (t : Int)) = !(evol u t (p + (t : Int))) := by
  constructor
  · intro m hm
    apply evol_cone
    intro y hy1 _
    unfold flipSite; have hne : (y == p) = false := beq_false_of_ne (by omega); simp [hne]
  · rw [evol_eq_xor_gp t (flipSite p u) (p + (t : Int)), evol_eq_xor_gp t u (p + (t : Int))]
    have hgp : gp t (flipSite p u) (p + (t : Int)) = gp t u (p + (t : Int)) := by
      apply gp_depends_only_right; intro y hy1 _
      unfold flipSite; have hne : (y == p) = false := beq_false_of_ne (by omega); simp [hne]
    rw [hgp, show p + (t : Int) - (t : Int) = p by omega]
    unfold flipSite; simp only [beq_self_eq_true, ↓reduceIte]
    cases u p <;> cases gp t u (p + (t : Int)) <;> rfl

/-- Flipping the cell `q` changes nothing left of `q - t` after `t` steps, and changes the cell
`q - t` exactly when the diagonal `q - 1 - r` is white at every time `r < t`. -/
theorem flip_left_diagonal (t : Nat) (q : Int) (u : Int → Bool) :
    (∀ m : Int, m < q - (t : Int) → evol (flipSite q u) t m = evol u t m) ∧
    (evol (flipSite q u) t (q - (t : Int)) ≠ evol u t (q - (t : Int)) ↔
      ∀ r : Nat, r < t → evol u r (q - 1 - (r : Int)) = false) := by
  have hlt : ∀ s : Nat, ∀ m : Int, m < q - (s : Int) → evol (flipSite q u) s m = evol u s m := by
    intro s m hm
    apply evol_cone; intro y _ hy2
    unfold flipSite; have hne : (y == q) = false := beq_false_of_ne (by omega); simp [hne]
  refine ⟨hlt t, ?_⟩
  induction t with
  | zero =>
    unfold evol flipSite; simp only [Int.ofNat_zero, Int.sub_zero, beq_self_eq_true, ↓reduceIte]
    constructor
    · intro _ r hr; omega
    · intro _; cases u q <;> decide
  | succ t ih =>
    have hstep : evol (flipSite q u) (t + 1) (q - ((t + 1 : Nat) : Int)) =
        rule (evol u t (q - ((t + 1 : Nat) : Int) - 1))
                (evol u t (q - ((t + 1 : Nat) : Int)))
                (evol (flipSite q u) t (q - (t : Int))) := by
      change rule (evol (flipSite q u) t (q - ((t + 1 : Nat) : Int) - 1))
                     (evol (flipSite q u) t (q - ((t + 1 : Nat) : Int)))
                     (evol (flipSite q u) t (q - ((t + 1 : Nat) : Int) + 1)) = _
      rw [hlt t _ (by omega), hlt t _ (by omega), show q - ((t + 1 : Nat) : Int) + 1 = q - (t : Int) by omega]
    have hstep_u : evol u (t + 1) (q - ((t + 1 : Nat) : Int)) =
        rule (evol u t (q - ((t + 1 : Nat) : Int) - 1))
                (evol u t (q - ((t + 1 : Nat) : Int)))
                (evol u t (q - (t : Int))) := by
      change rule (evol u t (q - ((t + 1 : Nat) : Int) - 1))
                     (evol u t (q - ((t + 1 : Nat) : Int)))
                     (evol u t (q - ((t + 1 : Nat) : Int) + 1)) = _
      rw [show q - ((t + 1 : Nat) : Int) + 1 = q - (t : Int) by omega]
    rw [hstep, hstep_u, show q - ((t + 1 : Nat) : Int) = q - 1 - (t : Int) by omega]
    unfold rule
    constructor
    · intro hne r hr
      have hmid_false : evol u t (q - 1 - (t : Int)) = false := by
        cases h : evol u t (q - 1 - (t : Int))
        · rfl
        · exfalso; apply hne; rw [h]; simp
      have hprev_ne : evol (flipSite q u) t (q - (t : Int)) ≠ evol u t (q - (t : Int)) := by
        intro heq; apply hne; rw [heq]
      by_cases hrt : r < t
      · exact (ih.mp hprev_ne) r hrt
      · have : r = t := by omega
        subst this; exact hmid_false
    · intro hall
      have hprev_ne : evol (flipSite q u) t (q - (t : Int)) ≠ evol u t (q - (t : Int)) :=
        ih.mpr (fun r hr => hall r (by omega))
      have hmid_false : evol u t (q - 1 - (t : Int)) = false := hall t (by omega)
      rw [hmid_false]
      cases ha : evol u t (q - 1 - (t : Int) - 1) <;>
      cases hb : evol (flipSite q u) t (q - (t : Int)) <;>
      cases hc : evol u t (q - (t : Int))
      · exfalso; exact hprev_ne (hb.trans hc.symm)
      · decide
      · decide
      · exfalso; exact hprev_ne (hb.trans hc.symm)
      · exfalso; exact hprev_ne (hb.trans hc.symm)
      · decide
      · decide
      · exfalso; exact hprev_ne (hb.trans hc.symm)

/-- Helper: solving a list of `(time, site, target)` constraints whose leftmost input indices
`site - time` are strictly increasing (`i_0 < i_1 < ...`) starting from a base configuration `u0`
(only modifying coordinates in `{site - time}`). -/
def solveConstraints (u0 : Int → Bool) : List (Nat × Int × Bool) → Int → Bool
  | [] => u0
  | (t, x, target) :: rest =>
    let u_rest := solveConstraints u0 rest
    let p := x - (t : Int)
    setSite p (xor target (gp t u_rest x)) u_rest

theorem solveConstraints_sound (u0 : Int → Bool) (cs : List (Nat × Int × Bool))
    (hstrict : ∀ i j, i < j → (hi : i < cs.length) → (hj : j < cs.length) →
      (cs[i].2.1 - (cs[i].1 : Int)) < (cs[j].2.1 - (cs[j].1 : Int))) :
    (∀ (k : Nat) (hk : k < cs.length), evol (solveConstraints u0 cs) cs[k].1 cs[k].2.1 = cs[k].2.2) ∧
    (∀ y : Int, (∀ (k : Nat) (hk : k < cs.length), y ≠ cs[k].2.1 - (cs[k].1 : Int)) →
      solveConstraints u0 cs y = u0 y) := by
  induction cs with
  | nil => exact ⟨fun _ hk => by simp at hk, fun _ _ => rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨t0, x0, b0⟩
    have htl_strict : ∀ i j, i < j → (hi : i < tl.length) → (hj : j < tl.length) →
        (tl[i].2.1 - (tl[i].1 : Int)) < (tl[j].2.1 - (tl[j].1 : Int)) := by
      intro i j hij hi hj
      exact hstrict (i + 1) (j + 1) (by omega) (by simp; omega) (by simp; omega)
    obtain ⟨ih_sat, ih_keep⟩ := ih htl_strict
    let u_tl := solveConstraints u0 tl
    let p0 := x0 - (t0 : Int)
    let u_new := setSite p0 (xor b0 (gp t0 u_tl x0)) u_tl
    have hlt_all : ∀ (k : Nat) (hk : k < tl.length), p0 < tl[k].2.1 - (tl[k].1 : Int) := by
      intro k hk
      exact hstrict 0 (k + 1) (by omega) (by simp) (by simp; omega)
    constructor
    · intro k hk
      cases k with
      | zero =>
        change evol u_new t0 x0 = b0
        rw [evol_eq_xor_gp t0 u_new x0]
        have hgp : gp t0 u_new x0 = gp t0 u_tl x0 := by
          apply gp_depends_only_right; intro y hy1 _
          dsimp only [u_new]; unfold setSite
          have hne : (y == p0) = false := beq_false_of_ne (by dsimp only [p0]; omega)
          simp [hne]
        rw [hgp]; dsimp only [u_new, p0]; unfold setSite
        simp only [beq_self_eq_true, ↓reduceIte]
        cases b0 <;> cases gp t0 u_tl x0 <;> rfl
      | succ k' =>
        have hk' : k' < tl.length := by simp at hk; omega
        change evol u_new tl[k'].1 tl[k'].2.1 = tl[k'].2.2
        have hcone : evol u_new tl[k'].1 tl[k'].2.1 = evol u_tl tl[k'].1 tl[k'].2.1 := by
          apply evol_cone; intro y hy1 _
          have hlt := hlt_all k' hk'
          dsimp only [u_new]; unfold setSite
          have hne : (y == p0) = false := beq_false_of_ne (by omega)
          simp [hne]
        rw [hcone]; exact ih_sat k' hk'
    · intro y hy
      change u_new y = u0 y
      have hne0 : y ≠ p0 := hy 0 (by simp)
      dsimp only [u_new]; unfold setSite
      rw [beq_false_of_ne hne0]
      exact ih_keep y (fun k hk => hy (k + 1) (by simp; omega))

/-- For every `w ≥ 1, t ≥ 1` and every `a : Fin (w - 1) → Bool`, setting `q := (w - 1 : Int) + t`,
there exists `xhat : Int → Bool` with:
1. `∀ r < t, evol xhat r (q - 1 - r) = false`,
2. `∀ j < w - 1, evol xhat t j = a ⟨j, hj⟩`. -/
theorem right_diagonal_steering (w t : Nat) (hw : 1 ≤ w) (a : Fin (w - 1) → Bool) :
    let q : Int := (w - 1 : Int) + (t : Int)
    ∃ xhat : Int → Bool,
      (∀ r : Nat, r < t → evol xhat r (q - 1 - (r : Int)) = false) ∧
      (∀ (j : Nat) (hj : j < w - 1), evol xhat t (j : Int) = a ⟨j, hj⟩) := by
  intro q
  -- Build constraints in strictly increasing order of leftmost input index `site - time`:
  -- First `j = 0, ..., w - 2` at `(t, j)` with leftmost index `j - t ∈ [-t, w - 2 - t]`,
  -- then `r = t - 1, t - 2, ..., 0` at `(r, q - 1 - r)` with leftmost index `q - 1 - 2r ∈ [w - t, w - 2 + t]`.
  let c_row : List (Nat × Int × Bool) :=
    (List.finRange (w - 1)).map (fun j => (t, (j.val : Int), a j))
  let c_diag : List (Nat × Int × Bool) :=
    (List.range t).map (fun idx => let r := t - 1 - idx; (r, q - 1 - (r : Int), false))
  let cs := c_row ++ c_diag
  have hlen_row : c_row.length = w - 1 := by simp [c_row]
  have hlen_diag : c_diag.length = t := by simp [c_diag]
  have hlen : cs.length = (w - 1) + t := by simp [cs, hlen_row, hlen_diag]
  have hget_row : ∀ (j : Nat) (hj : j < w - 1), cs[j]'(by omega) = (t, (j : Int), a ⟨j, hj⟩) := by
    intro j hj
    dsimp only [cs]; rw [List.getElem_append_left (by omega)]
    simp [c_row]
  have hget_diag : ∀ (idx : Nat) (hidx : idx < t),
      cs[(w - 1) + idx]'(by omega) = (t - 1 - idx, q - 1 - ((t - 1 - idx : Nat) : Int), false) := by
    intro idx hidx
    dsimp only [cs]; rw [List.getElem_append_right (by omega)]
    have hsub : (w - 1) + idx - c_row.length = idx := by omega
    simp [c_diag, hsub]
  have hstrict : ∀ i j, i < j → (hi : i < cs.length) → (hj : j < cs.length) →
      (cs[i].2.1 - (cs[i].1 : Int)) < (cs[j].2.1 - (cs[j].1 : Int)) := by
    intro i j hij hi hj
    by_cases hi1 : i < w - 1
    · rw [hget_row i hi1]
      by_cases hj1 : j < w - 1
      · rw [hget_row j hj1]; dsimp only; omega
      · have hidx : j - (w - 1) < t := by omega
        have heqj : j = (w - 1) + (j - (w - 1)) := by omega
        have h := hget_diag (j - (w - 1)) hidx
        have h' : cs[j]'hj = (t - 1 - (j - (w - 1)), q - 1 - ((t - 1 - (j - (w - 1)) : Nat) : Int), false) := by
          simpa only [← heqj] using h
        rw [h']; dsimp only [q]; omega
    · have hi_idx : i - (w - 1) < t := by omega
      have hj_idx : j - (w - 1) < t := by omega
      have h1 : cs[i]'hi = (t - 1 - (i - (w - 1)), q - 1 - ((t - 1 - (i - (w - 1)) : Nat) : Int), false) := by
        have h := hget_diag (i - (w - 1)) hi_idx
        have heq : (w - 1) + (i - (w - 1)) = i := by omega
        simpa [heq] using h
      have h2 : cs[j]'hj = (t - 1 - (j - (w - 1)), q - 1 - ((t - 1 - (j - (w - 1)) : Nat) : Int), false) := by
        have h := hget_diag (j - (w - 1)) hj_idx
        have heq : (w - 1) + (j - (w - 1)) = j := by omega
        simpa [heq] using h
      rw [h1, h2]; dsimp only [q]; omega
  obtain ⟨hsat, _⟩ := solveConstraints_sound zeroCfg cs hstrict
  refine ⟨solveConstraints zeroCfg cs, ?_, ?_⟩
  · intro r hr
    let idx := t - 1 - r
    have hidx : idx < t := by dsimp only [idx]; omega
    have h := hsat ((w - 1) + idx) (by omega)
    rw [hget_diag idx hidx] at h
    have hreq : t - 1 - idx = r := by dsimp only [idx]; omega
    rw [hreq] at h; exact h
  · intro j hj
    have h := hsat j (by omega)
    rw [hget_row j hj] at h; exact h

/-! ## Windows of factor maps -/

/-- Helper: finite-window preimage of any `y : Int → Bool` on `[A, B]` under `(fun u => evol u t)`
(explicitly constructed via `solveConstraints` with zero compactness/König needed!). -/
theorem evol_finite_surjective (t : Nat) (A : Int) (len : Nat) (y : Int → Bool) :
    ∃ z : Int → Bool, ∀ i : Nat, i < len → evol z t (A + (i : Int)) = y (A + (i : Int)) := by
  let cs : List (Nat × Int × Bool) :=
    (List.range len).map (fun i : Nat => (t, A + (i : Int), y (A + (i : Int))))
  have hlen : cs.length = len := by simp [cs]
  have hget : ∀ (i : Nat) (hi : i < len), cs[i]'(by omega) = (t, A + (i : Int), y (A + (i : Int))) := by
    intro i hi; simp only [cs, List.getElem_map, List.getElem_range]
  have hstrict : ∀ i j, i < j → (hi : i < cs.length) → (hj : j < cs.length) →
      (cs[i].2.1 - (cs[i].1 : Int)) < (cs[j].2.1 - (cs[j].1 : Int)) := by
    intro i j hij hi hj
    rw [hget i (by omega), hget j (by omega)]; dsimp only; omega
  obtain ⟨hsat, _⟩ := solveConstraints_sound zeroCfg cs hstrict
  refine ⟨solveConstraints zeroCfg cs, fun i hi => ?_⟩
  have h := hsat i (by omega); rw [hget i hi] at h; exact h

private theorem factor_window_parts :
    -- Part 1: Exact sharp window bounds `uB * B ≤ -k` and `k ≤ vB * B`:
    (∀ {A : Type} {w : Nat} (hw : 1 ≤ w) (B k : Nat), 1 ≤ B → 1 ≤ k →
      ∀ (Φ : (Fin w → Bool) → A), MinimalSpan hw Φ →
      ∀ (G : (Int → A) → (Int → A)) (uB vB : Int),
      HasWindow G uB vB →
      (∀ x : Int → Bool, PiB B Φ (evol x k) = G (PiB B Φ x)) →
      uB * (B : Int) ≤ -(k : Int) ∧ (k : Int) ≤ vB * (B : Int)) ∧
    -- Part 2: Refined `w = 2, B = 1` non-left-permutive bound `u ≤ -k - 1`:
    (∀ {A : Type} (k : Nat), 1 ≤ k →
      ∀ (Φ : (Fin 2 → Bool) → A), MinimalSpan (by omega) Φ →
      ∀ (c1 : Bool), Φ (fun j => if j.val == 0 then false else c1) =
                     Φ (fun j => if j.val == 0 then true else c1) →
      ∀ (G : (Int → A) → (Int → A)) (u v : Int),
      HasWindow G u v →
      (∀ x : Int → Bool, PiB 1 Φ (evol x k) = G (PiB 1 Φ x)) →
      u ≤ -(k : Int) - 1) ∧
    -- Part 3: Zero shift / periodic / nilpotent / eventually shift-periodic / one-sided factors:
    (∀ {A : Type} {w : Nat} (hw : 1 ≤ w) (B k : Nat), 1 ≤ B → 1 ≤ k →
      ∀ (Φ : (Fin w → Bool) → A), MinimalSpan hw Φ →
      ∀ (G : (Int → A) → (Int → A)),
      (∀ x : Int → Bool, PiB B Φ (evol x k) = G (PiB B Φ x)) →
      (∀ (m p : Nat) (d : Int), 1 ≤ p →
        ¬ (∀ x : Int → Bool, iterFn (m + p) G (PiB B Φ x) 0 = iterFn m G (PiB B Φ x) d)) ∧
      (∀ (m : Nat) (c : A), 1 ≤ m →
        ¬ (∀ x : Int → Bool, iterFn m G (PiB B Φ x) 0 = c)) ∧
      (∀ uB vB : Int, HasWindow G uB vB → uB < 0 ∧ 0 < vB)) ∧
    -- Part 4: Sub-block decimation `w = 1, B ≥ 2` impossible even for non-local `G`:
    (∀ {A : Type} (B k : Nat), 2 ≤ B → 1 ≤ k →
      ∀ (Φ : (Fin 1 → Bool) → A), MinimalSpan (by omega) Φ →
      ∀ (G : (Int → A) → (Int → A)),
      ¬ (∀ x : Int → Bool, PiB B Φ (evol x k) = G (PiB B Φ x))) := by
  -- Helper: left-perturbation witness `x, x' = flipSite (-k) x` where `(PiB B Φ (F^k x)) 0 ≠ (PiB B Φ (F^k x')) 0`:
  have hleft_wit : ∀ {A : Type} {w : Nat} (hw : 1 ≤ w) (B k : Nat) (Φ : (Fin w → Bool) → A),
      MinimalSpan hw Φ →
      ∃ x : Int → Bool, PiB B Φ (evol x k) 0 ≠ PiB B Φ (evol (flipSite (-(k : Int)) x) k) 0 := by
    intro A w hw B k Φ hmin
    obtain ⟨u1, u2, hu_eq, hu_ne⟩ := hmin.1
    -- Solve `evol x k j = u1 j` for `j = 1, ..., w - 1` using `evol_finite_surjective`:
    obtain ⟨x, hx⟩ := evol_finite_surjective k 1 (w - 1) (fun z =>
      if h : z.toNat < w then u1 ⟨z.toNat, h⟩ else false)
    refine ⟨x, ?_⟩
    have hL1 := flip_right_edge k (-(k : Int)) x
    have h0_flip : evol (flipSite (-(k : Int)) x) k 0 = !(evol x k 0) := by
      have h := hL1.2; rw [show -(k : Int) + (k : Int) = 0 by omega] at h; exact h
    have hpos_eq : ∀ (j : Fin w), j.val ≠ 0 →
        evol x k (j.val : Int) = u1 j ∧ evol (flipSite (-(k : Int)) x) k (j.val : Int) = u1 j := by
      intro j hj
      have h1 := hx (j.val - 1) (by omega)
      have heq1 : (1 : Int) + ((j.val - 1 : Nat) : Int) = (j.val : Int) := by omega
      rw [heq1] at h1
      have hto : ((j.val : Int)).toNat = j.val := by omega
      have hlt : ((j.val : Int)).toNat < w := by omega
      simp only [hlt, ↓reduceDIte] at h1
      have hfin : (⟨((j.val : Int)).toNat, hlt⟩ : Fin w) = j := by apply Fin.ext; exact hto
      rw [hfin] at h1
      have h2 := hL1.1 (j.val : Int) (by omega)
      exact ⟨h1, h2.trans h1⟩
    -- Notice `{evol x k 0, evol (flipSite (-k) x) k 0} = {u1 0, u2 0}`!
    have h0_ne : u1 ⟨0, by omega⟩ ≠ u2 ⟨0, by omega⟩ := by
      intro heq; apply hu_ne; congr 1; apply funext; intro j
      by_cases hj : j.val = 0
      · have : j = ⟨0, by omega⟩ := Fin.ext hj; rw [this]; exact heq
      · exact hu_eq j hj
    have hmatch : (fun j : Fin w => evol x k ((B : Int) * 0 + (j.val : Int))) = u1 ∧
                  (fun j : Fin w => evol (flipSite (-(k : Int)) x) k ((B : Int) * 0 + (j.val : Int))) = u2 ∨
                  (fun j : Fin w => evol x k ((B : Int) * 0 + (j.val : Int))) = u2 ∧
                  (fun j : Fin w => evol (flipSite (-(k : Int)) x) k ((B : Int) * 0 + (j.val : Int))) = u1 := by
      by_cases hb : evol x k 0 = u1 ⟨0, by omega⟩
      · left; constructor <;> (apply funext; intro j; simp only [Int.mul_zero, Int.zero_add])
        · by_cases hj : j.val = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj; rw [this]; exact hb
          · exact (hpos_eq j hj).1
        · by_cases hj : j.val = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj; rw [this, show ((0 : Nat) : Int) = 0 by rfl, h0_flip, hb]
            exact bool_not_eq_of_neq h0_ne
          · exact (hpos_eq j hj).2.trans (hu_eq j hj)
      · right; constructor <;> (apply funext; intro j; simp only [Int.mul_zero, Int.zero_add])
        · by_cases hj : j.val = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj; rw [this, show ((0 : Nat) : Int) = 0 by rfl]
            exact bool_eq_of_neq_both hb h0_ne.symm
          · exact (hpos_eq j hj).1.trans (hu_eq j hj)
        · by_cases hj : j.val = 0
          · have : j = ⟨0, by omega⟩ := Fin.ext hj; rw [this, show ((0 : Nat) : Int) = 0 by rfl, h0_flip]
            exact bool_not_eq_of_neq hb
          · exact (hpos_eq j hj).2
    unfold PiB
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hu_ne
    · rw [h1, h2]; exact hu_ne.symm
  -- Helper: right-perturbation witness `x, x' = flipSite (w - 1 + k) x` where `(PiB B Φ (F^k x)) 0 ≠ (PiB B Φ (F^k x')) 0`:
  have hright_wit : ∀ {A : Type} {w : Nat} (hw : 1 ≤ w) (B k : Nat) (Φ : (Fin w → Bool) → A),
      MinimalSpan hw Φ →
      ∃ x : Int → Bool, PiB B Φ (evol x k) 0 ≠ PiB B Φ (evol (flipSite ((w - 1 : Int) + (k : Int)) x) k) 0 := by
    intro A w hw B k Φ hmin
    obtain ⟨v1, v2, hv_eq, hv_ne⟩ := hmin.2
    let a : Fin (w - 1) → Bool := fun j => v1 ⟨j.val, by omega⟩
    obtain ⟨xhat, hdiag, hrow⟩ := right_diagonal_steering w k hw a
    let q : Int := (w - 1 : Int) + (k : Int)
    refine ⟨xhat, ?_⟩
    have hL2 := flip_left_diagonal k q xhat
    have hlast_ne : evol (flipSite q xhat) k (w - 1 : Int) ≠ evol xhat k (w - 1 : Int) := by
      have h := hL2.2.mpr hdiag
      rw [show q - (k : Int) = (w - 1 : Int) by dsimp only [q]; omega] at h; exact h
    have hlt_eq : ∀ (j : Fin w), j.val ≠ w - 1 →
        evol xhat k (j.val : Int) = v1 j ∧ evol (flipSite q xhat) k (j.val : Int) = v1 j := by
      intro j hj
      have h1 := hrow j.val (by omega)
      have h2 := hL2.1 (j.val : Int) (by dsimp only [q]; omega)
      exact ⟨h1, h2.trans h1⟩
    have hvlast_ne : v1 ⟨w - 1, by omega⟩ ≠ v2 ⟨w - 1, by omega⟩ := by
      intro heq; apply hv_ne; congr 1; apply funext; intro j
      by_cases hj : j.val = w - 1
      · have : j = ⟨w - 1, by omega⟩ := Fin.ext hj; rw [this]; exact heq
      · exact hv_eq j hj
    have hmatch : (fun j : Fin w => evol xhat k ((B : Int) * 0 + (j.val : Int))) = v1 ∧
                  (fun j : Fin w => evol (flipSite q xhat) k ((B : Int) * 0 + (j.val : Int))) = v2 ∨
                  (fun j : Fin w => evol xhat k ((B : Int) * 0 + (j.val : Int))) = v2 ∧
                  (fun j : Fin w => evol (flipSite q xhat) k ((B : Int) * 0 + (j.val : Int))) = v1 := by
      by_cases hb : evol xhat k (w - 1 : Int) = v1 ⟨w - 1, by omega⟩
      · left; constructor <;> (apply funext; intro j; simp only [Int.mul_zero, Int.zero_add])
        · by_cases hj : j.val = w - 1
          · have : j = ⟨w - 1, by omega⟩ := Fin.ext hj; rw [this, show ((w - 1 : Nat) : Int) = (w - 1 : Int) by omega]; exact hb
          · exact (hlt_eq j hj).1
        · by_cases hj : j.val = w - 1
          · have : j = ⟨w - 1, by omega⟩ := Fin.ext hj; rw [this, show ((w - 1 : Nat) : Int) = (w - 1 : Int) by omega]
            exact bool_eq_of_neq_both (hb ▸ hlast_ne) hvlast_ne.symm
          · exact (hlt_eq j hj).2.trans (hv_eq j hj)
      · right; constructor <;> (apply funext; intro j; simp only [Int.mul_zero, Int.zero_add])
        · by_cases hj : j.val = w - 1
          · have : j = ⟨w - 1, by omega⟩ := Fin.ext hj; rw [this, show ((w - 1 : Nat) : Int) = (w - 1 : Int) by omega]
            exact bool_eq_of_neq_both hb hvlast_ne.symm
          · exact (hlt_eq j hj).1.trans (hv_eq j hj)
        · by_cases hj : j.val = w - 1
          · have : j = ⟨w - 1, by omega⟩ := Fin.ext hj; rw [this, show ((w - 1 : Nat) : Int) = (w - 1 : Int) by omega]
            exact bool_eq_of_neq_both hlast_ne (fun h => hb h.symm)
          · exact (hlt_eq j hj).2
    unfold PiB
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hv_ne
    · rw [h1, h2]; exact hv_ne.symm
  -- Prove Part 1:
  have hPart1 : ∀ {A : Type} {w : Nat} (hw : 1 ≤ w) (B k : Nat) (hB : 1 ≤ B) (hk : 1 ≤ k)
      (Φ : (Fin w → Bool) → A) (hmin : MinimalSpan hw Φ)
      (G : (Int → A) → (Int → A)) (uB vB : Int),
      HasWindow G uB vB →
      (∀ x : Int → Bool, PiB B Φ (evol x k) = G (PiB B Φ x)) →
      uB * (B : Int) ≤ -(k : Int) ∧ (k : Int) ≤ vB * (B : Int) := by
    intro A w hw B k hB hk Φ hmin G uB vB hwin hinter
    constructor
    · -- `uB * B ≤ -k`:
      by_cases h : uB * (B : Int) ≤ -(k : Int)
      · exact h
      · exfalso
        obtain ⟨x, hxne⟩ := hleft_wit hw B k Φ hmin
        have heq_win : ∀ I : Int, uB ≤ I → I ≤ vB → PiB B Φ x I = PiB B Φ (flipSite (-(k : Int)) x) I := by
          intro I hI1 _
          unfold PiB; congr 1; apply funext; intro j
          unfold flipSite
          have hmul : uB * (B : Int) ≤ I * (B : Int) := Int.mul_le_mul_of_nonneg_right hI1 (by omega)
          have hne : ((B : Int) * I + (j.val : Int) == -(k : Int)) = false :=
            beq_false_of_ne (by rw [Int.mul_comm (B : Int) I]; omega)
          simp [hne]
        have hGeq := hwin (PiB B Φ x) (PiB B Φ (flipSite (-(k : Int)) x)) heq_win
        rw [← congrFun (hinter x) 0, ← congrFun (hinter (flipSite (-(k : Int)) x)) 0] at hGeq
        exact hxne hGeq
    · -- `k ≤ vB * B`:
      by_cases h : (k : Int) ≤ vB * (B : Int)
      · exact h
      · exfalso
        obtain ⟨x, hxne⟩ := hright_wit hw B k Φ hmin
        have heq_win : ∀ I : Int, uB ≤ I → I ≤ vB →
            PiB B Φ x I = PiB B Φ (flipSite ((w - 1 : Int) + (k : Int)) x) I := by
          intro I _ hI2
          unfold PiB; congr 1; apply funext; intro j
          unfold flipSite
          have hmul : I * (B : Int) ≤ vB * (B : Int) := Int.mul_le_mul_of_nonneg_right hI2 (by omega)
          have hne : ((B : Int) * I + (j.val : Int) == (w - 1 : Int) + (k : Int)) = false :=
            beq_false_of_ne (by rw [Int.mul_comm (B : Int) I]; omega)
          simp [hne]
        have hGeq := hwin (PiB B Φ x) (PiB B Φ (flipSite ((w - 1 : Int) + (k : Int)) x)) heq_win
        rw [← congrFun (hinter x) 0, ← congrFun (hinter (flipSite ((w - 1 : Int) + (k : Int)) x)) 0] at hGeq
        exact hxne hGeq
  refine ⟨hPart1, ?_, ?_, ?_⟩
  · -- Part 2: Refined `w = 2, B = 1` non-left-permutive bound `u ≤ -k - 1`:
    intro A k hk Φ hmin c1 hnlp G u v hwin hinter
    by_cases h : u ≤ -(k : Int) - 1
    · exact h
    · exfalso
      obtain ⟨u1, u2, hu_eq, hu_ne⟩ := hmin.1
      let b1 := u1 ⟨1, by omega⟩
      -- Construct `x` with `x (1 - k) = c1` and `evol x k 1 = b1`!
      -- Notice `evol x k 1` has leftmost input index `1 - k`; wait: `x (1 - k)` IS the leftmost input of `(k, 1)`!
      -- Use `right_diagonal_steering`'s diagonal steering at `q1 = 1 + k`: `x (1 - k) = c1` is FIXED first, then steer the
      -- right diagonal `(r, k - r)` for `r = 0..k-1` (leftmost indices `k - 2r ≥ 2 - k > 1 - k`), and flip `x (1 + k)` if needed!
      let c_diag : List (Nat × Int × Bool) :=
        (List.range k).map (fun idx => let r := k - 1 - idx; (r, (k : Int) - (r : Int), false))
      let u_base : Int → Bool := setSite (1 - (k : Int)) c1 zeroCfg
      have hstrict : ∀ i j, i < j → (hi : i < c_diag.length) → (hj : j < c_diag.length) →
          (c_diag[i].2.1 - (c_diag[i].1 : Int)) < (c_diag[j].2.1 - (c_diag[j].1 : Int)) := by
        intro i j hij hi hj
        simp only [c_diag, List.length_map, List.length_range] at hi hj
        simp only [c_diag, List.getElem_map, List.getElem_range]
        omega
      obtain ⟨hsat, hkeep⟩ := solveConstraints_sound u_base c_diag hstrict
      let x0 := solveConstraints u_base c_diag
      have hx0_c1 : x0 (1 - (k : Int)) = c1 := by
        have h1 : x0 (1 - (k : Int)) = u_base (1 - (k : Int)) := hkeep (1 - (k : Int)) (fun idx hidx => by
          simp only [c_diag, List.getElem_map, List.getElem_range]; simp only [c_diag, List.length_map, List.length_range] at hidx; omega)
        rw [h1]; dsimp only [u_base]; unfold setSite; simp
      have hx0_diag : ∀ r : Nat, r < k → evol x0 r ((1 + (k : Int)) - 1 - (r : Int)) = false := by
        intro r hr
        let idx := k - 1 - r
        have h := hsat idx (by simp [c_diag]; dsimp only [idx]; omega)
        simp only [c_diag, List.getElem_map, List.getElem_range] at h
        have hreq : k - 1 - idx = r := by dsimp only [idx]; omega
        rw [hreq] at h
        rw [show 1 + (k : Int) - 1 - (r : Int) = (k : Int) - (r : Int) by omega]
        exact h
      -- Choose `x ∈ {x0, flipSite (1 + k) x0}` so that `evol x k 1 = b1`!
      let x : Int → Bool := if evol x0 k 1 == b1 then x0 else flipSite (1 + (k : Int)) x0
      have hx_c1 : x (1 - (k : Int)) = c1 := by
        dsimp only [x]; split
        · exact hx0_c1
        · unfold flipSite; rw [beq_false_of_ne (by omega)]; exact hx0_c1
      have hx_b1 : evol x k 1 = b1 := by
        dsimp only [x]; split
        · rename_i hbeq; exact beq_iff_eq.mp hbeq
        · rename_i hneq
          have hne : evol x0 k 1 ≠ b1 := fun heq => hneq (beq_iff_eq.mpr heq)
          have hL2 := (flip_left_diagonal k (1 + (k : Int)) x0).2.mpr hx0_diag
          rw [show 1 + (k : Int) - (k : Int) = 1 by omega] at hL2
          cases ha : evol (flipSite (1 + (k : Int)) x0) k 1 <;>
          cases hb : evol x0 k 1 <;> cases hc : b1
          · exfalso; exact hne (hb.trans hc.symm)
          · exfalso; exact hL2 (ha.trans hb.symm)
          · rfl
          · exfalso; exact hne (hb.trans hc.symm)
          · exfalso; exact hne (hb.trans hc.symm)
          · rfl
          · exfalso; exact hL2 (ha.trans hb.symm)
          · exfalso; exact hne (hb.trans hc.symm)
      -- Now flip `x (-k)`: `(PiB 1 Φ x) I = (PiB 1 Φ (flipSite (-k) x)) I` for ALL `I ≥ -k`!
      let x' := flipSite (-(k : Int)) x
      have heq_win : ∀ I : Int, u ≤ I → I ≤ v → PiB 1 Φ x I = PiB 1 Φ x' I := by
        intro I hI1 _
        by_cases hIeq : I = -(k : Int)
        · subst hIeq; unfold PiB
          have h1 : (fun j : Fin 2 => x (((1 : Nat) : Int) * -(k : Int) + (j.val : Int))) =
              (fun j : Fin 2 => if j.val == 0 then x (-(k : Int)) else c1) := by
            apply funext; intro j; rcases j with ⟨jv, hjv⟩
            match jv, hjv with
            | 0, _ => simp
            | 1, _ =>
              rw [show ((1 : Nat) : Int) * -(k : Int) + ((1 : Nat) : Int) = 1 - (k : Int) by omega, hx_c1]; rfl
          have h2 : (fun j : Fin 2 => x' (((1 : Nat) : Int) * -(k : Int) + (j.val : Int))) =
              (fun j : Fin 2 => if j.val == 0 then !(x (-(k : Int))) else c1) := by
            apply funext; intro j; rcases j with ⟨jv, hjv⟩
            match jv, hjv with
            | 0, _ => dsimp only [x']; unfold flipSite; simp
            | 1, _ =>
              dsimp only [x']; unfold flipSite
              rw [show ((1 : Nat) : Int) * -(k : Int) + ((1 : Nat) : Int) = 1 - (k : Int) by omega,
                  beq_false_of_ne (by omega), hx_c1]; rfl
          rw [h1, h2]
          cases x (-(k : Int))
          · exact hnlp
          · exact hnlp.symm
        · unfold PiB; congr 1; apply funext; intro j
          dsimp only [x']; unfold flipSite
          have hne : (((1 : Nat) : Int) * I + (j.val : Int) == -(k : Int)) = false :=
            beq_false_of_ne (by omega)
          rw [hne]; rfl
      have hGeq := hwin (PiB 1 Φ x) (PiB 1 Φ x') heq_win
      rw [← congrFun (hinter x) 0, ← congrFun (hinter x') 0] at hGeq
      -- Yet `(PiB 1 Φ (F^k x)) 0 ≠ (PiB 1 Φ (F^k x')) 0` by `flip_right_edge`!
      have hL1 := flip_right_edge k (-(k : Int)) x
      have h0_flip : evol x' k 0 = !(evol x k 0) := by
        have h := hL1.2; rw [show -(k : Int) + (k : Int) = 0 by omega] at h; exact h
      have h1_same : evol x' k 1 = b1 := (hL1.1 1 (by omega)).trans hx_b1
      have h0_ne : u1 ⟨0, by omega⟩ ≠ u2 ⟨0, by omega⟩ := by
        intro heq; apply hu_ne; congr 1; apply funext; intro j; rcases j with ⟨jv, hjv⟩
        match jv, hjv with
        | 0, _ => exact heq
        | 1, _ => exact hu_eq ⟨1, by omega⟩ (by simp)
      have hpair : (fun j : Fin 2 => evol x k (((1 : Nat) : Int) * 0 + (j.val : Int))) = u1 ∧
                   (fun j : Fin 2 => evol x' k (((1 : Nat) : Int) * 0 + (j.val : Int))) = u2 ∨
                   (fun j : Fin 2 => evol x k (((1 : Nat) : Int) * 0 + (j.val : Int))) = u2 ∧
                   (fun j : Fin 2 => evol x' k (((1 : Nat) : Int) * 0 + (j.val : Int))) = u1 := by
        by_cases hb : evol x k 0 = u1 ⟨0, by omega⟩
        · left; constructor <;> (apply funext; intro j; rcases j with ⟨jv, hjv⟩; simp only [Int.mul_zero, Int.zero_add])
          · match jv, hjv with | 0, _ => exact hb | 1, _ => exact hx_b1
          · match jv, hjv with
            | 0, _ => rw [show ((0 : Nat) : Int) = 0 by rfl, h0_flip, hb]; exact bool_not_eq_of_neq h0_ne
            | 1, _ => exact h1_same.trans (hu_eq ⟨1, by omega⟩ (by simp))
        · right; constructor <;> (apply funext; intro j; rcases j with ⟨jv, hjv⟩; simp only [Int.mul_zero, Int.zero_add])
          · match jv, hjv with
            | 0, _ => rw [show ((0 : Nat) : Int) = 0 by rfl]; exact bool_eq_of_neq_both hb h0_ne.symm
            | 1, _ => exact hx_b1.trans (hu_eq ⟨1, by omega⟩ (by simp))
          · match jv, hjv with
            | 0, _ => rw [show ((0 : Nat) : Int) = 0 by rfl, h0_flip]; exact bool_not_eq_of_neq hb
            | 1, _ => exact h1_same
      unfold PiB at hGeq
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2] at hGeq; exact hu_ne hGeq
      · rw [h1, h2] at hGeq; exact hu_ne hGeq.symm
  · -- Part 3: Zero eventually shift-periodic, nilpotent, or one-sided factors:
    intro A w hw B k hB hk Φ hmin G hinter
    have hiter : ∀ (n : Nat) (x : Int → Bool), PiB B Φ (evol x (n * k)) = iterFn n G (PiB B Φ x) := by
      intro n; induction n with
      | zero => intro x; simp [iterFn, evol]
      | succ n ih =>
        intro x; unfold iterFn; rw [← ih x, ← hinter]
        congr 1; apply funext; intro y
        rw [Rule30FiniteRoots.evol_add, show n * k + k = (n + 1) * k by rw [Nat.add_mul, Nat.one_mul]]
    refine ⟨?_, ?_, ?_⟩
    · -- No eventually shift-periodic `iterFn (m + p) G (PiB B Φ x) 0 = iterFn m G (PiB B Φ x) d`:
      intro m p d hp hper
      -- Pick `r := k * p ≥ 1`. Either `d * B > -r` (contradict via `hleft_wit`) or `d * B < r` (contradict via `hright_wit`)!
      have hkp : 1 ≤ p * k := Nat.mul_le_mul hp hk
      -- Use `evol_finite_surjective` to lift `x` and `x'` across `m * k` steps on a large finite window covering
      -- both `[0, w-1]` at time `(m+p)*k` and `[B*d, B*d + w - 1]` at time `m*k`!
      by_cases hd : -((p * k : Nat) : Int) < d * (B : Int)
      · obtain ⟨x, hxne⟩ := hleft_wit hw B (p * k) Φ hmin
        let x' := flipSite (-((p * k : Nat) : Int)) x
        let A0 : Int := min (-((p * k : Nat) : Int)) ((B : Int) * d)
        let B0 : Int := max ((w : Int) + ((p * k : Nat) : Int)) ((B : Int) * d + (w : Int))
        let len : Nat := (B0 - A0 + 1).toNat
        obtain ⟨z, hz⟩ := evol_finite_surjective (m * k) A0 len x
        obtain ⟨z', hz'⟩ := evol_finite_surjective (m * k) A0 len x'
        have hz_eq : ∀ y : Int, A0 ≤ y → y ≤ B0 → evol z (m * k) y = x y := by
          intro y hy1 hy2
          have h := hz (y - A0).toNat (by dsimp only [len]; omega)
          rw [show A0 + ((y - A0).toNat : Int) = y by omega] at h; exact h
        have hz'_eq : ∀ y : Int, A0 ≤ y → y ≤ B0 → evol z' (m * k) y = x' y := by
          intro y hy1 hy2
          have h := hz' (y - A0).toNat (by dsimp only [len]; omega)
          rw [show A0 + ((y - A0).toNat : Int) = y by omega] at h; exact h
        -- At time `m * k`, `PiB B Φ (evol z (m*k)) d = PiB B Φ (evol z' (m*k)) d`:
        have hmid_eq : PiB B Φ (evol z (m * k)) d = PiB B Φ (evol z' (m * k)) d := by
          unfold PiB; congr 1; apply funext; intro j
          rw [hz_eq _ (by dsimp only [A0]; omega) (by dsimp only [B0]; omega),
              hz'_eq _ (by dsimp only [A0]; omega) (by dsimp only [B0]; omega)]
          dsimp only [x']; unfold flipSite
          have hmul : d * (B : Int) = (B : Int) * d := Int.mul_comm d (B : Int)
          rw [beq_false_of_ne (by omega)]; rfl
        -- At time `(m + p) * k`, `PiB B Φ (evol z ((m+p)*k)) 0 = PiB B Φ (evol x (p*k)) 0` (and for `z', x'`):
        have htop_z : PiB B Φ (evol z ((m + p) * k)) 0 = PiB B Φ (evol x (p * k)) 0 := by
          unfold PiB; congr 1; apply funext; intro j
          rw [show (m + p) * k = m * k + p * k by rw [Nat.add_mul], ← Rule30FiniteRoots.evol_add]
          apply evol_cone; intro y hy1 hy2
          exact hz_eq y (by dsimp only [A0]; omega) (by dsimp only [B0]; omega)
        have htop_z' : PiB B Φ (evol z' ((m + p) * k)) 0 = PiB B Φ (evol x' (p * k)) 0 := by
          unfold PiB; congr 1; apply funext; intro j
          rw [show (m + p) * k = m * k + p * k by rw [Nat.add_mul], ← Rule30FiniteRoots.evol_add]
          apply evol_cone; intro y hy1 hy2
          exact hz'_eq y (by dsimp only [A0]; omega) (by dsimp only [B0]; omega)
        have h1 := hper z; have h2 := hper z'
        rw [← hiter (m + p) z, ← hiter m z] at h1
        rw [← hiter (m + p) z', ← hiter m z'] at h2
        rw [htop_z] at h1; rw [htop_z'] at h2
        exact hxne (h1.trans (hmid_eq.trans h2.symm))
      · -- `d * B ≤ -p*k < p*k`, contradict via `hright_wit`!
        obtain ⟨x, hxne⟩ := hright_wit hw B (p * k) Φ hmin
        let q : Int := (w - 1 : Int) + ((p * k : Nat) : Int)
        let x' := flipSite q x
        let A0 : Int := min (-((p * k : Nat) : Int)) ((B : Int) * d)
        let B0 : Int := max (q + (w : Int)) ((B : Int) * d + (w : Int))
        let len : Nat := (B0 - A0 + 1).toNat
        obtain ⟨z, hz⟩ := evol_finite_surjective (m * k) A0 len x
        obtain ⟨z', hz'⟩ := evol_finite_surjective (m * k) A0 len x'
        have hz_eq : ∀ y : Int, A0 ≤ y → y ≤ B0 → evol z (m * k) y = x y := by
          intro y hy1 hy2
          have h := hz (y - A0).toNat (by dsimp only [len]; omega)
          rw [show A0 + ((y - A0).toNat : Int) = y by omega] at h; exact h
        have hz'_eq : ∀ y : Int, A0 ≤ y → y ≤ B0 → evol z' (m * k) y = x' y := by
          intro y hy1 hy2
          have h := hz' (y - A0).toNat (by dsimp only [len]; omega)
          rw [show A0 + ((y - A0).toNat : Int) = y by omega] at h; exact h
        have hmid_eq : PiB B Φ (evol z (m * k)) d = PiB B Φ (evol z' (m * k)) d := by
          unfold PiB; congr 1; apply funext; intro j
          rw [hz_eq _ (by dsimp only [A0]; omega) (by dsimp only [B0]; omega),
              hz'_eq _ (by dsimp only [A0]; omega) (by dsimp only [B0]; omega)]
          dsimp only [x', q]; unfold flipSite
          have hmul : d * (B : Int) = (B : Int) * d := Int.mul_comm d (B : Int)
          rw [beq_false_of_ne (by omega)]; rfl
        have htop_z : PiB B Φ (evol z ((m + p) * k)) 0 = PiB B Φ (evol x (p * k)) 0 := by
          unfold PiB; congr 1; apply funext; intro j
          rw [show (m + p) * k = m * k + p * k by rw [Nat.add_mul], ← Rule30FiniteRoots.evol_add]
          apply evol_cone; intro y hy1 hy2
          exact hz_eq y (by dsimp only [A0]; omega) (by dsimp only [B0, q]; omega)
        have htop_z' : PiB B Φ (evol z' ((m + p) * k)) 0 = PiB B Φ (evol x' (p * k)) 0 := by
          unfold PiB; congr 1; apply funext; intro j
          rw [show (m + p) * k = m * k + p * k by rw [Nat.add_mul], ← Rule30FiniteRoots.evol_add]
          apply evol_cone; intro y hy1 hy2
          exact hz'_eq y (by dsimp only [A0]; omega) (by dsimp only [B0, q]; omega)
        have h1 := hper z; have h2 := hper z'
        rw [← hiter (m + p) z, ← hiter m z] at h1
        rw [← hiter (m + p) z', ← hiter m z'] at h2
        rw [htop_z] at h1; rw [htop_z'] at h2
        exact hxne (h1.trans (hmid_eq.trans h2.symm))
    · -- No nilpotent `iterFn m G (PiB B Φ x) 0 = c`:
      intro m c hm hnilp
      obtain ⟨x, hxne⟩ := hleft_wit hw B (m * k) Φ hmin
      have h1 := hnilp x; have h2 := hnilp (flipSite (-((m * k : Nat) : Int)) x)
      rw [← hiter m x] at h1; rw [← hiter m _] at h2
      exact hxne (h1.trans h2.symm)
    · -- No one-sided local `G`:
      intro uB vB hwin
      have h := hPart1 hw B k hB hk Φ hmin G uB vB hwin hinter
      have h1 : uB < 0 := by
        by_cases hge : 0 ≤ uB
        · have : 0 ≤ uB * (B : Int) := Int.mul_nonneg hge (by omega); omega
        · omega
      have h2 : 0 < vB := by
        by_cases hle : vB ≤ 0
        · have : vB * (B : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega); omega
        · omega
      exact ⟨h1, h2⟩
  · -- Part 4: Sub-block decimation `w = 1, B ≥ 2` impossible even for non-local `G`:
    intro A B k hB hk Φ hmin G hinter
    -- Of `k - 1` and `k`, at least one is not a multiple of `B`!
    have hnot_both : ¬ ((B : Int) ∣ ((k : Int) - 1) ∧ (B : Int) ∣ (k : Int)) := by
      rintro ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
      have : (B : Int) * (q2 - q1) = 1 := by rw [Int.mul_sub]; omega
      have hge2 : 2 ≤ (B : Int) := by omega
      by_cases hq : q2 - q1 ≤ 0
      · have : (B : Int) * (q2 - q1) ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq; omega
      · have : 2 * 1 ≤ (B : Int) * (q2 - q1) := Int.mul_le_mul hge2 (by omega) (by omega) (by omega); omega
    -- Record Fact 3: `(evol (singlePulse 0) t) (-t) = true` and `(evol (singlePulse 0) t) (-t + 1) = true` for `t ≥ 1`:
    have hzero_iter : ∀ s z, evol zeroCfg s z = false := by
      intro s; induction s with
      | zero => intro _; rfl
      | succ s ih => intro z; simp only [iter_succ, rule]; rw [ih, ih, ih]; rfl
    have hfact3 : ∀ t : Nat, ∀ p : Int,
        (∀ i : Int, i < p - (t : Int) → evol (singlePulse p) t i = false) ∧
        evol (singlePulse p) t (p - (t : Int)) = true ∧
        (1 ≤ t → evol (singlePulse p) t (p - (t : Int) + 1) = true) := by
      intro t p; induction t with
      | zero =>
        refine ⟨fun i hi => by unfold evol singlePulse; exact beq_false_of_ne (by omega),
                by unfold evol singlePulse; simp, fun h => by omega⟩
      | succ t ih =>
        obtain ⟨ih_lt, ih_l, ih_l1⟩ := ih
        refine ⟨?_, ?_, ?_⟩
        · intro i hi; simp only [iter_succ, rule]
          rw [ih_lt (i - 1) (by omega), ih_lt i (by omega), ih_lt (i + 1) (by omega)]; rfl
        · simp only [iter_succ, rule]
          rw [ih_lt _ (by omega), ih_lt _ (by omega),
              show p - ((t + 1 : Nat) : Int) + 1 = p - (t : Int) by omega, ih_l]; rfl
        · intro _; simp only [iter_succ, rule]
          rw [ih_lt _ (by omega), show p - ((t + 1 : Nat) : Int) + 1 = p - (t : Int) by omega, ih_l]; rfl
    -- Pick `p ∈ {k - 1, k}` not divisible by `B`:
    have hex_p : ∃ p : Int, ¬ ((B : Int) ∣ p) ∧ evol (singlePulse p) k 0 = true := by
      by_cases hd : (B : Int) ∣ (k : Int)
      · refine ⟨(k : Int) - 1, fun h => hnot_both ⟨h, hd⟩, ?_⟩
        have h := (hfact3 k ((k : Int) - 1)).2.2 hk
        rw [show (k : Int) - 1 - (k : Int) + 1 = 0 by omega] at h; exact h
      · refine ⟨(k : Int), hd, ?_⟩
        have h := (hfact3 k (k : Int)).2.1
        rw [show (k : Int) - (k : Int) = 0 by omega] at h; exact h
    obtain ⟨p, hndvd, htrue⟩ := hex_p
    have hPi_eq : PiB B Φ (singlePulse p) = PiB B Φ zeroCfg := by
      apply funext; intro I; unfold PiB; congr 1; apply funext; intro j
      rcases j with ⟨jv, hjv⟩; have hj0 : jv = 0 := by omega
      subst hj0; simp only [Int.ofNat_zero, Int.add_zero]
      unfold singlePulse zeroCfg
      exact beq_false_of_ne (fun heq => hndvd ⟨I, heq.symm⟩)
    have hGeq : PiB B Φ (evol (singlePulse p) k) 0 = PiB B Φ (evol zeroCfg k) 0 := by
      rw [hinter, hinter, hPi_eq]
    obtain ⟨u1, u2, _, hu_ne⟩ := hmin.1
    have hΦ_ne : Φ (fun _ => true) ≠ Φ (fun _ => false) := by
      intro heq; apply hu_ne
      have h1 : u1 = fun _ => u1 ⟨0, by omega⟩ := by apply funext; intro j; congr 1; apply Fin.ext; dsimp only; omega
      have h2 : u2 = fun _ => u2 ⟨0, by omega⟩ := by apply funext; intro j; congr 1; apply Fin.ext; dsimp only; omega
      rw [h1, h2]
      cases u1 ⟨0, by omega⟩ <;> cases u2 ⟨0, by omega⟩ <;> first | rfl | exact heq | exact heq.symm
    unfold PiB at hGeq
    have hlhs : (fun j : Fin 1 => evol (singlePulse p) k ((B : Int) * 0 + (j.val : Int))) = fun _ => true := by
      apply funext; intro j; have : j.val = 0 := by omega
      rw [this]; simpa using htrue
    have hrhs : (fun j : Fin 1 => evol zeroCfg k ((B : Int) * 0 + (j.val : Int))) = fun _ => false := by
      apply funext; intro j; exact hzero_iter k _
    rw [hlhs, hrhs] at hGeq
    exact hΦ_ne hGeq


/-- A factor map `G` of `evol · k` through the block code `PiB B Φ` (`Φ` of minimal span `w`) that reads the window `[uB, vB]` must reach at least `k` cells to each side: `uB * B ≤ -k` and `k ≤ vB * B`. -/
theorem factor_window_bounds :
    ∀ {A : Type} {w : Nat} (hw : 1 ≤ w) (B k : Nat), 1 ≤ B → 1 ≤ k →
        ∀ (Φ : (Fin w → Bool) → A), MinimalSpan hw Φ →
        ∀ (G : (Int → A) → (Int → A)) (uB vB : Int),
        HasWindow G uB vB →
        (∀ x : Int → Bool, PiB B Φ (evol x k) = G (PiB B Φ x)) →
        uB * (B : Int) ≤ -(k : Int) ∧ (k : Int) ≤ vB * (B : Int) :=
  factor_window_parts.1

/-- For a block code on pairs (`w = 2`, `B = 1`) that does not see its left cell for some value of the right one, the left end of the window of a factor map of `evol · k` is at most `-k - 1`. -/
theorem factor_window_bounds_pair :
    ∀ {A : Type} (k : Nat), 1 ≤ k →
        ∀ (Φ : (Fin 2 → Bool) → A), MinimalSpan (by omega) Φ →
        ∀ (c1 : Bool), Φ (fun j => if j.val == 0 then false else c1) =
                       Φ (fun j => if j.val == 0 then true else c1) →
        ∀ (G : (Int → A) → (Int → A)) (u v : Int),
        HasWindow G u v →
        (∀ x : Int → Bool, PiB 1 Φ (evol x k) = G (PiB 1 Φ x)) →
        u ≤ -(k : Int) - 1 :=
  factor_window_parts.2.1

/-- A factor map of `evol · k` through `PiB B Φ` is not eventually a shift-periodic map: no
iterates `G^(m+p)` and `G^m` (`p ≥ 1`) agree up to a shift at every row. In particular `G` is neither
the identity nor a shift, nor periodic, nor nilpotent. -/
theorem factor_not_eventually_shift_periodic :
    ∀ {A : Type} {w : Nat} (hw : 1 ≤ w) (B k : Nat), 1 ≤ B → 1 ≤ k →
      ∀ (Φ : (Fin w → Bool) → A), MinimalSpan hw Φ →
      ∀ (G : (Int → A) → (Int → A)),
      (∀ x : Int → Bool, PiB B Φ (evol x k) = G (PiB B Φ x)) →
      ∀ (m p : Nat) (d : Int), 1 ≤ p →
        ¬ (∀ x : Int → Bool, iterFn (m + p) G (PiB B Φ x) 0 = iterFn m G (PiB B Φ x) d) :=
  by
  intro A w hw B k hB hk Φ hmin G hG
  exact (factor_window_parts.2.2.1 hw B k hB hk Φ hmin G hG).1

/-- No iterate `G^m` (`m ≥ 1`) of a factor map of `evol · k` through `PiB B Φ` reads the same value
at the origin for every row. -/
theorem factor_not_eventually_constant :
    ∀ {A : Type} {w : Nat} (hw : 1 ≤ w) (B k : Nat), 1 ≤ B → 1 ≤ k →
      ∀ (Φ : (Fin w → Bool) → A), MinimalSpan hw Φ →
      ∀ (G : (Int → A) → (Int → A)),
      (∀ x : Int → Bool, PiB B Φ (evol x k) = G (PiB B Φ x)) →
      ∀ (m : Nat) (c : A), 1 ≤ m →
        ¬ (∀ x : Int → Bool, iterFn m G (PiB B Φ x) 0 = c) :=
  by
  intro A w hw B k hB hk Φ hmin G hG
  exact (factor_window_parts.2.2.1 hw B k hB hk Φ hmin G hG).2.1

/-- Every window `[uB, vB]` of a factor map of `evol · k` through `PiB B Φ` has `uB < 0 < vB`: the
factor is two-sided. -/
theorem factor_window_two_sided :
    ∀ {A : Type} {w : Nat} (hw : 1 ≤ w) (B k : Nat), 1 ≤ B → 1 ≤ k →
      ∀ (Φ : (Fin w → Bool) → A), MinimalSpan hw Φ →
      ∀ (G : (Int → A) → (Int → A)),
      (∀ x : Int → Bool, PiB B Φ (evol x k) = G (PiB B Φ x)) →
      ∀ uB vB : Int, HasWindow G uB vB → uB < 0 ∧ 0 < vB :=
  by
  intro A w hw B k hB hk Φ hmin G hG
  exact (factor_window_parts.2.2.1 hw B k hB hk Φ hmin G hG).2.2

/-- Reading one cell out of every `B ≥ 2` cannot give a factor of `evol · k` for any `k ≥ 1`, whatever the map `G`, local or not. -/
theorem no_single_cell_decimation_factor :
    ∀ {A : Type} (B k : Nat), 2 ≤ B → 1 ≤ k →
        ∀ (Φ : (Fin 1 → Bool) → A), MinimalSpan (by omega) Φ →
        ∀ (G : (Int → A) → (Int → A)),
        ¬ (∀ x : Int → Bool, PiB B Φ (evol x k) = G (PiB B Φ x)) :=
  factor_window_parts.2.2.2

/-! ## No affine factors -/

/-- Minimal self-contained abelian group structure (zero Mathlib). -/
structure AbGroup (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

namespace AbGroup

theorem add_zero {M : Type} (G : AbGroup M) (a : M) : G.add a G.zero = a := by
  rw [G.add_comm, G.zero_add]

theorem neg_add {M : Type} (G : AbGroup M) (a : M) : G.add (G.neg a) a = G.zero := by
  rw [G.add_comm, G.add_neg]

theorem neg_zero {M : Type} (G : AbGroup M) : G.neg G.zero = G.zero := by
  have h := G.add_neg G.zero; rw [G.zero_add] at h; exact h

theorem sub_ne_zero {M : Type} (G : AbGroup M) {a b : M} (hne : a ≠ b) :
    G.add a (G.neg b) ≠ G.zero := by
  intro h0; apply hne
  calc a = G.add a G.zero := (G.add_zero a).symm
    _ = G.add a (G.add (G.neg b) b) := by rw [G.neg_add]
    _ = G.add (G.add a (G.neg b)) b := (G.add_assoc a (G.neg b) b).symm
    _ = G.add G.zero b := by rw [h0]
    _ = b := G.zero_add b

end AbGroup

/-- Endomorphism of an `AbGroup M`. -/
structure AbEnd {M : Type} (G : AbGroup M) where
  fn : M → M
  map_add : ∀ a b, fn (G.add a b) = G.add (fn a) (fn b)
  map_zero : fn G.zero = G.zero
  map_neg : ∀ a, fn (G.neg a) = G.neg (fn a)

/-- `n`-variable alternating Möbius sum `Δ_{n}[f] = ∑_{z ∈ {0,1}^n} (-1)^{|z|} f(z)` in `AbGroup M`. -/
def mobiusSum {M : Type} (G : AbGroup M) : (n : Nat) → ((Fin n → Bool) → M) → M
  | 0, f => f (fun i => absurd i.isLt (Nat.not_lt_zero i.val))
  | n + 1, f =>
    G.add (mobiusSum G n (fun z' => f (Fin.cases false z')))
          (G.neg (mobiusSum G n (fun z' => f (Fin.cases true z'))))

theorem mobiusSum_zero_const {M : Type} (G : AbGroup M) (n : Nat) (hn : 1 ≤ n) (c : M) :
    mobiusSum G n (fun _ => c) = G.zero := by
  cases n with
  | zero => omega
  | succ n => unfold mobiusSum; exact G.add_neg _

theorem mobiusSum_add {M : Type} (G : AbGroup M) (n : Nat) (f g : (Fin n → Bool) → M) :
    mobiusSum G n (fun z => G.add (f z) (g z)) = G.add (mobiusSum G n f) (mobiusSum G n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold mobiusSum
    rw [ih, ih]
    have hneg_add : ∀ a b : M, G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
      intro a b
      have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
        rw [G.add_assoc, ← G.add_assoc b (G.neg a), G.add_comm b (G.neg a), G.add_assoc (G.neg a),
            G.add_neg, G.add_zero, G.add_neg]
      calc G.neg (G.add a b)
          = G.add (G.neg (G.add a b)) G.zero := (G.add_zero _).symm
        _ = G.add (G.neg (G.add a b)) (G.add (G.add a b) (G.add (G.neg a) (G.neg b))) := by rw [h1]
        _ = G.add (G.add (G.neg (G.add a b)) (G.add a b)) (G.add (G.neg a) (G.neg b)) := (G.add_assoc _ _ _).symm
        _ = G.add G.zero (G.add (G.neg a) (G.neg b)) := by rw [G.neg_add]
        _ = G.add (G.neg a) (G.neg b) := G.zero_add _
    have hswap : ∀ a b c d : M, G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
      intro a b c d
      rw [G.add_assoc, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d, ← G.add_assoc]
    rw [hneg_add, hswap]

theorem mobiusSum_map_end {M : Type} (G : AbGroup M) (α : AbEnd G) (n : Nat) (f : (Fin n → Bool) → M) :
    α.fn (mobiusSum G n f) = mobiusSum G n (fun z => α.fn (f z)) := by
  induction n with
  | zero => rfl
  | succ n ih => unfold mobiusSum; rw [α.map_add, α.map_neg, ih, ih]

theorem mobiusSum_indep {M : Type} (G : AbGroup M) (n : Nat) (f : (Fin n → Bool) → M)
    (ℓ : Fin n) (hindep : ∀ z : Fin n → Bool, f (fun i => if i == ℓ then !(z i) else z i) = f z) :
    mobiusSum G n f = G.zero := by
  induction n with
  | zero => exact absurd ℓ.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    unfold mobiusSum
    rcases ℓ with ⟨lv, hlv⟩
    cases lv with
    | zero =>
      have heq : (fun z' : Fin n → Bool => f (Fin.cases true z')) =
                 (fun z' : Fin n → Bool => f (Fin.cases false z')) := by
        apply funext; intro z'
        have h := hindep (Fin.cases false z')
        have harg : (fun i : Fin (n + 1) => if i == ⟨0, hlv⟩ then !(Fin.cases false z' i) else Fin.cases false z' i) =
                    Fin.cases true z' := by
          apply funext; intro i; rcases i with ⟨iv, hiv⟩
          cases iv with
          | zero => rfl
          | succ iv' =>
            have hne : (⟨iv' + 1, hiv⟩ == (⟨0, hlv⟩ : Fin (n + 1))) = false := beq_false_of_ne (by intro h; injection h; omega)
            rw [hne]; rfl
        rw [harg] at h; exact h
      rw [heq]; exact G.add_neg _
    | succ lv' =>
      have h0 : mobiusSum G n (fun z' => f (Fin.cases false z')) = G.zero := by
        apply ih _ ⟨lv', by omega⟩
        intro z'; have h := hindep (Fin.cases false z')
        have harg : (fun i : Fin (n + 1) => if i == ⟨lv' + 1, hlv⟩ then !(Fin.cases false z' i) else Fin.cases false z' i) =
                    Fin.cases false (fun j => if j == ⟨lv', by omega⟩ then !(z' j) else z' j) := by
          apply funext; intro i; rcases i with ⟨iv, hiv⟩
          cases iv with
          | zero =>
            have hne : (⟨0, hiv⟩ == (⟨lv' + 1, hlv⟩ : Fin (n + 1))) = false := beq_false_of_ne (by intro h; injection h; omega)
            rw [hne]; rfl
          | succ iv' =>
            by_cases he : iv' = lv'
            · subst he
              have heq1 : (⟨iv' + 1, hiv⟩ == (⟨iv' + 1, hlv⟩ : Fin (n + 1))) = true := beq_iff_eq.mpr rfl
              have heq2 : (⟨iv', by omega⟩ == (⟨iv', by omega⟩ : Fin n)) = true := beq_iff_eq.mpr rfl
              change (if (⟨iv' + 1, hiv⟩ == (⟨iv' + 1, hlv⟩ : Fin (n + 1))) then !(z' ⟨iv', by omega⟩) else z' ⟨iv', by omega⟩) =
                     (if (⟨iv', by omega⟩ == (⟨iv', by omega⟩ : Fin n)) then !(z' ⟨iv', by omega⟩) else z' ⟨iv', by omega⟩)
              rw [heq1, heq2]
            · have hne1 : (⟨iv' + 1, hiv⟩ == (⟨lv' + 1, hlv⟩ : Fin (n + 1))) = false := beq_false_of_ne (by intro h; injection h; omega)
              have hne2 : (⟨iv', by omega⟩ == (⟨lv', by omega⟩ : Fin n)) = false := beq_false_of_ne (by intro h; injection h; omega)
              change (if (⟨iv' + 1, hiv⟩ == (⟨lv' + 1, hlv⟩ : Fin (n + 1))) then !(z' ⟨iv', by omega⟩) else z' ⟨iv', by omega⟩) =
                     (if (⟨iv', by omega⟩ == (⟨lv', by omega⟩ : Fin n)) then !(z' ⟨iv', by omega⟩) else z' ⟨iv', by omega⟩)
              rw [hne1, hne2]
        rw [harg] at h; exact h
      have h1 : mobiusSum G n (fun z' => f (Fin.cases true z')) = G.zero := by
        apply ih _ ⟨lv', by omega⟩
        intro z'; have h := hindep (Fin.cases true z')
        have harg : (fun i : Fin (n + 1) => if i == ⟨lv' + 1, hlv⟩ then !(Fin.cases true z' i) else Fin.cases true z' i) =
                    Fin.cases true (fun j => if j == ⟨lv', by omega⟩ then !(z' j) else z' j) := by
          apply funext; intro i; rcases i with ⟨iv, hiv⟩
          cases iv with
          | zero =>
            have hne : (⟨0, hiv⟩ == (⟨lv' + 1, hlv⟩ : Fin (n + 1))) = false := beq_false_of_ne (by intro h; injection h; omega)
            rw [hne]; rfl
          | succ iv' =>
            by_cases he : iv' = lv'
            · subst he
              have heq1 : (⟨iv' + 1, hiv⟩ == (⟨iv' + 1, hlv⟩ : Fin (n + 1))) = true := beq_iff_eq.mpr rfl
              have heq2 : (⟨iv', by omega⟩ == (⟨iv', by omega⟩ : Fin n)) = true := beq_iff_eq.mpr rfl
              change (if (⟨iv' + 1, hiv⟩ == (⟨iv' + 1, hlv⟩ : Fin (n + 1))) then !(z' ⟨iv', by omega⟩) else z' ⟨iv', by omega⟩) =
                     (if (⟨iv', by omega⟩ == (⟨iv', by omega⟩ : Fin n)) then !(z' ⟨iv', by omega⟩) else z' ⟨iv', by omega⟩)
              rw [heq1, heq2]
            · have hne1 : (⟨iv' + 1, hiv⟩ == (⟨lv' + 1, hlv⟩ : Fin (n + 1))) = false := beq_false_of_ne (by intro h; injection h; omega)
              have hne2 : (⟨iv', by omega⟩ == (⟨lv', by omega⟩ : Fin n)) = false := beq_false_of_ne (by intro h; injection h; omega)
              change (if (⟨iv' + 1, hiv⟩ == (⟨lv' + 1, hlv⟩ : Fin (n + 1))) then !(z' ⟨iv', by omega⟩) else z' ⟨iv', by omega⟩) =
                     (if (⟨iv', by omega⟩ == (⟨lv', by omega⟩ : Fin n)) then !(z' ⟨iv', by omega⟩) else z' ⟨iv', by omega⟩)
              rw [hne1, hne2]
        rw [harg] at h; exact h
      rw [h0, h1, G.neg_zero, G.zero_add]

/-- The `t + 1` perturbation sites `P_t(0) = q`, `P_t(r + 1) = q - 1 - 2*r`. -/
def PtSite (q : Int) (ℓ : Nat) : Int :=
  match ℓ with
  | 0 => q
  | r + 1 => q - 1 - 2 * (r : Int)

/-- Closed-form perturbed configuration `x(z) = xhat ⊕ ⨁_{ℓ=0}^{t} z_ℓ e_{P_t(ℓ)}`. -/
def pertCfg (xhat : Int → Bool) (q : Int) (t : Nat) (z : Fin (t + 1) → Bool) (x : Int) : Bool :=
  if x == q then xor (xhat x) (z ⟨0, by omega⟩)
  else if h : x < q ∧ (q - 1 - x) % 2 = 0 ∧ ((q - 1 - x) / 2).toNat < t then
    xor (xhat x) (z ⟨((q - 1 - x) / 2).toNat + 1, by omega⟩)
  else xhat x

theorem pertCfg_eval (xhat : Int → Bool) (q : Int) (t : Nat) (z : Fin (t + 1) → Bool) :
    (∀ ℓ : Fin (t + 1), pertCfg xhat q t z (PtSite q ℓ.val) = xor (xhat (PtSite q ℓ.val)) (z ℓ)) ∧
    (∀ x : Int, (∀ ℓ : Fin (t + 1), x ≠ PtSite q ℓ.val) → pertCfg xhat q t z x = xhat x) := by
  constructor
  · intro ℓ; rcases ℓ with ⟨lv, hlv⟩
    cases lv with
    | zero => unfold pertCfg PtSite; simp
    | succ r =>
      unfold pertCfg PtSite
      have hne : (q - 1 - 2 * (r : Int) == q) = false := beq_false_of_ne (by omega)
      have hcond : q - 1 - 2 * (r : Int) < q ∧ (q - 1 - (q - 1 - 2 * (r : Int))) % 2 = 0 ∧
          ((q - 1 - (q - 1 - 2 * (r : Int))) / 2).toNat < t := by omega
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · have hidx : (⟨((q - 1 - (q - 1 - 2 * (r : Int))) / 2).toNat + 1, by omega⟩ : Fin (t + 1)) = ⟨r + 1, hlv⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hidx]
      · exfalso; rename_i hneg; exact hneg hcond
  · intro x hx
    unfold pertCfg
    have hne0 : (x == q) = false := beq_false_of_ne (hx ⟨0, by omega⟩)
    have hnot : ¬ (x < q ∧ (q - 1 - x) % 2 = 0 ∧ ((q - 1 - x) / 2).toNat < t) := by
      rintro ⟨h1, h2, h3⟩
      let r := ((q - 1 - x) / 2).toNat
      have hxeq : x = PtSite q (r + 1) := by unfold PtSite; dsimp only [r]; omega
      exact hx ⟨r + 1, by omega⟩ hxeq
    rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exfalso; rename_i hpos; exact hnot hpos
    · rfl

/-- Helper: `mobiusSum` of a difference `f(0, z') - f(1, z')` equals `mobiusSum (n+1) f`. -/
theorem mobiusSum_succ_eq_sub {M : Type} (G : AbGroup M) (n : Nat) (f : (Fin (n + 1) → Bool) → M) :
    mobiusSum G (n + 1) f =
      mobiusSum G n (fun z' => G.add (f (Fin.cases false z')) (G.neg (f (Fin.cases true z')))) := by
  have hneg : ∀ m (g : (Fin m → Bool) → M), mobiusSum G m (fun z => G.neg (g z)) = G.neg (mobiusSum G m g) := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro g; unfold mobiusSum; rw [ih, ih]
      have hneg_add : ∀ a b : M, G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := by
        intro a b
        have h1 : G.add (G.add a b) (G.add (G.neg a) (G.neg b)) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc b (G.neg a), G.add_comm b (G.neg a), G.add_assoc (G.neg a),
              G.add_neg, G.add_zero, G.add_neg]
        calc G.neg (G.add a b)
            = G.add (G.neg (G.add a b)) G.zero := (G.add_zero _).symm
          _ = G.add (G.neg (G.add a b)) (G.add (G.add a b) (G.add (G.neg a) (G.neg b))) := by rw [h1]
          _ = G.add (G.add (G.neg (G.add a b)) (G.add a b)) (G.add (G.neg a) (G.neg b)) := (G.add_assoc _ _ _).symm
          _ = G.add G.zero (G.add (G.neg a) (G.neg b)) := by rw [G.neg_add]
          _ = G.add (G.neg a) (G.neg b) := G.zero_add _
      exact (hneg_add _ _).symm
  conv => lhs; unfold mobiusSum
  rw [mobiusSum_add, hneg n (fun z' => f (Fin.cases true z'))]

/-- Helper: if `g z' = 0` for every nonzero `z'`, then `mobiusSum G n g = g (fun _ => false)`. -/
theorem mobiusSum_zero_except_allFalse {M : Type} (G : AbGroup M) (n : Nat) (g : (Fin n → Bool) → M)
    (hzero : ∀ z : Fin n → Bool, (∃ i : Fin n, z i = true) → g z = G.zero) :
    mobiusSum G n g = g (fun _ => false) := by
  induction n with
  | zero =>
    unfold mobiusSum; congr 1; apply funext; intro i; exact absurd i.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    unfold mobiusSum
    have htrue_zero : mobiusSum G n (fun z' => g (Fin.cases true z')) = G.zero := by
      have hconst : (fun z' : Fin n → Bool => g (Fin.cases true z')) = fun _ => G.zero := by
        apply funext; intro z'; exact hzero (Fin.cases true z') ⟨⟨0, by omega⟩, rfl⟩
      rw [hconst]
      clear hconst hzero ih g
      induction n with
      | zero => rfl
      | succ n ihn => unfold mobiusSum; rw [ihn, G.neg_zero, G.zero_add]
    have hfalse : mobiusSum G n (fun z' => g (Fin.cases false z')) = g (Fin.cases false (fun _ => false)) := by
      apply ih
      intro z' ⟨i, hi⟩
      exact hzero (Fin.cases false z') ⟨⟨i.val + 1, by omega⟩, hi⟩
    rw [htrue_zero, G.neg_zero, G.add_zero, hfalse]
    congr 1; apply funext; intro i; rcases i with ⟨iv, hiv⟩
    cases iv <;> rfl

/-- The alternating sum over a cube of perturbations along a white diagonal collapses to one term,
in any abelian group `M`. -/
theorem mobius_diagonal_collapse {M : Type} (G : AbGroup M)
    (w t : Nat) (hw : 1 ≤ w) (Φ : (Fin w → Bool) → M)
    (_a : Fin (w - 1) → Bool) (xhat : Int → Bool)
    (hdiag : ∀ r : Nat, r < t → evol xhat r (((w - 1 : Int) + (t : Int)) - 1 - (r : Int)) = false) :
    let q : Int := (w - 1 : Int) + (t : Int)
    mobiusSum G (t + 1) (fun z => Φ (fun j => evol (pertCfg xhat q t z) t (j.val : Int))) =
      G.add (Φ (fun j => evol xhat t (j.val : Int)))
            (G.neg (Φ (fun j => evol (flipSite q xhat) t (j.val : Int)))) := by
  intro q
  rw [mobiusSum_succ_eq_sub]
  have hcollapse : mobiusSum G t (fun z' =>
      G.add (Φ (fun j => evol (pertCfg xhat q t (Fin.cases false z')) t (j.val : Int)))
            (G.neg (Φ (fun j => evol (pertCfg xhat q t (Fin.cases true z')) t (j.val : Int))))) =
      G.add (Φ (fun j => evol (pertCfg xhat q t (Fin.cases false (fun _ => false))) t (j.val : Int)))
            (G.neg (Φ (fun j => evol (pertCfg xhat q t (Fin.cases true (fun _ => false))) t (j.val : Int)))) := by
    apply mobiusSum_zero_except_allFalse
    intro z' ⟨i_wit, hi_wit⟩
    -- Find smallest `r0 < t` with `z' ⟨r0, _⟩ = true`:
    have hex_min : ∀ n : Nat, ∀ k, k < n → (hk : k < t) → z' ⟨k, hk⟩ = true →
        ∃ r0 : Fin t, z' r0 = true ∧ ∀ r : Fin t, r.val < r0.val → z' r = false := by
      intro n; induction n with
      | zero => intro _ hk; omega
      | succ n ih =>
        intro k hkn hkt hzk
        by_cases hex : ∃ r : Fin t, r.val < n ∧ z' r = true
        · obtain ⟨r, hrn, hzr⟩ := hex
          exact ih r.val hrn r.isLt hzr
        · refine ⟨⟨k, hkt⟩, hzk, fun r hr => ?_⟩
          cases hzr : z' r
          · rfl
          · exfalso; have hrn : r.val < n := by dsimp only at hr; omega
            exact hex ⟨r, hrn, hzr⟩
    obtain ⟨r0, hr0_true, hr0_min⟩ := hex_min t i_wit.val i_wit.isLt i_wit.isLt hi_wit
    let x0 := pertCfg xhat q t (Fin.cases false z')
    let x1 := pertCfg xhat q t (Fin.cases true z')
    have hx1_eq : x1 = flipSite q x0 := by
      apply funext; intro y
      dsimp only [x0, x1]; unfold flipSite
      by_cases hyq : y = q
      · subst hyq
        have h0 := (pertCfg_eval xhat q t (Fin.cases false z')).1 ⟨0, by omega⟩
        have h1 := (pertCfg_eval xhat q t (Fin.cases true z')).1 ⟨0, by omega⟩
        unfold PtSite at h0 h1
        rw [beq_self_eq_true]; simp only [↓reduceIte]; rw [h0, h1]
        change xor (xhat q) true = !(xor (xhat q) false)
        cases xhat q <;> rfl
      · rw [beq_false_of_ne hyq]; simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hmem : ∃ ℓ : Fin (t + 1), y = PtSite q ℓ.val
        · obtain ⟨ℓ, rfl⟩ := hmem
          have h0 := (pertCfg_eval xhat q t (Fin.cases false z')).1 ℓ
          have h1 := (pertCfg_eval xhat q t (Fin.cases true z')).1 ℓ
          rcases ℓ with ⟨lv, hlv⟩
          cases lv with
          | zero => exfalso; exact hyq rfl
          | succ r => rw [h0, h1]; rfl
        · have hno : ∀ ℓ : Fin (t + 1), y ≠ PtSite q ℓ.val := fun ℓ h => hmem ⟨ℓ, h⟩
          rw [(pertCfg_eval xhat q t _).2 y hno, (pertCfg_eval xhat q t _).2 y hno]
    -- Show `evol x0 r0.val (q - 1 - r0.val) = true` via `flip_right_edge`:
    have hcone_r0 : evol x0 r0.val (q - 1 - (r0.val : Int)) =
        evol (flipSite (PtSite q (r0.val + 1)) xhat) r0.val (q - 1 - (r0.val : Int)) := by
      apply evol_cone; intro y hy1 hy2
      by_cases hyr0 : y = PtSite q (r0.val + 1)
      · subst hyr0
        have h0 := (pertCfg_eval xhat q t (Fin.cases false z')).1 ⟨r0.val + 1, by omega⟩
        change pertCfg xhat q t (Fin.cases false z') (PtSite q (r0.val + 1)) = xor (xhat (PtSite q (r0.val + 1))) (z' r0) at h0
        rw [hr0_true] at h0
        dsimp only [x0]; rw [h0]; unfold flipSite; simp
      · unfold flipSite; rw [beq_false_of_ne hyr0]; simp only [Bool.false_eq_true, ↓reduceIte]
        -- Check `y` is not any flipped site in `[q - 1 - 2*r0, q - 1]`:
        by_cases hmem : ∃ ℓ : Fin (t + 1), y = PtSite q ℓ.val
        · obtain ⟨ℓ, rfl⟩ := hmem
          have h0 := (pertCfg_eval xhat q t (Fin.cases false z')).1 ℓ
          rcases ℓ with ⟨lv, hlv⟩
          cases lv with
          | zero => simp only [PtSite] at hy2; omega
          | succ r =>
            simp only [PtSite] at hy1 hy2 hyr0
            have hlt : r < r0.val := by omega
            have hf : z' ⟨r, by omega⟩ = false := hr0_min ⟨r, by omega⟩ hlt
            dsimp only [x0]; rw [h0]
            change xor (xhat (PtSite q (r + 1))) (z' ⟨r, by omega⟩) = xhat (PtSite q (r + 1))
            rw [hf, Bool.xor_false]
        · have hno : ∀ ℓ : Fin (t + 1), y ≠ PtSite q ℓ.val := fun ℓ h => hmem ⟨ℓ, h⟩
          exact (pertCfg_eval xhat q t _).2 y hno
    have hdiag_true : evol x0 r0.val (q - 1 - (r0.val : Int)) = true := by
      rw [hcone_r0]
      have hL1 := (flip_right_edge r0.val (PtSite q (r0.val + 1)) xhat).2
      have hsite : PtSite q (r0.val + 1) + (r0.val : Int) = q - 1 - (r0.val : Int) := by simp only [PtSite]; omega
      rw [hsite] at hL1
      rw [hL1, hdiag r0.val r0.isLt]; rfl
    -- By `flip_left_diagonal`, `evol x1 t` and `evol x0 t` agree on ALL `j < w`!
    have hrow_eq : (fun j : Fin w => evol x1 t (j.val : Int)) =
                   (fun j : Fin w => evol x0 t (j.val : Int)) := by
      apply funext; intro j
      rw [hx1_eq]
      have hL2 := flip_left_diagonal t q x0
      by_cases hlt : j.val < w - 1
      · exact hL2.1 (j.val : Int) (by dsimp only [q]; omega)
      · have hjeq : (j.val : Int) = q - (t : Int) := by dsimp only [q]; omega
        rw [hjeq]
        apply Classical.byContradiction; intro hne
        have hfalse := (hL2.2.mp hne) r0.val r0.isLt
        rw [hdiag_true] at hfalse; cases hfalse
    rw [hrow_eq]; exact G.add_neg _
  rw [hcollapse]
  have h0_eq : pertCfg xhat q t (Fin.cases false (fun _ => false)) = xhat := by
    apply funext; intro x
    by_cases hmem : ∃ ℓ : Fin (t + 1), x = PtSite q ℓ.val
    · obtain ⟨ℓ, rfl⟩ := hmem
      rw [(pertCfg_eval xhat q t _).1 ℓ]
      rcases ℓ with ⟨lv, hlv⟩
      cases lv with
      | zero => exact Bool.xor_false _
      | succ r => exact Bool.xor_false _
    · exact (pertCfg_eval xhat q t _).2 x (fun ℓ h => hmem ⟨ℓ, h⟩)
  have h1_eq : pertCfg xhat q t (Fin.cases true (fun _ => false)) = flipSite q xhat := by
    apply funext; intro x
    unfold flipSite
    by_cases hxq : x = q
    · subst hxq
      have h := (pertCfg_eval xhat q t (Fin.cases true (fun _ => false))).1 ⟨0, by omega⟩
      unfold PtSite at h
      rw [beq_self_eq_true]; simp only [↓reduceIte]; rw [h]
      change xor (xhat q) true = !(xhat q); cases xhat q <;> rfl
    · rw [beq_false_of_ne hxq]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hmem : ∃ ℓ : Fin (t + 1), x = PtSite q ℓ.val
      · obtain ⟨ℓ, rfl⟩ := hmem
        rw [(pertCfg_eval xhat q t _).1 ℓ]
        rcases ℓ with ⟨lv, hlv⟩
        cases lv with
        | zero => exfalso; exact hxq rfl
        | succ r => exact Bool.xor_false _
      · exact (pertCfg_eval xhat q t _).2 x (fun ℓ h => hmem ⟨ℓ, h⟩)
  rw [h0_eq, h1_eq]

/-- For every `w ≥ 1`, `t ≥ w / 2 + 1`, `q : Int`, and every interval `[L, L + w - 1]`,
at least one site `PtSite q ℓ` (`ℓ ∈ Fin (t + 1)`) lies outside `[L, L + w - 1]`. -/
theorem window_misses_point (w t : Nat) (ht : w / 2 + 1 ≤ t) (q L : Int) :
    ∃ ℓ : Fin (t + 1), PtSite q ℓ.val < L ∨ L + (w : Int) ≤ PtSite q ℓ.val := by
  by_cases hq : q < L ∨ L + (w : Int) ≤ q
  · exact ⟨⟨0, by omega⟩, hq⟩
  · refine ⟨⟨w / 2 + 1, by omega⟩, Or.inl ?_⟩
    simp only [PtSite]
    have hhalf : w ≤ 2 * (w / 2) + 1 := by omega
    omega

/-- Helper: general multi-window intersection bound (`D` intervals of length `w` cover at most `D * (w/2 + 1)`
sites of `P_t`, so if `D * (w / 2 + 1) ≤ t`, some `ℓ : Fin (t + 1)` lies outside ALL `D` intervals!). -/
theorem multi_window_misses_point (w t : Nat) (q : Int) (Ls : List Int)
    (hD : Ls.length * (w / 2 + 1) ≤ t) :
    ∃ ℓ : Fin (t + 1), ∀ L ∈ Ls, PtSite q ℓ.val < L ∨ L + (w : Int) ≤ PtSite q ℓ.val := by
  -- Count how many `ℓ < t + 1` hit a single interval `[L, L + w - 1]`: at most `w / 2 + 1`!
  let hits (L : Int) (n : Nat) : Nat :=
    (List.range n).countP (fun ℓ => decide (L ≤ PtSite q ℓ ∧ PtSite q ℓ < L + (w : Int)))
  have hsingle : ∀ (L : Int) (n : Nat), hits L n ≤ w / 2 + 1 := by
    intro L n
    -- Split `ℓ = 0` (at most 1 hit) and `ℓ = r + 1` (`q - 1 - 2r ∈ [L, L + w - 1]` has at most `(w + 1)/2` hits,
    -- and if `q ∈ [L, L + w - 1]` then `q - 1 - 2r ∈ [L, q - 1]` has length `≤ w - 1`, at most `w / 2` hits!).
    have hpos_count : ∀ (a : Int) (m k : Nat),
        (List.range k).countP (fun r : Nat => decide (a ≤ q - 1 - 2 * (r : Int) ∧ q - 1 - 2 * (r : Int) < a + (m : Int))) ≤ (m + 1) / 2 := by
      intro a m k
      by_cases hex : ∃ r < k, a ≤ q - 1 - 2 * (r : Int) ∧ q - 1 - 2 * (r : Int) < a + (m : Int)
      · have hmin : ∀ N, ∀ r0 < N, r0 < k → (a ≤ q - 1 - 2 * (r0 : Int) ∧ q - 1 - 2 * (r0 : Int) < a + (m : Int)) →
            ∃ r_min < k, (a ≤ q - 1 - 2 * (r_min : Int) ∧ q - 1 - 2 * (r_min : Int) < a + (m : Int)) ∧
              ∀ r < r_min, ¬ (a ≤ q - 1 - 2 * (r : Int) ∧ q - 1 - 2 * (r : Int) < a + (m : Int)) := by
          intro N; induction N with
          | zero => intro _ h; omega
          | succ N ih =>
            intro r0 hr0 hk0 hhit
            by_cases hex2 : ∃ r < N, r < k ∧ (a ≤ q - 1 - 2 * (r : Int) ∧ q - 1 - 2 * (r : Int) < a + (m : Int))
            · obtain ⟨r, hrN, hrk, hr_hit⟩ := hex2; exact ih r hrN hrk hr_hit
            · exact ⟨r0, hk0, hhit, fun r hr h => hex2 ⟨r, by omega, by omega, h⟩⟩
        obtain ⟨r0, hr0k, hhit0⟩ := hex
        obtain ⟨r_min, _, hmin_hit, hmin_lt⟩ := hmin k r0 hr0k hr0k hhit0
        have hbound : ∀ n', (List.range n').countP (fun r : Nat => decide (a ≤ q - 1 - 2 * (r : Int) ∧ q - 1 - 2 * (r : Int) < a + (m : Int))) ≤
            (List.range n').countP (fun r : Nat => decide (r_min ≤ r ∧ r < r_min + (m + 1) / 2)) := by
          intro n'; induction n' with
          | zero => simp
          | succ n' ihn =>
            rw [List.range_succ, List.countP_append, List.countP_append]
            have h1 : [n'].countP (fun r : Nat => decide (a ≤ q - 1 - 2 * (r : Int) ∧ q - 1 - 2 * (r : Int) < a + (m : Int))) ≤
                      [n'].countP (fun r : Nat => decide (r_min ≤ r ∧ r < r_min + (m + 1) / 2)) := by
              rw [List.countP_cons, List.countP_cons, List.countP_nil, List.countP_nil]
              by_cases hc : a ≤ q - 1 - 2 * (n' : Int) ∧ q - 1 - 2 * (n' : Int) < a + (m : Int)
              · have hge : r_min ≤ n' := by
                  by_cases h : r_min ≤ n'; exact h; exfalso; exact hmin_lt n' (by omega) hc
                have hdiff : 2 * (n' - r_min) < m := by omega
                have hlt : n' < r_min + (m + 1) / 2 := by omega
                rw [decide_eq_true hc, decide_eq_true ⟨hge, hlt⟩] <;> exact Nat.le_refl _
              · rw [decide_eq_false hc]; simp
            omega
        have hcnt_interval : ∀ n' s len, (List.range n').countP (fun r : Nat => decide (s ≤ r ∧ r < s + len)) ≤ len := by
          intro n' s len
          have haux : ∀ m', (List.range m').countP (fun r : Nat => decide (s ≤ r ∧ r < s + len)) ≤ min len (m' - s) := by
            intro m'; induction m' with
            | zero => simp
            | succ m' ihm =>
              rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
              by_cases hc : s ≤ m' ∧ m' < s + len
              · rw [decide_eq_true hc]; simp only [↓reduceIte]; omega
              · rw [decide_eq_false hc]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
          have := haux n'; omega
        exact Nat.le_trans (hbound k) (hcnt_interval k r_min ((m + 1) / 2))
      · have h0 : ∀ n', n' ≤ k → (List.range n').countP (fun r : Nat => decide (a ≤ q - 1 - 2 * (r : Int) ∧ q - 1 - 2 * (r : Int) < a + (m : Int))) = 0 := by
          intro n' hn'; induction n' with
          | zero => rfl
          | succ n' ihn =>
            rw [List.range_succ, List.countP_append, ihn (by omega), List.countP_cons, List.countP_nil]
            have hno : ¬ (a ≤ q - 1 - 2 * (n' : Int) ∧ q - 1 - 2 * (n' : Int) < a + (m : Int)) := fun h => hex ⟨n', by omega, h⟩
            rw [decide_eq_false hno]; rfl
        rw [h0 k (Nat.le_refl k)]; omega
    cases n with
    | zero => simp [hits]
    | succ n' =>
      dsimp only [hits]
      have hsplit : List.range (n' + 1) = 0 :: (List.range n').map (· + 1) := by
        clear hpos_count; induction n' with
        | zero => rfl
        | succ m ih =>
          conv => lhs; rw [List.range_succ, ih]
          rw [List.range_succ, List.map_append]; rfl
      rw [hsplit, List.countP_cons, List.countP_map]
      by_cases hq : L ≤ q ∧ q < L + (w : Int)
      · have h0 : decide (L ≤ PtSite q 0 ∧ PtSite q 0 < L + (w : Int)) = true := by simp only [PtSite]; exact decide_eq_true hq
        rw [h0]
        have hle : (List.range n').countP ((fun ℓ : Nat => decide (L ≤ PtSite q ℓ ∧ PtSite q ℓ < L + (w : Int))) ∘ (· + 1)) ≤
            (List.range n').countP (fun r : Nat => decide (L ≤ q - 1 - 2 * (r : Int) ∧ q - 1 - 2 * (r : Int) < L + ((w - 1 : Nat) : Int))) := by
          have hsub : ∀ l : List Nat, l.countP ((fun ℓ : Nat => decide (L ≤ PtSite q ℓ ∧ PtSite q ℓ < L + (w : Int))) ∘ (· + 1)) ≤
              l.countP (fun r : Nat => decide (L ≤ q - 1 - 2 * (r : Int) ∧ q - 1 - 2 * (r : Int) < L + ((w - 1 : Nat) : Int))) := by
            intro l; induction l with
            | nil => simp
            | cons a tl iht =>
              rw [List.countP_cons, List.countP_cons]
              have ha1 : ((fun ℓ : Nat => decide (L ≤ PtSite q ℓ ∧ PtSite q ℓ < L + (w : Int))) ∘ (· + 1)) a =
                  decide (L ≤ q - 1 - 2 * (a : Int) ∧ q - 1 - 2 * (a : Int) < L + (w : Int)) := rfl
              rw [ha1]
              by_cases h1 : L ≤ q - 1 - 2 * (a : Int) ∧ q - 1 - 2 * (a : Int) < L + (w : Int)
              · have h2 : L ≤ q - 1 - 2 * (a : Int) ∧ q - 1 - 2 * (a : Int) < L + ((w - 1 : Nat) : Int) := by omega
                rw [decide_eq_true h1, decide_eq_true h2]; simp only [↓reduceIte]; omega
              · rw [decide_eq_false h1]; simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
          exact hsub _
        have hcnt := hpos_count L (w - 1) n'
        simp only [↓reduceIte]; omega
      · have h0 : decide (L ≤ PtSite q 0 ∧ PtSite q 0 < L + (w : Int)) = false := by simp only [PtSite]; exact decide_eq_false hq
        rw [h0]
        have heq : (List.range n').countP ((fun ℓ : Nat => decide (L ≤ PtSite q ℓ ∧ PtSite q ℓ < L + (w : Int))) ∘ (· + 1)) =
            (List.range n').countP (fun r : Nat => decide (L ≤ q - 1 - 2 * (r : Int) ∧ q - 1 - 2 * (r : Int) < L + (w : Int))) := rfl
        rw [heq]; have hcnt := hpos_count L w n'; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  -- Total hits across `Ls` is `≤ Ls.length * (w / 2 + 1) ≤ t < t + 1`, so some `ℓ < t + 1` hits NO interval!
  have hunion : ∀ Llist : List Int,
      (List.range (t + 1)).countP (fun ℓ => Llist.any (fun L => decide (L ≤ PtSite q ℓ ∧ PtSite q ℓ < L + (w : Int)))) ≤
      Llist.length * (w / 2 + 1) := by
    intro Llist; induction Llist with
    | nil => simp
    | cons L tl iht =>
      have hsub : ∀ l : List Nat,
          l.countP (fun ℓ => (L :: tl).any (fun L' => decide (L' ≤ PtSite q ℓ ∧ PtSite q ℓ < L' + (w : Int)))) ≤
          l.countP (fun ℓ => decide (L ≤ PtSite q ℓ ∧ PtSite q ℓ < L + (w : Int))) +
          l.countP (fun ℓ => tl.any (fun L' => decide (L' ≤ PtSite q ℓ ∧ PtSite q ℓ < L' + (w : Int)))) := by
        intro l; induction l with
        | nil => simp
        | cons a rest ihr =>
          rw [List.countP_cons, List.countP_cons, List.countP_cons]
          have hany : (L :: tl).any (fun L' => decide (L' ≤ PtSite q a ∧ PtSite q a < L' + (w : Int))) =
              (decide (L ≤ PtSite q a ∧ PtSite q a < L + (w : Int)) ||
               tl.any (fun L' => decide (L' ≤ PtSite q a ∧ PtSite q a < L' + (w : Int)))) := List.any_cons
          rw [hany]
          cases decide (L ≤ PtSite q a ∧ PtSite q a < L + (w : Int)) <;>
          cases tl.any (fun L' => decide (L' ≤ PtSite q a ∧ PtSite q a < L' + (w : Int))) <;>
          simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] <;> omega
      have h1 := hsub (List.range (t + 1))
      have h2 := hsingle L (t + 1)
      dsimp only [hits] at h2
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  have hunion_Ls := hunion Ls
  -- Since `countP p (range (t + 1)) < t + 1`, some `ℓ < t + 1` has `p ℓ = false`:
  have hex_false : ∀ (n : Nat) (p : Nat → Bool), (List.range n).countP p < n → ∃ ℓ < n, p ℓ = false := by
    intro n p; induction n with
    | zero => intro h; omega
    | succ n ih =>
      rw [List.range_succ, List.countP_append]; simp only [List.countP_cons, List.countP_nil]
      intro h
      cases hp : p n with
      | false => exact ⟨n, by omega, hp⟩
      | true =>
        simp only [hp, ↓reduceIte] at h
        obtain ⟨ℓ, hℓ, hf⟩ := ih (by omega)
        exact ⟨ℓ, by omega, hf⟩
  obtain ⟨ℓ, hℓ, hf⟩ := hex_false (t + 1) (fun ℓ => Ls.any (fun L => decide (L ≤ PtSite q ℓ ∧ PtSite q ℓ < L + (w : Int)))) (by omega)
  refine ⟨⟨ℓ, hℓ⟩, fun L hL => ?_⟩
  dsimp only
  by_cases hc : L ≤ PtSite q ℓ ∧ PtSite q ℓ < L + (w : Int)
  · exfalso
    have htrue : Ls.any (fun L' => decide (L' ≤ PtSite q ℓ ∧ PtSite q ℓ < L' + (w : Int))) = true :=
      List.any_eq_true.mpr ⟨L, hL, decide_eq_true hc⟩
    rw [htrue] at hf; cases hf
  · omega

/-- Finite sum of a list in `AbGroup M`. -/
def abListSum {M : Type} (G : AbGroup M) : List M → M
  | [] => G.zero
  | x :: xs => G.add x (abListSum G xs)

theorem mobiusSum_abListSum {M : Type} (G : AbGroup M) (n : Nat) {α : Type}
    (l : List α) (f : α → (Fin n → Bool) → M) :
    mobiusSum G n (fun z => abListSum G (l.map (fun a => f a z))) =
      abListSum G (l.map (fun a => mobiusSum G n (f a))) := by
  induction l with
  | nil =>
    simp only [List.map_nil, abListSum]
    clear f
    induction n with
    | zero => rfl
    | succ n ih => unfold mobiusSum; rw [ih, G.neg_zero, G.zero_add]
  | cons a tl ih =>
    simp only [List.map_cons, abListSum]
    rw [mobiusSum_add, ih]

/-- Local affine-endomorphism CA on `M`: `(L y) I = c + ∑_{(j, α) ∈ terms} α (y (I + j))`. -/
def applyAffineCA {M : Type} (G : AbGroup M) (c : M) (terms : List (Int × AbEnd G))
    (y : Int → M) (I : Int) : M :=
  G.add c (abListSum G (terms.map (fun p => p.2.fn (y (I + p.1)))))

theorem abListSum_zero {M : Type} (G : AbGroup M) (l : List M) (h : ∀ x ∈ l, x = G.zero) :
    abListSum G l = G.zero := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    unfold abListSum
    rw [h a (List.Mem.head _), G.zero_add]
    exact ih (fun x hx => h x (List.Mem.tail _ hx))

theorem abListSum_map_end {M : Type} (G : AbGroup M) (α : AbEnd G) (l : List M) :
    α.fn (abListSum G l) = abListSum G (l.map α.fn) := by
  induction l with
  | nil => exact α.map_zero
  | cons a tl ih => unfold abListSum; rw [α.map_add, ih]; rfl

theorem abListSum_append {M : Type} (G : AbGroup M) (l1 l2 : List M) :
    abListSum G (l1 ++ l2) = G.add (abListSum G l1) (abListSum G l2) := by
  induction l1 with
  | nil => simp [abListSum, G.zero_add]
  | cons a tl ih => simp only [List.cons_append, abListSum]; rw [ih, G.add_assoc]

/-- Any `m`-th iterate of a local affine-endomorphism CA is again a local affine-endomorphism CA! -/
theorem iter_applyAffineCA {M : Type} (G : AbGroup M) (c : M) (terms : List (Int × AbEnd G)) (m : Nat) :
    ∃ (c_m : M) (terms_m : List (Int × AbEnd G)),
      ∀ y I, iterFn m (applyAffineCA G c terms) y I = applyAffineCA G c_m terms_m y I := by
  induction m with
  | zero =>
    let idEnd : AbEnd G := ⟨fun x => x, fun _ _ => rfl, rfl, fun _ => rfl⟩
    refine ⟨G.zero, [(0, idEnd)], fun y I => ?_⟩
    unfold iterFn applyAffineCA
    simp only [List.map_cons, List.map_nil, abListSum, idEnd, Int.add_zero, G.zero_add, G.add_zero]
  | succ m ih =>
    obtain ⟨cm, tm, htm⟩ := ih
    -- `(L (L^m y)) I = c + ∑_{(j, α) ∈ terms} α(cm + ∑_{(j', β) ∈ tm} β(y(I + j + j')))`
    -- `= (c + ∑ α(cm)) + ∑_{(j, α)} ∑_{(j', β)} (α ∘ β)(y(I + (j + j')))`!
    let c' := G.add c (abListSum G (terms.map (fun p => p.2.fn cm)))
    let compEnd (α β : AbEnd G) : AbEnd G :=
      ⟨fun x => α.fn (β.fn x), fun a b => by rw [β.map_add, α.map_add],
       by rw [β.map_zero, α.map_zero], fun a => by rw [β.map_neg, α.map_neg]⟩
    let t' : List (Int × AbEnd G) :=
      terms.flatMap (fun p => tm.map (fun q => (p.1 + q.1, compEnd p.2 q.2)))
    refine ⟨c', t', fun y I => ?_⟩
    unfold iterFn
    have hfun : iterFn m (applyAffineCA G c terms) y = applyAffineCA G cm tm y := funext (htm y)
    rw [hfun]
    unfold applyAffineCA
    -- Prove `abListSum (terms.map (fun p => p.2.fn (cm + abListSum (tm.map ...)))) = abListSum (terms.map (fun p => p.2.fn cm)) + abListSum (t'.map ...)`:
    have hsplit : ∀ ts : List (Int × AbEnd G),
        abListSum G (ts.map (fun p => p.2.fn (G.add cm (abListSum G (tm.map (fun q => q.2.fn (y (I + p.1 + q.1)))))))) =
        G.add (abListSum G (ts.map (fun p => p.2.fn cm)))
              (abListSum G ((ts.flatMap (fun p => tm.map (fun q => (p.1 + q.1, compEnd p.2 q.2)))).map (fun r => r.2.fn (y (I + r.1))))) := by
      intro ts; induction ts with
      | nil => simp [abListSum, G.zero_add]
      | cons hd tl iht =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, abListSum]
        rw [hd.2.map_add, abListSum_map_end, iht, abListSum_append]
        have hmap_eq : (tm.map (fun q => q.2.fn (y (I + hd.1 + q.1)))).map hd.2.fn =
            (tm.map (fun q => (hd.1 + q.1, compEnd hd.2 q.2))).map (fun r => r.2.fn (y (I + r.1))) := by
          rw [List.map_map, List.map_map]; congr 1; apply funext; intro q
          dsimp only [Function.comp, compEnd]; rw [Int.add_assoc]
        rw [hmap_eq]
        -- Reassociate `(a + b) + (c + d) = (a + c) + (b + d)`:
        rw [G.add_assoc, ← G.add_assoc (abListSum G _), G.add_comm (abListSum G _),
            G.add_assoc (abListSum G (tl.map _)), ← G.add_assoc]
    dsimp only [c', t']
    rw [hsplit terms, ← G.add_assoc]

private theorem affine_factor_parts :
    (∀ {M : Type} (G : AbGroup M) {w : Nat} (hw : 1 ≤ w) (B k : Nat), 1 ≤ B → 1 ≤ k →
      ∀ (Φ : (Fin w → Bool) → M), MinimalSpan hw Φ →
      ∀ (c : M) (terms : List (Int × AbEnd G)),
      ¬ (∀ x : Int → Bool, PiB B Φ (evol x k) = applyAffineCA G c terms (PiB B Φ x))) ∧
    (∀ {M : Type} (G : AbGroup M) {w : Nat} (hw : 1 ≤ w) (B k m D : Nat), 1 ≤ B → 1 ≤ k → 1 ≤ m →
      D * (w / 2 + 1) ≤ k * m →
      ∀ (Φ : (Fin w → Bool) → M), MinimalSpan hw Φ →
      ∀ (G_ca : (Int → M) → (Int → M))
        (parts : List (List Int × ((Int → M) → M))),
      (∀ p ∈ parts, p.1.length ≤ D ∧
        ∀ y1 y2 : Int → M, (∀ I ∈ p.1, y1 I = y2 I) → p.2 y1 = p.2 y2) →
      (∀ y : Int → M, iterFn m G_ca y 0 = abListSum G (parts.map (fun p => p.2 y))) →
      ¬ (∀ x : Int → Bool, PiB B Φ (evol x k) = G_ca (PiB B Φ x))) := by
  -- Helper: from `MinimalSpan hw Φ`, build `xhat` at `t` with `mobiusSum (t+1) (PiB B Φ (F^t (pertCfg ...)) 0) ≠ 0`:
  have hLHS_ne : ∀ {M : Type} (G : AbGroup M) {w : Nat} (hw : 1 ≤ w) (B t : Nat)
      (Φ : (Fin w → Bool) → M) (hmin : MinimalSpan hw Φ),
      ∃ xhat : Int → Bool,
        mobiusSum G (t + 1) (fun z => PiB B Φ (evol (pertCfg xhat ((w - 1 : Int) + (t : Int)) t z) t) 0) ≠ G.zero := by
    intro M G w hw B t Φ hmin
    obtain ⟨v1, v2, hv_eq, hv_ne⟩ := hmin.2
    let a : Fin (w - 1) → Bool := fun j => v1 ⟨j.val, by omega⟩
    obtain ⟨xhat, hdiag, hrow⟩ := right_diagonal_steering w t hw a
    let q : Int := (w - 1 : Int) + (t : Int)
    refine ⟨xhat, ?_⟩
    have hM1 := mobius_diagonal_collapse G w t hw Φ a xhat hdiag
    have hPi_eq : (fun z => PiB B Φ (evol (pertCfg xhat q t z) t) 0) =
                  (fun z => Φ (fun j => evol (pertCfg xhat q t z) t (j.val : Int))) := by
      apply funext; intro z; unfold PiB; congr 1; apply funext; intro j; simp
    rw [hPi_eq, hM1]
    apply AbGroup.sub_ne_zero G
    -- Show the two inputs to `Φ` are `{v1, v2}`, hence `Φ ... ≠ Φ ...`!
    have hL2 := flip_left_diagonal t q xhat
    have hlast_ne : evol (flipSite q xhat) t (w - 1 : Int) ≠ evol xhat t (w - 1 : Int) := by
      have h := hL2.2.mpr hdiag; rw [show q - (t : Int) = (w - 1 : Int) by dsimp only [q]; omega] at h; exact h
    have hvlast_ne : v1 ⟨w - 1, by omega⟩ ≠ v2 ⟨w - 1, by omega⟩ := by
      intro heq; apply hv_ne; congr 1; apply funext; intro j
      by_cases hj : j.val = w - 1
      · have : j = ⟨w - 1, by omega⟩ := Fin.ext hj; rw [this]; exact heq
      · exact hv_eq j hj
    have hlt_eq : ∀ (j : Fin w), j.val ≠ w - 1 →
        evol xhat t (j.val : Int) = v1 j ∧ evol (flipSite q xhat) t (j.val : Int) = v1 j := by
      intro j hj
      have h1 := hrow j.val (by omega)
      have h2 := hL2.1 (j.val : Int) (by dsimp only [q]; omega)
      exact ⟨h1, h2.trans h1⟩
    by_cases hb : evol xhat t (w - 1 : Int) = v1 ⟨w - 1, by omega⟩
    · have h1 : (fun j : Fin w => evol xhat t (j.val : Int)) = v1 := by
        apply funext; intro j
        by_cases hj : j.val = w - 1
        · have : j = ⟨w - 1, by omega⟩ := Fin.ext hj; rw [this, show ((w - 1 : Nat) : Int) = (w - 1 : Int) by omega]; exact hb
        · exact (hlt_eq j hj).1
      have h2 : (fun j : Fin w => evol (flipSite q xhat) t (j.val : Int)) = v2 := by
        apply funext; intro j
        by_cases hj : j.val = w - 1
        · have : j = ⟨w - 1, by omega⟩ := Fin.ext hj; rw [this, show ((w - 1 : Nat) : Int) = (w - 1 : Int) by omega]
          exact bool_eq_of_neq_both (hb ▸ hlast_ne) hvlast_ne.symm
        · exact (hlt_eq j hj).2.trans (hv_eq j hj)
      rw [h1, h2]; exact hv_ne
    · have h1 : (fun j : Fin w => evol xhat t (j.val : Int)) = v2 := by
        apply funext; intro j
        by_cases hj : j.val = w - 1
        · have : j = ⟨w - 1, by omega⟩ := Fin.ext hj; rw [this, show ((w - 1 : Nat) : Int) = (w - 1 : Int) by omega]
          exact bool_eq_of_neq_both hb hvlast_ne.symm
        · exact (hlt_eq j hj).1.trans (hv_eq j hj)
      have h2 : (fun j : Fin w => evol (flipSite q xhat) t (j.val : Int)) = v1 := by
        apply funext; intro j
        by_cases hj : j.val = w - 1
        · have : j = ⟨w - 1, by omega⟩ := Fin.ext hj; rw [this, show ((w - 1 : Nat) : Int) = (w - 1 : Int) by omega]
          exact bool_eq_of_neq_both hlast_ne (fun h => hb h.symm)
        · exact (hlt_eq j hj).2
      rw [h1, h2]; exact hv_ne.symm
  constructor
  · -- No local affine-endomorphism factor:
    intro M G w hw B k _hB hk Φ hmin c terms hinter
    let m : Nat := w / 2 + 1
    let t : Nat := m * k
    have ht : w / 2 + 1 ≤ t := by
      have h1 : (w / 2 + 1) * 1 ≤ (w / 2 + 1) * k := Nat.mul_le_mul_left _ hk
      dsimp only [t, m]; omega
    obtain ⟨cm, tm, htm⟩ := iter_applyAffineCA G c terms m
    have hiter : ∀ (n : Nat) (x : Int → Bool), PiB B Φ (evol x (n * k)) = iterFn n (applyAffineCA G c terms) (PiB B Φ x) := by
      intro n; induction n with
      | zero => intro x; simp [iterFn, evol]
      | succ n ih =>
        intro x; unfold iterFn; rw [← ih x, ← hinter]
        congr 1; apply funext; intro y
        rw [Rule30FiniteRoots.evol_add, show n * k + k = (n + 1) * k by rw [Nat.add_mul, Nat.one_mul]]
    obtain ⟨xhat, hne⟩ := hLHS_ne G hw B t Φ hmin
    let q : Int := (w - 1 : Int) + (t : Int)
    have hRHS_eq : mobiusSum G (t + 1) (fun z => PiB B Φ (evol (pertCfg xhat q t z) t) 0) = G.zero := by
      have hrew : (fun z => PiB B Φ (evol (pertCfg xhat q t z) t) 0) =
                  (fun z => applyAffineCA G cm tm (PiB B Φ (pertCfg xhat q t z)) 0) := by
        apply funext; intro z; rw [hiter m, htm]
      rw [hrew]; unfold applyAffineCA
      rw [mobiusSum_add, mobiusSum_zero_const G (t + 1) (by omega) cm, G.zero_add, mobiusSum_abListSum]
      apply abListSum_zero
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨⟨j, α⟩, _, rfl⟩ := hx
      rw [← mobiusSum_map_end]
      have hzero_term : mobiusSum G (t + 1) (fun z => PiB B Φ (pertCfg xhat q t z) (0 + j)) = G.zero := by
        obtain ⟨ℓ, hmiss⟩ := window_misses_point w t ht q ((B : Int) * (0 + j))
        apply mobiusSum_indep G (t + 1) _ ℓ
        intro z; unfold PiB; congr 1; apply funext; intro idx
        let y : Int := (B : Int) * (0 + j) + (idx.val : Int)
        have hy_ne : y ≠ PtSite q ℓ.val := by dsimp only [y]; omega
        by_cases hmem : ∃ ℓ' : Fin (t + 1), y = PtSite q ℓ'.val
        · obtain ⟨ℓ', hy_eq⟩ := hmem
          have hℓ_ne : ℓ' ≠ ℓ := fun h => hy_ne (hy_eq.trans (congrArg (fun u : Fin (t + 1) => PtSite q u.val) h))
          change pertCfg xhat q t _ y = pertCfg xhat q t _ y
          rw [hy_eq, (pertCfg_eval xhat q t _).1 ℓ', (pertCfg_eval xhat q t _).1 ℓ']
          have hne_b : (ℓ' == ℓ) = false := beq_false_of_ne hℓ_ne
          simp [hne_b]
        · have hno : ∀ ℓ' : Fin (t + 1), y ≠ PtSite q ℓ'.val := fun ℓ' h => hmem ⟨ℓ', h⟩
          change pertCfg xhat q t _ y = pertCfg xhat q t _ y
          rw [(pertCfg_eval xhat q t _).2 y hno, (pertCfg_eval xhat q t _).2 y hno]
      rw [hzero_term, α.map_zero]
    exact hne hRHS_eq
  · -- Part 2: sublinear interaction-order obstruction:
    intro M G w hw B k m D _hB _hk _hm hD Φ hmin G_ca parts hparts hdecomp hinter
    let t : Nat := m * k
    have hiter : ∀ (n : Nat) (x : Int → Bool), PiB B Φ (evol x (n * k)) = iterFn n G_ca (PiB B Φ x) := by
      intro n; induction n with
      | zero => intro x; simp [iterFn, evol]
      | succ n ih =>
        intro x; unfold iterFn; rw [← ih x, ← hinter]
        congr 1; apply funext; intro y
        rw [Rule30FiniteRoots.evol_add, show n * k + k = (n + 1) * k by rw [Nat.add_mul, Nat.one_mul]]
    obtain ⟨xhat, hne⟩ := hLHS_ne G hw B t Φ hmin
    let q : Int := (w - 1 : Int) + (t : Int)
    have hRHS_eq : mobiusSum G (t + 1) (fun z => PiB B Φ (evol (pertCfg xhat q t z) t) 0) = G.zero := by
      have hrew : (fun z => PiB B Φ (evol (pertCfg xhat q t z) t) 0) =
                  (fun z => abListSum G (parts.map (fun p => p.2 (PiB B Φ (pertCfg xhat q t z))))) := by
        apply funext; intro z; rw [hiter m, hdecomp]
      rw [hrew, mobiusSum_abListSum]
      apply abListSum_zero
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨⟨Is, fn⟩, hmem_p, rfl⟩ := hx
      obtain ⟨hIs_len, hfn_dep⟩ := hparts (Is, fn) hmem_p
      have hLs_len : (Is.map (fun I => (B : Int) * I)).length * (w / 2 + 1) ≤ t := by
        rw [List.length_map]
        have h1 : Is.length * (w / 2 + 1) ≤ D * (w / 2 + 1) := Nat.mul_le_mul_right _ hIs_len
        have h2 : k * m = t := Nat.mul_comm k m
        omega
      obtain ⟨ℓ, hmiss⟩ := multi_window_misses_point w t q (Is.map (fun I => (B : Int) * I)) hLs_len
      apply mobiusSum_indep G (t + 1) _ ℓ
      intro z; apply hfn_dep
      intro I hI
      have hmissI := hmiss ((B : Int) * I) (List.mem_map.mpr ⟨I, hI, rfl⟩)
      unfold PiB; congr 1; apply funext; intro idx
      let y : Int := (B : Int) * I + (idx.val : Int)
      have hy_ne : y ≠ PtSite q ℓ.val := by dsimp only [y]; omega
      by_cases hmem : ∃ ℓ' : Fin (t + 1), y = PtSite q ℓ'.val
      · obtain ⟨ℓ', hy_eq⟩ := hmem
        have hℓ_ne : ℓ' ≠ ℓ := fun h => hy_ne (hy_eq.trans (congrArg (fun u : Fin (t + 1) => PtSite q u.val) h))
        change pertCfg xhat q t _ y = pertCfg xhat q t _ y
        rw [hy_eq, (pertCfg_eval xhat q t _).1 ℓ', (pertCfg_eval xhat q t _).1 ℓ']
        have hne_b : (ℓ' == ℓ) = false := beq_false_of_ne hℓ_ne
        simp [hne_b]
      · have hno : ∀ ℓ' : Fin (t + 1), y ≠ PtSite q ℓ'.val := fun ℓ' h => hmem ⟨ℓ', h⟩
        change pertCfg xhat q t _ y = pertCfg xhat q t _ y
        rw [(pertCfg_eval xhat q t _).2 y hno, (pertCfg_eval xhat q t _).2 y hno]
    exact hne hRHS_eq



/-- No block code `PiB B Φ` with `Φ` of minimal span turns `evol · k` (`k ≥ 1`) into an affine cellular automaton over an abelian group: there is no constant `c` and list of shifted endomorphisms with `PiB B Φ (evol x k) = applyAffineCA G c terms (PiB B Φ x)`. -/
theorem no_affine_factor :
    ∀ {M : Type} (G : AbGroup M) {w : Nat} (hw : 1 ≤ w) (B k : Nat), 1 ≤ B → 1 ≤ k →
        ∀ (Φ : (Fin w → Bool) → M), MinimalSpan hw Φ →
        ∀ (c : M) (terms : List (Int × AbEnd G)),
        ¬ (∀ x : Int → Bool, PiB B Φ (evol x k) = applyAffineCA G c terms (PiB B Φ x)) :=
  affine_factor_parts.1

/-- More generally, a factor map `G_ca` of `evol · k` through `PiB B Φ` cannot have an iterate `G_ca^m` that is a sum of parts each reading at most `D` cells, when `D * (w / 2 + 1) ≤ k * m`. -/
theorem no_short_sum_factor :
    ∀ {M : Type} (G : AbGroup M) {w : Nat} (hw : 1 ≤ w) (B k m D : Nat), 1 ≤ B → 1 ≤ k → 1 ≤ m →
        D * (w / 2 + 1) ≤ k * m →
        ∀ (Φ : (Fin w → Bool) → M), MinimalSpan hw Φ →
        ∀ (G_ca : (Int → M) → (Int → M))
          (parts : List (List Int × ((Int → M) → M))),
        (∀ p ∈ parts, p.1.length ≤ D ∧
          ∀ y1 y2 : Int → M, (∀ I ∈ p.1, y1 I = y2 I) → p.2 y1 = p.2 y2) →
        (∀ y : Int → M, iterFn m G_ca y 0 = abListSum G (parts.map (fun p => p.2 y))) →
        ¬ (∀ x : Int → Bool, PiB B Φ (evol x k) = G_ca (PiB B Φ x)) :=
  affine_factor_parts.2
end Ruliology.CellularAutomata.Rule30AffineFactors
