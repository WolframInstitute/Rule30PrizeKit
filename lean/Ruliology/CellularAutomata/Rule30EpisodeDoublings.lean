module

public import Ruliology.CellularAutomata.Rule30MarkedPeriods
public import Ruliology.CellularAutomata.Rule30NineStepQuadruple
public import Ruliology.CellularAutomata.Rule30FiniteBlackRuns

/-!
# Rule 30: three doublings for each color change

Go back in time from a solid black row, beside a fixed column. Each row then has a spatial period, and one
step back keeps the period or doubles it. This module bounds the number of doublings by the number of color
changes of the column.

* `reset_keeps`: a row with a reset, a black run of length one or four between white cells, passes its
  period to the row before.
* `GapThree.gap_three`: if two doublings are three rows apart at the start, the next one does not follow
  after six or seven rows. Two searches in the 28-state graph of `Rule30NineStepQuadruple`.
* `GapThree.account`: going back from row `c` costs at most three doublings for each color change of the
  column, and six more, whatever the lengths of its runs.

The frame is that of `Rule30MarkedPeriods` (Dusty Galindo), where a slab is priced by covers of changes. The
inputs are one doubling in three steps (`Rule30InverseDoublingPause`) and two in nine
(`Rule30NineStepQuadruple`). Resets are those of `Rule30PreimageResetLanguage` (Mateo Molina), which has
more lengths. Used by `Rule30ColumnPeriods`.

Contributed by Mateus Felipe da Silveira Vieira with Claude (Anthropic) as Rule 30 Prize submission R30-20261227-f17e26.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EpisodeDoublings

/-! ### Packed windows

These lemmas are private in `Rule30NineStepQuadruple`. -/

section
open Rule30Realization (evol)
open Rule30Jen (rule)
open Rule30NineStepQuadruple (packBits evolBits)

private theorem packBits_lt (x : Int → Bool) (i : Int) (L : Nat) :
    packBits x i L < 2 ^ L := by
  induction L with
  | zero => unfold packBits; decide
  | succ L ih =>
    unfold packBits
    rw [Nat.pow_succ]
    cases x (i + (L : Int)) <;> simp <;> omega

private theorem testBit_packBits_ge (x : Int → Bool) (i : Int) (L j : Nat) (hj : L ≤ j) :
    (packBits x i L).testBit j = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (packBits_lt x i L) (Nat.pow_le_pow_right (by decide) hj)

private theorem testBit_packBits (x : Int → Bool) (i : Int) (L j : Nat) (hj : j < L) :
    (packBits x i L).testBit j = x (i + (j : Int)) := by
  induction L with
  | zero => omega
  | succ L ih =>
    unfold packBits
    have hlt := packBits_lt x i L
    by_cases hjL : j = L
    · subst j
      cases hx : x (i + (L : Int))
      · simp [testBit_packBits_ge x i L L (Nat.le_refl L)]
      · simp only [↓reduceIte]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow,
            Nat.add_div_right _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hlt]
        rfl
    · have hjlt : j < L := by omega
      cases hx : x (i + (L : Int))
      · simp [ih hjlt]
      · simp only [↓reduceIte]
        have hpow_L : 2 ^ L = 2 ^ (L - j) * 2 ^ j := by
          rw [← Nat.pow_add, show L - j + j = L by omega]
        have hdiv : (packBits x i L + 2 ^ L) / 2 ^ j =
            packBits x i L / 2 ^ j + 2 ^ (L - j) := by
          rw [hpow_L, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
        have heven : 2 ^ (L - j) % 2 = 0 := by
          obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (show L - j ≠ 0 by omega)
          rw [hq, Nat.pow_succ]; omega
        have hmod : (packBits x i L / 2 ^ j + 2 ^ (L - j)) % 2 =
            (packBits x i L / 2 ^ j) % 2 := by omega
        have htb : (packBits x i L + 2 ^ L).testBit j = (packBits x i L).testBit j := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
        rw [htb, ih hjlt]

private theorem packBits_evol_one (x : Int → Bool) (i : Int) (L : Nat) :
    (evolBits (packBits x i (L + 2))) &&& (2 ^ L - 1) = packBits (evol x 1) (i + 1) L := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow]
  by_cases hj : j < L
  · rw [decide_eq_true hj, Bool.true_and, testBit_packBits (evol x 1) (i + 1) L j hj]
    unfold evolBits
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    rw [testBit_packBits x i (L + 2) j (by omega),
        testBit_packBits x i (L + 2) (1 + j) (by omega),
        testBit_packBits x i (L + 2) (2 + j) (by omega)]
    change xor (x (i + (j : Int))) (x (i + ((1 + j : Nat) : Int)) || x (i + ((2 + j : Nat) : Int))) =
           rule (x (i + 1 + (j : Int) - 1)) (x (i + 1 + (j : Int))) (x (i + 1 + (j : Int) + 1))
    rw [show i + 1 + (j : Int) - 1 = i + (j : Int) by omega,
        show i + 1 + (j : Int) = i + ((1 + j : Nat) : Int) by omega,
        show i + ((1 + j : Nat) : Int) + 1 = i + ((2 + j : Nat) : Int) by omega]
    rfl
  · rw [decide_eq_false hj, Bool.false_and, testBit_packBits_ge (evol x 1) (i + 1) L j (by omega)]

end

open Rule30MarkedPeriods (visits trace)
open Rule30Realization (evol)
open Rule30InverseSpatialPeriod (Period period_predecessor)
open Rule30InverseDoublingPause (IsolatedBlack marker_preserves_period)
open Rule30VacuumGapPeriodLocks
open Rule30FiniteBlackRuns (black_shield nine_black black_stays)
open Rule30Jen (rule)
open Rule30PeriodicPreimageDepth (modulo_read whites_forever)
open Rule30MarkedPeriods.Rule30WhiteEpisode (white_bound)
open Rule30ZeroBoundaryBarriers (evol_shift_all)

theorem visits_step (f : Nat → Bool) (n : Nat) :
    visits f (n+1) = visits f n + if f n then 1 else 0 := by
  simp [visits, List.range_succ, List.countP_append]

theorem visits_mono (f : Nat → Bool) {a b : Nat} (le : a ≤ b) :
    visits f a ≤ visits f b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [← Nat.add_assoc, visits_step]
    omega

theorem visits_clear (f : Nat → Bool) {a b : Nat}
    (le : visits f b ≤ visits f a) : ∀ i, a ≤ i → i < b → f i = false := by
  intro i lo hi
  have low := visits_mono f lo
  have high := visits_mono f (show i+1 ≤ b by omega)
  rw [visits_step] at high
  cases bit : f i with
  | false => rfl
  | true => simp [bit] at high; omega

theorem visits_suffix (f g : Nat → Bool) (a h : Nat)
    (same : ∀ s, s < h → f (a+s) = g s) : visits g h ≤ visits f (a+h) := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih =>
    have small := ih (fun s hs => same s (by omega))
    rw [← Nat.add_assoc, visits_step, visits_step, same h (by omega)]
    omega

/-- Every change of `f` before `h` carries a mark. -/
def Covers (f g : Nat → Bool) (h : Nat) : Prop :=
  ∀ u, u+1 < h → g u = false → f u = f (u+1)

theorem reaches {x : Int → Bool} {h s : Nat}
    (black : evol x h = fun _ => true) (hs : s ≤ h) :
    evol (evol x s) (h-s) = fun _ => true := by
  rw [evol_add, show s+(h-s)=h by omega, black]

theorem has_black {x : Int → Bool} {h : Nat}
    (black : evol x h = fun _ => true) : ∃ i, x i = true := by
  apply Classical.byContradiction
  intro no
  have eq : x = fun _ => false :=
    funext fun i => Bool.eq_false_iff.mpr (fun hi => no ⟨i,hi⟩)
  have last := congrFun black 0
  rw [eq, Rule30PeriodicPreimageDepth.whites_forever] at last
  contradiction

theorem has_white {x : Int → Bool} {h : Nat} (pos : 0 < h)
    (black : evol x h = fun _ => true) : ∃ i, x i = false := by
  apply Classical.byContradiction
  intro no
  have eq : x = fun _ => true :=
    funext fun i => by cases e : x i with
    | true => rfl
    | false => exact (no ⟨i,e⟩).elim
  have last := congrFun black 0
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [eq, show a.succ = 1+a by omega, ← evol_add] at last
  change evol (fun _ => false) a 0 = true at last
  rw [Rule30PeriodicPreimageDepth.whites_forever] at last
  contradiction

theorem quiet {f g : Nat → Bool} {h a n : Nat} (cover : Covers f g h)
    (fit : a+n ≤ h) (clear : ∀ u, u < n → g (a+u) = false) :
    ∀ u, u < n → f (a+u) = f a := by
  intro u hu
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [← Nat.add_assoc, ← cover (a+u) (by omega) (clear u (by omega))]
    exact ih (by omega)

theorem constant_bound {x : Int → Bool} {p L h : Nat} {b : Bool}
    (pos : 0 < p) (per : Period x p) (fit : L ≤ h) (black : evol x h = fun _ => true)
    (still : ∀ u, u < L → evol x u 0 = b) : L ≤ 10*p+29 := by
  cases b with
  | false =>
    have lim := white_bound x p L h pos per fit (fun j => congrFun black j) still
    omega
  | true =>
    by_cases short : L ≤ 9
    · omega
    let z := fun i => evol x 9 (i+1)
    have id (s : Nat) (j : Int) : evol z s j = evol x (9+s) (j+1) := by
      rw [← evol_add]
      exact (evol_shift_all (x':=evol x 9) (x:=z) (d:=1) (fun _ => rfl) s j).symm
    have perp : Period z p := by
      intro j
      unfold z
      rw [show j + (p:Int) + 1 = j + 1 + (p:Int) by omega]
      exact evol_shift_all per 9 (j+1)
    have final (j : Int) : evol z (h-9) j = true := by
      rw [id, show 9+(h-9)=h by omega, black]
    have off (s : Nat) (hs : s < L-9) : evol z s 0 = false := by
      rw [id, Nat.add_comm 9 s]
      exact (nine_black x s 0 (fun i hi => still _ (by omega))).1
    have lim := white_bound z p (L-9) (h-9) pos perp (by omega) final off
    omega

open Rule30InverseSpatialPeriod (Nonconstant)

theorem mixed_row {x : Int → Bool} {h s : Nat} (black : evol x h = fun _ => true)
    (hs : s < h) : Nonconstant (evol x s) := by
  obtain ⟨i, hi⟩ := has_black (reaches black (Nat.le_of_lt hs))
  obtain ⟨j, hj⟩ := has_white (by omega : 0 < h - s) (reaches black (Nat.le_of_lt hs))
  exact ⟨i, j, by rw [hi, hj]; decide⟩

/-- No row before the all-black row has period four: the last one has period three. -/
theorem not_four {x : Int → Bool} {h s : Nat} (black : evol x h = fun _ => true)
    (base : Period (evol x (h-1)) 3) (hs : s < h) : ¬ Period (evol x s) 4 := by
  intro four
  have last : Period (evol x (h-1)) 4 := by
    have := evol_shift_all four (h-1-s)
    rwa [evol_add, show s + (h-1-s) = h-1 by omega] at this
  have one : ∀ j, evol x (h-1) (j+1) = evol x (h-1) j := fun j => by
    have a := last j
    have b := base (j+1)
    rw [show j+1+((3:Nat):Int) = j+((4:Nat):Int) by omega] at b
    exact b.symm.trans a
  have up : ∀ (n : Nat) j, evol x (h-1) (j+(n:Int)) = evol x (h-1) j := fun n => by
    induction n with
    | zero => intro j; simp
    | succ n ih => intro j; rw [show j+((n+1:Nat):Int) = j+(n:Int)+1 by omega, one, ih]
  obtain ⟨i, j, hij⟩ := mixed_row black (s := h-1) (by omega)
  rcases Int.le_total i j with le | le
  · have := up (j-i).toNat i
    rw [show i+((j-i).toNat:Int) = j by omega] at this
    exact hij this.symm
  · have := up (i-j).toNat j
    rw [show j+((i-j).toNat:Int) = i by omega] at this
    exact hij this

/-- The last rows: at most one doubling in two steps. -/
theorem last_rows {x : Int → Bool} {h : Nat} (black : evol x h = fun _ => true)
    (base : Period (evol x (h-1)) 3) :
    ∀ d, d < h → Period (evol x (h-1-d)) (3 * 2 ^ ((d+1)/2)) := by
  intro d
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro hd
    match d with
    | 0 => exact base
    | 1 =>
      have white := has_white (by omega : 0 < h-(h-1)) (reaches black (by omega))
      have im : evol (evol x (h-1-1)) 1 = evol x (h-1) := by
        rw [evol_add, show h-1-1+1 = h-1 by omega]
      exact period_predecessor (p := 3) (by decide) (by rw [im]; exact base) (by rw [im]; exact white)
    | d+2 =>
      have prev := ih d (by omega) (by omega)
      have im : evol (evol x (h-1-(d+2))) 2 = evol x (h-1-d) := by
        rw [evol_add, show h-1-(d+2)+2 = h-1-d by omega]
      have := Rule30InverseSixBlack.period_two_step (x := evol x (h-1-(d+2)))
        (p := 3 * 2 ^ ((d+1)/2)) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
        (by rw [im]; exact prev) (by rw [im]; exact mixed_row black (by omega))
      rw [show (d+2+1)/2 = (d+1)/2+1 by omega, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]
      exact this

/-! ### Resets -/

/-- A black run of length one or four between white cells. -/
def Reset (x : Int → Bool) : Prop :=
  ∃ i, x i = false ∧ ((x (i+1) = true ∧ x (i+2) = false) ∨
    (x (i+1) = true ∧ x (i+2) = true ∧ x (i+3) = true ∧ x (i+4) = true ∧ x (i+5) = false))

theorem pin (x : Int → Bool) (i : Int) (h0 : evol x 1 i = false)
    (h : (evol x 1 (i+1) = true ∧ evol x 1 (i+2) = false) ∨
      (evol x 1 (i+1) = true ∧ evol x 1 (i+2) = true ∧ evol x 1 (i+3) = true ∧
        evol x 1 (i+4) = true ∧ evol x 1 (i+5) = false)) : x (i-1) = true := by
  have e : ∀ j, evol x 1 j = rule (x (j-1)) (x j) (x (j+1)) := fun _ => rfl
  rw [e] at h0
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
  · rw [e, show i+1-1 = i by omega, show i+1+1 = i+2 by omega] at h1
    rw [e, show i+2-1 = i+1 by omega, show i+2+1 = i+3 by omega] at h2
    exact (by decide : ∀ a b c d e : Bool, rule a b c = false → rule b c d = true →
      rule c d e = false → a = true) _ _ _ _ _ h0 h1 h2
  · rw [e, show i+1-1 = i by omega, show i+1+1 = i+2 by omega] at h1
    rw [e, show i+2-1 = i+1 by omega, show i+2+1 = i+3 by omega] at h2
    rw [e, show i+3-1 = i+2 by omega, show i+3+1 = i+4 by omega] at h3
    rw [e, show i+4-1 = i+3 by omega, show i+4+1 = i+5 by omega] at h4
    rw [e, show i+5-1 = i+4 by omega, show i+5+1 = i+6 by omega] at h5
    exact (by decide +kernel : ∀ a b c d e f g k : Bool, rule a b c = false → rule b c d = true →
      rule c d e = true → rule d e f = true → rule e f g = true → rule f g k = false →
      a = true) _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5

theorem west_agrees {x z : Int → Bool} (same : evol x 1 = evol z 1) (j : Int)
    (a : x j = z j) (b : x (j+1) = z (j+1)) :
    ∀ n : Nat, x (j-(n:Int)) = z (j-(n:Int)) ∧ x (j-(n:Int)+1) = z (j-(n:Int)+1) := by
  intro n
  induction n with
  | zero => simpa using And.intro a b
  | succ n ih =>
    have e := congrFun same (j-n)
    change rule (x (j-n-1)) (x (j-n)) (x (j-n+1)) = rule (z (j-n-1)) (z (j-n)) (z (j-n+1)) at e
    rw [ih.1, ih.2] at e
    have w := (by decide : ∀ a b c d : Bool, rule a c d = rule b c d → a = b) _ _ _ _ e
    rw [show j-((n+1:Nat):Int) = j-n-1 by omega, show j-(n:Int)-1+1 = j-n by omega]
    exact ⟨w, ih.1⟩

/-- **A reset in the image keeps the spatial period.** -/
theorem reset_keeps {x : Int → Bool} {p : Nat} (pos : 0 < p) (per : Period (evol x 1) p)
    (r : Reset (evol x 1)) : Period x p := by
  let z := fun j => x (j+(p:Int))
  have im : ∀ j, evol z 1 j = evol x 1 (j+(p:Int)) := fun j => by
    change rule (x (j-1+p)) (x (j+p)) (x (j+1+p)) = rule (x (j+p-1)) (x (j+p)) (x (j+p+1))
    rw [show j-1+(p:Int) = j+p-1 by omega, show j+1+(p:Int) = j+p+1 by omega]
  have same : evol x 1 = evol z 1 := by funext j; rw [im, per]
  obtain ⟨i, h0, h⟩ := r
  have two : ∀ n : Nat, x (i+(n:Int)*(p:Int)-2) = z (i+(n:Int)*(p:Int)-2) ∧
      x (i+(n:Int)*(p:Int)-1) = z (i+(n:Int)*(p:Int)-1) := by
    intro n
    have sh : ∀ d : Int, evol x 1 (i+(n:Int)*(p:Int)+d) = evol x 1 (i+d) := fun d => by
      rw [show i+(n:Int)*(p:Int)+d = i+d+(n:Int)*(p:Int) by omega]
      exact Rule30PeriodicPreimageDepth.shift_int per n (i+d)
    have z0 : evol x 1 (i+(n:Int)*(p:Int)) = false := by simpa [h0] using sh 0
    have hx := pin x (i+(n:Int)*(p:Int)) z0 (by rw [sh, sh, sh, sh, sh]; exact h)
    have hz := pin z (i+(n:Int)*(p:Int)) (by rw [← same]; exact z0)
      (by rw [← same, sh, sh, sh, sh, sh]; exact h)
    refine ⟨?_, hx.trans hz.symm⟩
    have e := congrFun same (i+(n:Int)*(p:Int)-1)
    change rule (x (i+(n:Int)*(p:Int)-1-1)) (x (i+(n:Int)*(p:Int)-1)) (x (i+(n:Int)*(p:Int)-1+1)) =
      rule (z (i+(n:Int)*(p:Int)-1-1)) (z (i+(n:Int)*(p:Int)-1)) (z (i+(n:Int)*(p:Int)-1+1)) at e
    rw [hx, hz, show i+(n:Int)*(p:Int)-1-1 = i+(n:Int)*(p:Int)-2 by omega] at e
    exact (by decide : ∀ a b c d : Bool, rule a true c = rule b true d → a = b) _ _ _ _ e
  intro j
  let n := (j-i).toNat + 2
  have move : (n:Int)*1 ≤ (n:Int)*(p:Int) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  obtain ⟨a, b⟩ := two n
  have far := (west_agrees same (i+(n:Int)*(p:Int)-2) a
    (by rw [show i+(n:Int)*(p:Int)-2+1 = i+(n:Int)*(p:Int)-1 by omega]; exact b)
    (i+(n:Int)*(p:Int)-2-j).toNat).1
  rw [show i+(n:Int)*(p:Int)-2-((i+(n:Int)*(p:Int)-2-j).toNat:Int) = j by dsimp [n] at *; omega] at far
  exact far.symm

theorem first_east {x : Int → Bool} {p : Nat} (hp : 0 < p)
    (per : Period x p) (on : ∃ j, x j = true) (off : x 0 = false) :
    ∃ b : Nat, 1 ≤ b ∧ b ≤ p ∧ x b = true ∧ ∀ j : Int, 0 < j → j < b → x j = false := by
  obtain ⟨j, hj⟩ := on
  rw [modulo_read per j] at hj
  have lo := Int.emod_nonneg j (show (p : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos j (show 0 < (p : Int) by omega)
  have witness : ∃ n : Nat, n ≤ p ∧ x n = true := by
    refine ⟨(j % (p : Int)).toNat, by omega, ?_⟩
    rwa [Int.toNat_of_nonneg lo]
  obtain ⟨n, hn, hit⟩ := witness
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ m : Nat, m < n ∧ x m = true
    · obtain ⟨m, hmn, hm⟩ := earlier
      exact ih m hmn (by omega) hm
    · have pos : 1 ≤ n := by
        by_cases zero : n = 0
        · subst n
          simp [off] at hit
        · omega
      refine ⟨n, pos, hn, hit, fun i hi lt => Bool.eq_false_iff.mpr fun h => ?_⟩
      exact earlier ⟨i.toNat, by omega, by rwa [Int.toNat_of_nonneg (by omega)]⟩

def cut (x : Int → Bool) (b : Nat) (i : Int) : Bool :=
  if i < b then false else x i

theorem cut_off (x : Int → Bool) (b : Nat) : ∀ i < (b : Int), cut x b i = false :=
  fun i hi => by simp [cut, hi]

/-- A white boundary agrees with the free left edge until its first arrival. -/
theorem cut_agrees {x : Int → Bool} {b t : Nat}
    (first : ∀ i : Int, 0 < i → i < b → x i = false)
    (quiet : ∀ s, s < t → evol x s 0 = false) (pre : t < b) :
    ∀ i : Int, 0 < i → evol x t i = evol (cut x b) t i := by
  induction t with
  | zero =>
    intro i hi
    change x i = cut x b i
    unfold cut
    split
    · exact first _ hi ‹_›
    · rfl
  | succ t ih =>
    have same := ih (fun s hs => quiet s (by omega)) (by omega)
    have zero : evol x t 0 = evol (cut x b) t 0 := by
      rw [quiet _ (by omega), evol_left_zero _ _ (cut_off x b) _ _ (by omega)]
    intro i hi
    have west : evol x t (i-1) = evol (cut x b) t (i-1) := by
      by_cases h : i-1=0
      · rwa [h]
      · exact same _ (by omega)
    rw [evol, evol, west, same i hi, same (i+1) (by omega)]

theorem arrive {x : Int → Bool} {b : Nat}
    (hb : 1 ≤ b) (hit : x b = true) (first : ∀ i : Int, 0 < i → i < b → x i = false)
    (quiet : ∀ s, s < b-1 → evol x s 0 = false) : evol x (b-1) 1 = true := by
  have edge := evol_left_edge (cut x b) b (by simp [cut, hit]) (cut_off x b) (b-1)
  rw [show (b : Int) - ((b-1 : Nat) : Int) = 1 by omega] at edge
  exact (cut_agrees first quiet (by omega) 1 (by decide)).trans edge

theorem packed (y : Int → Bool) (a : Int) (n : Nat) :
    packCollar y a n < 2^n ∧
    ∀ j, j < n → (packCollar y a n).testBit j = y (a + (j : Int)) := by
  induction n with
  | zero => exact ⟨by simp [packCollar], fun _ h => by omega⟩
  | succ n ih =>
    have low := ih.1
    rw [packCollar]
    constructor
    · rw [Nat.pow_succ, Nat.mul_two]
      split <;> omega
    · intro j hj
      have htop := Nat.testBit_lt_two_pow low
      by_cases e : j = n
      · subst j
        cases b : y (a + (n : Int)) <;> simp [Nat.add_comm, Nat.testBit_two_pow_add_eq, htop]
      · cases b : y (a + (n : Int))
        · simpa using ih.2 j (by omega)
        · simp only [↓reduceIte, Nat.add_comm (packCollar y a n), Nat.testBit_two_pow_add_gt (show j < n by omega)]
          exact ih.2 j (by omega)

/-! ### The collar behind the free edge: ten cells, 27 words -/

def ages : List Nat := [19, 51, 59, 83, 123, 147, 187, 243, 275, 315, 435, 443, 507, 531, 563, 571, 595, 635, 659, 699, 755, 787, 819, 891, 915, 955, 1019]

theorem ages_start : (List.range 512).all (fun i => iterQ 10 4 (2*i+1) ∈ ages) = true := by
  decide +kernel
theorem ages_next : ages.all (fun c => Q 10 c ∈ ages) = true := by decide +kernel

theorem iterQ_mod (t x : Nat) : iterQ 10 t x = iterQ 10 t (x % 2^10) := by
  induction t with
  | zero => simp [iterQ]
  | succ t ih => rw [iterQ, ih]; rfl

theorem aged (x n : Nat) (odd : x % 2 = 1) (hn : 4 ≤ n) : iterQ 10 n x ∈ ages := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction m with
  | zero =>
    rw [iterQ_mod]
    have h := List.all_eq_true.mp ages_start (x % 2^10 / 2) (List.mem_range.mpr (by omega))
    rw [show 2*(x % 2^10 / 2)+1 = x % 2^10 by omega] at h
    simpa using h
  | succ m ih =>
    have h := List.all_eq_true.mp ages_next _ ih
    rw [show 4+(m+1) = 4+m+1 by omega, iterQ]
    simpa using h

def clamp (c : Nat) : Nat → Nat
  | 0 => c
  | r+1 => let v := clamp c r; (v <<< 1) ^^^ (v ||| (v >>> 1))

def leftBit (z j : Nat) : Bool := if j = 0 then false else z.testBit (j-1)

def look (z n : Nat) : Bool := (List.range n).any fun j =>
  !leftBit z j && z.testBit j && ((decide (j+1 < n) && !z.testBit (j+1)) ||
    (decide (j+4 < n) && z.testBit (j+1) && z.testBit (j+2) && z.testBit (j+3) && !z.testBit (j+4)))

theorem clamped_table : ages.all (fun c => [1,5,6,7,8].all fun r => look (clamp c r) (10-r)) =
  true := by decide +kernel

def fours : List Nat := ages.map (iterQ 10 4)
theorem free_table : fours.all (fun c => look c 10) = true := by decide +kernel

theorem iterQ_add (s t x : Nat) : iterQ 10 (t+s) x = iterQ 10 s (iterQ 10 t x) := by
  induction s with
  | zero =>
    show iterQ 10 t x = iterQ 10 t x % 2^10
    cases t with
    | zero => simp [iterQ]
    | succ t => simp [iterQ, Q]
  | succ s ih => rw [← Nat.add_assoc, iterQ, ih]; rfl

theorem clamp_step (c r j : Nat) :
    (clamp c (r+1)).testBit j = rule (leftBit (clamp c r) j)
      ((clamp c r).testBit j) ((clamp c r).testBit (j+1)) := by
  simp only [clamp, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_or,
    Nat.testBit_shiftRight, Nat.add_comm 1 j, rule, leftBit]
  cases j <;> simp

theorem clamp_agrees {x : Int → Bool} {t c r : Nat}
    (bits : ∀ j, j < 10 → c.testBit j = evol x t (1 + (j : Int)))
    (white : ∀ s, s ≤ r → evol x (t+s) 0 = false) :
    ∀ j, j + r < 10 → (clamp c r).testBit j = evol x (t+r) (1 + (j : Int)) := by
  induction r with
  | zero => exact bits
  | succ r ih =>
    have prev := ih (fun s hs => white s (by omega))
    intro j hj
    have left : leftBit (clamp c r) j = evol x (t+r) (1 + (j : Int) - 1) := by
      by_cases h : j = 0
      · subst j
        simp [leftBit, white r (by omega)]
      · rw [leftBit, ite_eq_right h, prev _ (by omega)]
        congr 1
        omega
    rw [clamp_step, ← Nat.add_assoc, evol, left, prev j (by omega), prev (j+1) (by omega)]
    rw [show (1 : Int) + ((j+1 : Nat) : Int) = 1 + (j : Int) + 1 by omega]

theorem look_reset {y : Int → Bool} {z n : Nat} {q : Int}
    (bits : ∀ j, j < n → z.testBit j = y (q + (j:Int))) (off : y (q-1) = false)
    (h : look z n = true) : Reset y := by
  obtain ⟨j, hj, hit⟩ := List.any_eq_true.mp h
  have hj := List.mem_range.mp hj
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hit
  obtain ⟨⟨h0, h1⟩, h2⟩ := hit
  refine ⟨q+(j:Int)-1, ?_, ?_⟩
  · by_cases z0 : j = 0
    · subst z0; simpa using off
    · rw [leftBit, ite_eq_right z0, bits _ (by omega)] at h0
      rwa [show q+(j:Int)-1 = q+((j-1:Nat):Int) by omega]
  rw [bits _ hj] at h1
  have e1 : q+(j:Int)-1+1 = q+(j:Int) := by omega
  rcases h2 with ⟨a, b⟩ | ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
  · rw [bits _ a] at b
    refine Or.inl ⟨by rw [e1]; exact h1, ?_⟩
    rwa [show q+(j:Int)-1+2 = q+((j+1:Nat):Int) by omega]
  · rw [bits _ (by omega)] at b c d e
    refine Or.inr ⟨by rw [e1]; exact h1, ?_, ?_, ?_, ?_⟩
    · rwa [show q+(j:Int)-1+2 = q+((j+1:Nat):Int) by omega]
    · rwa [show q+(j:Int)-1+3 = q+((j+2:Nat):Int) by omega]
    · rwa [show q+(j:Int)-1+4 = q+((j+3:Nat):Int) by omega]
    · rwa [show q+(j:Int)-1+5 = q+((j+4:Nat):Int) by omega]

/-- The collar of the cut row at age `t`. -/
theorem collar {x : Int → Bool} {b : Nat} (hit : x b = true) (t : Nat) :
    ∃ c0 : Nat, c0 % 2 = 1 ∧ ∀ j, j < 10 →
      (iterQ 10 t c0).testBit j = evol (cut x b) t ((b:Int)-(t:Int)+(j:Int)) := by
  have edge : cut x b b = true := by simp [cut, hit]
  refine ⟨packCollar (cut x b) b 10, ?_, fun j hj => ?_⟩
  · have bit := (packed (cut x b) b 10).2 0 (by decide)
    simpa [Nat.testBit_zero, edge] using bit
  · rw [← packCollar_evol_eq_iterQ _ _ (cut_off x b)]
    exact (packed _ _ 10).2 j hj

/-- **Which rows of a white episode have a reset.** Column 0 is white for ticks `0, …, s`, and the first
black cell to its right is at `b = a + 1`. -/
theorem white_resets {x : Int → Bool} {a s : Nat} (hit : x ((a+1 : Nat) : Int) = true)
    (first : ∀ i : Int, 0 < i → i < ((a+1 : Nat) : Int) → x i = false)
    (white : ∀ r, r ≤ s → evol x r 0 = false)
    (when : a+9 ≤ s ∨ (4 ≤ a ∧ (s = a+1 ∨ (a+5 ≤ s ∧ s ≤ a+8))) ∨ (8 ≤ s ∧ s ≤ a)) :
    Reset (evol x s) := by
  by_cases free : s ≤ a
  · have hs : 8 ≤ s := by omega
    have agree := cut_agrees first (t:=s) (fun r hr => white r (by omega)) (by omega)
    obtain ⟨c0, odd, bits⟩ := collar hit s
    have mem : iterQ 10 s c0 ∈ fours := by
      rw [show s = (s-4)+4 by omega, iterQ_add]
      exact List.mem_map.mpr ⟨_, aged c0 (s-4) odd (by omega), rfl⟩
    refine look_reset (q := ((a+1:Nat):Int)-(s:Int)) (fun j hj => ?_) ?_
      (List.all_eq_true.mp free_table _ mem)
    · rw [bits j hj, agree _ (by omega)]
    · by_cases e : ((a+1:Nat):Int)-(s:Int)-1 = 0
      · rw [e]; exact white s (Nat.le_refl _)
      · rw [agree _ (by omega)]
        exact evol_left_zero _ _ (cut_off x (a+1)) _ _ (by omega)
  have arrival := arrive (by omega) hit first (fun r hr => white r (by omega))
  rw [show a+1-1 = a by omega] at arrival
  by_cases late : a+9 ≤ s
  · have stays := black_stays x 0 a (s-a) (fun i hi => white _ (by omega)) arrival
    have nine := nine_black x (s-9) 1 (fun j hj => by
      have := stays (s-9-a+j) (by omega)
      rwa [show a+(s-9-a+j) = s-9+j by omega] at this)
    rw [show s-9+9 = s by omega] at nine
    have one := stays (s-a) (Nat.le_refl _)
    rw [show a+(s-a) = s by omega] at one
    exact ⟨0, white s (Nat.le_refl _), Or.inl ⟨one, nine.1⟩⟩
  obtain ⟨r, hr, mem⟩ : ∃ r, s = a+r ∧ r ∈ [1,5,6,7,8] := by
    refine ⟨s-a, by omega, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  subst hr
  have r8 : r ≤ 8 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at mem; omega
  obtain ⟨c0, odd, bits⟩ := collar hit a
  have agree := cut_agrees first (t:=a) (fun r hr => white r (by omega)) (by omega)
  have bits' : ∀ j, j < 10 → (iterQ 10 a c0).testBit j = evol x a (1 + (j : Int)) := fun j hj => by
    rw [bits j hj, show ((a+1:Nat):Int)-(a:Int)+(j:Int) = 1+(j:Int) by omega, agree _ (by omega)]
  have tab := List.all_eq_true.mp (List.all_eq_true.mp clamped_table _ (aged c0 a odd (by omega))) r mem
  exact look_reset (q := 1) (fun j hj => clamp_agrees bits' (fun u hu => white _ (by omega)) j (by omega))
    (white _ (Nat.le_refl _)) tab

/-! ### The cost of a few rows -/

/-- Going back from row `t` to row `u` multiplies a spatial period by at most `2^e`. -/
def Cost (y : Int → Bool) (e u t : Nat) : Prop :=
  ∀ p, 0 < p → Period (evol y t) p → Period (evol y u) (2^e * p)

theorem Cost.refl {y : Int → Bool} (t : Nat) : Cost y 0 t t := fun p _ h => by simpa using h

theorem Cost.trans {y : Int → Bool} {d e u v t : Nat} (h : Cost y d u v) (k : Cost y e v t) :
    Cost y (d+e) u t := fun p hp hper => by
  have := h _ (Nat.mul_pos (Nat.two_pow_pos e) hp) (k p hp hper)
  rwa [← Nat.mul_assoc, ← Nat.pow_add] at this

theorem Cost.resets {y : Int → Bool} {u : Nat} : ∀ d,
    (∀ t, u < t → t ≤ u+d → Reset (evol y t)) → Cost y 0 u (u+d)
  | 0, _ => Cost.refl _
  | d+1, h => by
    have one : Cost y 0 (u+d) (u+(d+1)) := fun p hp hper => by
      have im : evol (evol y (u+d)) 1 = evol y (u+(d+1)) := by rw [evol_add, Nat.add_assoc]
      have := reset_keeps hp (by rw [im]; exact hper) (by rw [im]; exact h _ (by omega) (by omega))
      simpa using this
    exact (Cost.resets d fun t a b => h t a (by omega)).trans one

section
variable {y : Int → Bool} {h q : Nat} (black : evol y h = fun _ => true)
  (base : Period (evol y (h-1)) 3)
include black base

theorem Cost.three {d u : Nat} (hd : d ≤ 3) (fit : u+d+10 ≤ h) : Cost y 1 u (u+d) := fun p hp hper => by
  have im : evol (evol y u) 3 = evol y (u+3) := evol_add y u 3
  have far : Period (evol (evol y u) 3) p := by
    have := evol_shift_all hper (3-d)
    rwa [evol_add, show u+d+(3-d) = u+3 by omega, ← im] at this
  exact Rule30InverseDoublingPause.period_three_step hp far
    (by rw [im]; exact mixed_row black (by omega)) (by rw [im]; exact not_four black base (by omega))

theorem Cost.nine {d u : Nat} (hd : d ≤ 9) (fit : u+d+10 ≤ h) : Cost y 2 u (u+d) := fun p hp hper => by
  have im : evol (evol y u) 9 = evol y (u+9) := evol_add y u 9
  have far : Period (evol (evol y u) 9) p := by
    have := evol_shift_all hper (9-d)
    rwa [evol_add, show u+d+(9-d) = u+9 by omega, ← im] at this
  exact Rule30NineStepQuadruple.period_nine_step hp far
    (by rw [im]; exact mixed_row black (by omega)) (by rw [im]; exact not_four black base (by omega))
end

/-! ## After an early gap of three rows

Two searches in the 28-state graph of `Rule30NineStepQuadruple` exclude the pairs of gaps (3,6) and (3,7). -/

namespace GapThree

open Rule30Realization (evol)
open Rule30InverseSpatialPeriod (Period)
open Rule30InverseDoublingPause (IsolatedBlack)
open Rule30NineStepQuadruple (getMaskBit z3BitMask z3OutTable mem4_8 k3_in_C3)

/-! ### The search

Rows are packed with the newest, most eastern, cell in bit 0. -/

/-- One row later, on packed cells. -/
def evR (v : Nat) : Nat := (v >>> 2) ^^^ ((v >>> 1) ||| v)
def itR : Nat → Nat → Nat
  | 0, v => v
  | k+1, v => evR (itR k v)

/-- The cell five rows later, for all windows of eleven cells. -/
def tab5 : Nat := 0x1ff000f0000effffffffffffffff00f0000fff000000fff0fff0000000001ff0000ffff0000e0000000000000000ff00000fffffffff1f0f000fff0fffff00f0000fff000000fff1e00ffffffff10000000000000000e0f0fff000f00000000ee00ffffffffffff1e00ffffffff1000fffffff000000fff0fff000000000e0f1e00fff0ffff10000000000000000ff0ffff000ffffff000f000fffffffffe00ffff0000ffff1ffffffffffffffff00fffff000000000e0f0fff000f00000ff0ffff000ffffff000e1ff00000000effffffffffffffff1f0f000fff0ffffffff11ff000000000000e1ff00000000efff0000000ffffff000f000fffffffff1f0e
/-- The cell four rows later, for all windows of nine cells. -/
def tab4 : Nat := 0x1ff0000ffff1fff1e00fffff000eff0ffff000ffffff1f0f000fff0f00001ff1e00ffff0000e000e1ff00000fff100f0000fff000000e0f0fff000f0ffffe00e

/-- The edges of the graph `Qz3`. -/
def succ (u : Nat) : List Nat :=
  [[15],[3,26],[1,13],[2],[10],[7,21],[5,8],[6],[27],[7],[9],[10],[11],[12],[3],[14],[15],[16],[17],
    [18],[19],[20],[4],[22],[23],[24],[25],[0]].getD u []

/-- `g x`, but the kernel evaluates `x` first. -/
def force (x : Nat) (g : Nat → Bool) : Bool := Nat.rec (g 0) (fun m _ => g (Nat.succ m)) x
theorem force_eq (x : Nat) (g : Nat → Bool) : force x g = g x := by cases x <;> rfl

/-- The successors of `succ`, five bits each. -/
def out1 : Nat := 35080575909420157096803560659757253592175
def out2 : Nat := 9294591808
def slot (t u : Nat) : Nat := Nat.land (Nat.shiftRight t (Nat.mul 5 u)) 31
def bitAt (t i : Nat) : Nat := Nat.land (Nat.shiftRight t i) 1

/-- All walks of `f` more steps in `Qz3`. `w` is the row, `a` the last cells of the row five steps later,
`c` the last six cells of the row `K` steps later, `N = 2*K+5`. A walk ends at a stop rule or when `c`
shows a reset. -/
def search (N T M : Nat) (stop : Nat → Nat → Bool) (leaf : Nat → Bool) (f : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (fun _ w _ _ _ => leaf w) (fun _ ih u w a c n =>
    let next := fun v => force (Nat.add (Nat.add w w) (bitAt z3BitMask v)) fun w' =>
      force (Nat.add (Nat.mul 2 (Nat.land a 1023)) (bitAt tab5 (Nat.land w' 2047))) fun a' =>
      force (Nat.land (Nat.add (Nat.add c c) (bitAt T (Nat.land a' M))) 63) fun c' =>
      cond (stop w' (Nat.succ n)) true (cond (and (Nat.ble N n) (or (Nat.beq c' 30) (Nat.beq (Nat.land c' 7) 2))) true
        (force (Nat.succ n) (ih v w' a' c')))
    and (force (slot out1 u) next) (force (slot out2 u) fun v => cond (Nat.beq v 0) true (next v))) f

/-- Stop when the newest cell breaks the period three of the first seventeen cells. -/
def stopA (w n : Nat) : Bool :=
  and (and (Nat.ble 4 n) (Nat.ble n 17)) (not (Nat.beq (bitAt w 0) (bitAt w 3)))
def leafA (W w : Nat) : Bool := Nat.beq (bitAt w (W-15)) (bitAt w (W-18))
/-- Stop when the newest seventeen cells have period three. -/
def stopB (w n : Nat) : Bool :=
  and (Nat.ble 17 n) (Nat.beq (Nat.land (Nat.xor w (Nat.shiftRight w 3)) 16383) 0)
/-- Eleven neighboring cells agree with the cells at distance `L`. -/
def leafB (W L w : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.xor (Nat.shiftRight w (W-20)) (Nat.shiftRight w (W-20-L))) 2047) 0

def run (N T M : Nat) (stop : Nat → Nat → Bool) (leaf : Nat → Bool) (W : Nat) (us : List Nat) : Bool :=
  us.all fun u => search N T M stop leaf (W-1) u (bitAt z3BitMask u) 0 0 1

/-- Every walk of ten steps meets the state 3 or 7. -/
def meets : Nat → Nat → Bool
  | 0, u => u == 3 || u == 7
  | f+1, u => u == 3 || u == 7 || (succ u).all (meets f)

end GapThree

namespace GapThree

open Rule30Realization (evol)
open Rule30InverseSpatialPeriod (Period)
open Rule30InverseDoublingPause (IsolatedBlack)
open Rule30NineStepQuadruple (getMaskBit z3BitMask z3OutTable mem4_8 k3_in_C3)
open Rule30Jen (rule)
open Rule30ZeroBoundaryBarriers (evol_shift_all)

/-! ### Soundness -/

/-- The cells `j, …, j+n-1`, the newest in bit 0. -/
def tail (z : Int → Bool) (j : Int) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * tail z j n + (z (j+(n:Int))).toNat

theorem push_zero (w : Nat) (b : Bool) : (2*w + b.toNat).testBit 0 = b := by
  cases b <;> simp [Nat.testBit_zero]
theorem push_succ (w i : Nat) (b : Bool) : (2*w + b.toNat).testBit (i+1) = w.testBit i := by
  rw [Nat.testBit_succ]; congr 1; cases b <;> simp <;> omega

theorem tail_bit (z : Int → Bool) (j : Int) : ∀ n i, i < n →
    (tail z j n).testBit i = z (j+(n:Int)-1-(i:Int))
  | 0, i, h => by omega
  | n+1, 0, _ => by rw [tail, push_zero]; congr 1; omega
  | n+1, i+1, h => by rw [tail, push_succ, tail_bit z j n i (by omega)]; congr 1; omega

theorem itR_bit {z : Int → Bool} {m : Nat} {q : Int} {w : Nat}
    (h : ∀ i, i < m → w.testBit i = z (q-(i:Int))) : ∀ k i, i+2*k < m →
    (itR k w).testBit i = evol z k (q-(k:Int)-(i:Int))
  | 0, i, hi => by rw [itR, h i (by omega)]; show _ = z _; congr 1; omega
  | k+1, i, hi => by
    rw [itR, evR, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      itR_bit h k (2+i) (by omega), itR_bit h k (1+i) (by omega), itR_bit h k i (by omega), evol]
    unfold rule
    congr 1
    · congr 1; omega
    · congr 1 <;> congr 1 <;> omega

theorem tab5_ok : (List.range 2048).all (fun v => tab5.testBit v == (itR 5 v).testBit 0) = true := by
  decide +kernel
theorem tab4_ok : (List.range 512).all (fun v => tab4.testBit v == (itR 4 v).testBit 0) = true := by
  decide +kernel

theorem read_tab {T L k : Nat} {z : Int → Bool} {w : Nat} {q : Int}
    (ok : (List.range (2^L)).all (fun v => T.testBit v == (itR k v).testBit 0) = true) (hL : L = 2*k+1)
    (h : ∀ i, i < L → w.testBit i = z (q-(i:Int))) : T.testBit (w % 2^L) = evol z k (q-(k:Int)) := by
  have a := List.all_eq_true.mp ok (w % 2^L) (List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos L)))
  rw [eq_of_beq a, itR_bit (z:=z) (m:=L) (q:=q) (fun i hi => by
    rw [Nat.testBit_mod_two_pow, h i hi]; simp [hi]) k 0 (by omega)]
  congr 1; simp

attribute [local irreducible] tab5 tab4

theorem bitAt_eq (t i : Nat) : bitAt t i = (t.testBit i).toNat := by
  show (t >>> i) &&& 1 = _
  rw [Nat.testBit, Nat.and_comm]
  rcases Nat.mod_two_eq_zero_or_one (t >>> i) with h | h <;> simp [Nat.and_one_is_mod, Nat.and_comm, h]

theorem beq_bits (t i j : Nat) : Nat.beq (bitAt t i) (bitAt t j) = (t.testBit i == t.testBit j) := by
  rw [bitAt_eq, bitAt_eq]; cases t.testBit i <;> cases t.testBit j <;> rfl

theorem slots_ok : (List.range 28).all (fun u => (succ u).all fun v =>
    slot out1 u == v || (slot out2 u == v && v != 0)) = true := by decide +kernel

theorem meets_ok : (List.range 28).all (meets 10) = true := by decide +kernel

theorem succ_ok : (List.range 28).all (fun u => (List.range 28).all fun v =>
    !mem4_8 z3OutTable u v || (succ u).contains v) = true := by decide +kernel

theorem succ_mem {u v : Nat} (hu : u < 28) (hv : v < 28) (h : mem4_8 z3OutTable u v = true) :
    v ∈ succ u := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp succ_ok u (List.mem_range.mpr hu)) v
    (List.mem_range.mpr hv)
  rw [h] at a
  simpa using a

theorem mask_bit {v : Nat} : getMaskBit z3BitMask v = z3BitMask.testBit v := by
  unfold getMaskBit
  rw [Nat.testBit, Nat.and_comm]
  rcases Nat.mod_two_eq_zero_or_one (z3BitMask >>> v) with h | h <;>
    simp [Nat.and_one_is_mod, Nat.and_comm, h]

/-- Six cells with a reset. -/
theorem seen {y : Int → Bool} {c : Nat} {q : Int} (h : ∀ i, i < 6 → c.testBit i = y (q-(i:Int)))
    (hit : c % 64 = 30 ∨ c % 64 % 8 = 2) : Reset y := by
  have g : ∀ i, i < 6 → (c % 64).testBit i = y (q-(i:Int)) := fun i hi => by
    rw [show 64 = 2^6 by decide, Nat.testBit_mod_two_pow, h i hi]; simp [hi]
  have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide)
  have g3 := g 3 (by decide); have g4 := g 4 (by decide); have g5 := g 5 (by decide)
  rcases hit with e | e
  · rw [e] at g0 g1 g2 g3 g4 g5
    refine ⟨q-5, g5.symm, Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [show q-5+1 = q-((4:Nat):Int) by omega]; exact g4.symm
    · rw [show q-5+2 = q-((3:Nat):Int) by omega]; exact g3.symm
    · rw [show q-5+3 = q-((2:Nat):Int) by omega]; exact g2.symm
    · rw [show q-5+4 = q-((1:Nat):Int) by omega]; exact g1.symm
    · rw [show q-5+5 = q-((0:Nat):Int) by omega]; exact g0.symm
  · have k : ∀ i, i < 3 → (c%64).testBit i = (2:Nat).testBit i := fun i hi => by
      rw [← e, show 8 = 2^3 by decide, Nat.testBit_mod_two_pow]; simp [hi]
    rw [k 0 (by decide)] at g0; rw [k 1 (by decide)] at g1; rw [k 2 (by decide)] at g2
    refine ⟨q-2, g2.symm, Or.inl ⟨?_, ?_⟩⟩
    · rw [show q-2+1 = q-((1:Nat):Int) by omega]; exact g1.symm
    · rw [show q-2+2 = q-((0:Nat):Int) by omega]; exact g0.symm

/-- A walk of the graph `Qz3` whose cells are `z`. -/
def Walk (x : Int → Nat) (z : Int → Bool) : Prop :=
  (∀ j, x j < 28) ∧ (∀ j, mem4_8 z3OutTable (x j) (x (j + 1)) = true) ∧
      ∀ j, getMaskBit z3BitMask (x j) = z j

/-- One step of the search, for one successor. -/
theorem search_step {N T M f u v w a c n : Nat} {stop : Nat → Nat → Bool} {leaf : Nat → Bool}
    (hu : u < 28) (hv : v ∈ succ u) (h : search N T M stop leaf (f+1) u w a c n = true) :
    ∀ w' a' c', w' = 2*w + (z3BitMask.testBit v).toNat →
      a' = 2*(a &&& 1023) + (tab5.testBit (w' &&& 2047)).toNat →
      c' = (2*c + (T.testBit (a' &&& M)).toNat) &&& 63 →
      stop w' (n+1) = true ∨ (N ≤ n ∧ (c' = 30 ∨ c' &&& 7 = 2)) ∨
        search N T M stop leaf f v w' a' c' (n+1) = true := by
  intro w' a' c' hw ha hc
  have next : (force (Nat.add (Nat.add w w) (bitAt z3BitMask v)) fun w' =>
      force (Nat.add (Nat.mul 2 (Nat.land a 1023)) (bitAt tab5 (Nat.land w' 2047))) fun a' =>
      force (Nat.land (Nat.add (Nat.add c c) (bitAt T (Nat.land a' M))) 63) fun c' =>
      cond (stop w' (Nat.succ n)) true (cond (and (Nat.ble N n) (or (Nat.beq c' 30) (Nat.beq (Nat.land c' 7) 2))) true
        (force (Nat.succ n) (search N T M stop leaf f v w' a' c')))) = true := by
    have s := List.all_eq_true.mp (List.all_eq_true.mp slots_ok u (List.mem_range.mpr hu)) v hv
    have h' := (Bool.and_eq_true _ _).mp h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at s
    rcases s with s | ⟨s, z⟩
    · have := h'.1; rw [force_eq, s] at this; exact this
    · have := h'.2
      rw [force_eq, s, show Nat.beq v 0 = false from Bool.eq_false_iff.mpr fun e => z (Nat.eq_of_beq_eq_true e)] at this
      exact this
  clear h
  simp only [force_eq] at next
  have e1 : Nat.add (Nat.add w w) (bitAt z3BitMask v) = w' := by
    rw [hw, bitAt_eq]; show w + w + _ = _; omega
  rw [e1] at next
  have e2 : Nat.add (Nat.mul 2 (Nat.land a 1023)) (bitAt tab5 (Nat.land w' 2047)) = a' := by
    rw [ha, bitAt_eq]; rfl
  rw [e2] at next
  have e3 : Nat.land (Nat.add (Nat.add c c) (bitAt T (Nat.land a' M))) 63 = c' := by
    rw [hc, bitAt_eq]; show (c + c + _) &&& 63 = _; rw [Nat.two_mul]; rfl
  rw [e3] at next
  cases hs : stop w' (Nat.succ n) with
  | true => exact Or.inl rfl
  | false =>
    rw [hs, Bool.cond_false] at next
    cases ht : (Nat.ble N n && (Nat.beq c' 30 || Nat.beq (Nat.land c' 7) 2)) with
    | true =>
      rw [Bool.and_eq_true, Bool.or_eq_true] at ht
      exact Or.inr (Or.inl ⟨Nat.le_of_ble_eq_true ht.1,
        ht.2.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true⟩)
    | false => rw [ht, Bool.cond_false] at next; exact Or.inr (Or.inr next)

section
variable {x : Int → Nat} {z : Int → Bool} (walk : Walk x z) {K N T L M k : Nat}
  (hK : K = 5+k) (hL : L = 2*k+1) (hN : N = 2*K+5) (hM : M = 2^L-1) (hk : k ≤ 5)
  (ok : (List.range (2^L)).all (fun v => T.testBit v == (itR k v).testBit 0) = true)
  (clean : ¬ Reset (evol z K)) {stop : Nat → Nat → Bool} {leaf : Nat → Bool}
include walk hK hL hN hM hk ok clean

theorem search_sound (j : Int) : ∀ (f u w a c n : Nat), 0 < n → u = x (j+(n:Int)-1) → w = tail z j n →
    (∀ i : Nat, i < 11 → i+11 ≤ n → a.testBit i = evol z 5 (j+(n:Int)-6-(i:Int))) →
    (∀ i : Nat, i < 6 → i+(2*K+1) ≤ n → c.testBit i = evol z K (j+(n:Int)-1-(K:Int)-(i:Int))) →
    search N T M stop leaf f u w a c n = true →
    (∃ m, n < m ∧ m ≤ n+f ∧ stop (tail z j m) m = true) ∨ leaf (tail z j (n+f)) = true
  | 0, u, w, a, c, n, _, _, hw, _, _, h => by
    have h : leaf w = true := h
    rw [hw] at h; exact Or.inr h
  | f+1, u, w, a, c, n, hn, hu, hw, ha, hc, h => by
    have mem : x (j+(n:Int)) ∈ succ u := by
      apply succ_mem (by rw [hu]; exact walk.1 _) (walk.1 _)
      have := walk.2.1 (j+(n:Int)-1)
      rwa [show j+(n:Int)-1+1 = j+(n:Int) by omega, ← hu] at this
    have s := search_step (by rw [hu]; exact walk.1 _) mem h _ _ _ rfl rfl rfl
    clear h
    have bit : z3BitMask.testBit (x (j+(n:Int))) = z (j+(n:Int)) := by rw [← mask_bit]; exact walk.2.2 _
    rw [bit] at s
    have w1 : 2*w + (z (j+(n:Int))).toNat = tail z j (n+1) := by rw [tail, hw]
    rw [w1] at s
    have a1 : ∀ i : Nat, i < 11 → i+11 ≤ n+1 →
        (2*(a &&& 1023) + (tab5.testBit (tail z j (n+1) &&& 2047)).toNat).testBit i =
        evol z 5 (j+((n+1:Nat):Int)-6-(i:Int)) := by
      intro i h11 hi
      cases i with
      | zero =>
        rw [push_zero, show tail z j (n+1) &&& 2047 = tail z j (n+1) % 2048 from Nat.and_two_pow_sub_one_eq_mod _ 11]
        have t := read_tab (T:=tab5) (L:=11) (k:=5) (z:=z) (q:=j+((n+1:Nat):Int)-1)
          tab5_ok rfl (fun i hi => tail_bit z j (n+1) i (by omega))
        refine Eq.trans t ?_
        congr 1; omega
      | succ i =>
        rw [push_succ, show a &&& 1023 = a % 2^10 from Nat.and_two_pow_sub_one_eq_mod _ 10,
          Nat.testBit_mod_two_pow, decide_eq_true (by omega : i < 10), Bool.true_and, ha i (by omega) (by omega)]
        congr 1; omega
    generalize 2*(a &&& 1023) + (tab5.testBit (tail z j (n+1) &&& 2047)).toNat = a' at s a1
    have c1 : ∀ i : Nat, i < 6 → i+(2*K+1) ≤ n+1 →
        ((2*c + (T.testBit (a' &&& M)).toNat) &&& 63).testBit i =
          evol z K (j+((n+1:Nat):Int)-1-(K:Int)-(i:Int)) := by
      intro i h6 hi
      rw [show ∀ v, v &&& 63 = v % 2^6 from fun v => Nat.and_two_pow_sub_one_eq_mod v 6,
        Nat.testBit_mod_two_pow, decide_eq_true h6, Bool.true_and]
      cases i with
      | zero =>
        rw [push_zero, hM, Nat.and_two_pow_sub_one_eq_mod, read_tab (z:=evol z 5) (q:=j+((n+1:Nat):Int)-6) ok hL
          (fun i hi => a1 i (by omega) (by omega)), Rule30VacuumGapPeriodLocks.evol_add, ← hK]
        congr 1; omega
      | succ i => rw [push_succ, hc i (by omega) (by omega)]; congr 1; omega
    have small : (2*c + (T.testBit (a' &&& M)).toNat) &&& 63 < 64 := Nat.lt_succ_of_le Nat.and_le_right
    generalize (2*c + (T.testBit (a' &&& M)).toNat) &&& 63 = c' at s c1 small
    rcases s with s | ⟨big, s⟩ | s
    · exact Or.inl ⟨n+1, by omega, by omega, s⟩
    · refine absurd (seen (c:=c') (fun i hi => c1 i hi (by omega)) ?_) clean
      rw [Nat.mod_eq_of_lt small, show c' % 8 = c' &&& 7 from (Nat.and_two_pow_sub_one_eq_mod c' 3).symm]
      exact s
    · rcases search_sound j f _ _ a' c' (n+1) (by omega) (by congr 1; omega) rfl a1 c1 s with ⟨m, a, b, c⟩ | r
      · exact Or.inl ⟨m, by omega, by omega, c⟩
      · right; rwa [show n+(f+1) = n+1+f by omega]

theorem run_sound {W : Nat} {us : List Nat} (hW : 1 ≤ W) (h : run N T M stop leaf W us = true) (j : Int)
    (hj : x j ∈ us) :
    (∃ m, 1 < m ∧ m ≤ W ∧ stop (tail z j m) m = true) ∨ leaf (tail z j W) = true := by
  have a := List.all_eq_true.mp h (x j) hj
  rcases search_sound walk hK hL hN hM hk ok clean j (W-1) _ _ 0 0 1 (by decide) (by congr 1; omega)
    (by rw [bitAt_eq, ← mask_bit, walk.2.2]; simp [tail]) (fun i _ h => by omega) (fun i _ h => by omega) a with
    ⟨m, a, b, c⟩ | r
  · exact Or.inl ⟨m, a, by omega, c⟩
  · right; rwa [show 1+(W-1) = W by omega] at r
end

theorem meets_sound {x : Int → Nat} {z : Int → Bool} (walk : Walk x z) : ∀ (f : Nat) (j : Int),
    meets f (x j) = true → ∃ s : Nat, s ≤ f ∧ x (j+(s:Int)) ∈ [3, 7]
  | 0, j, h => ⟨0, Nat.le_refl _, by simpa [meets] using h⟩
  | f+1, j, h => by
    rw [meets, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, by simpa using h⟩
    · obtain ⟨s, a, b⟩ := meets_sound walk f (j+1)
        (List.all_eq_true.mp h _ (succ_mem (walk.1 j) (walk.1 _) (walk.2.1 j)))
      exact ⟨s+1, by omega, by rwa [show j+((s+1:Nat):Int) = j+1+(s:Int) by omega]⟩

/-! ### Two long periods -/

theorem mul_per {z : Int → Bool} {p : Nat} (h : Period z p) (m : Nat) : Period z (m*p) := by
  intro j
  rw [show ((m*p:Nat):Int) = (m:Int)*(p:Int) by simp]
  exact Rule30PeriodicPreimageDepth.shift_int h m j

theorem halve {z : Int → Bool} {p L a b : Nat} (h4 : Period z (4*p)) (hL : Period z L)
    (eq : a*L = b*4+2) : Period z (2*p) := by
  have m1 := mul_per hL (a*p)
  have m2 := mul_per h4 b
  have e : a*p*L = b*(4*p) + 2*p := by
    rw [show a*p*L = a*L*p by ac_rfl, eq, Nat.add_mul, Nat.mul_assoc]
  intro j
  have u := m1 j
  have v := m2 (j+((2*p:Nat):Int))
  rw [e] at u
  rw [← v, ← u]; congr 1; omega

/-- **The two finite searches exclude the pair.** -/
theorem no_pair {z : Int → Bool} {p K N T L M k D : Nat} (pos : 0 < p)
    (hK : K = 5+k) (hL : L = 2*k+1) (hN : N = 2*K+5) (hM' : M = 2^L-1) (hk : k ≤ 5)
    (ok : (List.range (2^L)).all (fun v => T.testBit v == (itR k v).testBit 0) = true)
    (hA : ∃ W, 18 ≤ W ∧ run N T M stopA (leafA W) W (List.range 28) = true)
    (hB : ∃ W, 20+D ≤ W ∧ run N T M stopB (leafB W D) W [3, 7] = true) (hM : ∃ a b, a*D = b*4+2)
    (hper : Period (evol z 3) (2*p)) (hlift : Period z (4*p))
    (hgain : ¬ Period (evol z 2) (2*p)) (hz : ¬ Reset z) (clean : ¬ Reset (evol z K)) : False := by
  have quiet : ∀ i, ¬ IsolatedBlack z i := fun i h => hz ⟨i-1, h.1, Or.inl ⟨by
    rw [show i-1+1 = i by omega]; exact h.2.1, by rw [show i-1+2 = i+1 by omega]; exact h.2.2⟩⟩
  obtain ⟨⟨x, h1, h2, h3, _⟩, _⟩ := k3_in_C3 (p:=2*p) (by omega) hper
    (by rwa [show 2*(2*p) = 4*p by omega]) hgain quiet
  have walk : Walk x z := ⟨h1, h2, h3⟩
  apply hgain
  refine evol_shift_all ?_ 2
  obtain ⟨WA, wa, hA⟩ := hA
  obtain ⟨WB, wb, hB⟩ := hB
  -- period three spreads east
  have go : ∀ j : Int, (∀ i : Nat, i < 14 → z (j+(i:Int)) = z (j+(i:Int)+3)) → z (j+14) = z (j+14+3) := by
    intro j st
    rcases run_sound walk hK hL hN hM' hk ok clean (by omega) hA j (List.mem_range.mpr (walk.1 j)) with ⟨m, _, hm, s⟩ | s
    · rw [stopA, beq_bits, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at s
      obtain ⟨⟨a, b⟩, ne⟩ := s
      have a := Nat.le_of_ble_eq_true a
      have b := Nat.le_of_ble_eq_true b
      rw [tail_bit _ _ _ _ (by omega), tail_bit _ _ _ _ (by omega)] at ne
      refine absurd ?_ ne
      have := st (m-4) (by omega)
      rw [show j+(m:Int)-1-((3:Nat):Int) = j+((m-4:Nat):Int) by omega, this]; congr 1; omega
    · rw [leafA, beq_bits] at s
      have s := eq_of_beq s
      rw [tail_bit _ _ _ _ (by omega), tail_bit _ _ _ _ (by omega)] at s
      rw [show j+14 = j+(WA:Int)-1-((WA-15:Nat):Int) by omega, s]; congr 1; omega
  by_cases ex : ∃ j : Int, ∀ i : Nat, i < 14 → z (j+(i:Int)) = z (j+(i:Int)+3)
  · obtain ⟨j, st⟩ := ex
    have far : ∀ n i : Nat, i < 14+n → z (j+(i:Int)) = z (j+(i:Int)+3) := by
      intro n
      induction n with
      | zero => exact fun i hi => st i (by omega)
      | succ n ih =>
        intro i hi
        by_cases e : i < 14+n
        · exact ih i e
        · have := go (j+(n:Int)) (fun r hr => by
            have := ih (n+r) (by omega)
            rwa [show j+((n+r:Nat):Int) = j+(n:Int)+(r:Int) by omega] at this)
          rwa [show j+(n:Int)+14 = j+(i:Int) by omega] at this
    refine halve (L:=3) (a:=2) (b:=1) hlift (fun i => ?_) (by decide)
    -- move far to the east with the period
    let n := (j-i).toNat
    have mv := mul_per hlift n
    have big : (n:Int) ≤ ((n*(4*p):Nat):Int) := by
      have := Nat.le_mul_of_pos_right n (show 0 < 4*p by omega)
      omega
    have a := mv i
    have b := mv (i+((3:Nat):Int))
    have f := far ((i+((n*(4*p):Nat):Int)-j).toNat+1) (i+((n*(4*p):Nat):Int)-j).toNat (by omega)
    have pos' : 0 ≤ i+((n*(4*p):Nat):Int)-j := by dsimp only [n] at *; omega
    rw [show j+((i+((n*(4*p):Nat):Int)-j).toNat:Int) = i+((n*(4*p):Nat):Int) by omega, a] at f
    rw [f, ← b]; congr 1; omega
  · obtain ⟨a, b, eq⟩ := hM
    refine halve (L:=D) hlift (fun i => ?_) eq
    obtain ⟨t, t10, ht⟩ := meets_sound walk 10 (i-19)
      (List.all_eq_true.mp meets_ok _ (List.mem_range.mpr (walk.1 _)))
    rcases run_sound walk hK hL hN hM' hk ok clean (by omega) hB _ ht with ⟨m, _, hm, s⟩ | s
    · refine absurd ?_ ex
      rw [stopB, Bool.and_eq_true] at s
      have m17 := Nat.le_of_ble_eq_true s.1
      have s : (tail z (i-19+(t:Int)) m ^^^ (tail z (i-19+(t:Int)) m >>> 3)) &&& (2^14-1) = 0 :=
        Nat.eq_of_beq_eq_true s.2
      rw [Nat.and_two_pow_sub_one_eq_mod] at s
      refine ⟨i-19+(t:Int)+(m:Int)-17, fun r hr => ?_⟩
      have u := congrArg (fun v => v.testBit (13-r)) s
      simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit,
        Nat.testBit_xor, Nat.testBit_shiftRight, decide_eq_true (show 13-r < 14 by omega), Bool.true_and] at u
      rw [tail_bit _ _ _ _ (by omega), tail_bit _ _ _ _ (by omega)] at u
      have u := (by decide : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ u
      rw [show i-19+(t:Int)+(m:Int)-17+(r:Int) = i-19+(t:Int)+(m:Int)-1-((3+(13-r):Nat):Int) by omega, u]
      congr 1; omega
    · have s : ((tail z (i-19+(t:Int)) WB >>> (WB-20)) ^^^ (tail z (i-19+(t:Int)) WB >>> (WB-20-D))) &&& (2^11-1) = 0 :=
        Nat.eq_of_beq_eq_true s
      rw [Nat.and_two_pow_sub_one_eq_mod] at s
      have u := congrArg (fun v => v.testBit t) s
      simp only [Nat.testBit_mod_two_pow, Nat.zero_testBit,
        Nat.testBit_xor, Nat.testBit_shiftRight, decide_eq_true (show t < 11 by omega), Bool.true_and] at u
      rw [tail_bit _ _ _ _ (by omega), tail_bit _ _ _ _ (by omega)] at u
      have u := (by decide : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ u
      rw [show i+(D:Int) = i-19+(t:Int)+(WB:Int)-1-((WB-20-D+t:Nat):Int) by omega, u]; congr 1; omega

end GapThree

namespace GapThree
set_option maxRecDepth 100000 in
theorem run9A : run 23 tab4 511 stopA (leafA 32) 32 (List.range 28) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem run10A : run 25 tab5 2047 stopA (leafA 38) 38 (List.range 28) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem run9B : run 23 tab4 511 stopB (leafB 74 34) 74 [3, 7] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem run10B : run 25 tab5 2047 stopB (leafB 65 26) 65 [3, 7] = true := by decide +kernel
end GapThree

namespace GapThree
open Rule30Realization (evol)
open Rule30InverseSpatialPeriod (Period)

/-- **After an early gap of three rows the next gap is not six or seven rows.** -/
theorem gap_three {z : Int → Bool} {p K : Nat} (pos : 0 < p) (hK : K = 9 ∨ K = 10)
    (hper : Period (evol z 3) (2*p)) (hlift : Period z (4*p))
    (hgain : ¬ Period (evol z 2) (2*p)) (hz : ¬ Reset z) : Reset (evol z K) := by
  apply Classical.byContradiction
  intro clean
  rcases hK with rfl | rfl
  · exact no_pair pos (k:=4) rfl rfl rfl rfl (by decide) tab4_ok ⟨32, by decide, run9A⟩ ⟨74, by decide, run9B⟩
      ⟨1, 8, by decide⟩ hper hlift hgain hz clean
  · exact no_pair pos (k:=5) rfl rfl rfl rfl (by decide) tab5_ok ⟨38, by decide, run10A⟩ ⟨65, by decide, run10B⟩
      ⟨1, 6, by decide⟩ hper hlift hgain hz clean
end GapThree

namespace GapThree

open Rule30MarkedPeriods (visits trace)
open Rule30Realization (evol)
open Rule30InverseSpatialPeriod (Period)
open Rule30Jen (rule)
open Rule30ZeroBoundaryBarriers (evol_shift_all)
open Rule30FiniteBlackRuns (black_stays)
open Rule30NineStepQuadruple (packBits evolBits)

/-! ### The account

Doublings are counted with a small state: `gapOf k` is the gap between the last two doublings (6 for six
or more) and `ageOf k` the number of rows since the last one. State 0 has no doubling in the last five
rows. A table `pot` of numbers up to six pays one for each doubling and gets three for each change. -/

def gapOf (k : Nat) : Nat := [6, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6].getD k 0
def ageOf (k : Nat) : Nat := [99, 1, 2, 3, 4, 5, 6, 7, 1, 2, 3, 4, 5, 1, 2, 3, 4, 5, 1, 2, 3, 4, 5].getD k 0
/-- The next state after a row without a doubling. -/
def up (k : Nat) : Nat := [0, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 0, 14, 15, 16, 17, 0, 19, 20, 21, 22, 0].getD k 0
/-- The next state after a doubling, or 99 if a doubling is impossible. -/
def dn (k : Nat) : Nat := [18, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 99, 13, 99, 99, 99, 8, 13, 99, 99, 1, 8, 13].getD k 0

def classes : Nat := 0xb6db6db6db6db4f3cf3cf3cf3cf28a28a28a28a28924924924924938e38e38e38e3b2cb2cb2cb2cb2b2cb2cb2cb2cb2baebaebaebaeb5555555555555545145145145144d34d34d34d34d24924924924929a69a69a69a6996596596596596aaaaaaaaaaaaa9861861861861871c71c71c71c71b6db6db6db6db69a69a69a69a68d34d34d34d34d38e38e38e38e3934d34d34d34d341041041041040f3cf3cf3cf3cfa69a69a69a69a4d34d34d34d34d2082082082082186186186186184d34d34d34d34cb2cb2cb2cb2cb86186186186185965965965965928a28a28a28a28f3cf3cf3cf3cf9659659659659534d34d34d34d392492492492490d34d34d34d34d8e38e38e38e38db6db6db6db6db5555555555555545145145145144d34d34d34d34e28a28a28a28a2208208208208218618618618618baebaebaebaeb96596596596596a28a28a28a28a196596596596594d34d34d34d34cb2cb2cb2cb2cb82082082082080d34d34d34d34d9e79e79e79e79cf3cf3cf3cf3cf38e38e38e38e3934d34d34d34d39a69a69a69a699659659659659686186186186184924924924924930c30c30c30c31249249249249279e79e79e79e78a28a28a28a28a28a28a28a28a28924924924924969a69a69a69a68d34d34d34d34dc71c71c71c71c5e79e79e79e79ea28a28a28a28a145145145145144d34d34d34d34d24924924924928a28a28a28a2896596596596596aaaaaaaaaaaaa8f3cf3cf3cf3cf71c71c71c71c71b6db6db6db6db69a69a69a69a68d34d34d34d34d38e38e38e38e3934d34d34d34d341041041041040d34d34d34d34dc30c30c30c30c0d34d34d34d34d7df7df7df7df7df7df7df7df7df4d34d34d34d34cb2cb2cb2cb2cb79e79e79e79e7986186186186188a28a28a28a289b6db6db6db6db86186186186184924924924924938e38e38e38e3934d34d34d34d3410410410410409249249249249a28a28a28a28a196596596596594d34d34d34d34cb2cb2cb2cb2cb7df7df7df7df7d8618618618618aaaaaaaaaaaaaafbefbefbefbefbaebaebaebaeb945145145145144d34d34d34d34e28a28a28a28a2a69a69a69a69a4d34d34d34d34d7df7df7df7df7cc30c30c30c30c92492492492490d34d34d34d34d30c30c30c30c31249249249249296596596596594c30c30c30c30c8a28a28a28a28abaebaebaebaebb6db6db6db6db4f3cf3cf3cf3cf28a28a28a28a28924924924924938e38e38e38e38d34d34d34d34db2cb2cb2cb2cb2baebaebaebaeb5555555555555545145145145144d34d34d34d34d24924924924928a28a28a28a2896596596596596aaaaaaaaaaaaa9861861861861871c71c71c71c71b6db6db6db6db69a69a69a69a68d34d34d34d34d38e38e38e38e3934d34d34d34d341041041041040f3cf3cf3cf3cfa69a69a69a69a4d34d34d34d34d2082082082082186186186186184d34d34d34d34cb2cb2cb2cb2cb79e79e79e79e79965965965965928a28a28a28a28f3cf3cf3cf3cf96596596596594c30c30c30c30c92492492492490d34d34d34d34d8e38e38e38e38db6db6db6db6db5555555555555545145145145144d34d34d34d34e28a28a28a28a22082082082082186186186186185d75d75d75d75d6596596596596a28a28a28a28a196596596596594d34d34d34d34cb2cb2cb2cb2cb82082082082080d34d34d34d34d9e79e79e79e79cf3cf3cf3cf3cf38e38e38e38e3934d34d34d34d39a69a69a69a699659659659659686186186186184924924924924930c30c30c30c31249249249249228a28a28a28a28f3cf3cf3cf3cf96596596596594c30c30c30c30c92492492492490d34d34d34d34d8e38e38e38e38db6db6db6db6db5555555555555545145145145144d34d34d34d34e28a28a28a28a22082082082082186186186186185d75d75d75d75d659659659659671c71c71c71c71b6db6db6db6db86186186186184924924924924938e38e38e38e3934d34d34d34d341041041041040924924924924982082082082080d34d34d34d34d7df7df7df7df7d86186186186184d34d34d34d34cb2cb2cb2cb2cb79e79e79e79e79d75d75d75d75d71c71c71c71c71b6db6db6db6db69a69a69a69a68d34d34d34d34d38e38e38e38e3934d34d34d34d341041041041040f3cf3cf3cf3cf5555555555555596596596596594d34d34d34d34cb2cb2cb2cb2cb2082082082082186186186186185d75d75d75d75d65965965965965555555555555545145145145144d34d34d34d34d249249249249238e38e38e38e39145145145145141041041041040f3cf3cf3cf3cf38e38e38e38e38d34d34d34d34d30c30c30c30c30b2cb2cb2cb2cb28a28a28a28a2892492492492492082082082082071c61440c2040
def phis : Nat := 0x12002400480080000648dc8db8db6db6db9248e48dc8db8db6dc9237246e46dc6db6a36db6db6db6db6db6db6d36da6db4db6927248e491c91b91b6dc91b7236e36db6db4a46db8db71b6db6d252491c9239247246db9236e46dc8db8db6946db6db6db6db6db49a24944928924924009224a4494892892404db6db6db6db6db6d39237246e48dc8db6a249249249249248929248a4914922922495249249249239236dc24924920920120000b6926d24d24924912d24924924922922496db49b69369269248b6d24da49b49349225924924924920920005b6d36da6db4db49269249248a48948924a91b7236e36db6db6e36d26da4db49b4922e48dc91b91b71b6db89249249249149124a0000000000000000036db6db6db6db6d24c80010002000000002db69b6d36d26d249349229225224a2492536db6db6db69b6924c92492492492492492490090010000000016924d249a49249125924824804800800005244a44944924924949225244a489489242924924924924924925b64b6496492492496db65b64b64964924b6db6db65b64b64925b6db6db6db65b64936b6dd6dbadb75b649b6b6ed6ddadbb5b64db6b76d6edaddb5b66
def good : Nat := 0x2008000000000000000000100000000000000000000000004000000000000000000000100000000000000000040000000000000000000000000000000000004100000000000000000000000000000000000000000000000200000000020000000000000800000000800000000000000000000400000000100000000000000000000000001000000040000100000000000000000000000014000000000000000000000000000000000000100000000000000410000040000000000008000000000000000000000000000000800001000000000000000100000000000001000040040000000000000000000000000000008000030000000000000000040000000000000000000000000000010000000000000000000000000000040000000000000000000000000000000000000001000000000000400000000000000000000000002000000000000000800000000000000000000000000000000020000000000000000000000080000000000000000000000000300000000000000c000000000000000000000000000000000000000000100000014000820000004000c0000000000000000000000000000000000080000000000000003000000000000003c000000000000000000000000000000000000000000000000000000000000000400000000000000800003c0000000000000000400001000100000000080800400000000001000000000000000040000000000000000010000000000000000000000000000000000000000010038000480000000000000000000000000000000000000000000000000000000c00000003000000000000000000000000000000a00000080000000000080000000000000000000040004000400000000024300000010000004000000000000040040000000000040000000000000430000d1000000000000000000000003000000000100000000000080000000000000040000000000000c400010430000000000000000000000000000008200030000000000000000003c00000040000000000000000000000000000000000800000020000000000000008000000000000000000000000800000000000000280008008000000000000000000000c000000400400003000800000000000000000000000000000000000000000000000000002000040000000000000000000000000000001000003c00000000000000000000000000000000000000004000c000000c0000000004003204300000000000000000000000000002000000000000003c08800c000000000208000000800004000800000c00000000200c20000000000000000000000000040040000000000000034000c00c0000000000000004000004000000000000000000410000000000000000000000000000000004000000000000000000c000003800000000000000000000400004000000000400000000000410000000000000000000000000030000000000000000040000008038000000000000000010000000040000000000000000000000000420000000000000010000000040000000000000000000000000410000000000000010000000040000000000000000000000000401000000000000010000000040000000000000000000000000400100000000000010000000040000000000000000000000000400010000000000010000000040000000000000000000000000400001000000000010000000040000000000000000000000000400000100000000010000000040000000000000000000000000400000010

def cls (q : Nat) : Nat := (classes >>> (6*q)) % 64
def phi (c k : Nat) : Nat := (phis >>> (3*(23*c+k))) % 8
def pot (q k : Nat) : Nat := phi (cls q) k

/-- A visible reset in the eight cells `r`, the column being constant for `a` rows. -/
def visible (r a : Nat) : Bool :=
  (List.range 6).any (fun i => (r >>> i) % 8 == 2) || (List.range 3).any (fun i => (r >>> i) % 64 == 30) ||
    (r == 0 && a == 8)

/-- Eight cells one row later, from nine cells and the new cell of the column. -/
def newRow (w : Nat) (e : Bool) : Nat := 2 * (evolBits w &&& 127) + e.toNat
def newAge (w a : Nat) (e : Bool) : Nat := if w.testBit 0 = e then min (a+1) 8 else 0
def code (x y : Nat) (c v : Bool) : Nat := (x*51+y)*4+2*c.toNat+v.toNat

set_option maxRecDepth 100000 in
theorem moves_ok : (List.range 512).all (fun w => [false, true].all fun e => (List.range 9).all fun a =>
    let r := newRow w e
    let b := newAge w a e
    let x := cls (w % 256 * 9 + a)
    let y := cls (r * 9 + b)
    decide (x < 51) && decide (y < 51) && good.testBit (code x y (w.testBit 0 != e) (visible r b))) = true := by
  decide +kernel

def pays (x y : Nat) (c v : Bool) (k : Nat) : Bool :=
  decide (phi y (up k) ≤ phi x k + 3*c.toNat) &&
    (v || decide (23 ≤ dn k) || decide (phi y (dn k) + 1 ≤ phi x k + 3*c.toNat))

set_option maxRecDepth 100000 in
theorem good_ok : (List.range 51).all (fun x => (List.range 51).all fun y => [false, true].all fun c =>
    [false, true].all fun v => !good.testBit (code x y c v) || (List.range 23).all (pays x y c v)) = true := by
  decide +kernel

theorem start_ok : (List.range 256).all (fun r => decide (pot (r*9+0) 0 ≤ 6)) = true := by decide +kernel

theorem table_ok : (List.range 23).all (fun k => decide (k = 0) || (
    ((decide (up k = 0) && decide (5 ≤ ageOf k)) ||
      (decide (up k ≠ 0) && decide (gapOf (up k) = gapOf k) && decide (ageOf (up k) = ageOf k + 1))) &&
    ((decide (23 ≤ dn k) && (decide (ageOf k < 3) || (decide (gapOf k ≠ 6) && decide (gapOf k + ageOf k ≤ 8)) ||
        (decide (gapOf k = 3) && (decide (ageOf k = 6) || decide (ageOf k = 7))))) ||
      (decide (dn k < 23) && decide (dn k ≠ 0) && decide (ageOf (dn k) = 1) &&
        (decide (gapOf (dn k) = 6) || decide (gapOf (dn k) = ageOf k)))) &&
    decide (1 ≤ ageOf k) && decide (1 ≤ gapOf k) && decide (up k < 23))) = true := by decide +kernel

theorem move {w a k : Nat} {e : Bool} (hw : w < 512) (ha : a < 9) (hk : k < 23) :
    pot (newRow w e * 9 + newAge w a e) (up k) ≤ pot (w % 256 * 9 + a) k + 3*(w.testBit 0 != e).toNat ∧
    (visible (newRow w e) (newAge w a e) = false → dn k < 23 →
      pot (newRow w e * 9 + newAge w a e) (dn k) + 1 ≤ pot (w % 256 * 9 + a) k + 3*(w.testBit 0 != e).toNat) := by
  have m := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp moves_ok w
    (List.mem_range.mpr hw)) e (by cases e <;> simp)) a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at m
  obtain ⟨⟨hx, hy⟩, m⟩ := m
  unfold pot
  generalize cls (w % 256 * 9 + a) = x at *
  generalize cls (newRow w e * 9 + newAge w a e) = y at *
  generalize visible (newRow w e) (newAge w a e) = v at *
  generalize (w.testBit 0 != e) = c at *
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp good_ok x
    (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)) c (by cases c <;> simp)) v (by cases v <;> simp)
  rw [m, Bool.not_true, Bool.false_or] at g
  have p := List.all_eq_true.mp g k (List.mem_range.mpr hk)
  simp only [pays, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at p
  refine ⟨p.1, fun hv hd => ?_⟩
  rcases p.2 with (p | p) | p
  · rw [hv] at p; contradiction
  · omega
  · exact p

/-! ### What the state says about the doublings -/

def Truth (D : Nat → Prop) (t k : Nat) : Prop :=
  (k = 0 ∧ ∀ s, s < t → t < s+6 → ¬ D s) ∨
  (k ≠ 0 ∧ ageOf k ≤ t ∧ D (t - ageOf k) ∧ (∀ s, t - ageOf k < s → s < t → ¬ D s) ∧
    (gapOf k = 6 ∨ (gapOf k + ageOf k ≤ t ∧ D (t - ageOf k - gapOf k) ∧
      ∀ s, t - ageOf k - gapOf k < s → s < t - ageOf k → ¬ D s)))

section
variable {D : Nat → Prop}

theorem table {k : Nat} (hk : k < 23) (h0 : k ≠ 0) :
    ((up k = 0 ∧ 5 ≤ ageOf k) ∨ (up k ≠ 0 ∧ gapOf (up k) = gapOf k ∧ ageOf (up k) = ageOf k + 1)) ∧
    ((23 ≤ dn k ∧ (ageOf k < 3 ∨ (gapOf k ≠ 6 ∧ gapOf k + ageOf k ≤ 8) ∨
        (gapOf k = 3 ∧ (ageOf k = 6 ∨ ageOf k = 7)))) ∨
      (dn k < 23 ∧ dn k ≠ 0 ∧ ageOf (dn k) = 1 ∧ (gapOf (dn k) = 6 ∨ gapOf (dn k) = ageOf k))) ∧
    1 ≤ ageOf k ∧ 1 ≤ gapOf k ∧ up k < 23 := by
  have h := List.all_eq_true.mp table_ok k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
  · exact absurd h h0
  · refine ⟨?_, ?_, c, d, e⟩
    · rcases a with a | ⟨⟨a, b⟩, c⟩
      · exact Or.inl a
      · exact Or.inr ⟨a, b, c⟩
    · rcases b with ⟨a, (b | b) | b⟩ | ⟨⟨⟨a, b⟩, c⟩, d⟩
      · exact Or.inl ⟨a, Or.inl b⟩
      · exact Or.inl ⟨a, Or.inr (Or.inl b)⟩
      · exact Or.inl ⟨a, Or.inr (Or.inr b)⟩
      · exact Or.inr ⟨a, b, c, d⟩

theorem up_true {t k : Nat} (hk : k < 23) (h : Truth D t k) (no : ¬ D t) :
    up k < 23 ∧ Truth D (t+1) (up k) := by
  rcases h with ⟨rfl, h⟩ | ⟨h0, h1, h2, h3, h4⟩
  · refine ⟨by decide, Or.inl ⟨by decide, fun s a b => ?_⟩⟩
    by_cases e : s = t
    · rwa [e]
    · exact h s (by omega) (by omega)
  · obtain ⟨a, _, age, gap, u⟩ := table hk h0
    refine ⟨u, ?_⟩
    have none : ∀ s, t - ageOf k < s → s < t+1 → ¬ D s := fun s a b => by
      by_cases e : s = t
      · rwa [e]
      · exact h3 s a (by omega)
    rcases a with ⟨a, b⟩ | ⟨a, b, c⟩
    · exact Or.inl ⟨a, fun s x y => none s (by omega) x⟩
    · refine Or.inr ⟨a, by omega, ?_, ?_, ?_⟩
      · rwa [c, show t+1-(ageOf k+1) = t - ageOf k by omega]
      · rw [c, show t+1-(ageOf k+1) = t - ageOf k by omega]; exact none
      · rw [b, c, show t+1-(ageOf k+1) = t - ageOf k by omega,
          show gapOf k + (ageOf k + 1) = gapOf k + ageOf k + 1 by omega]
        exact h4.imp id fun h => ⟨by omega, h.2⟩

theorem dn_true (H3 : ∀ s t, D s → D t → s < t → s+3 ≤ t)
    (H9 : ∀ r s t, D r → D s → D t → r < s → s < t → r+9 ≤ t)
    (H37 : ∀ r t, D r → D (r+3) → D t → (∀ s, r+3 < s → s < t → ¬ D s) → t ≠ r+9 ∧ t ≠ r+10)
    {t k : Nat} (hk : k < 23) (h : Truth D t k) (yes : D t) :
    dn k < 23 ∧ Truth D (t+1) (dn k) := by
  rcases h with ⟨rfl, h⟩ | ⟨h0, h1, h2, h3, h4⟩
  · refine ⟨by decide, Or.inr ⟨by decide, ?_, ?_, ?_, Or.inl (by decide)⟩⟩
    · rw [show ageOf (dn 0) = 1 by decide]; omega
    · rwa [show ageOf (dn 0) = 1 by decide, Nat.add_sub_cancel]
    · rw [show ageOf (dn 0) = 1 by decide]; exact fun s a b => by omega
  · obtain ⟨_, b, age, gap, _⟩ := table hk h0
    rcases b with ⟨_, b⟩ | ⟨a, b, c, d⟩
    · exfalso
      rcases b with b | ⟨n, b⟩ | ⟨n, b⟩
      · have := H3 _ _ h2 yes (by omega); omega
      · rcases h4 with h | ⟨h4, h5, h6⟩
        · exact n h
        · have := H9 _ _ _ h5 h2 yes (by omega) (by omega); omega
      · rcases h4 with h | ⟨h4, h5, h6⟩
        · omega
        · have := H37 _ t h5 (by rwa [show t - ageOf k - gapOf k + 3 = t - ageOf k by omega]) yes
            (fun s x y => h3 s (by omega) y)
          omega
    · refine ⟨a, Or.inr ⟨b, by omega, ?_, ?_, ?_⟩⟩
      · rwa [c, Nat.add_sub_cancel]
      · rw [c]; exact fun s a b => by omega
      · rw [c, Nat.add_sub_cancel]
        rcases d with d | d
        · exact Or.inl d
        · right; rw [d]; exact ⟨by omega, h2, h3⟩
end

/-! ### The window -/

theorem two_push (y : Int → Bool) : packBits y 0 8 = 2 * packBits y 1 7 + (y 0).toNat := by
  apply Nat.eq_of_testBit_eq
  intro j
  cases j with
  | zero => rw [push_zero, testBit_packBits _ _ _ _ (by decide)]; rfl
  | succ j =>
    rw [push_succ]
    by_cases h : j < 7
    · rw [testBit_packBits _ _ _ _ (by omega), testBit_packBits _ _ _ _ h]; congr 1; omega
    · rw [testBit_packBits_ge _ _ _ _ (by omega), testBit_packBits_ge _ _ _ _ (by omega)]

theorem window (y : Int → Bool) (t : Nat) :
    packBits (evol y (t+1)) 0 8 = newRow (packBits (evol y t) 0 9) (trace y (t+1)) := by
  have a := packBits_evol_one (evol y t) 0 7
  rw [Rule30VacuumGapPeriodLocks.evol_add] at a
  rw [two_push, newRow]
  exact congrArg (fun v => 2 * v + (trace y (t+1)).toNat) a.symm

theorem narrow (y : Int → Bool) : packBits y 0 9 % 256 = packBits y 0 8 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [show packBits y 0 9 % 256 = packBits y 0 9 % 2^8 from rfl, Nat.testBit_mod_two_pow]
  by_cases h : j < 8
  · rw [testBit_packBits _ _ _ _ (by omega), testBit_packBits _ _ _ _ h]; simp [h]
  · rw [testBit_packBits_ge y 0 8 j (by omega)]; simp [h]

theorem white_wait {x : Int → Bool} {q : Nat} (pos : 0 < q) (per : Period x q) (on : ∃ j, x j = true)
    (white : ∀ r, r ≤ 8 → evol x r 0 = false) (empty : ∀ i : Nat, i < 8 → evol x 8 (i:Int) = false) :
    Reset (evol x 8) := by
  obtain ⟨b, hb, _, hit, first⟩ := first_east pos per on (white 0 (by decide))
  obtain ⟨a, rfl⟩ : ∃ a, b = a+1 := ⟨b-1, by omega⟩
  have late : 7 ≤ a := by
    apply Nat.le_of_not_lt
    intro small
    have arrival := arrive (by omega) hit first (fun r hr => white r (by omega))
    rw [show a+1-1 = a by omega] at arrival
    have stays := black_stays x 0 a (8-a) (fun i hi => white _ (by omega)) arrival (8-a) (Nat.le_refl _)
    rw [show a+(8-a) = 8 by omega] at stays
    have e := empty 1 (by decide)
    exact absurd (stays.symm.trans e) (by decide)
  exact white_resets hit first white (by omega)

theorem visible_reset {y : Int → Bool} {q t a : Nat} (pos : 0 < q) (per : Period y q)
    (on : ∀ s, s ≤ t → ∃ j, evol y s j = true) (age : a ≤ t) (still : ∀ i, i ≤ a → trace y (t-i) = trace y t)
    (h : visible (packBits (evol y t) 0 8) a = true) : Reset (evol y t) := by
  have bit : ∀ j, j < 8 → (packBits (evol y t) 0 8).testBit j = evol y t (j:Int) := fun j hj => by
    rw [testBit_packBits _ _ _ _ hj]; congr 1; omega
  generalize packBits (evol y t) 0 8 = r at *
  simp only [visible, Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with (⟨i, hi, e⟩ | ⟨i, hi, e⟩) | ⟨rfl, rfl⟩
  · have g : ∀ j : Nat, j < 3 → evol y t ((i:Int)+(j:Int)) = (2:Nat).testBit j := fun j hj => by
      rw [← e, show 8 = 2^3 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, bit _ (by omega)]
      simp [hj]
    exact ⟨i, by simpa using g 0 (by decide), Or.inl ⟨g 1 (by decide), g 2 (by decide)⟩⟩
  · have g : ∀ j : Nat, j < 6 → evol y t ((i:Int)+(j:Int)) = (30:Nat).testBit j := fun j hj => by
      rw [← e, show 64 = 2^6 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, bit _ (by omega)]
      simp [hj]
    exact ⟨i, by simpa using g 0 (by decide), Or.inr ⟨g 1 (by decide), g 2 (by decide), g 3 (by decide),
      g 4 (by decide), g 5 (by decide)⟩⟩
  · have w : trace y t = false := by have := bit 0 (by decide); rw [Nat.zero_testBit] at this; exact this.symm
    have r := white_wait (x := evol y (t-8)) pos (evol_shift_all per _) (on _ (by omega))
      (fun r hr => by
        rw [Rule30VacuumGapPeriodLocks.evol_add]
        have := still (8-r) (by omega)
        rw [show t-(8-r) = t-8+r by omega] at this
        exact this.trans w)
      (fun i hi => by
        rw [Rule30VacuumGapPeriodLocks.evol_add, show t-8+8 = t by omega, ← bit i hi]; simp)
    rwa [Rule30VacuumGapPeriodLocks.evol_add, show t-8+8 = t by omega] at r

/-! ### Three doublings for each change -/

theorem per_mono {z : Int → Bool} {p a b : Nat} (h : Period z (2^a*p)) (le : a ≤ b) : Period z (2^b*p) := by
  have := mul_per h (2^(b-a))
  rwa [← Nat.mul_assoc, ← Nat.pow_add, show b-a+a = b by omega] at this

section
variable {y : Int → Bool} {h q : Nat} (black : evol y h = fun _ => true)
  (base : Period (evol y (h-1)) 3)
include black base

/-- **The account.** Going back from row `c` to row 0 costs at most three doublings for each change
of the column, and six more. -/
theorem account {g : Nat → Bool} (cover : Covers (trace y) g h) (pos : 0 < q) (per : Period y q)
    {c : Nat} (fit : c+10 ≤ h) : Cost y (3 * visits g c + 6) 0 c := by
  intro p hp hper
  let P : Nat → Nat → Prop := fun t e => Period (evol y t) (2^e*p)
  -- exact exponents
  have some' : ∀ d, d ≤ c → ∃ e, P (c-d) e := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨0, by simpa [P] using hper⟩
    | succ d ih =>
      intro hd
      obtain ⟨e, he⟩ := ih (by omega)
      have := Cost.three black base (d:=1) (u:=c-(d+1)) (by decide) (by omega) (2^e*p)
        (Nat.mul_pos (Nat.two_pow_pos _) hp) (by rwa [show c-(d+1)+1 = c-d by omega])
      exact ⟨1+e, by show Period _ _; rwa [Nat.pow_add, Nat.mul_assoc]⟩
  have least : ∀ t, ∃ e, t ≤ c → P t e ∧ ∀ e', P t e' → e ≤ e' := by
    intro t
    by_cases ht : t ≤ c
    · obtain ⟨e, he⟩ := some' (c-t) (by omega)
      rw [show c-(c-t) = t by omega] at he
      induction e using Nat.strongRecOn with
      | _ e ih =>
        by_cases s : ∃ e', e' < e ∧ P t e'
        · obtain ⟨e', a, b⟩ := s; exact ih e' a b
        · exact ⟨e, fun _ => ⟨he, fun e' h => Nat.le_of_not_lt fun l => s ⟨e', l, h⟩⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  obtain ⟨E, hE⟩ := Classical.axiomOfChoice least
  have hE : ∀ t, t ≤ c → P t (E t) ∧ ∀ e', P t e' → E t ≤ e' := hE
  have fall : ∀ s t, s ≤ t → t ≤ c → E t ≤ E s := fun s t a b => by
    refine (hE t b).2 _ ?_
    have := evol_shift_all (hE s (by omega)).1 (t-s)
    rwa [Rule30VacuumGapPeriodLocks.evol_add, show s+(t-s) = t by omega] at this
  have rise : ∀ d s t, s ≤ t → t ≤ c → Cost y d s t → E s ≤ d + E t := fun d s t a b k => by
    refine (hE s (by omega)).2 _ ?_
    show Period _ _
    rw [Nat.pow_add, Nat.mul_assoc]
    exact k _ (Nat.mul_pos (Nat.two_pow_pos _) hp) (hE t b).1
  let D : Nat → Prop := fun t => t < c ∧ E t ≠ E (t+1)
  have dbl : ∀ t, D t → E t = E (t+1) + 1 := fun t ht => by
    have a := fall t (t+1) (by omega) ht.1
    have b := rise 1 t (t+1) (by omega) ht.1 (Cost.three black base (by decide) (by have := ht.1; omega))
    have := ht.2
    omega
  have noreset : ∀ t, D t → ¬ Reset (evol y (t+1)) := fun t ht r => by
    have a := dbl t ht
    have := (hE t (by have := ht.1; omega)).2 (E (t+1)) (reset_keeps (Nat.mul_pos (Nat.two_pow_pos _) hp)
      (by rw [Rule30VacuumGapPeriodLocks.evol_add]; exact (hE (t+1) ht.1).1)
      (by rw [Rule30VacuumGapPeriodLocks.evol_add]; exact r))
    omega
  have H3 : ∀ s t, D s → D t → s < t → s+3 ≤ t := fun s t hs ht l => by
    apply Nat.le_of_not_lt
    intro n
    have a := dbl s hs; have b := dbl t ht
    have f := fall (s+1) t (by omega) (by have := ht.1; omega)
    have tc := ht.1
    have r := rise 1 s (s+(t+1-s)) (by omega) (by omega) (Cost.three black base (by omega) (by omega))
    rw [show s+(t+1-s) = t+1 by omega] at r
    omega
  have H9 : ∀ r s t, D r → D s → D t → r < s → s < t → r+9 ≤ t := fun r s t hr hs ht l l' => by
    apply Nat.le_of_not_lt
    intro n
    have a := dbl r hr; have b := dbl s hs; have c' := dbl t ht
    have tc := ht.1
    have f := fall (r+1) s (by omega) (by omega)
    have f' := fall (s+1) t (by omega) (by omega)
    have k := rise 2 r (r+(t+1-r)) (by omega) (by omega) (Cost.nine black base (by omega) (by omega))
    rw [show r+(t+1-r) = t+1 by omega] at k
    omega
  have flat : ∀ n s, s+n ≤ c → (∀ u, s ≤ u → u < s+n → ¬ D u) → E s = E (s+n) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ => rfl
    | succ n ih =>
      intro s a b
      rw [ih s (by omega) fun u x y => b u x (by omega)]
      apply Classical.byContradiction
      intro ne
      exact b (s+n) (by omega) (by omega) ⟨by omega, ne⟩
  have H37 : ∀ r t, D r → D (r+3) → D t → (∀ s, r+3 < s → s < t → ¬ D s) → t ≠ r+9 ∧ t ≠ r+10 := by
    intro r t hr hs ht none
    have tc := ht.1
    have core : ∀ K, (K = 9 ∨ K = 10) → t ≠ r+K := fun K hK e => by
      have a := dbl (r+3) hs
      have b := dbl t ht
      have f := flat (t-(r+4)) (r+4) (by omega) fun u x y => none u (by omega) (by omega)
      rw [show r+4+(t-(r+4)) = t by omega] at f
      have f' := flat 2 (r+1) (by omega) fun u x y du => by
        have := H3 _ _ hr du (by omega); omega
      rw [show r+3+1 = r+4 by omega, f, b] at a
      rw [show r+1+2 = r+3 by omega, a] at f'
      have z := gap_three (z := evol y (r+1)) (p := 2^(E (t+1))*p) (Nat.mul_pos (Nat.two_pow_pos _) hp) hK
        (by
          rw [Rule30VacuumGapPeriodLocks.evol_add, show r+1+3 = r+4 by omega]
          have := (hE (r+4) (by omega)).1
          rw [f, b] at this
          rwa [← Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ])
        (by
          have := (hE (r+1) (by omega)).1
          rw [f'] at this
          rwa [← Nat.mul_assoc, show 4 * 2^(E (t+1)) = 2^(E (t+1)+1+1) by rw [Nat.pow_succ, Nat.pow_succ]; omega])
        (by
          rw [Rule30VacuumGapPeriodLocks.evol_add, show r+1+2 = r+3 by omega, ← Nat.mul_assoc, Nat.mul_comm 2, ← Nat.pow_succ]
          intro bad
          have := (hE (r+3) (by omega)).2 _ bad
          omega)
        (noreset r hr)
      rw [Rule30VacuumGapPeriodLocks.evol_add, show r+1+K = t+1 by omega] at z
      exact noreset t ht z
    exact ⟨core 9 (Or.inl rfl), core 10 (Or.inr rfl)⟩
  -- the invariant
  have inv : ∀ t, t ≤ c → ∃ k a, k < 23 ∧ a < 9 ∧ Truth D t k ∧ a ≤ t ∧
      (∀ i, i ≤ a → trace y (t-i) = trace y t) ∧
      E 0 + pot (packBits (evol y t) 0 8 * 9 + a) k ≤ E t + 6 + 3 * visits g t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0, 0, by decide, by decide, Or.inl ⟨rfl, fun s h => by omega⟩, Nat.le_refl _,
        fun i hi => by rw [show i = 0 by omega], ?_⟩
      have := of_decide_eq_true (List.all_eq_true.mp start_ok _ (List.mem_range.mpr (packBits_lt (evol y 0) 0 8)))
      omega
    | succ t ih =>
      intro ht
      obtain ⟨k, a, hk, ha, tr, age, still, sum⟩ := ih (by omega)
      have w9 : packBits (evol y t) 0 9 < 512 := packBits_lt _ _ _
      have bit0 : (packBits (evol y t) 0 9).testBit 0 = trace y t := by
        rw [testBit_packBits _ _ _ _ (by decide)]; rfl
      have m := move (e := trace y (t+1)) w9 ha hk
      rw [← window, narrow, bit0] at m
      have v := visits_step g t
      have ch : (trace y t != trace y (t+1)).toNat ≤ if g t = true then 1 else 0 := by
        cases b : g t
        · rw [cover t (by omega) b]; simp
        · cases (trace y t != trace y (t+1)) <;> simp
      generalize hb : newAge (packBits (evol y t) 0 9) a (trace y (t+1)) = b at m
      rw [newAge, bit0] at hb
      have age' : b < 9 ∧ b ≤ t+1 ∧ ∀ i, i ≤ b → trace y (t+1-i) = trace y (t+1) := by
        by_cases e : trace y t = trace y (t+1)
        · rw [ite_eq_left e] at hb
          refine ⟨by omega, by omega, fun i hi => ?_⟩
          cases i with
          | zero => rfl
          | succ i => rw [show t+1-(i+1) = t-i by omega, still i (by omega), e]
        · rw [ite_eq_right e] at hb
          exact ⟨by omega, by omega, fun i hi => by rw [show i = 0 by omega]; rfl⟩
      by_cases d : D t
      · obtain ⟨k', tr'⟩ := dn_true H3 H9 H37 hk tr d
        have hidden : visible (packBits (evol y (t+1)) 0 8) b = false := by
          apply Bool.eq_false_iff.mpr
          intro vis
          exact noreset t d (visible_reset pos per (fun s hs => has_black (reaches black (by omega)))
            age'.2.1 age'.2.2 vis)
        have m := m.2 hidden k'
        have e := dbl t d
        exact ⟨_, b, k', age'.1, tr', age'.2.1, age'.2.2, by omega⟩
      · obtain ⟨k', tr'⟩ := up_true hk tr d
        have e : E t = E (t+1) := Classical.byContradiction fun n => d ⟨by omega, n⟩
        exact ⟨_, b, k', age'.1, tr', age'.2.1, age'.2.2, by have := m.1; omega⟩
  obtain ⟨k, a, _, _, _, _, _, sum⟩ := inv c (Nat.le_refl _)
  have zero : E c ≤ 0 := (hE c (Nat.le_refl _)).2 0 (by simpa [P] using hper)
  exact per_mono (hE 0 (Nat.zero_le _)).1 (by omega)
end
end GapThree

open Rule30MarkedPeriods (visits trace)
open Rule30Realization (evol)
open Rule30InverseSpatialPeriod (Period period_predecessor)
open Rule30InverseDoublingPause (IsolatedBlack marker_preserves_period)
open Rule30VacuumGapPeriodLocks
open Rule30FiniteBlackRuns (black_shield nine_black black_stays)
open Rule30Jen (rule)
open Rule30PeriodicPreimageDepth (modulo_read whites_forever)
open Rule30MarkedPeriods.Rule30WhiteEpisode (white_bound)
open Rule30ZeroBoundaryBarriers (evol_shift_all)

/-- Upper bounds on an ancestor's spatial period, observation time and
final slab radius, as functions of a proposed budget of marks. -/
def modulus (k : Nat) := 96 * 2 ^ (3*k+6)
def horizon (k : Nat) := (k+1) * (10 * modulus k + 30)
def radius (k : Nat) := 2 * modulus k * horizon k + 4 * modulus k

private theorem modulus_min (k : Nat) : 3 ≤ modulus k := by
  have h := Nat.two_pow_pos (3*k+6)
  unfold modulus
  omega

private theorem small_period {x : Int → Bool} {h q k : Nat} {g : Nat → Bool}
    (cover : Covers (trace x) g h) (pos : 0 < q)
    (per : Period x q) (black : evol x h = fun _ => true) (age : 0 < h)
    (base : Period (evol x (h-1)) 3)
    (few : visits g h ≤ k) :
    ∃ p : Nat, 0 < p ∧ p ≤ modulus k ∧ Period x p := by
  by_cases small : h < 11
  · refine ⟨3 * 2 ^ ((h-1+1)/2), Nat.mul_pos (by decide) (Nat.two_pow_pos _), ?_, by
      simpa [evol] using last_rows black base (h-1) (by omega)⟩
    have h1 : 2 ^ ((h-1+1)/2) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 := Nat.two_pow_pos (3*k+6)
    unfold modulus
    omega
  have cost := GapThree.account black base cover pos per (c:=h-10) (by omega)
  have start := last_rows black base 9 (by omega)
  rw [show h-1-9 = h-10 by omega] at start
  have fin := cost _ (by decide) start
  refine ⟨_, Nat.mul_pos (Nat.two_pow_pos _) (by decide), ?_, fin⟩
  have v := visits_mono g (show h-10 ≤ h by omega)
  have h1 : 2 ^ (3 * visits g (h-10) + 6) ≤ 2 ^ (3*k+6) := Nat.pow_le_pow_right (by decide) (by omega)
  show 2 ^ (3 * visits g (h-10) + 6) * (3 * 2^((9+1)/2)) ≤ 96 * 2 ^ (3*k+6)
  rw [show 3 * 2^((9+1)/2) = 96 by decide]
  omega

private theorem many_visits {x : Int → Bool} {h p k : Nat} {g : Nat → Bool}
    (cover : Covers (trace x) g h) (pos : 0 < p)
    (per : Period x p) (black : evol x h = fun _ => true) (cap : p ≤ modulus k) :
    ∀ n : Nat, n * (10 * modulus k + 30) ≤ h →
      n ≤ visits g (n * (10 * modulus k + 30)) := by
  let D := 10 * modulus k + 30
  intro n
  induction n with
  | zero => exact fun _ => Nat.zero_le _
  | succ n ih =>
    rw [Nat.succ_mul]
    intro fit
    have prev := ih (by omega)
    apply Nat.le_of_not_gt
    intro bad
    have clear := visits_clear g (a:=n*D) (b:=n*D+D) (by dsimp [D]; omega)
    have final := reaches black (s:=n*D) (by dsimp [D]; omega)
    have still := quiet cover (a:=n*D) (n:=D) (by dsimp [D]; omega)
      (fun u hu => clear _ (by omega) (by omega))
    have lim := constant_bound (x:=evol x (n*D)) (L:=D) (b:=trace x (n*D)) pos
      (evol_shift_all per _) (by dsimp [D]; omega) final
      (fun s hs => by rw [evol_add]; exact still s hs)
    dsimp [D] at lim
    omega

/-! The one-sided versions of the Kit's finite periodic lifts.
We only need the west endpoint at zero. Direct use of the inverse-window
lemma keeps the dependency list small. -/

open Rule30InverseSpatialPeriod (period_predecessor_window)

theorem three (x : Int → Bool) (j : Int)
    (out : ∀ i : Int, j+1 ≤ i → i ≤ j+3 → evol x 1 i = true) : x (j+3) = x j := by
  have a := out (j+1) (by omega) (by omega)
  have b := out (j+2) (by omega) (by omega)
  have c := out (j+3) (by omega) (by omega)
  rw [evol, show j+1-1 = j by omega, show j+1+1 = j+2 by omega] at a
  rw [evol, show j+2-1 = j+1 by omega, show j+2+1 = j+3 by omega] at b
  rw [evol, show j+3-1 = j+2 by omega, show j+3+1 = j+4 by omega] at c
  exact (by decide : ∀ u v w s t : Bool, Rule30Jen.rule u v w = true →
    Rule30Jen.rule v w s = true → Rule30Jen.rule w s t = true → s = u) _ _ _ _ _ a b c

theorem last_period {x : Int → Bool} {h : Nat} (age : 0 < h)
    (black : evol x h = fun _ => true) : Period (evol x (h-1)) 3 := by
  intro j
  exact three _ j (fun i _ _ => by rw [evol_add, show h-1+1=h by omega, black])

theorem extend_row (x y : Int → Bool) {r : Int} {p : Nat} (pos : 0 < p)
    (room : (p:Int) ≤ r) (per : Period y p)
    (same : ∀ j : Int, 0 ≤ j → j ≤ r → evol x 1 j = y j)
    (pre : ∀ j : Int, -1 ≤ j → j + p ≤ r → x (j+p) = x j) :
    ∃ z : Int → Bool, Period z p ∧ evol z 1 = y ∧
        ∀ j : Int, 0 ≤ j → j ≤ r → x j = z j := by
  let z := fun i : Int => x ((i+1) % p - 1)
  have pz : Period z p := by
    intro i
    dsimp [z]
    rw [show i+(p:Int)+1 = i+1+(p:Int) by omega, Int.add_emod_right]
  have matchAll : ∀ n : Nat, ∀ i : Int, i+1 = n → i ≤ r → x i = z i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i val hi
      by_cases low : i+1 < p
      · dsimp [z]
        rw [Int.emod_eq_of_lt (by omega) low, Int.add_sub_cancel]
      · have e := pre (i-p) (by omega) (by omega)
        have v := pz (i-p)
        rw [Int.sub_add_cancel] at e v
        rw [e, v]
        exact ih (n-p) (by omega) _ (by omega) (by omega)
  have agree (i : Int) (lo : -1 ≤ i) (hi : i ≤ r) : x i = z i :=
    matchAll (i+1).toNat _ (by omega) hi
  refine ⟨z, pz, ?_, fun j lo hi => agree _ (by omega) hi⟩
  have pe : Period (evol z 1) p := evol_shift_all pz 1
  funext j
  have lo := Int.emod_nonneg j (by omega : (p:Int) ≠ 0)
  have hi := Int.emod_lt_of_pos j (by omega : 0 < (p:Int))
  rw [modulo_read pe j, modulo_read per j, ← same _ lo (by omega)]
  simp only [evol]
  rw [agree (_-1) (by omega) (by omega), agree _ (by omega) (by omega),
    agree (_+1) (by omega) (by omega)]

theorem lift_black (x : Int → Bool) {r : Int} (room : 3 ≤ r)
    (black : ∀ j : Int, 0 ≤ j → j ≤ r → evol x 1 j = true) :
    ∃ z : Int → Bool, Period z 3 ∧ evol z 1 = (fun _ => true) ∧
        ∀ j : Int, 0 ≤ j → j ≤ r → x j = z j :=
  extend_row x _ (by decide) room (fun _ => rfl) black
    (fun j lo hi => three x j (fun i a b => black _ (by omega) (by omega)))

theorem lift_mixed (x y : Int → Bool) {r : Int} {p : Nat}
    (pos : 0 < p) (room : 4*(p:Int) ≤ r) (per : Period y p) (white : ∃ i, y i = false)
    (same : ∀ j : Int, 0 ≤ j → j ≤ r → evol x 1 j = y j) :
    ∃ z : Int → Bool, Period z (2*p) ∧ evol z 1 = y ∧
        ∀ j : Int, 0 ≤ j → j ≤ r-2*(p:Int) → x j = z j := by
  obtain ⟨i,hi⟩ := white
  let m := r-2*(p:Int) - ((r-2*(p:Int)-i) % (p:Int))
  have bound : r-3*(p:Int) < m ∧ m ≤ r-2*(p:Int) := by
    have lo := Int.emod_nonneg (r-2*(p:Int)-i) (by omega : (p:Int) ≠ 0)
    have up := Int.emod_lt_of_pos (r-2*(p:Int)-i) (by omega : 0 < (p:Int))
    dsimp [m]
    omega
  have atM : evol x 1 m = false := by
    have id : m = i + ((r-2*(p:Int)-i) / (p:Int)) * (p:Int) := by
      have eq := Int.emod_add_ediv_mul (r-2*(p:Int)-i) (p:Int)
      dsimp [m]
      omega
    rw [same _ (by omega) (by omega), id, Rule30PeriodicPreimageDepth.shift_int per, hi]
  have equal (j : Int) (lo : -1 < j) (hi : j ≤ m+p) :
      evol x 1 (j+p) = evol x 1 j := by
    rw [same _ (by omega) (by omega), same _ (by omega) (by omega), per]
  have doubled : Period y (2*p) := by
    intro j
    rw [show j + ((2*p:Nat):Int) = j + (p:Int) + (p:Int) by omega, per, per]
  apply extend_row x y (by omega) (by omega) doubled (fun j a b => same _ a (by omega))
  intro j a b
  rw [show j + ((2*p:Nat):Int) = j + 2*(p:Int) by omega]
  exact period_predecessor_window pos equal atM _ a (by omega)

theorem inherit_cover {f v g : Nat → Bool} {a h : Nat}
    (cover : Covers f g (a+h)) (same : ∀ u, u < h → f (a+u) = v u) :
    Covers v (fun u => g (a+u)) h := by
  intro u fit l
  rw [← same u (by omega), ← same (u+1) fit, ← Nat.add_assoc]
  exact cover _ (by omega) l

private theorem history_cap {x y : Int → Bool} {g : Nat → Bool} {k h H q : Nat}
    (cover : Covers (trace x) g H) (few : visits g H ≤ k)
    (age : 0 < h) (fit : h ≤ H) (black : evol y h = fun _ => true)
    (pos : 0 < q) (per : Period y q)
    (same : ∀ u, u < h → trace x (H-h+u) = trace y u) :
    h < horizon k ∧ ∃ p : Nat, 0 < p ∧ p ≤ modulus k ∧ Period y p := by
  have sub : Covers (trace y) (fun s => g (H-h+s)) h :=
    inherit_cover (by rwa [show H-h+h=H by omega]) same
  have mass := visits_suffix g (fun s => g (H-h+s)) (H-h) h (fun s _ => rfl)
  rw [show H-h+h=H by omega] at mass
  obtain ⟨p,hp,cap,period⟩ :=
    small_period sub pos per black age (last_period age black) (Nat.le_trans mass few)
  refine ⟨?_,p,hp,cap,period⟩
  apply Nat.lt_of_not_ge
  intro room
  have min := many_visits sub hp period black cap (k+1) room
  exact Nat.not_succ_le_self k (Nat.le_trans min
    (Nat.le_trans (visits_mono _ room) (Nat.le_trans mass few)))

private theorem rewind {x : Int → Bool} {g : Nat → Bool} {k H : Nat} {r : Int}
    (cover : Covers (trace x) g H) (few : visits g H ≤ k)
    (room : ((2 * modulus k * H + 4 * modulus k : Nat):Int) ≤ r)
    (black : ∀ j : Int, 0 ≤ j → j ≤ r → evol x H j = true) :
    ∀ h, 0 < h → h ≤ H →
      ∃ (y : Int → Bool) (q : Nat), 0 < q ∧ Period y q ∧ evol y h = (fun _ => true) ∧
      (∀ j : Int, 0 ≤ j → j ≤ r-((2 * modulus k * h : Nat):Int) →
        evol x (H-h) j = y j) ∧
      ∀ u, u < h → trace x (H-h+u) = trace y u := by
  intro h
  induction h with
  | zero => omega
  | succ h ih =>
    intro age fit
    have min := modulus_min k
    have paid := Nat.mul_le_mul_left (2 * modulus k) fit
    rw [Nat.mul_succ] at paid
    by_cases first : h = 0
    · subst h
      have seg (j : Int) (lo : 0 ≤ j) (hi : j ≤ r) :
          evol (evol x (H-1)) 1 j = true := by
        rw [evol_add, show H-1+1=H by omega]
        exact black j lo hi
      obtain ⟨z,per,out,agree⟩ := lift_black _ (by omega) seg
      refine ⟨z,3,by decide,per,out,(fun j lo hi => agree _ lo (by omega)),?_⟩
      intro u hu
      have : u=0 := by omega
      subst u
      exact agree 0 (by omega) (by omega)
    · obtain ⟨y,q,pos,per,out,agree,hist⟩ := ih (by omega) (by omega)
      obtain ⟨_,p,hp,cap,small⟩ :=
        history_cap cover few (by omega) (by omega) out pos per hist
      let w := evol x (H-(h+1))
      have image : evol w 1 = evol x (H-h) := by
        unfold w
        rw [evol_add, show H-(h+1)+1=H-h by omega]
      have len : 4*(p:Int) ≤ r-((2 * modulus k * h : Nat):Int) := by omega
      obtain ⟨z,pz,lift,base⟩ := lift_mixed w y hp len small (has_white (by omega) out)
        (fun j lo hi => by rw [image]; exact agree j lo hi)
      have reach : evol z (h+1) = (fun _ => true) := by
        rw [show h+1 = 1+h by omega, ← evol_add, lift, out]
      refine ⟨z,2*p,by omega,pz,reach,?_,?_⟩
      · intro j lo hi
        rw [Nat.mul_succ] at hi
        exact base _ lo (by omega)
      · intro u hu
        cases u with
        | zero => exact base 0 (by omega) (by omega)
        | succ u =>
          unfold trace
          rw [show H-(h+1)+(u+1) = H-h+u by omega, show u+1=1+u by omega,
            ← evol_add z 1 u, lift]
          exact hist u (by omega)

/-- A solid horizontal run at the final time forces many black dates,
white dates and changes at its first site in the preceding time window.
The initial full-line row is arbitrary. No period is assumed. -/
theorem slab_history (x : Int → Bool) (k : Nat) (g : Nat → Bool)
    (cover : Covers (trace x) g (horizon k))
    (black : ∀ j : Int, 0 ≤ j → j ≤ (radius k:Int) → evol x (horizon k) j = true) :
    k < visits g (horizon k) := by
  apply Nat.lt_of_not_ge
  intro few
  have pos : 0 < horizon k := Nat.mul_pos (by omega) (by omega)
  obtain ⟨y,q,hq,per,out,_,hist⟩ :=
    rewind cover few (k:=k) (Int.le_refl _) black (horizon k) pos (Nat.le_refl _)
  exact Nat.lt_irrefl _ (history_cap cover few pos (Nat.le_refl _) out hq per hist).1

end Rule30EpisodeDoublings
end Ruliology.CellularAutomata
