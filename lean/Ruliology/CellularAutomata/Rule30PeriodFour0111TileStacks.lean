module

public import Ruliology.CellularAutomata.Rule30PeriodFour0111TileDelay
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck0
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck1
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck2
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck3
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck4
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck5
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck6
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck7
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck8
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck9
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck10
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck11
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck12
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck13
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck14
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck15
public import Ruliology.CellularAutomata.Rule30Certificates.TileStacksCheck16

/-!
# Long white runs beside `0111` force stacks of `0100110`

Drive a right half `x` by `0111` and read column `1` at the white ticks `4 m`. Suppose that the first
black reading comes at block `N`.

* `stack`: for every `r`, the row at each block `n` with `46 r ≤ n` and `n + 109 r ≤ N` starts with
  `r` copies of the block `0100110`.
* `center_stack`: if the center column of the single black cell repeats `0111` from tick `T` on, then
  `155 r` white readings in a row, from block `m` on, give `r` copies at block `m + 46 r`.

The case `r = 1` is a finite check. Each strip of at most 44 sites gets a value. Along white readings
the value falls from block to block, except on strips that start with the block and on strips that
never read black again. The kernel replays the certificate (`Rule30FallingTrees`). For larger `r` a
copy passes unchanged while the rest reads white (`Rule30PeriodFour0111TileDelay.pass`), so the rest
has a white run of its own, shorter by at most 155 blocks.

The constants are not optimal. The converse direction, copies that force white readings, is
`Rule30PeriodFour0111TileDelay.delay`. The word `0111` is not excluded, and Prize Problem 1 remains
open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodFour0111TileStacks

open Rule30Jen (rule cell)
open Rule30Ether (wordAt w0111 drv drv_init drv_col0)
open Rule30StripTrees (next force force_eq)
open Rule30FallingTrees Rule30Certificates
open Rule30Certificates.TileStacks (form tree)
open Rule30PeriodFour0111TiledBlocks (Block Repeat drop)
open Rule30PeriodFour0111TileDelay

set_option autoImplicit false

/-! ### Which strips have the value of the block -/

/-- No strip below `d` has the value `u`. -/
def clear (F : Form) (u : Nat) : Nat → Nat → Bool
  | 0, d => !Nat.beq (d >>> 2) u
  | f + 1, d => force d fun d => bif Nat.beq (d % 4) 0 then !Nat.beq (d >>> 2) u
    else clear F u f (child F d false) && clear F u f (child F d true)

/-- Below `d`, only strips that start with the cells `l` have the value `u`. -/
def only (F : Form) (u g : Nat) : List Bool → Nat → Bool
  | [], _ => true
  | b :: l, d => clear F u (l.length + g) (child F d (!b)) && only F u g l (child F d b)

theorem clear_sound {F : Form} {u : Nat} {X : Nat → Bool} : ∀ (f n d : Nat), clear F u f d = true →
    down F X f n d >>> 2 ≠ u
  | 0, n, d, h => fun e => by
    rw [clear, show Nat.beq (d >>> 2) u = true from Nat.beq_eq.mpr e] at h
    exact absurd h (by decide)
  | f + 1, n, d, h => by
    rw [clear, force_eq] at h
    cases g : Nat.beq (d % 4) 0
    · rw [g, Bool.cond_false, Bool.and_eq_true] at h
      rw [down]
      cases X n
      · exact clear_sound f (n + 1) _ h.1
      · exact clear_sound f (n + 1) _ h.2
    · rw [g, Bool.cond_true] at h
      rw [down_leaf (Nat.beq_eq.mp g)]
      intro e
      rw [show Nat.beq (d >>> 2) u = true from Nat.beq_eq.mpr e] at h
      exact absurd h (by decide)

theorem only_sound {F : Form} {u g : Nat} {X : Nat → Bool} : ∀ (l : List Bool) (n d : Nat),
    only F u g l d = true → down F X (l.length + g) n d >>> 2 = u → Starts X n l
  | [], _, _, _, _ => trivial
  | b :: l, n, d, h, e => by
    rw [only, Bool.and_eq_true] at h
    rw [List.length_cons, show l.length + 1 + g = l.length + g + 1 by omega, down] at e
    have same : X n = b := by
      apply Classical.byContradiction
      intro ne
      have : X n = !b := by revert ne; cases X n <;> cases b <;> decide
      rw [this] at e
      exact clear_sound _ _ _ h.1 e
    rw [same] at e
    exact ⟨same, only_sound l (n + 1) _ h.2 e⟩

/-- The seven cells `0100110`. -/
def seven : List Bool := [false, true, false, false, true, true, false]

theorem only_tile : only form 111 121 seven tree = true := by decide +kernel

theorem black_leaf : child form tree true = 8 := by decide +kernel

theorem all_white : Passes form 157 tree [false] :=
  (split
    (split
      (split
        (split
          (split
            (of_check TileStacksCheck0.ok000000)
            (of_check TileStacksCheck0.ok000001))
          (split
            (of_check TileStacksCheck0.ok000010)
            (of_check TileStacksCheck0.ok000011)))
        (split
          (split
            (of_check TileStacksCheck0.ok000100)
            (of_check TileStacksCheck0.ok000101))
          (split
            (of_check TileStacksCheck0.ok000110)
            (of_check TileStacksCheck0.ok000111))))
      (split
        (split
          (split
            (of_check TileStacksCheck0.ok001000)
            (of_check TileStacksCheck0.ok001001))
          (split
            (of_check TileStacksCheck0.ok001010)
            (of_check TileStacksCheck0.ok001011)))
        (split
          (split
            (of_check TileStacksCheck0.ok001100)
            (of_check TileStacksCheck0.ok001101))
          (split
            (of_check TileStacksCheck0.ok001110)
            (of_check TileStacksCheck0.ok001111)))))
    (split
      (split
        (split
          (split
            (of_check TileStacksCheck1.ok010000)
            (of_check TileStacksCheck1.ok010001))
          (split
            (of_check TileStacksCheck1.ok010010)
            (split
              (split
                (split
                  (split
                    (of_check TileStacksCheck1.ok0100110000)
                    (split
                      (split
                        (split
                          (of_check TileStacksCheck2.ok0100110001000)
                          (of_check TileStacksCheck2.ok0100110001001))
                        (split
                          (split
                            (of_check TileStacksCheck2.ok01001100010100)
                            (of_check TileStacksCheck2.ok01001100010101))
                          (of_check TileStacksCheck3.ok0100110001011)))
                      (of_check TileStacksCheck3.ok01001100011)))
                  (split
                    (split
                      (split
                        (split
                          (split
                            (of_check TileStacksCheck3.ok01001100100000)
                            (of_check TileStacksCheck3.ok01001100100001))
                          (of_check TileStacksCheck4.ok0100110010001))
                        (split
                          (of_check TileStacksCheck4.ok0100110010010)
                          (split
                            (split
                              (split
                                (split
                                  (of_check TileStacksCheck4.ok01001100100110000)
                                  (split
                                    (split
                                      (split
                                        (of_check TileStacksCheck5.ok01001100100110001000)
                                        (split
                                          (of_check TileStacksCheck5.ok010011001001100010010)
                                          (of_check TileStacksCheck5.ok010011001001100010011)))
                                      (split
                                        (split
                                          (of_check TileStacksCheck6.ok010011001001100010100)
                                          (of_check TileStacksCheck6.ok010011001001100010101))
                                        (split
                                          (of_check TileStacksCheck6.ok010011001001100010110)
                                          (split
                                            (of_check TileStacksCheck6.ok0100110010011000101110)
                                            (of_check TileStacksCheck7.ok0100110010011000101111)))))
                                    (of_check TileStacksCheck7.ok010011001001100011)))
                                (split
                                  (split
                                    (split
                                      (split
                                        (split
                                          (of_check TileStacksCheck7.ok010011001001100100000)
                                          (split
                                            (of_check TileStacksCheck7.ok0100110010011001000010)
                                            (of_check TileStacksCheck8.ok0100110010011001000011)))
                                        (of_check TileStacksCheck8.ok01001100100110010001))
                                      (split
                                        (of_check TileStacksCheck8.ok01001100100110010010)
                                        (split
                                          (split
                                            (split
                                              (split
                                                (of_check TileStacksCheck8.ok010011001001100100110000)
                                                (split
                                                  (split
                                                    (split
                                                      (of_check TileStacksCheck9.ok010011001001100100110001000)
                                                      (of_check TileStacksCheck9.ok010011001001100100110001001))
                                                    (split
                                                      (of_check TileStacksCheck9.ok010011001001100100110001010)
                                                      (of_check TileStacksCheck10.ok010011001001100100110001011)))
                                                  (of_check TileStacksCheck10.ok0100110010011001001100011)))
                                              (split
                                                (split
                                                  (split
                                                    (split
                                                      (split
                                                        (of_check TileStacksCheck10.ok0100110010011001001100100000)
                                                        (split
                                                          (of_check TileStacksCheck10.ok01001100100110010011001000010)
                                                          (of_check TileStacksCheck10.ok01001100100110010011001000011)))
                                                      (of_check TileStacksCheck11.ok010011001001100100110010001))
                                                    (split
                                                      (of_check TileStacksCheck11.ok010011001001100100110010010)
                                                      (split
                                                        (split
                                                          (of_check TileStacksCheck11.ok01001100100110010011001001100)
                                                          (of_check TileStacksCheck11.ok01001100100110010011001001101))
                                                        (of_check TileStacksCheck11.ok0100110010011001001100100111))))
                                                  (split
                                                    (of_check TileStacksCheck11.ok01001100100110010011001010)
                                                    (split
                                                      (of_check TileStacksCheck11.ok010011001001100100110010110)
                                                      (of_check TileStacksCheck12.ok010011001001100100110010111))))
                                                (of_check TileStacksCheck12.ok010011001001100100110011)))
                                            (of_check TileStacksCheck12.ok0100110010011001001101))
                                          (of_check TileStacksCheck12.ok010011001001100100111))))
                                    (split
                                      (of_check TileStacksCheck12.ok0100110010011001010)
                                      (split
                                        (of_check TileStacksCheck13.ok01001100100110010110)
                                        (split
                                          (of_check TileStacksCheck13.ok010011001001100101110)
                                          (of_check TileStacksCheck13.ok010011001001100101111)))))
                                  (of_check TileStacksCheck14.ok01001100100110011)))
                              (of_check TileStacksCheck14.ok010011001001101))
                            (of_check TileStacksCheck14.ok01001100100111))))
                      (split
                        (of_check TileStacksCheck14.ok010011001010)
                        (split
                          (of_check TileStacksCheck15.ok0100110010110)
                          (of_check TileStacksCheck15.ok0100110010111))))
                    (of_check TileStacksCheck15.ok0100110011)))
                (of_check TileStacksCheck15.ok01001101))
              (of_check TileStacksCheck15.ok0100111))))
        (split
          (split
            (of_check TileStacksCheck15.ok010100)
            (of_check TileStacksCheck16.ok010101))
          (split
            (of_check TileStacksCheck16.ok010110)
            (of_check TileStacksCheck16.ok010111))))
      (split
        (split
          (split
            (of_check TileStacksCheck16.ok011000)
            (of_check TileStacksCheck16.ok011001))
          (split
            (of_check TileStacksCheck16.ok011010)
            (of_check TileStacksCheck16.ok011011)))
        (split
          (split
            (of_check TileStacksCheck16.ok011100)
            (of_check TileStacksCheck16.ok011101))
          (split
            (of_check TileStacksCheck16.ok011110)
            (of_check TileStacksCheck16.ok011111))))))

/-! ### Values along the rows -/

/-- The row at block `n`, with the center at site `0`. -/
def row (x : Nat → Bool) (n : Nat) : Nat → Bool := drv (wordAt w0111) x (4 * n)

private theorem word_add (n t : Nat) : wordAt w0111 (4 * n + t) = wordAt w0111 t := by
  unfold wordAt; rw [show (4 * n + t) % 4 = t % 4 by omega]

theorem drv_row (x : Nat → Bool) (n : Nat) : ∀ t p,
    drv (wordAt w0111) (row x n) t p = drv (wordAt w0111) x (4 * n + t) p := by
  intro t
  induction t with
  | zero =>
    intro p
    cases p with
    | zero => rw [drv_col0, drv_col0, word_add]
    | succ p => exact drv_init _ _ _ (by omega)
  | succ t ih =>
    intro p
    cases p with
    | zero => rw [drv_col0, drv_col0, word_add]
    | succ p =>
      change rule (drv _ _ t p) (drv _ _ t (p + 1)) (drv _ _ t (p + 2)) =
        rule (drv _ _ (4 * n + t) p) (drv _ _ (4 * n + t) (p + 1)) (drv _ _ (4 * n + t) (p + 2))
      rw [ih, ih, ih]

theorem read_row (x : Nat → Bool) (n m : Nat) : read (row x n) m = read x (n + m) := by
  rw [Rule30PeriodFour0111TileDelay.read, drv_row, Rule30PeriodFour0111TileDelay.read, Nat.mul_add]

theorem row_row (x : Nat → Bool) (n m : Nat) : row (row x n) m = row x (n + m) := by
  funext p; rw [row, drv_row, row, Nat.mul_add]

theorem First.shift {x : Nat → Bool} {n N : Nat} (h : First x (n + N)) : First (row x n) N :=
  ⟨by rw [read_row]; exact h.1, fun i hi => by rw [read_row]; exact h.2 _ (by omega)⟩

/-- The strip right of the center at block `n`. -/
def strip (x : Nat → Bool) (n : Nat) : Nat → Bool := fun p => row x n (p + 1)

private theorem next_strip (x : Nat → Bool) (t : Nat) :
    (fun p => drv (wordAt w0111) x (t + 1) (p + 1)) =
      next (wordAt w0111 t) (fun p => drv (wordAt w0111) x t (p + 1)) := by
  funext p
  cases p with
  | zero =>
    change rule (drv _ _ t 0) _ _ = _
    rw [drv_col0]; rfl
  | succ p => rfl

theorem strip_succ (x : Nat → Bool) (n : Nat) : strip x (n + 1) = fourth (strip x n) := by
  have w (i : Nat) := word_add n i
  change (fun p => drv (wordAt w0111) x (4 * n + 1 + 1 + 1 + 1) (p + 1)) = _
  rw [next_strip, next_strip, next_strip, next_strip, show wordAt w0111 (4 * n) = false from w 0,
    show wordAt w0111 (4 * n + 1) = true from w 1, show wordAt w0111 (4 * n + 1 + 1) = true from w 2,
    show wordAt w0111 (4 * n + 1 + 1 + 1) = true from w 3]
  rfl

def val (x : Nat → Bool) (n : Nat) : Nat := value form tree (strip x n)

theorem step_of {x : Nat → Bool} {n : Nat} (h : read x n = false) :
    Step form 157 tree (strip x n) := all_white _ ⟨h, trivial⟩

private theorem black_down {X : Nat → Bool} (h : X 0 = true) (k : Nat) :
    down form X (k + 1) 0 tree = 8 := by
  rw [down, h, black_leaf]; exact down_leaf (by decide) k 1

theorem val_black {x : Nat → Bool} {n : Nat} (h : read x n = true) : val x n = 2 := by
  rw [val, value_of (k := 1) (by rw [black_down (X := strip x n) h 0]) (by decide),
    black_down (X := strip x n) h 0]
  rfl

private theorem root : tree % 4 = 2 := by decide +kernel

private theorem fine (x : Nat → Bool) (n : Nat) : Fine form tree (strip x n) := by
  cases h : read x n
  · exact (step_of h).1
  · have b := black_down (X := strip x n) h
    refine ⟨⟨1, by decide, by rw [b 0]⟩, fun k e => ?_⟩
    cases k with
    | zero => exact absurd (root.symm.trans e) (by decide)
    | succ k => rw [b k] at e; exact absurd e (by decide)

private theorem val_small {x : Nat → Bool} {n : Nat} (h : read x n = false) : val x n ≤ 157 :=
  (step_of h).2.1

/-- One block after a white reading the value has fallen, or it stays at `1` or at `111`. -/
theorem val_step {x : Nat → Bool} {n : Nat} (h : read x n = false) :
    val x (n + 1) < val x n ∨ (val x n = 1 ∧ val x (n + 1) = 1) ∨
      (val x n = 111 ∧ val x (n + 1) = 111) := by
  have f := fine x (n + 1)
  rw [strip_succ] at f
  have a := (step_of h).2.2 f
  rw [← strip_succ] at a
  change val x (n + 1) < lim form (val x n) at a
  rw [lim] at a
  by_cases e : val x n = 1
  · rw [e] at a ⊢
    have a : val x (n + 1) < 2 := a
    omega
  · by_cases g : val x n = 111
    · rw [g] at a ⊢
      have a : val x (n + 1) < 112 := a
      omega
    · have b1 : Nat.beq (val x n) 1 = false := by
        cases q : Nat.beq (val x n) 1
        · rfl
        · exact absurd (Nat.beq_eq.mp q) e
      have b2 : Nat.beq (val x n) form.stay = false := by
        cases q : Nat.beq (val x n) form.stay
        · rfl
        · exact absurd (Nat.beq_eq.mp q) g
      rw [b1, b2] at a
      exact Or.inl a

/-! ### One copy -/

private theorem val_low {x : Nat → Bool} {n : Nat} (h : val x n ≤ 1) : ∀ m,
    (∀ i, i < m → read x (n + i) = false) → val x (n + m) ≤ 1
  | 0, _ => h
  | m + 1, w => by
    have a := val_low h m fun i hi => w i (by omega)
    have b := val_step (w m (by omega))
    rw [show n + m + 1 = n + (m + 1) by omega] at b
    omega

theorem val_first {x : Nat → Bool} {N : Nat} (h : First x N) {n : Nat} (hn : n ≤ N) :
    2 ≤ val x n := by
  apply Classical.byContradiction
  intro g
  have a := val_low (x := x) (n := n) (by omega) (N - n) fun i hi => h.2 _ (by omega)
  rw [show n + (N - n) = N by omega, val_black h.1] at a
  omega

private theorem val_above {x : Nat → Bool} {N : Nat} (h : First x N) (pos : 0 < N) : ∀ n, n ≤ N →
    val x n ≤ 111 ∨ val x n + n ≤ 157
  | 0, _ => Or.inr (by have := val_small (h.2 0 pos); omega)
  | n + 1, hn => by
    have a := val_above h pos n (by omega)
    have b := val_step (h.2 n (by omega))
    omega

private theorem val_below {x : Nat → Bool} {N : Nat} (h : First x N) {n : Nat} (low : val x n < 111) :
    ∀ m, n + m ≤ N → val x (n + m) + m ≤ val x n
  | 0, _ => Nat.le_refl _
  | m + 1, hm => by
    have a := val_below h low m (by omega)
    have b := val_step (h.2 (n + m) (by omega))
    have c := val_first h (show n + m ≤ N by omega)
    rw [show n + m + 1 = n + (m + 1) by omega] at b
    omega

theorem block_of_val {x : Nat → Bool} {n : Nat} (h : val x n = 111) : Block (row x n) 0 false := by
  have s := only_sound (X := strip x n) (g := 121) seven 0 tree only_tile (by
    rw [show seven.length + 121 = 128 by decide]; exact h)
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, _⟩ := s
  intro i hi
  rw [show 0 + i + 1 = i + 1 by omega]
  change strip x n i = _
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  · rw [s0]; decide
  · rw [s1]; decide
  · rw [s2]; decide
  · rw [s3]; decide
  · rw [s4]; decide
  · rw [s5]; decide
  · rw [s6]; decide

/-- From block `46` until `109` blocks before the first black reading, the row starts with the
block `0100110`. -/
theorem one_copy {x : Nat → Bool} {N : Nat} (h : First x N) {n : Nat} (lo : 46 ≤ n)
    (hi : n + 109 ≤ N) : Block (row x n) 0 false := by
  apply block_of_val
  have a := val_above h (by omega) n (by omega)
  apply Classical.byContradiction
  intro ne
  have b := val_below h (n := n) (by omega) (N - n) (by omega)
  rw [show n + (N - n) = N by omega, val_black h.1] at b
  omega

/-! ### Many copies -/

private theorem breaks_check : ((List.range 32).all fun j => bools.all fun a => bools.all fun b =>
    bools.all fun c => bools.all fun d =>
      !Nat.beq (Rule30PeriodFour0111TileDelay.block a b c d (50 + 128 * (2 * j + 1)) % 128) 50) = true := by
  decide +kernel

private theorem mem_bools (a : Bool) : a ∈ Rule30PeriodFour0111TileDelay.bools := by
  cases a <;> decide

private theorem bits_eq {p : Nat} {y : Nat → Bool} (h : Block y 0 false)
    (w : ∀ i, i < 7 → p.testBit i = y (i + 1)) : p % 128 = 50 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (128 : Nat) = 2 ^ 7 by decide, Nat.testBit_mod_two_pow]
  by_cases g : i < 7
  · have := h i g
    rw [show 0 + i + 1 = i + 1 by omega] at this
    simp only [g, decide_true, Bool.true_and]
    rw [w i g, this]; rfl
  · have le : 2 ^ 7 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    simp only [g, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide) le)).symm

private theorem exists_window (x : Nat → Bool) (t : Nat) : ∀ n, ∃ q, q < 2 ^ n ∧
    ∀ i, i < n → q.testBit i = drv (wordAt w0111) x t (i + 1)
  | 0 => ⟨0, by decide, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1 => by
    obtain ⟨q, hq, h⟩ := exists_window x t n
    refine ⟨2 ^ n * (drv (wordAt w0111) x t (n + 1)).toNat + q, ?_, fun i hi => ?_⟩
    · rw [Nat.pow_succ]; cases drv (wordAt w0111) x t (n + 1) <;> simp <;> omega
    · rw [Nat.testBit_two_pow_mul_add _ hq]
      split
      · next g => exact h i g
      · rw [show i = n by omega, Nat.sub_self]; cases drv (wordAt w0111) x t (n + 1) <;> rfl

/-- If the cell behind the block is black, the block is gone one block later. -/
theorem breaks {x : Nat → Bool} {n : Nat} (h : Block (row x n) 0 false) (black : row x n 8 = true) :
    ¬ Block (row x (n + 1)) 0 false := by
  intro g
  obtain ⟨p, hp, w⟩ := exists_window x (4 * n) 13
  have low := bits_eq h fun i hi => w i (by omega)
  have odd : p.testBit 7 = true := by rw [w 7 (by decide)]; exact black
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at odd
  have hp : p < 8192 := hp
  have odd : p / 128 % 2 = 1 := odd
  obtain ⟨a, b, c, d, q⟩ := block_sound (x := x) (n := n) (p := p) ⟨hp, w⟩
  have k := bits_eq g fun i hi => q.2 i (by omega)
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp breaks_check (p / 256) (List.mem_range.mpr (by omega))) a
      (mem_bools a)) b (mem_bools b)) c (mem_bools c)) d (mem_bools d)
  rw [show 50 + 128 * (2 * (p / 256) + 1) = p by omega, k] at e
  exact absurd e (by decide)

/-- **Stacks.** If the first black reading comes at block `N`, then the row at block `n` starts with
`r` copies of `0100110` whenever `46 r ≤ n` and `n + 109 r ≤ N`. -/
theorem stack (r : Nat) : ∀ {x : Nat → Bool} {N n : Nat}, First x N → 46 * r ≤ n → n + 109 * r ≤ N →
    Repeat (row x n) false r := by
  induction r with
  | zero => intro x N n _ _ _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ r ih =>
    intro x N n h lo hi
    have hz : First (row x 46) (N - 46) := First.shift (by rwa [show 46 + (N - 46) = N by omega])
    have start : Block (row x 46) 0 false := one_copy h (Nat.le_refl _) (by omega)
    obtain ⟨k, f, _⟩ := one start hz
    have late : N ≤ k + 155 := by
      apply Classical.byContradiction
      intro early
      have p := (pass start f.2 (4 * k) (Nat.le_refl _)).2 1
      have b := f.1
      rw [Rule30PeriodFour0111TileDelay.read, ← p, drv_row] at b
      refine breaks (x := x) (n := 46 + k) (one_copy h (by omega) (by omega)) ?_
        (one_copy h (by omega) (by omega))
      rw [row, Nat.mul_add]; exact b
    have rest := ih f (n := n - 46) (by omega) (by omega)
    have back := (pass start f.2 (4 * (n - 46)) (by omega)).2
    intro j hj i hi'
    cases j with
    | zero => exact one_copy h (by omega) (by omega) i hi'
    | succ j =>
      rw [← rest j (by omega) i hi']
      change _ = drv (wordAt w0111) (drop (row x 46)) (4 * (n - 46)) (7 * j + i + 1)
      rw [← back, drv_row, row, show 4 * 46 + 4 * (n - 46) = 4 * n by omega]
      congr 1; omega

/-! ### The single black cell -/

/-- Beside a center that repeats `0111` from tick `T` on, black readings never stop. -/
theorem black_again (T : Nat) (tail : ∀ s, cell (T + s) 0 = decide (s % 4 ≠ 0)) (m : Nat) :
    ∃ n, m ≤ n ∧ cell (T + 4 * n) 1 = true := by
  have mask : Rule30QuantitativeMaskedJen.AlignedMask T 0 (fun i => decide (i ≠ 0)) (fun _ => true)
      (fun n => cell (T + 4 * n) 1) := by
    have center (n i : Nat) (fit : i < 4) : cell (T + 4 * n + i) 0 = decide (i ≠ 0) := by
      rw [Nat.add_assoc, tail, show (4 * n + i) % 4 = i by omega]
    refine ⟨center, fun n i fit => ?_⟩
    rw [Rule30MaskedJen.orCol, center n i fit]
    by_cases zero : i = 0
    · subst i; simp
    · simp [zero]
  obtain ⟨j, lo, _, ne⟩ := Rule30QuantitativeMaskedJen.defect_window mask m 1 (by decide)
  have ne : cell (T + 4 * j) 1 ≠ cell (T + 4 * (j + 1)) 1 := ne
  cases e : cell (T + 4 * j) 1
  · refine ⟨j + 1, by omega, ?_⟩
    cases g : cell (T + 4 * (j + 1)) 1
    · exact absurd (e.trans g.symm) ne
    · rfl
  · exact ⟨j, by omega, e⟩

/-- **Long white runs beside the center.** If the center column of the single black cell repeats `0111`
from tick `T` on and column `1` is white at the white ticks of `155 r` blocks in a row, from block `m`
on, then the row at block `m + 46 r` starts, right of the center, with `r` copies of `0100110`. -/
theorem center_stack (T : Nat) (tail : ∀ s, cell (T + s) 0 = decide (s % 4 ≠ 0)) (r m : Nat)
    (white : ∀ i, i < 155 * r → cell (T + 4 * (m + i)) 1 = false) :
    Repeat (fun p => cell (T + 4 * (m + 46 * r)) (p : Int)) false r := by
  have d := driven T tail
  have same (n : Nat) : read (row (fun p => cell T (p : Int)) m) n = cell (T + 4 * (m + n)) 1 := by
    rw [read_row, Rule30PeriodFour0111TileDelay.read, d]; rfl
  obtain ⟨n, hn, b⟩ := black_again T tail m
  have b' : read (row (fun p => cell T (p : Int)) m) (n - m) = true := by
    rw [same, show m + (n - m) = n by omega]; exact b
  obtain ⟨N, _, f⟩ := exists_first b'
  have long : 155 * r ≤ N := by
    apply Classical.byContradiction
    intro g
    have := white N (by omega)
    rw [← same, f.1] at this
    exact absurd this (by decide)
  have s := stack r f (Nat.le_refl _) (by omega)
  rw [row_row] at s
  intro j hj i hi
  have := s j hj i hi
  rw [row, d] at this
  exact this

end Ruliology.CellularAutomata.Rule30PeriodFour0111TileStacks
