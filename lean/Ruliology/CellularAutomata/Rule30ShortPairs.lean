module

public import Ruliology.CellularAutomata.Rule30BlackDiagonal
public import Ruliology.CellularAutomata.Rule30BinaryLimits
public import Ruliology.CellularAutomata.Rule30EtherEdgeZero

/-!
# Histories in which two neighbouring columns repeat after fewer than 36 ticks

Take a Rule 30 history of the whole line in which a diagonal that moves west one cell a tick is black
from some tick on. Let two neighbouring columns repeat together after fewer than 36 ticks. Then from the
first tick on the history is the `tile`, in which every row reads the word `Rule30BlackDiagonal.Q` from
east to west, or it is this tile up to one cell in every row, the first wrong one. That cell moves in
one of three ways: six cells a tick, or three and nine cells in turn, beginning with either
(`short_iff`).

* `motions_exist`: there are histories with each of the three motions.
* `onset`: in all these histories two neighbouring columns repeat from a tick on, with some positive
  period, just when the row at that tick is right up to them.
* `periodic_right`: if the first row is periodic from some cell on to the east, there is no wrong cell
  at all.

Behind the three motions stands one table. Count the cells from a place that moves six cells a tick,
with all cells west of it right in every row. A row and the two unknown cells at the east end of a
window determine the row before, so 38 cells of a row are one of fewer and fewer words the more rows
come after it: one of 14 after ten ticks (`stage`). In these words the first wrong cell stands at place
19 or 22, or the first 28 cells are right, and the row before has it at place 22 or 19, or has 28 right
cells too (`turn`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ShortPairs

open Rule30Jen (rule periodic_mul)
open Rule30Realization (evol)
open Rule30HealingBound (IsR30Z)
open Rule30CenterLayer (exists_bits)
open Rule30BlackDiagonal

/-- The history with the word `Q` in every row, read from east to west. It moves six cells a tick. -/
def tile (z : Int) (t : Nat) (i : Int) : Bool := Q (z-i+6*t)

/-- From the tick `S` on the column `c` and its western neighbour repeat after `p` ticks. -/
def Repeat (x : Nat → Int → Bool) (c : Int) (S p : Nat) : Prop :=
  ∀ t, S ≤ t → x (t+p) c = x t c ∧ x (t+p) (c-1) = x t (c-1)

/-- In the row at the tick `t` the first cell that differs from the tile is `d`. -/
def First (x : Nat → Int → Bool) (z : Int) (t : Nat) (d : Int) : Prop :=
  (∀ i, i < d → x t i = tile z t i) ∧ x t d ≠ tile z t d

/-- Every row has a first wrong cell. It starts at `d` and moves six cells a tick, or `6+δ` and `6-δ`
cells in turn. -/
def Moves (x : Nat → Int → Bool) (z d δ : Int) : Prop :=
  ∀ t : Nat, First x z t (d+6*t+if t%2 = 0 then 0 else δ)

/-- The whole tile, or the tile up to a first wrong cell with one of the three motions. -/
def Copy (x : Nat → Int → Bool) (z : Int) : Prop :=
  (∀ t i, x t i = tile z t i) ∨ ∃ d δ, (δ = 0 ∨ δ = 3 ∨ δ = -3) ∧ Moves x z d δ

/-! ### One row and the row before -/

/-- The word of a row, counted from a place at which it should read the letter 14. -/
private def B (j : Int) : Bool := Q (14-j)

private theorem B_rule (j : Int) : B j = xor (B (j-5)) (B (j+1) || B (j+2)) := by
  have := Q_rule (12-j)
  rw [B, B, B, B, show 14-(j-5) = 12-j+7 by omega, show 14-(j+1) = 12-j+1 by omega,
    show 14-(j+2) = 12-j by omega, this, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  congr 1; omega

/-- `w` is the row after `v`, counted from a place six cells farther east. -/
private def Next (v w : Int → Bool) : Prop := ∀ j, w j = xor (v (j+5)) (v (j+6) || v (j+7))

/-- The cells of a row that are known from `k` cells of the next row, in `C`, and from its last cells,
in `P`. -/
private def par (C : Nat) : Nat → Nat → Nat
  | 0, P => P
  | k+1, P => par C k (2*P+(xor (C.testBit k) (P.testBit 0 || P.testBit 1)).toNat)

private theorem par_ok {v w : Int → Bool} (h : Next v w) (m : Int) {C : Nat} : ∀ k l P, 2 ≤ l →
    (∀ i : Nat, i < k → C.testBit i = w (m+i)) → (∀ i : Nat, i < l → P.testBit i = v (m+5+k+i)) →
    ∀ i : Nat, i < k+l → (par C k P).testBit i = v (m+5+i)
  | 0, l, P, _, _, hP, i, hi => by rw [par, hP i (by omega)]; congr 1; omega
  | k+1, l, P, hl, hC, hP, i, hi => by
    refine par_ok h m k (l+1) _ (by omega) (fun i hi => hC i (by omega)) (fun i hi => ?_) i (by omega)
    have e : xor (C.testBit k) (P.testBit 0 || P.testBit 1) = v (m+5+k) := by
      rw [hC k (by omega), hP 0 (by omega), hP 1 (by omega), h, show m+k+5 = m+5+k by omega,
        show m+k+6 = m+5+(k+1:Nat)+(0:Nat) by omega,
        show m+k+7 = m+5+(k+1:Nat)+(1:Nat) by omega, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    have l1 := Bool.toNat_le (v (m+5+k))
    rw [e]
    cases i with
    | zero => rw [Nat.testBit_zero]; cases c : v (m+5+k) <;> simp [c]
    | succ i =>
      rw [Nat.testBit_succ, show (2*P+(v (m+5+k)).toNat)/2 = P by omega, hP i (by omega)]
      congr 1; omega

/-- If the next row is right up to the cut, so is this row. -/
private theorem back_west {v w : Int → Bool} (h : Next v w) (west : ∀ j, j < 0 → w j = B j) :
    ∀ j, j < 0 → v j = B j := by
  have key : ∀ P, P < 4 → (par 69 7 P).testBit 0 = B (-2) ∧ (par 69 7 P).testBit 1 = B (-1) := by
    decide +kernel
  have bits : ∀ i : Nat, i < 7 → Nat.testBit 69 i = B (-7+i) := by decide +kernel
  obtain ⟨P, hP, e⟩ := exists_bits (fun i => v (-7+5+(7:Nat)+i)) 2
  have r := par_ok h (-7) 7 2 P (by omega) (fun i hi => by rw [bits i hi, west _ (by omega)]) e
  have k := key P hP
  have all (n : Nat) : v (-1-n) = B (-1-n) ∧ v (-1-(n+1:Nat)) = B (-1-(n+1:Nat)) := by
    induction n with
    | zero => exact ⟨(r 1 (by omega)).symm.trans k.2, (r 0 (by omega)).symm.trans k.1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := h (-1-(n+1+1:Nat)-5)
      rw [west _ (by omega), show (-1-(n+1+1:Nat)-5+5 : Int) = -1-(n+1+1:Nat) by omega,
        show (-1-(n+1+1:Nat)-5+6 : Int) = -1-(n+1:Nat) by omega,
        show (-1-(n+1+1:Nat)-5+7 : Int) = -1-n by omega, ih.1, ih.2] at this
      rw [B_rule, this, show (-1-(n+1+1:Nat)+1 : Int) = -1-(n+1:Nat) by omega,
        show (-1-(n+1+1:Nat)+2 : Int) = -1-n by omega,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  intro j hj
  have := (all (-1-j).toNat).1
  rwa [show (-1-((-1-j).toNat:Nat) : Int) = j by omega] at this

/-- If the first cell after the cut is wrong in the next row, it is wrong in this row. -/
private theorem back_zero {v w : Int → Bool} (h : Next v w) (west : ∀ j, j < 0 → w j = B j)
    (e : w 0 = false) : v 0 = false := by
  have key : ∀ P, P < 4 → (par 17 6 P).testBit 0 = false := by decide +kernel
  have bits : ∀ i : Nat, i < 5 → Nat.testBit 17 i = B (-5+i) := by decide +kernel
  obtain ⟨P, hP, f⟩ := exists_bits (fun i => v (-5+5+(6:Nat)+i)) 2
  have r := par_ok h (-5) 6 2 P (by omega) (fun i hi => by
    by_cases c : i = 5
    · subst c; exact (show Nat.testBit 17 5 = false by decide).trans e.symm
    · rw [bits i (by omega), west _ (by omega)]) f 0 (by omega)
  exact r.symm.trans (key P hP)

/-! ### The table -/

/-- So many cells after the cut are in the words of `stage n`. -/
private def len (n : Nat) : Nat := min (7*n) 38

/-- The cells after the cut, if it is right up to the cut in this row and in the `n` rows after it, and
the first cell after the cut is right too. Nothing is known about the last of these rows east of the
cut. -/
private def stage : Nat → List Nat
  | 0 => [0]
  | n+1 => (((stage n).flatMap fun w => [0, 1, 2, 3].map fun P =>
      par (17+32*w) (len n+5) P % 2^38).filter (·%2 == 1)).eraseDups

private theorem read_par {v w : Int → Bool} (h : Next v w) (west : ∀ j, j < 0 → w j = B j) {W l : Nat}
    (e : ∀ j : Nat, j < l → W.testBit j = w j) :
    ∃ P ∈ [0, 1, 2, 3], ∀ j : Nat, j < l+7 → (par (17+32*W) (l+5) P).testBit j = v j := by
  have bits : ∀ i : Nat, i < 5 → Nat.testBit 17 i = B (-5+i) := by decide +kernel
  obtain ⟨P, hP, f⟩ := exists_bits (fun i => v (-5+5+(l+5:Nat)+i)) 2
  refine ⟨P, by simp; omega, fun j hj => ?_⟩
  have r := par_ok h (-5) (C := 17+32*W) (l+5) 2 P (by omega) (fun i hi => ?_) f j (by omega)
  · rw [r]; congr 1; omega
  · by_cases c : i < 5
    · rw [west _ (by omega), ← bits i c, Nat.add_comm, show 32 = 2^5 from rfl,
        Nat.testBit_two_pow_mul_add _ (by omega), ite_eq_left c]
    · rw [Nat.add_comm, show 32 = 2^5 from rfl, Nat.testBit_two_pow_mul_add _ (by omega),
        ite_eq_right c, e _ (by omega)]
      congr 1; omega

private theorem stage_ok {u : Nat → Int → Bool} (h : ∀ t, Next (u t) (u (t+1)))
    (west : ∀ t j, j < 0 → u t j = B j) {T : Nat} (e : ∀ t, T ≤ t → u t 0 = true) :
    ∀ n t, T ≤ t → ∃ w ∈ stage n, ∀ j : Nat, j < len n → w.testBit j = u t j
  | 0, t, _ => ⟨0, by simp [stage], fun j hj => by simp [len] at hj⟩
  | n+1, t, ht => by
    obtain ⟨w, hw, f⟩ := stage_ok h west e n (t+1) (by omega)
    obtain ⟨P, hP, g⟩ := read_par (h t) (west _) f
    have cut (j : Nat) (hj : j < len (n+1)) : (par (17+32*w) (len n+5) P % 2^38).testBit j = u t j := by
      rw [len] at hj
      rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), g j (by rw [len]; omega)]; rfl
    refine ⟨_, ?_, cut⟩
    have odd := cut 0 (by rw [len]; omega)
    rw [Nat.testBit_zero, show ((0:Nat):Int) = 0 from rfl, e t ht, decide_eq_true_eq] at odd
    rw [stage, List.mem_eraseDups, List.mem_filter, List.mem_flatMap]
    exact ⟨⟨w, hw, List.mem_map.2 ⟨P, hP, rfl⟩⟩, by simpa using odd⟩

/-- The first wrong cell of the word `w` is `o`. For `o = 28` the first 28 cells are right. -/
private def wrongAt (w o : Nat) : Bool := (w ^^^ 146165697) % 2^28 % 2^(o+1) == 2^o % 2^28

private theorem wrongAt_ok {w o : Nat} {v : Int → Bool} (ho : o ≤ 28) (h : wrongAt w o = true)
    (e : ∀ j : Nat, j < 38 → w.testBit j = v j) :
    (∀ j : Nat, j < o → v j = B j) ∧ (o < 28 → v o ≠ B o) := by
  have bits : ∀ j : Nat, j < 28 → Nat.testBit 146165697 j = B j := by decide +kernel
  have r (j : Nat) (hj : j < 28) (l : j < o+1) : xor (v j) (B j) = decide (o = j) := by
    have := congrArg (Nat.testBit · j) (eq_of_beq h)
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_true hj,
      decide_eq_true l, Bool.true_and, e j (by omega), bits j hj] using this
  constructor
  · intro j hj
    have := r j (by omega) (by omega)
    rw [decide_eq_false (by omega)] at this
    revert this; cases v j <;> cases B j <;> simp
  · intro l c
    have := r o l (by omega)
    simp [c] at this

/-- The place of the first wrong cell in the row before. -/
private def swap (o : Nat) : Nat := if o = 19 then 22 else if o = 22 then 19 else o

private theorem turn : ((stage 10).all fun w => [19, 22, 28].any fun o => wrongAt w o &&
    [0, 1, 2, 3].all fun P => wrongAt (par (17+32*w) 43 P % 2^38) (swap o) &&
        (stage 10).contains (par (17+32*w) 43 P % 2^38)) = true := by
  decide +kernel

/-! ### The three motions -/

/-- The row is right up to the cut and its first wrong cell stands at the place `o`, or its first 28
cells are right and `o = 28`. Unless `o = 0`, the first 38 cells are in the table. -/
private def Row (v : Int → Bool) (o : Nat) : Prop := (∀ j, j < 0 → v j = B j) ∧
  (o = 0 ∧ v 0 = false ∨
    o ∈ [19, 22, 28] ∧ ∃ w ∈ stage 10, wrongAt w o = true ∧ ∀ j : Nat, j < 38 → w.testBit j = v j)

private theorem Row.right {v : Int → Bool} {o : Nat} (h : Row v o) :
    o ≤ 28 ∧ (∀ j : Int, j < o → v j = B j) ∧ (o < 28 → v o ≠ B o) := by
  rcases h.2 with ⟨rfl, e⟩ | ⟨m, w, -, f, g⟩
  · exact ⟨by omega, h.1, fun _ => by rw [show ((0:Nat):Int) = 0 from rfl, e]; decide⟩
  · have l : o ≤ 28 := by simp at m; omega
    obtain ⟨a, b⟩ := wrongAt_ok l f g
    refine ⟨l, fun j hj => ?_, b⟩
    by_cases c : j < 0
    · exact h.1 j c
    · have := a j.toNat (by omega)
      rwa [show (j.toNat:Int) = j by omega] at this

private theorem Row.unique {v : Int → Bool} {o q : Nat} (h : Row v o) (k : Row v q) : o = q := by
  obtain ⟨a, b, c⟩ := h.right
  obtain ⟨a', b', c'⟩ := k.right
  rcases Nat.lt_trichotomy o q with l | l | l
  · exact absurd (b' o (by omega)) (c (by omega))
  · exact l
  · exact absurd (b q (by omega)) (c' (by omega))

private theorem Row.congr {v w : Int → Bool} {o : Nat} (h : Row v o) (e : ∀ j, j < 38 → v j = w j) :
    Row w o := by
  refine ⟨fun j hj => by rw [← e j (by omega)]; exact h.1 j hj,
    h.2.imp (fun k => ⟨k.1, by rw [← e 0 (by omega)]; exact k.2⟩) ?_⟩
  rintro ⟨m, W, hW, f, g⟩
  exact ⟨m, W, hW, f, fun j hj => by rw [g j hj, e j (by omega)]⟩

private theorem swap_swap (o : Nat) : swap (swap o) = o := by
  by_cases a : o = 19
  · subst a; rfl
  · by_cases b : o = 22
    · subst b; rfl
    · simp [swap, a, b]

private theorem turns (o t : Nat) :
    (if (t+1)%2 = 0 then o else swap o) = swap (if t%2 = 0 then o else swap o) := by
  by_cases c : t%2 = 0
  · rw [ite_eq_left c, ite_eq_right (by omega)]
  · rw [ite_eq_right c, ite_eq_left (by omega), swap_swap]

private theorem table {w : Nat} (h : w ∈ stage 10) :
    ∃ o ∈ [19, 22, 28], wrongAt w o = true ∧ ∀ P ∈ [0, 1, 2, 3],
      wrongAt (par (17+32*w) 43 P % 2^38) (swap o) = true ∧ par (17+32*w) 43 P % 2^38 ∈ stage 10 := by
  obtain ⟨o, m, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 turn w h)
  rw [Bool.and_eq_true, List.all_eq_true] at e
  exact ⟨o, m, e.1, fun P hP => by simpa using e.2 P hP⟩

/-- The row before a row of the table. -/
private theorem Row.back {v w : Int → Bool} {o : Nat} (h : Next v w) (r : Row w o) :
    Row v (swap o) := by
  refine ⟨back_west h r.1, ?_⟩
  rcases r.2 with ⟨rfl, e⟩ | ⟨-, W, hW, f, g⟩
  · exact .inl ⟨rfl, back_zero h r.1 e⟩
  · obtain ⟨q, m, f', t⟩ := table hW
    obtain rfl := r.unique ⟨r.1, .inr ⟨m, W, hW, f', g⟩⟩
    obtain ⟨P, hP, e⟩ := read_par h r.1 g
    refine .inr ⟨?_, _, (t P hP).2, (t P hP).1, fun j hj => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m ⊢
      rcases m with rfl | rfl | rfl <;> simp [swap]
    · rw [Nat.testBit_mod_two_pow, decide_eq_true hj, e j (by omega)]; rfl

/-- If all rows are right up to the cut, the first wrong cell stands at one place in all of them, or at
two in turn. -/
private theorem rows {u : Nat → Int → Bool} (h : ∀ t, Next (u t) (u (t+1)))
    (west : ∀ t j, j < 0 → u t j = B j) :
    ∃ o, ∀ t, Row (u t) (if t%2 = 0 then o else swap o) := by
  have some (t : Nat) : ∃ o, Row (u t) o := by
    cases e : u t 0 with
    | false => exact ⟨0, west t, .inl ⟨rfl, e⟩⟩
    | true =>
      have later (n : Nat) : u (t+n) 0 = true := by
        induction n with
        | zero => exact e
        | succ n ih =>
          cases c : u (t+(n+1)) 0 with
          | false => rw [back_zero (h (t+n)) (west _) c] at ih; cases ih
          | true => rfl
      obtain ⟨W, hW, g⟩ := stage_ok h west (T := t) (fun v hv => by
        have := later (v-t)
        rwa [show t+(v-t) = v by omega] at this) 10 t (Nat.le_refl _)
      obtain ⟨o, m, f, -⟩ := table hW
      exact ⟨o, west t, .inr ⟨m, W, hW, f, fun j hj => g j (by simpa [len] using hj)⟩⟩
  obtain ⟨o, h0⟩ := some 0
  refine ⟨o, fun t => ?_⟩
  induction t with
  | zero => exact h0
  | succ t ih =>
    obtain ⟨q, r⟩ := some (t+1)
    have e := congrArg swap ((r.back (h t)).unique ih)
    rw [swap_swap, ← turns] at e
    rwa [e] at r

variable {x : Nat → Int → Bool} {z d δ r : Int}

private theorem tile_congr {t u : Nat} {i j : Int} (h : (z-i+6*t)%28 = (z-j+6*u)%28) :
    tile z t i = tile z u j := Q_congr h

/-- The tile obeys the rule. -/
theorem tile_rule (z : Int) : IsR30Z (tile z) := fun t i => by
  rw [rule, tile, tile, tile, tile, show z-(i-1)+6*t = z-i-1+6*t+2 by omega,
    show z-i+6*(t:Int) = z-i-1+6*t+1 by omega,
    show z-(i+1)+6*(t:Int) = z-i-1+6*t by omega, ← Q_rule]
  exact Q_congr (by omega)

private theorem tile_cut (ph : (z-r)%28 = 14) (t : Nat) (j : Int) :
    tile z t (r+6*t+j) = B j := Q_congr (by omega)

private theorem next_row (h : IsR30Z x) (r : Int) (t : Nat) :
    Next (fun j => x t (r+6*t+j)) (fun j => x (t+1) (r+6*(t+1:Nat)+j)) := fun j => by
  have := h t (r+6*(t+1:Nat)+j)
  rw [show r+6*(t+1:Nat)+j-1 = r+6*t+(j+5) by omega,
    show r+6*(t+1:Nat)+j+1 = r+6*t+(j+7) by omega] at this
  change x (t+1) (r+6*(t+1:Nat)+j) = _
  rw [this, show r+6*(t+1:Nat)+j = r+6*t+(j+6) by omega]
  rfl

private theorem moves {o : Nat} (ph : (z-r)%28 = 14)
    (h : ∀ t : Nat, Row (fun j => x t (r+6*t+j)) (if t%2 = 0 then o else swap o))
    (ne : o ≠ 28) :
    ((swap o-o:Int) = 0 ∨ (swap o-o:Int) = 3 ∨ (swap o-o:Int) = -3) ∧ Moves x z (r+o) (swap o-o) := by
  have m : o = 0 ∨ o = 19 ∨ o = 22 := by
    rcases (h 0).2 with c | c
    · exact .inl c.1
    · have := c.1
      simp at this; omega
  refine ⟨by rcases m with rfl | rfl | rfl <;> simp [swap], fun t => ?_⟩
  obtain ⟨-, a, b⟩ := (h t).right
  have e : r+o+6*t+(if t%2 = 0 then 0 else (swap o-o:Int)) =
      r+6*t+((if t%2 = 0 then o else swap o:Nat):Int) := by split <;> omega
  rw [e]
  refine ⟨fun i hi => ?_, ?_⟩
  · have := a (i-(r+6*t)) (by omega)
    rwa [← tile_cut ph t, show r+6*t+(i-(r+6*t)) = i by omega] at this
  · rw [tile_cut ph]
    exact b (by rcases m with rfl | rfl | rfl <;> simp [swap] <;> split <;> omega)

/-- It is enough that the cells west of a line of six cells a tick are right. -/
private theorem of_west (h : IsR30Z x) (ph : (z-r)%28 = 14)
    (west : ∀ (t : Nat) i, i < r+6*t → x t i = tile z t i) : Copy x z := by
  by_cases all : ∀ i, x 0 i = tile z 0 i
  · refine .inl fun t => ?_
    induction t with
    | zero => exact all
    | succ t ih => intro i; rw [h, ih, ih, ih, ← tile_rule]
  · obtain ⟨d, hd⟩ := Classical.not_forall.1 all
    have go (n : Nat) : ∀ r : Int, (z-r)%28 = 14 → d < r+n →
        (∀ (t : Nat) i, i < r+6*t → x t i = tile z t i) → Copy x z := by
      induction n with
      | zero => exact fun r _ l west => absurd (west 0 d (by omega)) hd
      | succ n ih =>
        intro r ph l west
        obtain ⟨o, k⟩ := rows (u := fun t j => x t (r+6*t+j)) (next_row h r) fun t j hj => by
          rw [← tile_cut ph t]; exact west t _ (by omega)
        by_cases c : o = 28
        · subst c
          refine ih (r+28) (by omega) (by omega) fun t i hi => ?_
          have := (k t).right.2.1 (i-(r+6*t)) (by rw [show swap 28 = 28 from rfl, ite_self]; omega)
          rwa [← tile_cut ph t, show r+6*t+(i-(r+6*t)) = i by omega] at this
        · exact .inr ⟨_, _, moves ph k c⟩
    exact go (d-r+1).toNat r ph (by omega) west

/-! ### From a pair to the first row -/

private theorem west_of (h : IsR30Z x) (c : Int) : West fun t j => x t (c-j) := fun t j => by
  change x (t+1) (c-(j+1:Nat)) = xor (x t (c-(j+2:Nat))) (x t (c-(j+1:Nat)) || x t (c-j))
  rw [h, rule, show c-(j+1:Nat)-1 = c-(j+2:Nat) by omega, show c-(j+1:Nat)+1 = c-j by omega]

private theorem next (h : IsR30Z x) {i : Int} {u : Nat} (one : ∀ t, u ≤ t → x t (i-1) = tile z t (i-1))
    (two : ∀ t, u ≤ t → x t (i-2) = tile z t (i-2)) {t : Nat} (ht : u+wait (z-i+6*u) ≤ t) :
    x t i = tile z t i := by
  have := next_column (west_of h (i+2)) (z := z-i-2) (j := 0) (u := u) (t := t)
    (fun t ht => by
      rw [show i+2-((0+3:Nat):Int) = i-1 by omega, one t ht]; exact Q_congr (by omega))
    (fun t ht => by
      rw [show i+2-((0+4:Nat):Int) = i-2 by omega, two t ht]; exact Q_congr (by omega))
    (by rwa [show z-i-2+((0:Nat)+2)+6*(u:Int) = z-i+6*u by omega])
  rw [show i+2-((0+2:Nat):Int) = i by omega] at this
  exact this.trans (Q_congr (by omega))

/-- From a place with the letter 23 on, six more columns are right after every tick. -/
private theorem six (h : IsR30Z x) {u : Nat} (ph : (z-r+6*u)%28 = 23)
    (ok : ∀ t, u ≤ t → ∀ i, i < r → x t i = tile z t i) (n : Nat) :
    ∀ t, u+n ≤ t → ∀ i, i < r+6*n → x t i = tile z t i := by
  induction n with
  | zero => exact fun t ht i hi => ok t (by omega) i (by omega)
  | succ n ih =>
    have more (k : Nat) : k < 6 → ∀ t, u+(n+1) ≤ t → ∀ i, i ≤ r+6*n+k → x t i = tile z t i := by
      induction k with
      | zero =>
        intro _ t ht i hi
        by_cases c : i < r+6*n
        · exact ih t (by omega) i c
        · refine next h (u := u+n) (fun v hv => ih v hv _ (by omega))
            (fun v hv => ih v hv _ (by omega)) ?_
          rw [wait, ite_eq_left (by omega)]; omega
      | succ k jh =>
        intro hk t ht i hi
        by_cases c : i ≤ r+6*n+k
        · exact jh (by omega) t ht i c
        · refine next h (u := u+(n+1)) (fun v hv => jh (by omega) v hv _ (by omega))
            (fun v hv => jh (by omega) v hv _ (by omega)) ?_
          rw [wait, ite_eq_right (by omega), ite_eq_left (by omega)]; omega
    exact fun t ht i hi => more 5 (by omega) t ht i (by omega)

private theorem of_pair (h : IsR30Z x) {a : Int} {T : Nat} (o : ∀ t : Nat, x (T+t) (a-t) = true)
    {c : Int} {S p : Nat} (hp : 0 < p) (lt : p < 36) (e : Repeat x c S p) : ∃ z, Copy x z := by
  obtain ⟨C, hC, hC'⟩ : ∃ C : Int, a ≤ C ∧ c+2 ≤ C := ⟨max a (c+2), by omega, by omega⟩
  have o' (t : Nat) : x (T+t) (C-((C-a).toNat+t:Nat)) = true := by
    rw [show C-(((C-a).toNat+t:Nat):Int) = a-t by omega]; exact o t
  obtain ⟨-, z, all⟩ := pair_below_36 (west_of h C) o' hp lt (b := (C-c).toNat) (S := S) fun t ht => by
    rw [show C-((C-c).toNat:Int) = c by omega, show C-(((C-c).toNat+1:Nat):Int) = c-1 by omega]
    exact e t ht
  have ok (t : Nat) (ht : S ≤ t) (i : Int) (hi : i ≤ c) : x t i = tile (z+C) t i := by
    have := all t ht (C-i).toNat (by omega) (by omega)
    rw [show C-((C-i).toNat:Int) = i by omega] at this
    exact this.trans (Q_congr (by omega))
  obtain ⟨q, lq, ph⟩ : ∃ q, q ≤ c+1 ∧ (z+C-q+6*S)%28 = 23 :=
    ⟨c+1-(c+1-(z+C+6*S-23))%28, by omega, by omega⟩
  have up := six h ph fun t ht i hi => ok t ht i (by omega)
  have ph' : (z+C-(q-6*S-19))%28 = 14 := by omega
  have down (n : Nat) : ∀ t : Nat, S ≤ t+n → ∀ i, i < q-6*S-19+6*t → x t i = tile (z+C) t i := by
    induction n with
    | zero => exact fun t ht i hi => up (t-S) t (by omega) i (by omega)
    | succ n ih =>
      intro t ht i hi
      have := back_west (next_row h (q-6*S-19) t) (fun j hj => by
        rw [← tile_cut ph' (t+1)]; exact ih (t+1) (by omega) _ (by omega)) (i-(q-6*S-19+6*t)) (by omega)
      rwa [← tile_cut ph' t, show q-6*S-19+6*t+(i-(q-6*S-19+6*t)) = i by omega] at this
  exact ⟨z+C, of_west h ph' fun t => down S t (by omega)⟩

/-! ### When a pair starts to repeat -/

/-- In the tile, and in the tile up to a moving wrong cell, two neighbouring columns repeat from the
tick `S` on after some number of ticks just when the row at the tick `S` is right up to them. They then
repeat after 14 ticks. -/
theorem onset (h : IsR30Z x) (k : Copy x z) (c : Int) (S : Nat) :
    (∃ p, 0 < p ∧ Repeat x c S p) ↔ ∀ i, i ≤ c → x S i = tile z S i := by
  constructor
  · rintro ⟨p, hp, e⟩ i hi
    have per := pair_west (west_of h c) (b := 0) (S := S) (p := p) (fun t ht => by
      simpa using e t ht) (c-i).toNat
    simp only [Nat.zero_add, show c-((c-i).toNat:Int) = i by omega] at per
    rcases k with all | ⟨d, δ, v, m⟩
    · exact all S i
    · have l := Nat.le_mul_of_pos_right (i-d+4).toNat hp
      have q := periodic_mul (f := fun t => x t i) per (14*(i-d+4).toNat) S (Nat.le_refl _)
      rw [Nat.mul_assoc] at q
      rw [← q, (m _).1 i (by split <;> omega)]
      exact tile_congr (by omega)
  · intro e
    have all : ∀ t, S ≤ t → ∀ i, i ≤ c → x t i = tile z t i := by
      rcases k with all | ⟨d, δ, v, m⟩
      · exact fun t _ i _ => all t i
      · intro t ht i hi
        have l : c < d+6*S+(if S%2 = 0 then 0 else δ) := Int.lt_of_not_ge fun l => (m S).2 (e _ l)
        refine (m t).1 i ?_
        by_cases c : t = S
        · subst c; omega
        · split at l <;> split <;> omega
    refine ⟨14, by omega, fun t ht => ?_⟩
    rw [all t ht c (by omega), all t ht (c-1) (by omega), all (t+14) (by omega) c (by omega),
      all (t+14) (by omega) (c-1) (by omega)]
    exact ⟨tile_congr (by omega), tile_congr (by omega)⟩

/-- A history with a black diagonal that moves west one cell a tick, in which two neighbouring columns
repeat after fewer than 36 ticks, is the tile, or the tile up to a first wrong cell in every row that
moves six cells a tick, or three and nine cells in turn. All these histories have such a diagonal and
such a pair. -/
theorem short_iff (h : IsR30Z x) : ((∃ (a : Int) (T : Nat), ∀ t : Nat, x (T+t) (a-t) = true) ∧
    ∃ c S p, 0 < p ∧ p < 36 ∧ Repeat x c S p) ↔ ∃ z, Copy x z := by
  constructor
  · rintro ⟨⟨a, T, o⟩, c, S, p, hp, lt, e⟩
    exact of_pair h o hp lt e
  · rintro ⟨z, k⟩
    obtain ⟨b, west⟩ : ∃ b : Int, ∀ (t : Nat) i, i ≤ b → x t i = tile z t i := by
      rcases k with all | ⟨d, δ, v, m⟩
      · exact ⟨0, fun t i _ => all t i⟩
      · exact ⟨d-4, fun t i hi => (m t).1 i (by split <;> omega)⟩
    refine ⟨⟨z-(z-b).toNat, (z-b).toNat, fun t => ?_⟩, b, 0, 14, by omega, by omega, fun t _ => ?_⟩
    · have black : ∀ m : Nat, m < 4 → Q (7*m) = true := by decide +kernel
      rw [west _ _ (by omega), ← black (((z-b).toNat+t)%4) (by omega)]
      exact Q_congr (by omega)
    · rw [west _ _ (by omega), west _ _ (by omega), west _ _ (by omega), west _ _ (by omega)]
      exact ⟨tile_congr (by omega), tile_congr (by omega)⟩

/-- If the first row is periodic from some cell on to the east, then no cell is wrong. -/
theorem periodic_right (h : IsR30Z x) (k : Copy x z) {l : Int} {q : Nat} (hq : 0 < q)
    (e : ∀ i, l ≤ i → x 0 (i+q) = x 0 i) : ∀ t i, x t i = tile z t i := by
  have per (t : Nat) : ∀ i, l+t ≤ i → x t (i+q) = x t i := by
    induction t with
    | zero => exact fun i hi => e i (by omega)
    | succ t ih =>
      intro i hi
      rw [h, h, show i+q-1 = i-1+q by omega, show i+q+1 = i+1+q by omega, ih _ (by omega),
        ih _ (by omega), ih _ (by omega)]
  have many (t : Nat) (i : Int) (hi : l+t ≤ i) (n : Nat) : x t (i+(n*q:Nat)) = x t i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul, Int.natCast_add, ← Int.add_assoc, per t _ (by omega), ih]
  rcases k with all | ⟨d, δ, v, m⟩
  · exact all
  · obtain ⟨t, ht⟩ : ∃ t : Nat, l-d+(28*q:Nat)+3 ≤ t := ⟨(l-d+(28*q:Nat)+3).toNat, by omega⟩
    have w := m t
    obtain ⟨D, e⟩ : ∃ D, D = d+6*t+(if t%2 = 0 then 0 else δ) := ⟨_, rfl⟩
    have far : l+t ≤ D-(28*q:Nat) := by rw [e]; split <;> omega
    rw [← e] at w
    have a := many t (D-(28*q:Nat)) far 28
    rw [Int.sub_add_cancel, w.1 (D-(28*q:Nat)) (by omega)] at a
    exact absurd (a.trans (tile_congr (by omega))) w.2

/-! ### The motions exist -/

/-- Every row is, up to a column `j`, the next row of `Rule30CenterLayer.back`. -/
private theorem past (y : Int → Bool) (j : Nat) {i : Int} (hi : i ≤ j) :
    evol (fun p => Rule30CenterLayer.back y j ((j : Int)+1-p).toNat) 1 i = y i := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (j : Int)-n := ⟨((j : Int)-i).toNat, by omega⟩
  change xor (Rule30CenterLayer.back y j _)
    (Rule30CenterLayer.back y j _ || Rule30CenterLayer.back y j _) = _
  rw [show ((j : Int)+1-((j : Int)-n-1)).toNat = n+2 by omega,
    show ((j : Int)+1-((j : Int)-n)).toNat = n+1 by omega,
    show ((j : Int)+1-((j : Int)-n+1)).toNat = n by omega]
  exact Rule30Realization.xor_xor_cancel _ _

private theorem finite (n : Nat) : ∀ (o : Nat) (r : Int), (o = 0 ∨ o = 19 ∨ o = 22) →
    ∃ y, ∀ t : Nat, t ≤ n → Row (fun j => evol y t (r+6*t+j)) (if t%2 = 0 then o else swap o) := by
  induction n with
  | zero =>
    intro o r ho
    have key : ∀ o, (o = 19 ∨ o = 22) → ((stage 10).any fun w => wrongAt w o) = true := by
      rintro o (rfl | rfl) <;> decide +kernel
    obtain ⟨w, hw⟩ : ∃ w, o = 0 ∧ w = 0 ∨ o ∈ [19, 22, 28] ∧ w ∈ stage 10 ∧ wrongAt w o = true := by
      rcases ho with c | c
      · exact ⟨0, .inl ⟨c, rfl⟩⟩
      · obtain ⟨w, m, f⟩ := List.any_eq_true.1 (key o c)
        exact ⟨w, .inr ⟨by simp; omega, m, f⟩⟩
    refine ⟨fun i => if i < r then B (i-r) else w.testBit (i-r).toNat, fun t ht => ?_⟩
    obtain rfl : t = 0 := by omega
    have e (j : Nat) : w.testBit j =
        if r+6*(0:Nat)+(j:Int) < r then B (r+6*(0:Nat)+j-r) else w.testBit (r+6*(0:Nat)+j-r).toNat := by
      rw [ite_eq_right (by omega)]; congr 1; omega
    refine ⟨fun j hj => ?_, ?_⟩
    · change (if r+6*(0:Nat)+j < r then B (r+6*(0:Nat)+j-r) else _) = _
      rw [ite_eq_left (by omega)]; congr 1; omega
    · rcases hw with ⟨c, rfl⟩ | ⟨m, hw, f⟩
      · exact .inl ⟨c, (e 0).symm.trans (Nat.zero_testBit 0)⟩
      · exact .inr ⟨m, w, hw, f, fun j _ => e j⟩
  | succ n ih =>
    intro o r ho
    obtain ⟨y, hy⟩ := ih (swap o) (r+6) (by rcases ho with rfl | rfl | rfl <;> simp [swap])
    obtain ⟨k, hk⟩ : ∃ k : Nat, r+7*n+50 ≤ k := ⟨(r+7*n+50).toNat, by omega⟩
    obtain ⟨v, hv⟩ : ∃ v, ∀ i, i ≤ (k : Int) → evol v 1 i = y i := ⟨_, fun i => past y k⟩
    have later (t : Nat) (i : Int) (h : i+t ≤ k) : evol v (t+1) i = evol y t i := by
      rw [← Rule30CenterLayer.evol_after]
      exact Rule30EtherEdgeZero.agree_cone (fun _ _ => rfl) (fun _ _ => rfl) k hv t i h
    refine ⟨v, fun t ht => ?_⟩
    have shift (t : Nat) (ht : t ≤ n) :
        Row (fun j => evol v (t+1) (r+6*(t+1:Nat)+j)) (if (t+1)%2 = 0 then o else swap o) := by
      have := (hy t ht).congr (w := fun j => evol v (t+1) (r+6*(t+1:Nat)+j)) fun j _ => by
        rw [later _ _ (by omega)]; congr 1; omega
      rwa [← apply_ite swap, ← turns] at this
    cases t with
    | zero =>
      have := (shift 0 (by omega)).back (next_row (x := evol v) (fun _ _ => rfl) r 0)
      rwa [turns, swap_swap] at this
    | succ t => exact shift t (by omega)

/-- Each of the three motions occurs in a history of the whole line. -/
theorem motions_exist (v : δ = 0 ∨ δ = 3 ∨ δ = -3) : ∃ x z d, IsR30Z x ∧ Moves x z d δ := by
  obtain ⟨o, ho, rfl⟩ : ∃ o : Nat, (o = 0 ∨ o = 19 ∨ o = 22) ∧ δ = swap o-o := by
    rcases v with rfl | rfl | rfl
    · exact ⟨0, by simp, rfl⟩
    · exact ⟨19, by simp, rfl⟩
    · exact ⟨22, by simp, rfl⟩
  have spec := fun n => (finite n o 0 ho).choose_spec
  obtain ⟨u, hu⟩ := Rule30BinaryLimits.limit_prefix fun n j => (finite n o 0 ho).choose j
  refine ⟨evol fun i => if i < 0 then B i else u i.toNat, 14, 0+o, fun _ _ => rfl,
    (moves (by decide) (fun t => ?_) (by omega)).2⟩
  obtain ⟨n, hn, e⟩ := hu (7*t+38) t
  refine (spec n t hn).congr fun j hj => (Rule30EtherEdgeZero.agree_cone (fun _ _ => rfl)
    (fun _ _ => rfl) (7*t+37) (fun i hi => ?_) t _ (by omega)).symm
  change (if i < 0 then B i else u i.toNat) = (finite n o 0 ho).choose i
  by_cases c : i < 0
  · rw [ite_eq_left c]
    have r : (finite n o 0 ho).choose (0+6*(0:Nat)+i) = B i := (spec n 0 (by omega)).1 i c
    rw [show (0+6*(0:Nat)+i : Int) = i by omega] at r
    exact r.symm
  · rw [ite_eq_right c, ← e i.toNat (by omega), show (i.toNat:Int) = i by omega]

end Ruliology.CellularAutomata.Rule30ShortPairs
