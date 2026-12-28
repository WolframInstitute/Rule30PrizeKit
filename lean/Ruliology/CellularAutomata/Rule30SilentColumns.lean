module

public import Ruliology.CellularAutomata.Rule30MovingWaves

/-!
# Rule 30 without periodic columns, and with words that no column, or not every column, reads

Two configurations made of tiles that move twelve cells to the right in twelve ticks. In both, no column is eventually periodic.

* `silent_configuration`: no column ever reads `111111` or `101001`. The configuration is `Rule30MovingWaves.TravellingCode.field` for a suitable
  code; every code gives the same two missing words (`field_silent`).
* `every_column_misses`: each column misses one of the words `11111`, `10011`, `00110`, `00000`. So no column reads all words of
  five colors. The tiles have 48 cells; from their cell 3 on they are the blocks `A4 C4 A4` and `C4 D4 A4` of the period-twelve family in
  `Rule30Y12CenterColumnTransducer`.

These are limits for arguments that use only that no column is eventually periodic: such an argument can not show that every word of six
colors returns, nor that some column reads all words of five colors. Both configurations have no leftmost black cell. For four and three
colors, with a leftmost black cell, see `Rule30ReturningWords`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SilentColumns

open Rule30Realization (evol)
open Rule30Jen (EventuallyPeriodic)
open Rule30RingOrbits
open Rule30MovingWaves.TravellingCode

/-! ### Reading a sliding pattern along a column -/

/-- What a column of a sliding pattern reads: the pattern moves with it, one cell per tick. -/
theorem evol_field (code : Int → Bool) (t : Nat) (i : Int) : evol (field code 0) t i = field code t (i - t) := by
  rw [← congrFun (orbit_field code t), orbit_evol, show i - (t : Int) + (t : Nat) = i by omega]

/-- Marks the numbers `q` for which `-q / 6` is a power of two. -/
noncomputable def sparse (q : Int) : Bool := @decide (∃ m : Nat, -q / 6 = 2 ^ m) (Classical.propDecidable _)

theorem sparse_true (q : Int) : sparse q = true ↔ ∃ m : Nat, -q / 6 = 2 ^ m := by
  unfold sparse; exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- A sequence that shows `sparse` along an arithmetic progression of steps 6 is not eventually periodic. -/
theorem not_periodic_of_sparse {f : Nat → Bool} {a w : Nat} {d : Int} {b : Bool} (hw : 0 < w)
    (h : ∀ n : Nat, f (a + w * n) = xor b (sparse (d - 6 * n))) : ¬ EventuallyPeriodic f := by
  rintro ⟨T, p, hp, per⟩
  have many : ∀ m t, T ≤ t → f (t + m * p) = f t := by
    intro m
    induction m with
    | zero => intro t _; rw [Nat.zero_mul, Nat.add_zero]
    | succ m ih => intro t ht; rw [Nat.succ_mul, ← Nat.add_assoc, per _ (by omega), ih t ht]
  obtain ⟨s, hs⟩ : ∃ s : Nat, s = T + p + d.natAbs + 1 := ⟨_, rfl⟩
  have big : s < 2 ^ s := Nat.lt_two_pow_self
  have cast : ∀ m : Nat, ((2 ^ m : Nat) : Int) = 2 ^ m := fun m => by simp
  obtain ⟨n, hn⟩ : ∃ n : Nat, (n : Int) = 2 ^ s - -d / 6 :=
    ⟨((2 ^ s : Nat) - -d / 6 : Int).toNat, by rw [Int.toNat_of_nonneg (by omega), cast]⟩
  have le : n ≤ w * n := Nat.le_mul_of_pos_left _ hw
  have cs := cast s
  have e := many w (a + w * n) (by omega)
  rw [Nat.add_assoc, ← Nat.mul_add, h, h, (sparse_true (d - 6 * n)).mpr ⟨s, by omega⟩] at e
  have e : sparse (d - 6 * (n + p : Nat)) = true := by
    revert e; cases b <;> cases sparse (d - 6 * (n + p : Nat)) <;> simp
  obtain ⟨u, hu⟩ := (sparse_true _).mp e
  have cu := cast u
  have hu' : 2 ^ u = 2 ^ s + p := by omega
  have lt : s < u := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have two : 2 ^ (s + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) lt
  rw [Nat.pow_succ] at two
  omega

/-! ### No column reads 111111 or 101001 -/

/-- The colors read from the cell `34 + r` of two neighboring tiles on, from tick `t` on, are the bits of `v`. -/
def reads (a b : Bool) (r t v : Nat) : Bool := (List.range 6).all fun k => joined a b (34 + r - k) (t + k) == v.testBit k

/-- 63 is `111111`, and 37 is `101001` (first color = lowest bit). -/
theorem reads_check : ∀ a b : Bool, ∀ r : Fin 34, ∀ t : Fin 12, reads a b r t 63 = false ∧ reads a b r t 37 = false := by
  decide +kernel

theorem field_joined (code : Int → Bool) (t : Nat) (i : Int) (k : Nat) (hk : k ≤ 34) :
    field code t (i - k) = joined (code (i / 34 - 1)) (code (i / 34)) (34 + (i % 34).toNat - k) t := by
  by_cases h : 34 + (i % 34).toNat - k < 34
  · rw [field, joined, ite_eq_left h, show (i - (k : Int)) / 34 = i / 34 - 1 by omega,
      show ((i - (k : Int)) % 34).toNat = 34 + (i % 34).toNat - k by omega]
  · rw [field, joined, ite_eq_right h, show (i - (k : Int)) / 34 = i / 34 by omega,
      show ((i - (k : Int)) % 34).toNat = 34 + (i % 34).toNat - k - 34 by omega]

theorem field_misses (code : Int → Bool) (v : Nat) (hv : v = 63 ∨ v = 37) (i : Int) (t : Nat) :
    ¬ ∀ k, k < 6 → evol (field code 0) (t + k) i = v.testBit k := by
  intro h
  have g : reads (code ((i - t) / 34 - 1)) (code ((i - t) / 34)) ((i - t) % 34).toNat (t % 12) v = true := by
    refine List.all_eq_true.mpr fun k hk => ?_
    have hk : k < 6 := List.mem_range.mp hk
    have e := h k hk
    rw [evol_field, show i - ((t + k : Nat) : Int) = i - t - k by omega, field_joined code _ _ _ (by omega), ← joined_mod] at e
    rw [← joined_mod, show (t % 12 + k) % 12 = (t + k) % 12 by omega, e]
    exact beq_self_eq_true _
  have w := reads_check (code ((i - t) / 34 - 1)) (code ((i - t) / 34)) ⟨((i - t) % 34).toNat, by omega⟩ ⟨t % 12, by omega⟩
  rcases hv with rfl | rfl
  · exact Bool.noConfusion (g.symm.trans w.1)
  · exact Bool.noConfusion (g.symm.trans w.2)

/-- Every row made of the tiles of `Rule30MovingWaves`, in any order: no column ever reads `111111` or `101001`. -/
theorem field_silent (code : Int → Bool) (i : Int) (t : Nat) :
    (¬ ∀ k, k < 6 → evol (field code 0) (t + k) i = [true, true, true, true, true, true].getD k false) ∧
    ¬ ∀ k, k < 6 → evol (field code 0) (t + k) i = [true, false, true, false, false, true].getD k false := by
  have a : ∀ k, k < 6 → [true, true, true, true, true, true].getD k false = (63 : Nat).testBit k := by decide
  have b : ∀ k, k < 6 → [true, false, true, false, false, true].getD k false = (37 : Nat).testBit k := by decide
  exact ⟨fun h => field_misses code 63 (.inl rfl) i t fun k hk => (h k hk).trans (a k hk),
    fun h => field_misses code 37 (.inr rfl) i t fun k hk => (h k hk).trans (b k hk)⟩

/-- The cells 20 and 21 of a tile show which tile it is. -/
theorem show_tile : ∀ b : Bool, ∀ r : Fin 2, profile b (20 + r) 0 = b := by decide

theorem field_not_periodic (i : Int) : ¬ EventuallyPeriodic fun t => evol (field sparse 0) t i := by
  obtain ⟨e, r, hr, he⟩ : ∃ (e : Int) (r : Nat), r < 2 ∧ i = 2 * e + 20 + r := ⟨(i - 20) / 2, ((i - 20) % 2).toNat, by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : Nat, (m : Int) = 3 * e + 17 * e.natAbs := ⟨(3 * e + 17 * e.natAbs).toNat, by omega⟩
  refine not_periodic_of_sparse (a := 12 * m) (w := 204) (d := -e - 6 * e.natAbs) (b := false) (by decide) fun n => ?_
  show evol _ _ _ = _
  rw [evol_field, show 12 * m + 204 * n = 0 + 12 * (m + 17 * n) by omega, field_add_mul_twelve, field,
    show (i - ((0 + 12 * (m + 17 * n) : Nat) : Int)) / 34 = -e - 6 * e.natAbs - 6 * n by omega,
    show ((i - ((0 + 12 * (m + 17 * n) : Nat) : Int)) % 34).toNat = 20 + r by omega, show_tile _ ⟨r, hr⟩]
  exact (Bool.false_xor _).symm

/-- **Words that never occur.** Some configuration of rule 30 has no eventually periodic column, and none of its columns ever reads
`111111` or `101001`. -/
theorem silent_configuration : ∃ x : Int → Bool, (∀ i, ¬ EventuallyPeriodic fun t => evol x t i) ∧
    ∀ (i : Int) (t : Nat),
      (¬ ∀ k, k < 6 → evol x (t + k) i = [true, true, true, true, true, true].getD k false) ∧
      ¬ ∀ k, k < 6 → evol x (t + k) i = [true, false, true, false, false, true].getD k false :=
  ⟨field sparse 0, field_not_periodic, field_silent sparse⟩

/-! ### Every column misses a word of five colors -/

/-- The tiles of 48 cells, moving with the pattern: cell `r`, the colors at twelve ticks (first tick = lowest bit). -/
def zeroCells : List Nat :=
  [2738, 2986, 1131, 2644, 3674, 2406, 2389, 1493, 1327, 2864, 3240, 2728,
   2772, 3372, 2738, 2986, 1131, 2644, 3674, 2406, 2389, 1493, 1323, 2868,
   3242, 2734, 2769, 1321, 1721, 2469, 1381, 1367, 2772, 3372, 2738, 2986,
   1131, 2644, 3674, 2406, 2389, 1493, 1327, 2864, 3240, 2728, 2772, 3372]

def oneCells : List Nat :=
  [2738, 2986, 1131, 2644, 3674, 2406, 2389, 1493, 1323, 2868, 3242, 2734,
   2769, 1321, 1721, 2469, 1381, 1367, 3028, 3116, 2610, 2602, 1323, 2868,
   3242, 2734, 2769, 1321, 1721, 2469, 1381, 1367, 2772, 3372, 2738, 2986,
   1131, 2644, 3674, 2406, 2389, 1493, 1327, 2864, 3240, 2728, 2772, 3372]

def cell (b : Bool) (r t : Nat) : Bool := ((if b then oneCells else zeroCells).getD r 0).testBit (t % 12)

def pair (a b : Bool) (r t : Nat) : Bool := if r < 48 then cell a r t else cell b (r - 48) t

theorem cell_mod (b : Bool) (r t : Nat) : cell b r (t % 12) = cell b r t := by simp only [cell, Nat.mod_mod]

theorem pair_mod (a b : Bool) (r t : Nat) : pair a b r (t % 12) = pair a b r t := by simp only [pair, cell_mod]

theorem step_check : ∀ a b : Bool, ∀ r : Fin 48, ∀ t : Fin 12,
    cell a r (t + 1) = xor (pair a b r t) (pair a b (r + 1) t || pair a b (r + 2) t) := by decide +kernel

/-- The row of the tiles `code`, moving with the pattern, at tick `t`. -/
def wave (code : Int → Bool) (t : Nat) (i : Int) : Bool := cell (code (i / 48)) (i % 48).toNat t

theorem wave_pair (code : Int → Bool) (t : Nat) (q : Int) (r : Nat) (hr : r < 96) :
    wave code t (48 * q + r) = pair (code q) (code (q + 1)) r t := by
  by_cases h : r < 48
  · rw [wave, pair, ite_eq_left h, show (48 * q + (r : Int)) / 48 = q by omega, show ((48 * q + (r : Int)) % 48).toNat = r by omega]
  · rw [wave, pair, ite_eq_right h, show (48 * q + (r : Int)) / 48 = q + 1 by omega,
      show ((48 * q + (r : Int)) % 48).toNat = r - 48 by omega]

theorem orbit_wave (code : Int → Bool) : ∀ t : Nat, orbit (wave code 0) t = wave code t
  | 0 => rfl
  | t + 1 => by
    rw [orbit, orbit_wave code t]
    funext i
    obtain ⟨q, r, hr, rfl⟩ : ∃ (q : Int) (r : Nat), r < 48 ∧ i = 48 * q + r := ⟨i / 48, (i % 48).toNat, by omega, by omega⟩
    show xor (wave code t _) (wave code t _ || wave code t _) = _
    have c := step_check (code q) (code (q + 1)) ⟨r, hr⟩ ⟨t % 12, by omega⟩
    simp only [pair_mod] at c
    rw [← cell_mod, show (t % 12 + 1) % 12 = (t + 1) % 12 by omega, cell_mod] at c
    rw [show 48 * q + (r : Int) + 1 = 48 * q + (r + 1 : Nat) by omega, show 48 * q + (r : Int) + 2 = 48 * q + (r + 2 : Nat) by omega,
      wave_pair _ _ _ _ (by omega), wave_pair _ _ _ _ (by omega), wave_pair _ _ _ _ (by omega), wave_pair _ _ _ _ (by omega), ← c, pair,
      ite_eq_left hr]

theorem evol_wave (code : Int → Bool) (t : Nat) (i : Int) : evol (wave code 0) t i = wave code t (i - t) := by
  rw [← congrFun (orbit_wave code t), orbit_evol, show i - (t : Int) + (t : Nat) = i by omega]

/-- The word that the columns of each class modulo 12 miss (first color = lowest bit): 31 is `11111`, 25 is `10011`, 12 is `00110`. -/
def missed (c : Nat) : Nat := [31, 25, 31, 25, 12, 31, 0, 25, 31, 31, 12, 31].getD c 0

def reads5 (a b : Bool) (r t v : Nat) : Bool := (List.range 5).all fun k => pair a b (48 + r - k) (t + k) == v.testBit k

theorem reads5_check : ∀ a b : Bool, ∀ r : Fin 48, ∀ t : Fin 12, reads5 a b r t (missed ((r + t) % 12)) = false := by
  decide +kernel

theorem wave_misses (code : Int → Bool) (i : Int) (t : Nat) :
    ¬ ∀ k, k < 5 → evol (wave code 0) (t + k) i = (missed (i % 12).toNat).testBit k := by
  intro h
  obtain ⟨q, r, hr, hq⟩ : ∃ (q : Int) (r : Nat), r < 48 ∧ i - t = 48 * (q + 1) + r :=
    ⟨(i - t) / 48 - 1, ((i - t) % 48).toNat, by omega, by omega⟩
  have g : reads5 (code q) (code (q + 1)) r (t % 12) (missed ((r + t % 12) % 12)) = true := by
    refine List.all_eq_true.mpr fun k hk => ?_
    have hk : k < 5 := List.mem_range.mp hk
    have e := h k hk
    rw [evol_wave, show i - ((t + k : Nat) : Int) = 48 * q + (48 + r - k : Nat) by omega, wave_pair _ _ _ _ (by omega)] at e
    rw [← pair_mod, show (t % 12 + k) % 12 = (t + k) % 12 by omega, pair_mod, e, show (r + t % 12) % 12 = (i % 12).toNat by omega]
    exact beq_self_eq_true _
  exact Bool.noConfusion (g.symm.trans (reads5_check _ _ ⟨r, hr⟩ ⟨t % 12, by omega⟩))

/-- For each class of columns modulo 12, a cell and a tick that show which tile it is. -/
def spotCell (c : Nat) : Nat := [12, 13, 14, 15, 15, 17, 17, 18, 20, 21, 21, 10].getD c 0
def spotTick (c : Nat) : Nat := [0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1].getD c 0

theorem spot_check : ∀ c : Fin 12, spotCell c < 48 ∧ (spotCell c + spotTick c) % 12 = c ∧
    ∀ b : Bool, cell b (spotCell c) (spotTick c) = xor (cell false (spotCell c) (spotTick c)) b := by decide

theorem wave_not_periodic (i : Int) : ¬ EventuallyPeriodic fun t => evol (wave sparse 0) t i := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 12, (c.val : Int) = i % 12 := ⟨⟨(i % 12).toNat, by omega⟩, by show ((i % 12).toNat : Int) = _; omega⟩
  obtain ⟨h1, h2, h3⟩ := spot_check c
  generalize spotCell c = r at h1 h2 h3
  generalize spotTick c = s at h2 h3
  obtain ⟨e, he⟩ : ∃ e : Int, i = 12 * e + r + s := ⟨(i - r - s) / 12, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : Nat, (m : Int) = e + 4 * e.natAbs := ⟨(e + 4 * e.natAbs).toNat, by omega⟩
  refine not_periodic_of_sparse (a := s + 12 * m) (w := 288) (d := -e.natAbs) (b := cell false r s) (by decide) fun n => ?_
  show evol _ _ _ = _
  rw [evol_wave, show i - ((s + 12 * m + 288 * n : Nat) : Int) = 48 * (-(e.natAbs : Int) - 6 * n) + r by omega,
    wave_pair _ _ _ _ (by omega), pair, ite_eq_left h1, ← cell_mod, show (s + 12 * m + 288 * n) % 12 = s % 12 by omega, cell_mod, h3]

theorem missed_words : ∀ c : Fin 12, ∃ u ∈ [[true, true, true, true, true], [true, false, false, true, true],
    [false, false, true, true, false], [false, false, false, false, false]], ∀ k : Fin 5, u.getD k false = (missed c).testBit k := by decide

/-- **No column reads everything.** Some configuration of rule 30 has no eventually periodic column, and each of its columns misses one of
the words `11111`, `10011`, `00110`, `00000` at all times. -/
theorem every_column_misses : ∃ x : Int → Bool, (∀ i, ¬ EventuallyPeriodic fun t => evol x t i) ∧
    ∀ i : Int, ∃ u ∈ [[true, true, true, true, true], [true, false, false, true, true], [false, false, true, true, false],
      [false, false, false, false, false]], ∀ t : Nat, ¬ ∀ k, k < 5 → evol x (t + k) i = u.getD k false := by
  refine ⟨wave sparse 0, wave_not_periodic, fun i => ?_⟩
  obtain ⟨u, hu, e⟩ := missed_words ⟨(i % 12).toNat, by omega⟩
  exact ⟨u, hu, fun t h => wave_misses sparse i t fun k hk => (h k hk).trans (e ⟨k, hk⟩)⟩

end Ruliology.CellularAutomata.Rule30SilentColumns
