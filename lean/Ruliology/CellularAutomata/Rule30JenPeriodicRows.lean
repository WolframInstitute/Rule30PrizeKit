module

public import Ruliology.CellularAutomata.Rule30GateTrapWords
public import Ruliology.CellularAutomata.Rule30NineStepQuadruple
public import Ruliology.CellularAutomata.Rule30RingOrbits
public import Ruliology.CellularAutomata.Rule30SmallWidthFactors
public import Ruliology.CellularAutomata.Rule30TwoColumns
public import Ruliology.CellularAutomata.Rule30WallLocking

/-!
# At most one column repeats after a finite change of a periodic row

By Jen's theorem at most one column of the history of a finite row repeats. There the row stands in a
white sea. Here the white sea is replaced by a row `e` of spatial period 1, 2, 3, 4, 5, 6, 8 or 10. A
column repeats if it does so from some tick on. The history of `e` is the undisturbed one, and a cell is
wrong if it differs from it.

* `one_column`: change finitely many cells of `e`, at least one. Then at most one column repeats, unless
  `e` runs into the checkerboard; in that case every column becomes constant.
* `two_columns`: let a row be equal to `e` far to the west, with anything to the east. If two columns of
  its history repeat, then every column does, and each fixed western half-line becomes and stays the
  undisturbed history.

The next four are for a row `e` that does not run into the checkerboard.

* `same_iff`: let the spatial period be 1, 2, 3, 4, 5 or 6, and let a row be equal to `e` far to the
  west, with anything to the east. Two columns of its history repeat exactly when no cell is wrong at
  tick 7.
* `fast_iff`: let a row be equal to `e` at all columns below `a`, with anything from `a` on. Two columns
  of its history repeat exactly when no cell `(t, x)` with `4 * (x - a) + 468 < 5 * t` is wrong.
* `west_of_difference`: if such a cell is wrong, then the wrong cells go west without end, one column in
  three ticks or faster, up to a constant.
* `spreads`: after a finite change of at least one cell the outermost wrong cells of row `N` are at
  least `4 * N / 3` columns apart, up to a constant.

Two examples show the limits.

* `slowest`: after one cell of the row `11100` is flipped, the wrong cells go west no faster than one
  column in three ticks.
* `seven_eleven`: for every multiple of 7 and for every multiple of 11 there is a row that never runs
  into the checkerboard, and yet two columns repeat after one of its cells is flipped.

If two columns repeat, then from some tick on all columns up to some column `c` are right
(`Rule30TwoColumns.background_iff`). Nothing is known of the cells east of `c`. A search keeps every
window that can stand there while the columns up to `c` stay right. Let `e` stay off the checkerboard.
After tick 49 the search finds that column `c + 1` is right after at most three ticks, and column
`c + 5` after at most four. So the right part grows faster than light. But the last changed cell moves
one cell east at every tick and would be overtaken.

At the spatial periods 1 to 6 no wait is needed from tick 7 on. So as soon as the columns up to `c` are
right for good, the whole row is right. The same then holds one tick earlier, and so on back to tick 7.

The speed comes from the same search. Let cell `c` be wrong after six ticks in which all columns up to
`c` were right. Then cell `c - 3` is wrong at most nine ticks later, and the columns up to it were right
until then (`onward`). This step repeats itself.

The search is run on rings of 4, 5, 6, 8 and 10 cells, read as numbers. Spatial periods 9 and 12 stay
open: there suitable cells farther east can hold a wrong cell beside column `c` for many ticks, and no
search of this kind has ended.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30JenPeriodicRows

open Rule30Jen Rule30Realization Rule30Settling Rule30TwoColumns
open Rule30GateTrapWords (maskN maskN_spec)
open Rule30InverseSpatialPeriod (Period)
open Rule30MultiStrainHealing (altZ evol_altZ_shield_and_two_ninths_invasion)
open Rule30NineStepQuadruple (packBits packBits_lt testBit_packBits testBit_packBits_ge evolBits
  packBits_evol_one)
open Rule30SmallWidthFactors (ringCfg)
open Rule30WallLocking (exists_exactRight_of_bound periodic_mul_dvd)

variable {y e r : Row} {c : Int} {L W : Nat}

/-! ### Rows of spatial period `L` as numbers

`packBits r c n` is the number spelled by the `n` cells of `r` from column `c` on, the cell at `c`
lowest. -/

private theorem bit (r : Row) (c : Int) (n k : Nat) :
    (packBits r c n).testBit k = (decide (k < n) && r (c + k)) := by
  by_cases h : k < n
  · rw [testBit_packBits _ _ _ _ h, decide_eq_true h, Bool.true_and]
  · rw [testBit_packBits_ge _ _ _ _ (by omega), decide_eq_false h, Bool.false_and]

private theorem pack_add (r : Row) (c : Int) (a b : Nat) :
    packBits r c (a + b) = packBits r c a + 2 ^ a * packBits r (c + a) b := by
  induction b with
  | zero => simp [packBits]
  | succ b ih =>
    rw [← Nat.add_assoc, packBits, packBits, ih, Nat.mul_add, Nat.add_assoc, Nat.pow_add,
      show c + (a : Int) + b = c + ((a + b : Nat) : Int) by omega]
    split <;> simp

private theorem pack_low (r : Row) (c : Int) (a b : Nat) :
    packBits r c (a + b) % 2 ^ a = packBits r c a := by
  rw [pack_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (packBits_lt r c a)]

private theorem pack_high (r : Row) (c : Int) (a b : Nat) :
    packBits r c (a + b) >>> a = packBits r (c + a) b := by
  rw [pack_add, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos a),
    Nat.div_eq_of_lt (packBits_lt r c a), Nat.zero_add]

private theorem pack_round (per : Period r L) (c : Int) (n : Nat) :
    packBits r (c + L) n = packBits r c n := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [bit, bit, show c + (L : Int) + k = c + k + L by omega, per]

/-- `n` cells of the next row, from the `n + 2` cells above them. -/
private def tick (n x : Nat) : Nat := evolBits x &&& (2 ^ n - 1)

/-- Two copies of a ring of `L` cells side by side, and one more cell. -/
private def copies (L m : Nat) : Nat := m + 2 ^ L * (m + 2 ^ L * (m % 2))

/-- The ring seen from the next column. -/
private def rot (L m : Nat) : Nat := (copies L m >>> 1) % 2 ^ L

/-- One tick of the ring. -/
private def turn (L m : Nat) : Nat := tick L (copies L m >>> (L - 1))

private theorem pack_copies (pos : 0 < L) (per : Period r L) (c : Int) :
    packBits r c (L + (L + 1)) = copies L (packBits r c L) := by
  have one := pack_low r c 1 (L - 1)
  rw [show 1 + (L - 1) = L by omega, show 2 ^ 1 = 2 from rfl] at one
  rw [pack_add, pack_add, pack_round per, pack_round per, pack_round per, ← one]; rfl

private theorem pack_rot (pos : 0 < L) (per : Period r L) (c : Int) :
    packBits r (c + 1) L = rot L (packBits r c L) := by
  have h := pack_high r c 1 (L + L)
  rw [show 1 + (L + L) = L + (L + 1) by omega, pack_copies pos per] at h
  rw [rot, h]
  exact (pack_low _ _ _ _).symm

private theorem pack_turn (pos : 0 < L) (per : Period r L) (c : Int) :
    packBits (evol r 1) c L = turn L (packBits r c L) := by
  have h := pack_high r c (L - 1) (L + 2)
  rw [show L - 1 + (L + 2) = L + (L + 1) by omega, pack_copies pos per] at h
  rw [turn, h, tick, packBits_evol_one, show c + ((L - 1 : Nat) : Int) + 1 = c + L by omega,
    pack_round (later_period per 1)]

private def turns (L : Nat) : Nat → Nat → Nat
  | 0, m => m
  | t + 1, m => turn L (turns L t m)

private theorem pack_turns (pos : 0 < L) (per : Period e L) (t s : Nat) (c : Int) :
    packBits (evol e (t + s)) c L = turns L s (packBits (evol e t) c L) := by
  induction s with
  | zero => rfl
  | succ s ih => rw [turns, ← ih, ← pack_turn pos (later_period per (t + s))]; rfl

/-! ### A search for the next column

Let the columns up to `c` be right, that is, equal to the undisturbed history `e`, and read the
undisturbed row as a ring `m` seen from column `c`. Nothing is known of the cells to the east. A list
holds every number that the `W` cells after column `c` can spell. -/

/-- Column `c` stays right over the next tick: it is black, or the cell after it is right. -/
private def calm (m v : Nat) : Bool := m.testBit 0 || v.testBit 0 == m.testBit 1

/-- The same numbers, each once. Short windows are read off a bitmap, which is quicker. -/
private def once (W : Nat) (l : List Nat) : List Nat :=
  if W ≤ 8 then (List.range (2 ^ W)).filter (maskN l).testBit else l.eraseDups

/-- The windows that can follow those of a list while column `c` stays right. -/
private def slides (W m : Nat) (l : List Nat) : List Nat :=
  once W ((l.filter (calm m)).flatMap fun v =>
    [tick W (m % 2 + 2 * v), tick W (m % 2 + 2 * (v + 2 ^ W))])

/-- Within `F` ticks no window of the list is left. -/
private def dies (L W : Nat) : Nat → Nat → List Nat → Bool
  | 0, _, l => l.isEmpty
  | F + 1, m, l => l.isEmpty || dies L W F (turn L m) (slides W m l)

/-- Keep the windows that have the property `good` for `w` ticks. Those that then have the property
`bad` break column `c` within `F` more ticks. -/
private def held (L W F : Nat) (good bad : Nat → Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0, m, l => dies L W F m (l.filter (bad m))
  | w + 1, m, l => held L W F good bad w (turn L m) (slides W m (l.filter (good m)))

private theorem calm_iff (hL : 2 ≤ L) (hW : 0 < W) {t : Nat} (a : evol y t (c - 1) = evol e t (c - 1))
    (b : evol y t c = evol e t c) : evol y (t + 1) c = evol e (t + 1) c ↔
      calm (packBits (evol e t) c L) (packBits (evol y t) (c + 1) W) = true := by
  unfold calm
  rw [bit, bit, bit, decide_eq_true hW, decide_eq_true (show 0 < L by omega),
    decide_eq_true (show 1 < L by omega)]
  simp only [Int.natCast_zero, Int.add_zero, Bool.true_and, Int.natCast_one]
  show rule (evol y t (c - 1)) (evol y t c) (evol y t (c + 1)) =
    rule (evol e t (c - 1)) (evol e t c) (evol e t (c + 1)) ↔ _
  rw [a, b]
  cases evol e t (c - 1) <;> cases evol e t c <;> cases evol y t (c + 1) <;>
    cases evol e t (c + 1) <;> decide

private theorem maskN_mem {l : List Nat} {n : Nat} (h : n ∈ l) : (maskN l).testBit n = true := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a l ih =>
    rw [maskN, Nat.testBit_or, Nat.testBit_two_pow]
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · rw [ih h, Bool.or_true]

private theorem once_mem {l : List Nat} {n : Nat} (lt : n < 2 ^ W) (h : n ∈ l) : n ∈ once W l := by
  unfold once
  split
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr lt, maskN_mem h⟩
  · exact List.mem_eraseDups.mpr h

private theorem slides_ok (pos : 0 < L) {t : Nat} {l : List Nat} (b : evol y t c = evol e t c)
    (q : calm (packBits (evol e t) c L) (packBits (evol y t) (c + 1) W) = true)
    (h : packBits (evol y t) (c + 1) W ∈ l) :
    packBits (evol y (t + 1)) (c + 1) W ∈ slides W (packBits (evol e t) c L) l := by
  have first : packBits (evol y t) c 1 = packBits (evol e t) c L % 2 := by
    have := pack_low (evol e t) c 1 (L - 1)
    rw [show 1 + (L - 1) = L by omega] at this
    rw [show 2 = 2 ^ 1 from rfl, this]
    show 0 + _ = 0 + _
    rw [Int.natCast_zero, Int.add_zero, b]
  have next : packBits (evol y (t + 1)) (c + 1) W = tick W (packBits (evol e t) c L % 2 + 2 *
      (packBits (evol y t) (c + 1) W + 2 ^ W * packBits (evol y t) (c + 1 + W) 1)) := by
    show packBits (evol (evol y t) 1) (c + 1) W = _
    rw [← packBits_evol_one, show W + 2 = 1 + (W + 1) by omega, pack_add, first, pack_add]
    rfl
  refine once_mem (packBits_lt _ _ _) (List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨h, q⟩, ?_⟩)
  have z := packBits_lt (evol y t) (c + 1 + W) 1
  rw [next]
  rcases (show packBits (evol y t) (c + 1 + W) 1 = 0 ∨
    packBits (evol y t) (c + 1 + W) 1 = 1 by omega) with z | z <;>
    rw [z] <;> simp

/-- From tick `T` on the columns up to `c` are right. -/
private def Right (y e : Row) (c : Int) (T : Nat) : Prop :=
  ∀ t, T ≤ t → ∀ i, i ≤ c → evol y t i = evol e t i

/-- From tick `T` through tick `U` the columns up to `c` are right. -/
private def Through (y e : Row) (c : Int) (T U : Nat) : Prop :=
  ∀ t, T ≤ t → t ≤ U → ∀ i, i ≤ c → evol y t i = evol e t i

private theorem Through.calm {T U : Nat} (h : Through y e c T U) (hL : 2 ≤ L) (hW : 0 < W) {t : Nat}
    (ht : T ≤ t) (hu : t < U) :
    Rule30JenPeriodicRows.calm (packBits (evol e t) c L) (packBits (evol y t) (c + 1) W) = true :=
  (calm_iff hL hW (h t ht (by omega) _ (by omega)) (h t ht (by omega) c (Int.le_refl _))).mp
    (h (t + 1) (by omega) hu c (Int.le_refl _))

private theorem dies_ok (hL : 2 ≤ L) (hW : 0 < W) (per : Period e L) {F t : Nat} {l : List Nat}
    (d : dies L W F (packBits (evol e t) c L) l = true) (h : Through y e c t (t + F)) :
    packBits (evol y t) (c + 1) W ∉ l := by
  induction F generalizing t l with
  | zero => intro m; rw [List.isEmpty_iff.mp d] at m; exact List.not_mem_nil m
  | succ F ih =>
    intro m
    rcases Bool.or_eq_true _ _ ▸ d with d | d
    · rw [List.isEmpty_iff.mp d] at m; exact List.not_mem_nil m
    · rw [← pack_turn (by omega) (later_period per t)] at d
      exact ih (t := t + 1) d (fun s hs he => h s (by omega) (by omega))
        (slides_ok (by omega) (h t (Nat.le_refl _) (by omega) c (Int.le_refl _))
          (h.calm hL hW (Nat.le_refl _) (by omega)) m)

private theorem held_ok (hL : 2 ≤ L) (hW : 0 < W) (per : Period e L) {good bad : Nat → Nat → Bool}
    {F w t : Nat} {l : List Nat}
    (d : held L W F good bad w (packBits (evol e t) c L) l = true) (h : Through y e c t (t + w + F))
    (g : ∀ s, s < w → good (packBits (evol e (t + s)) c L) (packBits (evol y (t + s)) (c + 1) W) = true)
    (m : packBits (evol y t) (c + 1) W ∈ l) :
    bad (packBits (evol e (t + w)) c L) (packBits (evol y (t + w)) (c + 1) W) ≠ true := by
  induction w generalizing t l with
  | zero => exact fun b => dies_ok hL hW per d h (List.mem_filter.mpr ⟨m, b⟩)
  | succ w ih =>
    rw [held, ← pack_turn (by omega) (later_period per t)] at d
    have := ih (t := t + 1) d (fun s hs he => h s (by omega) (by omega))
      (fun s hs => by rw [show t + 1 + s = t + (s + 1) by omega]; exact g (s + 1) (by omega))
      (slides_ok (by omega) (h t (Nat.le_refl _) (by omega) c (Int.le_refl _))
        (h.calm hL hW (Nat.le_refl _) (by omega)) (List.mem_filter.mpr ⟨m, g 0 (by omega)⟩))
    rwa [show t + 1 + w = t + (w + 1) by omega] at this

/-- The cell after column `c` is wrong. -/
private def off (m v : Nat) : Bool := v.testBit 0 != m.testBit 1

/-- A search that ends makes the next column right, if the columns up to `c` have been right for `w`
ticks. -/
private theorem off_ok (hL : 2 ≤ L) (hW : 0 < W) (per : Period e L) {F w t : Nat}
    (d : held L W F (fun _ _ => true) off w (packBits (evol e t) c L) (List.range (2 ^ W)) = true)
    (h : Through y e c t (t + w + F)) : evol y (t + w) (c + 1) = evol e (t + w) (c + 1) := by
  have := held_ok hL hW per d h (fun _ _ => rfl) (List.mem_range.mpr (packBits_lt _ _ _))
  rw [off, bit, bit, decide_eq_true hW, decide_eq_true (show 1 < L by omega)] at this
  simpa using this

/-- The ring alternates. -/
private def alters (L m : Nat) : Bool :=
  (List.range L).all fun k => m.testBit ((k + 1) % L) != m.testBit k

/-! ### The rings of 6, 8 and 10 cells -/

/-- `n` rows of a ring, one a tick. -/
private def orbit (L : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, m => m :: orbit L n (turn L m)

/-- The cycles on rings of 6, 8 and 10 cells apart from the checkerboard: white; `10001000` and
`11100000` on 8 cells; `1110011100`, `1011100000` and `0101110000` on 10 cells. The cell at the front
column comes first. -/
private def rows (L : Nat) : List Nat :=
  0 :: if L = 8 then orbit 8 8 17 ++ orbit 8 40 7
    else if L = 10 then orbit 10 5 231 ++ orbit 10 15 29 ++ orbit 10 15 58 else []

/-- The checkerboard whose cell at the front column is black. -/
private def board (L : Nat) : Nat := (2 ^ L - 1) / 3

private def known (L : Nat) : Nat := maskN (board L :: 2 * board L :: rows L)

private def reaches (L k : Nat) : Nat → Nat → Bool
  | 0, m => k.testBit m
  | t + 1, m => k.testBit m || reaches L k t (turn L m)

/-- How many ticks the columns up to the front must have been right to make the next cell right. -/
private def need (m : Nat) : Nat :=
  ([(19, 1), (29, 2), (111, 1), (131, 1), (189, 2), (221, 1), (237, 1), (243, 3), (499, 1),
    (549, 1), (627, 1), (643, 1), (973, 1)].lookup m).getD 0

/-- From how many ticks on the next column is right for good. -/
private def wait (L m : Nat) : Nat :=
  if 2 < need (turns L 2 m) then 3 else if 1 < need (turns L 1 m) then 2
  else if 0 < need m then 1 else 0

/-- The waits of `n` columns in a row. -/
private def lag (L : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => wait L m + lag L n (rot L (turns L (wait L m) m))

/-- The entry of `need` for the row three ticks after `m` is right. Three cells to the east decide it,
or eight. -/
private def entry (L m : Nat) : Bool :=
  let w := need (turns L 3 m)
  let p := turns L (3 - w) m
  decide (w ≤ 3) && (held L 3 8 (fun _ _ => true) off w p (List.range (2 ^ 3)) ||
    held L 8 22 (fun _ _ => true) off w p (List.range (2 ^ 8)))

/-- If three cells after column `c` are right for six ticks and then the third of them is wrong, column
`c` is wrong within nine more ticks. Six cells to the east decide it. -/
private def breaks (L m : Nat) : Bool :=
  held L 6 9 (fun m v => v % 8 == (m >>> 1) % 8) (fun m v => v.testBit 2 != m.testBit 3) 6 m
    (List.range (2 ^ 6))

set_option maxRecDepth 100000 in
/-- The cycles are closed, every other row runs into them, and the checkerboard alternates. -/
private theorem cycles : [6, 8, 10].all (fun L =>
    (List.range (2 ^ L)).all (reaches L (known L) 46) &&
    (board L :: 2 * board L :: rows L).all (fun m => (known L).testBit (turn L m)) &&
    (alters L (board L) && alters L (2 * board L))) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every entry is right, and five columns take at most four ticks. -/
private theorem entries : [6, 8, 10].all (fun L =>
    (rows L).all (fun m => entry L m && decide (lag L 5 m ≤ 4))) = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Three columns take at most nine ticks. -/
private theorem breaking : [6, 8, 10].all (fun L => (rows L).all (breaks L)) = true := by decide +kernel

private theorem facts (hL : L = 6 ∨ L = 8 ∨ L = 10) :
    (∀ m, m < 2 ^ L → reaches L (known L) 46 m = true) ∧
    (∀ m ∈ board L :: 2 * board L :: rows L, (known L).testBit (turn L m) = true) ∧
    (∀ m ∈ rows L, entry L m = true ∧ lag L 5 m ≤ 4 ∧ breaks L m = true) ∧
    alters L (board L) = true ∧ alters L (2 * board L) = true := by
  have mem : L ∈ [6, 8, 10] := by rcases hL with rfl | rfl | rfl <;> decide
  have h := List.all_eq_true.mp cycles L mem
  have g := List.all_eq_true.mp entries L mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h g
  exact ⟨h.1.1, h.1.2, fun m hm => ⟨(g m hm).1, (g m hm).2,
    List.all_eq_true.mp (List.all_eq_true.mp breaking L mem) m hm⟩, h.2⟩

private theorem alternates (per : Period r L) (alt : alters L (packBits r c L) = true) (pos : 0 < L)
    (i : Int) : r (i + 1) ≠ r i := by
  have lo := Int.emod_nonneg (i - c) (show (L : Int) ≠ 0 by omega)
  have hi := Int.emod_lt_of_pos (i - c) (show (0 : Int) < L by omega)
  have q := Int.emod_add_ediv_mul (i - c) L
  obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = (i - c) % L := ⟨_, Int.toNat_of_nonneg lo⟩
  have a := Rule30PeriodicPreimageDepth.shift_int per ((i - c) / L) (c + k)
  have b := Rule30PeriodicPreimageDepth.shift_int per ((i - c) / L) (c + k + 1)
  rw [show c + (k : Int) + (i - c) / L * L = i by omega] at a
  rw [show c + (k : Int) + 1 + (i - c) / L * L = i + 1 by omega] at b
  have h := bne_iff_ne.mp (List.all_eq_true.mp alt k (List.mem_range.mpr (by omega)))
  rw [bit, bit, decide_eq_true (Nat.mod_lt _ pos), decide_eq_true (show k < L by omega),
    Bool.true_and, Bool.true_and, ← a] at h
  rw [b]
  by_cases e : k + 1 < L
  · rwa [Nat.mod_eq_of_lt e, Int.natCast_add, ← Int.add_assoc] at h
  · rw [show k + 1 = L by omega, Nat.mod_self] at h
    rwa [show c + (k : Int) + 1 = c + ((0 : Nat) : Int) + L by omega, per]

/-- From tick 46 on, an undisturbed row that never alternates is on one of the cycles, seen from any
column. -/
private theorem late (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) {t : Nat} (ht : 46 ≤ t) (c : Int) :
    packBits (evol e t) c L ∈ rows L := by
  have pos : 0 < L := by omega
  obtain ⟨start, closed, _, alt⟩ := facts hL
  have go : ∀ n t, reaches L (known L) n (packBits (evol e t) c L) = true →
      ∃ s, s ≤ t + n ∧ (known L).testBit (packBits (evol e s) c L) = true := by
    intro n
    induction n with
    | zero => intro t h; exact ⟨t, by omega, h⟩
    | succ n ih =>
      intro t h
      rcases Bool.or_eq_true _ _ ▸ h with h | h
      · exact ⟨t, by omega, h⟩
      · rw [← pack_turn pos (later_period per t)] at h
        obtain ⟨s, a, b⟩ := ih (t + 1) h
        exact ⟨s, by omega, b⟩
  obtain ⟨s, hs, h⟩ := go 46 0 (start _ (packBits_lt _ _ _))
  have all : ∀ k, (known L).testBit (packBits (evol e (s + k)) c L) = true := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      have := closed _ (maskN_spec _ _ ih)
      rwa [← pack_turn pos (later_period per (s + k))] at this
  have m := maskN_spec _ _ (all (t - s))
  rw [show s + (t - s) = t by omega] at m
  obtain ⟨i, hi⟩ := free t
  rcases List.mem_cons.mp m with m | m
  · exact absurd hi (alternates (later_period per t) (m ▸ alt.1) pos i)
  rcases List.mem_cons.mp m with m | m
  · exact absurd hi (alternates (later_period per t) (m ▸ alt.2) pos i)
  · exact m

/-- The next column, one tick at a time. -/
private theorem next_right (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) {u : Nat} (hu : 49 ≤ u)
    (h : Through y e c (u - need (packBits (evol e u) c L)) (u + 22)) :
    evol y u (c + 1) = evol e u (c + 1) := by
  have pos : 0 < L := by omega
  have good := ((facts hL).2.2.1 _ (late hL per free (t := u - 3) (by omega) c)).1
  have now := pack_turns pos per (u - 3) 3 c
  rw [show u - 3 + 3 = u by omega] at now
  simp only [entry, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ← now] at good
  obtain ⟨le, good⟩ := good
  rw [← pack_turns pos per,
    show u - 3 + (3 - need (packBits (evol e u) c L)) = u - need (packBits (evol e u) c L) by
    omega] at good
  have now : u - need (packBits (evol e u) c L) + need (packBits (evol e u) c L) = u := by omega
  rcases good with g | g
  · have := off_ok (by omega) (by decide) per g fun s hs he => h s hs (by omega)
    rwa [now] at this
  · have := off_ok (by omega) (by decide) per g fun s hs he => h s hs (by omega)
    rwa [now] at this

private theorem wait_ok {m s : Nat} (hs : s < 3) (h : wait L m ≤ s) : need (turns L s m) ≤ s := by
  unfold wait at h
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with rfl | rfl | rfl
  · show need m ≤ 0
    (repeat' split at h) <;> omega
  all_goals (repeat' split at h) <;> omega

/-- The next `n` columns become right after their waits. -/
private theorem advance (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) (n : Nat) {c : Int} {T : Nat} (hT : 49 ≤ T)
    {U : Nat} (h : Through y e c T (U + 22*n)) :
    Through y e (c + n) (T + lag L n (packBits (evol e T) c L)) U := by
  have pos : 0 < L := by omega
  induction n generalizing c T with
  | zero => intro t ht he i hi; exact h t ht he i (by omega)
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, m = packBits (evol e T) c L := ⟨_, rfl⟩
    have next : Through y e (c + 1) (T + wait L m) (U + 22*n) := by
      intro t ht he i hi
      by_cases le : i ≤ c
      · exact h t (by omega) (by omega) i le
      rw [show i = c + 1 by omega]
      refine next_right hL per free (by omega) fun s hs hu => h s (Nat.le_trans ?_ hs) (by omega)
      have q := pack_turns pos per T (t - T) c
      rw [show T + (t - T) = t by omega, ← hm] at q
      have small : need (packBits (evol e t) c L) ≤ t - T := by
        by_cases big : 3 ≤ t - T
        · have g := ((facts hL).2.2.1 _ (late hL per free (t := t - 3) (by omega) c)).1
          have now := pack_turns pos per (t - 3) 3 c
          rw [show t - 3 + 3 = t by omega] at now
          simp only [entry, Bool.and_eq_true, decide_eq_true_eq, ← now] at g
          omega
        · rw [q]; exact wait_ok (by omega) (by omega)
      omega
    have := ih (by omega) next
    rw [pack_rot pos (later_period per _), pack_turns pos per, ← hm] at this
    intro t ht he i hi
    rw [lag, ← hm] at ht
    exact this t (by omega) he i (by omega)

private theorem on_ring {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : Period e n) :
    ∃ L, (L = 6 ∨ L = 8 ∨ L = 10) ∧ Period e L := by
  rcases hn with h | h | h
  · exact ⟨6, by decide, periodic_mul_dvd _ _ h _ per⟩
  · exact ⟨8, by decide, periodic_mul_dvd _ _ h _ per⟩
  · exact ⟨10, by decide, periodic_mul_dvd _ _ h _ per⟩

/-- An alternating row is the checkerboard, moved by at most one cell. -/
private theorem stripe (alt : ∀ i, r (i + 1) = !r i) : ∃ k : Int, ∀ i, r i = altZ (i + k) := by
  have two : Period r 2 := fun i => by
    rw [show i + ((2 : Nat) : Int) = i + 1 + 1 by omega, alt, alt, Bool.not_not]
  have one := alt 0
  refine ⟨(r 0).toNat, fun i => ?_⟩
  rw [Rule30PeriodicPreimageDepth.modulo_read two i]
  show r (i % 2) = ((i + _) % 2 == 1)
  cases h : r 0 <;> rw [h] at one <;> rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with m | m <;> rw [m]
  · rw [show (i + ((false.toNat : Nat) : Int)) % 2 = 0 by simpa using m]; exact h
  · rw [show (i + ((false.toNat : Nat) : Int)) % 2 = 1 by simpa using m]; exact one
  · rw [show (i + ((true.toNat : Nat) : Int)) % 2 = 1 by show (i + 1) % 2 = 1; omega]; exact h
  · rw [show (i + ((true.toNat : Nat) : Int)) % 2 = 0 by show (i + 1) % 2 = 0; omega]; exact one

/-- West of a front on the checkerboard every column becomes right, whatever stands to the east. -/
private theorem beside_board {T : Nat} (alt : ∀ i, evol e T (i + 1) = !evol e T i) {b : Int}
    (west : ∀ i, i ≤ b → y i = e i) (c : Int) :
    ∃ S, ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = evol e T i := by
  obtain ⟨k, hk⟩ := stripe alt
  obtain ⟨M, hM⟩ : ∃ M, M = (b - T + k) / 2 := ⟨_, rfl⟩
  refine ⟨T + 9 * (c + k - 2 * M + 1).toNat, fun t ht i hi => ?_⟩
  have h := evol_altZ_shield_and_two_ninths_invasion.2 M (fun p => evol y T (p + -k))
    (fun p hp => by
      show evol y T (p + -k) = altZ p
      rw [same_left west T _ (by omega), hk]; congr 1; omega)
    (c + k - 2 * M + 1).toNat (t - T) (by omega) (i + k) (by omega)
  rw [Rule30SuperluminalWaves.evol_shift, show i + k + -k = i by omega] at h
  rw [hk, ← h]
  have := Rule30ZeroBoundaryBarriers.evol_restart y T (t - T) i
  rw [show T + (t - T) = t by omega] at this
  exact this.symm

/-! ### The first wrong cell -/

/-- A wrong cell comes from a wrong cell in any row above it, at most one column a tick to the east. -/
private theorem above {N u : Nat} (le : N ≤ u) {j : Int} (ne : evol y u j ≠ evol e u j) :
    ∃ i, i ≤ j + (u - N : Nat) ∧ evol y N i ≠ evol e N i := by
  apply Classical.byContradiction
  intro none
  have eq : Agrees (evol y N) (evol e N) (j + (u - N : Nat)) :=
    fun i hi => Classical.byContradiction fun ne => none ⟨i, hi, ne⟩
  have v := same_left eq (u - N) j (by omega)
  rw [Rule30ZeroBoundaryBarriers.evol_restart, Rule30ZeroBoundaryBarriers.evol_restart,
    show N + (u - N) = u by omega] at v
  exact ne v

/-- If the columns up to `c` are right at tick `T` but not through tick `U`, then the first wrong cell
among them is at column `c`. -/
private theorem first {T U : Nat} (start : ∀ i, i ≤ c → evol y T i = evol e T i)
    (no : ¬ Through y e c T U) :
    ∃ u, T < u ∧ u ≤ U ∧ Through y e c T (u - 1) ∧ evol y u c ≠ evol e u c := by
  have short (V : Nat) (hV : V ≤ T) : Through y e c T V := fun t ht hu i hi => by
    rw [show t = T by omega]; exact start i hi
  induction U with
  | zero => exact absurd (short 0 (by omega)) no
  | succ U ih =>
    by_cases le : U + 1 ≤ T
    · exact absurd (short _ le) no
    by_cases h : Through y e c T U
    · refine ⟨U + 1, by omega, Nat.le_refl _, h, fun eq => no fun t ht hu i hi => ?_⟩
      by_cases lt : t ≤ U
      · exact h t ht lt i hi
      rw [show t = U + 1 by omega]
      by_cases at_c : i = c
      · rw [at_c]; exact eq
      · show rule (evol y U (i - 1)) (evol y U i) (evol y U (i + 1)) = rule _ _ _
        rw [h U (by omega) (Nat.le_refl _) _ (by omega), h U (by omega) (Nat.le_refl _) i hi,
          h U (by omega) (Nat.le_refl _) _ (by omega)]
    · obtain ⟨u, a, b, q⟩ := ih h
      exact ⟨u, a, by omega, q⟩

/-- Let the columns up to `c` be right for six ticks and then cell `c` wrong. Cell `c - 3` is wrong
within nine more ticks, and the columns up to it are right until then. -/
private theorem onward (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) {t : Nat} (ht : 46 ≤ t)
    (h : Through y e c t (t + 5)) (ne : evol y (t + 6) c ≠ evol e (t + 6) c) :
    ∃ u, t + 9 ≤ u ∧ u ≤ t + 15 ∧ Through y e (c - 3) t (u - 1) ∧
      evol y u (c - 3) ≠ evol e u (c - 3) := by
  have no : ¬ Through y e (c - 3) t (t + 6 + 9) := by
    intro q
    refine held_ok (by omega) (by decide) per
      ((facts hL).2.2.1 _ (late hL per free ht (c - 3))).2.2 q (fun s hs => ?_)
      (List.mem_range.mpr (packBits_lt _ _ _)) ?_
    · rw [beq_iff_eq]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [show 8 = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, bit, bit]
      by_cases hj : j < 3
      · rw [decide_eq_true (show j < 6 by omega), decide_eq_true (show 1 + j < L by omega),
          h (t + s) (by omega) (by omega) _ (by omega),
          show c - 3 + 1 + (j : Int) = c - 3 + ((1 + j : Nat) : Int) by omega]
      · simp [hj]
    · rw [bit, bit, decide_eq_true (show 2 < 6 by decide), decide_eq_true (show 3 < L by omega),
        show c - 3 + 1 + ((2 : Nat) : Int) = c by omega, show c - 3 + ((3 : Nat) : Int) = c by omega]
      simpa using ne
  obtain ⟨u, a, b, q, w⟩ := first (fun i hi => h t (Nat.le_refl _) (by omega) i (by omega)) no
  refine ⟨u, Classical.byContradiction fun early => ?_, b, q, w⟩
  by_cases le : u ≤ t + 5
  · exact w (h u (by omega) le _ (by omega))
  · obtain ⟨i, hi, ne⟩ := above (N := t + 5) (by omega) w
    exact ne (h _ (by omega) (Nat.le_refl _) i (by omega))

/-- So the first wrong cell goes on west, three columns in at most nine ticks. -/
private theorem march (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) {N : Nat} (n : Nat) {t : Nat} {c : Int}
    (hn : N ≤ t + 6 + n) (le : t + 6 ≤ N) (ht : 46 ≤ t) (h : Through y e c t (t + 5))
    (ne : evol y (t + 6) c ≠ evol e (t + 6) c) :
    ∃ i, evol y N i ≠ evol e N i ∧ 3 * i + N ≤ 3 * c + t + 24 := by
  induction n generalizing t c with
  | zero => exact ⟨c, by rwa [show N = t + 6 by omega], by omega⟩
  | succ n ih =>
    obtain ⟨u, h1, h2, h3, w⟩ := onward hL per free ht h ne
    by_cases lt : u ≤ N
    · obtain ⟨i, hi, b⟩ := ih (t := u - 6) (by omega) (by omega) (by omega)
        (fun s hs he => h3 s (by omega) (by omega)) (by rwa [show u - 6 + 6 = u by omega])
      exact ⟨i, hi, by omega⟩
    · obtain ⟨i, hi, ne⟩ := above (N := N) (by omega) w
      exact ⟨i, ne, by omega⟩

/-- From tick 53 on, a wrong cell has another one at least five columns west of it, at most four ticks
earlier or 110 ticks later. -/
private theorem jump (hL : L = 6 ∨ L = 8 ∨ L = 10) (per : Period e L)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) {t : Nat} (ht : 53 ≤ t) {x : Int}
    (ne : evol y t x ≠ evol e t x) : ¬ Through y e (x - 5) (t - 4) (t + 110) := by
  intro h
  have := ((facts hL).2.2.1 _ (late hL per free (t := t - 4) (by omega) (x - 5))).2.1
  exact ne (advance hL per free 5 (U := t) (by omega) h t (by omega) (Nat.le_refl _) x (by omega))

/-- The row `y` is `e` at all columns below `a`, with anything from `a` on, and `e` never runs into the
checkerboard. If a cell `(t, x)` with `4 * (x - a) + 468 < 5 * t` is wrong, then at every later tick `N`
some cell at column `x + (t + 315 - N) / 3` or west of it is wrong. -/
theorem west_of_difference {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : ∀ i, e (i + n) = e i)
    {a : Int} (west : ∀ i, i < a → y i = e i) (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i)
    {t : Nat} {x : Int} (ne : evol y t x ≠ evol e t x) (behind : 4 * (x - a) + 468 < 5 * (t : Int))
    {N : Nat} (le : t ≤ N) : ∃ i, evol y N i ≠ evol e N i ∧ 3 * i + N ≤ 3 * x + t + 315 := by
  obtain ⟨L, hL, pL⟩ := on_ring hn per
  have edge {t : Nat} {x : Int} (ne : evol y t x ≠ evol e t x) : a ≤ x + t := Int.le_of_not_gt
    fun lt => ne (same_left (r := a - 1) (fun i hi => west i (by omega)) t x (by omega))
  suffices go : ∀ (n t : Nat) (x : Int), x + t < a + n → t ≤ N → evol y t x ≠ evol e t x →
      4 * (x - a) + 468 < 5 * (t : Int) →
      ∃ i, evol y N i ≠ evol e N i ∧ 3 * i + N ≤ 3 * x + t + 315 from
    go (x + t - a + 1).toNat t x (by omega) le ne behind
  intro n
  induction n with
  | zero => intro t x h _ ne _; have := edge ne; omega
  | succ n ih =>
    intro t x h le ne behind
    have := edge ne
    by_cases now : N = t
    · exact ⟨x, by rwa [now], by omega⟩
    by_cases calm : Through y e (x - 5) (t - 4) (t + 1)
    · obtain ⟨u, h1, h2, h3, w⟩ := first (calm (t - 4) (Nat.le_refl _) (by omega))
        (jump hL pL free (by omega) ne)
      have lt : t + 1 < u := Nat.lt_of_not_le fun le => w (calm u (by omega) le _ (Int.le_refl _))
      by_cases hu : u ≤ N
      · obtain ⟨i, hi, b⟩ := march hL pL free (N := N) N (t := u - 6) (c := x - 5) (by omega)
          (by omega) (by omega) (fun s hs he => h3 s (by omega) (by omega))
          (by rwa [show u - 6 + 6 = u by omega])
        exact ⟨i, hi, by omega⟩
      · obtain ⟨i, hi, ne⟩ := above (N := N) (by omega) w
        exact ⟨i, ne, by omega⟩
    · obtain ⟨u, h1, h2, j, hj, w⟩ :
          ∃ u, t - 4 ≤ u ∧ u ≤ t + 1 ∧ ∃ j, j ≤ x - 5 ∧ evol y u j ≠ evol e u j :=
        Classical.byContradiction fun none => calm fun u hu he j hj =>
          Classical.byContradiction fun ne => none ⟨u, hu, he, j, hj, ne⟩
      obtain ⟨i, hi, b⟩ := ih u j (by omega) (by omega) w (by omega)
      exact ⟨i, hi, by omega⟩

/-- In the same setting two columns repeat exactly when none of the cells `(t, x)` with
`4 * (x - a) + 468 < 5 * t` is wrong. -/
theorem fast_iff {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : ∀ i, e (i + n) = e i)
    {a : Int} (west : ∀ i, i < a → y i = e i) (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) :
    TwoRepeat y ↔
      ∀ (t : Nat) (x : Int), 4 * (x - a) + 468 < 5 * (t : Int) → evol y t x = evol e t x := by
  obtain ⟨L, hL, pL⟩ := on_ring hn per
  refine (background_iff (b := a - 1) (by omega : 0 < L) pL fun i hi => west i (by omega)).trans
    ⟨fun ⟨c, S, h⟩ t x behind => Classical.byContradiction fun ne => ?_,
      fun fast => ⟨a, 94, fun t ht i hi => fast t i (by omega)⟩⟩
  obtain ⟨N, hN⟩ : ∃ N, N = S + t + (3 * (x - c) + 315).toNat := ⟨_, rfl⟩
  obtain ⟨i, ne, hi⟩ := west_of_difference hn per west free ne behind (N := N) (by omega)
  exact ne (h N (by omega) i (by omega))

/-- The row `e` has spatial period 1, 2, 3, 4, 5, 6, 8 or 10, and `y` is `e` far to the west; nothing is
assumed about the rest of `y`. If two columns of its history repeat, then every column does, and each
fixed western half-line becomes and stays the undisturbed history of `e`. -/
theorem two_columns {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : ∀ i, e (i + n) = e i) {b : Int}
    (west : ∀ i, i ≤ b → y i = e i) (two : TwoRepeat y) :
    (∀ i, Repeats y i) ∧ ∀ c, ∃ S, ∀ t, S ≤ t → ∀ i, i ≤ c → evol y t i = evol e t i := by
  have all (c : Int) : ∃ S, Right y e c S := by
    by_cases free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i
    · have fast := (fast_iff hn per (a := b + 1) (fun i hi => west i (by omega)) free).mp two
      exact ⟨(4 * (c - b) + 469).toNat, fun t ht i hi => fast t i (by omega)⟩
    · obtain ⟨T, hT⟩ := Classical.not_forall.mp free
      have alt (i : Int) : evol e T (i + 1) = !evol e T i := Bool.eq_not_of_ne fun h => hT ⟨i, h⟩
      obtain ⟨S, h⟩ := beside_board alt west c
      obtain ⟨S', h'⟩ := beside_board (y := e) (b := 0) alt (fun _ _ => rfl) c
      exact ⟨max S S', fun t ht i hi => (h t (by omega) i hi).trans (h' t (by omega) i hi).symm⟩
  refine ⟨fun i => ?_, all⟩
  obtain ⟨S, h⟩ := all i
  obtain ⟨L, hL, pL⟩ := on_ring hn per
  obtain ⟨T, P, pos, q⟩ := periodic_in_time (by omega) pL
  refine ⟨max S T, P, pos, fun t ht => ?_⟩
  show evol y (t + P) i = evol y t i
  rw [h _ (by omega) i (Int.le_refl _), h _ (by omega) i (Int.le_refl _), q t (by omega)]

/-! ### Spatial periods 1 to 6 -/

/-- If the columns up to `c` are right from now on, column `c + 1` is right now. -/
private def soon (L m : Nat) : Bool :=
  held L 3 8 (fun _ _ => true) off 0 m (List.range (2 ^ 3)) ||
    held L 8 20 (fun _ _ => true) off 0 m (List.range (2 ^ 8))

set_option maxRecDepth 100000 in
/-- After seven ticks this holds for every row of a ring of 4, 5 or 6 cells but the checkerboard. -/
private theorem settled : [4, 5, 6].all (fun L => ((List.range (2 ^ L)).map (turns L 7)).eraseDups.all
    fun m => soon L m || alters L m) = true := by decide +kernel

/-- For a row `e` of spatial period 1, 2, 3, 4, 5 or 6 that never runs into the checkerboard the whole
row is decided at tick 7. Let `y` be `e` far to the west, with anything to the east. Two columns of its
history repeat exactly when the rows of both histories at tick 7 are the same, and so are then all later
ones. -/
theorem same_iff {n : Nat} (hn : n ∣ 4 ∨ n ∣ 5 ∨ n ∣ 6) (per : ∀ i, e (i + n) = e i) {b : Int}
    (west : ∀ i, i ≤ b → y i = e i) (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) :
    TwoRepeat y ↔ evol y 7 = evol e 7 := by
  obtain ⟨L, hL, pL⟩ : ∃ L, (L = 4 ∨ L = 5 ∨ L = 6) ∧ Period e L := by
    rcases hn with h | h | h
    · exact ⟨4, by decide, periodic_mul_dvd _ _ h _ per⟩
    · exact ⟨5, by decide, periodic_mul_dvd _ _ h _ per⟩
    · exact ⟨6, by decide, periodic_mul_dvd _ _ h _ per⟩
  have next {t : Nat} {c : Int} (ht : 7 ≤ t) (h : Right y e c t) :
      evol y t (c + 1) = evol e t (c + 1) := by
    have m := pack_turns (by omega) pL (t - 7) 7 c
    rw [show t - 7 + 7 = t by omega] at m
    have s := List.all_eq_true.mp
      (List.all_eq_true.mp settled L (by rcases hL with rfl | rfl | rfl <;> decide)) _
      (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, List.mem_range.mpr (packBits_lt _ c L), m.symm⟩))
    rcases Bool.or_eq_true _ _ ▸ s with s | s
    · rcases Bool.or_eq_true _ _ ▸ s with s | s
      · exact off_ok (w := 0) (by omega) (by decide) pL s fun u hu _ => h u hu
      · exact off_ok (w := 0) (by omega) (by decide) pL s fun u hu _ => h u hu
    · obtain ⟨i, hi⟩ := free t
      exact absurd hi (alternates (later_period pL t) s (by omega) i)
  have fill {t : Nat} (ht : 7 ≤ t) {c : Int} (h : Right y e c t) (i : Int) : Right y e i t := by
    have go (k : Nat) : Right y e (c + k) t := by
      induction k with
      | zero => simpa using h
      | succ k ih =>
        intro s hs j hj
        by_cases le : j ≤ c + k
        · exact ih s hs j le
        · rw [show j = c + k + 1 by omega]
          exact next (by omega) fun u hu => ih u (by omega)
    exact fun s hs j hj => go (i - c).toNat s hs j (by omega)
  refine (background_iff (by omega : 0 < L) pL west).trans
    ⟨fun ⟨c, S, h⟩ => ?_, fun same => ⟨0, 7, fun t ht i _ => ?_⟩⟩
  · have back (k : Nat) : ∀ i, Right y e i (7 + (S - k)) := by
      induction k with
      | zero => exact fill (by omega) (c := c) fun t ht => h t (by omega)
      | succ k ih =>
        refine fill (by omega) (c := b - (7 + (S - (k + 1)) : Nat)) fun t ht j hj => ?_
        by_cases eq : t = 7 + (S - (k + 1))
        · exact same_left (r := b) west t j (by omega)
        · exact ih j t (by omega) j (Int.le_refl _)
    exact funext fun i => back S i 7 (by omega) i (Int.le_refl _)
  · have u := Rule30ZeroBoundaryBarriers.evol_restart y 7 (t - 7) i
    have v := Rule30ZeroBoundaryBarriers.evol_restart e 7 (t - 7) i
    rw [show 7 + (t - 7) = t by omega] at u v
    rw [← u, ← v, same]

/-! ### Finite changes -/

/-- The last changed cell moves one cell east at every tick. -/
private theorem last_cell {b : Int} (east : ∀ i, b < i → y i = e i) (ne : ∃ i, y i ≠ e i) :
    ∃ R : Int, ∀ t : Nat, evol y t (R + t) ≠ evol e t (R + t) := by
  obtain ⟨i, hi⟩ := ne
  obtain ⟨R, _, _, h⟩ := exists_exactRight_of_bound i b
    (Rule30EtherExpansion.defect e y)
    (fun x hx => by simp [Rule30EtherExpansion.defect, east x hx])
    (by simpa [Rule30EtherExpansion.defect] using hi)
  refine ⟨R, fun t same => ?_⟩
  have := (Rule30EtherExpansion.defect_right_edge_iter t e y R h).1
  simp [Rule30EtherExpansion.defect, same] at this

/-- Jen's theorem on a row of small spatial period. The row `e` has spatial period 1, 2, 3, 4, 5, 6, 8
or 10, and `y` differs from it in finitely many cells, at least one. Then at most one column of the
history of `y` repeats, unless `e` runs into the checkerboard; then every column becomes constant. -/
theorem one_column {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : ∀ i, e (i + n) = e i) {a b : Int}
    (west : ∀ i, i < a → y i = e i) (east : ∀ i, b < i → y i = e i) (ne : ∃ i, y i ≠ e i) :
    ((∀ T, ∃ i, evol e T (i + 1) = evol e T i) → ¬ TwoRepeat y) ∧
    ((∃ T, ∀ i, evol e T (i + 1) = !evol e T i) →
      ∀ i, ∃ (S : Nat) (v : Bool), ∀ t, S ≤ t → evol y t i = v) := by
  refine ⟨fun free two => ?_, fun ⟨T, alt⟩ i => ?_⟩
  · obtain ⟨R, edge⟩ := last_cell east ne
    exact edge (4 * (R - a) + 469).toNat ((fast_iff hn per west free).mp two _ _ (by omega))
  · obtain ⟨S, h⟩ := beside_board alt (b := a - 1) (fun j hj => west j (by omega)) i
    exact ⟨S, _, fun t ht => h t ht i (Int.le_refl _)⟩

/-- In the same setting, if `e` does not run into the checkerboard, the leftmost and rightmost wrong cells
of row `N` are at least `4 * N / 3` columns apart, up to a constant. They may coincide. -/
theorem spreads {n : Nat} (hn : n ∣ 6 ∨ n ∣ 8 ∨ n ∣ 10) (per : ∀ i, e (i + n) = e i) {a b : Int}
    (west : ∀ i, i < a → y i = e i) (east : ∀ i, b < i → y i = e i) (ne : ∃ i, y i ≠ e i)
    (free : ∀ T, ∃ i, evol e T (i + 1) = evol e T i) :
    ∃ C : Nat, ∀ N : Nat, ∃ i j : Int, evol y N i ≠ evol e N i ∧ evol y N j ≠ evol e N j ∧
      4 * (N : Int) ≤ 3 * (j - i) + C := by
  obtain ⟨R, edge⟩ := last_cell east ne
  obtain ⟨t, ht⟩ : ∃ t, t = (4 * (R - a) + 469).toNat := ⟨_, rfl⟩
  refine ⟨4 * t + 315, fun N => ?_⟩
  by_cases le : t ≤ N
  · obtain ⟨i, hi, b⟩ := west_of_difference hn per west free (edge t) (by omega) le
    exact ⟨i, R + N, hi, edge N, by omega⟩
  · exact ⟨R + N, R + N, edge N, edge N, by omega⟩

/-! ### One flipped cell: spatial periods 5, 7 and 11 -/

/-- Column `c` stays right for `k` ticks whichever window of the list stands next to it, and then the
test `P` holds. -/
private def quiet (L W : Nat) (P : Nat → List Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0, m, l => P m l
  | k + 1, m, l => l.all (calm m) && quiet L W P k (turn L m) (slides W m l)

/-- Column `c` stays right for `a` ticks and then in rounds of `p` ticks. -/
private def stands (L W a p m : Nat) (l : List Nat) : Bool :=
  quiet L W (fun m l => quiet L W (fun m' l' => m' == m && l'.all l.contains) p m l) a m l

private theorem quiet_ok (hL : 2 ≤ L) (hW : 0 < W) (per : Period e L) {P : Nat → List Nat → Bool}
    {k t : Nat} {l : List Nat} (q : quiet L W P k (packBits (evol e t) c L) l = true)
    (h : ∀ i, i ≤ c → evol y t i = evol e t i) (mem : packBits (evol y t) (c + 1) W ∈ l) :
    (∀ s, s ≤ k → ∀ i, i ≤ c → evol y (t + s) i = evol e (t + s) i) ∧
      ∃ l, P (packBits (evol e (t + k)) c L) l = true ∧ packBits (evol y (t + k)) (c + 1) W ∈ l := by
  induction k generalizing t l with
  | zero => exact ⟨fun s hs i hi => by rw [show s = 0 by omega]; exact h i hi, l, q, mem⟩
  | succ k ih =>
    rw [quiet, Bool.and_eq_true, List.all_eq_true, ← pack_turn (by omega) (later_period per t)] at q
    have calm := q.1 _ mem
    have front := (calm_iff hL hW (h _ (by omega)) (h c (Int.le_refl _))).mpr calm
    obtain ⟨u, l, v, w⟩ := ih (t := t + 1) q.2 (fun i hi => by
      by_cases eq : i = c
      · rw [eq]; exact front
      · show rule (evol y t (i - 1)) (evol y t i) (evol y t (i + 1)) = rule _ _ _
        rw [h _ (by omega), h i hi, h _ (by omega)])
          (slides_ok (by omega) (h c (Int.le_refl _)) calm mem)
    rw [show t + 1 + k = t + (k + 1) by omega] at v w
    refine ⟨fun s hs i hi => ?_, l, v, w⟩
    cases s with
    | zero => exact h i hi
    | succ s =>
      have := u s (by omega) i hi
      rwa [show t + 1 + s = t + (s + 1) by omega] at this

private theorem stands_ok (hL : 2 ≤ L) (hW : 0 < W) (per : Period e L) {a p : Nat} (pos : 0 < p)
    (s : stands L W a p (packBits e c L) [packBits y (c + 1) W] = true) (h : ∀ i, i ≤ c → y i = e i) :
    Right y e c 0 := by
  obtain ⟨start, l, q, mem⟩ := quiet_ok (t := 0) hL hW per s h (List.mem_singleton.mpr rfl)
  rw [Nat.zero_add] at q mem
  have round : ∀ k, packBits (evol e (a + k * p)) c L = packBits (evol e a) c L ∧
      packBits (evol y (a + k * p)) (c + 1) W ∈ l ∧
      ∀ i, i ≤ c → evol y (a + k * p) i = evol e (a + k * p) i := by
    intro k
    induction k with
    | zero => simpa using ⟨mem, fun i hi => by simpa using start a (Nat.le_refl _) i hi⟩
    | succ k ih =>
      obtain ⟨u, l', v, w⟩ := quiet_ok hL hW per (ih.1 ▸ q) ih.2.2 ih.2.1
      rw [Nat.add_assoc, ← Nat.succ_mul] at v w
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at v
      refine ⟨v.1.trans ih.1, v.2 _ w, fun i hi => ?_⟩
      have := u p (Nat.le_refl _) i hi
      rwa [Nat.add_assoc, ← Nat.succ_mul] at this
  intro t _ i hi
  by_cases le : t ≤ a
  · simpa using start t le i hi
  · obtain ⟨x, z, w⟩ := round ((t - a) / p)
    have := (quiet_ok hL hW per (x ▸ q) w z).1 ((t - a) % p) (Nat.le_of_lt (Nat.mod_lt _ pos)) i hi
    have d := Nat.div_add_mod (t - a) p
    rw [Nat.mul_comm] at d
    rwa [show a + (t - a) / p * p + (t - a) % p = t by omega] at this

/-- One flipped cell of a row of odd spatial period. Such a row never runs into the checkerboard. -/
private theorem flipped (odd : L % 2 = 1) (m : Nat) : Period (ringCfg L m) L ∧
    (∀ i : Int, xor (ringCfg L m i) (i == 0) = ringCfg L m i ↔ i ≠ 0) ∧
    ∀ T, ∃ i, evol (ringCfg L m) T (i + 1) = evol (ringCfg L m) T i := by
  have per : Period (ringCfg L m) L := fun i => by unfold ringCfg; rw [Int.add_emod_right]
  refine ⟨per, fun i => ?_, fun T => Classical.byContradiction fun none => ?_⟩
  · by_cases h : i = 0
    · simp [h]
    · rw [beq_eq_false_iff_ne.mpr h, Bool.xor_false]; exact ⟨fun _ => h, fun _ => rfl⟩
  · have := Rule30RingOrbits.alternating_even (x := evol (ringCfg L m) T)
      (fun i => Bool.eq_not_of_ne fun h => none ⟨i, h⟩) (later_period per T)
    omega

/-- After one flipped cell the cells up to column `c` stay as they were. -/
private theorem flip {n m a p : Nat} (hL : 2 ≤ L) (odd : L % 2 = 1) (dvd : L ∣ n) (hW : 0 < W)
    (pos : 0 < p) (hc : c < 0) (s : stands L W a p (packBits (ringCfg L m) c L)
      [packBits (fun i => xor (ringCfg L m i) (i == 0)) (c + 1) W] = true) :
    ∃ y e : Row, (∀ i, e (i + n) = e i) ∧ (∀ i, y i = e i ↔ i ≠ 0) ∧
      (∀ T, ∃ i, evol e T (i + 1) = evol e T i) ∧ TwoRepeat y := by
  obtain ⟨per, cell, free⟩ := flipped odd m
  have west (i : Int) (hi : i ≤ c) := (cell i).mpr (by omega)
  exact ⟨fun i => xor (ringCfg L m i) (i == 0), ringCfg L m, periodic_mul_dvd _ _ dvd _ per, cell,
    free, (background_iff (by omega) per west).mpr ⟨c, 0, stands_ok hL hW per pos s west⟩⟩

set_option maxRecDepth 100000 in
/-- For every multiple `n` of 7 or of 11 some row of spatial period `n` never runs into the
checkerboard, and yet two columns repeat after one of its cells is flipped. -/
theorem seven_eleven {n : Nat} (hn : 7 ∣ n ∨ 11 ∣ n) :
    ∃ y e : Row, (∀ i, e (i + n) = e i) ∧ (∀ i, y i = e i ↔ i ≠ 0) ∧
      (∀ T, ∃ i, evol e T (i + 1) = evol e T i) ∧ TwoRepeat y := by
  rcases hn with h | h
  · exact flip (m := 14) (c := -5) (W := 13) (a := 17) (p := 8) (by decide) (by decide) h
      (by decide) (by decide)
      (by decide) (by decide +kernel)
  · exact flip (m := 1492) (c := -2) (W := 20) (a := 22) (p := 17) (by decide) (by decide) h (by decide)
      (by decide) (by decide) (by decide +kernel)

/-- The speed 1/3 in `west_of_difference` and the factor 4/3 in `spreads` are the best. Flip one cell of
the row `11100`, at column 0. At every tick `t` all cells west of column `-5 - t / 3` are right. Those
east of column `t` are right anyway, as nothing moves faster than one cell a tick. -/
theorem slowest : ∃ y e : Row, (∀ i, e (i + 5) = e i) ∧ (∀ i, y i = e i ↔ i ≠ 0) ∧
    (∀ T, ∃ i, evol e T (i + 1) = evol e T i) ∧
    ∀ (t : Nat) (i : Int), evol y t i ≠ evol e t i → -(t : Int) ≤ 3 * i + 15 := by
  obtain ⟨per, cell, free⟩ := flipped (L := 5) (by decide) 7
  refine ⟨fun i => xor (ringCfg 5 7 i) (i == 0), ringCfg 5 7, per, cell, free, fun t i ne => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, y = fun i => xor (ringCfg 5 7 i) (i == 0) := ⟨_, rfl⟩
  rw [← hy] at ne
  have step {k : Nat} {c : Int} (h : packBits (evol (ringCfg 5 7) (15 * k)) c 5 = 14 ∧
      packBits (evol y (15 * k)) (c + 1) 2 = 2 ∧
      ∀ i, i ≤ c → evol y (15 * k) i = evol (ringCfg 5 7) (15 * k) i) :
      (packBits (evol (ringCfg 5 7) (15 * k + 15)) (c - 5) 5 = 14 ∧
        packBits (evol y (15 * k + 15)) (c - 5 + 1) 2 = 2) ∧
      ∀ s, s ≤ 15 → ∀ i, i ≤ c - 5 → evol y (15 * k + s) i = evol (ringCfg 5 7) (15 * k + s) i := by
    have ring : packBits (evol (ringCfg 5 7) (15 * k)) (c - 5) 5 = 14 := by
      rw [← pack_round (later_period per _) (c - 5) 5,
        show c - 5 + ((5 : Nat) : Int) = c by omega, h.1]
    have same : packBits (evol y (15 * k)) (c - 5 + 1) 5 = 7 := by
      rw [show 7 = rot 5 14 by decide, ← ring, ← pack_rot (by decide) (later_period per _)]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [bit, bit]
      by_cases hj : j < 5
      · rw [h.2.2 _ (by omega)]
      · simp [hj]
    have wide : packBits (evol y (15 * k)) (c - 5 + 1) (5 + 2) = 71 := by
      rw [pack_add, same, show c - 5 + 1 + ((5 : Nat) : Int) = c + 1 by omega, h.2.1]
    obtain ⟨a, l, b, mem⟩ := quiet_ok (W := 5 + 2)
      (P := fun m l => m == 14 && l.all fun v => v % 4 == 2) (k := 15) (l := [71])
      (by decide) (by decide) per (by rw [ring]; decide +kernel)
      (fun i hi => h.2.2 i (by omega)) (List.mem_singleton.mpr wide)
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at b
    have last := b.2 _ mem
    rw [show 4 = 2 ^ 2 from rfl, show 5 + 2 = 2 + 5 from rfl, pack_low] at last
    exact ⟨⟨b.1, last⟩, a⟩
  have round (k : Nat) : packBits (evol (ringCfg 5 7) (15 * k)) (-1 - 5 * (k : Int)) 5 = 14 ∧
      packBits (evol y (15 * k)) (-1 - 5 * (k : Int) + 1) 2 = 2 ∧
      ∀ i, i ≤ -1 - 5 * (k : Int) → evol y (15 * k) i = evol (ringCfg 5 7) (15 * k) i := by
    induction k with
    | zero =>
      exact ⟨by decide, by rw [hy]; decide, fun i hi => by rw [hy]; exact (cell i).mpr (by omega)⟩
    | succ k ih =>
      have := step ih
      rw [show -1 - 5 * ((k + 1 : Nat) : Int) = -1 - 5 * (k : Int) - 5 by omega]
      exact ⟨this.1.1, this.1.2, this.2 15 (Nat.le_refl _)⟩
  apply Classical.byContradiction
  intro far
  have := (step (round (t / 15))).2 (t % 15) (by omega) i (by omega)
  rw [Nat.div_add_mod] at this
  exact ne this

end Ruliology.CellularAutomata.Rule30JenPeriodicRows
