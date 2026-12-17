module

public import Ruliology.CellularAutomata.Rule30NegabinaryTripling
public import Ruliology.CellularAutomata.Rule30Diagonals
public import Ruliology.CellularAutomata.Rule30Certificates.MaskHistories

/-!
# The signed base −2 difference of two Rule 30 rows, and how soon the `101` maps see it

Rows are read from a right edge that moves one site east per tick, padded white to the east: bit `j` of a row is
the cell at depth `j`. The `101` map `mark a` marks the western cell of every black–white–black triple, and `read`
weighs depth `j` by `(-2)^j`, as in `Rule30NegabinaryTripling`. For two distinct rows agreeing at all depths at or beyond
`n`, take the finite difference `D = read b n - read a n`. This works for any common western extension.

Observation by whole `101` maps:
* `six_maps_expose_a_flip`, `five_maps_can_miss_a_flip`: six maps, at ticks 0 to 5, expose any single changed
  cell, and five can miss one.
* `nine_maps_determine_a_row`, `nine_maps_read_each_depth`, `eight_maps_can_miss_a_difference`: nine maps
  determine any row, the cell at depth `j` from depths below `j + 8`; eight can miss a difference.
  The proof reads the maps from the right edge westward. A table of 1,466 pairs of nine-tick column histories is
  closed under both choices of the next cell, and after a first difference the maps separate within eight depths
  (`Rule30Certificates/MaskHistories`). For a single change all later inputs are shared, and six ticks suffice.

The signed difference:
* With two white padding cells, `DamagePyramid.damage_tick` gives `D' = 3 * D - 2 * ΔB`, with `ΔB` the same
  difference of the maps. `DamagePyramid.Discount.Tracks.tick` handles any common western tail.
* `one_flip_triples_at_most_five_times`, `no_nine_triplings_in_a_row`, `triplings_attained`: a single flip's `D`
  triples without correction at most five times from the start, no nonzero finite `D` nine times in a row, and
  both bounds are attained.
* `DamagePyramid.sign_top`: `D` is never zero and has the sign of its deepest term `(-2)^K * (b K - a K)`.
* `DamagePyramid.advance`, `DamagePyramid.hold`, `DamagePyramid.retreat_one`: one tick multiplies that term by
  `4` or `-4` (an advance over a white or a black cell), `2` (a hold) or `-1` (a retreat of one site).
* `DamagePyramid.retreat_sign`, `DamagePyramid.both_signs`: a retreat of `r` sites reverses the sign exactly when
  the old black copy's new cell at the new front differs from `r % 2`; for every `r ≥ 2` one shared cell can
  choose either sign for the same input difference.
* `Ride.growth`: the flip at depth 1200 of the seed's row at tick 800 rides the white left diagonal 399 for ever,
  with `2^(1199+2n) < |D n| < 2^(1201+2n)`.
* `DamagePyramid.Discount.convergence_iff`, `DamagePyramid.Discount.sum_recovers`: the series of `ΔB t / 3^t`
  converges exactly when its terms tend to zero, exactly when `2^(K t) / 3^t` does, and then two thirds of its sum
  is `D 0`. A 96-tick estimate (`DamagePyramid.Discount.discount96`) carries the argument.

The XOR motion of the leftmost difference is in `Rule30ErrorEdge` and `Rule30RootedFront`; nothing here concerns a
particular column, the centre included.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SignedDamage

/-!
# One flipped bit of Rule 30 read in base −2

The frame: a row is `a : Nat → Bool`, bit `j` the cell at depth `j` from the right edge, and one
tick of Rule 30 is `child a j = rule (a j) (prev a j) (prev (prev a) j)`; the row integer is
`read a n = Σ_{j<n} (-2)^j * bit (a j)`. The definitions, `local_balance`, `partial_sum` and
`finite_tick` are the kit's `Rule30NegabinaryTripling.Signed`, exported here.

Compare two rows `a` (before) and `b` (after a flip). `Front a b K` says that they agree at every
depth above `K` and differ at `K`: `K` is the leftmost difference. The damage is
`read b n - read a n`, for any `n > K`.

* `damage_tick`: the damage obeys the tripling law with the `101` marks replaced by their change,
  `D' = 3 * D - 2 * ΔB`.
* `sign_top`: the damage is never zero and has the sign of its deepest term
  `top a b K = (-2)^K * (bit (b K) - bit (a K))`.
* One tick moves the leftmost difference by one of four local cases. Write `c = a (K+1)` and
  `u = a (K+2)` for the common cells one and two sites west of it.
  - `advance`: `c` white. The front moves to `K + 2` and the new top is `4 * top` when `u` is
    white, `-4 * top` when `u` is black.
  - `hold`: `c` black and the copy that is white at `K` is white at `K - 1`. The front moves to
    `K + 1` and the new top is `2 * top`.
  - `retreat_one`: `c` black, the white copy black at `K - 1`, and the other copy black at `K - 1`
    or `K - 2`. The front stays at depth `K` (one site east) and the new top is `-top`.
  - `retreat_long`: otherwise. The copies agree at `K` and above.
* `sign_advance_white`, `sign_hold`: the damage keeps its sign. `sign_advance_black`,
  `sign_retreat_one`: it reverses. A front that only holds and advances over white cells
  therefore keeps one sign.
-/

namespace DamagePyramid
open Ruliology.CellularAutomata

export Ruliology.CellularAutomata.Rule30NegabinaryTripling.Signed
  (bit hole flux local_balance prev child mark read partial_sum finite_tick)

/-- **The damage triples, corrected by the change in `101` marks.** -/
theorem damage_tick (a b : Nat → Bool) (n : Nat) (ha : a n = false) (ha' : a (n+1) = false)
    (hb : b n = false) (hb' : b (n+1) = false) :
    read (child b) (n+2) - read (child a) (n+2) =
      3 * (read b (n+2) - read a (n+2)) - 2 * (read (mark b) (n+2) - read (mark a) (n+2)) := by
  rw [finite_tick b n hb hb', finite_tick a n ha ha']
  omega

/-! ## The sign of the damage is the sign of its deepest term -/

theorem bit_cases (a : Bool) : (a = true ∧ bit a = 1) ∨ (a = false ∧ bit a = 0) := by
  cases a <;> simp [bit]

theorem two_pow_pos : ∀ n : Nat, 0 < (2 : Int) ^ n
  | 0 => by decide
  | n + 1 => by rw [Int.pow_succ]; have := two_pow_pos n; omega

theorem neg_two_pow : ∀ n : Nat,
    ((-2 : Int) ^ n = 2 ^ n ∧ n % 2 = 0) ∨ ((-2 : Int) ^ n = -(2 ^ n) ∧ n % 2 = 1)
  | 0 => Or.inl ⟨by decide, rfl⟩
  | n + 1 => by
    rw [Int.pow_succ, Int.pow_succ (2 : Int)]
    rcases neg_two_pow n with ⟨h, hn⟩ | ⟨h, hn⟩
    · exact Or.inr ⟨by rw [h]; omega, by omega⟩
    · exact Or.inl ⟨by rw [h]; omega, by omega⟩

/-- The sharp ranges of `n` base −2 digits, for any row. -/
theorem read_bounds (a : Nat → Bool) : ∀ n : Nat,
    (n % 2 = 0 → -(2 * 2 ^ n - 2) ≤ 3 * read a n ∧ 3 * read a n ≤ 2 ^ n - 1) ∧
    (n % 2 = 1 → -(2 ^ n - 2) ≤ 3 * read a n ∧ 3 * read a n ≤ 2 * 2 ^ n - 1)
  | 0 => by simp [read]
  | n + 1 => by
    obtain ⟨ih0, ih1⟩ := read_bounds a n
    have hp := two_pow_pos n
    have hs : (2 : Int) ^ (n + 1) = 2 ^ n * 2 := Int.pow_succ 2 n
    have hr : read a (n + 1) = read a n + (-2) ^ n * bit (a n) := rfl
    rw [hr]
    rcases neg_two_pow n with ⟨h, hn⟩ | ⟨h, hn⟩ <;> rw [h] <;>
      rcases bit_cases (a n) with ⟨-, hb⟩ | ⟨-, hb⟩ <;> rw [hb]
    · have := ih0 hn; exact ⟨fun _ => by omega, fun _ => ⟨by omega, by omega⟩⟩
    · have := ih0 hn; exact ⟨fun _ => by omega, fun _ => ⟨by omega, by omega⟩⟩
    · have := ih1 hn; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩
    · have := ih1 hn; exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => by omega⟩

/-- Two readings of `K` digits differ by less than `2^K`. -/
theorem diff_lt (a b : Nat → Bool) (K : Nat) :
    -(2 ^ K) < read b K - read a K ∧ read b K - read a K < 2 ^ K := by
  have hp := two_pow_pos K
  obtain ⟨a0, a1⟩ := read_bounds a K
  obtain ⟨b0, b1⟩ := read_bounds b K
  rcases Nat.mod_two_eq_zero_or_one K with hk | hk
  · have := a0 hk; have := b0 hk; constructor <;> omega
  · have := a1 hk; have := b1 hk; constructor <;> omega

/-- The leftmost difference of two rows is at depth `K`. -/
def Front (a b : Nat → Bool) (K : Nat) : Prop := (∀ i, K < i → a i = b i) ∧ a K ≠ b K

/-- The deepest term of the damage. -/
def top (a b : Nat → Bool) (K : Nat) : Int := (-2 : Int) ^ K * (bit (b K) - bit (a K))

theorem read_agree_split (a b : Nat → Bool) (K : Nat) (hag : ∀ i, K < i → a i = b i) :
    ∀ j : Nat, read b (K + 1 + j) - read a (K + 1 + j) = read b K - read a K + top a b K
  | 0 => by
    show (read b K + (-2) ^ K * bit (b K)) - (read a K + (-2) ^ K * bit (a K)) = _
    rw [top, Int.mul_sub]; omega
  | j + 1 => by
    show (read b (K + 1 + j) + (-2) ^ (K + 1 + j) * bit (b (K + 1 + j))) -
      (read a (K + 1 + j) + (-2) ^ (K + 1 + j) * bit (a (K + 1 + j))) = _
    rw [hag (K + 1 + j) (by omega)]
    have := read_agree_split a b K hag j
    omega

theorem top_cases (a b : Nat → Bool) (K : Nat) (hne : a K ≠ b K) :
    top a b K = 2 ^ K ∨ top a b K = -(2 ^ K) := by
  have he : bit (b K) - bit (a K) = 1 ∨ bit (b K) - bit (a K) = -1 := by
    rcases bit_cases (a K) with ⟨ha, hav⟩ | ⟨ha, hav⟩ <;>
      rcases bit_cases (b K) with ⟨hb, hbv⟩ | ⟨hb, hbv⟩ <;> rw [hav, hbv]
    · exact absurd (ha.trans hb.symm) hne
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)
    · exact absurd (ha.trans hb.symm) hne
  unfold top
  rcases neg_two_pow K with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rcases he with he | he <;> rw [he] <;> omega

/-- **The damage is never zero and has the sign of its deepest term.** -/
theorem sign_top {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K) :
    (0 < read b n - read a n ↔ 0 < top a b K) ∧ read b n - read a n ≠ 0 := by
  have hs := read_agree_split a b K hf.1 (n - K - 1)
  rw [show K + 1 + (n - K - 1) = n by omega] at hs
  have hd := diff_lt a b K
  have hp := two_pow_pos K
  rcases top_cases a b K hf.2 with ht | ht <;> rw [ht] at hs ⊢ <;>
    exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, by omega⟩

/-! ## One tick at the leftmost difference -/

theorem child_two (x : Nat → Bool) (j : Nat) :
    child x (j + 2) = Rule30Jen.rule (x (j + 2)) (x (j + 1)) (x j) := rfl

theorem child_one (x : Nat → Bool) (j : Nat) :
    child x (j + 1) = Rule30Jen.rule (x (j + 1)) (x j) (prev x j) := rfl

/-- Above `K + 2` the children agree: every input is above `K`. -/
theorem child_agree {a b : Nat → Bool} {K : Nat} (hag : ∀ i, K < i → a i = b i) :
    ∀ i, K + 2 < i → child a i = child b i := by
  intro i hi
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  rw [child_two, child_two, hag (j + 2) (by omega), hag (j + 1) (by omega), hag j (by omega)]

theorem pow_two_more (K : Nat) : (-2 : Int) ^ (K + 2) = (-2) ^ K * (-2) * (-2) := by
  rw [show K + 2 = K + 1 + 1 from rfl, Int.pow_succ, Int.pow_succ]

theorem advance_core (P : Int) (u x y : Bool) (hne : x ≠ y) :
    Rule30Jen.rule u false x ≠ Rule30Jen.rule u false y ∧
      P * (-2) * (-2) * (bit (Rule30Jen.rule u false y) - bit (Rule30Jen.rule u false x)) =
        (if u then -4 else 4) * (P * (bit y - bit x)) := by
  cases u <;> cases x <;> cases y <;> simp_all [Rule30Jen.rule, bit] <;> omega

/-- **Advance.** With the common cell one site west white, the front moves one site west. -/
theorem advance {a b : Nat → Bool} {K : Nat} (hf : Front a b K) (hc : a (K + 1) = false) :
    Front (child a) (child b) (K + 2) ∧
      top (child a) (child b) (K + 2) = (if a (K + 2) then -4 else 4) * top a b K := by
  have hcb : b (K + 1) = false := by rw [← hf.1 (K + 1) (by omega)]; exact hc
  have hu : b (K + 2) = a (K + 2) := (hf.1 (K + 2) (by omega)).symm
  have core := advance_core ((-2 : Int) ^ K) (a (K + 2)) (a K) (b K) hf.2
  refine ⟨⟨child_agree hf.1, ?_⟩, ?_⟩
  · rw [child_two, child_two, hc, hcb, hu]; exact core.1
  · unfold top
    rw [child_two, child_two, hc, hcb, hu, pow_two_more]
    exact core.2

theorem hold_core (P : Int) (u x y px py : Bool) (hne : x ≠ y)
    (hw : (x = false → px = false) ∧ (y = false → py = false)) :
    Rule30Jen.rule u true x = Rule30Jen.rule u true y ∧
      Rule30Jen.rule true x px ≠ Rule30Jen.rule true y py ∧
      P * (-2) * (bit (Rule30Jen.rule true y py) - bit (Rule30Jen.rule true x px)) =
        2 * (P * (bit y - bit x)) := by
  cases u <;> cases x <;> cases y <;> cases px <;> cases py <;>
    simp_all [Rule30Jen.rule, bit] <;> omega

/-- **Hold.** With the common cell one site west black and the copy that is white at the front
white one site east, the front stays at its site (one depth deeper). -/
theorem hold {a b : Nat → Bool} {K : Nat} (hf : Front a b K) (hc : a (K + 1) = true)
    (hw : (a K = false → prev a K = false) ∧ (b K = false → prev b K = false)) :
    Front (child a) (child b) (K + 1) ∧ top (child a) (child b) (K + 1) = 2 * top a b K := by
  have hcb : b (K + 1) = true := by rw [← hf.1 (K + 1) (by omega)]; exact hc
  have hu : b (K + 2) = a (K + 2) := (hf.1 (K + 2) (by omega)).symm
  have core := hold_core ((-2 : Int) ^ K) (a (K + 2)) (a K) (b K) (prev a K) (prev b K) hf.2 hw
  refine ⟨⟨fun i hi => ?_, ?_⟩, ?_⟩
  · rcases Nat.lt_or_ge (K + 2) i with h | h
    · exact child_agree hf.1 i h
    · rw [show i = K + 2 by omega, child_two, child_two, hc, hcb, hu]; exact core.1
  · rw [child_one, child_one, hc, hcb]; exact core.2.1
  · unfold top
    rw [child_one, child_one, hc, hcb, Int.pow_succ]
    exact core.2.2

theorem retreat_core (P : Int) (u x y px py qx qy : Bool) (hne : x ≠ y)
    (hw : (x = false → px = true ∧ (py || qy) = true) ∧
      (y = false → py = true ∧ (px || qx) = true)) :
    Rule30Jen.rule u true x = Rule30Jen.rule u true y ∧
      Rule30Jen.rule true x px = Rule30Jen.rule true y py ∧
      Rule30Jen.rule x px qx ≠ Rule30Jen.rule y py qy ∧
      P * (bit (Rule30Jen.rule y py qy) - bit (Rule30Jen.rule x px qx)) =
        -(P * (bit y - bit x)) := by
  cases u <;> cases x <;> cases y <;> cases px <;> cases py <;> cases qx <;> cases qy <;>
    simp_all [Rule30Jen.rule, bit] <;> omega

/-- **One-site retreat.** The front cell heals and the cell one site east carries the
difference, now with the copies' colours exchanged. -/
theorem retreat_one {a b : Nat → Bool} {K : Nat} (hf : Front a b K) (hc : a (K + 1) = true)
    (hw : (a K = false → prev a K = true ∧ (prev b K || prev (prev b) K) = true) ∧
      (b K = false → prev b K = true ∧ (prev a K || prev (prev a) K) = true)) :
    Front (child a) (child b) K ∧ top (child a) (child b) K = -top a b K := by
  have hcb : b (K + 1) = true := by rw [← hf.1 (K + 1) (by omega)]; exact hc
  have hu : b (K + 2) = a (K + 2) := (hf.1 (K + 2) (by omega)).symm
  have core := retreat_core ((-2 : Int) ^ K) (a (K + 2)) (a K) (b K) (prev a K) (prev b K)
    (prev (prev a) K) (prev (prev b) K) hf.2 hw
  refine ⟨⟨fun i hi => ?_, core.2.2.1⟩, ?_⟩
  · rcases Nat.lt_or_ge (K + 2) i with h | h
    · exact child_agree hf.1 i h
    · rcases Nat.lt_or_ge (K + 1) i with h' | h'
      · rw [show i = K + 2 by omega, child_two, child_two, hc, hcb, hu]; exact core.1
      · rw [show i = K + 1 by omega, child_one, child_one, hc, hcb]; exact core.2.1
  · unfold top
    exact core.2.2.2

theorem long_core : ∀ u x y px py qx qy : Bool, x ≠ y →
    ((x = false → px = true ∧ py = false ∧ qy = false) ∧
      (y = false → py = true ∧ px = false ∧ qx = false)) →
    Rule30Jen.rule u true x = Rule30Jen.rule u true y ∧
      Rule30Jen.rule true x px = Rule30Jen.rule true y py ∧
      Rule30Jen.rule x px qx = Rule30Jen.rule y py qy := by
  decide

/-- **Longer retreat.** Otherwise the copies agree at the old front and everywhere west of it. -/
theorem retreat_long {a b : Nat → Bool} {K : Nat} (hf : Front a b K) (hc : a (K + 1) = true)
    (hw : (a K = false → prev a K = true ∧ prev b K = false ∧ prev (prev b) K = false) ∧
      (b K = false → prev b K = true ∧ prev a K = false ∧ prev (prev a) K = false)) :
    ∀ i, K ≤ i → child a i = child b i := by
  have hcb : b (K + 1) = true := by rw [← hf.1 (K + 1) (by omega)]; exact hc
  have hu : b (K + 2) = a (K + 2) := (hf.1 (K + 2) (by omega)).symm
  have core := long_core (a (K + 2)) (a K) (b K) (prev a K) (prev b K)
    (prev (prev a) K) (prev (prev b) K) hf.2 hw
  intro i hi
  rcases Nat.lt_or_ge (K + 2) i with h | h
  · exact child_agree hf.1 i h
  · rcases Nat.lt_or_ge (K + 1) i with h' | h'
    · rw [show i = K + 2 by omega, child_two, child_two, hc, hcb, hu]; exact core.1
    · rcases Nat.lt_or_ge K i with h'' | h''
      · rw [show i = K + 1 by omega, child_one, child_one, hc, hcb]; exact core.2.1
      · rw [show i = K by omega]; exact core.2.2

/-! ## The sign of the damage under each case

The damage is `read b n - read a n` before the tick and `read (child b) (n + 2) -
read (child a) (n + 2)` after it, for any `n` above the front (for finite rows, any `n` past both
supports gives the whole row integers). -/

theorem sign_advance_white {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K)
    (hc : a (K + 1) = false) (hu : a (K + 2) = false) :
    0 < read (child b) (n + 2) - read (child a) (n + 2) ↔ 0 < read b n - read a n := by
  obtain ⟨hf', ht⟩ := advance hf hc
  rw [(sign_top (n := n + 2) (by omega) hf').1, ht, hu, (sign_top hK hf).1]
  exact ⟨fun h => by simp at h; omega, fun h => by simp; omega⟩

theorem sign_advance_black {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K)
    (hc : a (K + 1) = false) (hu : a (K + 2) = true) :
    0 < read (child b) (n + 2) - read (child a) (n + 2) ↔ read b n - read a n < 0 := by
  obtain ⟨hf', ht⟩ := advance hf hc
  have h0 := sign_top hK hf
  rw [(sign_top (n := n + 2) (by omega) hf').1, ht, hu]
  have := top_cases a b K hf.2
  constructor
  · intro h; simp at h
    rcases Int.lt_or_gt_of_ne h0.2 with h1 | h1
    · exact h1
    · have := h0.1.mp h1; omega
  · intro h; simp
    rcases this with h2 | h2
    · have := h0.1.mpr (by rw [h2]; exact two_pow_pos K); omega
    · rw [h2]; have := two_pow_pos K; omega

theorem sign_hold {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K)
    (hc : a (K + 1) = true)
    (hw : (a K = false → prev a K = false) ∧ (b K = false → prev b K = false)) :
    0 < read (child b) (n + 2) - read (child a) (n + 2) ↔ 0 < read b n - read a n := by
  obtain ⟨hf', ht⟩ := hold hf hc hw
  rw [(sign_top (n := n + 2) (by omega) hf').1, ht, (sign_top hK hf).1]
  constructor <;> intro h <;> omega

theorem sign_retreat_one {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K)
    (hc : a (K + 1) = true)
    (hw : (a K = false → prev a K = true ∧ (prev b K || prev (prev b) K) = true) ∧
      (b K = false → prev b K = true ∧ (prev a K || prev (prev a) K) = true)) :
    0 < read (child b) (n + 2) - read (child a) (n + 2) ↔ read b n - read a n < 0 := by
  obtain ⟨hf', ht⟩ := retreat_one hf hc hw
  have h0 := sign_top hK hf
  rw [(sign_top (n := n + 2) (by omega) hf').1, ht]
  have := top_cases a b K hf.2
  constructor
  · intro h
    rcases Int.lt_or_gt_of_ne h0.2 with h1 | h1
    · exact h1
    · have := h0.1.mp h1; omega
  · intro h
    rcases this with h2 | h2
    · have := h0.1.mpr (by rw [h2]; exact two_pow_pos K); omega
    · rw [h2]; have := two_pow_pos K; omega

end DamagePyramid

/-!
# The size of signed damage over two successive rows

Read both rows in the same frame, moving its right edge one site east per tick.
If the leftmost mismatch has depth K, the signed difference can be very small
compared with 2^K. Its magnitude and the next magnitude cannot *both* be
at most 2^(K−1).

For K = j+1, split both readings just below j. The omitted tails each
contribute less than 2^j to their respective differences. The two remaining
digits now and four remaining digits after a tick are enough for the bound.
-/

namespace DamagePyramid
open Ruliology.CellularAutomata

private def pair (x y : Bool) : Int := bit x - 2 * bit y

/-- The child block starting at j. The six arguments read from east to west
at depths j−2 through j+3, padded with white beyond the right edge. -/
private def nextFour (p q r s c u : Bool) : Int :=
  pair (Rule30Jen.rule r q p) (Rule30Jen.rule s r q) +
    4 * pair (Rule30Jen.rule c s r) (Rule30Jen.rule u c s)

/-- The copies disagree at s and agree at c and u. Cancellation in the
two-digit block requires the same oriented mismatch at r. In that case
the four child digits cannot cancel to within a unit. -/
private theorem local_bound : ∀ p q r s P Q R S c u : Bool, s ≠ S →
    2 ≤ (pair R S - pair r s).natAbs ∨
    2 ≤ (nextFour P Q R S c u - nextFour p q r s c u).natAbs := by
  decide

private theorem read_two (a : Nat → Bool) (j : Nat) :
    read a (j + 2) = read a j + (-2)^j * pair (a j) (a (j + 1)) := by
  rw [read, read, Int.pow_succ, pair]
  grind

private theorem read_children (a : Nat → Bool) (j : Nat) :
    read (child a) (j + 4) = read (child a) j + (-2)^j *
      nextFour (prev (prev a) j) (prev a j) (a j) (a (j+1)) (a (j+2)) (a (j+3)) := by
  rw [show j + 4 = j + 2 + 2 from rfl, read_two, read_two, pow_two_more,
    child_one, child_two, child_two a (j+1), nextFour]
  unfold child
  grind

/-- A block of magnitude at least two dominates every possible tail. -/
private theorem dominates (a b : Nat → Bool) (n j : Nat) (x y : Int)
    (ha : read a n = read a j + (-2)^j * x)
    (hb : read b n = read b j + (-2)^j * y)
    (h : 2 ≤ (y - x).natAbs) :
    2^j < (read b n - read a n).natAbs := by
  have eq : read b n - read a n = read b j - read a j + (-2)^j * (y - x) := by
    rw [Int.mul_sub]
    omega
  rw [eq]
  have hd := diff_lt a b j
  have hp := two_pow_pos j
  have hc : ((2^j : Nat) : Int) = 2^j := Int.natCast_pow 2 j
  have hmul : 2 * 2^j ≤ (2 : Int)^j * (y - x) ∨ (2 : Int)^j * (y - x) ≤ -(2 * 2^j) := by
    rcases show 2 ≤ y - x ∨ y - x ≤ -2 by omega with h₁ | h₁
    · have := Int.mul_le_mul_of_nonneg_left h₁ (Int.le_of_lt hp)
      omega
    · have := Int.mul_le_mul_of_nonneg_left h₁ (Int.le_of_lt hp)
      omega
  rcases neg_two_pow j with ⟨hs, -⟩ | ⟨hs, -⟩
  · rw [hs]
    omega
  · rw [hs, Int.neg_mul]
    omega

/-- Cut both readings at a common depth above all disagreements. -/
private theorem cut {a b : Nat → Bool} {K n : Nat}
    (hK : K < n) (he : ∀ i, K < i → a i = b i) :
    read b n - read a n = read b (K+1) - read a (K+1) := by
  have h := read_agree_split a b K he (n - K - 1)
  rw [show K + 1 + (n - K - 1) = n by omega] at h
  exact h.trans (read_agree_split a b K he 0).symm

/-- The complementary upper bound needs only the current row. -/
theorem one_row_bound {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K) :
    (read b n - read a n).natAbs < 2^(K+1) := by
  rw [cut hK hf.1]
  have := diff_lt a b (K+1)
  have hc : ((2^(K+1) : Nat) : Int) = 2^(K+1) := Int.natCast_pow 2 (K+1)
  omega

/-- The depth scale of the current front is less than twice the larger
of this tick's and the next tick's absolute signed damage. -/
theorem two_row_bound {a b : Nat → Bool} {K n : Nat} (hK : K < n) (hf : Front a b K) :
    2^K < 2 * max (read b n - read a n).natAbs
      (read (child b) (n+2) - read (child a) (n+2)).natAbs := by
  cases K with
  | zero =>
    have := Int.natAbs_pos.mpr (sign_top hK hf).2
    rw [Nat.pow_zero]
    omega
  | succ j =>
    rw [cut hK hf.1, cut (n := n+2) (by omega) (child_agree hf.1), Nat.pow_succ]
    change 2^j * 2 < 2 * max (read b (j+2) - read a (j+2)).natAbs
      (read (child b) (j+4) - read (child a) (j+4)).natAbs
    have h := local_bound (prev (prev a) j) (prev a j) (a j) (a (j+1))
      (prev (prev b) j) (prev b j) (b j) (b (j+1)) (b (j+2)) (b (j+3)) hf.2
    rcases h with h | h
    · have := dominates a b (j+2) j _ _ (read_two a j) (read_two b j) h
      omega
    · rw [← hf.1 (j+2) (by omega), ← hf.1 (j+3) (by omega)] at h
      have hb := read_children b j
      rw [← hf.1 (j+2) (by omega), ← hf.1 (j+3) (by omega)] at hb
      have := dominates (child a) (child b) (j+4) j _ _ (read_children a j) hb h
      omega

end DamagePyramid

/-! The front sign at every retreat length, and sharpness for finite row pairs.
    W and B retain their labels from the old front throughout one update. -/
namespace DamagePyramid
open Ruliology.CellularAutomata

theorem sign_bit {a b : Nat → Bool} {K n : Nat} (hn : K < n) (hf : Front a b K) :
    0 < read b n - read a n ↔ (b K).toNat = 1 - K%2 := by
  rw [(sign_top hn hf).1]
  have ne := hf.2
  have p := two_pow_pos K
  unfold top
  rcases neg_two_pow K with ⟨e,par⟩ | ⟨e,par⟩ <;>
    cases ha : a K <;> cases hb : b K <;>
    simp [e,par,bit,ha,hb] at ne ⊢ <;> omega

/-- The two signs differ iff the old black copy's new bit and r have opposite parity.
    J + r = K + 1 expresses a retreat of r sites (r=0 for a hold). -/
theorem retreat_sign {w b : Nat → Bool} {K J n r : Nat}
    (h : Front w b K) (hb : b K = true) (after : Front (child w) (child b) J)
    (motion : J+r = K+1) (hn : K < n) :
    (¬ (0 < read (child b) (n+2) - read (child w) (n+2) ↔ 0 < read b n - read w n)) ↔
      (child b J).toNat ≠ r%2 := by
  rw [sign_bit (by omega) after, sign_bit hn h,hb]
  cases child b J <;> simp <;> omega

/-- Depth 1 is the only cell depending on x. From depth 3 to K−1 the
    copies are complementary. Above K they always agree. -/
def pairRow (K : Nat) (black x : Bool) (i : Nat) : Bool :=
  if i = 1 then x else
  decide (i = 0 ∨ i = K+1 ∨ (black = true ∧ i = K) ∨ (black = false ∧ 3 ≤ i ∧ i < K))

theorem same_input (K i : Nat) (x y : Bool) :
    bit (pairRow K true x i) - bit (pairRow K false x i) =
    bit (pairRow K true y i) - bit (pairRow K false y i) := by
  by_cases h : i = 1 <;> simp [pairRow,h]

private theorem old_front (K : Nat) (hk : 4 ≤ K) (x : Bool) :
    Front (pairRow K false x) (pairRow K true x) K := by
  constructor
  · intro i hi
    simp [pairRow,show i ≠ 1 by omega, show i ≠ K by omega,show ¬i<K by omega]
  · simp [pairRow,show K ≠ 1 by omega,show K ≠ 0 by omega]

private theorem new_front (K : Nat) (hk : 4 ≤ K) (x : Bool) :
    Front (child (pairRow K false x)) (child (pairRow K true x)) 3 ∧
    child (pairRow K true x) 3 = x := by
  have b : child (pairRow K true x) 3 = x := by
    cases x <;> simp [child,prev,pairRow,Rule30Jen.rule,show 3 ≠ K by omega,
      show 2 ≠ K by omega,show 3 ≠ K+1 by omega, show 2 ≠ K+1 by omega]
  refine ⟨⟨?_,?_⟩,b⟩
  · intro i hi
    by_cases high : K+2 < i
    · exact child_agree (old_front K hk x).1 i high
    obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
    rw [child_two,child_two]
    simp only [pairRow,Rule30Jen.rule,ite_eq_right (show j+2 ≠ 1 by omega),
      ite_eq_right (show j+1 ≠ 1 by omega),ite_eq_right (show j ≠ 1 by omega)]
    apply Bool.eq_iff_iff.mpr
    simp [Bool.xor]
    grind
  · rw [b]
    cases x <;> simp [child,prev,pairRow,Rule30Jen.rule,show 3 < K by omega,
      show 3 ≠ K+1 by omega, show 2 ≠ K+1 by omega]

/-- Every distance r ≥ 2 admits either sign at the same distance and for
    exactly the same full signed input discrepancy, by varying one common
    bit at spatial distance r+1. These are general pairs of finite rows. -/
theorem both_signs (r : Nat) (hr : 2 ≤ r) (x : Bool) :
    let w := pairRow (r+2) false x
    let b := pairRow (r+2) true x
    Front w b (r+2) ∧ Front (child w) (child b) 3 ∧
      (0 < read (child b) (r+6) - read (child w) (r+6) ↔ x = false) := by
  dsimp only
  have h := new_front (r+2) (by omega) x
  refine ⟨old_front _ (by omega) x,h.1,?_⟩
  rw [sign_bit (by omega) h.1,h.2]
  cases x <;> decide


/-- In fact the remaining mismatch is a single bit. -/
theorem collapse (r : Nat) (hr : 2 ≤ r) (x : Bool) (n : Nat) (hn : 3 < n) :
    let w := pairRow (r+2) false x
    let b := pairRow (r+2) true x
    (∀ j, j ≠ 3 → child w j = child b j) ∧
      read (child b) n - read (child w) n = if x then -8 else 8 := by
  dsimp only
  have f := new_front (r+2) (by omega) x
  have lo (j : Nat) (h : j < 3) :
      pairRow (r+2) true x j = pairRow (r+2) false x j := by
    simp [pairRow,show j ≠ r+2 by omega,show ¬3≤j by omega]
  have low (j : Nat) (h : j < 3) :
      child (pairRow (r+2) false x) j = child (pairRow (r+2) true x) j := by
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl | rfl | rfl <;>
      simp only [child,prev,lo 0 (by decide),lo 1 (by decide),lo 2 (by decide)]
  constructor
  · intro j hj
    rcases Nat.lt_or_gt_of_ne hj with h|h
    · exact low j h
    · exact f.1.1 j h
  · have p := read_agree_split _ _ 3 f.1.1 (n-4)
    rw [show 3+1+(n-4)=n by omega] at p
    rw [p,top,f.2]
    have ne := f.1.2
    rw [f.2] at ne
    have same : read (child (pairRow (r+2) false x)) 3 =
        read (child (pairRow (r+2) true x)) 3 := by
      simp only [read,low 0 (by decide),low 1 (by decide),low 2 (by decide)]
    rw [same,Int.sub_self,Int.zero_add]
    cases h : child (pairRow (r+2) false x) 3 <;> rw [h] at ne <;> cases x <;> first | contradiction | decide

end DamagePyramid

/-!
# A permanent advance on the single seed

The left-edge packed recurrence and the 501 → 509 return through index 399
are also used in the kit's Rule30EdgeLocation. Here the diagonal recurrence
transports that return from tick 501, then a check of the eight phases fixes
the white cell used by DamagePyramid.advance at every tick.
-/

namespace Ride
open Ruliology.CellularAutomata Rule30Jen Rule30Diagonals DamagePyramid

private def leftRow : Nat → Nat
  | 0 => 1
  | t + 1 =>
    let a := leftRow t
    (a <<< 2) ^^^ ((a <<< 1) ||| a)

private theorem bit_left (t j : Nat) : (leftRow t).testBit j = D j t := by
  induction t generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [leftRow,D,cell,Nat.testBit_succ] <;> omega
  | succ t ih =>
    rw [leftRow]
    simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
    match j with
    | 0 => simp [ih,D_zero]
    | 1 => simp [ih,D_zero,D_one]
    | i+2 => simp [ih,D_step]

set_option maxRecDepth 8192 in
private theorem checked : leftRow 509 % 2^400 = leftRow 501 % 2^400 ∧
    (∀ k : Fin 8, (leftRow (501+k.val)).testBit 399 = false) ∧
    (leftRow 800).testBit 401 = true := by decide +kernel

theorem returns (t : Nat) (ht : 501 ≤ t) (j : Nat) (hj : j ≤ 399) :
    D j (t+8) = D j t := by
  induction ht generalizing j with
  | refl =>
    have h := congrArg (fun a : Nat => a.testBit j) checked.1
    simp only [Nat.testBit_mod_two_pow,show j < 400 by omega,decide_true,
      Bool.true_and,bit_left] at h
    exact h
  | @step t _ ih =>
    rw [show t+1+8=t+8+1 by omega]
    match j with
    | 0 => rw [D_zero,D_zero]
    | 1 => rw [D_one,D_one]
    | i+2 => rw [D_step i (t+8),D_step i t,ih i (by omega),ih (i+1) (by omega),ih (i+2) hj]

theorem white (t : Nat) (ht : 501 ≤ t) : D 399 t = false := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t < 509
    · have q := checked.2.1 ⟨t-501,by omega⟩
      change (leftRow (501+(t-501))).testBit 399 = false at q
      rwa [show 501+(t-501)=t by omega,bit_left] at q
    · have e := returns (t-8) (by omega) 399 (by omega)
      rw [show t-8+8=t by omega] at e
      exact e.trans (ih _ (by omega) (by omega))

/-- The undisturbed row in the moving right-edge frame. -/
def seed (n j : Nat) := R j (800+n)

def toggle (a : Nat → Bool) (j : Nat) := if j = 1200 then !a j else a j

private theorem initial (a : Nat → Bool) (hb : a 1199 = true) :
    Front a (toggle a) 1200 ∧ a 1199 = true ∧ toggle a 1199 = true := by
  refine ⟨⟨?_,?_⟩,hb,hb⟩
  · intro i hi
    simp [toggle,Nat.ne_of_gt hi]
  · change a 1200 ≠ !a 1200
    cases a 1200 <;> decide

private theorem black_initial : seed 0 1199 = true := by
  have h := checked.2.2
  rw [bit_left] at h
  unfold seed R
  unfold D at h
  rw [show ((800+0 : Nat) : Int) - ((1199:Nat):Int) =
      ((401:Nat):Int) - ((800:Nat):Int) by omega]
  exact h

/-- Flip just site −400 at age 800, then tick both rows with the same rule. -/
def perturbed : Nat → Nat → Bool
  | 0 => toggle (seed 0)
  | n+1 => child (perturbed n)

theorem seed_next (n : Nat) : seed (n+1) = child (seed n) := by
  funext j
  unfold seed
  rw [← Nat.add_assoc]
  match j with
  | 0 =>
    change R 0 (800+n+1) = rule (R 0 (800+n)) false false
    rw [R_zero,R_zero]
    rfl
  | 1 =>
    change R 1 (800+n+1) = rule (R 1 (800+n)) (R 0 (800+n)) false
    rw [R_one_succ,R_zero]
    cases R 1 (800+n) <;> rfl
  | j+2 => exact R_step j _

theorem control (n : Nat) : seed n (1200+2*n+1) = false := by
  unfold seed R
  rw [show ((800+n : Nat) : Int) - (1200+2*n+1 : Nat) = 399 - ((800+n : Nat) : Int) by omega]
  exact white (800+n) (by omega)

private theorem black_child (a : Nat → Bool) (j : Nat)
    (h : a (j+2) = false) (e : a j = true) : child a (j+2) = true := by
  rw [child_two,h,e]
  cases a (j+1) <;> rfl

/-- The leading difference moves one site west every tick. The adjacent
digit just east of it stays black in both copies. -/
theorem ride (n : Nat) :
    Front (seed n) (perturbed n) (1200+2*n) ∧
      seed n (1199+2*n) = true ∧ perturbed n (1199+2*n) = true := by
  induction n with
  | zero => exact initial _ black_initial
  | succ n ih =>
    have h := control n
    have e : perturbed n (1200+2*n+1) = false :=
      (ih.1.1 _ (by omega)).symm.trans h
    rw [seed_next,perturbed,show 1200+2*(n+1)=1200+2*n+2 by omega,
      show 1199+2*(n+1)=1199+2*n+2 by omega]
    rw [show 1200+2*n+1=1199+2*n+2 by omega] at e
    refine ⟨(advance ih.1 h).1,black_child _ _ ?_ ih.2.1,black_child _ _ e ih.2.2⟩
    rwa [show 1199+2*n+2=1200+2*n+1 by omega]

/-- A shared second digit leaves strictly less than half the leading term
available for cancellation. -/
theorem lower {a b : Nat → Bool} {j n : Nat}
    (hf : Front a b (j+1)) (he : a j = b j) (hn : j+1 < n) :
    2^j < (read b n - read a n).natAbs := by
  have hs := read_agree_split a b (j+1) hf.1 (n-(j+1)-1)
  rw [show j+1+1+(n-(j+1)-1)=n by omega] at hs
  have eq (x : Nat → Bool) : read x (j+1) = read x j + (-2)^j * bit (x j) := rfl
  rw [eq a,eq b,he] at hs
  have hd := diff_lt a b j
  have hc : ((2^j : Nat) : Int) = 2^j := Int.natCast_pow 2 j
  rcases top_cases a b (j+1) hf.2 with ht|ht <;>
    rw [ht,Int.pow_succ] at hs <;> omega

def damage (n : Nat) : Int :=
  read (perturbed n) (1601+2*n) - read (seed n) (1601+2*n)

/-- Pointwise bounds, including the initial flip. -/
theorem growth (n : Nat) :
    2^(1199+2*n) < (damage n).natAbs ∧ (damage n).natAbs < 2^(1201+2*n) := by
  obtain ⟨f,a,b⟩ := ride n
  unfold damage
  constructor
  · rw [show 1200+2*n=1199+2*n+1 by omega] at f
    exact lower f (a.trans b.symm) (by omega)
  · rw [show 1201+2*n=1200+2*n+1 by omega]
    exact one_row_bound (by omega) f

end Ride

/-!
# Convergence of the discounted sum of signed damage

The finite estimate `discount96` is the main step. The
second half proves `convergence_iff`, `absolute_iff` and `sum_recovers`.
All statements use integer arithmetic. `Converges` is the Cauchy criterion
with denominators cleared. `Summable` bounds nonnegative partial sums.
-/

namespace DamagePyramid.Discount
open Ruliology.CellularAutomata
abbrev Row := Nat → Bool

/-! ## The clock at the front -/

/-- Four consecutive colours from the front toward the east. -/
structure Window where
  f : Bool
  e : Bool
  s : Bool
  t : Bool

def window (a : Row) (k : Nat) : Window :=
  ⟨a k, prev a k, prev (prev a) k, prev (prev (prev a)) k⟩

def east (x y : Window) : Bool := if x.f then y.e else x.e

/-- One plus the potential in the note. The shift avoids negative values. -/
def weight (w b : Window) : Nat := 1 + w.s.toNat + 2 * b.e.toNat - b.s.toNat

def pot (x y : Window) : Nat := if x.f then weight y x else weight x y

theorem pot_le (x y : Window) : pot x y ≤ 4 := by
  have hw (a b : Window) : weight a b ≤ 4 := by
    unfold weight
    cases a.s <;> cases b.e <;> cases b.s <;> decide
  unfold pot
  split <;> apply hw

def Quiet (x y : Window) : Prop :=
  hole x.f x.e x.s = hole y.f y.e y.s ∧ hole x.e x.s x.t = hole y.e y.s y.t

private def adv (x : Window) : Window :=
  ⟨x.f, Rule30Jen.rule false x.f x.e, Rule30Jen.rule x.f x.e x.s, Rule30Jen.rule x.e x.s x.t⟩

private def held (x : Window) : Window :=
  ⟨Rule30Jen.rule true x.f x.e, Rule30Jen.rule x.f x.e x.s, Rule30Jen.rule x.e x.s x.t,
    false⟩

/-- For an advance only the low-neighbour branch needs a potential update. -/
private theorem adv_clock (x y : Window) :
    x.f ≠ y.f → Quiet x y → Quiet (adv x) (adv y) →
    east (adv x) (adv y) = east x y ∧
    (east x y = false → pot (adv x) (adv y) = pot x y + 1) := by
  suffices ∀ a b c d e f g h : Bool, a ≠ e →
      Quiet ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ → Quiet (adv ⟨a,b,c,d⟩) (adv ⟨e,f,g,h⟩) →
      east (adv ⟨a,b,c,d⟩) (adv ⟨e,f,g,h⟩) = east ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ ∧
      (east ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ = false →
        pot (adv ⟨a,b,c,d⟩) (adv ⟨e,f,g,h⟩) = pot ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ + 1) by
    exact this x.f x.e x.s x.t y.f y.e y.s y.t
  unfold Quiet
  decide

private def First (x y : Window) : Prop := hole x.f x.e x.s = hole y.f y.e y.s

/-- After a hold only the front mark enters this law. The placeholder at
position three in `held` never occurs in the projection. -/
private theorem hold_clock (x y : Window) :
    x.f ≠ y.f → Quiet x y → First (held x) (held y) → east x y = false →
    east (held x) (held y) = false → pot x y = pot (held x) (held y) + 1 := by
  suffices ∀ a b c d e f g h : Bool, a ≠ e → Quiet ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ →
      First (held ⟨a,b,c,d⟩) (held ⟨e,f,g,h⟩) → east ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ = false →
      east (held ⟨a,b,c,d⟩) (held ⟨e,f,g,h⟩) = false →
      pot ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ = pot (held ⟨a,b,c,d⟩) (held ⟨e,f,g,h⟩) + 1 by
    exact this x.f x.e x.s x.t y.f y.e y.s y.t
  unfold Quiet First
  decide

private theorem child_prev (a : Row) (k : Nat) :
    prev (child a) k = Rule30Jen.rule (prev a k) (prev (prev a) k) (prev (prev (prev a)) k) := by
  cases k <;> rfl

private theorem adv_window (a : Row) (k : Nat) (hc : a (k+1) = false) (hu : a (k+2) = false) :
    window (child a) (k+2) = adv (window a k) := by
  change Window.mk (child a (k+2)) (child a (k+1)) (child a k) (prev (child a) k) = _
  rw [child_two, child_one, child_prev, hc, hu]
  simp [window, adv, child, Rule30Jen.rule]

private theorem held_window (a : Row) (k : Nat) (hc : a (k+1) = true) :
    window (child a) (k+1) =
      { held (window a k) with t := prev (prev (child a)) k } := by
  change Window.mk (child a (k+1)) (child a k) (prev (child a) k) (prev (prev (child a)) k) = _
  rw [child_one, child_prev, hc]
  rfl

/-! ## A leading mismatch with no cancellation from its neighbour -/

def diff (a b : Row) (n : Nat) := read b n - read a n

private theorem drop_high {a b : Row} {k n : Nat}
    (hk : k < n) (he : ∀ i, k < i → a i = b i) :
    diff a b n = diff a b (k+1) := by
  have h := read_agree_split a b k he (n - k - 1)
  rw [show k + 1 + (n - k - 1) = n by omega] at h
  exact h.trans (read_agree_split a b k he 0).symm

private theorem no_cancel {a b : Row} {k : Nat} (hne : a k ≠ b k)
    (hn : a k ≠ prev a k ∨ b k ≠ prev b k) :
    2^k < 2 * (diff a b (k+1)).natAbs := by
  cases k with
  | zero =>
    change a 0 ≠ b 0 at hne
    simp [diff, read]
    cases ha : a 0 <;> cases hb : b 0 <;> simp_all [bit]
  | succ j =>
    change a (j+1) ≠ a j ∨ b (j+1) ≠ b j at hn
    let z := (bit (b j) - bit (a j)) - 2 * (bit (b (j+1)) - bit (a (j+1)))
    have hz : 2 ≤ z.natAbs := by
      exact (show ∀ x y p q : Bool, x ≠ y → (x ≠ p ∨ y ≠ q) →
          2 ≤ ((bit q - bit p) - 2 * (bit y - bit x)).natAbs by decide) _ _ _ _ hne hn
    have eq : diff a b (j+1+1) = diff a b j + (-2)^j * z := by
      simp only [diff, read, Int.pow_succ, z]
      grind
    have hpow : ((-2 : Int)^j).natAbs = 2^j := by
      rw [Int.natAbs_pow]
      rfl
    have hbig := Nat.mul_le_mul_left (2^j) hz
    rw [eq, Nat.pow_succ]
    have hm : ((-2 : Int)^j * z).natAbs = 2^j * z.natAbs := by
      rw [Int.natAbs_mul, hpow]
    have hsmall : (diff a b j).natAbs < 2^j := by
      unfold diff
      have := diff_lt a b j
      have hc : ((2^j : Nat) : Int) = 2^j := Int.natCast_pow 2 j
      omega
    omega

private theorem mark_neighbour (a : Row) (k : Nat) (h : mark a k = true) :
    mark a k ≠ prev (mark a) k := by
  cases k with
  | zero => simp [mark, hole, prev] at h
  | succ j =>
    rw [h, prev]
    simp [mark, hole, prev] at h ⊢
    simp [h]

/-- Even one mismatch of the 101 masks in the upper digits forces a large
difference. The induction strips off matching digits until the first mismatch. -/
theorem mark_bound (a b : Row) (i : Nat) (hne : mark a i ≠ mark b i) :
    ∀ n, i < n → 2^i < 2 * (diff (mark a) (mark b) n).natAbs := by
  intro n
  induction n with
  | zero => omega
  | succ j ih =>
    intro hij
    by_cases h : mark a j = mark b j
    · have hi : i < j := by
        apply Classical.byContradiction; intro he
        exact hne (by rwa [show i = j by omega])
      specialize ih hi
      unfold diff at *
      rw [read, read, h]
      omega
    · have hu : mark a j = true ∨ mark b j = true := by
        cases ha : mark a j <;> cases hb : mark b j <;> simp_all
      have hn := hu.imp (mark_neighbour a j) (mark_neighbour b j)
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i ≤ j))
        (no_cancel h hn)

private theorem quiet_of_small {a b : Row} {k n : Nat} (hk : k < n)
    (h : 4 * (diff (mark a) (mark b) n).natAbs < 2^k) : Quiet (window a k) (window b k) := by
  constructor
  · change mark a k = mark b k
    apply Classical.byContradiction; intro he
    have := mark_bound a b k he n hk
    omega
  · cases k with
    | zero => rfl
    | succ j =>
      change mark a j = mark b j
      apply Classical.byContradiction; intro he
      have := mark_bound a b j he n (by omega)
      rw [Nat.pow_succ] at h
      omega

/-! ## The signed motion lemma -/

private theorem unique_front {a b : Row} {j k : Nat} (h : Front a b j) (g : Front a b k) : j = k := by
  rcases Nat.lt_trichotomy j k with hlt | he | hgt
  · exact (g.2 (h.1 k hlt)).elim
  · exact he
  · exact (h.2 (g.1 j hgt)).elim

/-- Once the white copy has a black neighbour, the next tick is a white
advance and that neighbour remains black. Before then, the potential
accounts for the difference between twice the depth gain and three. -/
def Motion (k l : Nat) (e f : Bool) (p q : Nat) : Prop :=
  (e = true → f = true ∧ l = k+2) ∧
  (e = false → f = false → 2*l + p = 2*k + 3 + q)

private theorem advance_motion {a b : Row} {k : Nat} (hf : Front a b k)
    (hq : Quiet (window a k) (window b k))
    (hr : Quiet (window (child a) (k+2)) (window (child b) (k+2)))
    (hc : a (k+1) = false) (hu : a (k+2) = false) :
    Motion k (k+2) (east (window a k) (window b k))
      (east (window (child a) (k+2)) (window (child b) (k+2)))
      (pot (window a k) (window b k))
      (pot (window (child a) (k+2)) (window (child b) (k+2))) := by
  have hcb := (hf.1 (k+1) (by omega)).symm.trans hc
  have hub := (hf.1 (k+2) (by omega)).symm.trans hu
  rw [adv_window a k hc hu, adv_window b k hcb hub] at hr ⊢
  obtain ⟨he, hp⟩ := adv_clock (window a k) (window b k) hf.2 hq hr
  unfold Motion
  rw [he]
  exact ⟨fun h => ⟨h, rfl⟩, fun h _ => by specialize hp h; omega⟩

private theorem hold_motion {a b : Row} {k : Nat} (hf : Front a b k)
    (hq : Quiet (window a k) (window b k))
    (hr : Quiet (window (child a) (k+1)) (window (child b) (k+1)))
    (hc : a (k+1) = true) (hw : east (window a k) (window b k) = false) :
    Motion k (k+1) (east (window a k) (window b k))
      (east (window (child a) (k+1)) (window (child b) (k+1)))
      (pot (window a k) (window b k))
      (pot (window (child a) (k+1)) (window (child b) (k+1))) := by
  have hcb := (hf.1 (k+1) (by omega)).symm.trans hc
  rw [held_window a k hc, held_window b k hcb] at hr ⊢
  constructor
  · simp [hw]
  · intro _ he
    have hp := hold_clock (window a k) (window b k) hf.2 hq hr.1 hw he
    rw [hp]
    change 2 * (k + 1) + (_ + 1) = 2*k + 3 + pot (held (window a k)) (held (window b k))
    omega

/-- A long retreat contradicts more than doubling in magnitude. -/
private theorem no_long {a b : Row} {k l n : Nat}
    (hk : k < n) (hl : l < n+2) (hf : Front a b k) (hg : Front (child a) (child b) l)
    (hsize : 2 * (diff a b n).natAbs < (diff (child a) (child b) (n+2)).natAbs)
    (hw : east (window a k) (window b k) = true)
    (he : ∀ i, k ≤ i → child a i = child b i) : False := by
  have hne : a k ≠ prev a k ∨ b k ≠ prev b k := by
    have := hf.2
    unfold east window at hw
    cases ha : a k <;> cases hb : b k <;> simp_all
  have ht := no_cancel hf.2 hne
  rw [drop_high hk hf.1] at hsize
  have hlt : l < k := Nat.lt_of_not_ge (fun h => hg.2 (he l h))
  have hi := Nat.pow_le_pow_right (by decide : 0 < 2) (show l+1 ≤ k by omega)
  have hu : (diff (child a) (child b) (n+2)).natAbs < 2^(l+1) := one_row_bound hl hg
  omega

theorem motion {a b : Row} {k l n : Nat}
    (hk : k < n) (hl : l < n+2) (hf : Front a b k) (hg : Front (child a) (child b) l)
    (hsize : 2 * (diff a b n).natAbs < (diff (child a) (child b) (n+2)).natAbs)
    (hs : 0 < diff (child a) (child b) (n+2) ↔ 0 < diff a b n)
    (hq : Quiet (window a k) (window b k))
    (hr : Quiet (window (child a) l) (window (child b) l)) :
    Motion k l (east (window a k) (window b k))
      (east (window (child a) l) (window (child b) l))
      (pot (window a k) (window b k))
      (pot (window (child a) l) (window (child b) l)) := by
  have hflip : ¬(0 < diff (child a) (child b) (n+2) ↔ diff a b n < 0) := by
    have h0 : diff a b n ≠ 0 := (sign_top hk hf).2
    omega
  cases hc : a (k+1) with
  | false =>
    cases hu : a (k+2) with
    | true => exact (hflip (sign_advance_black hk hf hc hu)).elim
    | false =>
      have := unique_front hg (advance hf hc).1
      subst l
      exact advance_motion hf hq hr hc hu
  | true =>
    have hne := hf.2
    cases hw : east (window a k) (window b k) with
    | false =>
      have hh := hold hf hc (by
        unfold east window at hw
        cases ha : a k <;> cases hb : b k <;> simp_all)
      have := unique_front hg hh.1
      subst l
      rw [← hw]
      exact hold_motion hf hq hr hc hw
    | true =>
      by_cases hr1 : (a k = false → prev a k = true ∧ (prev b k || prev (prev b) k) = true) ∧
          (b k = false → prev b k = true ∧ (prev a k || prev (prev a) k) = true)
      · exact (hflip (sign_retreat_one hk hf hc hr1)).elim
      · apply False.elim
        apply no_long hk hl hf hg hsize hw
        apply retreat_long hf hc
        unfold east window at hw
        cases ha : a k <;> cases hb : b k <;> simp_all

/-! ## The finite contradiction

If the black neighbour has appeared by tick 80, the last 15 steps gain
30 in depth. Otherwise the first 80 steps gain at most 122. Comparing
powers at the endpoints avoids logarithms and real arithmetic.
-/

private theorem initialStretch (k p : Nat → Nat) (e : Nat → Bool)
    (hm : ∀ i, i < 95 → Motion (k i) (k (i+1)) (e i) (e (i+1)) (p i) (p (i+1))) :
    ∀ i, i ≤ 95 → e i = false → 2*k i + p 0 = 2*k 0 + 3*i + p i := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi he
    have h := hm i (by omega)
    have hf : e i = false := by
      cases hx : e i with
      | false => rfl
      | true => exact (Bool.false_ne_true (he.symm.trans (h.1 hx).1)).elim
    specialize ih (by omega) hf
    have := h.2 hf he
    omega

private theorem suffix (k p : Nat → Nat) (e : Nat → Bool)
    (hm : ∀ i, i < 95 → Motion (k i) (k (i+1)) (e i) (e (i+1)) (p i) (p (i+1)))
    (h : e 80 = true) :
    ∀ i, i ≤ 15 → e (80+i) = true ∧ k (80+i) = k 80 + 2*i := by
  intro i
  induction i with
  | zero => simp [h]
  | succ i ih =>
    intro hi
    obtain ⟨he, hk⟩ := ih (by omega)
    obtain ⟨hf, ht⟩ := (hm (80+i) (by omega)).1 he
    exact ⟨hf, by rw [← Nat.add_assoc, ht, hk]; omega⟩

/-- A front satisfying the clock law cannot stay within the indicated
multiplicative envelope around tripling for 96 successive rows. -/
private theorem impossible (k p : Nat → Nat) (e : Nat → Bool) (d : Nat)
    (hp : ∀ i, p i ≤ 4)
    (hm : ∀ i, i < 95 → Motion (k i) (k (i+1)) (e i) (e (i+1)) (p i) (p (i+1)))
    (bounds : ∀ i, i < 96 → 23 * (3^i * d) < 48 * 2^(k i) ∧ 4 * 2^(k i) < 25 * (3^i * d)) :
    False := by
  cases h : e 80 with
  | false =>
    have h1 := initialStretch k p e hm 80 (by decide) h
    have h2 := hp 80
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show k 80 ≤ k 0 + 122 by omega)
    rw [Nat.pow_add] at hu
    have h3 := (bounds 80 (by decide)).1
    have h4 := (bounds 0 (by decide)).2
    omega
  | true =>
    have hl : k 95 = k 80 + 30 := (suffix k p e hm h 15 (by decide)).2
    have h3 := (bounds 80 (by decide)).1
    have h4 := (bounds 95 (by decide)).2
    rw [hl, Nat.pow_add] at h4
    omega

/-- Denominator-cleared sum of the absolute changes of the 101 masks. -/
def cost (b : Nat → Int) : Nat → Nat
  | 0 => 0
  | i+1 => 3 * cost b i + (b i).natAbs

private theorem scaled_error (d b : Nat → Int)
    (hd : ∀ i, d (i+1) = 3 * d i - 2 * b i) :
    ∀ i, (d i - 3^i * d 0).natAbs ≤ 2 * cost b i := by
  intro i
  induction i with
  | zero => simp [cost]
  | succ i ih =>
    rw [cost, hd, Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]
    omega

private theorem small_cost (d : Nat) (b : Nat → Int)
    (hb : 48 * cost b 96 ≤ 3^96 * d) :
    ∀ i, i ≤ 96 → 48 * cost b i ≤ 3^i * d := by
  have mono (m : Nat) : ∀ i, i ≤ m → 48 * cost b m ≤ 3^m * d → 48 * cost b i ≤ 3^i * d := by
    induction m with
    | zero =>
      intro i hi
      rw [show i = 0 by omega]
      exact id
    | succ m ih =>
      intro i hi hm
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact hm
      · apply ih i (by omega)
        rw [cost, Nat.pow_succ, Nat.mul_right_comm] at hm
        omega
  exact fun i hi => mono 96 i hi hb

/-- Small total cost traps all magnitudes close to exact tripling. -/
private theorem envelope (d b : Nat → Int)
    (hd : ∀ i, d (i+1) = 3 * d i - 2 * b i)
    (hb : 48 * cost b 96 ≤ 3^96 * (d 0).natAbs) :
    ∀ i, i ≤ 96 →
      23 * (3^i * (d 0).natAbs) ≤ 24 * (d i).natAbs ∧
      24 * (d i).natAbs ≤ 25 * (3^i * (d 0).natAbs) := by
  intro i hi
  have hc := small_cost _ b hb i hi
  have he := scaled_error d b hd i
  have heq : ((3 : Int)^i * d 0).natAbs = 3^i * (d 0).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    rfl
  omega

private theorem window_bound
    (k p : Nat → Nat) (e : Nat → Bool) (d b : Nat → Int)
    (hd : ∀ i, d (i+1) = 3 * d i - 2 * b i)
    (hu : ∀ i, (d i).natAbs < 2^(k i + 1))
    (hl : ∀ i, 2^(k i) < 2 * max (d i).natAbs (d (i+1)).natAbs)
    (hp : ∀ i, p i ≤ 4)
    (hm : ∀ i, 2 * (d i).natAbs < (d (i+1)).natAbs →
      (0 < d (i+1) ↔ 0 < d i) → 4 * (b i).natAbs < 2^(k i) →
      4 * (b (i+1)).natAbs < 2^(k (i+1)) →
      Motion (k i) (k (i+1)) (e i) (e (i+1)) (p i) (p (i+1))) :
    3^96 * (d 0).natAbs < 48 * cost b 96 := by
  apply Nat.lt_of_not_ge
  intro hb
  have hen := envelope d b hd hb
  have bounds (i : Nat) (hi : i < 96) :
      23 * (3^i * (d 0).natAbs) < 48 * 2^(k i) ∧ 4 * 2^(k i) < 25 * (3^i * (d 0).natAbs) := by
    have h1 := hen i (by omega)
    have h2 := hen (i+1) (by omega)
    have h3 := hu i
    have h4 := hl i
    rw [Nat.pow_succ] at h3
    rw [Nat.pow_succ, Nat.mul_right_comm (3^i)] at h2
    omega
  have quiet (i : Nat) (hi : i < 96) :
      16 * (b i).natAbs ≤ 3^i * (d 0).natAbs ∧ 4 * (b i).natAbs < 2^(k i) := by
    have h1 := small_cost _ _ hb (i+1) (by omega)
    rw [cost, Nat.pow_succ, Nat.mul_right_comm (3^i)] at h1
    have h2 := bounds i hi
    omega
  apply impossible k p e (d 0).natAbs hp _ bounds
  intro i hi
  have h1 := hen i (by omega)
  have h2 := quiet i (by omega)
  have h3 := hd i
  have h4 := bounds i (by omega)
  exact hm i (by omega) (by omega) h2.2 (quiet (i+1) (by omega)).2

/-! ## Application to rows

Only the **difference** needs a finite width. The two rows may have an
arbitrary common western extension. The reading of the marks reaches
two depths farther than the reading of the damage.
-/

def run (a : Row) : Nat → Row
  | 0 => a
  | i+1 => child (run a i)

def change (a b : Row) (n i : Nat) : Int :=
  diff (mark (run a i)) (mark (run b i)) (n + 2*i + 2)

private theorem difference_tick {a b : Row} {n k : Nat} (hk : k < n) (hf : Front a b k) :
    diff (child a) (child b) (n+2) = 3 * diff a b n - 2 * diff (mark a) (mark b) (n+2) := by
  have he : diff a b (n+2) = diff a b n :=
    (drop_high (by omega : k < n+2) hf.1).trans (drop_high hk hf.1).symm
  rw [← he]
  unfold diff
  rw [partial_sum, partial_sum, prev, prev, prev, prev, prev, prev,
    hf.1 n hk, hf.1 (n+1) (by omega)]
  omega

private theorem child_injective {a b : Row} (h : child a = child b) : a = b := by
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have hp : prev a j = prev b j := by
      cases j with
      | zero => rfl
      | succ j => exact ih j (by omega)
    have hq : prev (prev a) j = prev (prev b) j := by
      rcases j with _ | _ | j
      · rfl
      · rfl
      · exact ih j (by omega)
    have he := congrFun h j
    rw [child, child, hp, hq] at he
    exact (show ∀ x y p q, Rule30Jen.rule x p q = Rule30Jen.rule y p q →
      x = y by decide) _ _ _ _ he

private theorem front_exists {a b : Row} (hne : a ≠ b) :
    ∀ n, (∀ j, n ≤ j → a j = b j) → ∃ k, k < n ∧ Front a b k := by
  intro n
  induction n with
  | zero =>
    intro h
    exact (hne (funext fun i => h i (by omega))).elim
  | succ n ih =>
    intro h
    by_cases he : a n = b n
    · have ht (j : Nat) (hj : n ≤ j) : a j = b j := by
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact he
        · exact h j hlt
      obtain ⟨k, hk, hf⟩ := ih ht
      exact ⟨k, by omega, hf⟩
    · exact ⟨n, by omega, h, he⟩

private theorem fronts {a b : Row} {n : Nat} (hne : a ≠ b) (hag : ∀ j, n ≤ j → a j = b j) :
    ∀ i, ∃ k, k < n + 2*i ∧ Front (run a i) (run b i) k := by
  intro i
  induction i with
  | zero => exact front_exists hne n hag
  | succ i ih =>
    obtain ⟨k, hk, hf⟩ := ih
    have hne' : child (run a i) ≠ child (run b i) := by
      exact fun he => hf.2 (congrFun (child_injective he) k)
    exact front_exists hne' _ (fun j hj => child_agree hf.1 j (by omega))

/-- For any pair of distinct rows agreeing from depth n westward,
the absolute signed damage is strictly less than 16 times the sum
of the next 96 absolute changes of marks discounted by powers of 3.
Both sides are multiplied by 3^96. -/
theorem discount96 {a b : Row} {n : Nat} (hne : a ≠ b) (hag : ∀ j, n ≤ j → a j = b j) :
    3^96 * (diff a b n).natAbs < 48 * cost (change a b n) 96 := by
  let k (i : Nat) := Classical.choose (fronts hne hag i)
  have hf (i : Nat) : k i < n + 2*i ∧ Front (run a i) (run b i) (k i) :=
    Classical.choose_spec (fronts hne hag i)
  let x (i : Nat) := window (run a i) (k i)
  let y (i : Nat) := window (run b i) (k i)
  let p (i : Nat) := pot (x i) (y i)
  let e (i : Nat) := east (x i) (y i)
  let d (i : Nat) := diff (run a i) (run b i) (n + 2*i)
  have ht (i : Nat) : d (i+1) = diff (child (run a i)) (child (run b i)) (n + 2*i + 2) := by
    unfold d
    rw [show n + 2*(i+1) = n + 2*i + 2 by omega]
    rfl
  have hq (i : Nat) (h : 4 * (change a b n i).natAbs < 2^(k i)) : Quiet (x i) (y i) :=
    quiet_of_small (by have := (hf i).1; omega : k i < n + 2*i + 2) h
  apply window_bound k p e d (change a b n)
  · intro i
    rw [ht]
    exact difference_tick (hf i).1 (hf i).2
  · exact fun i => one_row_bound (hf i).1 (hf i).2
  · intro i
    rw [ht]
    exact two_row_bound (hf i).1 (hf i).2
  · exact fun i => pot_le (x i) (y i)
  · intro i hsize hs h1 h2
    rw [ht] at hsize hs
    exact motion (hf i).1 (by have := (hf (i+1)).1; omega) (hf i).2 (hf (i+1)).2
      hsize hs (hq i h1) (hq (i+1) h2)

/-! ## Convergence without real arithmetic

For nonnegative sequences the properties that f(i)/3^i tends to zero and
that the sum of f(i)/3^i is finite are both preserved by addition, domination
and shifting forward. This lets the same finite estimates prove both
criteria. The definitions use natural-number tests for the positive
tolerances 1/m and natural upper bounds for nonnegative partial sums.
-/

def Vanishes (f : Nat → Nat) : Prop :=
  ∀ m : Nat, ∃ n, ∀ i, n ≤ i → m * f i < 3^i

def mass (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 3 * mass f i + f i

/-- The nonnegative partial sums are 3 times mass(i) / 3^i. -/
def Summable (f : Nat → Nat) : Prop :=
  ∃ c : Nat, ∀ i, mass f i ≤ 3^i * c

private structure Stable (P : (Nat → Nat) → Prop) : Prop where
  zero : P (fun _ => 0)
  add : ∀ {f g}, P f → P g → P (fun i => f i + g i)
  lower : ∀ {f g}, P f → (∀ i, g i ≤ f i) → P g
  shift : ∀ {f}, P f → P (fun i => f (i+1))

private theorem Stable.scale {P} (h : Stable P) {f} (hf : P f) (m : Nat) :
    P (fun i => m * f i) := by
  induction m with
  | zero => simpa using h.zero
  | succ m ih => simpa [Nat.succ_mul] using h.add ih hf

private theorem vanishes_stable : Stable Vanishes := by
  constructor
  · intro m
    exact ⟨0, fun i _ => by simp [Nat.pow_pos]⟩
  · intro f g hf hg m
    obtain ⟨n, hn⟩ := hf (2*m)
    obtain ⟨k, hk⟩ := hg (2*m)
    refine ⟨max n k, fun i hi => ?_⟩
    specialize hn i (by omega)
    specialize hk i (by omega)
    rw [Nat.mul_assoc] at hn hk
    rw [Nat.mul_add]
    omega
  · intro f g hf h m
    obtain ⟨n, hn⟩ := hf m
    exact ⟨n, fun i hi => Nat.lt_of_le_of_lt (Nat.mul_le_mul_left m (h i)) (hn i hi)⟩
  · intro f hf m
    obtain ⟨n, hn⟩ := hf (3*m)
    refine ⟨n, fun i hi => ?_⟩
    specialize hn (i+1) (by omega)
    rw [Nat.mul_assoc, Nat.pow_succ] at hn
    change m * f (i+1) < 3^i
    omega

private theorem summable_stable : Stable Summable := by
  constructor
  · refine ⟨0, fun i => ?_⟩
    induction i with
    | zero => simp [mass]
    | succ i ih => simp [mass] at ih ⊢; omega
  · intro f g hf hg
    obtain ⟨n, hn⟩ := hf
    obtain ⟨k, hk⟩ := hg
    refine ⟨n+k, fun i => ?_⟩
    have he : mass (fun t => f t + g t) i = mass f i + mass g i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [mass, mass, mass, ih]; omega
    rw [he, Nat.mul_add]
    exact Nat.add_le_add (hn i) (hk i)
  · intro f g hf h
    obtain ⟨n, hn⟩ := hf
    refine ⟨n, fun i => Nat.le_trans ?_ (hn i)⟩
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => rw [mass, mass]; exact Nat.add_le_add (Nat.mul_le_mul_left 3 ih) (h i)
  · intro f hf
    obtain ⟨n, hn⟩ := hf
    refine ⟨3*n, fun i => ?_⟩
    have he : mass (fun j => f (j+1)) i ≤ mass f (i+1) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        change 3 * mass (fun j => f (j+1)) i + f (i+1) ≤ 3 * mass f (i+1) + f (i+1)
        exact Nat.add_le_add (Nat.mul_le_mul_left 3 ih) (Nat.le_refl _)
    specialize hn (i+1)
    rw [Nat.pow_succ, Nat.mul_assoc] at hn
    exact Nat.le_trans he hn

private theorem Stable.windows {P} (h : Stable P) (b : Nat → Int)
    (hb : P (fun i => (b i).natAbs)) (m : Nat) :
    P (fun i => cost (fun j => b (i+j)) m) := by
  have aux (r : Nat) : P (fun i => (b (i+r)).natAbs) := by
    induction r with
    | zero => exact hb
    | succ r ih =>
      simpa only [Nat.add_right_comm _ 1 r, Nat.add_assoc] using h.shift ih
  induction m with
  | zero => exact h.zero
  | succ m ih => exact h.add (h.scale ih 3) (aux m)

def damage (a b : Row) (n i : Nat) : Int :=
  diff (run a i) (run b i) (n + 2*i)

/-- Front depths read in frames of widths n, n+2, ... -/
def Tracks (a b : Row) (n : Nat) (k : Nat → Nat) : Prop :=
  ∀ i, k i < n + 2*i ∧ Front (run a i) (run b i) (k i)

theorem tracks_exist {a b : Row} {n : Nat} (hne : a ≠ b) (hag : ∀ j, n ≤ j → a j = b j) :
    ∃ k, Tracks a b n k :=
  ⟨fun i => Classical.choose (fronts hne hag i), fun i => Classical.choose_spec (fronts hne hag i)⟩

private theorem run_add (a : Row) (i j : Nat) : run (run a i) j = run a (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run, ih]; rfl

private theorem Tracks.restart {a b n k} (h : Tracks a b n k) (i : Nat) :
    (damage a b n i).natAbs ≤ 48 * cost (fun j => change a b n (i+j)) 96 := by
  obtain ⟨hk,hf⟩ := h i
  have he : change (run a i) (run b i) (n + 2*i) = fun j => change a b n (i+j) := by
    funext j
    simp [change, run_add, Nat.mul_add, Nat.add_assoc]
  have hne : run a i ≠ run b i := fun eq => hf.2 (congrFun eq _)
  have ht := discount96 (n := n + 2*i) hne (fun j hj => hf.1 j (by omega))
  rw [he] at ht
  unfold damage
  omega

theorem Tracks.tick {a b n k} (h : Tracks a b n k) (i : Nat) :
    damage a b n (i+1) = 3 * damage a b n i - 2 * change a b n i := by
  unfold damage
  rw [show n + 2*(i+1) = n + 2*i + 2 by omega]
  exact difference_tick (h i).1 (h i).2

private theorem Tracks.estimates {a b n k} (h : Tracks a b n k) {P} (hs : Stable P) :
    (P (fun i => (change a b n i).natAbs) ↔ P (fun i => (damage a b n i).natAbs)) ∧
    (P (fun i => (damage a b n i).natAbs) ↔ P (fun i => 2^(k i))) := by
  constructor
  · constructor
    · intro hc
      exact hs.lower (hs.scale (hs.windows (change a b n) hc 96) 48) h.restart
    · intro hd
      apply hs.lower (hs.add (hs.scale hd 3) (hs.shift hd))
      intro i
      change (change a b n i).natAbs ≤ 3 * (damage a b n i).natAbs + (damage a b n (i+1)).natAbs
      have := h.tick i
      omega
  · constructor
    · intro hd
      apply hs.lower (hs.scale (hs.add hd (hs.shift hd)) 2)
      intro i
      change 2^(k i) ≤ 2 * ((damage a b n i).natAbs + (damage a b n (i+1)).natAbs)
      have ht : 2^(k i) < 2 * max (damage a b n i).natAbs (damage a b n (i+1)).natAbs := by
        unfold damage
        rw [show n + 2*(i+1) = n + 2*i + 2 by omega]
        exact two_row_bound (h i).1 (h i).2
      omega
    · intro hk
      apply hs.lower (hs.scale hk 2)
      intro i
      have ht : (damage a b n i).natAbs < 2^(k i+1) := one_row_bound (h i).1 (h i).2
      rw [Nat.pow_succ] at ht
      exact Nat.le_of_lt (by rwa [Nat.mul_comm])

/-- Absolute convergence of discounted mark changes is equivalent to
summability of the equally discounted front scale. -/
theorem absolute_iff {a b n k} (h : Tracks a b n k) :
    Summable (fun i => (change a b n i).natAbs) ↔ Summable (fun i => 2^(k i)) :=
  (h.estimates summable_stable).1.trans (h.estimates summable_stable).2

/-! ## The signed series -/

/-- For i terms, 3 times this total divided by 3^i is the signed partial sum. -/
def total (b : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => 3 * total b i + b i

/-- Cauchy criterion for the series. The sum on the interval [i,i+r)
is exactly 3 times the signed total for that interval divided by 3^(i+r). -/
def Converges (b : Nat → Int) : Prop :=
  ∀ m : Nat, ∃ n, ∀ i, n ≤ i → ∀ r,
    3 * m * (total (fun j => b (i+j)) r).natAbs < 3^(i+r)

private theorem terms_vanish {b} (hc : Converges b) : Vanishes (fun i => (b i).natAbs) := by
  intro m
  obtain ⟨n, hn⟩ := hc m
  refine ⟨n, fun i hi => ?_⟩
  specialize hn i hi 1
  simp only [total, Int.mul_zero, Int.zero_add, Nat.add_zero, Nat.mul_assoc, Nat.pow_succ] at hn
  change m * (b i).natAbs < 3^i
  omega

private theorem balance {a b n k} (h : Tracks a b n k) (i r : Nat) :
    2 * total (fun j => change a b n (i+j)) r =
      3^r * damage a b n i - damage a b n (i+r) := by
  induction r with
  | zero => simp [total]
  | succ r ih =>
    rw [total, ← Nat.add_assoc, h.tick (i+r), Int.pow_succ, Int.mul_assoc, Int.mul_left_comm]
    omega

private theorem cauchy_of_vanishing {a b n k} (h : Tracks a b n k)
    (hd : Vanishes (fun i => (damage a b n i).natAbs)) :
    Converges (change a b n) := by
  intro m
  obtain ⟨N, hN⟩ := hd (3*m)
  refine ⟨N, fun i hi r => ?_⟩
  have hr := hN (i+r) (by omega)
  have hi' := Nat.mul_lt_mul_of_pos_left (hN i hi) (by exact Nat.pow_pos (by decide : 0 < 3) : 0 < 3^r)
  rw [Nat.mul_comm (3^r) (3^i), ← Nat.pow_add, Nat.mul_left_comm (3^r)] at hi'
  have ht := balance h i r
  have ha : 2 * (total (fun j => change a b n (i+j)) r).natAbs ≤
      3^r * (damage a b n i).natAbs + (damage a b n (i+r)).natAbs := by
    have hh : ((3 : Int)^r * damage a b n i).natAbs = 3^r * (damage a b n i).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_pow]
      rfl
    omega
  have hb := Nat.mul_le_mul_left (3*m) ha
  rw [Nat.mul_add, Nat.mul_left_comm (3*m) 2] at hb
  change 3 * m * (damage a b n (i+r)).natAbs < 3^(i+r) at hr
  change 3 * m * (3^r * (damage a b n i).natAbs) < 3^(i+r) at hi'
  omega

/-- Convergence, vanishing terms and vanishing discounted front scale
are equivalent. No asymptotic speed assumption is required. -/
theorem convergence_iff {a b n k} (h : Tracks a b n k) :
    (Converges (change a b n) ↔ Vanishes (fun i => (change a b n i).natAbs)) ∧
    (Vanishes (fun i => (change a b n i).natAbs) ↔ Vanishes (fun i => 2^(k i))) := by
  obtain ⟨h1,h2⟩ := h.estimates vanishes_stable
  exact ⟨⟨terms_vanish, fun hv => cauchy_of_vanishing h (h1.mp hv)⟩, h1.trans h2⟩

/-- If the series converges then 2/3 of its sum equals the initial damage.
The error after i terms is given with the denominator 3^i cleared. -/
theorem sum_recovers {a b n k} (h : Tracks a b n k) (hc : Converges (change a b n)) :
    Vanishes (fun i => (3^i * diff a b n - 2 * total (change a b n) i).natAbs) := by
  have hd := (h.estimates vanishes_stable).1.mp (terms_vanish hc)
  apply vanishes_stable.lower hd
  intro i
  have ht := balance h 0 i
  simp only [Nat.zero_add] at ht
  change 2 * total (change a b n) i =
    3^i * diff a b n - damage a b n i at ht
  rw [ht]
  omega

end DamagePyramid.Discount

/-!
# A single flip hidden from five complete 101 masks

The pair, found by a search, consists of one black bit at depth five and
the same row with depth zero flipped. The kernel checks every mask bit
inside the two light cones. Beyond them the rows stay white.
-/

namespace DamagePyramid.Five
open Discount

def a : Row := Nat.testBit 32
def b : Row := Nat.testBit 33

/-- Exactly one bit was flipped, at the eastern end of the frame. -/
theorem single_flip : a 0 = false ∧ b 0 = true ∧ ∀ j, a (j+1) = b (j+1) := by
  refine ⟨by decide, by decide, fun j => ?_⟩
  rw [a, b, Nat.testBit_succ, Nat.testBit_succ]

private theorem padded {x : Nat} (hx : x < 2^6) (t : Nat) :
    ∀ j, 6 + 2*t ≤ j → run x.testBit t j = false := by
  induction t with
  | zero =>
    intro j hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ j)))
  | succ t ih =>
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    rw [run, child_two, ih (k+2) (by omega), ih (k+1) (by omega), ih k (by omega)]
    rfl

/-- The masks agree at all depths on ticks 0 through 4. -/
theorem same_masks (t : Nat) (ht : t < 5) : mark (run a t) = mark (run b t) := by
  have cert : ∀ i : Fin 5, ∀ j : Fin 14, mark (run a i) j = mark (run b i) j := by decide
  funext j
  by_cases hj : j < 14
  · exact cert ⟨t, ht⟩ ⟨j, hj⟩
  · have ha : run a t j = false := padded (by decide : 32 < 2^6) t j (by omega)
    have hb : run b t j = false := padded (by decide : 33 < 2^6) t j (by omega)
    simp [mark, hole, ha, hb]

/-- Tick 5 first separates the two masks at depth four. -/
theorem difference_at_four :
    (∀ j : Fin 4, mark (run a 5) j = mark (run b 5) j) ∧
    mark (run a 5) 4 = false ∧ mark (run b 5) 4 = true := by decide

theorem sixth_differs : mark (run a 5) ≠ mark (run b 5) := by
  obtain ⟨_, ha, hb⟩ := difference_at_four
  exact fun h => Bool.false_ne_true (ha.symm.trans ((congrFun h 4).trans hb))

/-- The corresponding signed damage triples exactly five times. -/
theorem exact_damage (t : Nat) (ht : t ≤ 5) : damage a b 6 t = 3^t := by
  have cert : ∀ i : Fin 6, damage a b 6 i = 3^i.val := by decide
  exact cert ⟨t, by omega⟩

theorem sixth_not_triple : damage a b 6 6 ≠ 3 * damage a b 6 5 := by decide

end DamagePyramid.Five

/-!
# Eight complete 101 masks do not determine a Rule 30 row

These witnesses, found by a search, are ordinary natural numbers used as bit
vectors. Depth zero is the least significant bit. The conversion lemmas apply
at every natural depth, including the white padding. No finite crop or
machine-word overflow enters the comparison.
-/

namespace DamagePyramid.Eight
open Discount

def a : Row := Nat.testBit 1481606295
def b : Row := Nat.testBit 1481188503

private def update (x : Nat) := x ^^^ ((x <<< 1) ||| (x <<< 2))

-- The middle bit removes exactly the 111 sites from the 1?1 sites.
private def holes (x : Nat) :=
  let h := x &&& (x <<< 2)
  h ^^^ (h &&& (x <<< 1))

private def iterate (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => update (iterate x t)

private theorem shift_one (x j : Nat) :
    (x <<< 1).testBit j = prev x.testBit j := by
  rw [Nat.testBit_shiftLeft]
  cases j <;> simp [prev]

private theorem shift_two (x j : Nat) :
    (x <<< 2).testBit j = prev (prev x.testBit) j := by
  rw [Nat.testBit_shiftLeft]
  rcases j with _ | _ | j <;> simp [prev]

private theorem update_eq (x : Nat) : (update x).testBit = child x.testBit := by
  funext j
  rw [update, Nat.testBit_xor, Nat.testBit_or, shift_one, shift_two]
  rfl

private theorem holes_eq (x : Nat) : (holes x).testBit = mark x.testBit := by
  funext j
  simp only [holes, Nat.testBit_xor, Nat.testBit_and, shift_one, shift_two]
  exact (show ∀ p q r : Bool, ((p && r) ^^ (p && r && q)) = hole p q r by decide)
    (x.testBit j) (prev x.testBit j) (prev (prev x.testBit) j)

private theorem iterate_eq (x t : Nat) : (iterate x t).testBit = run x.testBit t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate, update_eq, ih]; rfl

private theorem mask_eq (x t : Nat) :
    (holes (iterate x t)).testBit = mark (run x.testBit t) := by
  rw [holes_eq, iterate_eq]

/-- The first different bit is at depth 13. -/
theorem first_difference : (∀ j : Fin 13, a j = b j) ∧ a 13 ≠ b 13 := by decide

theorem distinct : a ≠ b := fun h => first_difference.2 (congrFun h 13)

/-- At ticks 0 through 7 the masks agree at **all** depths. -/
theorem same_masks (t : Nat) (ht : t < 8) : mark (run a t) = mark (run b t) := by
  have certificate : ∀ i : Fin 8,
      holes (iterate 1481606295 i) = holes (iterate 1481188503 i) := by decide
  unfold a b
  rw [← mask_eq, ← mask_eq, certificate ⟨t, ht⟩]

/-- The ninth mask separates this pair. -/
theorem ninth_differs : mark (run a 8) ≠ mark (run b 8) := by
  unfold a b
  rw [← mask_eq, ← mask_eq]
  intro h
  have ht : holes (iterate 1481606295 8) = holes (iterate 1481188503 8) :=
    Nat.eq_of_testBit_eq (fun j => congrFun h j)
  exact (by decide : holes (iterate 1481606295 8) ≠ holes (iterate 1481188503 8)) ht

theorem initial_damage : damage a b 31 0 = -106496 := by
  decide

private theorem padded {x : Nat} (hx : x < 2^31) (t : Nat) :
    ∀ j, 31 + 2*t ≤ j → run x.testBit t j = false := by
  induction t with
  | zero =>
    intro j hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 31 ≤ j)))
  | succ t ih =>
    intro j hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
    rw [run, child_two, ih (k+2) (by omega), ih (k+1) (by omega), ih k (by omega)]
    rfl

private theorem extend (x : Row) (n : Nat) (h : x n = false) (g : x (n+1) = false) :
    read x (n+2) = read x n := by
  simp [read, h, g, bit]

private theorem damage_law (t : Nat) :
    damage a b 31 (t+1) = 3 * damage a b 31 t - 2 * change a b 31 t := by
  let n := 31 + 2*t
  have ha : ∀ j, n ≤ j → run a t j = false := padded (by decide : 1481606295 < 2^31) t
  have hb : ∀ j, n ≤ j → run b t j = false := padded (by decide : 1481188503 < 2^31) t
  have hd := damage_tick (run a t) (run b t) n
    (ha n (by omega)) (ha (n+1) (by omega)) (hb n (by omega)) (hb (n+1) (by omega))
  rw [extend (run a t) n (ha n (by omega)) (ha (n+1) (by omega)),
      extend (run b t) n (hb n (by omega)) (hb (n+1) (by omega))] at hd
  unfold damage
  rw [show 31 + 2*(t+1) = n+2 by unfold n; omega]
  exact hd

/-- Each of the first eight transitions triples the whole signed damage. -/
theorem eight_triplings (t : Nat) (ht : t < 8) :
    damage a b 31 (t+1) = 3 * damage a b 31 t := by
  rw [damage_law]
  simp [change, diff, same_masks t ht]

/-- Negative sign throughout and exact growth by a factor 3^t. -/
theorem exact_damage (t : Nat) (ht : t ≤ 8) :
    damage a b 31 t = 3^t * (-106496) := by
  induction t with
  | zero => simpa using initial_damage
  | succ t ih =>
    rw [eight_triplings t (by omega), ih (by omega), Int.pow_succ]
    grind

theorem eighth_damage : damage a b 31 8 = -698720256 := by
  rw [exact_damage 8 (by decide)]
  decide

/-- The ninth transition needs a nonzero 101 correction. -/
theorem ninth_not_triple : damage a b 31 9 ≠ 3 * damage a b 31 8 := by
  have hw : ∃ j, mark (run a 8) j ≠ mark (run b 8) j := by
    apply Classical.byContradiction
    intro h
    exact ninth_differs (funext fun j => Classical.byContradiction fun he => h ⟨j, he⟩)
  obtain ⟨j,hj⟩ := hw
  have hlt : j < 31 + 2*8 + 2 := by
    apply Nat.lt_of_not_ge
    intro h
    have ha : run a 8 j = false := padded (by decide : 1481606295 < 2^31) 8 j (by omega)
    have hb : run b 8 j = false := padded (by decide : 1481188503 < 2^31) 8 j (by omega)
    exact hj (by simp [mark, hole, ha, hb])
  have ht : 2^j < 2 * (change a b 31 8).natAbs := mark_bound _ _ j hj _ hlt
  rw [damage_law 8]
  have hp : 0 < (2 : Nat)^j := Nat.pow_pos (by decide)
  omega

end DamagePyramid.Eight

namespace Nine
open DamagePyramid DamagePyramid.Discount Ruliology.CellularAutomata Rule30Jen
set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

def memory (a : Row) (j : Nat) : Pair :=
  (pack (fun t => prev (prev (run a t)) j) 9, pack (fun t => prev (run a t) j) 9)
def seen (a : Row) (j : Nat) := pack (fun t => mark (run a t) j) 9

theorem update (a : Row) (j : Nat) :
    go (memory a j) (a j) = (memory a (j+1),seen a j) := by
  have h := correct 9 (fun t => prev (prev (run a t)) j) (fun t => prev (run a t) j)
    (fun t => run a t j) (fun _ => rfl)
  unfold go memory
  dsimp only
  rw [show a j = run a 0 j by rfl,h]
  rfl

set_option maxHeartbeats 300000

theorem empty (a : Row) : memory a 0 = (0,0) := by
  have e : pack (fun _ => false) 9 = 0 := by decide +kernel
  change (pack (fun _ => false) 9,pack (fun _ => false) 9) = _
  rw [e]

theorem reachable (a : Row) (j : Nat) :
    ∃ i, i < 1466 ∧ memory a j = state i := by
  induction j with
  | zero => exact ⟨0,by decide,(empty a).trans start.symm⟩
  | succ j ih =>
    obtain ⟨i,hi,e⟩ := ih
    have v : valid i (a j) = true := by
      cases a j
      · exact (verified i hi).1.1
      · exact (verified i hi).1.2
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
    refine ⟨_,v.1,?_⟩
    rw [← v.2,← e,update]

theorem branch {a b : Row} {j : Nat} {f : Pair → Pair → Bool}
    (h : checkBranch f (memory a j) (memory b j) (a j) (b j) = true)
    (e : seen a j = seen b j) : f (memory a (j+1)) (memory b (j+1)) = true := by
  simpa only [checkBranch,update,e,bne_self_eq_false,Bool.false_or] using h

theorem incompatible (n : Nat) (a b : Row) (j : Nat)
    (h : apart n (memory a j) (memory b j) = true)
    (e : ∀ i, j ≤ i → i < j+n → seen a i = seen b i) : False := by
  induction n generalizing j with
  | zero => contradiction
  | succ n ih =>
    simp only [apart,Bool.and_eq_true] at h
    have q : checkBranch (apart n) (memory a j) (memory b j) (a j) (b j) = true := by
      cases a j <;> cases b j
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2
      · exact h.2
    exact ih (j+1) (branch q (e j (by omega) (by omega))) (fun i l r => e i (by omega) (by omega))

private theorem reject (a b : Row) (j : Nat) (eq : memory a j = memory b j)
    (x : a j = false) (y : b j = true) (e : ∀ i, i < j+8 → seen a i = seen b i) : False := by
  obtain ⟨i,hi,q⟩ := reachable b j
  have h : checkBranch (apart 7) (memory a j) (memory b j) (a j) (b j) = true := by
    rw [eq,q,x,y]
    exact (verified i hi).2
  exact incompatible 7 a b (j+1) (branch h (e j (by omega))) (fun i _ l => e i (by omega))

theorem decode (a b : Row) (j : Nat) (e : ∀ i, i < j+8 → seen a i = seen b i) :
    memory a j = memory b j ∧ a j = b j := by
  induction j with
  | zero =>
    have eq : memory a 0 = memory b 0 := (empty a).trans (empty b).symm
    refine ⟨eq,?_⟩
    cases x : a 0 <;> cases y : b 0
    · rfl
    · exact False.elim (reject a b 0 eq x y e)
    · exact False.elim (reject b a 0 eq.symm y x (fun i h => (e i h).symm))
    · rfl
  | succ j ih =>
    obtain ⟨p,q⟩ := ih (fun i l => e i (by omega))
    have eq : memory a (j+1) = memory b (j+1) := by
      have z := congrArg Prod.fst (update a j)
      rw [p,q,update] at z
      exact z.symm
    refine ⟨eq,?_⟩
    cases x : a (j+1) <;> cases y : b (j+1)
    · rfl
    · exact False.elim (reject a b _ eq x y e)
    · exact False.elim (reject b a _ eq.symm y x (fun i h => (e i h).symm))
    · rfl

private theorem packed {f g : Nat → Bool} (n : Nat) (h : ∀ i, i < n → f i = g i) :
    pack f n = pack g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pack,pack,h 0 (by omega),ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i l => h (i+1) (by omega))]

/-- Read the initial j-th cell using the first j+8 depths at nine ticks. -/
theorem prefix_nine (a b : Row) (j : Nat)
    (h : ∀ t, t < 9 → ∀ i, i < j+8 → mark (run a t) i = mark (run b t) i) : a j = b j :=
  (decode a b j (fun i hi => packed 9 (fun t ht => h t ht i hi))).2

/-- No restriction at all on the western extension. -/
theorem nine (a b : Row) (h : ∀ t, t < 9 → mark (run a t) = mark (run b t)) : a = b := by
  funext j
  exact prefix_nine a b j (fun t ht i _ => congrFun (h t ht) i)

/-- No nonzero finite discrepancy can triple through nine consecutive steps. -/
theorem no_nine {a b : Row} {n : Nat} (ne : a ≠ b) (ag : ∀ j, n ≤ j → a j = b j) :
    ∃ t, t < 9 ∧ damage a b n (t+1) ≠ 3 * damage a b n t := by
  obtain ⟨k,h⟩ := tracks_exist ne ag
  apply Classical.byContradiction
  intro none
  apply ne
  apply nine
  intro t ht
  funext j
  have f := (h t).2
  by_cases hi : j < n+2*t+2
  · apply Classical.byContradiction
    intro he
    have m : 2^j < 2 * (change a b n t).natAbs := mark_bound _ _ _ he _ hi
    have eq : damage a b n (t+1) = 3 * damage a b n t :=
      Classical.byContradiction fun no => none ⟨t,ht,no⟩
    have := h.tick t
    have hp : 0 < (2 : Nat)^j := Nat.pow_pos (by decide)
    omega
  · obtain ⟨i,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
    have := (h t).1
    simp only [mark,prev,f.1 i (by omega),f.1 (i+1) (by omega),f.1 (i+2) (by omega)]

end Nine

namespace Six
open Nine DamagePyramid DamagePyramid.Discount

set_option maxRecDepth 12000
set_option maxHeartbeats 16000000

private theorem crop (n m : Nat) (f g : Nat → Bool) (h : ∀ i, i < n → f i = g i) :
    pack f (n+m) % 2^n = pack g (n+m) % 2^n := by
  induction n generalizing f g with
  | zero => simp; omega
  | succ n ih =>
    have q := ih (fun t => f (t+1)) (fun t => g (t+1)) (fun i l => h _ (by omega))
    rw [Nat.succ_add,pack,pack,h 0 (by omega),Nat.pow_succ',Nat.add_mod,Nat.add_mod (g 0).toNat,
      Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,q]

private theorem branch {a b : Row} {j : Nat} {f : Pair → Pair → Bool}
    (h : tryBits f (memory a j) (memory b j) (a j) (b j) = true)
    (e : seen a j % 64 = seen b j % 64) : f (memory a (j+1)) (memory b (j+1)) = true := by
  simpa only [tryBits,update,e,bne_self_eq_false,Bool.false_or] using h

private theorem blocked (n : Nat) (a b : Row) (j : Nat)
    (h : forced n (memory a j) (memory b j) = true)
    (same : ∀ i, j ≤ i → a i = b i)
    (e : ∀ i, seen a i % 64 = seen b i % 64) : False := by
  induction n generalizing j with
  | zero => contradiction
  | succ n ih =>
    simp only [forced,Bool.and_eq_true] at h
    have q : tryBits (forced n) (memory a j) (memory b j) (a j) (b j) = true := by
      rw [same j (by omega)]
      cases b j
      · exact h.1
      · exact h.2
    exact ih (j+1) (branch q (e j)) (fun i l => same i (by omega))

private theorem reject (a b : Row) (j : Nat)
    (same : ∀ i, i ≠ j → a i = b i) (x : a j = false) (y : b j = true)
    (e : ∀ t, t < 6 → mark (run a t) = mark (run b t)) : False := by
  have eq : ∀ k, k ≤ j → memory a k = memory b k := by
    intro k
    induction k with
    | zero => intro; rw [empty,empty]
    | succ k ih =>
      intro l
      have z := congrArg Prod.fst (update a k)
      rw [ih (by omega),same k (by omega),update] at z
      exact z.symm
  obtain ⟨i,hi,q⟩ := reachable b j
  have p : tryBits (forced 12) (memory a j) (memory b j) (a j) (b j) = true := by
    rw [eq j (by omega),q,x,y]
    exact List.all_eq_true.mp certificate i (List.mem_range.mpr hi)
  have low (k : Nat) : seen a k % 64 = seen b k % 64 :=
    crop 6 3 (fun t => mark (run a t) k) (fun t => mark (run b t) k)
      (fun t ht => congrFun (e t ht) k)
  exact blocked 12 a b (j+1) (branch p (low j)) (fun i l => same i (by omega)) low

theorem six {a b : Row} {j : Nat} (same : ∀ i, i ≠ j → a i = b i) (ne : a j ≠ b j) :
    ∃ t, t < 6 ∧ mark (run a t) ≠ mark (run b t) := by
  apply Classical.byContradiction
  intro h
  have e (t : Nat) (ht : t < 6) : mark (run a t) = mark (run b t) :=
    Classical.byContradiction fun no => h ⟨t,ht,no⟩
  cases x : a j <;> cases y : b j
  · exact ne (x.trans y.symm)
  · exact reject a b j same x y e
  · exact reject b a j (fun i l => (same i l).symm) y x (fun t ht => (e t ht).symm)
  · exact ne (x.trans y.symm)

/-- A single flip forces a correction to tripling on one of the first six steps. -/
theorem no_six {a b : Row} {j n : Nat} (same : ∀ i, i ≠ j → a i = b i)
    (ne : a j ≠ b j) (hj : j < n) :
    ∃ t, t < 6 ∧ damage a b n (t+1) ≠ 3 * damage a b n t := by
  obtain ⟨k,h⟩ := tracks_exist (a:=a) (b:=b) (n:=n) (fun eq => ne (congrFun eq j))
    (fun i hi => same i (by omega))
  obtain ⟨t,ht,d⟩ := six same ne
  refine ⟨t,ht,fun eq => d ?_⟩
  funext i
  have f := (h t).2
  by_cases hi : i < n+2*t+2
  · apply Classical.byContradiction
    intro he
    have m : 2^i < 2 * (change a b n t).natAbs := mark_bound _ _ _ he _ hi
    have := h.tick t
    have hp : 0 < (2 : Nat)^i := Nat.pow_pos (by decide)
    omega
  · obtain ⟨l,rfl⟩ : ∃ l, i=l+2 := ⟨i-2,by omega⟩
    have := (h t).1
    simp only [mark,prev,f.1 l (by omega),f.1 (l+1) (by omega),f.1 (l+2) (by omega)]

end Six

/-! ## Headlines

A `Row` is read from its right edge, the cell at depth `j` as bit `j`, padded white to the east.
`run a t` is the row after `t` ticks in a frame whose right edge moves one site east per tick.
`mark a j` holds when depths `j`, `j-1` and `j-2` read black, white, black: the row's 101 map.
`damage a b n t` is the base −2 difference of the two rows at tick `t`, read to depth `n + 2*t`,
which covers every difference once the rows agree from depth `n` westward. -/

section Headlines
open DamagePyramid DamagePyramid.Discount

/-- Six whole 101 maps, at ticks 0 to 5, expose any single changed cell, whatever lies west. -/
theorem six_maps_expose_a_flip {a b : Row} {j : Nat} (same : ∀ i, i ≠ j → a i = b i)
    (ne : a j ≠ b j) : ∃ t, t < 6 ∧ mark (run a t) ≠ mark (run b t) :=
  Six.six same ne

/-- Five maps can miss one: the row `100000` and the same row with its depth-zero cell black. -/
theorem five_maps_can_miss_a_flip :
    (∀ i, i ≠ 0 → Nat.testBit 32 i = Nat.testBit 33 i) ∧ Nat.testBit 32 0 ≠ Nat.testBit 33 0 ∧
    ∀ t, t < 5 → mark (run (Nat.testBit 32) t) = mark (run (Nat.testBit 33) t) := by
  refine ⟨fun i hi => ?_, by decide, Five.same_masks⟩
  cases i with
  | zero => exact absurd rfl hi
  | succ i => exact Five.single_flip.2.2 i

/-- Nine whole maps, at ticks 0 to 8, determine a row, whatever lies west. -/
theorem nine_maps_determine_a_row (a b : Row)
    (h : ∀ t, t < 9 → mark (run a t) = mark (run b t)) : a = b :=
  Nine.nine a b h

/-- The cell at depth `j` is fixed by depths `0` to `j + 7` of the same nine maps. -/
theorem nine_maps_read_each_depth (a b : Row) (j : Nat)
    (h : ∀ t, t < 9 → ∀ i, i < j + 8 → mark (run a t) i = mark (run b t) i) : a j = b j :=
  Nine.prefix_nine a b j h

/-- Eight maps can miss a difference: two finite rows that first differ at depth 13. -/
theorem eight_maps_can_miss_a_difference :
    Nat.testBit 1481606295 ≠ Nat.testBit 1481188503 ∧
    ∀ t, t < 8 → mark (run (Nat.testBit 1481606295) t) = mark (run (Nat.testBit 1481188503) t) :=
  ⟨Eight.distinct, Eight.same_masks⟩

/-- A single flip's signed difference fails to triple on one of its first six ticks. -/
theorem one_flip_triples_at_most_five_times {a b : Row} {j n : Nat}
    (same : ∀ i, i ≠ j → a i = b i) (ne : a j ≠ b j) (hj : j < n) :
    ∃ t, t < 6 ∧ damage a b n (t+1) ≠ 3 * damage a b n t :=
  Six.no_six same ne hj

theorem run_shift (a : Row) (s t : Nat) : run (run a s) t = run a (s + t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, ih]; rfl

/-- No nonzero finite difference triples on nine consecutive ticks, from any starting tick. -/
theorem no_nine_triplings_in_a_row {a b : Row} {n : Nat} (ne : a ≠ b)
    (ag : ∀ j, n ≤ j → a j = b j) (s : Nat) :
    ∃ t, s ≤ t ∧ t < s + 9 ∧ damage a b n (t+1) ≠ 3 * damage a b n t := by
  obtain ⟨k, hk⟩ := tracks_exist ne ag
  obtain ⟨hlt, hf⟩ := hk s
  have ne' : run a s ≠ run b s := fun h => hf.2 (congrFun h (k s))
  have ag' : ∀ j, n + 2*s ≤ j → run a s j = run b s j := fun j hj => hf.1 j (by omega)
  obtain ⟨t, ht, hd⟩ := Nine.no_nine ne' ag'
  have e : ∀ i, damage (run a s) (run b s) (n + 2*s) i = damage a b n (s + i) := by
    intro i
    unfold damage
    rw [run_shift, run_shift, show n + 2*s + 2*i = n + 2*(s+i) by omega]
  rw [e, e] at hd
  exact ⟨s + t, by omega, by omega, hd⟩

/-- Both bounds are attained, by the two pairs above. -/
theorem triplings_attained :
    (∀ t, t ≤ 5 → damage (Nat.testBit 32) (Nat.testBit 33) 6 t = 3^t) ∧
    (∀ t, t ≤ 8 → damage (Nat.testBit 1481606295) (Nat.testBit 1481188503) 31 t =
      3^t * (-106496)) :=
  ⟨Five.exact_damage, Eight.exact_damage⟩

end Headlines

end Ruliology.CellularAutomata.Rule30SignedDamage
