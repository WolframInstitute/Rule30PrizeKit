module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Wall deadlines of rules 90 and 150

The kit's zero-boundary left half runs rule 30 beside a white wall (`Rule30ZeroBoundary.zrow`).
Every rule of the form `left xor h (centre, right)` has the same frame, `zr h`, and `zr_or_eq_zrow`
shows that `h = or` is rule 30's. `Q01` asks, for rule 30, whether every finite start turns
depth `1` white at some even tick. For rules 90 (`h b c = c`) and 150 (`h b c = b xor c`) this
module gives the exact answer: the latest possible first white even tick at depth `1` among
starts of width at most `W`.

* `odd90`: for rule 90, if depth `1` is black at every even tick up to `T`, then every cell with
  depth plus tick odd and at most `T + 1` is `fib2` of its depth, Fibonacci modulo `2` (white
  exactly at the multiples of `3`, `fib2_mod`). The parity class is closed under the rule and its
  boundary is the white wall and the black column.
* `deadline90`, `sharp90`: so a start of width at most `W` turns depth `1` white at some even tick
  at most `kstar W - 1`, where `kstar W` is the least odd number above `W` not divisible by `3`;
  and every start of width at most `W` whose odd depths follow `fib2` keeps depth `1` black at
  every even tick `2 s` with `2 s + 2 ≤ kstar W`.
* `two_step150`, `odd150`: for rule 150, two steps act on the odd depths at even ticks by their own
  rule, `x (k, t + 2) = x (k + 2, t) + x (k, t) + x (k - 2, t)`, with `x (1, t + 2) = x (3, t)` at
  the wall. If depth `1` is black at every even tick up to `T`, every odd depth is black at every
  even tick within that triangle.
* `deadline150`, `sharp150`: so a start of width at most `W` turns depth `1` white at some even
  tick at most `2 ⌈W / 2⌉`, and every start of width at most `W` with all odd depths black keeps
  depth `1` black at every even tick below `2 ⌈W / 2⌉`.

These rules are linear and are not rule 30; nothing here decides `Q01`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30WallDeadlines

open Rule30ZeroBoundary

/-- The zero-boundary frame for the rule `new = left xor h (centre, right)`: depth `0` is a white
wall and depth `k + 1` lies to the left of depth `k`. -/
def zr (h : Bool → Bool → Bool) (L : Nat → Bool) : Nat → Nat → Bool
  | 0, k => if k = 0 then false else L k
  | t + 1, k => if k = 0 then false else xor (zr h L t (k + 1)) (h (zr h L t k) (zr h L t (k - 1)))

theorem zr_wall (h : Bool → Bool → Bool) (L : Nat → Bool) : ∀ t, zr h L t 0 = false
  | 0 => rfl
  | _ + 1 => rfl

theorem zr_zero (h : Bool → Bool → Bool) (L : Nat → Bool) (k : Nat) : zr h L 0 (k + 1) = L (k + 1) := rfl

theorem zr_succ (h : Bool → Bool → Bool) (L : Nat → Bool) (t k : Nat) :
    zr h L (t + 1) (k + 1) = xor (zr h L t (k + 2)) (h (zr h L t (k + 1)) (zr h L t k)) := rfl

/-- `h = or` is rule 30's frame, the kit's `zrow`. -/
theorem zr_or_eq_zrow (L : Nat → Bool) : ∀ t k, zr (fun b c => b || c) L t k = zrow L t k := by
  intro t
  induction t with
  | zero => intro k; cases k <;> rfl
  | succ t ih =>
    intro k
    cases k with
    | zero => rfl
    | succ k => rw [zr_succ, zrow_succ, ih, ih, ih]

/-- The light cone: the cell at depth `k` and tick `t` reads the start only at depths up to
`k + t`. -/
theorem zr_cone (h : Bool → Bool → Bool) {L L' : Nat → Bool} :
    ∀ t k, (∀ i, 1 ≤ i → i ≤ k + t → L i = L' i) → zr h L t k = zr h L' t k := by
  intro t
  induction t with
  | zero =>
    intro k hL
    cases k with
    | zero => rfl
    | succ k => rw [zr_zero, zr_zero, hL (k + 1) (by omega) (by omega)]
  | succ t ih =>
    intro k hL
    cases k with
    | zero => rfl
    | succ k =>
      rw [zr_succ, zr_succ, ih (k + 2) (fun i h1 h2 => hL i h1 (by omega)),
        ih (k + 1) (fun i h1 h2 => hL i h1 (by omega)), ih k (fun i h1 h2 => hL i h1 (by omega))]

/-! ### Rule 90 -/

/-- Rule 90: `left xor right`. -/
def h90 (_b c : Bool) : Bool := c

/-- Fibonacci modulo `2`. -/
def fib2 : Nat → Bool
  | 0 => false
  | 1 => true
  | k + 2 => xor (fib2 (k + 1)) (fib2 k)

theorem fib2_three (k : Nat) : fib2 (k + 3) = fib2 k := by
  show xor (xor (fib2 (k + 1)) (fib2 k)) (fib2 (k + 1)) = fib2 k
  generalize fib2 (k + 1) = a
  generalize fib2 k = b
  cases a <;> cases b <;> rfl

/-- Fibonacci modulo `2` is white exactly at the multiples of `3`. -/
theorem fib2_mod (k : Nat) : fib2 k = decide (k % 3 ≠ 0) := by
  have key : ∀ n, fib2 (3 * n) = false ∧ fib2 (3 * n + 1) = true ∧ fib2 (3 * n + 2) = true := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      refine ⟨?_, ?_, ?_⟩
      · rw [show 3 * (n + 1) = 3 * n + 3 by omega, fib2_three]; exact ih.1
      · rw [show 3 * (n + 1) + 1 = 3 * n + 1 + 3 by omega, fib2_three]; exact ih.2.1
      · rw [show 3 * (n + 1) + 2 = 3 * n + 2 + 3 by omega, fib2_three]; exact ih.2.2
  obtain ⟨h0, h1, h2⟩ := key (k / 3)
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with hr | hr | hr
  · rw [show k = 3 * (k / 3) by omega, h0, decide_eq_false (by omega)]
  · rw [show k = 3 * (k / 3) + 1 by omega, h1, decide_eq_true (by omega)]
  · rw [show k = 3 * (k / 3) + 2 by omega, h2, decide_eq_true (by omega)]

theorem zr90_succ (L : Nat → Bool) (t k : Nat) :
    zr h90 L (t + 1) (k + 1) = xor (zr h90 L t (k + 2)) (zr h90 L t k) := rfl

/-- **The odd parity class of rule 90 is Fibonacci.** If depth `1` is black at every even tick up
to `T`, every cell with depth plus tick odd and at most `T + 1` is `fib2` of its depth. -/
theorem odd90 {L : Nat → Bool} {T : Nat} (hblack : ∀ s, 2 * s ≤ T → zr h90 L (2 * s) 1 = true) :
    ∀ k t, (k + t) % 2 = 1 → k + t ≤ T + 1 → zr h90 L t k = fib2 k := by
  have key : ∀ k, (∀ t, (k + t) % 2 = 1 → k + t ≤ T + 1 → zr h90 L t k = fib2 k) ∧
      (∀ t, (k + 1 + t) % 2 = 1 → k + 1 + t ≤ T + 1 → zr h90 L t (k + 1) = fib2 (k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun t _ _ => zr_wall h90 L t, fun t ht hT => ?_⟩
      obtain ⟨s, rfl⟩ : ∃ s, t = 2 * s := ⟨t / 2, by omega⟩
      exact hblack s (by omega)
    | succ k ih =>
      refine ⟨ih.2, fun t ht hT => ?_⟩
      have e : zr h90 L t (k + 2) = xor (zr h90 L (t + 1) (k + 1)) (zr h90 L t k) := by
        rw [zr90_succ]
        generalize zr h90 L t (k + 2) = a
        generalize zr h90 L t k = b
        cases a <;> cases b <;> rfl
      rw [e, ih.2 (t + 1) (by omega) (by omega), ih.1 t (by omega) (by omega)]
      rfl
  exact fun k => (key k).1

/-- The least odd number above `W` that is not a multiple of `3`. -/
def kstar (W : Nat) : Nat :=
  if (W + 1 + W % 2) % 3 = 0 then W + 3 + W % 2 else W + 1 + W % 2

theorem kstar_spec (W : Nat) :
    kstar W % 2 = 1 ∧ W < kstar W ∧ kstar W % 3 ≠ 0 ∧
      ∀ k, k % 2 = 1 → W < k → k < kstar W → k % 3 = 0 := by
  unfold kstar
  by_cases h : (W + 1 + W % 2) % 3 = 0
  · rw [ite_eq_left h]
    refine ⟨by omega, by omega, by omega, fun k hk1 hk2 hk3 => ?_⟩
    have : k = W + 1 + W % 2 := by omega
    rw [this]; exact h
  · rw [ite_eq_right h]
    exact ⟨by omega, by omega, h, fun k hk1 hk2 hk3 => by omega⟩

/-- **Rule 90's wall deadline.** A start of width at most `W` turns depth `1` white at some even
tick at most `kstar W - 1`. -/
theorem deadline90 {L : Nat → Bool} {W : Nat} (hW : ∀ k, W < k → L k = false) :
    ∃ s, 2 * s ≤ kstar W - 1 ∧ zr h90 L (2 * s) 1 = false := by
  obtain ⟨hodd, hgt, hmod, -⟩ := kstar_spec W
  apply Classical.byContradiction
  intro hno
  have hblack : ∀ s, 2 * s ≤ kstar W - 1 → zr h90 L (2 * s) 1 = true := by
    intro s hs
    cases hc : zr h90 L (2 * s) 1 with
    | true => rfl
    | false => exact absurd ⟨s, hs, hc⟩ hno
  have e := odd90 hblack (kstar W) 0 (by omega) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, kstar W = k + 1 := ⟨kstar W - 1, by omega⟩
  rw [hk, zr_zero, ← hk, hW (kstar W) hgt, fib2_mod, decide_eq_true hmod] at e
  exact Bool.noConfusion e

/-- Every row whose odd depths follow `fib2` keeps the odd class of rule 90 equal to `fib2`. -/
theorem fwd90 {M : Nat → Bool} (hM : ∀ k, k % 2 = 1 → M k = fib2 k) :
    ∀ t k, (k + t) % 2 = 1 → zr h90 M t k = fib2 k := by
  intro t
  induction t with
  | zero =>
    intro k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [zr_zero]
    exact hM (k' + 1) (by omega)
  | succ t ih =>
    intro k hk
    cases k with
    | zero => rw [zr_wall]; rfl
    | succ k =>
      rw [zr90_succ, ih (k + 2) (by omega), ih k (by omega)]
      show xor (xor (fib2 (k + 1)) (fib2 k)) (fib2 k) = fib2 (k + 1)
      generalize fib2 (k + 1) = a
      generalize fib2 k = b
      cases a <;> cases b <;> rfl

/-- **Rule 90's deadline is sharp.** Every start of width at most `W` whose odd depths follow
`fib2` keeps depth `1` black at every even tick `2 s` with `2 s + 2 ≤ kstar W`. -/
theorem sharp90 {L : Nat → Bool} {W : Nat} (hodd : ∀ k, k % 2 = 1 → k ≤ W → L k = fib2 k)
    (hW : ∀ k, W < k → L k = false) :
    ∀ s, 2 * s + 2 ≤ kstar W → zr h90 L (2 * s) 1 = true := by
  obtain ⟨hko, hgt, -, hgap⟩ := kstar_spec W
  intro s hs
  let M : Nat → Bool := fun k => if k % 2 = 1 then fib2 k else L k
  have hM : ∀ k, k % 2 = 1 → M k = fib2 k := fun k hk => by
    show (if k % 2 = 1 then fib2 k else L k) = fib2 k
    rw [ite_eq_left hk]
  have agree : ∀ i, 1 ≤ i → i ≤ 1 + 2 * s → L i = M i := by
    intro i hi1 hi2
    show L i = if i % 2 = 1 then fib2 i else L i
    by_cases hi : i % 2 = 1
    · rw [ite_eq_left hi]
      by_cases hiW : i ≤ W
      · exact hodd i hi hiW
      · rw [hW i (by omega), fib2_mod, decide_eq_false (by
          have := hgap i hi (by omega) (by omega); omega)]
    · rw [ite_eq_right hi]
  rw [zr_cone h90 (2 * s) 1 agree, fwd90 hM (2 * s) 1 (by omega)]
  rfl

/-! ### Rule 150 -/

/-- Rule 150: `left xor centre xor right`. -/
def h150 (b c : Bool) : Bool := xor b c

theorem zr150_succ (L : Nat → Bool) (t k : Nat) :
    zr h150 L (t + 1) (k + 1) =
      xor (zr h150 L t (k + 2)) (xor (zr h150 L t (k + 1)) (zr h150 L t k)) := rfl

/-- **Two steps of rule 150 on the odd depths.** At the wall the cell at depth `1` two ticks later is
the cell at depth `3`; away from it, two ticks act by `x (k + 2) + x k + x (k - 2)`. -/
theorem two_step150 (L : Nat → Bool) (t : Nat) :
    zr h150 L (t + 2) 1 = zr h150 L t 3 ∧
      ∀ k, zr h150 L (t + 2) (k + 2) =
        xor (xor (zr h150 L t (k + 4)) (zr h150 L t (k + 2))) (zr h150 L t k) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [zr150_succ, zr150_succ, zr150_succ, zr_wall, zr_wall]
    generalize zr h150 L t 3 = a
    generalize zr h150 L t 2 = b
    generalize zr h150 L t 1 = c
    cases a <;> cases b <;> cases c <;> rfl
  · rw [zr150_succ, zr150_succ, zr150_succ, zr150_succ]
    show xor (xor (zr h150 L t (k + 4)) (xor (zr h150 L t (k + 3)) (zr h150 L t (k + 2))))
      (xor (xor (zr h150 L t (k + 3)) (xor (zr h150 L t (k + 2)) (zr h150 L t (k + 1))))
        (zr h150 L (t + 1) (k + 1))) = _
    rw [zr150_succ]
    generalize zr h150 L t (k + 4) = a
    generalize zr h150 L t (k + 3) = b
    generalize zr h150 L t (k + 2) = c
    generalize zr h150 L t (k + 1) = d
    generalize zr h150 L t k = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- **The odd depths of rule 150 are black.** If depth `1` is black at every even tick up to `T`,
every odd depth is black at every even tick with depth plus tick at most `T + 1`. -/
theorem odd150 {L : Nat → Bool} {T : Nat} (hblack : ∀ s, 2 * s ≤ T → zr h150 L (2 * s) 1 = true) :
    ∀ m s, 2 * m + 1 + 2 * s ≤ T + 1 → zr h150 L (2 * s) (2 * m + 1) = true := by
  have key : ∀ m, (∀ s, 2 * m + 1 + 2 * s ≤ T + 1 → zr h150 L (2 * s) (2 * m + 1) = true) ∧
      (∀ s, 2 * m + 3 + 2 * s ≤ T + 1 → zr h150 L (2 * s) (2 * m + 3) = true) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun s hs => hblack s (by omega), fun s hs => ?_⟩
      rw [← (two_step150 L (2 * s)).1, show 2 * s + 2 = 2 * (s + 1) by omega]
      exact hblack (s + 1) (by omega)
    | succ m ih =>
      refine ⟨ih.2, fun s hs => ?_⟩
      have e := (two_step150 L (2 * s)).2 (2 * m + 1)
      rw [show 2 * m + 1 + 4 = 2 * (m + 1) + 3 by omega, show 2 * m + 1 + 2 = 2 * m + 3 by omega,
        show 2 * s + 2 = 2 * (s + 1) by omega, ih.2 (s + 1) (by omega), ih.2 s (by omega),
        ih.1 s (by omega)] at e
      revert e
      generalize zr h150 L (2 * s) (2 * (m + 1) + 3) = a
      cases a <;> decide
  exact fun m => (key m).1

/-- **Rule 150's wall deadline.** A start of width at most `W` turns depth `1` white at some even
tick at most `2 ⌈W / 2⌉`. -/
theorem deadline150 {L : Nat → Bool} {W : Nat} (hW : ∀ k, W < k → L k = false) :
    ∃ s, 2 * s ≤ 2 * ((W + 1) / 2) ∧ zr h150 L (2 * s) 1 = false := by
  apply Classical.byContradiction
  intro hno
  have hblack : ∀ s, 2 * s ≤ 2 * ((W + 1) / 2) → zr h150 L (2 * s) 1 = true := by
    intro s hs
    cases hc : zr h150 L (2 * s) 1 with
    | true => rfl
    | false => exact absurd ⟨s, hs, hc⟩ hno
  have e := odd150 hblack ((W + 1) / 2) 0 (by omega)
  rw [show 2 * ((W + 1) / 2) + 1 = (2 * ((W + 1) / 2)) + 1 from rfl,
    show 2 * 0 = 0 from rfl, zr_zero, hW _ (by omega)] at e
  exact Bool.noConfusion e

/-- Every row with all odd depths black keeps all odd depths black at every even tick. -/
theorem fwd150 {M : Nat → Bool} (hM : ∀ m, M (2 * m + 1) = true) :
    ∀ s m, zr h150 M (2 * s) (2 * m + 1) = true := by
  intro s
  induction s with
  | zero => intro m; rw [show 2 * 0 = 0 from rfl, zr_zero]; exact hM m
  | succ s ih =>
    intro m
    cases m with
    | zero =>
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, (two_step150 M (2 * s)).1]
      exact ih 1
    | succ m =>
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega,
        (two_step150 M (2 * s)).2 (2 * m + 1), show 2 * m + 1 + 4 = 2 * (m + 2) + 1 by omega,
        show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega, ih (m + 2), ih (m + 1), ih m]
      rfl

/-- **Rule 150's deadline is sharp.** Every start of width at most `W` with all odd depths black
keeps depth `1` black at every even tick below `2 ⌈W / 2⌉`. -/
theorem sharp150 {L : Nat → Bool} {W : Nat} (hodd : ∀ k, k % 2 = 1 → k ≤ W → L k = true) :
    ∀ s, 2 * s < 2 * ((W + 1) / 2) → zr h150 L (2 * s) 1 = true := by
  intro s hs
  let M : Nat → Bool := fun k => if k % 2 = 1 then true else L k
  have hM : ∀ m, M (2 * m + 1) = true := fun m => by
    show (if (2 * m + 1) % 2 = 1 then true else L (2 * m + 1)) = true
    rw [ite_eq_left (by omega)]
  have agree : ∀ i, 1 ≤ i → i ≤ 1 + 2 * s → L i = M i := by
    intro i hi1 hi2
    show L i = if i % 2 = 1 then true else L i
    by_cases hi : i % 2 = 1
    · rw [ite_eq_left hi]; exact hodd i hi (by omega)
    · rw [ite_eq_right hi]
  rw [zr_cone h150 (2 * s) 1 agree]
  exact fwd150 hM s 0

/-! ### Vacuum fixed-point law for `zr` and two-step wall vanishing for width-`2` Rule 150 starts -/

/-- **Vacuum Fixed-Point Law for `zr` and Two-Step Wall Vanishing for Width-`2` Rule 150 Starts (`zr_zero_start_and_two_step150_width_two`).** -/
theorem zr_zero_start_and_two_step150_width_two
    (h : Bool → Bool → Bool) (hh : h false false = false) (t k : Nat)
    (L : Nat → Bool) (hL3 : L 3 = false) :
    zr h (fun _ => false) t k = false ∧
    zr h150 L 2 1 = false := by
  refine ⟨?_, ?_⟩
  · induction t generalizing k with
    | zero => cases k <;> rfl
    | succ t ih =>
      cases k with
      | zero => rfl
      | succ m =>
        rw [zr_succ, ih (m + 2), ih (m + 1), ih m, hh]
        rfl
  · rw [(two_step150 L 0).1, zr_zero, hL3]

/-! ### Stationary non-closing solitons, complete 8-gate affine wall deadlines, and nonlinear quadratic Rule 210 wall deadline -/

/-- Sideways left-permutive inversion for `zr h` at every gate `h : Bool -> Bool -> Bool`. -/
theorem zr_inv (h : Bool -> Bool -> Bool) (L : Nat -> Bool) (t k : Nat) :
    zr h L t (k + 2) = xor (zr h L (t + 1) (k + 1)) (h (zr h L t (k + 1)) (zr h L t k)) := by
  rw [zr_succ]
  generalize zr h L t (k + 2) = a
  generalize h (zr h L t (k + 1)) (zr h L t k) = b
  cases a <;> cases b <;> rfl

/-- Rightward light-cone support bound when `h false false = false`: a start supported within `[1, W]`
remains `false` above `W + t` at tick `t`. -/
theorem zr_false_of_gt {h : Bool -> Bool -> Bool} (hh : h false false = false)
    {L : Nat -> Bool} {W : Nat} (hW : forall k, W < k -> L k = false) :
    forall t k, W + t < k -> zr h L t k = false := by
  intro t
  induction t with
  | zero =>
      intro k hk
      obtain ⟨m, rfl⟩ : exists m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [zr_zero]
      exact hW (m + 1) (by omega)
  | succ t ih =>
      intro k hk
      obtain ⟨m, rfl⟩ : exists m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [zr_succ, ih (m + 2) (by omega), ih (m + 1) (by omega), ih m (by omega), hh]
      rfl

/-! #### 1. Stationary non-closing finite solitons (`h60`, quadratic `h180`, and sharp width-2 dimer for quadratic `h120`) -/

def h60 (b _c : Bool) : Bool := b
def h180 (b c : Bool) : Bool := b && !c
def h120 (b c : Bool) : Bool := b && c

def monomer1 (k : Nat) : Bool := decide (k = 1)
def dimer12 (k : Nat) : Bool := decide (k = 1 ∨ k = 2)

/-- **Affine Non-Closing Monomer (`immortal_h60`):** under `h60` (`left xor centre`), `monomer1` is
supported in `[1, 1]` and is an exact stationary fixed point keeping depth `1` black for ever. -/
theorem immortal_h60 :
    (forall k, 1 < k -> monomer1 k = false) ∧
    (forall t k, zr h60 monomer1 t k = if k = 0 then false else monomer1 k) ∧
    (forall s, zr h60 monomer1 (2 * s) 1 = true) := by
  have hfix : forall t k, zr h60 monomer1 t k = if k = 0 then false else monomer1 k := by
    intro t
    induction t with
    | zero => intro k; rfl
    | succ t ih =>
        intro k
        cases k with
        | zero => rfl
        | succ m =>
            rw [zr_succ, ih (m + 2), ih (m + 1), ih m]
            rcases m with _ | _ | m
            · decide
            · decide
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              unfold monomer1 h60
              rw [decide_eq_false (by omega), decide_eq_false (by omega)]
              rfl
  refine ⟨fun k hk => by simp [monomer1, show k ≠ 1 by omega], hfix, fun s => ?_⟩
  rw [hfix (2 * s) 1]
  decide

/-- **Quadratic Non-Closing Monomer (`immortal_h180`):** under quadratic `h180` (`left xor (centre && !right)`),
`monomer1` is an exact stationary fixed point keeping depth `1` black for ever. -/
theorem immortal_h180 :
    (forall k, 1 < k -> monomer1 k = false) ∧
    (forall t k, zr h180 monomer1 t k = if k = 0 then false else monomer1 k) ∧
    (forall s, zr h180 monomer1 (2 * s) 1 = true) := by
  have hfix : forall t k, zr h180 monomer1 t k = if k = 0 then false else monomer1 k := by
    intro t
    induction t with
    | zero => intro k; rfl
    | succ t ih =>
        intro k
        cases k with
        | zero => rfl
        | succ m =>
            rw [zr_succ, ih (m + 2), ih (m + 1), ih m]
            rcases m with _ | _ | m
            · decide
            · decide
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              unfold monomer1 h180
              rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]
              rfl
  refine ⟨fun k hk => by simp [monomer1, show k ≠ 1 by omega], hfix, fun s => ?_⟩
  rw [hfix (2 * s) 1]
  decide

/-- **Sharp Width-`2` Non-Closing Threshold for Quadratic `AND` (`deadline_and_immortal_h120`):**
under `h120` (`left xor (centre && right)`, the `AND` dual of Rule 30), every start of width at
most `1` turns depth `1` white by even tick `2`, whereas `dimer12` is a stationary fixed point. -/
theorem deadline_and_immortal_h120 :
    (forall L : Nat -> Bool, (forall k, 1 < k -> L k = false) -> exists s, 2 * s ≤ 2 ∧ zr h120 L (2 * s) 1 = false) ∧
    (forall k, 2 < k -> dimer12 k = false) ∧
    (forall t k, zr h120 dimer12 t k = if k = 0 then false else dimer12 k) ∧
    (forall s, zr h120 dimer12 (2 * s) 1 = true) := by
  have hdead1 : forall L : Nat -> Bool, (forall k, 1 < k -> L k = false) ->
      exists s, 2 * s ≤ 2 ∧ zr h120 L (2 * s) 1 = false := by
    intro L hL
    by_cases h1 : L 1 = false
    · exact ⟨0, by omega, by rw [show 2 * 0 = 0 from rfl, zr_zero, h1]⟩
    · refine ⟨1, by omega, ?_⟩
      have hL2 : L 2 = false := hL 2 (by omega)
      have hL3 : L 3 = false := hL 3 (by omega)
      show zr h120 L 2 1 = false
      rw [zr_succ, zr_succ, zr_wall, zr_succ, zr_zero, zr_zero, zr_zero, zr_wall, hL2, hL3]
      cases L 1 <;> rfl
  have hfix : forall t k, zr h120 dimer12 t k = if k = 0 then false else dimer12 k := by
    intro t
    induction t with
    | zero => intro k; rfl
    | succ t ih =>
        intro k
        cases k with
        | zero => rfl
        | succ m =>
            rw [zr_succ, ih (m + 2), ih (m + 1), ih m]
            rcases m with _ | _ | _ | m
            · decide
            · decide
            · decide
            · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
              unfold dimer12 h120
              rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]
              rfl
  refine ⟨hdead1, fun k hk => by simp [dimer12, show k ≠ 1 by omega, show k ≠ 2 by omega], hfix, fun s => ?_⟩
  rw [hfix (2 * s) 1]
  decide

/-! #### 2. Sharp deadlines for the remaining 5 surviving affine gates (`h240`, `h15`, `h195`, `h105`, `h165`) -/

def h240 (_b _c : Bool) : Bool := false
def h15 (_b _c : Bool) : Bool := true
def h195 (b _c : Bool) : Bool := !b
def h105 (b c : Bool) : Bool := !(xor b c)
def h165 (_b c : Bool) : Bool := !c

theorem zr240_eq (L : Nat -> Bool) : forall t k, zr h240 L t (k + 1) = L (k + 1 + t) := by
  intro t
  induction t with
  | zero => intro k; rw [zr_zero, Nat.add_zero]
  | succ t ih =>
      intro k
      rw [zr_succ, ih (k + 1), show k + 1 + 1 + t = k + 1 + (t + 1) by omega]
      unfold h240
      cases L (k + 1 + (t + 1)) <;> rfl

/-- **Sharp Wall Deadline for Affine `h240` (`deadline_sharp_h240`):** `2 * ((W + 1) / 2)` is the
exact worst-case even death time for width `<= W`. -/
theorem deadline_sharp_h240 {L : Nat -> Bool} {W : Nat} :
    ((forall k, W < k -> L k = false) -> exists s, 2 * s ≤ 2 * ((W + 1) / 2) ∧ zr h240 L (2 * s) 1 = false) ∧
    ((forall k, k % 2 = 1 -> k ≤ W -> L k = true) -> forall s, 2 * s < 2 * ((W + 1) / 2) -> zr h240 L (2 * s) 1 = true) := by
  refine ⟨fun hW => ⟨(W + 1) / 2, Nat.le_refl _, ?_⟩, fun hodd s hs => ?_⟩
  · rw [zr240_eq L (2 * ((W + 1) / 2)) 0]
    exact hW _ (by omega)
  · rw [zr240_eq L (2 * s) 0]
    exact hodd (1 + 2 * s) (by omega) (by omega)

theorem zr15_even_eq (L : Nat -> Bool) : forall s k, zr h15 L (2 * s) (k + 1) = L (k + 1 + 2 * s) := by
  intro s
  induction s with
  | zero => intro k; rw [show 2 * 0 = 0 from rfl, zr_zero, Nat.add_zero]
  | succ s ih =>
      intro k
      have h2 : zr h15 L (2 * (s + 1)) (k + 1) = zr h15 L (2 * s) (k + 3) := by
        have hs1 : forall u j, zr h15 L (u + 1) (j + 1) = xor (zr h15 L u (j + 2)) true := fun _ _ => rfl
        rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, hs1, hs1]
        cases zr h15 L (2 * s) (k + 3) <;> rfl
      rw [h2, ih (k + 2), show k + 2 + 1 + 2 * s = k + 1 + 2 * (s + 1) by omega]

/-- **Sharp Wall Deadline for Affine `h15` (`deadline_sharp_h15`):** `2 * ((W + 1) / 2)` is the
exact worst-case even death time for width `<= W`. -/
theorem deadline_sharp_h15 {L : Nat -> Bool} {W : Nat} :
    ((forall k, W < k -> L k = false) -> exists s, 2 * s ≤ 2 * ((W + 1) / 2) ∧ zr h15 L (2 * s) 1 = false) ∧
    ((forall k, k % 2 = 1 -> k ≤ W -> L k = true) -> forall s, 2 * s < 2 * ((W + 1) / 2) -> zr h15 L (2 * s) 1 = true) := by
  refine ⟨fun hW => ⟨(W + 1) / 2, Nat.le_refl _, ?_⟩, fun hodd s hs => ?_⟩
  · rw [zr15_even_eq L ((W + 1) / 2) 0]
    exact hW _ (by omega)
  · rw [zr15_even_eq L s 0]
    exact hodd (1 + 2 * s) (by omega) (by omega)

private theorem zr195_succ (L : Nat -> Bool) (t k : Nat) :
    zr h195 L (t + 1) (k + 1) = xor (zr h195 L t (k + 2)) (!zr h195 L t (k + 1)) := rfl

private theorem two_step195 (L : Nat -> Bool) (t k : Nat) :
    zr h195 L (t + 2) (k + 1) = xor (zr h195 L t (k + 3)) (!zr h195 L t (k + 1)) := by
  rw [show t + 2 = (t + 1) + 1 by omega, zr195_succ, zr195_succ, zr195_succ]
  cases zr h195 L t (k + 3) <;> cases zr h195 L t (k + 2) <;> cases zr h195 L t (k + 1) <;> rfl

private theorem odd195 {L : Nat -> Bool} {T : Nat}
    (hblack : forall s, 2 * s ≤ T -> zr h195 L (2 * s) 1 = true) :
    forall m s, 2 * m + 1 + 2 * s ≤ T + 1 -> zr h195 L (2 * s) (2 * m + 1) = true := by
  intro m
  induction m with
  | zero => intro s hs; exact hblack s (by omega)
  | succ m ih =>
      intro s hs
      have e := two_step195 L (2 * s) (2 * m)
      rw [show 2 * s + 2 = 2 * (s + 1) by omega, show 2 * m + 3 = 2 * (m + 1) + 1 by omega,
          ih (s + 1) (by omega), ih s (by omega)] at e
      revert e
      cases zr h195 L (2 * s) (2 * (m + 1) + 1) <;> decide

private theorem fwd195 {M : Nat -> Bool} (hM : forall m, M (2 * m + 1) = true) :
    forall s m, zr h195 M (2 * s) (2 * m + 1) = true := by
  intro s
  induction s with
  | zero => intro m; rw [show 2 * 0 = 0 from rfl, zr_zero]; exact hM m
  | succ s ih =>
      intro m
      rw [show 2 * (s + 1) = 2 * s + 2 by omega, two_step195 M (2 * s) (2 * m),
          show 2 * m + 3 = 2 * (m + 1) + 1 by omega, ih (m + 1), ih m]
      rfl

/-- **Sharp Wall Deadline for Affine `h195` (`deadline_sharp_h195`):** `2 * ((W + 1) / 2)` is the
exact worst-case even death time for width `<= W`. -/
theorem deadline_sharp_h195 {L : Nat -> Bool} {W : Nat} :
    ((forall k, W < k -> L k = false) -> exists s, 2 * s ≤ 2 * ((W + 1) / 2) ∧ zr h195 L (2 * s) 1 = false) ∧
    ((forall k, k % 2 = 1 -> k ≤ W -> L k = true) -> forall s, 2 * s < 2 * ((W + 1) / 2) -> zr h195 L (2 * s) 1 = true) := by
  refine ⟨fun hW => ?_, fun hodd s hs => ?_⟩
  · apply Classical.byContradiction
    intro hno
    have hblack : forall s, 2 * s ≤ 2 * ((W + 1) / 2) -> zr h195 L (2 * s) 1 = true := by
      intro s hs
      cases hc : zr h195 L (2 * s) 1 with
      | true => rfl
      | false => exact absurd ⟨s, hs, hc⟩ hno
    have e := odd195 hblack ((W + 1) / 2) 0 (by omega)
    rw [show 2 * 0 = 0 from rfl, zr_zero, hW _ (by omega)] at e
    exact Bool.noConfusion e
  · let M : Nat -> Bool := fun k => if k % 2 = 1 then true else L k
    have hM : forall m, M (2 * m + 1) = true := fun m => by
      show (if (2 * m + 1) % 2 = 1 then true else L (2 * m + 1)) = true
      rw [ite_eq_left (by omega)]
    have agree : forall i, 1 ≤ i -> i ≤ 1 + 2 * s -> L i = M i := by
      intro i _ hi2
      show L i = if i % 2 = 1 then true else L i
      by_cases hi : i % 2 = 1
      · rw [ite_eq_left hi]; exact hodd i hi (by omega)
      · rw [ite_eq_right hi]
    rw [zr_cone h195 (2 * s) 1 agree]
    exact fwd195 hM s 0

/-- Period-`4` odd-depth template `pat105 m := decide (m % 2 = 0)`. -/
def pat105 (m : Nat) : Bool := decide (m % 2 = 0)

private theorem zr105_succ (L : Nat -> Bool) (t k : Nat) :
    zr h105 L (t + 1) (k + 1) = xor (zr h105 L t (k + 2)) (!(xor (zr h105 L t (k + 1)) (zr h105 L t k))) := rfl

private theorem two_step105 (L : Nat -> Bool) (t : Nat) :
    zr h105 L (t + 2) 1 = !zr h105 L t 3 ∧
      forall k, zr h105 L (t + 2) (k + 3) =
        xor (xor (zr h105 L t (k + 5)) (zr h105 L t (k + 3))) (zr h105 L t (k + 1)) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [show t + 2 = (t + 1) + 1 by omega, zr105_succ, zr_wall, zr105_succ, zr105_succ, zr_wall]
    change xor (xor (zr h105 L t 3) (!(xor (zr h105 L t 2) (zr h105 L t 1))))
      (!(xor (xor (zr h105 L t 2) (!(xor (zr h105 L t 1) false))) false)) = !zr h105 L t 3
    cases zr h105 L t 3 <;> cases zr h105 L t 2 <;> cases zr h105 L t 1 <;> rfl
  · rw [show t + 2 = (t + 1) + 1 by omega, show k + 3 = (k + 2) + 1 by omega,
        zr105_succ, zr105_succ, zr105_succ, zr105_succ]
    simp only [show k + 2 + 1 + 2 = k + 5 by omega, show k + 2 + 1 + 1 = k + 4 by omega,
      show k + 2 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega]
    generalize zr h105 L t (k + 5) = a
    generalize zr h105 L t (k + 4) = b
    generalize zr h105 L t (k + 3) = c
    generalize zr h105 L t (k + 2) = d
    generalize zr h105 L t (k + 1) = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

private theorem odd105 {L : Nat -> Bool} {T : Nat}
    (hblack : forall s, 2 * s ≤ T -> zr h105 L (2 * s) 1 = true) :
    forall m s, 2 * m + 1 + 2 * s ≤ T + 1 -> zr h105 L (2 * s) (2 * m + 1) = pat105 m := by
  have key : forall m,
      (forall s, 2 * m + 1 + 2 * s ≤ T + 1 -> zr h105 L (2 * s) (2 * m + 1) = pat105 m) ∧
      (forall s, 2 * m + 3 + 2 * s ≤ T + 1 -> zr h105 L (2 * s) (2 * m + 3) = pat105 (m + 1)) := by
    intro m
    induction m with
    | zero =>
        refine ⟨fun s hs => hblack s (by omega), fun s hs => ?_⟩
        have e := (two_step105 L (2 * s)).1
        rw [show 2 * s + 2 = 2 * (s + 1) by omega, hblack (s + 1) (by omega)] at e
        unfold pat105
        revert e
        cases zr h105 L (2 * s) 3 <;> decide
    | succ m ih =>
        refine ⟨ih.2, fun s hs => ?_⟩
        have e := (two_step105 L (2 * s)).2 (2 * m)
        rw [show 2 * s + 2 = 2 * (s + 1) by omega,
            show 2 * m + 5 = 2 * (m + 1) + 3 by omega,
            ih.2 (s + 1) (by omega), ih.2 s (by omega), ih.1 s (by omega)] at e
        have hp : xor (pat105 (m + 1)) (pat105 m) = true := by
          unfold pat105
          rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, Nat.add_mod]
        have hp_eq : pat105 (m + 1 + 1) = !pat105 (m + 1) := by
          unfold pat105
          rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, Nat.add_mod]
        rw [hp_eq]
        revert e hp
        generalize zr h105 L (2 * s) (2 * (m + 1) + 3) = a
        generalize pat105 (m + 1) = p1
        generalize pat105 m = p0
        cases a <;> cases p1 <;> cases p0 <;> decide
  exact fun m => (key m).1

private theorem fwd105 {M : Nat -> Bool} (hM : forall m, M (2 * m + 1) = pat105 m) :
    forall s m, zr h105 M (2 * s) (2 * m + 1) = pat105 m := by
  intro s
  induction s with
  | zero => intro m; rw [show 2 * 0 = 0 from rfl, zr_zero]; exact hM m
  | succ s ih =>
      intro m
      rw [show 2 * (s + 1) = 2 * s + 2 by omega]
      cases m with
      | zero =>
          rw [(two_step105 M (2 * s)).1, ih 1]
          rfl
      | succ m =>
          rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, (two_step105 M (2 * s)).2 (2 * m),
              show 2 * m + 5 = 2 * (m + 2) + 1 by omega, show 2 * m + 3 = 2 * (m + 1) + 1 by omega,
              ih (m + 2), ih (m + 1), ih m]
          unfold pat105
          rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm, Nat.add_mod]

/-- **Sharp Period-`4` Wall Deadline for Affine `h105` (`deadline_sharp_h105`):**
`4 * ((W + 3) / 4)` is the exact worst-case even death time for width `<= W`. -/
theorem deadline_sharp_h105 {L : Nat -> Bool} {W : Nat} :
    ((forall k, W < k -> L k = false) -> exists s, 2 * s ≤ 4 * ((W + 3) / 4) ∧ zr h105 L (2 * s) 1 = false) ∧
    ((forall m, 2 * m + 1 ≤ W -> L (2 * m + 1) = pat105 m) ->
      (forall k, W < k -> L k = false) ->
      forall s, 2 * s < 4 * ((W + 3) / 4) -> zr h105 L (2 * s) 1 = true) := by
  refine ⟨fun hW => ?_, fun hodd hW s hs => ?_⟩
  · apply Classical.byContradiction
    intro hno
    have hblack : forall s, 2 * s ≤ 4 * ((W + 3) / 4) -> zr h105 L (2 * s) 1 = true := by
      intro s hs
      cases hc : zr h105 L (2 * s) 1 with
      | true => rfl
      | false => exact absurd ⟨s, hs, hc⟩ hno
    let q := (W + 3) / 4
    have e := odd105 hblack (2 * q) 0 (by dsimp [q]; omega)
    have hp : pat105 (2 * q) = true := by unfold pat105; simp
    rw [show 2 * 0 = 0 from rfl, zr_zero, hW _ (by dsimp [q]; omega), hp] at e
    exact Bool.noConfusion e
  · let M : Nat -> Bool := fun k => if k % 2 = 1 then pat105 (k / 2) else L k
    have hM : forall m, M (2 * m + 1) = pat105 m := fun m => by
      show (if (2 * m + 1) % 2 = 1 then pat105 ((2 * m + 1) / 2) else L (2 * m + 1)) = pat105 m
      rw [ite_eq_left (by omega), show (2 * m + 1) / 2 = m by omega]
    have agree : forall i, 1 ≤ i -> i ≤ 1 + 2 * s -> L i = M i := by
      intro i _ hi2
      show L i = if i % 2 = 1 then pat105 (i / 2) else L i
      by_cases hi : i % 2 = 1
      · rw [ite_eq_left hi]
        by_cases hiW : i ≤ W
        · have heq : 2 * (i / 2) + 1 = i := by omega
          simpa [heq] using hodd (i / 2) (by omega)
        · rw [hW i (by omega)]
          unfold pat105
          exact (decide_eq_false (by omega)).symm
      · rw [ite_eq_right hi]
    rw [zr_cone h105 (2 * s) 1 agree]
    exact fwd105 hM s 0

/-- Period-`6` odd-sum template for `h165` (`left xor !right`). -/
def pat165 : Nat -> Bool
  | 0 => false
  | 1 => true
  | k + 2 => xor (pat165 (k + 1)) (!pat165 k)

theorem pat165_six (k : Nat) : pat165 (k + 6) = pat165 k := by
  show xor (xor (xor (xor (xor (pat165 (k + 1)) (!pat165 k)) (!pat165 (k + 1)))
    (!(xor (pat165 (k + 1)) (!pat165 k))))
    (!(xor (xor (pat165 (k + 1)) (!pat165 k)) (!pat165 (k + 1)))))
    (!(xor (xor (xor (pat165 (k + 1)) (!pat165 k)) (!pat165 (k + 1)))
      (!(xor (pat165 (k + 1)) (!pat165 k))))) = pat165 k
  cases pat165 (k + 1) <;> cases pat165 k <;> rfl

theorem pat165_odd_mod (k : Nat) (hk : k % 2 = 1) : pat165 k = decide (k % 6 = 1) := by
  have key : forall n,
      pat165 (6 * n + 1) = true ∧ pat165 (6 * n + 3) = false ∧ pat165 (6 * n + 5) = false := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
        refine ⟨?_, ?_, ?_⟩
        · rw [show 6 * (n + 1) + 1 = (6 * n + 1) + 6 by omega, pat165_six]; exact ih.1
        · rw [show 6 * (n + 1) + 3 = (6 * n + 3) + 6 by omega, pat165_six]; exact ih.2.1
        · rw [show 6 * (n + 1) + 5 = (6 * n + 5) + 6 by omega, pat165_six]; exact ih.2.2
  obtain ⟨h1, h3, h5⟩ := key (k / 6)
  rcases (show k % 6 = 1 ∨ k % 6 = 3 ∨ k % 6 = 5 by omega) with hr | hr | hr
  · rw [show k = 6 * (k / 6) + 1 by omega, h1, decide_eq_true (by omega)]
  · rw [show k = 6 * (k / 6) + 3 by omega, h3, decide_eq_false (by omega)]
  · rw [show k = 6 * (k / 6) + 5 by omega, h5, decide_eq_false (by omega)]

private theorem odd165 {L : Nat -> Bool} {T : Nat}
    (hblack : forall s, 2 * s ≤ T -> zr h165 L (2 * s) 1 = true) :
    forall k t, (k + t) % 2 = 1 -> k + t ≤ T + 1 -> zr h165 L t k = pat165 k := by
  have key : forall k,
      (forall t, (k + t) % 2 = 1 -> k + t ≤ T + 1 -> zr h165 L t k = pat165 k) ∧
      (forall t, (k + 1 + t) % 2 = 1 -> k + 1 + t ≤ T + 1 -> zr h165 L t (k + 1) = pat165 (k + 1)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun t _ _ => zr_wall h165 L t, fun t ht hT => ?_⟩
        obtain ⟨s, rfl⟩ : exists s, t = 2 * s := ⟨t / 2, by omega⟩
        exact hblack s (by omega)
    | succ k ih =>
        refine ⟨ih.2, fun t ht hT => ?_⟩
        have hinv : zr h165 L t (k + 2) = xor (zr h165 L (t + 1) (k + 1)) (!zr h165 L t k) :=
          zr_inv h165 L t k
        rw [hinv, ih.2 (t + 1) (by omega) (by omega), ih.1 t (by omega) (by omega)]
        rfl
  exact fun k => (key k).1

private theorem fwd165 {M : Nat -> Bool} (hM : forall k, k % 2 = 1 -> M k = pat165 k) :
    forall t k, (k + t) % 2 = 1 -> zr h165 M t k = pat165 k := by
  intro t
  induction t with
  | zero =>
      intro k hk
      obtain ⟨m, rfl⟩ : exists m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [zr_zero]
      exact hM (m + 1) (by omega)
  | succ t ih =>
      intro k hk
      cases k with
      | zero => exact zr_wall h165 M (t + 1)
      | succ m =>
          rw [zr_succ, ih (m + 2) (by omega), ih m (by omega)]
          unfold h165
          show xor (xor (pat165 (m + 1)) (!pat165 m)) (!pat165 m) = pat165 (m + 1)
          cases pat165 (m + 1) <;> cases pat165 m <;> rfl

/-- **Sharp Period-`6` Wall Deadline for Affine `h165` (`deadline_sharp_h165`):**
`6 * ((W + 5) / 6)` is the exact worst-case even death time for width `<= W`. -/
theorem deadline_sharp_h165 {L : Nat -> Bool} {W : Nat} :
    ((forall k, W < k -> L k = false) -> exists s, 2 * s ≤ 6 * ((W + 5) / 6) ∧ zr h165 L (2 * s) 1 = false) ∧
    ((forall k, k % 2 = 1 -> k ≤ W -> L k = pat165 k) ->
      (forall k, W < k -> L k = false) ->
      forall s, 2 * s < 6 * ((W + 5) / 6) -> zr h165 L (2 * s) 1 = true) := by
  refine ⟨fun hW => ?_, fun hodd hW s hs => ?_⟩
  · apply Classical.byContradiction
    intro hno
    have hblack : forall s, 2 * s ≤ 6 * ((W + 5) / 6) -> zr h165 L (2 * s) 1 = true := by
      intro s hs
      cases hc : zr h165 L (2 * s) 1 with
      | true => rfl
      | false => exact absurd ⟨s, hs, hc⟩ hno
    let q := (W + 5) / 6
    have e := odd165 hblack (6 * q + 1) 0 (by omega) (by omega)
    have hp : pat165 (6 * q + 1) = true := by
      rw [pat165_odd_mod (6 * q + 1) (by omega)]
      exact decide_eq_true (by omega)
    rw [zr_zero, hW (6 * q + 1) (by dsimp [q]; omega), hp] at e
    exact Bool.noConfusion e
  · let M : Nat -> Bool := fun k => if k % 2 = 1 then pat165 k else L k
    have hM : forall k, k % 2 = 1 -> M k = pat165 k := fun k hk => by
      show (if k % 2 = 1 then pat165 k else L k) = pat165 k
      rw [ite_eq_left hk]
    have agree : forall i, 1 ≤ i -> i ≤ 1 + 2 * s -> L i = M i := by
      intro i _ hi2
      show L i = if i % 2 = 1 then pat165 i else L i
      by_cases hi : i % 2 = 1
      · rw [ite_eq_left hi]
        by_cases hiW : i ≤ W
        · exact hodd i hi hiW
        · rw [hW i (by omega), pat165_odd_mod i hi]
          exact (decide_eq_false (by omega)).symm
      · rw [ite_eq_right hi]
    rw [zr_cone h165 (2 * s) 1 agree, fwd165 hM (2 * s) 1 (by omega)]
    rfl

/-! #### 3. Nonlinear quadratic Rule 210 (`h210 b c = !b && c`): even-sum free-wave law and linear wall deadline -/

def h210 (b c : Bool) : Bool := !b && c

private theorem zr210_inv (L : Nat -> Bool) (t k : Nat) :
    zr h210 L t (k + 2) = xor (zr h210 L (t + 1) (k + 1)) (!zr h210 L t (k + 1) && zr h210 L t k) :=
  zr_inv h210 L t k

/-- **Even-Sum Free-Wave Conservation & Implication Law (`even_diag_h210`):** whenever depth `1`
stays black at every even tick up to `T`, every even-sum cell `(t, k + 1)` with `(k + 1) + t <= T`
propagates `zr h210 L (2 * (((k + 1) + t - 2) / 2) + 1) 1` undistorted and forces
`zr h210 L t (k + 2) = true` whenever `zr h210 L t (k + 1) = true`. -/
theorem even_diag_h210 {L : Nat -> Bool} {T : Nat}
    (hblack : forall s, 2 * s ≤ T -> zr h210 L (2 * s) 1 = true) :
    forall k t, ((k + 1) + t) % 2 = 0 -> (k + 1) + t ≤ T ->
      zr h210 L t (k + 1) = zr h210 L (2 * (((k + 1) + t - 2) / 2) + 1) 1 ∧
      (zr h210 L t (k + 1) = true -> zr h210 L t (k + 2) = true) := by
  let P := fun k : Nat =>
    forall t, ((k + 1) + t) % 2 = 0 -> (k + 1) + t ≤ T ->
      zr h210 L t (k + 1) = zr h210 L (2 * (((k + 1) + t - 2) / 2) + 1) 1 ∧
      (zr h210 L t (k + 1) = true -> zr h210 L t (k + 2) = true)
  have hP0 : P 0 := by
    intro t ht hT
    refine ⟨congrArg (fun u => zr h210 L u 1) (by omega), fun _ => ?_⟩
    have hinv := zr210_inv L t 0
    simp only [Nat.zero_add] at hinv
    rw [zr_wall, Bool.and_false, Bool.xor_false] at hinv
    have h1 : zr h210 L (t + 1) 1 = true := by
      have hev : t + 1 = 2 * ((t + 1) / 2) := by omega
      rw [hev]
      exact hblack ((t + 1) / 2) (by omega)
    simpa [h1] using hinv
  have hP1 : P 1 := by
    intro t ht hT
    have he1 : zr h210 L t 2 = zr h210 L (t + 1) 1 := by
      have hinv := zr210_inv L t 0
      simp only [Nat.zero_add] at hinv
      rw [zr_wall, Bool.and_false, Bool.xor_false] at hinv
      exact hinv
    have he_idx : t + 1 = 2 * (((1 + 1) + t - 2) / 2) + 1 := by omega
    refine ⟨by simpa [he_idx] using he1, fun ht2 => ?_⟩
    have ht2_clean : zr h210 L t 2 = true := ht2
    have hinv := zr210_inv L t 1
    change zr h210 L t 3 = xor (zr h210 L (t + 1) 2) (!zr h210 L t 2 && zr h210 L t 1) at hinv
    have ht1_1 : zr h210 L (t + 1) 1 = true := by rwa [← he1]
    have ht1_2 : zr h210 L (t + 1) 2 = true := (hP0 (t + 1) (by omega) (by omega)).2 ht1_1
    rw [ht2_clean, ht1_2] at hinv
    exact hinv
  have key : forall k, P k ∧ P (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨hP0, hP1⟩
    | succ k ih =>
        refine ⟨ih.2, fun t ht hT => ?_⟩
        have himp_prev := (ih.1 t (by omega) (by omega)).2
        have hgate_zero : (!zr h210 L t (k + 2) && zr h210 L t (k + 1)) = false := by
          by_cases hc : zr h210 L t (k + 1) = true
          · rw [hc, himp_prev hc]; rfl
          · have hcf : zr h210 L t (k + 1) = false := by
              cases h : zr h210 L t (k + 1) <;> simp_all
            rw [hcf, Bool.and_false]
        have he_step : zr h210 L t (k + 3) = zr h210 L (t + 1) (k + 2) := by
          have hinv := zr210_inv L t (k + 1)
          rw [hgate_zero, Bool.xor_false] at hinv
          exact hinv
        have hpart1 : zr h210 L t (k + 3) =
            zr h210 L (2 * (((k + 2 + 1) + t - 2) / 2) + 1) 1 := by
          rw [he_step, (ih.2 (t + 1) (by omega) (by omega)).1]
          exact congrArg (fun u => zr h210 L u 1) (by omega)
        refine ⟨hpart1, fun ht3 => ?_⟩
        have ht3_clean : zr h210 L t (k + 3) = true := ht3
        have hinv := zr210_inv L t (k + 2)
        have ht1_2 : zr h210 L (t + 1) (k + 2) = true := by rwa [← he_step]
        have ht1_3 : zr h210 L (t + 1) (k + 3) = true :=
          (ih.2 (t + 1) (by omega) (by omega)).2 ht1_2
        rw [ht3_clean, ht1_3] at hinv
        exact hinv
  exact fun k => (key k).1

/-- **Initial Even-Depth Readout (`even_start_eq_free_h210`):** if depth `1` stays black at every
even tick up to `2 * (m + 1)`, `L (2 * (m + 1)) = zr h210 L (2 * m + 1) 1`. -/
theorem even_start_eq_free_h210 {L : Nat -> Bool} {T m : Nat}
    (hblack : forall s, 2 * s ≤ T -> zr h210 L (2 * s) 1 = true)
    (hm : 2 * (m + 1) ≤ T) :
    L (2 * (m + 1)) = zr h210 L (2 * m + 1) 1 := by
  have he := (even_diag_h210 hblack (2 * m + 1) 0 (by omega) (by omega)).1
  rw [zr_zero, show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at he
  exact he.trans (congrArg (fun u => zr h210 L u 1) (by omega))

/-- **Tail Linearization into Fibonacci Modulo `2` (`odd_tail_fib2_h210`):** for any start `L`
supported within `[1, W]`, let `M := 2 * (W / 2) + 2`. If depth `1` stays black at every even tick
up to `M + H`, then from tick `M` onward every odd-sum cell `(M + v, k)` within `k + v <= H + 1`
equals `fib2 k`. -/
theorem odd_tail_fib2_h210 {L : Nat -> Bool} {W H : Nat}
    (hW : forall k, W < k -> L k = false)
    (hblack : forall s, 2 * s ≤ (2 * (W / 2) + 2) + H -> zr h210 L (2 * s) 1 = true) :
    forall k v, (k + v) % 2 = 1 -> k + v ≤ H + 1 ->
      zr h210 L ((2 * (W / 2) + 2) + v) k = fib2 k := by
  let M := 2 * (W / 2) + 2
  have heven_zero : forall d u, 1 ≤ d -> (d + u) % 2 = 0 -> M ≤ d + u -> d + u ≤ M + H ->
      zr h210 L u d = false := by
    intro d u hd1 hpar hlo hhi
    have h1 := (even_diag_h210 hblack (d - 1) u (by omega) (by omega)).1
    rw [show d - 1 + 1 = d by omega] at h1
    have h2 := (even_diag_h210 hblack (d + u - 1) 0 (by omega) (by omega)).1
    rw [zr_zero, show d + u - 1 + 1 = d + u by omega, hW (d + u) (by dsimp [M] at hlo; omega)] at h2
    exact h1.trans h2.symm
  have key : forall k,
      (forall v, (k + v) % 2 = 1 -> k + v ≤ H + 1 -> zr h210 L (M + v) k = fib2 k) ∧
      (forall v, (k + 1 + v) % 2 = 1 -> k + 1 + v ≤ H + 1 -> zr h210 L (M + v) (k + 1) = fib2 (k + 1)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun v _ _ => zr_wall h210 L (M + v), fun v hv hle => ?_⟩
        have hev : M + v = 2 * ((M + v) / 2) := by dsimp [M]; omega
        rw [hev]
        exact hblack ((M + v) / 2) (by dsimp [M] at hev ⊢; omega)
    | succ k ih =>
        refine ⟨ih.2, fun v hv hle => ?_⟩
        have hinv := zr210_inv L (M + v) k
        have hz_mid : zr h210 L (M + v) (k + 1) = false :=
          heven_zero (k + 1) (M + v) (by omega) (by dsimp [M]; omega)
            (by dsimp [M]; omega) (by dsimp [M]; omega)
        rw [hz_mid, show M + v + 1 = M + (v + 1) by omega,
            ih.2 (v + 1) (by omega) (by omega), ih.1 v (by omega) (by omega)] at hinv
        exact hinv
  exact fun k => (key k).1

/-- **Unconditional Linear Wall Deadline for Quadratic Rule 210 (`deadline_h210`):** every start `L`
supported within `[1, W]` turns depth `1` white under `zr h210` at some even tick at most
`(2 * (W / 2) + 2) + (kstar (W + (2 * (W / 2) + 2)) - 1)` (`<= 2 * W + 6`). -/
theorem deadline_h210 {L : Nat -> Bool} {W : Nat} (hW : forall k, W < k -> L k = false) :
    exists s, 2 * s ≤ (2 * (W / 2) + 2) + (kstar (W + (2 * (W / 2) + 2)) - 1) ∧
      zr h210 L (2 * s) 1 = false := by
  let M := 2 * (W / 2) + 2
  obtain ⟨hodd, hgt, hmod, -⟩ := kstar_spec (W + M)
  apply Classical.byContradiction
  intro hno
  have hblack : forall s, 2 * s ≤ M + (kstar (W + M) - 1) -> zr h210 L (2 * s) 1 = true := by
    intro s hs
    cases hc : zr h210 L (2 * s) 1 with
    | true => rfl
    | false => exact absurd ⟨s, hs, hc⟩ hno
  have e := odd_tail_fib2_h210 hW hblack (kstar (W + M)) 0 (by omega) (by omega)
  have hz : zr h210 L (M + 0) (kstar (W + M)) = false := by
    rw [Nat.add_zero]
    exact zr_false_of_gt (h := h210) rfl hW M (kstar (W + M)) hgt
  rw [hz, fib2_mod, decide_eq_true hmod] at e
  exact Bool.noConfusion e

end Rule30WallDeadlines
end Ruliology.CellularAutomata
