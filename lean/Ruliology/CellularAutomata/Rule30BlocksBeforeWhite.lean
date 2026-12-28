module

public import Ruliology.CellularAutomata.Rule30AgedLeftDiagonals
public import Ruliology.CellularAutomata.Rule30BlackRunLimit
public import Ruliology.CellularAutomata.Rule30FiniteMaskedJen

/-!
# Rule 30: every block before a long white run, in every column

* `padded_excluded`: no column of a configuration with a leftmost black cell eventually repeats `u 0^q`, if
  `u` is not all white and `100 |u| + 255 + 2 ^ (40 |u| - 103900) ≤ q`. The exponent is zero for
  `|u| ≤ 2597`, so the bound is linear up to there.
* `white_run_excluded`: the same with the white run anywhere in the period.
* `blocks_excluded`: periods made of many blocks, with two consecutive long white runs.
* `edge_gap`: behind the left edge of every configuration every 34 cells have a black one, up to distance
  51960 and from time `5m + 165` on.
* `black_of_period`: a white row that begins at two adjacent diagonals of period `P` has fewer than
  `2P + 2` cells.
* `no_two_triangles`: so two consecutive white runs cannot both begin with a white triangle.

`Rule30ArbitraryWhitePadding` has a bound for every block for the center of the single black
cell, exponential in `|u|` from the start. That the left diagonals of every configuration settle, with period
16 up to 53207, is in `Rule30UniversalLeftSide` and `Rule30FourLeftSides`. `fine` is a short
proof of the part used here, with the settling time `5k + 5`. `Rule30ClockReach` bounds white runs by the
distance from the edge. Sharp bounds for words of at most six cells are in `Rule30PaddedWords`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30BlocksBeforeWhite

open Rule30Jen Rule30Realization Rule30FiniteConfigs
open Rule30BlackRunLimit (Stripes Str pick stay triangle lock_or_white same_or)

/-! Two adjacent left diagonals, as words of 16 ticks, and a slack, at every depth `1000 j`. -/

def marks0 : List (Nat × Nat × Nat) := [
  (61447, 35402, 778), (39262, 26174, 1177), (3581, 8827, 1620), (20550, 14304, 1980),
  (50141, 33967, 2328), (63909, 29915, 2726), (62770, 51935, 3082), (45313, 60379, 3320),
  (14168, 20384, 3771), (29254, 44399, 4072), (3350, 18341, 4340), (12755, 4150, 4640),
  (23298, 59560, 4942)]

def marks1 : List (Nat × Nat × Nat) := [
  (45949, 17999, 5344), (20013, 30936, 5703), (8061, 1943, 6042), (31127, 30250, 6441),
  (53306, 25835, 6750), (59940, 4420, 7191), (53996, 58015, 7597), (51159, 5952, 8049),
  (42264, 6182, 8389), (53983, 46535, 8796), (28265, 49577, 9112), (61889, 29868, 9383),
  (29217, 63515, 9664)]

def marks2 : List (Nat × Nat × Nat) := [
  (15447, 61319, 9929), (54970, 44424, 10269), (13921, 50563, 10641), (28412, 22081, 11083),
  (18756, 35324, 11377), (59168, 29756, 11740), (1685, 19295, 12118), (61839, 41660, 12477),
  (7452, 48440, 12873), (47999, 16923, 13200), (23809, 3516, 13596), (63736, 29044, 13992),
  (11541, 45411, 14445)]

def marks3 : List (Nat × Nat × Nat) := [
  (9714, 17789, 14795), (58299, 57749, 15183), (48083, 22238, 15454), (53331, 30206, 15764),
  (48526, 28374, 16106), (46062, 18798, 16427), (46589, 52896, 16766), (54958, 59264, 17092),
  (14955, 42337, 17411), (7887, 8529, 17751), (33770, 34572, 18109), (55695, 19070, 18487),
  (40038, 51392, 18880)]

/-! ### Words of sixteen ticks -/

/-- The word `w`, repeated, at tick `t`. -/
def bit (w t : Nat) : Bool := w.testBit (t % 16)

def rot (x : Nat) : Nat := x / 2 ||| x % 2 * 32768

theorem rot_lt {x : Nat} (h : x < 65536) : rot x < 65536 :=
  Nat.or_lt_two_pow (n := 16) (by omega) (by omega)

theorem rot_bit {x : Nat} (h : x < 65536) (t : Nat) : bit (rot x) t = bit x (t + 1) := by
  have h16 : t % 16 < 16 := Nat.mod_lt _ (by omega)
  have e : (t + 1) % 16 = if t % 16 = 15 then 0 else t % 16 + 1 := by split <;> omega
  unfold bit rot
  rw [e]
  generalize t % 16 = r at h16
  have hi : ∀ b : Fin 2, ∀ r : Fin 16, Nat.testBit (b.1 * 32768) r.1 = (decide (r.1 = 15) &&
    Nat.testBit b.1 0) := by decide
  have h1 := hi ⟨x % 2, Nat.mod_lt _ (by omega)⟩ ⟨r, h16⟩
  simp only at h1
  rw [Nat.testBit_or, h1, ← Nat.testBit_succ]
  split
  · next h => subst h; rw [Nat.testBit_lt_two_pow (x := x) (i := 15 + 1) h]; simp
  · next h => simp [h]

theorem rots_bit {x : Nat} (h : x < 65536) : ∀ n, Nat.repeat rot n x < 65536 ∧
    ∀ t, bit (Nat.repeat rot n x) t = bit x (t + n)
  | 0 => ⟨h, fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := rots_bit h n
    refine ⟨rot_lt h1, fun t => ?_⟩
    show bit (rot (Nat.repeat rot n x)) t = _
    rw [rot_bit h1, h2]; congr 1; omega

theorem bit_full (t : Nat) : bit 65535 t = true := by
  have h16 : t % 16 < 16 := Nat.mod_lt _ (by omega)
  unfold bit
  generalize t % 16 = r at h16
  have : ∀ r : Fin 16, Nat.testBit 65535 r.1 = true := by decide
  exact this ⟨r, h16⟩

theorem bit_or (a b t : Nat) : bit (a ||| b) t = (bit a t || bit b t) := Nat.testBit_or ..
theorem bit_xor (a b t : Nat) : bit (a ^^^ b) t = xor (bit a t) (bit b t) := Nat.testBit_xor ..

theorem bit_zero {w : Nat} (h : w < 65536) (h0 : ∀ t, t < 16 → bit w t = false) : w = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  rcases Nat.lt_or_ge i 16 with hi | hi
  · have := h0 i hi
    unfold bit at this
    rwa [Nat.mod_eq_of_lt hi] at this
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (n := 2) (by omega) hi))

/-! ### The computation -/

/-- Evaluates a number before it is used. -/
def force (n : Nat) (k : Nat → Bool) : Bool := match n with | 0 => k 0 | m + 1 => k (m + 1)

theorem force_eq (n : Nat) (k : Nat → Bool) : force n k = k n := by cases n <;> rfl

/-- The word `x` with `x (t + 1) = p t xor (q t or x t)`, if `q` is not white. -/
def solve (p q : Nat) : Nat :=
  let f := fun (j r c : Nat) (k : Nat → Nat → Nat) =>
    let sh := fun x => x / 2 ^ j + x % 2 ^ j * 2 ^ (16 - j)
    k (sh r ||| r) (sh c ^^^ ((65535 ^^^ sh r) &&& c))
  f 1 q (p ^^^ q) fun r c => f 2 r c fun r c => f 4 r c fun r c => f 8 r c fun _ c => c

/-- The word `x` with `x (t + 1) = p t xor x t` and `x 0 = 0`. -/
def par (p : Nat) : Nat :=
  let f := fun (j y : Nat) (k : Nat → Nat) => k (y ^^^ (y * 2 ^ j))
  f 1 p fun y => f 2 y fun y => f 4 y fun y => f 8 y fun y => (y * 2) % 65536

/-- Gives to `k` a number `d` such that every `d` consecutive ticks of a word have a black one. -/
def cov : Nat → Nat → Nat → (Nat → Bool) → Nat → Bool
  | 0, _, _, _, _ => false
  | f + 1, q, m, k, d => force (rot q) fun q' => force (m ||| q') fun m' =>
    bif Nat.beq m' 65535 then k (d + 1) else cov f q' m' k (d + 1)

/-- A turn by `h` ticks keeps `p` and changes `x` to its complement. -/
def half (p x h : Nat) : Bool :=
  Nat.beq (Nat.repeat rot h p) p && Nat.beq (Nat.repeat rot h x) (x ^^^ 65535)

/-- Follows two adjacent diagonals `p`, `q` for `f` diagonals and ends at `e`. -/
def go (e : Nat × Nat × Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, p, q, s => Nat.beq p e.1 && Nat.beq q e.2.1 && Nat.ble e.2.2 s
  | f + 1, p, q, sl => force (bif Nat.beq q 0 then par p else solve p q) fun x =>
    Nat.blt x 65536 && Nat.beq (rot x) (p ^^^ (q ||| x)) && !(Nat.beq (p ||| q) 0) &&
    bif Nat.beq q 0 then (half p x 1 || half p x 2 || half p x 4 || half p x 8) &&
      force (sl + 5) fun s => go e f q x s
    else bif Nat.beq q 65535 then force (sl + 4) fun s => go e f q x s
    else cov 16 q q (fun d => Nat.ble d (sl + 5) && force (sl + 5 - d) fun s => go e f q x s) 1

def stages : List (Nat × Nat × Nat) → Bool
  | [] => true
  | a :: l => (match l with
    | [] => true
    | b :: _ => match a, b with
      | (p, q, s), (p', q', s') => go (p', q', s') 1000 p q s) && stages l

set_option maxRecDepth 100000 in
theorem check0 : stages ((65535, 65535, 4) :: marks0) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check1 : stages ((23298, 59560, 4942) :: marks1) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check2 : stages ((29217, 63515, 9664) :: marks2) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check3 : stages ((11541, 45411, 14445) :: marks3) = true := by decide +kernel

theorem cov_sound {q : Nat} {k : Nat → Bool} : ∀ (f qq m d : Nat), cov f qq m k d = true →
    qq < 65536 → 1 ≤ d → (∀ t, bit m t = true → ∃ j, j < d ∧ bit q (t + j) = true) →
    (∀ t, bit qq t = bit q (t + (d - 1))) →
    ∃ D, 1 ≤ D ∧ (∀ t, ∃ j, j < D ∧ bit q (t + j) = true) ∧ k D = true
  | 0, _, _, _, h, _, _, _, _ => by simp [cov] at h
  | f + 1, qq, m, d, h, hq, hd, hm, hqq => by
    rw [cov, force_eq, force_eq] at h
    have hm' : ∀ t, bit (m ||| rot qq) t = true → ∃ j, j < d + 1 ∧ bit q (t + j) = true := by
      intro t ht
      rw [bit_or, Bool.or_eq_true] at ht
      rcases ht with ht | ht
      · obtain ⟨j, h1, h2⟩ := hm t ht
        exact ⟨j, by omega, h2⟩
      · rw [rot_bit hq, hqq] at ht
        exact ⟨d, by omega, by rwa [show t + 1 + (d - 1) = t + d by omega] at ht⟩
    cases hb : Nat.beq (m ||| rot qq) 65535
    · rw [hb] at h
      exact cov_sound f _ _ _ h (rot_lt hq) (by omega) hm' fun t => by
        rw [rot_bit hq, hqq]; congr 1; omega
    · rw [hb] at h
      have e := Nat.eq_of_beq_eq_true hb
      rw [e] at hm'
      exact ⟨d + 1, by omega, fun t => hm' t (bit_full t), h⟩

/-! ### The left diagonals settle -/

/-- `F s k` is the cell at time `s` and at distance `k` from the left edge. -/
structure Edge (F : Nat → Nat → Bool) : Prop where
  zero : ∀ s, F s 0 = true
  one : ∀ s, F (s + 1) 1 = true
  step : ∀ s k, F (s + 1) (k + 2) = xor (F s k) (F s (k + 1) || F s (k + 2))

/-- From time `T` on, the diagonals `k` and `k + 1` repeat the words `p` and `q`. -/
def Settled (F : Nat → Nat → Bool) (k p q T : Nat) : Prop :=
  p < 65536 ∧ q < 65536 ∧ ∃ φ, ∀ s, T ≤ s → F s k = bit p (s + φ) ∧ F s (k + 1) = bit q (s + φ)

/-- The diagonals `k` and `k + 1` have period 16 from time `5 (k + 1)` on, and are not both white. -/
def Fine (F : Nat → Nat → Bool) (k : Nat) : Prop :=
  ∃ p q, p ||| q ≠ 0 ∧ Settled F k p q (5 * (k + 1))

theorem next_word {p q x : Nat} (hx : x < 65536) (h : rot x = p ^^^ (q ||| x)) (t : Nat) :
    bit x (t + 1) = xor (bit p t) (bit q t || bit x t) := by
  rw [← rot_bit hx, h, bit_xor, bit_or]

theorem step_black {F : Nat → Nat → Bool} (hF : Edge F) {k p q T x d : Nat}
    (hs : Settled F k p q T) (hx : x < 65536) (h : rot x = p ^^^ (q ||| x))
    (hd : ∀ t, ∃ j, j < d ∧ bit q (t + j) = true) : Settled F (k + 1) q x (T + d) := by
  obtain ⟨_, hq, φ, hφ⟩ := hs
  refine ⟨hq, hx, φ, fun s hs => ⟨(hφ s (by omega)).2, ?_⟩⟩
  obtain ⟨j, hj, hb⟩ := hd (T + φ)
  have key : ∀ r, F (T + j + 1 + r) (k + 2) = bit x (T + j + 1 + r + φ) := by
    intro r
    induction r with
    | zero =>
      have a := hφ (T + j) (by omega)
      rw [Nat.add_zero, hF.step, a.1, a.2, show T + j + 1 + φ = T + j + φ + 1 by omega,
        next_word hx h, show T + j + φ = T + φ + j by omega, hb]
      simp
    | succ r ih =>
      have a := hφ (T + j + 1 + r) (by omega)
      rw [show T + j + 1 + (r + 1) = T + j + 1 + r + 1 by omega, hF.step, a.1, a.2, ih,
        show T + j + 1 + r + 1 + φ = T + j + 1 + r + φ + 1 by omega, next_word hx h]
  have := key (s - (T + j + 1))
  rwa [show T + j + 1 + (s - (T + j + 1)) = s by omega] at this

theorem step_white {F : Nat → Nat → Bool} (hF : Edge F) {k p T x h : Nat}
    (hs : Settled F k p 0 T) (hx : x < 65536) (hr : rot x = p ^^^ (0 ||| x))
    (hh : half p x h = true) : Settled F (k + 1) 0 x T := by
  obtain ⟨hp, hq, φ, hφ⟩ := hs
  rw [half, Bool.and_eq_true] at hh
  have hp2 := (rots_bit hp h).2
  have hx2 := (rots_bit hx h).2
  rw [Nat.eq_of_beq_eq_true hh.1] at hp2
  rw [Nat.eq_of_beq_eq_true hh.2] at hx2
  have h0 : ∀ t, bit 0 t = false := fun t => Nat.zero_testBit _
  have key : ∀ ψ, (∀ s, T ≤ s → F s k = bit p (s + ψ)) → F T (k + 2) = bit x (T + ψ) →
      Settled F (k + 1) 0 x T := by
    intro ψ h1 h2
    have : ∀ r, F (T + r) (k + 2) = bit x (T + r + ψ) := by
      intro r
      induction r with
      | zero => exact h2
      | succ r ih =>
        rw [show T + (r + 1) = T + r + 1 by omega, hF.step, h1 _ (by omega),
          (hφ (T + r) (by omega)).2, h0, ih, show T + r + 1 + ψ = T + r + ψ + 1 by omega,
          next_word hx hr, h0]
    refine ⟨hq, hx, ψ, fun s hs => ⟨?_, ?_⟩⟩
    · rw [(hφ s hs).2, h0, h0]
    · have := this (s - T)
      rwa [show T + (s - T) = s by omega] at this
  by_cases hc : F T (k + 2) = bit x (T + φ)
  · exact key φ (fun s hs => (hφ s hs).1) hc
  · refine key (φ + h) (fun s hs => ?_) ?_
    · rw [(hφ s hs).1, hp2, show s + φ + h = s + (φ + h) by omega]
    · rw [show T + (φ + h) = T + φ + h by omega, ← hx2, bit_xor, bit_full]
      cases h3 : F T (k + 2) <;> cases h4 : bit x (T + φ) <;>
        first | rfl | exact absurd (h3.trans h4.symm) hc

theorem go_sound {F : Nat → Nat → Bool} (hF : Edge F) {e : Nat × Nat × Nat} :
    ∀ (f k p q sl T : Nat), go e f p q sl = true → Settled F k p q T → T + sl ≤ 5 * (k + 1) →
    (∀ j, k ≤ j → j < k + f → Fine F j) ∧
      ∃ T', Settled F (k + f) e.1 e.2.1 T' ∧ T' + e.2.2 ≤ 5 * (k + f + 1)
  | 0, k, p, q, sl, T, h, hs, hT => by
    simp only [go, Bool.and_eq_true] at h
    refine ⟨fun j h1 h2 => by omega, T, ?_, ?_⟩
    · rw [← Nat.eq_of_beq_eq_true h.1.1, ← Nat.eq_of_beq_eq_true h.1.2]; exact hs
    · have := Nat.le_of_ble_eq_true h.2
      omega
  | f + 1, k, p, q, sl, T, h, hs, hT => by
    rw [go, force_eq] at h
    generalize (bif Nat.beq q 0 then par p else solve p q) = x at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have hx : x < 65536 := Nat.le_of_ble_eq_true h1
    have hr := Nat.eq_of_beq_eq_true h2
    have hne : p ||| q ≠ 0 := fun h0 => by rw [h0] at h3; simp at h3
    have hfine : Fine F k := by
      obtain ⟨a, b, φ, c⟩ := hs
      exact ⟨p, q, hne, a, b, φ, fun s hs => c s (by omega)⟩
    have rest : ∀ sl' T', go e f q x sl' = true → Settled F (k + 1) q x T' →
        T' + sl' ≤ 5 * (k + 1 + 1) → (∀ j, k ≤ j → j < k + (f + 1) → Fine F j) ∧
        ∃ T', Settled F (k + (f + 1)) e.1 e.2.1 T' ∧ T' + e.2.2 ≤ 5 * (k + (f + 1) + 1) := by
      intro sl' T' g1 g2 g3
      have := go_sound hF f (k + 1) q x sl' T' g1 g2 g3
      rw [show k + 1 + f = k + (f + 1) by omega] at this
      refine ⟨fun j j1 j2 => ?_, this.2⟩
      rcases Nat.eq_or_lt_of_le j1 with h | h
      · exact h ▸ hfine
      · exact this.1 j h j2
    cases hq : Nat.beq q 0
    · rw [hq] at h4
      cases hq2 : Nat.beq q 65535
      · rw [hq2] at h4
        obtain ⟨D, d1, d2, d3⟩ := cov_sound (q := q) 16 q q 1 h4 hs.2.1 (by omega)
          (fun t ht => ⟨0, by omega, ht⟩) (fun t => rfl)
        rw [Bool.and_eq_true, force_eq] at d3
        have := Nat.le_of_ble_eq_true d3.1
        exact rest _ _ d3.2 (step_black hF hs hx hr d2) (by omega)
      · rw [hq2] at h4
        have h4 : force (sl + 4) (fun s => go e f q x s) = true := h4
        rw [force_eq] at h4
        exact rest _ _ h4 (step_black hF hs hx hr (d := 1) fun t => ⟨0, by omega, by
          rw [Nat.eq_of_beq_eq_true hq2]; exact bit_full _⟩) (by omega)
    · rw [hq] at h4
      have h4 : ((half p x 1 || half p x 2 || half p x 4 || half p x 8) &&
        force (sl + 5) fun s => go e f q x s) = true := h4
      rw [Bool.and_eq_true, force_eq] at h4
      have q0 := Nat.eq_of_beq_eq_true hq
      subst q0
      have : Settled F (k + 1) 0 x T := by
        have h5 := h4.1
        simp only [Bool.or_eq_true] at h5
        rcases h5 with ((h5 | h5) | h5) | h5 <;> exact step_white hF hs hx hr h5
      exact rest _ _ h4.2 this (by omega)

theorem stages_sound {F : Nat → Nat → Bool} (hF : Edge F) : ∀ (l : List (Nat × Nat × Nat))
    (a : Nat × Nat × Nat) (k T : Nat), stages (a :: l) = true → Settled F k a.1 a.2.1 T →
    T + a.2.2 ≤ 5 * (k + 1) → (∀ j, k ≤ j → j < k + 1000 * l.length → Fine F j) ∧
      ∃ T', Settled F (k + 1000 * l.length) (l.getLastD a).1 (l.getLastD a).2.1 T' ∧
        T' + (l.getLastD a).2.2 ≤ 5 * (k + 1000 * l.length + 1)
  | [], _, _, T, _, hs, hT => ⟨fun j h1 h2 => by simp at h2; omega, T, hs, hT⟩
  | b :: l, a, k, T, h, hs, hT => by
    rw [stages, Bool.and_eq_true] at h
    obtain ⟨g1, T', g2, g3⟩ := go_sound hF 1000 k a.1 a.2.1 a.2.2 T h.1 hs hT
    have ih := stages_sound hF l b (k + 1000) T' h.2 g2 g3
    rw [show k + 1000 + 1000 * l.length = k + 1000 * (b :: l).length by
      simp only [List.length_cons]; omega] at ih
    refine ⟨fun j h1 h2 => ?_, ?_⟩
    · rcases Nat.lt_or_ge j (k + 1000) with h3 | h3
      · exact g1 j h1 h3
      · exact ih.1 j h3 h2
    · rw [List.getLastD_cons]; exact ih.2

/-- **The left diagonals settle.** For every start with a leftmost black cell, the first 52000 left
diagonals have period 16, diagonal `k` from time `5k + 5` on, and no two adjacent ones are white. -/
theorem fine {F : Nat → Nat → Bool} (hF : Edge F) {j : Nat} (hj : j < 52000) : Fine F j := by
  have h0 : Settled F 0 65535 65535 1 := ⟨by omega, by omega, 0, fun s hs => by
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    rw [bit_full]; exact ⟨hF.zero _, hF.one _⟩⟩
  obtain ⟨a0, T0, b0, d0⟩ := stages_sound hF _ _ 0 1 check0 h0 (by simp)
  obtain ⟨a1, T1, b1, d1⟩ := stages_sound hF _ _ 13000 T0 check1 b0 d0
  obtain ⟨a2, T2, b2, d2⟩ := stages_sound hF _ _ 26000 T1 check2 b1 d1
  obtain ⟨a3, _⟩ := stages_sound hF _ _ 39000 T2 check3 b2 d2
  have l0 : marks0.length = 13 := rfl
  have l1 : marks1.length = 13 := rfl
  have l2 : marks2.length = 13 := rfl
  have l3 : marks3.length = 13 := rfl
  rw [l0] at a0; rw [l1] at a1; rw [l2] at a2; rw [l3] at a3
  rcases Nat.lt_or_ge j 13000 with h | h
  · exact a0 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 26000 with h | h
  · exact a1 j (by omega) (by omega)
  rcases Nat.lt_or_ge j 39000 with h | h
  · exact a2 j (by omega) (by omega)
  · exact a3 j (by omega) (by omega)

/-- **No wide white gap.** Behind the edge, every 34 consecutive cells have a black one. -/
theorem no_gap {F : Nat → Nat → Bool} (hF : Edge F) {m s : Nat} (hm : m < 51960)
    (hs : 5 * m + 165 ≤ s) : ∃ κ, κ < 34 ∧ F s (m + κ) = true := by
  refine Classical.byContradiction fun hne => ?_
  have h0 : ∀ κ, κ < 34 → F s (m + κ) = false := fun κ hκ => by
    cases h : F s (m + κ)
    · rfl
    · exact absurd ⟨κ, hκ, h⟩ hne
  have tri : ∀ σ κ, 2 * σ ≤ κ → κ < 34 → F (s + σ) (m + κ) = false := by
    intro σ
    induction σ with
    | zero => intro κ _ h; exact h0 κ h
    | succ σ ih =>
      intro κ h1 h2
      obtain ⟨c, rfl⟩ : ∃ c, κ = c + 2 := ⟨κ - 2, by omega⟩
      have a := ih c (by omega) (by omega)
      have b := ih (c + 1) (by omega) (by omega)
      have d := ih (c + 2) (by omega) (by omega)
      show F (s + σ + 1) (m + c + 2) = false
      rw [hF.step, a, show m + c + 1 = m + (c + 1) by omega, b,
        show m + c + 2 = m + (c + 2) by omega, d]; rfl
  obtain ⟨p, q, hpq, hp, hq, φ, hφ⟩ := fine hF (j := m + 32) (by omega)
  have all : ∀ t, t < 16 → bit p t = false ∧ bit q t = false := by
    intro t ht
    obtain ⟨σ, h1, h2⟩ : ∃ σ, σ < 16 ∧ (s + σ + φ) % 16 = t % 16 :=
      ⟨(t + 16 - (s + φ) % 16) % 16, Nat.mod_lt _ (by omega), by omega⟩
    have a := hφ (s + σ) (by omega)
    rw [tri σ 32 (by omega) (by omega), show m + 32 + 1 = m + 33 by omega,
      tri σ 33 (by omega) (by omega)] at a
    unfold bit at a ⊢
    rw [h2] at a
    exact ⟨a.1.symm, a.2.symm⟩
  apply hpq
  rw [bit_zero hp fun t ht => (all t ht).1, bit_zero hq fun t ht => (all t ht).2]; rfl

theorem edge_of {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) :
    Edge fun s k => evol x s (lo - (s : Int) + (k : Int)) where
  zero s := by simpa using evol_left_edge hlo hzero s
  one s := by
    have a := evol_eq_false_of_lt hzero s (lo - s - 1) (by omega)
    have b := evol_left_edge hlo hzero s
    show rule (evol x s (lo - ((s + 1 : Nat) : Int) + ((1 : Nat) : Int) - 1))
      (evol x s (lo - ((s + 1 : Nat) : Int) + ((1 : Nat) : Int)))
      (evol x s (lo - ((s + 1 : Nat) : Int) + ((1 : Nat) : Int) + 1)) = true
    rw [show lo - ((s + 1 : Nat) : Int) + ((1 : Nat) : Int) - 1 = lo - s - 1 by omega,
      show lo - ((s + 1 : Nat) : Int) + ((1 : Nat) : Int) = lo - s by omega, a, b]; rfl
  step s k := by
    show rule (evol x s (lo - ((s + 1 : Nat) : Int) + ((k + 2 : Nat) : Int) - 1))
      (evol x s (lo - ((s + 1 : Nat) : Int) + ((k + 2 : Nat) : Int)))
      (evol x s (lo - ((s + 1 : Nat) : Int) + ((k + 2 : Nat) : Int) + 1)) = _
    rw [show lo - ((s + 1 : Nat) : Int) + ((k + 2 : Nat) : Int) - 1 = lo - s + (k : Int) by omega,
      show lo - ((s + 1 : Nat) : Int) + ((k + 2 : Nat) : Int) = lo - s + ((k + 1 : Nat) : Int) by
        omega,
      show lo - (s : Int) + ((k + 1 : Nat) : Int) + 1 = lo - s + ((k + 2 : Nat) : Int) by omega]
    rfl

/-- **No wide white gap near the left edge**, for every configuration with a leftmost black cell:
at every time `s ≥ 5m + 165` one of the cells at distance `m, …, m + 33` from the edge is black. -/
theorem edge_gap {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) {m s : Nat} (hm : m < 51960) (hs : 5 * m + 165 ≤ s) :
    ∃ κ : Nat, κ < 34 ∧ evol x s (lo - (s : Int) + ((m + κ : Nat) : Int)) = true :=
  no_gap (edge_of hlo hzero) hm hs

/-! ### Every depth -/

/-- Two adjacent white diagonals for more than `j` ticks reach the edge, which is black. -/
theorem push {F : Nat → Nat → Bool} (hF : Edge F) : ∀ (j a n : Nat), j < n →
    (∀ t, a ≤ t → t < a + n → F t j = false ∧ F t (j + 1) = false) → False
  | 0, a, n, h, hw => by
    have := (hw a (by omega) (by omega)).1
    rw [hF.zero] at this; exact absurd this (by decide)
  | j + 1, a, n, h, hw => push hF j a (n - 1) (by omega) fun t h1 h2 => by
    have a1 := hw t h1 (by omega)
    have a2 := (hw (t + 1) (by omega) (by omega)).2
    have e := hF.step t j
    rw [show j + 1 + 1 = j + 2 by omega] at a1 a2
    rw [a2, a1.1, a1.2] at e
    refine ⟨?_, a1.1⟩
    cases h3 : F t j
    · rfl
    · rw [h3] at e; exact absurd e (by decide)

/-- Diagonal `k` has period `P` from time `T` on. -/
def Per (F : Nat → Nat → Bool) (k T P : Nat) : Prop := ∀ s, T ≤ s → F (s + P) k = F s k

theorem Per.black {F : Nat → Nat → Bool} (hF : Edge F) {k T P : Nat} (hP : 0 < P)
    (h0 : Per F k T P) (h1 : Per F (k + 1) T P) {A : Nat} (hA : T ≤ A) (hb : F A (k + 1) = true) :
    Per F (k + 2) (T + P) P :=
  Rule30AgedLeftDiagonals.reset_first_period (x := fun s => F s (k + 2)) (l := fun s => F s k)
    (g := fun s => F s (k + 1)) (fun t => hF.step t k) h0 h1 hP hA hb

/-- The period at most doubles from one diagonal to the next. -/
theorem Per.double {F : Nat → Nat → Bool} (hF : Edge F) {k T P : Nat} (hP : 0 < P)
    (h0 : Per F k T P) (h1 : Per F (k + 1) T P) : Per F (k + 2) (T + P) (2 * P) := by
  by_cases hb : ∃ A, T ≤ A ∧ F A (k + 1) = true
  · obtain ⟨A, hA, hb⟩ := hb
    have h := Per.black hF hP h0 h1 hA hb
    intro s hs
    rw [show s + 2 * P = s + P + P by omega, h _ (by omega), h _ hs]
  · have hw : ∀ s, T ≤ s → F s (k + 1) = false := fun s hs => by
      cases h : F s (k + 1)
      · rfl
      · exact absurd ⟨s, hs, h⟩ hb
    have st : ∀ s, T ≤ s → F (s + 1) (k + 2) = xor (F s k) (F s (k + 2)) := fun s hs => by
      rw [hF.step, hw s hs, Bool.false_or]
    have d : ∀ r, xor (F (T + r + P) (k + 2)) (F (T + r) (k + 2)) =
        xor (F (T + P) (k + 2)) (F T (k + 2)) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih =>
        rw [← ih, show T + (r + 1) + P = T + r + P + 1 by omega, show T + (r + 1) = T + r + 1 by omega,
          st _ (by omega), st _ (by omega), h0 _ (by omega)]
        cases F (T + r) k <;> cases F (T + r + P) (k + 2) <;> cases F (T + r) (k + 2) <;> rfl
    intro s hs
    obtain ⟨r, rfl⟩ : ∃ r, s = T + r := ⟨s - T, by omega⟩
    have a := d r
    have b := d (r + P)
    rw [← a, ← Nat.add_assoc, show T + r + P + P = T + r + 2 * P by omega] at b
    revert b
    cases F (T + r + 2 * P) (k + 2) <;> cases F (T + r + P) (k + 2) <;> cases F (T + r) (k + 2) <;>
      simp

/-- **White rows are shorter than two periods.** If two adjacent diagonals `k`, `k + 1` have period
`P` from time `T` on, then at late times one of the next `2P + 2` cells is black. The period cannot
double inside a white row: it doubles only behind a white diagonal, and then the second diagonal
after that one is black for ever. -/
theorem black_of_period {F : Nat → Nat → Bool} (hF : Edge F) {k T P s : Nat} (hP : 0 < P)
    (h0 : Per F k T P) (h1 : Per F (k + 1) T P) (hs : T + 2 * P * P + k + 2 * P + 6 ≤ s) :
    ∃ κ, κ < 2 * P + 2 ∧ F s (k + 1 + κ) = true := by
  refine Classical.byContradiction fun hne => ?_
  have hw : ∀ κ, κ < 2 * P + 2 → F s (k + 1 + κ) = false := fun κ hκ => by
    cases h : F s (k + 1 + κ)
    · rfl
    · exact absurd ⟨κ, hκ, h⟩ hne
  have tri : ∀ σ κ, 2 * σ ≤ κ → κ < 2 * P + 2 → F (s + σ) (k + 1 + κ) = false := by
    intro σ
    induction σ with
    | zero => intro κ _ h; exact hw κ h
    | succ σ ih =>
      intro κ h1 h2
      obtain ⟨c, rfl⟩ : ∃ c, κ = c + 2 := ⟨κ - 2, by omega⟩
      have a := ih c (by omega) (by omega)
      have b := ih (c + 1) (by omega) (by omega)
      have d := ih (c + 2) (by omega) (by omega)
      show F (s + σ + 1) (k + 1 + c + 2) = false
      rw [hF.step, a, show k + 1 + c + 1 = k + 1 + (c + 1) by omega, b,
        show k + 1 + c + 2 = k + 1 + (c + 2) by omega, d]; rfl
  have clock : ∀ κ, κ ≤ 2 * P →
      Per F (k + κ) (T + κ * P) P ∧ Per F (k + κ + 1) (T + κ * P) P := by
    intro κ
    induction κ with
    | zero => intro _; simpa using ⟨h0, h1⟩
    | succ κ ih =>
      intro hκ
      obtain ⟨a, b⟩ := ih (by omega)
      have hm : (κ + 1) * P = κ * P + P := Nat.succ_mul κ P
      have hle : (κ + 1) * P ≤ 2 * P * P := Nat.mul_le_mul_right P hκ
      have hblack : ∃ A, T + κ * P ≤ A ∧ F A (k + κ + 1) = true := by
        refine Classical.byContradiction fun hno => ?_
        have w1 : ∀ t, T + κ * P ≤ t → F t (k + κ + 1) = false := fun t ht => by
          cases h : F t (k + κ + 1)
          · rfl
          · exact absurd ⟨t, ht, h⟩ hno
        have w2 : ∀ t, T + κ * P ≤ t → t < s → F t (k + κ + 2) = false := fun t ht hts => by
          cases h : F t (k + κ + 2)
          · rfl
          · have stay : ∀ r, F (t + 1 + r) (k + κ + 3) = true := by
              intro r
              induction r with
              | zero =>
                show F (t + 1) (k + κ + 1 + 2) = true
                rw [hF.step, w1 t ht, show k + κ + 1 + 1 = k + κ + 2 by omega, h]; rfl
              | succ r ihr =>
                show F (t + 1 + r + 1) (k + κ + 1 + 2) = true
                rw [hF.step, w1 _ (by omega), show k + κ + 1 + 2 = k + κ + 3 by omega, ihr,
                  Bool.or_true]; rfl
            have := stay (s - (t + 1))
            rw [show t + 1 + (s - (t + 1)) = s by omega,
              show k + κ + 3 = k + 1 + (κ + 2) by omega, hw _ (by omega)] at this
            exact absurd this (by decide)
        exact push hF (k + κ + 1) (T + κ * P) (k + κ + 2) (by omega) fun t t1 t2 =>
          ⟨w1 t t1, w2 t t1 (by omega)⟩
      obtain ⟨A, hA, hb⟩ := hblack
      have c := Per.black hF hP a b hA hb
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · rw [show k + (κ + 1) = k + κ + 1 by omega]; exact b t (by omega)
      · rw [show k + (κ + 1) + 1 = k + κ + 2 by omega]; exact c t (by omega)
  obtain ⟨a, b⟩ := clock (2 * P) (Nat.le_refl _)
  have mul : ∀ {j : Nat}, Per F j (T + 2 * P * P) P → ∀ c t, T + 2 * P * P ≤ t →
      F (t + c * P) j = F t j := fun h c t ht => by
    induction c with
    | zero => simp
    | succ c ih => rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]
  refine push hF (k + 2 * P) s (k + 2 * P + 1) (by omega) fun t t1 _ => ?_
  have e := Nat.div_add_mod (t - s) P
  have l := Nat.mod_lt (t - s) hP
  rw [Nat.mul_comm] at e
  have ht : t = s + (t - s) % P + (t - s) / P * P := by omega
  constructor
  · rw [ht, mul a _ _ (by omega), show k + 2 * P = k + 1 + (2 * P - 1) by omega]
    exact tri _ _ (by omega) (by omega)
  · rw [ht, mul b _ _ (by omega), show k + 2 * P + 1 = k + 1 + 2 * P by omega]
    exact tri _ _ (by omega) (by omega)

/-- Beyond the checked depth the period at most doubles with every diagonal. -/
theorem ladder {F : Nat → Nat → Bool} (hF : Edge F) : ∀ e,
    Per F (51978 + e) (259900 + 2 ^ (4 + e)) (2 ^ (4 + e)) ∧
      Per F (51978 + e + 1) (259900 + 2 ^ (4 + e)) (2 ^ (4 + e))
  | 0 => by
    obtain ⟨p, q, _, _, _, φ, h⟩ := fine hF (j := 51978) (by omega)
    constructor <;> intro s hs <;> have a := h s (by omega) <;>
      have b := h (s + 16) (by omega)
    · show F (s + 16) 51978 = F s 51978
      rw [a.1, b.1]; unfold bit; rw [show (s + 16 + φ) % 16 = (s + φ) % 16 by omega]
    · show F (s + 16) 51979 = F s 51979
      rw [a.2, b.2]; unfold bit; rw [show (s + 16 + φ) % 16 = (s + φ) % 16 by omega]
  | e + 1 => by
    obtain ⟨a, b⟩ := ladder hF e
    have hp : 2 ^ (4 + (e + 1)) = 2 * 2 ^ (4 + e) := by
      rw [show 4 + (e + 1) = 4 + e + 1 by omega, Nat.pow_succ]; omega
    have c := Per.double hF (Nat.two_pow_pos _) a b
    rw [hp]
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · rw [show 51978 + (e + 1) = 51978 + e + 1 by omega,
        show s + 2 * 2 ^ (4 + e) = s + 2 ^ (4 + e) + 2 ^ (4 + e) by omega, b _ (by omega),
        b _ (by omega)]
    · rw [show 51978 + (e + 1) + 1 = 51978 + e + 2 by omega]; exact c s (by omega)

/-- The white run that is enough for blocks of `n` cells. The exponent is a difference of natural
numbers: for `n ≤ 2597` it is zero. -/
def enough (n : Nat) : Nat := 100 * n + 255 + 2 ^ (40 * n - 103900)

theorem enough_ge (n : Nat) : 100 * n + 255 ≤ enough n := Nat.le_add_right _ _

/-- **A black cell near the edge, at every depth.** -/
theorem edge_black {F : Nat → Nat → Bool} (hF : Edge F) {n m s : Nat} (hm : m ≤ 20 * n + 18)
    (hs : enough n ≤ s) : ∃ d, m ≤ d ∧ d + 40 * n + 60 ≤ enough n ∧ F s d = true := by
  unfold enough at hs ⊢
  have hpos := Nat.two_pow_pos (40 * n - 103900)
  rcases Nat.lt_or_ge n 2598 with h | h
  · obtain ⟨κ, h1, h2⟩ := no_gap hF (m := m) (s := s) (by omega) (by omega)
    exact ⟨m + κ, by omega, by omega, h2⟩
  · obtain ⟨e, he⟩ : ∃ e, 20 * n + 18 = 51978 + e := ⟨20 * n + 18 - 51978, by omega⟩
    obtain ⟨a, b⟩ := ladder hF e
    have h1 : 2 ^ (4 + e) * 2 ^ (4 + e) * 1024 ≤ 2 ^ (40 * n - 103900) := by
      rw [show 1024 = 2 ^ 10 from rfl, ← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h16 : 16 ≤ 2 ^ (4 + e) :=
      Nat.le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 16 * 2 ^ (4 + e) ≤ 2 ^ (4 + e) * 2 ^ (4 + e) := Nat.mul_le_mul_right _ h16
    have h3 : 2 * 2 ^ (4 + e) * 2 ^ (4 + e) = 2 * (2 ^ (4 + e) * 2 ^ (4 + e)) := Nat.mul_assoc ..
    obtain ⟨κ, k1, k2⟩ := black_of_period hF (Nat.two_pow_pos _) a b (s := s) (by omega)
    exact ⟨51978 + e + 1 + κ, by omega, by omega, k2⟩

/-! ### Beside a white run -/

/-- **Stripes pass a block.** A block of at most `n` ticks and a white run of at least `10n + 11`
ticks take stripes to stripes. -/
theorem stripes_next {x : Int → Bool} {i : Int} {t n l q : Nat} (h : Stripes x i t (2 * n + 3))
    (hl : l ≤ n) (hq : 10 * n + 11 ≤ q) (h0 : ∀ s, s < q → evol x (t + l + s) i = false) :
    Stripes x i (t + l + q) (2 * n + 3) := by
  rcases lock_or_white (W := n + 2) (h := n + 1) (by omega) h0 with h1 | h1
  · rwa [show 2 * (n + 1) + 1 = 2 * n + 3 by omega] at h1
  · exfalso
    obtain ⟨d, hd1, hd2, hd3⟩ := pick n (p := 1) (by decide)
    have a := Str.keep (p := 1) (by decide) h l d (by omega) (by omega)
    have b := h1 (d - 1) (by omega)
    rw [show d - 1 + 1 = d by omega, a, hd3] at b
    exact absurd b (by decide)

/-! ### Two white triangles -/

/-- A white column with white cells to its right: the triangle. -/
theorem cone {x : Int → Bool} {i : Int} {t q W : Nat}
    (h0 : ∀ s, s < q → evol x (t + s) i = false)
    (h1 : ∀ p : Nat, 1 ≤ p → p ≤ W → evol x t (i + (p : Int)) = false) :
    ∀ s, s ≤ q → ∀ p : Nat, 1 ≤ p → p + s ≤ W → evol x (t + s) (i + (p : Int)) = false := by
  intro s
  induction s with
  | zero => intro _ p h2 h3; exact h1 p h2 h3
  | succ s ih =>
    intro hs p h2 h3
    have a : evol x (t + s) (i + ((p - 1 : Nat) : Int)) = false := by
      rcases Nat.lt_or_ge 1 p with h4 | h4
      · exact ih (by omega) (p - 1) (by omega) (by omega)
      · rw [show p - 1 = 0 by omega]; simpa using h0 s (by omega)
    have b := ih (by omega) p h2 (by omega)
    have c := ih (by omega) (p + 1) (by omega) (by omega)
    show rule (evol x (t + s) (i + (p : Int) - 1)) (evol x (t + s) (i + (p : Int)))
      (evol x (t + s) (i + (p : Int) + 1)) = false
    rw [show i + (p : Int) - 1 = i + ((p - 1 : Nat) : Int) by omega,
      show i + (p : Int) + 1 = i + ((p + 1 : Nat) : Int) by omega, a, b, c]; rfl

/-- A black cell with white cells to its right moves to the right at speed one. -/
theorem front {x : Int → Bool} {i : Int} {t X : Nat} (hb : evol x t i = true)
    (hw : ∀ p : Nat, 1 ≤ p → p ≤ X → evol x t (i + (p : Int)) = false) :
    ∀ r, 2 * r ≤ X → evol x (t + r) (i + (r : Int)) = true ∧
      ∀ p : Nat, r < p → p + r ≤ X → evol x (t + r) (i + (p : Int)) = false := by
  intro r
  induction r with
  | zero => intro _; exact ⟨by simpa using hb, fun p h1 h2 => hw p h1 h2⟩
  | succ r ih =>
    intro hr
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨?_, fun p h3 h4 => ?_⟩
    · show rule (evol x (t + r) (i + ((r + 1 : Nat) : Int) - 1))
        (evol x (t + r) (i + ((r + 1 : Nat) : Int)))
        (evol x (t + r) (i + ((r + 1 : Nat) : Int) + 1)) = true
      rw [show i + ((r + 1 : Nat) : Int) - 1 = i + (r : Int) by omega,
        show i + ((r + 1 : Nat) : Int) + 1 = i + ((r + 2 : Nat) : Int) by omega, h1,
        h2 (r + 1) (by omega) (by omega), h2 (r + 2) (by omega) (by omega)]; rfl
    · show rule (evol x (t + r) (i + (p : Int) - 1)) (evol x (t + r) (i + (p : Int)))
        (evol x (t + r) (i + (p : Int) + 1)) = false
      rw [show i + (p : Int) - 1 = i + ((p - 1 : Nat) : Int) by omega,
        show i + (p : Int) + 1 = i + ((p + 1 : Nat) : Int) by omega,
        h2 (p - 1) (by omega) (by omega), h2 p (by omega) (by omega),
        h2 (p + 1) (by omega) (by omega)]; rfl

/-- The cells from `e` on at time `t`, with white cells to their left. -/
def cut (x : Int → Bool) (t : Nat) (e : Int) (p : Int) : Bool :=
  if p < e then false else evol x t p

/-- While the edge moves through white cells, the configuration and its cut agree from the edge on.
Afterwards they agree outside the light cone. -/
theorem cut_agrees {x : Int → Bool} {t S : Nat} {e : Int}
    (hw : ∀ s, s < S → evol x (t + s) (e - (s : Int) - 1) = false ∧
      evol x (t + s) (e - (s : Int) - 2) = false) :
    ∀ (r : Nat) (p : Int), e - (S : Int) + (r : Int) ≤ p →
      evol x (t + S + r) p = evol (cut x t e) (S + r) p := by
  have hz : ∀ p, p < e → cut x t e p = false := fun p hp => by unfold cut; rw [ite_eq_left hp]
  have first : ∀ s, s ≤ S → ∀ p : Int, e - (s : Int) ≤ p →
      evol x (t + s) p = evol (cut x t e) s p := by
    intro s
    induction s with
    | zero =>
      intro _ p hp
      show evol x t p = cut x t e p
      unfold cut; rw [ite_eq_right (by omega)]
    | succ s ih =>
      intro hs p hp
      have ih := ih (by omega)
      have hws := hw s (by omega)
      have all : ∀ p : Int, e - (s : Int) - 2 ≤ p → evol x (t + s) p = evol (cut x t e) s p := by
        intro p hp
        rcases Int.lt_or_le p (e - s) with h | h
        · rw [evol_eq_false_of_lt hz s p h]
          have : p = e - (s : Int) - 1 ∨ p = e - (s : Int) - 2 := by omega
          rcases this with rfl | rfl
          · exact hws.1
          · exact hws.2
        · exact ih p h
      show rule (evol x (t + s) (p - 1)) (evol x (t + s) p) (evol x (t + s) (p + 1)) =
        rule (evol _ s (p - 1)) (evol _ s p) (evol _ s (p + 1))
      rw [all _ (by omega), all _ (by omega), all _ (by omega)]
  intro r
  induction r with
  | zero => intro p hp; exact first S (Nat.le_refl _) p (by omega)
  | succ r ih =>
    intro p hp
    show rule (evol x (t + S + r) (p - 1)) (evol x (t + S + r) p) (evol x (t + S + r) (p + 1)) =
      rule (evol _ (S + r) (p - 1)) (evol _ (S + r) p) (evol _ (S + r) (p + 1))
    rw [ih _ (by omega), ih _ (by omega), ih _ (by omega)]

/-- **Two white triangles are impossible.** A column is white for `q` ticks from time `A` on, and
then black at least once in the next `l ≤ n` ticks. If the cells `1, …, q - 9 (n + 1)` to its right
are white at time `A`, the cells `1, …, enough n - 9 (n + 1)` are not all white at time
`A + q + l`. -/
theorem no_two_triangles {x : Int → Bool} {i : Int} {A q l n : Nat} (hl : l ≤ n)
    (hq : enough n ≤ q) (h0 : ∀ s, s < q → evol x (A + s) i = false)
    (h1 : ∀ p : Nat, 1 ≤ p → p ≤ q - 9 * (n + 1) → evol x A (i + (p : Int)) = false)
    (hb : ∃ s, s < l ∧ evol x (A + q + s) i = true)
    (h2 : ∀ p : Nat, 1 ≤ p → p ≤ enough n - 9 * (n + 1) → evol x (A + q + l) (i + (p : Int)) = false) :
    False := by
  have hen := enough_ge n
  by_cases hall : ∀ p : Nat, 1 ≤ p → p ≤ q + 3 * n + 2 → evol x A (i + (p : Int)) = false
  · -- the first black cell of the block sends a black cell to the right
    have hfirst : ∀ s, s < l → evol x (A + q + s) i = true →
        ∃ s', s' < l ∧ evol x (A + q + s') i = true ∧
          ∀ r, r < s' → evol x (A + q + r) i = false := by
      intro s
      induction s using Nat.strongRecOn with
      | _ s ih =>
        intro hs hbs
        by_cases h : ∃ r, r < s ∧ evol x (A + q + r) i = true
        · obtain ⟨r, h3, h4⟩ := h
          exact ih r h3 (by omega) h4
        · refine ⟨s, hs, hbs, fun r hr => ?_⟩
          cases h5 : evol x (A + q + r) i
          · rfl
          · exact absurd ⟨r, hr, h5⟩ h
    obtain ⟨s0, h3, h4⟩ := hb
    obtain ⟨s, hs, hbs, hbefore⟩ := hfirst s0 h3 h4
    have hc := cone (q := q + s) (fun r hr => by
      rcases Nat.lt_or_ge r q with h | h
      · exact h0 r h
      · have := hbefore (r - q) (by omega)
        rwa [show A + q + (r - q) = A + r by omega] at this) hall (q + s) (Nat.le_refl _)
    have hf := (front (X := 3 * n + 2 - s) hbs (fun p h5 h6 => by
      have := hc p h5 (by omega)
      rwa [show A + (q + s) = A + q + s by omega] at this) (l - s) (by omega)).1
    have := h2 (l - s) (by omega) (by omega)
    rw [show A + q + s + (l - s) = A + q + l by omega, this] at hf
    exact absurd hf (by decide)
  · -- the first black cell `m + 1` moves to the left as an edge
    have hex : ∀ W : Nat, (¬ ∀ p : Nat, 1 ≤ p → p ≤ W → evol x A (i + (p : Int)) = false) →
        ∃ m, m < W ∧ evol x A (i + ((m + 1 : Nat) : Int)) = true ∧
          ∀ p : Nat, 1 ≤ p → p ≤ m → evol x A (i + (p : Int)) = false := by
      intro W
      induction W with
      | zero => intro h; exact absurd (fun p h3 h4 => by omega) h
      | succ W ih =>
        intro h
        by_cases h3 : ∀ p : Nat, 1 ≤ p → p ≤ W → evol x A (i + (p : Int)) = false
        · refine ⟨W, by omega, ?_, h3⟩
          cases h4 : evol x A (i + ((W + 1 : Nat) : Int))
          · refine absurd (fun p h5 h6 => ?_) h
            rcases Nat.lt_or_ge p (W + 1) with h7 | h7
            · exact h3 p h5 (by omega)
            · rw [show p = W + 1 by omega]; exact h4
          · rfl
        · obtain ⟨m, a, b, c⟩ := ih h3
          exact ⟨m, by omega, b, c⟩
    obtain ⟨m, hm, hbm, hwm⟩ := hex _ hall
    have hm1 : q - 9 * (n + 1) ≤ m := by
      rcases Nat.lt_or_ge m (q - 9 * (n + 1)) with h | h
      · rw [h1 (m + 1) (by omega) (by omega)] at hbm; exact absurd hbm (by decide)
      · exact h
    have hcone := cone h0 hwm
    obtain ⟨S, hS1, hS2, hS3⟩ : ∃ S, S ≤ m ∧ S ≤ q ∧ (S = m ∨ S = q) := by
      rcases Nat.le_total m q with h | h
      · exact ⟨m, Nat.le_refl _, h, Or.inl rfl⟩
      · exact ⟨q, h, Nat.le_refl _, Or.inr rfl⟩
    have hag := cut_agrees (x := x) (t := A) (S := S) (e := i + ((m + 1 : Nat) : Int))
      (fun s hs => by
        constructor
        · rw [show i + ((m + 1 : Nat) : Int) - (s : Int) - 1 = i + ((m - s : Nat) : Int) by omega]
          exact hcone s (by omega) (m - s) (by omega) (by omega)
        · rw [show i + ((m + 1 : Nat) : Int) - (s : Int) - 2 = i + ((m - s - 1 : Nat) : Int) by
            omega]
          rcases Nat.lt_or_ge (s + 1) m with h | h
          · exact hcone s (by omega) (m - s - 1) (by omega) (by omega)
          · rw [show m - s - 1 = 0 by omega]; simpa using h0 s (by omega))
    obtain ⟨r, hr⟩ : ∃ r, S + r = q + l := ⟨q + l - S, by omega⟩
    have hlo : cut x A (i + ((m + 1 : Nat) : Int)) (i + ((m + 1 : Nat) : Int)) = true := by
      unfold cut; rw [ite_eq_right (by omega)]; exact hbm
    obtain ⟨d, h3, h3', h4⟩ := edge_black (edge_of hlo fun p hp => by unfold cut; rw [ite_eq_left hp])
      (n := n) (m := 2 * r) (s := q + l) (by omega) (by omega)
    have h5 := hag r (i + ((m + 1 : Nat) : Int) - ((q + l : Nat) : Int) + (d : Int)) (by omega)
    rw [hr, h4, show A + S + r = A + q + l by omega,
      show i + ((m + 1 : Nat) : Int) - ((q + l : Nat) : Int) + (d : Int) =
        i + ((m + 1 + d - (q + l) : Nat) : Int) by omega,
      h2 _ (by omega) (by omega)] at h5
    exact absurd h5 (by decide)

/-- `c` is made of blocks. Block `k` begins at time `T k` and has `l k ≤ n` free cells and then
`q k ≥ 10n + 11` white ones. -/
structure Blocks (c : Nat → Bool) (n : Nat) (T l q : Nat → Nat) : Prop where
  next : ∀ k, T (k + 1) = T k + l k + q k
  len : ∀ k, l k ≤ n
  gap : ∀ k, 10 * n + 11 ≤ q k
  white : ∀ k s, s < q k → c (T k + l k + s) = false

/-- **Two long white runs in a row force a lock**, for every right half, if the block between them
is not white. No period is used. -/
theorem lock_after_two {c : Nat → Bool} {n : Nat} {T l q : Nat → Nat} (hB : Blocks c n T l q)
    {k : Nat} (h1 : enough n ≤ q k) (h2 : enough n ≤ q (k + 1))
    (hb : ∃ s, s < l (k + 1) ∧ c (T (k + 1) + s) = true) {x : Int → Bool} {i : Int} {T0 : Nat}
    (hc : ∀ s, evol x (T0 + s) i = c s) :
    Stripes x i (T0 + T (k + 1)) (2 * n + 3) ∨ Stripes x i (T0 + T (k + 2)) (2 * n + 3) := by
  have hen := enough_ge n
  have hw : ∀ k s, s < q k → evol x (T0 + (T k + l k) + s) i = false := fun k s hs => by
    rw [Nat.add_assoc, hc]; exact hB.white k s hs
  have hn1 := hB.next k
  have hn2 := hB.next (k + 1)
  have hl := hB.len (k + 1)
  rcases lock_or_white (W := q k - 9 * (n + 1)) (h := n + 1) (by omega) (hw k) with h3 | h3
  · left
    rwa [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
      show T0 + (T k + l k) + q k = T0 + T (k + 1) by omega] at h3
  rcases lock_or_white (W := q (k + 1) - 9 * (n + 1)) (h := n + 1) (by omega) (hw (k + 1))
    with h4 | h4
  · right
    rwa [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
      show T0 + (T (k + 1) + l (k + 1)) + q (k + 1) = T0 + T (k + 2) by
        rw [show k + 2 = k + 1 + 1 from rfl]; omega] at h4
  exfalso
  obtain ⟨s, hs, hbs⟩ := hb
  refine no_two_triangles hl h1 (hw k) (fun p p1 p2 => ?_) ⟨s, hs, ?_⟩ (fun p p1 p2 => ?_)
  · have := h3 (p - 1) (by omega)
    rwa [show p - 1 + 1 = p by omega] at this
  · rw [show T0 + (T k + l k) + q k + s = T0 + (T (k + 1) + s) by omega, hc]; exact hbs
  · have := h4 (p - 1) (by omega)
    rwa [show p - 1 + 1 = p by omega, show T0 + (T (k + 1) + l (k + 1)) =
      T0 + (T k + l k) + q k + l (k + 1) by omega] at this

/-- **Mixtures of blocks.** Let `c` be periodic and made of blocks of at most `n` free cells,
each followed by at least `10n + 11` white cells. If two consecutive white runs have length at
least `enough n`, and the block between them is not white, no column of a configuration with a
leftmost black cell reads `c` from any time on. The blocks may all be different, and there may be
any number of them in a period. -/
theorem blocks_excluded {c : Nat → Bool} {P : Nat} (hP : 0 < P) (hper : ∀ t, c (t + P) = c t)
    {n : Nat} {T l q : Nat → Nat} (hB : Blocks c n T l q) {r : Nat}
    (hT : ∀ k, T (k + r) = T k + P) {k : Nat}
    (h1 : enough n ≤ q k) (h2 : enough n ≤ q (k + 1))
    (hb : ∃ s, s < l (k + 1) ∧ c (T (k + 1) + s) = true) {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) (T0 : Nat) :
    ¬ ∀ s, evol x (T0 + s) i = c s := by
  intro hc
  obtain ⟨K, hK⟩ : ∃ K, Stripes x i (T0 + T K) (2 * n + 3) := by
    rcases lock_after_two hB h1 h2 hb hc with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hw : ∀ k s, s < q k → evol x (T0 + T k + l k + s) i = false := fun k s hs => by
    rw [show T0 + T k + l k + s = T0 + (T k + l k + s) by omega, hc]; exact hB.white k s hs
  have hall : ∀ j, Stripes x i (T0 + T (K + j)) (2 * n + 3) := by
    intro j
    induction j with
    | zero => exact hK
    | succ j ih =>
      have := stripes_next ih (hB.len _) (hB.gap _) (hw (K + j))
      have e := hB.next (K + j)
      rwa [show T0 + T (K + j) + l (K + j) + q (K + j) = T0 + T (K + (j + 1)) by
        rw [show K + (j + 1) = K + j + 1 by omega]; omega] at this
  -- every later time lies in a block
  have hfind : ∀ m, ∃ j s, T K + m = T (K + j) + s ∧ s < l (K + j) + q (K + j) := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, rfl, by have := hB.gap (K + 0); omega⟩
    | succ m ih =>
      obtain ⟨j, s, e, hs⟩ := ih
      by_cases h : s + 1 < l (K + j) + q (K + j)
      · exact ⟨j, s + 1, by omega, h⟩
      · have e2 := hB.next (K + j)
        exact ⟨j + 1, 0, by rw [show K + (j + 1) = K + j + 1 by omega]; omega,
          by have := hB.gap (K + (j + 1)); omega⟩
  have hor : ∀ m, (evol x (T0 + (T K + m) + P) i || evol x (T0 + (T K + m) + P) (i + 1)) =
      (evol x (T0 + (T K + m)) i || evol x (T0 + (T K + m)) (i + 1)) := by
    intro m
    obtain ⟨j, s, e, hs⟩ := hfind m
    have h' := hall (j + r)
    rw [show K + (j + r) = K + j + r by omega, hT] at h'
    have := same_or (p := 1) (by decide) (hall j) h' (hB.len _) (q := q (K + j)) (fun s _ => by
      rw [show T0 + T (K + j) + s = T0 + (T (K + j) + s) by omega,
        show T0 + (T (K + j) + P) + s = T0 + (T (K + j) + s + P) by omega, hc, hc, hper])
      (hw (K + j)) s hs
    rw [e, show T0 + (T (K + j) + s) + P = T0 + (T (K + j) + P) + s by omega, ← this,
      Nat.add_assoc]
  have hcol : ∀ m, evol x (T0 + (T K + m) + P) i = evol x (T0 + (T K + m)) i := fun m => by
    rw [Nat.add_assoc T0, hc, hc, hper]
  refine Rule30FiniteMaskedJen.orCol_not_eventuallyPeriodic hlo hzero i
    ⟨T0 + T K, P, hP, fun t ht => ?_⟩ ⟨T0 + T K, P, hP, fun t ht => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, t = T0 + (T K + m) := ⟨t - T0 - T K, by omega⟩
    exact hcol m
  · obtain ⟨m, rfl⟩ : ∃ m, t = T0 + (T K + m) := ⟨t - T0 - T K, by omega⟩
    exact hor m

/-- **One long white run.** Let `c` have period `n + q` and not be white, and let
`q ≥ enough n` consecutive cells of `c` be white. No column of a configuration with a leftmost
black cell reads `c` from any time on. The other `n` cells are arbitrary. -/
theorem white_run_excluded {c : Nat → Bool} {n q : Nat} (hq : enough n ≤ q)
    (hper : ∀ t, c (t + (n + q)) = c t) (hne : ∃ t, c t = true) {a : Nat}
    (hrun : ∀ s, s < q → c (a + s) = false) {x : Int → Bool} {lo : Int}
    (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) (T0 : Nat) :
    ¬ ∀ s, evol x (T0 + s) i = c s := by
  have hen := enough_ge n
  have hmul : ∀ t k, c (t + k * (n + q)) = c t := fun t k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
  have hB : Blocks c n (fun k => a + q + k * (n + q)) (fun _ => n) (fun _ => q) := by
    refine ⟨fun k => ?_, fun _ => Nat.le_refl n, fun _ => by omega, fun k s hs => ?_⟩
    · show a + q + (k + 1) * (n + q) = a + q + k * (n + q) + n + q
      rw [Nat.succ_mul]; omega
    · show c (a + q + k * (n + q) + n + s) = false
      rw [show a + q + k * (n + q) + n + s = a + s + (k + 1) * (n + q) by
        rw [Nat.succ_mul]; omega, hmul]
      exact hrun s hs
  refine blocks_excluded (P := n + q) (by omega) hper hB (r := 1) (k := 0)
    (fun k => by show a + q + (k + 1) * (n + q) = _; rw [Nat.succ_mul]; omega) hq hq
    ?_ hlo hzero i T0
  -- the block is not white
  obtain ⟨t, ht⟩ := hne
  refine Classical.byContradiction fun hno => ?_
  have hz : ∀ s, s < n + q → c (a + s) = false := fun s hs => by
    by_cases h : s < q
    · exact hrun s h
    · cases hb : c (a + s)
      · rfl
      · refine absurd ⟨s - q, by show s - q < n; omega, ?_⟩ hno
        show c (a + q + (0 + 1) * (n + q) + (s - q)) = true
        rw [show a + q + (0 + 1) * (n + q) + (s - q) = a + s + 1 * (n + q) by omega, hmul]
        exact hb
  have hpos : 0 < n + q := by omega
  have haP : a ≤ a * (n + q) := Nat.le_mul_of_pos_right a hpos
  have e := Nat.div_add_mod (t + a * (n + q) - a) (n + q)
  have hlt := Nat.mod_lt (t + a * (n + q) - a) hpos
  have h1 := hz _ hlt
  rw [← hmul _ ((t + a * (n + q) - a) / (n + q))] at h1
  rw [Nat.mul_comm] at e
  rw [show a + (t + a * (n + q) - a) % (n + q) + (t + a * (n + q) - a) / (n + q) * (n + q) =
    t + a * (n + q) by omega, hmul, ht] at h1
  exact absurd h1 (by decide)

/-- **Every word with long white padding.** For every word `u` that is not
white and every `q ≥ 100 |u| + 255 + 2 ^ (40 |u| - 103900)`, no column of a configuration with a leftmost black cell
ever repeats `u 0^q`. -/
theorem padded_excluded {u : List Bool} {q : Nat} (hb : true ∈ u)
    (hq : 100 * u.length + 255 + 2 ^ (40 * u.length - 103900) ≤ q) {x : Int → Bool} {lo : Int} (hlo : x lo = true)
    (hzero : ∀ p, p < lo → x p = false) (i : Int) (T0 : Nat) :
    ¬ ∀ s, evol x (T0 + s) i =
      (u ++ List.replicate q false).getD (s % (u.length + q)) false := by
  refine white_run_excluded hq (fun t => by rw [Nat.add_mod_right]) ?_ (a := u.length)
    (fun s hs => ?_) hlo hzero i T0
  · obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hb
    refine ⟨j, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
      List.getElem?_eq_getElem hj, hjt]
    rfl
  · rw [Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), List.getElem?_replicate_of_lt (by omega)]
    rfl

/-- The center column of the single black cell. -/
theorem center_padded {u : List Bool} {q : Nat} (hb : true ∈ u)
    (hq : 100 * u.length + 255 + 2 ^ (40 * u.length - 103900) ≤ q) (T0 : Nat) :
    ¬ ∀ s, Rule30Prize.center (T0 + s) =
      (u ++ List.replicate q false).getD (s % (u.length + q)) false := fun hc =>
  padded_excluded hb hq (x := seed) (lo := 0) (by simp [seed])
    (fun p hp => by simp [seed]; omega) 0 T0 fun s => by rw [evol_seed]; exact hc s

end Rule30BlocksBeforeWhite
end Ruliology.CellularAutomata
