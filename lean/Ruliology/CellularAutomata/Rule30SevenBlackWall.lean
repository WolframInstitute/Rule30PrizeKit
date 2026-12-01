module

public import Ruliology.CellularAutomata.Rule30NineBlackWall

/-!
# Rule 30: black runs of at least nine, or of seven before a single white cell, periodic or not

`Rule30NineBlackWall` turns the class of columns whose black runs all have length at least 9 into
a statement about the left half alone. This module does the same for a larger class, with the
same law. Say a sequence `c` is *seven-black* (`Seven c`) if it starts with nine black cells and
every black run of `c` that ends either has length at least 9, or has length exactly 7 and is
followed by a single white cell. White runs after the long black runs are arbitrary, and nothing
is periodic. Every nine-black sequence is seven-black (`seven_of_nine`).

* `right_of_evol`: **the right half drops out.** If column `i` of any configuration is seven-black
  from time `t0`, then at each of its white cells column `i + 1` is white if the cell before was
  black and black otherwise, whatever the right half is. For the white cell after a run of seven
  this is the new case: column `i + 1` is white there.
* `law_of_evol`, `left_of_evol`: so `c (k + 1) = left k xor (c k || !c (k - 1))`, the law of
  `Rule30NineBlackWall`, and column `i - 1` is a function of column `i`.
* `evol_of_law`: conversely, if the left half driven by a seven-black `c` returns `c` through
  that law, then for every right half the configuration has column `0` equal to `c` for ever.
* `seven_black_column_iff`: **the equivalence.** Some configuration that is white far to the left
  has a column that is seven-black from some time on, if and only if some left start that is
  white far to the left, driven by some seven-black wall `c`, satisfies the law at every step.

**Proof.** Five cells right of the column, with the sixth free. Sets of such strips are bitmasks
of 32 bits, and each step is one `decide` over 64 cases (`StepOK`).

* Nine black steps carry every strip into `mL`, the eight strips that begin white, black
  (`nine_In`; this is `nine_black`), and `mL` is closed under black steps.
* A white step carries `mL` into `mA`, the sixteen strips that begin black, and `mA` is closed
  under white steps. So in a white run after a long black run, column `i + 1` is white at the
  first cell and black afterwards.
* `mG`, nineteen strips containing `mA`: seven black steps carry `mG` into strips that begin
  white (`seven_In`, `mem_V7`), and the white step after them leads back into `mG`.

So the strip is in `mG` after every white cell (`strip_main`, by strong induction on time: the
white cell before a run of seven is an earlier white cell). The periodic words of this class with
isolated white cells are excluded by `Rule30RunTransitions`, whose window `1^4 0 1^7` is the
one-run form of the third step; whether the class is empty is open, and nothing here decides it.

By Trevor Cappallo with Claude (Anthropic), November 2026.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30SevenBlackWall

open Rule30Jen Rule30Realization Rule30DrivenLeft Rule30NineBlackWall

/-! ### Seven-black sequences -/

/-- `c` starts with nine black cells, and a black cell followed by a white one either has eight
black cells before it, or ends a run of exactly seven and the white cell after it is single. -/
def Seven (c : Nat → Bool) : Prop :=
  (∀ s, s < 9 → c s = true) ∧
    ∀ u, c (u + 8) = true → c (u + 9) = false →
      (∀ s, s < 9 → c (u + s) = true) ∨
        (c (u + 1) = false ∧ (∀ s, 2 ≤ s → s < 9 → c (u + s) = true) ∧
          c (u + 10) = true)

theorem seven_of_nine {c : Nat → Bool} (h : Nine c) : Seven c :=
  ⟨h.1, fun u h8 h9 => Or.inl (h.2 u h8 h9)⟩

/-- Every white cell lies in a white run that starts after a black cell. -/
theorem white_start {c : Nat → Bool} (h0 : c 0 = true) : ∀ k, c k = false →
    ∃ m, 1 ≤ m ∧ m ≤ k ∧ c (m - 1) = true ∧ ∀ s, m ≤ s → s ≤ k → c s = false
  | 0, hk => by rw [h0] at hk; exact absurd hk (by decide)
  | k + 1, hk => by
    cases hc : c k with
    | true =>
      refine ⟨k + 1, by omega, Nat.le_refl _, by rw [Nat.add_sub_cancel]; exact hc,
        fun s h1 h2 => ?_⟩
      rw [show s = k + 1 by omega]; exact hk
    | false =>
      obtain ⟨m, h1, h2, h3, h4⟩ := white_start h0 k hc
      refine ⟨m, h1, by omega, h3, fun s hs1 hs2 => ?_⟩
      rcases Nat.lt_or_ge s (k + 1) with hlt | hge
      · exact h4 s hs1 (by omega)
      · rw [show s = k + 1 by omega]; exact hk

/-! ### Strips of five cells -/

/-- Membership of the strip `a1 … a5` (nearest cell first) in the set with bitmask `m`. -/
def mem (m : Nat) (a1 a2 a3 a4 a5 : Bool) : Bool :=
  m.testBit (a1.toNat + 2 * a2.toNat + 4 * a3.toNat + 8 * a4.toNat + 16 * a5.toNat)

/-- One step with the column at `b` carries the set `m` into the set `m'`, whatever the sixth
cell is. -/
def StepOK (m m' : Nat) (b : Bool) : Prop :=
  ∀ a1 a2 a3 a4 a5 z : Bool, mem m a1 a2 a3 a4 a5 = true →
    mem m' (rule b a1 a2) (rule a1 a2 a3) (rule a2 a3 a4) (rule a3 a4 a5) (rule a4 a5 z) = true

instance (m m' : Nat) (b : Bool) : Decidable (StepOK m m' b) := by
  unfold StepOK; infer_instance

/-- The five cells right of column `i` at time `T` form a strip of the set `m`. -/
def In (m : Nat) (x : Int → Bool) (T : Nat) (i : Int) : Prop :=
  mem m (evol x T (i + 1)) (evol x T (i + 2)) (evol x T (i + 3)) (evol x T (i + 4))
    (evol x T (i + 5)) = true

theorem evol_succ' (x : Int → Bool) (T : Nat) (p l r : Int) (hl : l = p - 1) (hr : r = p + 1) :
    evol x (T + 1) p = rule (evol x T l) (evol x T p) (evol x T r) := by
  subst hl hr; rfl

theorem step_In {m m' : Nat} {b : Bool} (h : StepOK m m' b) {x : Int → Bool} {T T' : Nat}
    {i : Int} (hT : T' = T + 1) (hb : evol x T i = b) (hin : In m x T i) : In m' x T' i := by
  subst hT
  have h' := h (evol x T (i + 1)) (evol x T (i + 2)) (evol x T (i + 3)) (evol x T (i + 4))
    (evol x T (i + 5)) (evol x T (i + 6)) hin
  rw [← hb] at h'
  unfold In
  rw [evol_succ' x T (i + 1) i (i + 2) (by omega) (by omega),
    evol_succ' x T (i + 2) (i + 1) (i + 3) (by omega) (by omega),
    evol_succ' x T (i + 3) (i + 2) (i + 4) (by omega) (by omega),
    evol_succ' x T (i + 4) (i + 3) (i + 5) (by omega) (by omega),
    evol_succ' x T (i + 5) (i + 4) (i + 6) (by omega) (by omega)]
  exact h'

/-! ### The sets -/

/-- Every strip. -/
def mAll : Nat := 4294967295
/-- Strips after `k` black steps from any strip, `k = 1 … 8`. -/
def mU1 : Nat := 4158125527
def mU2 : Nat := 3889685975
def mU3 : Nat := 3889685847
def mU4 : Nat := 3872908375
def mU5 : Nat := 3336029271
def mU6 : Nat := 3334980679
def mU7 : Nat := 1179075655
def mU8 : Nat := 1179010118
/-- The eight strips that begin white, black: after nine black steps. -/
def mL : Nat := 1145324612
/-- The sixteen strips that begin black. -/
def mA : Nat := 2863311530
/-- The invariant: nineteen strips, at the start of every black run after the first. -/
def mG : Nat := 2880154283
/-- Strips after `k` black steps from `mG`, `k = 1 … 7`. -/
def mV1 : Nat := 1461154071
def mV2 : Nat := 3872842966
def mV3 : Nat := 3319121237
def mV4 : Nat := 3871843399
def mV5 : Nat := 1180124247
def mV6 : Nat := 3334915142
def mV7 : Nat := 1145390149

theorem mem_all : ∀ a1 a2 a3 a4 a5 : Bool, mem mAll a1 a2 a3 a4 a5 = true := by decide
theorem mem_L : ∀ a1 a2 a3 a4 a5 : Bool, mem mL a1 a2 a3 a4 a5 = true → a1 = false := by decide
theorem mem_A : ∀ a1 a2 a3 a4 a5 : Bool, mem mA a1 a2 a3 a4 a5 = true → a1 = true := by decide
theorem mem_V7 : ∀ a1 a2 a3 a4 a5 : Bool, mem mV7 a1 a2 a3 a4 a5 = true → a1 = false := by
  decide
theorem mem_A_G : ∀ a1 a2 a3 a4 a5 : Bool, mem mA a1 a2 a3 a4 a5 = true →
    mem mG a1 a2 a3 a4 a5 = true := by decide

theorem u0 : StepOK mAll mU1 true := by decide
theorem u1 : StepOK mU1 mU2 true := by decide
theorem u2 : StepOK mU2 mU3 true := by decide
theorem u3 : StepOK mU3 mU4 true := by decide
theorem u4 : StepOK mU4 mU5 true := by decide
theorem u5 : StepOK mU5 mU6 true := by decide
theorem u6 : StepOK mU6 mU7 true := by decide
theorem u7 : StepOK mU7 mU8 true := by decide
theorem u8 : StepOK mU8 mL true := by decide
theorem l_black : StepOK mL mL true := by decide
theorem l_white : StepOK mL mA false := by decide
theorem a_white : StepOK mA mA false := by decide
theorem v0 : StepOK mG mV1 true := by decide
theorem v1 : StepOK mV1 mV2 true := by decide
theorem v2 : StepOK mV2 mV3 true := by decide
theorem v3 : StepOK mV3 mV4 true := by decide
theorem v4 : StepOK mV4 mV5 true := by decide
theorem v5 : StepOK mV5 mV6 true := by decide
theorem v6 : StepOK mV6 mV7 true := by decide
theorem v7_white : StepOK mV7 mG false := by decide

/-! ### Runs -/

/-- Nine black cells of column `i` put the strip in `mL`, whatever it was. -/
theorem nine_In (x : Int → Bool) (i : Int) (T : Nat)
    (hb : ∀ s, s < 9 → evol x (T + s) i = true) : In mL x (T + 9) i := by
  have h0 : In mAll x (T + 0) i := mem_all _ _ _ _ _
  have h1 := step_In u0 (T' := T + 1) rfl (hb 0 (by omega)) h0
  have h2 := step_In u1 (T' := T + 2) rfl (hb 1 (by omega)) h1
  have h3 := step_In u2 (T' := T + 3) rfl (hb 2 (by omega)) h2
  have h4 := step_In u3 (T' := T + 4) rfl (hb 3 (by omega)) h3
  have h5 := step_In u4 (T' := T + 5) rfl (hb 4 (by omega)) h4
  have h6 := step_In u5 (T' := T + 6) rfl (hb 5 (by omega)) h5
  have h7 := step_In u6 (T' := T + 7) rfl (hb 6 (by omega)) h6
  have h8 := step_In u7 (T' := T + 8) rfl (hb 7 (by omega)) h7
  exact step_In u8 (T' := T + 9) rfl (hb 8 (by omega)) h8

/-- Seven black cells of column `i` carry `mG` into `mV7`. -/
theorem seven_In (x : Int → Bool) (i : Int) (T : Nat) (hG : In mG x (T + 0) i)
    (hb : ∀ s, s < 7 → evol x (T + s) i = true) : In mV7 x (T + 7) i := by
  have h1 := step_In v0 (T' := T + 1) rfl (hb 0 (by omega)) hG
  have h2 := step_In v1 (T' := T + 2) rfl (hb 1 (by omega)) h1
  have h3 := step_In v2 (T' := T + 3) rfl (hb 2 (by omega)) h2
  have h4 := step_In v3 (T' := T + 4) rfl (hb 3 (by omega)) h3
  have h5 := step_In v4 (T' := T + 5) rfl (hb 4 (by omega)) h4
  have h6 := step_In v5 (T' := T + 6) rfl (hb 5 (by omega)) h5
  exact step_In v6 (T' := T + 7) rfl (hb 6 (by omega)) h6

/-- After `j + 1` white cells of column `i` from a strip of `mL`, the strip is in `mA`. -/
theorem white_In (x : Int → Bool) (i : Int) (T : Nat) (hL : In mL x T i) :
    ∀ j, (∀ s, s ≤ j → evol x (T + s) i = false) → In mA x (T + j + 1) i
  | 0, hw => step_In l_white rfl (hw 0 (Nat.le_refl 0)) hL
  | j + 1, hw =>
    step_In a_white rfl (hw (j + 1) (Nat.le_refl _))
      (white_In x i T hL j (fun s hs => hw s (by omega)))

theorem In_first {m : Nat} {x : Int → Bool} {T : Nat} {i : Int} {v : Bool}
    (hm : ∀ a1 a2 a3 a4 a5 : Bool, mem m a1 a2 a3 a4 a5 = true → a1 = v) (h : In m x T i) :
    evol x T (i + 1) = v :=
  hm _ _ _ _ _ h

theorem In_congr {m : Nat} {x : Int → Bool} {T T' : Nat} {i : Int} (hT : T = T')
    (h : In m x T i) : In m x T' i := by
  subst hT; exact h

/-! ### The strip beside a seven-black column -/

/-- If column `i` follows a seven-black `c` up to step `K`, then at every white cell `k ≤ K`
column `i + 1` is `!c (k - 1)`, and the strip is in `mG` one step later. -/
theorem strip_main (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (h : Seven c)
    (K : Nat) (hcol : ∀ t, t ≤ K → evol x (t0 + t) i = c t) :
    ∀ k, k ≤ K → c k = false →
      evol x (t0 + k) (i + 1) = !c (k - 1) ∧ In mG x (t0 + k + 1) i := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hkK hk
    obtain ⟨m, hm1, hmk, hprev, hwhite⟩ := white_start (h.1 0 (by omega)) k hk
    have hm9 : 9 ≤ m := by
      refine Nat.le_of_not_lt fun hlt => ?_
      have := hwhite m (Nat.le_refl m) hmk
      rw [h.1 m hlt] at this
      exact absurd this (by decide)
    have hcm : c (m - 9 + 9) = false := by
      rw [show m - 9 + 9 = m by omega]; exact hwhite m (Nat.le_refl m) hmk
    rcases h.2 (m - 9) (by rw [show m - 9 + 8 = m - 1 by omega]; exact hprev) hcm with h9 | h7
    · -- a long black run, then white cells `m … k`
      have hL : In mL x (t0 + m) i :=
        In_congr (show t0 + (m - 9) + 9 = t0 + m by omega)
          (nine_In x i (t0 + (m - 9)) (fun s hs => by
            rw [show t0 + (m - 9) + s = t0 + (m - 9 + s) by omega, hcol _ (by omega)]
            exact h9 s hs))
      have hA : In mA x (t0 + k + 1) i :=
        In_congr (show t0 + m + (k - m) + 1 = t0 + k + 1 by omega)
          (white_In x i (t0 + m) hL (k - m) (fun s hs => by
            rw [show t0 + m + s = t0 + (m + s) by omega, hcol _ (by omega)]
            exact hwhite (m + s) (by omega) (by omega)))
      refine ⟨?_, mem_A_G _ _ _ _ _ hA⟩
      rcases Nat.eq_or_lt_of_le hmk with heq | hlt
      · subst heq
        rw [In_first mem_L hL, hprev]; rfl
      · have hA' : In mA x (t0 + k) i :=
          In_congr (show t0 + m + (k - m - 1) + 1 = t0 + k by omega)
            (white_In x i (t0 + m) hL (k - m - 1) (fun s hs => by
              rw [show t0 + m + s = t0 + (m + s) by omega, hcol _ (by omega)]
              exact hwhite (m + s) (by omega) (by omega)))
        rw [In_first mem_A hA', hwhite (k - 1) (by omega) (by omega)]; rfl
    · -- a run of seven: the white cell is single, and the white cell before the run is earlier
      obtain ⟨hw1, hb7, hb10⟩ := h7
      have hkm : k = m := by
        refine Nat.le_antisymm ?_ hmk
        refine Nat.le_of_not_lt fun hlt => ?_
        have := hwhite (m + 1) (by omega) (by omega)
        rw [show m + 1 = m - 9 + 10 by omega, hb10] at this
        exact absurd this (by decide)
      subst hkm
      have hG := (ih (k - 9 + 1) (by omega) (by omega) hw1).2
      have hV : In mV7 x (t0 + k) i :=
        In_congr (show t0 + (k - 9 + 1) + 1 + 7 = t0 + k by omega)
          (seven_In x i (t0 + (k - 9 + 1) + 1) hG (fun s hs => by
            rw [show t0 + (k - 9 + 1) + 1 + s = t0 + (k - 9 + (s + 2)) by omega, hcol _ (by omega)]
            exact hb7 (s + 2) (by omega) (by omega)))
      refine ⟨?_, step_In v7_white rfl (by rw [hcol k hkK]; exact hk) hV⟩
      rw [In_first mem_V7 hV, hprev]; rfl

/-- **The right half drops out, with a horizon.** If column `i` follows a seven-black `c` up to
a white cell `k`, column `i + 1` there is white if the cell before was black, and black
otherwise. -/
theorem right_of_col (x : Int → Bool) (i : Int) (t0 : Nat) (c : Nat → Bool) (h : Seven c)
    (k : Nat) (hcol : ∀ t, t ≤ k → evol x (t0 + t) i = c t) (hk : c k = false) :
    evol x (t0 + k) (i + 1) = !c (k - 1) :=
  (strip_main x i t0 c h k hcol k (Nat.le_refl k) hk).1

/-! ### From a configuration to the law -/

/-- **The right half drops out.** If column `i` is seven-black from time `t0`, then at each of
its white cells column `i + 1` is white if the cell before was black, and black otherwise. -/
theorem right_of_evol (x : Int → Bool) (i : Int) (t0 : Nat)
    (h : Seven (fun k => evol x (t0 + k) i)) (k : Nat) (hk : evol x (t0 + k) i = false) :
    evol x (t0 + k) (i + 1) = !evol x (t0 + (k - 1)) i :=
  right_of_col x i t0 (fun k => evol x (t0 + k) i) h k (fun _ _ => rfl) hk

/-- **The law.** If column `i` is seven-black from time `t0`, its next cell is its left neighbour
`xor` (itself or the negation of its previous cell). -/
theorem law_of_evol (x : Int → Bool) (i : Int) (t0 : Nat)
    (h : Seven (fun k => evol x (t0 + k) i)) (k : Nat) :
    evol x (t0 + (k + 1)) i =
      xor (evol x (t0 + k) (i - 1)) (evol x (t0 + k) i || !evol x (t0 + (k - 1)) i) := by
  show rule (evol x (t0 + k) (i - 1)) (evol x (t0 + k) i) (evol x (t0 + k) (i + 1)) = _
  cases hc : evol x (t0 + k) i with
  | true => cases evol x (t0 + k) (i - 1) <;> cases evol x (t0 + k) (i + 1) <;> rfl
  | false =>
    rw [right_of_evol x i t0 h k hc]
    cases evol x (t0 + k) (i - 1) <;> cases evol x (t0 + (k - 1)) i <;> rfl

/-- **Column `i - 1` is a function of a seven-black column `i`.** -/
theorem left_of_evol (x : Int → Bool) (i : Int) (t0 : Nat)
    (h : Seven (fun k => evol x (t0 + k) i)) (k : Nat) :
    evol x (t0 + k) (i - 1) =
      xor (evol x (t0 + (k + 1)) i) (evol x (t0 + k) i || !evol x (t0 + (k - 1)) i) := by
  rw [law_of_evol x i t0 h k]
  cases evol x (t0 + k) (i - 1) <;> cases evol x (t0 + k) i <;>
    cases evol x (t0 + (k - 1)) i <;> rfl

/-! ### From the law to a configuration -/

/-- **The converse.** Let `c` be seven-black and let the left half driven by `c` from the start
`s` return `c` through the law. Then for every right half `r` the configuration `s`, `c 0`, `r`
evolves, at and left of column `0`, as that driven left half. -/
theorem evol_of_law (c : Nat → Bool) (s r : Int → Bool) (h : Seven c)
    (hlaw : ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || !c (t - 1))) :
    ∀ (t t' : Nat), t' ≤ t → ∀ p : Int, p ≤ 0 → evol (glue s (c 0) r) t' p = L c s t' p
  | 0, t', ht', p, hp => by
    have : t' = 0 := by omega
    subst this
    rcases Int.lt_or_eq_of_le hp with hlt | heq
    · rw [L_zero hlt]; show glue s (c 0) r p = s p; simp [glue, hlt]
    · subst heq; rw [L_col0]; show glue s (c 0) r 0 = c 0; simp [glue]
  | t + 1, t', ht', p, hp => by
    have ih := evol_of_law c s r h hlaw t
    rcases Nat.lt_or_ge t' (t + 1) with hlt | hge
    · exact ih t' (by omega) p hp
    · have : t' = t + 1 := by omega
      subst this
      show rule (evol (glue s (c 0) r) t (p - 1)) (evol (glue s (c 0) r) t p)
        (evol (glue s (c 0) r) t (p + 1)) = _
      rcases Int.lt_or_eq_of_le hp with hneg | hzero
      · rw [ih t (Nat.le_refl t) (p - 1) (by omega), ih t (Nat.le_refl t) p hp,
          ih t (Nat.le_refl t) (p + 1) (by omega), L_succ hneg]
      · subst hzero
        rw [ih t (Nat.le_refl t) (0 - 1) (by omega), ih t (Nat.le_refl t) 0 (by omega), L_col0,
          L_col0, hlaw t, show (0 : Int) - 1 = -1 by omega]
        cases hc : c t with
        | true => cases L c s t (-1) <;> cases evol (glue s (c 0) r) t (0 + 1) <;> rfl
        | false =>
          have key := right_of_col (glue s (c 0) r) 0 0 c h t (fun k hk => by
            rw [Nat.zero_add, ih k hk 0 (by omega), L_col0]) hc
          rw [Nat.zero_add] at key
          rw [key]
          cases L c s t (-1) <;> cases c (t - 1) <;> rfl

/-! ### The equivalence -/

/-- Some column of some configuration that is white far to the left is seven-black from some
time on. -/
def SevenBlackColumn : Prop :=
  ∃ (x : Int → Bool) (i : Int) (t0 : Nat), LeftFinite x ∧ Seven (fun k => evol x (t0 + k) i)

/-- Some left start that is white far to the left, driven by a seven-black wall `c`, returns `c`
through the law: column `-1` of the driven left half is `c (t + 1) xor (c t || !c (t - 1))`. -/
def SevenBlackWall : Prop :=
  ∃ (c : Nat → Bool) (s : Int → Bool), LeftFinite s ∧ Seven c ∧
    ∀ t, c (t + 1) = xor (L c s t (-1)) (c t || !c (t - 1))

/-- **The equivalence.** A seven-black column exists if and only if a seven-black wall with a
left half that follows it exists. -/
theorem seven_black_column_iff : SevenBlackColumn ↔ SevenBlackWall := by
  constructor
  · rintro ⟨x, i, t0, ⟨lo, hlo⟩, hN⟩
    refine ⟨fun k => evol x (t0 + k) i, fun p => evol x t0 (i + p),
      ⟨lo - t0 - i, fun p hp => ?_⟩, hN, fun t => ?_⟩
    · exact evol_white_left x lo hlo t0 (i + p) (by omega)
    · have := law_of_evol x i t0 hN t
      rw [← evol_eq_L x i t0 t (-1) (by omega), show i + (-1 : Int) = i - 1 by omega]
      exact this
  · rintro ⟨c, s, ⟨lo, hlo⟩, hN, hlaw⟩
    have hcol : ∀ k, evol (glue s (c 0) (fun _ => false)) (0 + k) 0 = c k := fun k => by
      rw [Nat.zero_add, evol_of_law c s (fun _ => false) hN hlaw k k (Nat.le_refl k) 0 (by omega),
        L_col0]
    refine ⟨glue s (c 0) (fun _ => false), 0, 0, ⟨min lo 0, fun p hp => ?_⟩, ?_⟩
    · have hp0 : p < 0 := by omega
      show glue s (c 0) (fun _ => false) p = false
      simp only [glue, hp0, ↓reduceIte]
      exact hlo p (by omega)
    · have e : (fun k => evol (glue s (c 0) (fun _ => false)) (0 + k) 0) = c := funext hcol
      rw [e]; exact hN

/-- A nine-black wall is a seven-black wall. -/
theorem wall_of_nine (h : NineBlackWall) : SevenBlackWall := by
  obtain ⟨c, s, hs, hN, hlaw⟩ := h
  exact ⟨c, s, hs, seven_of_nine hN, hlaw⟩

end Rule30SevenBlackWall
end Ruliology.CellularAutomata
