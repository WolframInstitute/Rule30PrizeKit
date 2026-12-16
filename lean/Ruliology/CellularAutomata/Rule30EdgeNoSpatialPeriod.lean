module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen

/-!
# Rule 30: the single-seed left edge is not spatially periodic on a quadratic window

Write `w t d = cell t (d - t)` for the cell at depth `d` from the moving left edge of the
single-seed evolution. For `d ≥ 2` it obeys `w (t + 1) d = w t (d - 2) xor (w t (d - 1) || w t d)`
(`w_succ`), and depths `0, 1` only see white cells beyond the edge (`w_succ0`, `w_succ1`).

* `edge_gate`: from `t = 3` on, the first eight depths alternate between `11001000` (even `t`)
  and `11011110` (odd `t`), read from the edge inward.
* `edge_no_spatial_period`: for every `D ≥ 8`, with `L = D / 2`, at every age `t ≥ L + 3` the
  first `L * D + 8` cells of the edge row (depths `0 .. L * D + 7`) are not `D`-periodic.
* `edge_gate11`: from `t = 6` on, the first eleven depths have period `4` in `t`, with the words
  `11001000111`, `11011110110`, `11001000010`, `11011110011` for `t ≡ 0, 1, 2, 3 (mod 4)`.
* `edge_no_spatial_period_small`: the same statement for `2 ≤ D ≤ 7` and `t ≥ 6`, by an explicit
  mismatch inside the first eleven depths.
* `edge_no_spatial_period_all`: every `D ≥ 2`, at every age `t ≥ D / 2 + 6`.

**Method.** If a row is `D`-periodic on a window, each copy of the eight-cell gate at depth
`m * D` forces the pair at depths `m * D - 2, m * D - 1` one step earlier to be `00`
(`reset_core`, `zeros_of_copy`, a finite check by `decide`). Two such pairs carry the periodicity
one step back on a window shorter by `D - 8` cells (`lift`), and a `00` pair one step later and
in place climbs two depths towards the edge (`climb`). After `L` steps back a `00` pair covers
depth `1`, where the gate is black: a contradiction. No time periodicity is assumed, unlike the
doubly periodic backgrounds of `Rule30EffectiveCyclicStrips.no_cyclic_strip`, and the window is
quadratic in `D`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata
namespace Rule30EdgeNoSpatialPeriod

open Rule30Jen (cell rule cell_eq_false_of_lt)

/-- The cell at depth `d` from the moving left edge at time `t`. -/
def w (t d : Nat) : Bool := cell t ((d : Int) - t)

theorem w_succ (t d : Nat) (hd : 2 ≤ d) :
    w (t + 1) d = xor (w t (d - 2)) (w t (d - 1) || w t d) := by
  have e1 : (d : Int) - ((t + 1 : Nat) : Int) - 1 = ((d - 2 : Nat) : Int) - t := by omega
  have e2 : (d : Int) - ((t + 1 : Nat) : Int) = ((d - 1 : Nat) : Int) - t := by omega
  have e3 : (d : Int) - ((t + 1 : Nat) : Int) + 1 = (d : Int) - t := by omega
  show cell (t + 1) ((d : Int) - ((t + 1 : Nat) : Int)) = _
  rw [cell, e1, e3, e2]
  rfl

theorem w_succ0 (t : Nat) : w (t + 1) 0 = w t 0 := by
  have e1 : ((0 : Nat) : Int) - ((t + 1 : Nat) : Int) - 1 < -(t : Int) := by omega
  have e2 : ((0 : Nat) : Int) - ((t + 1 : Nat) : Int) < -(t : Int) := by omega
  have e3 : ((0 : Nat) : Int) - ((t + 1 : Nat) : Int) + 1 = ((0 : Nat) : Int) - t := by omega
  show cell (t + 1) (((0 : Nat) : Int) - ((t + 1 : Nat) : Int)) = _
  rw [cell, cell_eq_false_of_lt t _ e1, cell_eq_false_of_lt t _ e2, e3]
  simp [rule, w]

theorem w_succ1 (t : Nat) : w (t + 1) 1 = (w t 0 || w t 1) := by
  have e1 : ((1 : Nat) : Int) - ((t + 1 : Nat) : Int) - 1 < -(t : Int) := by omega
  have e2 : ((1 : Nat) : Int) - ((t + 1 : Nat) : Int) = ((0 : Nat) : Int) - t := by omega
  have e3 : ((1 : Nat) : Int) - ((t + 1 : Nat) : Int) + 1 = ((1 : Nat) : Int) - t := by omega
  show cell (t + 1) (((1 : Nat) : Int) - ((t + 1 : Nat) : Int)) = _
  rw [cell, cell_eq_false_of_lt t _ e1, e3, e2]
  simp [rule, w]

/-- The two gate words, as numbers whose bit `d` is depth `d`: `11001000 ↦ 19`,
`11011110 ↦ 123`. -/
def g (e : Nat) : Nat := if e = 0 then 19 else 123

theorem gate_step : ∀ e, e < 2 → ∀ d, d < 8 → 2 ≤ d →
    xor (Nat.testBit (g e) (d - 2)) (Nat.testBit (g e) (d - 1) || Nat.testBit (g e) d) =
      Nat.testBit (g (1 - e)) d := by
  decide

theorem gate_base : ∀ d, d < 8 → w 3 d = Nat.testBit (g 1) d := by
  decide

/-- From `t = 3` on, the first eight depths of the edge row are the gate of the parity of `t`. -/
theorem edge_gate : ∀ t, 3 ≤ t → ∀ d, d < 8 → w t d = Nat.testBit (g (t % 2)) d := by
  intro t ht
  induction t with
  | zero => omega
  | succ n ih =>
    intro d hd
    by_cases hn : n = 2
    · subst hn
      exact gate_base d hd
    · have ih' := ih (by omega)
      have hpar : (n + 1) % 2 = 1 - n % 2 := by omega
      have hlt : n % 2 < 2 := Nat.mod_lt _ (by decide)
      rw [hpar]
      rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with h0 | h1 | h2
      · subst h0
        rw [w_succ0, ih' 0 (by decide)]
        rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h <;> simp [h, g] <;> decide
      · subst h1
        rw [w_succ1, ih' 0 (by decide), ih' 1 (by decide)]
        rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h <;> simp [h, g] <;> decide
      · rw [w_succ n d h2, ih' (d - 2) (by omega), ih' (d - 1) (by omega), ih' d hd]
        exact gate_step (n % 2) hlt d hd h2

theorem edge_one (t : Nat) (ht : 3 ≤ t) : w t 1 = true := by
  rw [edge_gate t ht 1 (by decide)]
  rcases (by omega : t % 2 = 0 ∨ t % 2 = 1) with h | h <;> simp [h, g] <;> decide

/-- The reset gate: either gate word, produced one step later from ten cells, forces the first
two of them to be white. -/
theorem reset0 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool,
    xor a0 (a1 || a2) = Nat.testBit (g 0) 0 → xor a1 (a2 || a3) = Nat.testBit (g 0) 1 →
    xor a2 (a3 || a4) = Nat.testBit (g 0) 2 → xor a3 (a4 || a5) = Nat.testBit (g 0) 3 →
    xor a4 (a5 || a6) = Nat.testBit (g 0) 4 → xor a5 (a6 || a7) = Nat.testBit (g 0) 5 →
    xor a6 (a7 || a8) = Nat.testBit (g 0) 6 → xor a7 (a8 || a9) = Nat.testBit (g 0) 7 →
    a0 = false ∧ a1 = false := by
  decide

theorem reset1 : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool,
    xor a0 (a1 || a2) = Nat.testBit (g 1) 0 → xor a1 (a2 || a3) = Nat.testBit (g 1) 1 →
    xor a2 (a3 || a4) = Nat.testBit (g 1) 2 → xor a3 (a4 || a5) = Nat.testBit (g 1) 3 →
    xor a4 (a5 || a6) = Nat.testBit (g 1) 4 → xor a5 (a6 || a7) = Nat.testBit (g 1) 5 →
    xor a6 (a7 || a8) = Nat.testBit (g 1) 6 → xor a7 (a8 || a9) = Nat.testBit (g 1) 7 →
    a0 = false ∧ a1 = false := by
  decide

/-- The reset gate: either gate word, produced one step later from ten cells, forces the first
two of them to be white. -/
theorem reset_core : ∀ e, e < 2 → ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 : Bool,
    xor a0 (a1 || a2) = Nat.testBit (g e) 0 → xor a1 (a2 || a3) = Nat.testBit (g e) 1 →
    xor a2 (a3 || a4) = Nat.testBit (g e) 2 → xor a3 (a4 || a5) = Nat.testBit (g e) 3 →
    xor a4 (a5 || a6) = Nat.testBit (g e) 4 → xor a5 (a6 || a7) = Nat.testBit (g e) 5 →
    xor a6 (a7 || a8) = Nat.testBit (g e) 6 → xor a7 (a8 || a9) = Nat.testBit (g e) 7 →
    a0 = false ∧ a1 = false := by
  intro e he
  rcases (by omega : e = 0 ∨ e = 1) with h | h <;> subst h
  · exact reset0
  · exact reset1

/-- `D`-periodicity of the row at time `t` on the depths `0 .. N`. -/
def Per (D t N : Nat) : Prop := ∀ d, d + D ≤ N → w t (d + D) = w t d

theorem copies (D t N : Nat) (hp : Per D t N) :
    ∀ j d, d + j * D ≤ N → w t (d + j * D) = w t d := by
  intro j
  induction j with
  | zero => intro d _; simp
  | succ j ih =>
    intro d hd
    have e : d + (j + 1) * D = (d + j * D) + D := by rw [Nat.succ_mul]; omega
    rw [e, hp (d + j * D) (by omega), ih d (by omega)]

/-- A copy of the gate at depth `m * D` forces a white pair one step earlier. -/
theorem zeros_of_copy (D t m N : Nat) (ht : 2 ≤ t) (hm : 1 ≤ m) (hD : 2 ≤ D)
    (hN : m * D + 7 ≤ N) (hp : Per D (t + 1) N) :
    w t (m * D - 2) = false ∧ w t (m * D - 1) = false := by
  have hmD : 2 ≤ m * D := Nat.le_trans hD (Nat.le_mul_of_pos_left D hm)
  have key : ∀ i, i < 8 →
      xor (w t (m * D - 2 + i)) (w t (m * D - 2 + (i + 1)) || w t (m * D - 2 + (i + 2))) =
        Nat.testBit (g ((t + 1) % 2)) i := by
    intro i hi
    have h1 := w_succ t (m * D + i) (by omega)
    have h2 := copies D (t + 1) N hp m i (by omega)
    rw [show i + m * D = m * D + i by omega] at h2
    rw [h2, edge_gate (t + 1) (by omega) i hi] at h1
    rw [show m * D - 2 + i = m * D + i - 2 by omega, show m * D - 2 + (i + 1) = m * D + i - 1 by omega,
      show m * D - 2 + (i + 2) = m * D + i by omega]
    exact h1.symm
  have r := reset_core ((t + 1) % 2) (Nat.mod_lt _ (by decide)) _ _ _ _ _ _ _ _ _ _
    (key 0 (by decide)) (key 1 (by decide)) (key 2 (by decide)) (key 3 (by decide))
    (key 4 (by decide)) (key 5 (by decide)) (key 6 (by decide)) (key 7 (by decide))
  refine ⟨?_, ?_⟩
  · simpa using r.1
  · have := r.2
    rw [show m * D - 2 + 1 = m * D - 1 by omega] at this
    exact this

/-- A white pair one step later and in place climbs two depths towards the edge. -/
theorem climb (t k : Nat) (hk : 2 ≤ k) (h1 : w t k = false) (h2 : w t (k + 1) = false)
    (h3 : w (t + 1) k = false) (h4 : w (t + 1) (k + 1) = false) :
    w t (k - 2) = false ∧ w t (k - 1) = false := by
  have e4 := w_succ t (k + 1) (by omega)
  have e3 := w_succ t k hk
  rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega, h4, h1, h2] at e4
  have hk1 : w t (k - 1) = false := by simpa using e4.symm
  rw [h3, hk1, h1] at e3
  exact ⟨by simpa using e3.symm, hk1⟩

theorem xor_cancel {a b x : Bool} (h : xor a x = xor b x) : a = b := by
  cases a <;> cases b <;> cases x <;> simp_all

/-- Periodicity of the row at `t + 1` and two boundary equalities carry periodicity one step
back. -/
theorem lift (D t N B : Nat) (hp : Per D (t + 1) N) (hB : B + 1 + D ≤ N)
    (hb0 : w t (B + D) = w t B) (hb1 : w t (B + 1 + D) = w t (B + 1)) :
    ∀ j, j ≤ B + 1 → w t (j + D) = w t j := by
  -- downward step: periodicity at `j + 1`, `j + 2` gives it at `j`
  have step : ∀ j, j + 2 + D ≤ N → w t (j + 1 + D) = w t (j + 1) →
      w t (j + 2 + D) = w t (j + 2) → w t (j + D) = w t j := by
    intro j hj p1 p2
    have q := hp (j + 2) (by omega)
    rw [w_succ t (j + 2 + D) (by omega), w_succ t (j + 2) (by omega)] at q
    rw [show j + 2 + D - 2 = j + D by omega, show j + 2 + D - 1 = j + 1 + D by omega,
      show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega, p1, p2] at q
    exact xor_cancel q
  have main : ∀ n, n ≤ B → w t (B - n + D) = w t (B - n) ∧
      w t (B - n + 1 + D) = w t (B - n + 1) := by
    intro n
    induction n with
    | zero => intro _; exact ⟨by simpa using hb0, by simpa using hb1⟩
    | succ n ih =>
      intro hn
      obtain ⟨p1, p2⟩ := ih (by omega)
      have e1 : B - (n + 1) + 1 = B - n := by omega
      have e2 : B - (n + 1) + 2 = B - n + 1 := by omega
      refine ⟨?_, by rw [e1]; exact p1⟩
      apply step (B - (n + 1)) (by omega)
      · rw [e1]; exact p1
      · rw [e2]; exact p2
  intro j hj
  by_cases h : j ≤ B
  · have := (main (B - j) (by omega)).1
    rwa [show B - (B - j) = j by omega] at this
  · have : j = B + 1 := by omega
    subst this; exact hb1

/-- **Main theorem.** For `D ≥ 8` and `L = D / 2`, at every age `t ≥ L + 3` the edge row is not
`D`-periodic on the depths `0 .. L * D + 7`. -/
theorem edge_no_spatial_period (D t0 : Nat) (hD : 8 ≤ D) (ht : D / 2 + 3 ≤ t0) :
    ¬ Per D t0 (D / 2 * D + 7) := by
  intro hper
  let L := D / 2
  have hL : 4 ≤ L := by omega
  have h2L : 2 * L ≤ D := by omega
  -- invariant at level `s`: periodicity (while `s < L`) and white pairs `Z r` for `1 ≤ r ≤ s`
  have inv : ∀ s, s ≤ L →
      (s < L → Per D (t0 - s) ((L - s) * D + 7)) ∧
      (∀ r, 1 ≤ r → r ≤ s → w (t0 - s) (D - 2 * r) = false ∧ w (t0 - s) (D - 2 * r + 1) = false) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨fun _ => by simpa using hper, fun r h1 h2 => by omega⟩
    | succ s ih =>
      intro hs
      obtain ⟨hpS, hzS⟩ := ih (by omega)
      have hp := hpS (by omega)
      -- write `t0 - s = t + 1` and `L - s = m + 1`
      obtain ⟨t, htt⟩ : ∃ t, t0 - s = t + 1 := ⟨t0 - s - 1, by omega⟩
      obtain ⟨m, hmm⟩ : ∃ m, L - s = m + 1 := ⟨L - s - 1, by omega⟩
      have tt : t0 - (s + 1) = t := by omega
      rw [htt, hmm] at hp
      rw [tt]
      have hmD : (m + 1) * D = m * D + D := Nat.succ_mul m D
      -- the first copy gives the pair at depths `D - 2, D - 1`
      have z1 := zeros_of_copy D t 1 ((m + 1) * D + 7) (by omega) (Nat.le_refl 1) (by omega)
        (by rw [hmD]; omega) hp
      simp only [Nat.one_mul] at z1
      refine ⟨?_, ?_⟩
      · -- periodicity one step back, when `m ≥ 1`
        intro hlt
        obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        subst hm'
        have hL1 : L - (s + 1) = m' + 1 := by omega
        rw [hL1]
        have e1 : (m' + 1) * D = m' * D + D := Nat.succ_mul m' D
        have e2 : (m' + 1 + 1) * D = m' * D + D + D := by rw [Nat.succ_mul, e1]
        have hp' : Per D (t + 1) (m' * D + D + D + 7) := by rw [e2] at hp; exact hp
        have zm := zeros_of_copy D t (m' + 1 + 1) (m' * D + D + D + 7) (by omega) (by omega)
          (by omega) (by omega) hp'
        rw [e2] at zm
        have zm1 := zeros_of_copy D t (m' + 1) (m' * D + D + D + 7) (by omega) (by omega)
          (by omega) (by omega) hp'
        rw [e1] at zm1
        have hl := lift D t (m' * D + D + D + 7) (m' * D + D - 2) hp' (by omega)
          (by rw [show m' * D + D - 2 + D = m' * D + D + D - 2 by omega, zm.1, zm1.1])
          (by rw [show m' * D + D - 2 + 1 + D = m' * D + D + D - 1 by omega,
                show m' * D + D - 2 + 1 = m' * D + D - 1 by omega, zm.2, zm1.2])
        intro d hd
        rw [e1] at hd
        exact hl d (by omega)
      · -- the white pairs climb
        intro r h1 h2
        induction r with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 0
          · subst hr
            rw [show D - 2 * (0 + 1) = D - 2 by omega, show D - 2 * (0 + 1) + 1 = D - 1 by omega]
            exact z1
          · obtain ⟨a1, a2⟩ := ihr (by omega) (by omega)
            have hrs : r ≤ s := by omega
            obtain ⟨b1, b2⟩ := hzS r (by omega) hrs
            rw [htt] at b1 b2
            have c := climb t (D - 2 * r) (by omega) a1 a2 b1 b2
            rw [show D - 2 * r - 2 = D - 2 * (r + 1) by omega,
              show D - 2 * r - 1 = D - 2 * (r + 1) + 1 by omega] at c
            exact c
  -- at level `L` the pair `r = L` covers depth `1`
  obtain ⟨_, hz⟩ := inv L (Nat.le_refl L)
  obtain ⟨z0, z1⟩ := hz L (by omega) (Nat.le_refl L)
  have h1 := edge_one (t0 - L) (by omega)
  rcases (by omega : D - 2 * L = 0 ∨ D - 2 * L = 1) with h | h
  · rw [h] at z1; rw [z1] at h1; exact absurd h1 (by decide)
  · rw [h] at z0; rw [z0] at h1; exact absurd h1 (by decide)

/-- The four eleven-cell edge words, bit `d` is depth `d`. -/
def G (k : Nat) : Nat := if k = 0 then 1811 else if k = 1 then 891 else if k = 2 then 531 else 1659

theorem gate11_step : ∀ k, k < 4 → ∀ d, d < 11 → 2 ≤ d →
    xor (Nat.testBit (G k) (d - 2)) (Nat.testBit (G k) (d - 1) || Nat.testBit (G k) d) =
      Nat.testBit (G ((k + 1) % 4)) d := by
  decide

theorem gate11_base : ∀ d, d < 11 → w 6 d = Nat.testBit (G 2) d := by
  decide

/-- From `t = 6` on, the first eleven depths of the edge row depend only on `t mod 4`. -/
theorem edge_gate11 : ∀ t, 6 ≤ t → ∀ d, d < 11 → w t d = Nat.testBit (G (t % 4)) d := by
  intro t ht
  induction t with
  | zero => omega
  | succ n ih =>
    intro d hd
    by_cases hn : n = 5
    · subst hn
      exact gate11_base d hd
    · have ih' := ih (by omega)
      have hlt : n % 4 < 4 := Nat.mod_lt _ (by decide)
      have hpar : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
      rw [hpar]
      rcases (by omega : d = 0 ∨ d = 1 ∨ 2 ≤ d) with h0 | h1 | h2
      · subst h0
        rw [w_succ0, ih' 0 (by decide)]
        rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with
          h | h | h | h <;> simp [h, G] <;> decide
      · subst h1
        rw [w_succ1, ih' 0 (by decide), ih' 1 (by decide)]
        rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with
          h | h | h | h <;> simp [h, G] <;> decide
      · rw [w_succ n d h2, ih' (d - 2) (by omega), ih' (d - 1) (by omega), ih' d hd]
        exact gate11_step (n % 4) hlt d hd h2

/-- For each phase and each `2 ≤ D ≤ 7` an explicit depth breaks `D`-periodicity. -/
theorem small_core : ∀ k, k < 4 → ∀ D, D < 8 → 2 ≤ D →
    ∃ d, d < 11 ∧ (d + D < 11 ∧ d + D ≤ D / 2 * D + 7 ∧
      Nat.testBit (G k) (d + D) ≠ Nat.testBit (G k) d) := by
  decide

/-- **Small periods.** For `2 ≤ D ≤ 7` and `t ≥ 6` the edge row is not `D`-periodic on the
depths `0 .. D / 2 * D + 7`. -/
theorem edge_no_spatial_period_small (D t : Nat) (hD2 : 2 ≤ D) (hD7 : D ≤ 7) (ht : 6 ≤ t) :
    ¬ Per D t (D / 2 * D + 7) := by
  intro hp
  obtain ⟨d, h1, h2, h3, h4⟩ := small_core (t % 4) (Nat.mod_lt _ (by decide)) D (by omega) hD2
  apply h4
  rw [← edge_gate11 t ht (d + D) h2, ← edge_gate11 t ht d h1]
  exact hp d h3

/-- **All periods.** For every `D ≥ 2` and every age `t ≥ D / 2 + 6` the first
`D / 2 * D + 8` cells of the edge row are not `D`-periodic. -/
theorem edge_no_spatial_period_all (D t : Nat) (hD : 2 ≤ D) (ht : D / 2 + 6 ≤ t) :
    ¬ Per D t (D / 2 * D + 7) := by
  by_cases h : 8 ≤ D
  · exact edge_no_spatial_period D t h (by omega)
  · exact edge_no_spatial_period_small D t hD (by omega) (by omega)

end Rule30EdgeNoSpatialPeriod
end Ruliology.CellularAutomata
