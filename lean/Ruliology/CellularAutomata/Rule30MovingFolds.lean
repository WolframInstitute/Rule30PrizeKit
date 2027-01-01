module

public import Ruliology.CellularAutomata.Rule30MachineFolds

/-!
# Combined columns on moving lines

`Rule30DelayedFolds` and `Rule30MachineFolds` for lines that move through the diagram slower than one cell per tick. All rows have a leftmost
black cell. A slow path (`Slow`) repeats its steps after `Q` ticks, has then moved by `D` cells, `-Q < D < Q`, and never steps more than one
cell to the left. Every line of slope `a / b`, `-b < a < b`, is one (`slow_line`).

* `strip`: a strip of two or more cells that moves along a slow path does not run on its own, also not together with a machine of finitely
  many states.
* `not_both_periodic`: let such a machine read two neighboring lines on a slow path. Let `G` be the XOR of the next cell on the right line
  with any function of the state, and `H` the XOR of the next cell on the left line with any function of the state and the next cell on the
  right line. Then `G` and `H` are not both eventually periodic.

For constant functions and lines of rational slope this is
`Rule30SubluminalBorders.subluminal_adjacent_worldlines_not_both_periodic`. Slope `1` and slope `-1` are excluded with reason: near both edges of
the single black cell neighboring diagonals are eventually periodic (`Rule30SubluminalBorders.luminal_boundary_worldline_periodicity`).

**Proof.** With finitely many states the strip returns. Then two histories, one read farther right or left, agree on two neighboring lines. By
left permutivity they agree on all cells to the left (`region`; here the slope has to be less than `1`). Their leftmost black cells move to
the left at speed `1` and are at different places, and the lines do not keep up with them (slope more than `-1`), so they meet this region.

**Limits.** Two lines have to repeat. The proof uses left permutivity and the leftmost black cell only. No center is excluded.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30MovingFolds
open Rule30Jen Rule30Realization Rule30FiniteConfigs

/-- Let a path `L` step at most one cell to the left per tick. If two histories, the second read `d` cells farther right, agree on the path and
on the next cell at every tick, they agree at tick `e` from `L (e + j) - j` to `L e + 1`, for every `j`. -/
theorem region {x y : Int → Bool} {u v : Nat} {d : Int} {L : Nat → Int} (hL : ∀ e, L e - 1 ≤ L (e + 1))
    (h0 : ∀ e, evol x (u + e) (L e) = evol y (v + e) (L e + d)) (h1 : ∀ e, evol x (u + e) (L e + 1) = evol y (v + e) (L e + 1 + d)) :
    ∀ (j e : Nat) (p : Int), L (e + j) - j ≤ p → p ≤ L e + 1 → evol x (u + e) p = evol y (v + e) (p + d) := fun j => by
  have base : ∀ (e : Nat) (p : Int), L e ≤ p → p ≤ L e + 1 → evol x (u + e) p = evol y (v + e) (p + d) := fun e p a b => by
    obtain rfl | rfl : p = L e ∨ p = L e + 1 := by omega
    · exact h0 e
    · exact h1 e
  induction j with
  | zero => exact fun e p a b => base e p (by simpa using a) b
  | succ j ih =>
    intro e p a b
    have next := ih (e + 1)
    rw [show e + 1 + j = e + (j + 1) by omega] at next
    have down : ∀ n : Nat, L (e + (j + 1)) - (j + 1 : Nat) ≤ L e - n → evol x (u + e) (L e - n) = evol y (v + e) (L e - n + d) ∧
        evol x (u + e) (L e - n + 1) = evol y (v + e) (L e - n + 1 + d) := fun n => by
      induction n with
      | zero => exact fun _ => ⟨base e _ (by omega) (by omega), base e _ (by omega) (by omega)⟩
      | succ n down =>
        intro hn
        have A := down (by omega)
        have B := next (L e - n) (by omega) (by have := hL e; omega)
        rw [← Nat.add_assoc, ← Nat.add_assoc] at B
        refine ⟨?_, by rw [show L e - ((n + 1 : Nat) : Int) + 1 = L e - n by omega]; exact A.1⟩
        rw [show L e - ((n + 1 : Nat) : Int) = L e - (n : Int) - 1 by omega, show L e - (n : Int) - 1 + d = L e - (n : Int) + d - 1 by omega,
          evol_left, evol_left y (v + e), A.1, B, A.2, show L e - (n : Int) + 1 + d = L e - (n : Int) + d + 1 by omega]
    by_cases c : L e ≤ p
    · exact base e p c b
    · have := (down (L e - p).toNat (by omega)).1
      rwa [show L e - ((L e - p).toNat : Int) = p by omega] at this

/-- A path slower than one cell per tick: from tick `T` on it repeats its steps after `Q` ticks and has moved by `D`, `-Q < D < Q`. It never
steps more than one cell to the left. -/
structure Slow (L : Nat → Int) (T Q : Nat) (D : Int) : Prop where
  step : ∀ t, L t - 1 ≤ L (t + 1)
  move : ∀ t, T ≤ t → L (t + Q) = L t + D
  left : -(Q : Int) < D
  right : D < Q

theorem Slow.pos {L : Nat → Int} {T Q : Nat} {D : Int} (s : Slow L T Q D) : 0 < Q := by have := s.left; have := s.right; omega

theorem Slow.mul {L : Nat → Int} {T Q : Nat} {D : Int} (s : Slow L T Q D) (m : Nat) : ∀ t, T ≤ t → L (t + m * Q) = L t + m * D := by
  induction m with
  | zero => intro t _; simp
  | succ m ih =>
    intro t ht
    rw [Nat.succ_mul, ← Nat.add_assoc, s.move _ (by omega), ih t ht, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_assoc]

section
variable {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false)
include hlo hzero

/-- **No return on a path.** On a slow path two neighboring cells do not show the same future at two ticks of equal phase. -/
theorem no_return {L : Nat → Int} {T Q : Nat} {D : Int} (s : Slow L T Q D) {u m : Nat} (hu : T ≤ u) (hm : 0 < m)
    (h0 : ∀ e, evol x (u + e) (L (u + e)) = evol x (u + m * Q + e) (L (u + m * Q + e)))
    (h1 : ∀ e, evol x (u + e) (L (u + e) + 1) = evol x (u + m * Q + e) (L (u + m * Q + e) + 1)) : False := by
  have hd : ∀ e, L (u + m * Q + e) = L (u + e) + m * D := fun e => by
    rw [show u + m * Q + e = u + e + m * Q by omega, s.mul m _ (by omega)]
  have R := region (x := x) (y := x) (u := u) (v := u + m * Q) (d := m * D) (L := fun e => L (u + e)) (fun e => s.step (u + e))
    (fun e => by rw [h0 e, hd e]) fun e => by rw [h1 e, hd e]; congr 1; omega
  have l1 : (1 : Int) ≤ Q + D := by have := s.left; omega
  have l2 : (1 : Int) ≤ Q - D := by have := s.right; omega
  have hv : (1 : Int) ≤ m * (Q + D) := by
    have := Int.mul_le_mul (show (1 : Int) ≤ m by omega) l1 (by decide) (by omega); simpa using this
  rw [Int.mul_add] at hv
  obtain ⟨a, ha⟩ : ∃ a : Nat, lo - u - m * Q - m * D - L u ≤ a := ⟨_, Int.self_le_toNat _⟩
  have ha' : (a : Int) ≤ a * (Q + D) := by have := Int.mul_le_mul_of_nonneg_left l1 (show (0 : Int) ≤ a by omega); simpa using this
  rw [Int.mul_add] at ha'
  have La := s.mul a u hu
  obtain ⟨b, hb⟩ : ∃ b : Nat, L (u + a * Q) - (lo - u - m * Q - m * D - a * Q) ≤ b := ⟨_, Int.self_le_toNat _⟩
  have hb' : (b : Int) ≤ b * (Q - D) := by have := Int.mul_le_mul_of_nonneg_left l2 (show (0 : Int) ≤ b by omega); simpa using this
  rw [Int.mul_sub] at hb'
  have Lb := s.mul b (u + a * Q) (by omega)
  have E := R (b * Q) (a * Q) (lo - u - m * Q - m * D - a * Q)
    (by show L (u + (a * Q + b * Q)) - ((b * Q : Nat) : Int) ≤ _
        rw [← Nat.add_assoc, Lb]; push_cast; omega)
    (by show _ ≤ L (u + a * Q) + 1
        rw [La]; omega)
  have edge := evol_left_edge hlo hzero (u + m * Q + a * Q)
  rw [show lo - ((u + m * Q + a * Q : Nat) : Int) = lo - u - m * Q - m * D - a * Q + m * D by push_cast; omega] at edge
  rw [edge, evol_eq_false_of_lt hzero _ _ (by push_cast; omega)] at E
  exact absurd E (by decide)

/-- **No moving strip runs on its own.** Let a strip of `n + 2` cells move along a slow path, with a machine of finitely many states `σ`. They do
not decide their own next step from tick `T` on, at equal phase. -/
theorem strip {L : Nat → Int} {T Q : Nat} {D : Int} (s : Slow L T Q D) (n : Nat) {S : Type} {N : Nat} (code : S → Fin N)
    (inj : ∀ s s', code s = code s' → s = s') (σ : Nat → S)
    (step : ∀ u v, T ≤ u → T ≤ v → u % Q = v % Q → σ u = σ v → (∀ p : Nat, p < n + 2 → evol x u (L u + p) = evol x v (L v + p)) →
      σ (u + 1) = σ (v + 1) ∧ ∀ p : Nat, p < n + 2 → evol x (u + 1) (L (u + 1) + p) = evol x (v + 1) (L (v + 1) + p)) : False := by
  obtain ⟨a, c, hac, -, e⟩ := pigeonhole (N + (n + 2))
    (fun m => ((List.range N).map fun e => decide ((code (σ (T + m * Q))).val = e)) ++
      (List.range (n + 2)).map fun e : Nat => evol x (T + m * Q) (L (T + m * Q) + e)) fun m => by simp
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
  have hv : T + c * Q = T + a * Q + (c - a) * Q := by rw [Nat.add_assoc, ← Nat.add_mul]; congr 2; omega
  have m : (T + a * Q) % Q = (T + c * Q) % Q := by rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]
  have all : ∀ e, σ (T + a * Q + e) = σ (T + c * Q + e) ∧
      ∀ p : Nat, p < n + 2 → evol x (T + a * Q + e) (L (T + a * Q + e) + p) = evol x (T + c * Q + e) (L (T + c * Q + e) + p) := fun e => by
    induction e with
    | zero =>
      refine ⟨?_, fun p hp => List.map_inj_left.mp e2 p (List.mem_range.mpr hp)⟩
      have := List.map_inj_left.mp e1 (code (σ (T + a * Q))).val (List.mem_range.mpr (code (σ (T + a * Q))).isLt)
      exact inj _ _ (Fin.ext (of_decide_eq_true (this.symm.trans (decide_eq_true rfl))).symm)
    | succ e ih => exact step (T + a * Q + e) (T + c * Q + e) (by omega) (by omega) (by rw [Nat.add_mod, m, ← Nat.add_mod]) ih.1 ih.2
  refine no_return hlo hzero s (u := T + a * Q) (m := c - a) (by omega) (by omega) (fun e => ?_) fun e => ?_
  · rw [← hv]; simpa using (all e).2 0 (by omega)
  · rw [← hv]; exact (all e).2 1 (by omega)

/-- **Two neighboring moving lines with a memory.** A machine with finitely many states reads the cells `L t` and `L t + 1` at every tick. Let `G` be
the XOR of the next cell on the right line with any function of the state, and `H` the XOR of the next cell on the left line with any function
of the state and the next cell on the right line. On a slow path `G` and `H` are not both eventually periodic. -/
theorem not_both_periodic {L : Nat → Int} {T Q : Nat} {D : Int} (s : Slow L T Q D) {S : Type} {N : Nat} (code : S → Fin N)
    (inj : ∀ s s', code s = code s' → s = s') (F : S → Bool → Bool → S) (σ : Nat → S)
    (hσ : ∀ t, σ (t + 1) = F (σ t) (evol x (t + 1) (L (t + 1))) (evol x (t + 1) (L (t + 1) + 1))) (g : S → Bool) (h : S → Bool → Bool) :
    ¬ (EventuallyPeriodic (fun t => xor (g (σ t)) (evol x (t + 1) (L (t + 1) + 1))) ∧
      EventuallyPeriodic fun t => xor (h (σ t) (evol x (t + 1) (L (t + 1) + 1))) (evol x (t + 1) (L (t + 1)))) := by
  rintro ⟨⟨T₁, q, hq, G⟩, T₂, q', hq', H⟩
  have hk : 0 < q * q' := Nat.mul_pos hq hq'
  have hk' : (1 : Int) ≤ ((q * q' : Nat) : Int) := by omega
  have s' : Slow L (max T (max T₁ T₂)) (q * q' * Q) ((q * q' : Nat) * D) := by
    refine ⟨s.step, fun t ht => s.mul _ t (by omega), ?_, ?_⟩
    · have := Int.mul_lt_mul_of_pos_left s.left (show (0 : Int) < ((q * q' : Nat) : Int) by omega)
      rw [Int.mul_neg] at this; rw [Int.natCast_mul (q * q') Q]; exact this
    · have := Int.mul_lt_mul_of_pos_left s.right (show (0 : Int) < ((q * q' : Nat) : Int) by omega)
      rw [Int.natCast_mul (q * q') Q]; exact this
  refine strip hlo hzero s' 0 code inj σ fun u v hu hv m e _ => ?_
  have m1 : u % (q * q') = v % (q * q') := by rw [← Nat.mod_mul_right_mod u (q * q') Q, m, Nat.mod_mul_right_mod]
  have E1 := Rule30AutomaticBridge.eq_of_mod_eq (f := fun t => xor (g (σ t)) (evol x (t + 1) (L (t + 1) + 1))) G
    (show T₁ ≤ u by omega) (show T₁ ≤ v by omega) (by rw [← Nat.mod_mul_right_mod u q q', m1, Nat.mod_mul_right_mod])
  simp only [e] at E1
  have E1 := Bool.xor_right_inj.mp E1
  have E2 := Rule30AutomaticBridge.eq_of_mod_eq (f := fun t => xor (h (σ t) (evol x (t + 1) (L (t + 1) + 1))) (evol x (t + 1) (L (t + 1)))) H
    (show T₂ ≤ u by omega) (show T₂ ≤ v by omega) (by rw [← Nat.mod_mul_left_mod u q q', m1, Nat.mod_mul_left_mod])
  simp only [e, E1] at E2
  have E2 := Bool.xor_right_inj.mp E2
  refine ⟨by rw [hσ, hσ, e, E1, E2], fun p hp => ?_⟩
  obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
  · simpa using E2
  · exact E1

end

/-- The line through `i` with slope `a / b`, `-b < a < b`, is a slow path. -/
theorem slow_line (i a : Int) (b : Nat) (h1 : -(b : Int) < a) (h2 : a < b) : Slow (fun t => i + a * t / b) 0 b a := by
  have hb : (b : Int) ≠ 0 := by omega
  refine ⟨fun t => ?_, fun t _ => ?_, h1, h2⟩
  · have := Int.ediv_le_ediv (show (0 : Int) < b by omega) (show a * t + -1 * (b : Int) ≤ a * ((t + 1 : Nat) : Int) by
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one]; omega)
    rw [Int.add_mul_ediv_right _ _ hb] at this
    show i + a * t / b - 1 ≤ i + a * ((t + 1 : Nat) : Int) / b
    omega
  · show i + a * ((t + b : Nat) : Int) / b = i + a * t / b + a
    rw [Int.natCast_add, Int.mul_add, Int.add_mul_ediv_right _ _ hb, Int.add_assoc]

end Ruliology.CellularAutomata.Rule30MovingFolds
