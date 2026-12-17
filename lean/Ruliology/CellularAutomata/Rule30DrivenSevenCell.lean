module

public import Ruliology.CellularAutomata.Rule30DrivenLeftComplexity
public import Ruliology.CellularAutomata.Rule30SevenCellChannel

/-!
# Driven left integers against the seven-cell channel

`Rule30DrivenLeftComplexity` reduces Problem 1 to growth of the low bits of
the driven left integer `L(t+1) = G(L(t)) xor b(t)` against any verified
channel budget for the masked eastern words. `Rule30SevenCellChannel` gives
the budget `24 (63/53)^w`. This module joins the two.

* `problem1_of_driven_lowBit_sevenCell`: if for every positive start and
  every periodic `101`-free driver the number of distinct low-`w`-bit
  residues outgrows every multiple of `⌊24·63^w/53^w⌋`, Problem 1 holds.
* `problem1_of_driven_first_repeat_sevenCell`: the same with the age of the
  first repeat of the residue inside one driver phase.
* `problem1_of_seven_cell_growth`: if the centered vocabulary `H w` of the single seed
  outgrows every multiple of `(63/53)^w`, Problem 1 holds (the five-cell version with
  `39/32` is `problem1_of_five_cell_growth`).
* `problem1_of_quad_doubling`: if from some width on four more cells at least double the
  vocabulary, `2 H w ≤ H (w + 4)`, Problem 1 holds, since `63^4 < 2·53^4`.

The hypotheses concern the map `G` with a periodic forcing and a finite
start only; the centre column does not appear. Growth rate `log2(63/53)`,
about `0.2494` bits per cell, suffices. A random sequence would repeat
within a phase only after about `2^(w/2)` steps.

Contributed by Katip Kurtuluş with Claude (Anthropic), ChatGPT (OpenAI) and Gemini (Google).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30DrivenSevenCell

open Rule30Jen Rule30Prize Rule30DrivenLeftComplexity

/-- The seven-cell budget `⌊24·63^w/53^w⌋`. -/
def budget (w : Nat) : Nat := 24 * 63^w / 53^w

theorem seg_eq_segment (f : Nat → Bool) (t n : Nat) :
    seg f t n = Rule30SevenCellChannel.segment f t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [seg, Rule30SevenCellChannel.segment, ih]

/-- The seven-cell candidates cover the singleton's masked eastern words. -/
theorem sound (t w : Nat) :
    seg orCol t w ∈ Rule30SevenCellChannel.words (seg center t w) 0 := by
  rw [seg_eq_segment, seg_eq_segment]
  have h := Rule30SevenCellChannel.observations_mem Rule30Realization.seed t w
  have e0 : (fun k => Rule30Realization.evol Rule30Realization.seed k 0) = center := by
    funext k; simp [center, Rule30Realization.evol_seed]
  have e1 : (fun k => Rule30Realization.evol Rule30Realization.seed k 0 ||
      Rule30Realization.evol Rule30Realization.seed k 1) = orCol := by
    funext k; simp [orCol, Rule30Realization.evol_seed]
  rwa [e0, e1] at h

theorem count (c : List Bool) :
    (Rule30SevenCellChannel.words c 0).length ≤ budget c.length :=
  (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    (Rule30SevenCellChannel.masked_word_count c)

/-- **Low-bit growth against the seven-cell budget.** -/
theorem problem1_of_driven_lowBit_sevenCell
    (hgrowth : ∀ (L₀ P : Nat), 0 < L₀ → 0 < P →
      ∀ (b : Nat → Bool), (∀ t, b (t + P) = b t) →
      (∀ t, !(b t && !(b (t + 1)) && b (t + 2)) = true) →
      ∀ A : Nat, ∃ (w : Nat) (ss : List Nat),
        (ss.map (fun s => drivenL L₀ b s % 2 ^ w)).Nodup ∧
        A * budget w < ss.length) :
    Problem1 :=
  problem1_of_G_lowBit_growth_of_channel (fun c => Rule30SevenCellChannel.words c 0) budget
    sound count hgrowth

/-- **First repeat inside a driver phase against the seven-cell budget.** -/
theorem problem1_of_driven_first_repeat_sevenCell
    (hrep : ∀ (L₀ P : Nat), 0 < L₀ → 0 < P →
      ∀ (b : Nat → Bool), (∀ t, b (t + P) = b t) →
      (∀ t, !(b t && !(b (t + 1)) && b (t + 2)) = true) →
      ∀ A : Nat, ∃ w N : Nat,
        (∀ s t, s < t → t < N → s % P = t % P →
          drivenL L₀ b s % 2^w ≠ drivenL L₀ b t % 2^w) ∧ A * budget w < N) :
    Problem1 :=
  problem1_of_G_phase_first_repeat_of_channel (fun c => Rule30SevenCellChannel.words c 0) budget
    sound count hrep

/-- **Vocabulary growth against the seven-cell cap.** If the centered vocabulary `H w` of the
single seed outgrows every multiple of `(63/53)^w`, Problem 1 holds. -/
theorem problem1_of_seven_cell_growth
    (growth : ∀ A : Nat, ∃ w, A*63^w < Rule30HorizontalDiversity.H w*53^w) : Problem1 := by
  rintro ⟨T,P,hp,per⟩
  obtain ⟨w,large⟩ := growth (T+24*P)
  have cap := Rule30SevenCellChannel.horizontal_count hp per w
  have bound : Rule30HorizontalDiversity.H w*53^w ≤ (T+24*P)*63^w := by
    calc
      _ ≤ (T+P*(24*63^w/53^w))*53^w := Nat.mul_le_mul_right _ cap
      _ = T*53^w + P*((24*63^w/53^w)*53^w) := by rw [Nat.add_mul,Nat.mul_assoc]
      _ ≤ T*63^w + P*(24*63^w) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 53≤63) w))
        (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      _ = _ := by rw [Nat.add_mul]; ac_rfl
  omega

theorem H_pos (w : Nat) : 1 ≤ Rule30HorizontalDiversity.H w :=
  List.length_pos_of_mem (Rule30HorizontalDiversity.mem_language.mpr ⟨0, rfl⟩)

/-- The integer form of `log₂(63/53) < 1/4`, iterated: `2·(63^4)^391 ≤ (2·53^4)^391`. -/
theorem quad_key : 2 * (63^4)^391 ≤ (2*53^4)^391 := by
  set_option exponentiation.threshold 2000 in
  exact Nat.le_of_ble_eq_true rfl

theorem iter_double {p q k : Nat} (key : 2 * p^k ≤ q^k) :
    ∀ m, 2^m * p^(k*m) ≤ q^(k*m)
  | 0 => by simp
  | m+1 => by
    rw [show k*(m+1) = k*m + k by rw [Nat.mul_succ], Nat.pow_add, Nat.pow_add, Nat.pow_succ]
    calc 2^m * 2 * (p^(k*m) * p^k)
        = (2^m * p^(k*m)) * (2 * p^k) := by
          rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_left_comm 2 (p^(k*m)) (p^k),
            ← Nat.mul_assoc (p^(k*m)) 2, Nat.mul_comm (p^(k*m)) 2, Nat.mul_assoc]
      _ ≤ q^(k*m) * q^k := Nat.mul_le_mul (iter_double key m) key
      _ = q^(k*m + k) := (Nat.pow_add q (k*m) k).symm

set_option exponentiation.threshold 2000 in
/-- **Four cells, double the words.** If from some width on every four extra cells at least
double the centered vocabulary, Problem 1 holds (`63^4 < 2·53^4`). -/
theorem problem1_of_quad_doubling (w₀ : Nat)
    (double : ∀ w, w₀ ≤ w → 2 * Rule30HorizontalDiversity.H w ≤ Rule30HorizontalDiversity.H (w+4)) :
    Problem1 := by
  apply problem1_of_seven_cell_growth
  intro A
  have grow : ∀ n, 2^n * Rule30HorizontalDiversity.H w₀ ≤ Rule30HorizontalDiversity.H (w₀ + 4*n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show w₀ + 4*(n+1) = (w₀ + 4*n) + 4 by omega, Nat.pow_succ]
      calc 2^n * 2 * Rule30HorizontalDiversity.H w₀
          = 2 * (2^n * Rule30HorizontalDiversity.H w₀) := by rw [Nat.mul_comm (2^n) 2, Nat.mul_assoc]
        _ ≤ 2 * Rule30HorizontalDiversity.H (w₀ + 4*n) := Nat.mul_le_mul_left 2 ih
        _ ≤ _ := double _ (by omega)
  let m := A * 63^w₀
  let n := 391 * m
  refine ⟨w₀ + 4*n, ?_⟩
  have hm : m < 2^m := Nat.lt_two_pow_self
  have p63 : 63^(w₀ + 4*n) = 63^w₀ * (63^4)^n := by rw [Nat.pow_add, Nat.pow_mul]
  have p53 : 53^(w₀ + 4*n) = 53^w₀ * (53^4)^n := by rw [Nat.pow_add, Nat.pow_mul]
  have q1 : 0 < (63^4)^n := Nat.pow_pos (by decide)
  have q2 : 0 < 53^w₀ := Nat.pow_pos (by decide)
  have big : 2^n ≤ Rule30HorizontalDiversity.H (w₀ + 4*n) :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ (H_pos w₀)) (grow n)
  calc A * 63^(w₀ + 4*n) = m * (63^4)^n := by rw [p63, Nat.mul_assoc]
    _ < 2^m * (63^4)^n := Nat.mul_lt_mul_of_pos_right hm (by omega)
    _ ≤ (2*53^4)^n := iter_double (p := 63^4) (q := 2*53^4) (k := 391) quad_key m
    _ = 2^n * (53^4)^n := Nat.mul_pow 2 (53^4) n
    _ ≤ 2^n * (53^4)^n * 53^w₀ := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ Rule30HorizontalDiversity.H (w₀ + 4*n) * ((53^4)^n * 53^w₀) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ big
    _ = Rule30HorizontalDiversity.H (w₀ + 4*n) * 53^(w₀ + 4*n) := by rw [p53, Nat.mul_comm (53^w₀)]

end Ruliology.CellularAutomata.Rule30DrivenSevenCell
