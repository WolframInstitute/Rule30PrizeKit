module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Adjacent Two-Column `(c_d, c_{d+1})` Cone Propagation and Cyclic Collision Persistence

By left-permutivity (`Rule30ZeroBoundary.zrow_inv`), agreement of two zero-boundary evolutions on
adjacent columns `(c_d, c_{d+1})` across `[t0, t0 + N)` propagates deterministically to every
deeper pair `(c_{d+j}, c_{d+j+1})` across `[t0, t0 + N - j)` (`agree_deeper_of_adjacent_agree`).
On `T`-periodic trajectories (`cyc_sound`), any all-phase collision on `(c_d, c_{d+1})` persists
to `(c_{d+j}, c_{d+j+1})` for all `j : Nat` (`cyc_collision_persists`,
`periodic_joint_collision_persists`).
-/

@[expose] public section
set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30PeriodThreeJointDecoders

open Rule30ZeroBoundary (zrow zrow_inv zrow_wall)

/-- **Deterministic Adjacent-Column Cone Propagation.** If `L₁` and `L₂` agree at columns `d` and
`d + 1` on `[t0, t0 + N)`, then for every `j ∈ ℕ` and `i` with `i + j < N`, they agree at columns
`d + j` and `d + j + 1` at time `t0 + i`. -/
theorem agree_deeper_of_adjacent_agree (L₁ L₂ : Nat → Bool) (t0 N d : Nat)
    (h : ∀ i, i < N → zrow L₁ (t0 + i) d = zrow L₂ (t0 + i) d ∧
      zrow L₁ (t0 + i) (d + 1) = zrow L₂ (t0 + i) (d + 1)) :
    ∀ j i, i + j < N →
      zrow L₁ (t0 + i) (d + j) = zrow L₂ (t0 + i) (d + j) ∧
      zrow L₁ (t0 + i) (d + j + 1) = zrow L₂ (t0 + i) (d + j + 1) := by
  intro j
  induction j with
  | zero =>
    intro i hi
    simpa using h i (by omega)
  | succ j ih =>
    intro i hi
    obtain ⟨h0, h1⟩ := ih i (by omega)
    have hnext := (ih (i + 1) (by omega)).2
    refine ⟨h1, ?_⟩
    rw [show d + (j + 1) + 1 = (d + j) + 2 by omega,
        zrow_inv L₁ (t0 + i) (d + j), zrow_inv L₂ (t0 + i) (d + j),
        show t0 + i + 1 = t0 + (i + 1) by omega]
    rw [hnext, h1, h0]

def pk (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => pk f n ||| ((f n).toNat <<< n)

theorem testBit_toNat (b : Bool) (j : Nat) : b.toNat.testBit j = (b && decide (j = 0)) := by
  cases b
  · simp
  · cases j with
    | zero => rfl
    | succ j =>
      cases e : Nat.testBit 1 (j + 1) with
      | false => simp [e]
      | true => have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp e; omega

theorem pk_bit (f : Nat → Bool) : ∀ n i, (pk f n).testBit i = (decide (i < n) && f i)
  | 0, i => by simp [pk]
  | n + 1, i => by
    rw [pk, Nat.testBit_or, pk_bit f n i, Nat.testBit_shiftLeft, testBit_toNat]
    rcases Nat.lt_trichotomy i n with h | h | h
    · simp [h, show i < n + 1 by omega, show ¬ n ≤ i by omega]
    · subst h; cases f i <;> simp
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, show i - n ≠ 0 by omega]

def rot1 (T x : Nat) : Nat := ((x >>> 1) % 2 ^ (T - 1)) ||| ((x.testBit 0).toNat <<< (T - 1))

theorem rot1_bit (T x i : Nat) (hi : i < T) : (rot1 T x).testBit i = x.testBit ((i + 1) % T) := by
  unfold rot1
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft,
    testBit_toNat, Nat.add_comm 1 i]
  by_cases h : i + 1 < T
  · rw [Nat.mod_eq_of_lt h]
    simp [show i < T - 1 by omega, show ¬ T - 1 ≤ i by omega]
  · have e : i = T - 1 := by omega
    subst e
    rw [show T - 1 + 1 = T by omega, Nat.mod_self]
    simp

def cstep (T : Nat) (q : Nat × Nat) : Nat × Nat := (q.2, rot1 T q.2 ^^^ (q.2 ||| q.1))

def cycFrom (T : Nat) (q : Nat × Nat) : Nat → Nat × Nat
  | 0 => q
  | n + 1 => cstep T (cycFrom T q n)

theorem cyc_collision_persists (T : Nat) (q₁ q₂ : Nat × Nat) (d : Nat)
    (h : cycFrom T q₁ d = cycFrom T q₂ d) :
    ∀ j, cycFrom T q₁ (d + j) = cycFrom T q₂ (d + j)
  | 0 => h
  | j + 1 => by
    show cstep T (cycFrom T q₁ (d + j)) = cstep T (cycFrom T q₂ (d + j))
    rw [cyc_collision_persists T q₁ q₂ d h j]

theorem cyc_sound (L : Nat → Bool) (T x H : Nat) (hT : 0 < T)
    (h : ∀ t, t < H → zrow L t 1 = x.testBit (t % T)) :
    ∀ n t, t + n < H →
      zrow L t n = (cycFrom T (0, x) n).1.testBit (t % T) ∧
      zrow L t (n + 1) = (cycFrom T (0, x) n).2.testBit (t % T) := by
  intro n
  induction n with
  | zero =>
    intro t ht
    exact ⟨by simp [cycFrom, zrow_wall], h t (by omega)⟩
  | succ n ih =>
    intro t ht
    obtain ⟨r, s⟩ := ih t (by omega)
    have next := (ih (t + 1) (by omega)).2
    refine ⟨s, ?_⟩
    show _ = (rot1 T (cycFrom T (0, x) n).2 ^^^
      ((cycFrom T (0, x) n).2 ||| (cycFrom T (0, x) n).1)).testBit (t % T)
    rw [Nat.testBit_xor, Nat.testBit_or, rot1_bit T _ _ (Nat.mod_lt _ hT), Nat.mod_add_mod,
      ← next, ← s, ← r]
    exact zrow_inv L t n

/-- **All-Depth Persistence of Periodic Joint Collisions.** If two `T`-periodic depth-1 traces
collide on `(c_d, c_{d+1})` across one time period `0 ≤ t < T`, they collide on `(c_{d+j}, c_{d+j+1})`
for every deeper offset `j ∈ ℕ` across the entire causal cone `t + d + j < H`. -/
theorem periodic_joint_collision_persists (L₁ L₂ : Nat → Bool) (T x₁ x₂ d H : Nat)
    (hT : 0 < T) (hTd : T + d ≤ H)
    (h₁ : ∀ t, t < H → zrow L₁ t 1 = x₁.testBit (t % T))
    (h₂ : ∀ t, t < H → zrow L₂ t 1 = x₂.testBit (t % T))
    (hcol : ∀ t, t < T → zrow L₁ t d = zrow L₂ t d ∧ zrow L₁ t (d + 1) = zrow L₂ t (d + 1)) :
    ∀ j t, t + d + j < H →
      zrow L₁ t (d + j) = zrow L₂ t (d + j) ∧
      zrow L₁ t (d + j + 1) = zrow L₂ t (d + j + 1) := by
  intro j t hlt
  have hper : ∀ i, i < H - d →
      zrow L₁ i d = zrow L₂ i d ∧ zrow L₁ i (d + 1) = zrow L₂ i (d + 1) := by
    intro i hi
    have s1 := cyc_sound L₁ T x₁ H hT h₁ d i (by omega)
    have s2 := cyc_sound L₂ T x₂ H hT h₂ d i (by omega)
    have r1 := cyc_sound L₁ T x₁ H hT h₁ d (i % T) (by have := Nat.mod_lt i hT; omega)
    have r2 := cyc_sound L₂ T x₂ H hT h₂ d (i % T) (by have := Nat.mod_lt i hT; omega)
    rw [Nat.mod_mod] at r1 r2
    obtain ⟨c0, c1⟩ := hcol (i % T) (Nat.mod_lt i hT)
    exact ⟨s1.1.trans (r1.1.symm.trans (c0.trans (r2.1.trans s2.1.symm))),
           s1.2.trans (r1.2.symm.trans (c1.trans (r2.2.trans s2.2.symm)))⟩
  have hag := agree_deeper_of_adjacent_agree L₁ L₂ 0 (H - d) d (by simpa using hper) j t (by omega)
  simpa using hag


end Ruliology.CellularAutomata.Rule30PeriodThreeJointDecoders
