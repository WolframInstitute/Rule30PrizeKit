module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30PeriodThreeEntry
public import Ruliology.CellularAutomata.Rule30PeriodThreeDepthTwelve

/-!
# Joint Two-Depth `(c_d, c_{d+1})` Sideways Decoders & `Depth12` Two-Phase Collisions Beside `001`

1. **Deterministic Two-Column Cone Propagation (`agree_deeper_of_adjacent_agree`,
   `cyc_collision_persists`, `periodic_joint_collision_persists`)**: by left-permutivity
   (`zrow_inv`), agreement on two adjacent columns `(c_d, c_{d+1})` across `[t0, t0 + N)` forces
   agreement on every deeper column `d + j` across `[t0, t0 + N - j)`. On periodic trajectories of
   time period `T`, an all-phase collision on `(c_d, c_{d+1})` persists to `(c_{d+j}, c_{d+j+1})`
   for all `j ∈ ℕ`.
2. **Kernel Completion of `Depth12.allowed` Two-Phase Collisions (`d ∈ {16, 19, 21, 22}`)**:
   proves `no_two_phase_decoder_depth16_depth12` (`(0, 2)`), `no_two_phase_decoder_depth19_depth12`
   (`(0, 1)`), `no_two_phase_decoder_depth21_depth12` (`(0, 1)`), and
   `no_two_phase_decoder_depth22_depth12` (`(0, 2)`), closing the Wave 1/Wave 2 quantifier gap
   under `Rule30PeriodThreeDepthTwelve.allowed`.
3. **Positive Joint `(c_4, c_5)` and `(c_8, c_9)` All-Tail Contraction Decoders & Uniform `d ≤ 13`
   Period Transfer**:
   * `recover_joint_depth4_5`: `K = 1` algebraic decoder recovering both `u_m` and `u_{m+1}` on any
     bare `(0, u_m, 1)` skeleton trace (no forbidden words needed), breaking single-depth complement
     invariance at `d = 4`.
   * `recover_joint_depth8_9` & `recover_joint_depth8_9_skeleton`: `K = 2` (`W_free = 5`) 4-bit
     contraction decoder on `Left001Trace` (and `Depth12.allowed`), plus a 6-bit unconstrained
     skeleton decoder, breaking single-depth complement invariance at `d = 8`.
   * `transfer_period_joint_le_13`: uniform theorem for every `d ≤ 13` transferring any period `P`
     of `(c_d, c_{d+1})` on `Left001Trace` to the depth-1 free stream via `agree_deeper_of_adjacent_agree`.
4. **Separation of the Depth-829 All-Phase Collision Pair at `(829, 830)` (`joint_829_830_separates_x6`)**:
   while `x6 = (111100)^∞` and `σ³x6 = (100111)^∞` collide across all 3 phases at `d = 829`,
   column `830` separates them on finite `Left001Trace` completions.
-/

@[expose] public section
set_option Elab.async false

namespace Ruliology.CellularAutomata.Rule30PeriodThreeJointDecoders

open Rule30ZeroBoundary (zrow zrow_inv zrow_wall complete_near_wall)
open Rule30PeriodThreeEntry (words001)
open Rule30PeriodThreeDepthTwelve (pack allowed tripleBit)

/-! ### 1. Adjacent Two-Column Cone Propagation & Cyclic Persistence -/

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

/-! ### 2. Kernel Formalization of `Depth12.allowed` Two-Phase Collisions (`d ∈ {16, 19, 21, 22}`) -/

def pair (trace : Nat) : Nat → Nat × Nat
  | 0 => (0, trace)
  | n + 1 =>
    let (r, s) := pair trace n
    (s, (s >>> 1) ^^^ (s ||| r))

theorem pair_sound (L : Nat → Bool) (t w n : Nat)
    (h : ∀ j, j < n → zrow L (t + j) 1 = w.testBit j) (d : Nat) :
    ∀ j, d + j < n →
      (pair w d).1.testBit j = zrow L (t + j) d ∧
      (pair w d).2.testBit j = zrow L (t + j) (d + 1) := by
  induction d with
  | zero =>
    intro j hj
    exact ⟨by simp [pair, zrow_wall], (h j (by omega)).symm⟩
  | succ d ih =>
    intro j hj
    obtain ⟨r, s⟩ := ih j (by omega)
    have next := (ih (j + 1) (by omega)).2
    refine ⟨s, ?_⟩
    simp only [pair, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_or]
    rw [Nat.add_comm 1 j, next, s, r, zrow_inv L (t + j) d]
    rfl

def streamFromFree (u : Nat → Bool) (j : Nat) : Bool :=
  if j % 3 = 1 then u (j / 3) else decide (j % 3 = 2)

def colAt (u : Nat → Bool) (d k : Nat) : Nat :=
  (pair (pk (fun j => streamFromFree u (3 * k + j)) (d + 3)) (d - 1)).2

theorem colAt_sound (L u : Nat → Bool) (d k φ : Nat) (hd : 1 ≤ d) (hφ : φ < 3)
    (h : ∀ j, j < d + 3 → zrow L (3 * k + j) 1 = streamFromFree u (3 * k + j)) :
    zrow L (3 * k + φ) d = (colAt u d k).testBit φ := by
  have h' : ∀ j, j < d + 3 →
      zrow L (3 * k + j) 1 = (pk (fun j => streamFromFree u (3 * k + j)) (d + 3)).testBit j := by
    intro j hj
    rw [h j hj, pk_bit]
    simp [hj]
  have e := (pair_sound L (3 * k) _ (d + 3) h' (d - 1) φ (by omega)).2
  rw [show d - 1 + 1 = d by omega] at e
  exact e.symm

theorem periodic_shift (u : Nat → Bool) (p : Nat) (hu : ∀ m, u (m + p) = u m) :
    ∀ q x, u (p * q + x) = u x
  | 0, x => by simp
  | q + 1, x => by
    rw [Nat.mul_succ, show p * q + p + x = (p * q + x) + p by omega, hu, periodic_shift u p hu q x]

theorem colAt_periodic (u : Nat → Bool) (p : Nat) (hu : ∀ m, u (m + p) = u m) (d k : Nat) :
    colAt u d k = colAt u d (k % p) := by
  have hf : (fun j => streamFromFree u (3 * k + j)) =
      (fun j => streamFromFree u (3 * (k % p) + j)) := by
    funext j
    have hdm := Nat.div_add_mod k p
    generalize k % p = c at hdm ⊢
    generalize k / p = q at hdm
    unfold streamFromFree
    rw [show (3 * k + j) % 3 = j % 3 by omega, show (3 * c + j) % 3 = j % 3 by omega,
      show (3 * k + j) / 3 = p * q + (c + j / 3) by omega, show (3 * c + j) / 3 = c + j / 3 by omega,
      periodic_shift u p hu]
  unfold colAt
  rw [hf]

/-- `Depth12.allowed` 9-triple window legality up to block index `B`. -/
def Depth12Trace (L : Nat → Bool) (B : Nat) : Prop :=
  ∀ k, k ≤ B → ∃ w : Fin 512, allowed w.val = true ∧
    ∀ j, j < 27 → zrow L (3 * k + j) 1 = tripleBit w.val j

def win9 (u : Nat → Bool) (r : Nat) : Nat := pk (fun i => u (r + i)) 9

theorem win9_lt (u : Nat → Bool) (r : Nat) : win9 u r < 512 := by
  apply Nat.lt_pow_two_of_testBit (n := 9)
  intro i hi
  unfold win9
  rw [pk_bit]
  simp [show ¬ i < 9 by omega]

theorem depth12Trace_of_periodic (L u : Nat → Bool) (p B : Nat) (hp : 0 < p)
    (hper : ∀ m, u (m + p) = u m)
    (hallow : ∀ r : Fin p, allowed (win9 u r.val) = true)
    (hL : ∀ t, t < 3 * B + 27 → zrow L t 1 = streamFromFree u t) :
    Depth12Trace L B := by
  intro k hk
  refine ⟨⟨win9 u (k % p), win9_lt u (k % p)⟩, hallow ⟨k % p, Nat.mod_lt k hp⟩, fun j hj => ?_⟩
  rw [hL (3 * k + j) (by omega)]
  unfold streamFromFree tripleBit win9
  rw [show (3 * k + j) % 3 = j % 3 by omega, show (3 * k + j) / 3 = k + j / 3 by omega]
  by_cases h1 : j % 3 = 1
  · rw [ite_eq_left h1, ite_eq_left h1, pk_bit]
    simp only [show j / 3 < 9 by omega, decide_true, Bool.true_and]
    have hdm := Nat.div_add_mod k p
    rw [show k + j / 3 = p * (k / p) + (k % p + j / 3) by omega, periodic_shift u p hper]
  · rw [ite_eq_right h1, ite_eq_right h1]

theorem no_two_phase_decoder_of_depth12_collision (uA uB : Nat → Bool) (p : Nat) (hp : 0 < p)
    (hA : ∀ m, uA (m + p) = uA m) (hB : ∀ m, uB (m + p) = uB m)
    (allowA : ∀ r : Fin p, allowed (win9 uA r.val) = true)
    (allowB : ∀ r : Fin p, allowed (win9 uB r.val) = true)
    (d φ₁ φ₂ : Nat) (hd : 1 ≤ d) (h1 : φ₁ < 3) (h2 : φ₂ < 3)
    (agree : ∀ k : Fin p,
      (colAt uA d k.val).testBit φ₁ = (colAt uB d k.val).testBit φ₁ ∧
      (colAt uA d k.val).testBit φ₂ = (colAt uB d k.val).testBit φ₂)
    (j0 : Nat) (differ : uA j0 ≠ uB j0)
    (K r M : Nat) (dec : (Fin K → Bool × Bool) → Bool) :
    ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
      Depth12Trace L (m + K + r + M) →
      dec (fun i => (zrow L (3 * (m + i.val) + φ₁) d, zrow L (3 * (m + i.val) + φ₂) d)) =
        zrow L (3 * (m + r) + 1) 1 := by
  intro hdec
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  let m := p' * r + j0
  have hmr : m + r = (p' + 1) * r + j0 := by
    show p' * r + j0 + r = (p' + 1) * r + j0
    rw [Nat.succ_mul]; omega
  let B := m + K + r + M
  let H := 3 * B + d + 30
  obtain ⟨LA, hLAf, hLAt⟩ := complete_near_wall (fun _ => false) (streamFromFree uA) H
  obtain ⟨LB, hLBf, hLBt⟩ := complete_near_wall (fun _ => false) (streamFromFree uB) H
  have eA := hdec LA m ⟨H, hLAf⟩
    (depth12Trace_of_periodic LA uA (p' + 1) B hp hA allowA (fun t ht => hLAt t (by omega)))
  have eB := hdec LB m ⟨H, hLBf⟩
    (depth12Trace_of_periodic LB uB (p' + 1) B hp hB allowB (fun t ht => hLBt t (by omega)))
  have hobs : (fun i : Fin K => (zrow LA (3 * (m + i.val) + φ₁) d, zrow LA (3 * (m + i.val) + φ₂) d)) =
      (fun i : Fin K => (zrow LB (3 * (m + i.val) + φ₁) d, zrow LB (3 * (m + i.val) + φ₂) d)) := by
    funext i
    have hi := i.isLt
    have ag := agree ⟨(m + i.val) % (p' + 1), Nat.mod_lt _ hp⟩
    have eq1 : zrow LA (3 * (m + i.val) + φ₁) d = zrow LB (3 * (m + i.val) + φ₁) d := by
      rw [colAt_sound LA uA d (m + i.val) φ₁ hd h1 (fun j hj => hLAt _ (by omega)),
          colAt_sound LB uB d (m + i.val) φ₁ hd h1 (fun j hj => hLBt _ (by omega)),
          colAt_periodic uA _ hA, colAt_periodic uB _ hB]
      exact ag.1
    have eq2 : zrow LA (3 * (m + i.val) + φ₂) d = zrow LB (3 * (m + i.val) + φ₂) d := by
      rw [colAt_sound LA uA d (m + i.val) φ₂ hd h2 (fun j hj => hLAt _ (by omega)),
          colAt_sound LB uB d (m + i.val) φ₂ hd h2 (fun j hj => hLBt _ (by omega)),
          colAt_periodic uA _ hA, colAt_periodic uB _ hB]
      exact ag.2
    rw [eq1, eq2]
  rw [hobs] at eA
  have e := eA.symm.trans eB
  rw [hLAt _ (by omega), hLBt _ (by omega)] at e
  unfold streamFromFree at e
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
      show (3 * (m + r) + 1) / 3 = m + r by omega, hmr,
      periodic_shift uA _ hA, periodic_shift uB _ hB] at e
  exact differ e

def u16A (m : Nat) : Bool := decide (1 ≤ m % 8 ∧ m % 8 < 5)
def u16B (m : Nat) : Bool := !u16A m

def u19A (m : Nat) : Bool := decide (1 ≤ m % 8 ∧ m % 8 < 6)
def u19B (m : Nat) : Bool := decide (m % 8 < 2 ∨ 5 ≤ m % 8)

def u21A (m : Nat) : Bool := decide (3 ≤ m % 6)
def u21B (m : Nat) : Bool := decide (1 ≤ m % 6 ∧ m % 6 < 4)

theorem checks_d16 :
    (∀ r : Fin 8, allowed (win9 u16A r.val) = true ∧ allowed (win9 u16B r.val) = true ∧
      (colAt u16A 16 r.val).testBit 0 = (colAt u16B 16 r.val).testBit 0 ∧
      (colAt u16A 16 r.val).testBit 2 = (colAt u16B 16 r.val).testBit 2) := by
  decide +kernel

theorem checks_d19 :
    (∀ r : Fin 8, allowed (win9 u19A r.val) = true ∧ allowed (win9 u19B r.val) = true ∧
      (colAt u19A 19 r.val).testBit 0 = (colAt u19B 19 r.val).testBit 0 ∧
      (colAt u19A 19 r.val).testBit 1 = (colAt u19B 19 r.val).testBit 1) := by
  decide +kernel

theorem checks_d21_22 :
    (∀ r : Fin 6, allowed (win9 u21A r.val) = true ∧ allowed (win9 u21B r.val) = true ∧
      (colAt u21A 21 r.val).testBit 0 = (colAt u21B 21 r.val).testBit 0 ∧
      (colAt u21A 21 r.val).testBit 1 = (colAt u21B 21 r.val).testBit 1 ∧
      (colAt u21A 22 r.val).testBit 0 = (colAt u21B 22 r.val).testBit 0 ∧
      (colAt u21A 22 r.val).testBit 2 = (colAt u21B 22 r.val).testBit 2) := by
  decide +kernel

/-- **No two-phase `(0, 2)` decoder at depth `16` under `Depth12.allowed`.** -/
theorem no_two_phase_decoder_depth16_depth12 (K r M : Nat) (dec : (Fin K → Bool × Bool) → Bool) :
    ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
      Depth12Trace L (m + K + r + M) →
      dec (fun i => (zrow L (3 * (m + i.val)) 16, zrow L (3 * (m + i.val) + 2) 16)) =
        zrow L (3 * (m + r) + 1) 1 :=
  no_two_phase_decoder_of_depth12_collision u16A u16B 8 (by decide)
    (fun m => by unfold u16A; rw [show (m + 8) % 8 = m % 8 by omega])
    (fun m => by unfold u16B u16A; rw [show (m + 8) % 8 = m % 8 by omega])
    (fun s => (checks_d16 s).1) (fun s => (checks_d16 s).2.1)
    16 0 2 (by decide) (by decide) (by decide) (fun s => (checks_d16 s).2.2)
    0 (by decide) K r M dec

/-- **No two-phase `(0, 1)` decoder at depth `19` under `Depth12.allowed`.** -/
theorem no_two_phase_decoder_depth19_depth12 (K r M : Nat) (dec : (Fin K → Bool × Bool) → Bool) :
    ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
      Depth12Trace L (m + K + r + M) →
      dec (fun i => (zrow L (3 * (m + i.val)) 19, zrow L (3 * (m + i.val) + 1) 19)) =
        zrow L (3 * (m + r) + 1) 1 :=
  no_two_phase_decoder_of_depth12_collision u19A u19B 8 (by decide)
    (fun m => by unfold u19A; rw [show (m + 8) % 8 = m % 8 by omega])
    (fun m => by unfold u19B; rw [show (m + 8) % 8 = m % 8 by omega])
    (fun s => (checks_d19 s).1) (fun s => (checks_d19 s).2.1)
    19 0 1 (by decide) (by decide) (by decide) (fun s => (checks_d19 s).2.2)
    0 (by decide) K r M dec

/-- **No two-phase `(0, 1)` decoder at depth `21` under `Depth12.allowed`.** -/
theorem no_two_phase_decoder_depth21_depth12 (K r M : Nat) (dec : (Fin K → Bool × Bool) → Bool) :
    ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
      Depth12Trace L (m + K + r + M) →
      dec (fun i => (zrow L (3 * (m + i.val)) 21, zrow L (3 * (m + i.val) + 1) 21)) =
        zrow L (3 * (m + r) + 1) 1 :=
  no_two_phase_decoder_of_depth12_collision u21A u21B 6 (by decide)
    (fun m => by unfold u21A; rw [show (m + 6) % 6 = m % 6 by omega])
    (fun m => by unfold u21B; rw [show (m + 6) % 6 = m % 6 by omega])
    (fun s => (checks_d21_22 s).1) (fun s => (checks_d21_22 s).2.1)
    21 0 1 (by decide) (by decide) (by decide)
    (fun s => ⟨(checks_d21_22 s).2.2.1, (checks_d21_22 s).2.2.2.1⟩)
    1 (by decide) K r M dec

/-- **No two-phase `(0, 2)` decoder at depth `22` under `Depth12.allowed`.** -/
theorem no_two_phase_decoder_depth22_depth12 (K r M : Nat) (dec : (Fin K → Bool × Bool) → Bool) :
    ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
      Depth12Trace L (m + K + r + M) →
      dec (fun i => (zrow L (3 * (m + i.val)) 22, zrow L (3 * (m + i.val) + 2) 22)) =
        zrow L (3 * (m + r) + 1) 1 :=
  no_two_phase_decoder_of_depth12_collision u21A u21B 6 (by decide)
    (fun m => by unfold u21A; rw [show (m + 6) % 6 = m % 6 by omega])
    (fun m => by unfold u21B; rw [show (m + 6) % 6 = m % 6 by omega])
    (fun s => (checks_d21_22 s).1) (fun s => (checks_d21_22 s).2.1)
    22 0 2 (by decide) (by decide) (by decide)
    (fun s => (checks_d21_22 s).2.2.2.2)
    1 (by decide) K r M dec

/-! ### 3. Positive Joint `(c_4, c_5)` and `(c_8, c_9)` Decoders & Uniform `d ≤ 13` Period Transfer -/

/-- Bare `(0, u_m, 1)` skeleton on `[t0, t0 + N)` without any forbidden gate words. -/
def Skeleton001Trace (L : Nat → Bool) (t0 N : Nat) : Prop :=
  ∀ j, j < N → Rule30EtherThree.fits3 Rule30EtherThree.colPattern001s (j % 3) (zrow L (t0 + j) 1) = true

/-- `Left001` on `[0, H)` in its upstream phases. -/
def Left001Trace (L : Nat → Bool) (H : Nat) : Prop :=
  (∀ t, t < H → Rule30EtherThree.fits3 Rule30EtherThree.colPattern001s (t % 3) (zrow L t 1) = true) ∧
  (∀ k, k % 3 = 1 → ∀ v ∈ words001, k + 3 * v.length ≤ H + 2 →
    ¬ ∀ i, i < v.length → zrow L (k + 3 * i) 1 = !v.getD i false)

theorem skeleton_window_trace (L : Nat → Bool) (t0 n : Nat) (hS : Skeleton001Trace L t0 (3 * n)) :
    ∀ j, j < 3 * n →
      zrow L (t0 + j) 1 = (pk (tripleBit (pk (fun i => zrow L (t0 + 3 * i + 1) 1) n)) (3 * n)).testBit j := by
  intro j hj
  rw [pk_bit]
  simp only [hj, decide_true, Bool.true_and]
  have hf := hS j hj
  rw [Rule30EtherThree.fits3_001s] at hf
  unfold tripleBit
  have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases this with e | e | e
  · simp only [e] at hf ⊢; simpa using hf
  · rw [ite_eq_left e, pk_bit]
    simp only [show j / 3 < n by omega, decide_true, Bool.true_and]
    rw [show t0 + 3 * (j / 3) + 1 = t0 + j by omega]
  · simp only [e] at hf ⊢; simpa using hf

theorem pk_lt_pow2 (f : Nat → Bool) (n : Nat) : pk f n < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit (n := n)
  intro i hi
  rw [pk_bit]
  simp [show ¬ i < n by omega]

theorem skeleton_window_trace_plus1 (L : Nat → Bool) (t0 n : Nat)
    (hS : Skeleton001Trace L t0 (3 * n + 1)) :
    ∀ j, j < 3 * n + 1 →
      zrow L (t0 + j) 1 = (pk (tripleBit (pk (fun i => zrow L (t0 + 3 * i + 1) 1) n)) (3 * n + 1)).testBit j := by
  intro j hj
  rw [pk_bit]
  simp only [hj, decide_true, Bool.true_and]
  have hf := hS j hj
  rw [Rule30EtherThree.fits3_001s] at hf
  unfold tripleBit
  have : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  rcases this with e | e | e
  · simp only [e] at hf ⊢; simpa using hf
  · rw [ite_eq_left e, pk_bit]
    simp only [show j / 3 < n by omega, decide_true, Bool.true_and]
    rw [show t0 + 3 * (j / 3) + 1 = t0 + j by omega]
  · simp only [e] at hf ⊢; simpa using hf

theorem table_joint_4_5 :
    ∀ w : Fin 4,
      let p := pair (pk (tripleBit w.val) 7) 4
      p.2.testBit 2 = w.val.testBit 1 ∧
      xor (p.1.testBit 1) (p.2.testBit 2) = w.val.testBit 0 := by
  decide +kernel

/-- **Positive Joint `(c_4, c_5)` Algebraic Decoder (`K = 1`).** Even without forbidden words,
any 7-tick (`(0, u_m, 1, 0, u_{m+1}, 1, 0)`) skeleton window recovers both `u_{m+1} = zrow L (t + 2) 5`
and `u_m = xor (zrow L (t + 1) 4) (zrow L (t + 2) 5)`, breaking single-depth complement invariance at `d = 4`. -/
theorem recover_joint_depth4_5 (L : Nat → Bool) (t : Nat) (hS : Skeleton001Trace L t 7) :
    zrow L (t + 2) 5 = zrow L (t + 4) 1 ∧
    xor (zrow L (t + 1) 4) (zrow L (t + 2) 5) = zrow L (t + 1) 1 := by
  let u := fun i => zrow L (t + 3 * i + 1) 1
  have hw : pk u 2 < 4 := pk_lt_pow2 u 2
  have htr := skeleton_window_trace_plus1 L t 2 hS
  have r4_1 := (pair_sound L t _ 7 htr 4 1 (by decide)).1
  have r5_2 := (pair_sound L t _ 7 htr 4 2 (by decide)).2
  obtain ⟨e1, e0⟩ := table_joint_4_5 ⟨pk u 2, hw⟩
  dsimp only at e1 e0
  rw [r5_2] at e1 e0
  rw [r4_1] at e0
  have hb0 : (pk u 2).testBit 0 = zrow L (t + 1) 1 := by rw [pk_bit]; rfl
  have hb1 : (pk u 2).testBit 1 = zrow L (t + 4) 1 := by
    rw [pk_bit]; simp [u, show t + 3 * 1 + 1 = t + 4 by omega]
  rw [hb1] at e1
  rw [hb0] at e0
  exact ⟨e1, e0⟩

/-- **Period Transfer via `(c_4, c_5)`.** -/
theorem transfer_period_joint_depth4_5 (L : Nat → Bool) (start K0 P : Nat)
    (hS : ∀ k, K0 ≤ k → Skeleton001Trace L (start + 3 * k) 7)
    (hper4 : ∀ k, K0 ≤ k → zrow L (start + 3 * (k + P) + 1) 4 = zrow L (start + 3 * k + 1) 4)
    (hper5 : ∀ k, K0 ≤ k → zrow L (start + 3 * (k + P) + 2) 5 = zrow L (start + 3 * k + 2) 5)
    (k : Nat) (hk : K0 ≤ k) :
    zrow L (start + 3 * (k + P) + 1) 1 = zrow L (start + 3 * k + 1) 1 := by
  have d1 := (recover_joint_depth4_5 L (start + 3 * (k + P)) (hS (k + P) (by omega))).2
  have d2 := (recover_joint_depth4_5 L (start + 3 * k) (hS k hk)).2
  rw [hper4 k hk, hper5 k hk] at d1
  exact d1.symm.trans d2

def allowedWindow (len w : Nat) : Bool :=
  let avoids (pat width : Nat) := (List.range (len + 1 - width)).all fun j =>
    ((w >>> j) % 2 ^ width) != pat
  avoids 5 3 && avoids 2 3 && avoids 6 4 && avoids 0 5 && avoids 63 6

/-- 4-bit joint `(c_8, c_9)` decoder on 5-triple legal windows (`K = 2`). -/
def dec89 (c8_0 c9_0 c9_2 c9_3 : Bool) : Bool :=
  let code := c8_0.toNat + 2 * c9_0.toNat + 4 * c9_2.toNat + 8 * c9_3.toNat
  [1, 3, 10, 13, 14].contains code

/-- 6-bit joint `(c_8, c_9)` decoder on unconstrained 5-triple `(0, u_m, 1)` skeleton windows. -/
def dec89Skel (c8_0 c8_3 c9_0 c9_2 c9_3 c9_5 : Bool) : Bool :=
  let code := c8_0.toNat + 2 * c8_3.toNat + 4 * c9_0.toNat + 8 * c9_2.toNat +
    16 * c9_3.toNat + 32 * c9_5.toNat
  [10, 15, 17, 20, 32, 33, 38, 39, 44, 45, 48, 53, 58, 59, 62].contains code

theorem table_joint_8_9 :
    ∀ w : Fin 32,
      let p := pair (pk (tripleBit w.val) 15) 8
      (allowedWindow 5 w.val = true →
        dec89 (p.1.testBit 0) (p.2.testBit 0) (p.2.testBit 2) (p.2.testBit 3) = w.val.testBit 0) ∧
      dec89Skel (p.1.testBit 0) (p.1.testBit 3) (p.2.testBit 0) (p.2.testBit 2)
        (p.2.testBit 3) (p.2.testBit 5) = w.val.testBit 4 := by
  decide +kernel

theorem allowedWindow_of_left001 (L : Nat → Bool) (m n : Nat)
    (hL : Left001Trace L (3 * (m + n) + 1)) :
    allowedWindow n (pk (fun i => zrow L (3 * (m + i) + 1) 1) n) = true := by
  have check_pat : ∀ (pat width : Nat) (v : List Bool),
      v ∈ words001 → v.length = width →
      (∀ w : Nat, ((w % 2 ^ width) == pat) =
        ((List.range width).all fun i => w.testBit i == !v.getD i false)) →
      ((List.range (n + 1 - width)).all fun j =>
        (((pk (fun i => zrow L (3 * (m + i) + 1) 1) n >>> j) % 2 ^ width) != pat)) = true := by
    intro pat width v hv hlen hpat
    rw [List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    rw [bne_iff_ne]
    intro heq
    have hb : (((pk (fun i => zrow L (3 * (m + i) + 1) 1) n >>> j) % 2 ^ width) == pat) = true :=
      beq_iff_eq.mpr heq
    rw [hpat, List.all_eq_true] at hb
    refine hL.2 (3 * (m + j) + 1) (by omega) v hv (by omega) fun i hi => ?_
    have e := hb i (List.mem_range.mpr (by omega))
    rw [beq_iff_eq, Nat.testBit_shiftRight, pk_bit] at e
    simp only [show j + i < n by omega, decide_true, Bool.true_and] at e
    rw [show 3 * (m + j) + 1 + 3 * i = 3 * (m + (j + i)) + 1 by omega]
    exact e
  have p1 : [false, true, false] ∈ words001 := by decide
  have p2 : [true, false, true] ∈ words001 := by decide
  have p3 : [true, false, false, true] ∈ words001 := by decide
  have p4 : [true, true, true, true, true] ∈ words001 := by decide
  have p5 : [false, false, false, false, false, false] ∈ words001 := by decide
  have eq_mod : ∀ (pat width : Nat) (v : List Bool),
      (∀ w : Fin (2 ^ width), ((w.val == pat) =
        ((List.range width).all fun i => w.val.testBit i == !v.getD i false))) →
      ∀ w : Nat, ((w % 2 ^ width) == pat) =
        ((List.range width).all fun i => w.testBit i == !v.getD i false) := by
    intro pat width v hfin w
    rw [hfin ⟨w % 2 ^ width, Nat.mod_lt _ (Nat.two_pow_pos width)⟩]
    have hcongr : ∀ l : List Nat, (∀ i ∈ l, i < width) →
        (l.all fun i => (w % 2 ^ width).testBit i == !v.getD i false) =
        (l.all fun i => w.testBit i == !v.getD i false) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.all_cons]
        rw [Nat.testBit_mod_two_pow, decide_eq_true (hl a List.mem_cons_self), Bool.true_and,
            ih (fun i hi => hl i (List.mem_cons_of_mem a hi))]
    exact hcongr (List.range width) (fun i hi => List.mem_range.mp hi)
  unfold allowedWindow
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨check_pat 5 3 [false, true, false] p1 rfl (eq_mod 5 3 _ (by decide)),
            check_pat 2 3 [true, false, true] p2 rfl (eq_mod 2 3 _ (by decide))⟩,
            check_pat 6 4 [true, false, false, true] p3 rfl (eq_mod 6 4 _ (by decide))⟩,
            check_pat 0 5 [true, true, true, true, true] p4 rfl (eq_mod 0 5 _ (by decide))⟩,
            check_pat 63 6 [false, false, false, false, false, false] p5 rfl
              (eq_mod 63 6 _ (by decide))⟩

/-- **Positive Joint `(c_8, c_9)` 4-Bit Contraction Decoder on `Left001Trace` (`K = 2`, `W_free = 5`).**
Recovers `u_m = zrow L (3 * m + 1) 1` from 4 joint cells, breaking `depth4_and_8_complement_invariant` at `d = 8`. -/
theorem recover_joint_depth8_9 (L : Nat → Bool) (m : Nat)
    (hL : Left001Trace L (3 * (m + 5) + 1)) :
    dec89 (zrow L (3 * m) 8) (zrow L (3 * m) 9) (zrow L (3 * m + 2) 9) (zrow L (3 * m + 3) 9) =
      zrow L (3 * m + 1) 1 := by
  have hS : Skeleton001Trace L (3 * m) 15 := fun j hj => by
    have hf := hL.1 (3 * m + j) (by omega)
    rwa [show (3 * m + j) % 3 = j % 3 by omega] at hf
  let u := fun i => zrow L (3 * m + 3 * i + 1) 1
  have hu_eq : pk u 5 = pk (fun i => zrow L (3 * (m + i) + 1) 1) 5 := by
    have : u = fun i => zrow L (3 * (m + i) + 1) 1 := by
      funext i; dsimp [u]; rw [show 3 * m + 3 * i + 1 = 3 * (m + i) + 1 by omega]
    rw [this]
  have hw : pk u 5 < 32 := pk_lt_pow2 u 5
  have hallow : allowedWindow 5 (pk u 5) = true := by
    rw [hu_eq]; exact allowedWindow_of_left001 L m 5 hL
  have htr := skeleton_window_trace L (3 * m) 5 hS
  have r8_0 := (pair_sound L (3 * m) _ 15 htr 8 0 (by decide)).1
  have r9_0 := (pair_sound L (3 * m) _ 15 htr 8 0 (by decide)).2
  have r9_2 := (pair_sound L (3 * m) _ 15 htr 8 2 (by decide)).2
  have r9_3 := (pair_sound L (3 * m) _ 15 htr 8 3 (by decide)).2
  have eqn := (table_joint_8_9 ⟨pk u 5, hw⟩).1 hallow
  dsimp only at eqn
  rw [r8_0, r9_0, r9_2, r9_3] at eqn
  simp only [Nat.add_zero] at eqn
  have hb0 : (pk u 5).testBit 0 = zrow L (3 * m + 1) 1 := by rw [pk_bit]; rfl
  exact eqn.trans hb0

/-- **Unconstrained Skeleton Joint `(c_8, c_9)` Decoder (`K = 2`, `W_free = 5`).** Even without any
forbidden gate words, 6 cells of `(c_8, c_9)` recover `zrow L (t + 13) 1` (`u_4`). -/
theorem recover_joint_depth8_9_skeleton (L : Nat → Bool) (t : Nat) (hS : Skeleton001Trace L t 15) :
    dec89Skel (zrow L t 8) (zrow L (t + 3) 8) (zrow L t 9) (zrow L (t + 2) 9)
      (zrow L (t + 3) 9) (zrow L (t + 5) 9) = zrow L (t + 13) 1 := by
  let u := fun i => zrow L (t + 3 * i + 1) 1
  have hw : pk u 5 < 32 := pk_lt_pow2 u 5
  have htr := skeleton_window_trace L t 5 hS
  have r8_0 := (pair_sound L t _ 15 htr 8 0 (by decide)).1
  have r8_3 := (pair_sound L t _ 15 htr 8 3 (by decide)).1
  have r9_0 := (pair_sound L t _ 15 htr 8 0 (by decide)).2
  have r9_2 := (pair_sound L t _ 15 htr 8 2 (by decide)).2
  have r9_3 := (pair_sound L t _ 15 htr 8 3 (by decide)).2
  have r9_5 := (pair_sound L t _ 15 htr 8 5 (by decide)).2
  have eqn := (table_joint_8_9 ⟨pk u 5, hw⟩).2
  dsimp only at eqn
  rw [r8_0, r8_3, r9_0, r9_2, r9_3, r9_5] at eqn
  simp only [Nat.add_zero] at eqn
  have hb4 : (pk u 5).testBit 4 = zrow L (t + 13) 1 := by
    rw [pk_bit]; simp [u, show t + 3 * 4 + 1 = t + 13 by omega]
  exact eqn.trans hb4

/-- **Uniform Joint `(c_d, c_{d+1})` Period Transfer Across All Depths `d ≤ 13`.**
For every depth `d ≤ 13` (including `d = 0, 4, 8, 13`), if `L` satisfies `Left001Trace` and its
adjacent columns `(c_d, c_{d+1})` repeat after `3 * P` ticks, then `agree_deeper_of_adjacent_agree`
transfers that `3 * P` period to depth `14` and decodes `zrow L (3 * (k + 7 + P) + 1) 1 = zrow L (3 * (k + 7) + 1) 1`. -/
def decode14 (a b c d : Bool) : Bool :=
  let code := 8 * a.toNat + 4 * b.toNat + 2 * c.toNat + d.toNat
  [0, 4, 7, 8, 10, 12, 14].contains code

theorem table14_local : ∀ w : Fin 256, allowedWindow 8 w.val = true →
    let q := (pair (pk (tripleBit w.val) 24) 13).2
    decode14 (q.testBit 1) (q.testBit 4) (q.testBit 7) (q.testBit 10) = w.val.testBit 7 := by
  decide +kernel

theorem recover_depth14_left001 (L : Nat → Bool) (m : Nat)
    (hL : Left001Trace L (3 * (m + 8) + 1)) :
    decode14 (zrow L (3 * m + 1) 14) (zrow L (3 * m + 4) 14)
      (zrow L (3 * m + 7) 14) (zrow L (3 * m + 10) 14) = zrow L (3 * (m + 7) + 1) 1 := by
  have hS : Skeleton001Trace L (3 * m) 24 := fun j hj => by
    have hf := hL.1 (3 * m + j) (by omega)
    rwa [show (3 * m + j) % 3 = j % 3 by omega] at hf
  let u := fun i => zrow L (3 * m + 3 * i + 1) 1
  have hu_eq : pk u 8 = pk (fun i => zrow L (3 * (m + i) + 1) 1) 8 := by
    have : u = fun i => zrow L (3 * (m + i) + 1) 1 := by
      funext i; dsimp [u]; rw [show 3 * m + 3 * i + 1 = 3 * (m + i) + 1 by omega]
    rw [this]
  have hw : pk u 8 < 256 := pk_lt_pow2 u 8
  have hallow : allowedWindow 8 (pk u 8) = true := by
    rw [hu_eq]; exact allowedWindow_of_left001 L m 8 hL
  have htr := skeleton_window_trace L (3 * m) 8 hS
  have r1 := (pair_sound L (3 * m) _ 24 htr 13 1 (by decide)).2
  have r4 := (pair_sound L (3 * m) _ 24 htr 13 4 (by decide)).2
  have r7 := (pair_sound L (3 * m) _ 24 htr 13 7 (by decide)).2
  have r10 := (pair_sound L (3 * m) _ 24 htr 13 10 (by decide)).2
  have eqn := table14_local ⟨pk u 8, hw⟩ hallow
  dsimp only at eqn
  rw [r1, r4, r7, r10] at eqn
  have hb7 : (pk u 8).testBit 7 = zrow L (3 * (m + 7) + 1) 1 := by
    rw [pk_bit]; simp [u, show 3 * m + 3 * 7 + 1 = 3 * (m + 7) + 1 by omega]
  exact eqn.trans hb7

theorem transfer_period_joint_le_13 (L : Nat → Bool) (d k P : Nat) (hd : d ≤ 13)
    (hL : Left001Trace L (3 * (k + P + 8) + 1))
    (hjoint : ∀ i, i < 24 →
      zrow L (3 * (k + P) + i) d = zrow L (3 * k + i) d ∧
      zrow L (3 * (k + P) + i) (d + 1) = zrow L (3 * k + i) (d + 1)) :
    zrow L (3 * (k + 7 + P) + 1) 1 = zrow L (3 * (k + 7) + 1) 1 := by
  have hmono : ∀ H', H' ≤ 3 * (k + P + 8) + 1 → Left001Trace L H' := fun H' hle =>
    ⟨fun t ht => hL.1 t (by omega), fun c hc v hv hlen => hL.2 c hc v hv (by omega)⟩
  have hL1 := recover_depth14_left001 L (k + P) (hmono _ (by omega))
  have hL2 := recover_depth14_left001 L k (hmono _ (by omega))
  -- Compare shifted `zrow (zrow L (3 * P))` against `zrow L` via `zrow_shift`!
  have hshift : ∀ i, i < 24 →
      zrow (zrow L (3 * P)) (3 * k + i) d = zrow L (3 * k + i) d ∧
      zrow (zrow L (3 * P)) (3 * k + i) (d + 1) = zrow L (3 * k + i) (d + 1) := by
    intro i hi
    rw [← Rule30ZeroBoundary.zrow_shift L (3 * P) (3 * k + i) d,
        ← Rule30ZeroBoundary.zrow_shift L (3 * P) (3 * k + i) (d + 1),
        show 3 * P + (3 * k + i) = 3 * (k + P) + i by omega]
    exact hjoint i hi
  have eq14 : ∀ i, i ≤ 10 → zrow L (3 * (k + P) + i) 14 = zrow L (3 * k + i) 14 := by
    intro i hi
    have hag := (agree_deeper_of_adjacent_agree (zrow L (3 * P)) L (3 * k) 24 d hshift
      (13 - d) i (by omega)).2
    rw [show d + (13 - d) + 1 = 14 by omega,
        ← Rule30ZeroBoundary.zrow_shift L (3 * P) (3 * k + i) 14,
        show 3 * P + (3 * k + i) = 3 * (k + P) + i by omega] at hag
    exact hag
  rw [eq14 1 (by omega), eq14 4 (by omega), eq14 7 (by omega), eq14 10 (by omega)] at hL1
  rw [show k + 7 + P = k + P + 7 by omega]
  exact hL1.symm.trans hL2

/-! ### 4. Separation of the Depth-829 All-Phase Collision Pair at `(829, 830)` -/

def x6 (m : Nat) : Bool := decide (m % 6 < 4)
def sh (a m : Nat) : Bool := x6 (m + a)

theorem x6_avoids_mod :
    ∀ r : Fin 6, ∀ v ∈ words001, ¬ ∀ i, i < v.length → x6 (r.val + i) = !v.getD i false := by
  decide

theorem legal_of_x6_shift (L : Nat → Bool) (a H : Nat)
    (h : ∀ t, t < H → zrow L t 1 = streamFromFree (sh a) t) : Left001Trace L H := by
  refine ⟨fun t ht => ?_, fun k hk v hv hlen hall => ?_⟩
  · rw [h t ht, Rule30EtherThree.fits3_001s]
    unfold streamFromFree
    have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases this with e | e | e <;> simp [e]
  · refine x6_avoids_mod ⟨(k / 3 + a) % 6, Nat.mod_lt _ (by decide)⟩ v hv fun i hi => ?_
    have e := hall i hi
    rw [h (k + 3 * i) (by omega)] at e
    unfold streamFromFree sh x6 at e
    unfold x6
    rw [ite_eq_left (by omega), show (k + 3 * i) / 3 = k / 3 + i by omega] at e
    rw [show ((k / 3 + a) % 6 + i) % 6 = (k / 3 + i + a) % 6 by omega]
    exact e

theorem joint_829_830_table :
    (∀ k : Fin 6, ∀ φ : Fin 3,
      (colAt (sh 0) 829 k.val).testBit φ.val = (colAt (sh 3) 829 k.val).testBit φ.val) ∧
    (colAt (sh 0) 830 0).testBit 2 = false ∧
    (colAt (sh 3) 830 0).testBit 2 = true := by
  decide +kernel

/-- **Joint `(829, 830)` Separates `x6` and `σ³x6`.** Although `x6 = (111100)^∞` and `σ³x6 = (100111)^∞`
collide across all three phases at depth `829`, finite `Left001Trace` completions separate at depth `830`
(`zrow LA 2 830 = false ≠ true = zrow LB 2 830`). -/
theorem joint_829_830_separates_x6 (H : Nat) (hH : 833 ≤ H) :
    ∃ LA LB : Nat → Bool,
      (∃ W, ∀ k, W < k → LA k = false) ∧
      (∃ W, ∀ k, W < k → LB k = false) ∧
      Left001Trace LA H ∧ Left001Trace LB H ∧
      (∀ k, 3 * k + 832 ≤ H → ∀ φ, φ < 3 → zrow LA (3 * k + φ) 829 = zrow LB (3 * k + φ) 829) ∧
      zrow LA 2 830 = false ∧ zrow LB 2 830 = true := by
  obtain ⟨LA, hLAf, hLAt⟩ := complete_near_wall (fun _ => false) (streamFromFree (sh 0)) H
  obtain ⟨LB, hLBf, hLBt⟩ := complete_near_wall (fun _ => false) (streamFromFree (sh 3)) H
  have hmod : ∀ a d k, colAt (sh a) d k = colAt (sh a) d (k % 6) := fun a d k =>
    colAt_periodic (sh a) 6 (fun m => by unfold sh x6; rw [show (m + 6 + a) % 6 = (m + a) % 6 by omega]) d k
  refine ⟨LA, LB, ⟨H, hLAf⟩, ⟨H, hLBf⟩,
    legal_of_x6_shift LA 0 H hLAt, legal_of_x6_shift LB 3 H hLBt,
    fun k hk φ hφ => ?_, ?_, ?_⟩
  · rw [colAt_sound LA (sh 0) 829 k φ (by decide) hφ (fun j hj => hLAt _ (by omega)),
        colAt_sound LB (sh 3) 829 k φ (by decide) hφ (fun j hj => hLBt _ (by omega)),
        hmod 0, hmod 3]
    exact joint_829_830_table.1 ⟨k % 6, Nat.mod_lt _ (by decide)⟩ ⟨φ, hφ⟩
  · rw [show (2 : Nat) = 3 * 0 + 2 by rfl,
        colAt_sound LA (sh 0) 830 0 2 (by decide) (by decide) (fun j hj => hLAt _ (by omega))]
    exact joint_829_830_table.2.1
  · rw [show (2 : Nat) = 3 * 0 + 2 by rfl,
        colAt_sound LB (sh 3) 830 0 2 (by decide) (by decide) (fun j hj => hLBt _ (by omega))]
    exact joint_829_830_table.2.2

end Ruliology.CellularAutomata.Rule30PeriodThreeJointDecoders
