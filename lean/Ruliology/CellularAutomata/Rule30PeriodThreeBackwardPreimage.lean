module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30ZeroBoundary
public import Ruliology.CellularAutomata.Rule30PeriodThreeEntry
public import Ruliology.CellularAutomata.Rule30PeriodThreeDepthTwelve

/-!
# Backward Sideways Preimage Structure `(c_{d+1}, c_{d+2}) ↦ c_d` & Bare-Skeleton Uniqueness (`d ≤ 22`)

1. **Exact 1-Step Backward Forcing & Two-Branch Realizability (`zrow_or_eq_xor`,
   `backward_forced_at_white`, `backward_black_consistency`, `backward_consistent_at_black`)**:
   by `zrow_inv`, `(zrow L t (d + 1) || zrow L t d) = xor (zrow L (t + 1) (d + 1)) (zrow L t (d + 2))`.
   Whenever `zrow L t (d + 1) = false`, `zrow L t d` is uniquely forced; whenever
   `zrow L t (d + 1) = true`, consistency requires `xor (zrow L (t + 1) (d + 1)) (zrow L t (d + 2)) = true`
   and both branches `zrow L t d ∈ {false, true}` are realized by finitely supported ZBL starts
   sharing `(zrow _ t (d + 1), zrow _ (t + 1) (d + 1), zrow _ t (d + 2))`.
2. **2-Step ZBL Backward Pruning, Wall Uniqueness & `B1` Linear Contrast
   (`backward_forced_zero_of_next_true`, `backward_two_step_forced_at_black`,
   `wall_backward_forced`, `rule90_backward_unique`, `rule150_backward_unique`)**:
   one step further west (`d = k + 1 ≥ 1`), any tick with `zrow L (t + 1) (k + 1) = true` kills the
   black branch `zrow L t (k + 1) = true` even when `zrow L t (k + 2) = true`; at the wall (`d = 0`),
   `zrow L t 0 = false` forces `zrow L t 2 = xor (zrow L (t + 1) 1) (zrow L t 1)`. By contrast, `B1`
   rules 90 and 150 have unconditionally unique backward steps at both white and black ticks.
3. **Unconstrained `(0, u_m, 1)` Skeleton Preimage Uniqueness & `d ≤ 22` Period Transfer
   (`recover_window8_from_14_15`, `recover_joint_depth22_23_skeleton`,
   `transfer_period_joint_skeleton_le_22`)**:
   even with zero `Left001` forbidden words, `(c_{14}, c_{15})` on 10 ticks bijects onto all 256
   8-bit free windows, `(c_{22}, c_{23})` on 17 ticks uniquely recovers `u_{12}`, and every depth
   `d ≤ 22` (covering `0, 4, 8, 13` and all `Depth12` two-phase collision depths `16, 19, 21, 22`)
   transfers any `3P`-period of `(c_d, c_{d+1})` to the depth-1 free stream on the bare skeleton.
-/

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeBackwardPreimage

open Rule30ZeroBoundary (zrow zrow_inv zrow_wall zrow_shift zrow_det zrow_pivot complete_near_wall FinSupp)
open Rule30PeriodThreeDepthTwelve (tripleBit)

/-- **Left-permutive backward OR identity.** -/
theorem zrow_or_eq_xor (L : Nat → Bool) (t d : Nat) :
    (zrow L t (d + 1) || zrow L t d) = xor (zrow L (t + 1) (d + 1)) (zrow L t (d + 2)) := by
  rw [zrow_inv L t d]
  cases zrow L (t + 1) (d + 1) <;> cases (zrow L t (d + 1) || zrow L t d) <;> rfl

/-- **Exact backward forcing at white ticks (`c_{d+1}(t) = false`).** -/
theorem backward_forced_at_white (L : Nat → Bool) (t d : Nat)
    (hw : zrow L t (d + 1) = false) :
    zrow L t d = xor (zrow L (t + 1) (d + 1)) (zrow L t (d + 2)) := by
  have h := zrow_or_eq_xor L t d
  rw [hw, Bool.false_or] at h
  exact h

/-- **Necessary local consistency at black ticks (`c_{d+1}(t) = true`).** -/
theorem backward_black_consistency (L : Nat → Bool) (t d : Nat)
    (hb : zrow L t (d + 1) = true) :
    xor (zrow L (t + 1) (d + 1)) (zrow L t (d + 2)) = true := by
  have h := zrow_or_eq_xor L t d
  rw [hb, Bool.true_or] at h
  exact h.symm

/-- **Algebraic two-branch freedom at black ticks.** When `c_{d+1}(t) = true`, both `b = false` and
`b = true` satisfy `(true || b) = xor c_fut c_deep` iff `xor c_fut c_deep = true`. -/
theorem backward_local_at_black (c_fut c_deep b : Bool) :
    ((true || b) = xor c_fut c_deep) ↔ xor c_fut c_deep = true := by
  cases c_fut <;> cases c_deep <;> cases b <;> decide

private theorem tune_at_depth (c : Nat → Bool) (L : Nat → Bool) (H t' m : Nat) (target : Bool)
    (hF : FinSupp L) (hH : t' + m < H) (hL : ∀ s, s < H → zrow L s 1 = c s) :
    ∃ (c' : Nat → Bool) (L' : Nat → Bool),
      FinSupp L' ∧
      (∀ s, s < H → zrow L' s 1 = c' s) ∧
      (∀ s, s < t' + m → c' s = c s) ∧
      zrow L' t' (m + 1) = target := by
  by_cases hok : zrow L t' (m + 1) = target
  · exact ⟨c, L, hF, hL, fun _ _ => rfl, hok⟩
  · let c' : Nat → Bool := fun s => if s = t' + m then !c s else c s
    obtain ⟨L', hL'z, hL'c⟩ := complete_near_wall (fun _ => false) c' H
    have hF' : FinSupp L' := ⟨H + 1, fun k hk => hL'z k (by omega)⟩
    have hag : ∀ i, i < m → zrow L (t' + i) 1 = zrow L' (t' + i) 1 := by
      intro i hi
      rw [hL (t' + i) (by omega), hL'c (t' + i) (by omega)]
      simp [c']; omega
    have hpiv := zrow_pivot L L' m t' hag
    rw [hL (t' + m) hH, hL'c (t' + m) hH] at hpiv
    simp only [c', ↓reduceIte] at hpiv
    have hxor : xor (c (t' + m)) (!c (t' + m)) = true := by cases c (t' + m) <;> rfl
    rw [hxor] at hpiv
    have htarget : zrow L' t' (m + 1) = target := by
      revert hpiv hok
      cases zrow L t' (m + 1) <;> cases zrow L' t' (m + 1) <;> cases target <;> decide
    refine ⟨c', L', hF', hL'c, fun s hs => ?_, htarget⟩
    simp [c']; omega

/-- **Realized two-branch ambiguity at black ticks (`backward_consistent_at_black`).**
For every time `t` and positive depth `d ≥ 1`, there exist two finitely supported ZBL starts
`L₀, L₁` with `zrow L₀ t (d + 1) = zrow L₁ t (d + 1) = true`, matching `(t + 1, d + 1)` and
`(t, d + 2)` cells, yet opposite `zrow L₀ t d = false` and `zrow L₁ t d = true`. -/
theorem backward_consistent_at_black (t d : Nat) (hd : 1 ≤ d) :
    ∃ L₀ L₁ : Nat → Bool,
      FinSupp L₀ ∧ FinSupp L₁ ∧
      zrow L₀ t (d + 1) = true ∧ zrow L₁ t (d + 1) = true ∧
      zrow L₀ (t + 1) (d + 1) = zrow L₁ (t + 1) (d + 1) ∧
      zrow L₀ t (d + 2) = zrow L₁ t (d + 2) ∧
      zrow L₀ t d = false ∧ zrow L₁ t d = true := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  let H := t + k + 4
  let c₀ : Nat → Bool := fun _ => false
  obtain ⟨M₀, hM₀z, hM₀c⟩ := complete_near_wall (fun _ => false) c₀ H
  have hFM₀ : FinSupp M₀ := ⟨H + 1, fun j hj => hM₀z j (by omega)⟩
  obtain ⟨c₁, M₁, hFM₁, hM₁c, _, hM₁_val⟩ :=
    tune_at_depth c₀ M₀ H t k false hFM₀ (by omega) hM₀c
  obtain ⟨cA, LA, hFLA, hLAc, hcA_ag, hLA_d1⟩ :=
    tune_at_depth c₁ M₁ H t (k + 1) true hFM₁ (by omega) hM₁c
  have hLA_d : zrow LA t (k + 1) = false := by
    rw [zrow_det LA M₁ (k + 1) t (fun i hi => by
      rw [hLAc (t + i) (by omega), hM₁c (t + i) (by omega)]; exact hcA_ag (t + i) (by omega))]
    exact hM₁_val
  obtain ⟨d₁, N₁, hFN₁, hN₁c, _, hN₁_val⟩ :=
    tune_at_depth c₀ M₀ H t k true hFM₀ (by omega) hM₀c
  obtain ⟨d₂, N₂, hFN₂, hN₂c, hd₂_ag, hN₂_d1⟩ :=
    tune_at_depth d₁ N₁ H t (k + 1) true hFN₁ (by omega) hN₁c
  have hN₂_d : zrow N₂ t (k + 1) = true := by
    rw [zrow_det N₂ N₁ (k + 1) t (fun i hi => by
      rw [hN₂c (t + i) (by omega), hN₁c (t + i) (by omega)]; exact hd₂_ag (t + i) (by omega))]
    exact hN₁_val
  obtain ⟨d₃, LB, hFLB, hLBc, hd₃_ag, hLB_fut⟩ :=
    tune_at_depth d₂ N₂ H (t + 1) (k + 1) (zrow LA (t + 1) (k + 2)) hFN₂ (by omega) hN₂c
  have hLB_d : zrow LB t (k + 1) = true := by
    rw [zrow_det LB N₂ (k + 1) t (fun i hi => by
      rw [hLBc (t + i) (by omega), hN₂c (t + i) (by omega)]; exact hd₃_ag (t + i) (by omega))]
    exact hN₂_d
  have hLB_d1 : zrow LB t (k + 2) = true := by
    rw [zrow_det LB N₂ (k + 2) t (fun i hi => by
      rw [hLBc (t + i) (by omega), hN₂c (t + i) (by omega)]; exact hd₃_ag (t + i) (by omega))]
    exact hN₂_d1
  have hdeep : zrow LA t (k + 3) = zrow LB t (k + 3) := by
    rw [show k + 3 = (k + 1) + 2 from rfl, zrow_inv LA t (k + 1), zrow_inv LB t (k + 1)]
    rw [hLA_d1, hLB_d1, Bool.true_or, Bool.true_or, hLB_fut]
  exact ⟨LA, LB, hFLA, hFLB, hLA_d1, hLB_d1, hLB_fut.symm, hdeep, hLA_d, hLB_d⟩

/-- **Next-tick black pruning.** At any depth `k + 1 ≥ 1`, if `zrow L t (k + 2) = true` and
`zrow L (t + 1) (k + 1) = true`, then `zrow L t (k + 1)` is forced to `false`. -/
theorem backward_forced_zero_of_next_true (L : Nat → Bool) (t k : Nat)
    (hb : zrow L t (k + 2) = true) (hnext : zrow L (t + 1) (k + 1) = true) :
    zrow L t (k + 1) = false := by
  cases h : zrow L t (k + 1)
  · rfl
  · have hc := backward_black_consistency L t k h
    rw [hnext, hb] at hc
    cases hc

/-- **2-step ZBL backward forcing across a black tick.** Even when `zrow L t (k + 2) = true`,
a white tick at `(t + 1, k + 2)` with `xor (zrow L (t + 2) (k + 2)) (zrow L (t + 1) (k + 3)) = true`
forces `zrow L (t + 1) (k + 1) = true` and hence uniquely forces `zrow L t (k + 1) = false`. -/
theorem backward_two_step_forced_at_black (L : Nat → Bool) (t k : Nat)
    (hb : zrow L t (k + 2) = true)
    (hw1 : zrow L (t + 1) (k + 2) = false)
    (hxor1 : xor (zrow L (t + 2) (k + 2)) (zrow L (t + 1) (k + 3)) = true) :
    zrow L t (k + 1) = false := by
  have h1 := backward_forced_at_white L (t + 1) (k + 1) hw1
  rw [show t + 1 + 1 = t + 2 by omega, show k + 1 + 2 = k + 3 by omega, hxor1] at h1
  exact backward_forced_zero_of_next_true L t k hb h1

/-- **Wall backward uniqueness (`d = 0`).** Because `zrow L t 0 = false`, `zrow L t 2` and
`(zrow L t 1, zrow L (t + 1) 1)` satisfy an exact XOR relation with zero branching. -/
theorem wall_backward_forced (L : Nat → Bool) (t : Nat) :
    zrow L t 2 = xor (zrow L (t + 1) 1) (zrow L t 1) := by
  rw [zrow_inv L t 0, zrow_wall, Bool.or_false]

def evolG (g : Bool → Bool → Bool) (x : Int → Bool) : Nat → Int → Bool
  | 0, p => x p
  | t + 1, p => xor (evolG g x t (p - 1)) (g (evolG g x t p) (evolG g x t (p + 1)))

/-- **`B1` Barrier Contrast (Rule 90).** Because `g90 b c = c` is bi-permutive, backward sideways
step `(c_p, c_{p+1}) ↦ c_{p-1}` — AND forward-east step `(c_{p-1}, c_p) ↦ c_{p+1}` — is
unconditionally unique at both white and black ticks without any `001` skeleton. -/
theorem rule90_backward_unique (x : Int → Bool) (t : Nat) (p : Int) :
    evolG (fun _ r => r) x t (p + 1) = xor (evolG (fun _ r => r) x (t + 1) p) (evolG (fun _ r => r) x t (p - 1)) := by
  show evolG (fun _ r => r) x t (p + 1) = xor (xor (evolG (fun _ r => r) x t (p - 1)) (evolG (fun _ r => r) x t (p + 1))) (evolG (fun _ r => r) x t (p - 1))
  cases evolG (fun _ r => r) x t (p - 1) <;> cases evolG (fun _ r => r) x t (p + 1) <;> rfl

/-- **`B1` Barrier Contrast (Rule 150).** Because `g150 b c = xor b c` is bi-permutive, every
adjacent pair `(c_{p-1}, c_p)` determines `c_{p+1}` (and `(c_p, c_{p+1})` determines `c_{p-1}`)
with zero black-tick branching. -/
theorem rule150_backward_unique (x : Int → Bool) (t : Nat) (p : Int) :
    evolG xor x t (p + 1) = xor (evolG xor x (t + 1) p) (xor (evolG xor x t (p - 1)) (evolG xor x t p)) := by
  show evolG xor x t (p + 1) = xor (xor (evolG xor x t (p - 1)) (xor (evolG xor x t p) (evolG xor x t (p + 1)))) (xor (evolG xor x t (p - 1)) (evolG xor x t p))
  cases evolG xor x t (p - 1) <;> cases evolG xor x t p <;> cases evolG xor x t (p + 1) <;> rfl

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

theorem pk_lt_pow2 (f : Nat → Bool) (n : Nat) : pk f n < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit (n := n)
  intro i hi; rw [pk_bit]; simp [show ¬ i < n by omega]

theorem testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = xor (a.testBit i) (b.testBit i) := Nat.testBit_xor a b i
theorem testBit_shr' (a b i : Nat) : (Nat.shiftRight a b).testBit i = a.testBit (b + i) := Nat.testBit_shiftRight a
theorem testBit_shl' (a b i : Nat) : (Nat.shiftLeft a b).testBit i = (decide (b ≤ i) && a.testBit (i - b)) := Nat.testBit_shiftLeft a

def pair (trace : Nat) : Nat → Nat × Nat
  | 0 => (0, trace)
  | n + 1 =>
    let (r, s) := pair trace n
    (s, Nat.xor (Nat.shiftRight s 1) (Nat.lor s r))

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
    simp only [pair, testBit_xor', testBit_shr', testBit_lor']
    rw [Nat.add_comm 1 j, next, s, r, zrow_inv L (t + j) d]
    rfl

def Skeleton001Trace (L : Nat → Bool) (t0 N : Nat) : Prop :=
  ∀ j, j < N → Rule30EtherThree.fits3 Rule30EtherThree.colPattern001s (j % 3) (zrow L (t0 + j) 1) = true

theorem skeleton_window_trace (L : Nat → Bool) (t0 n : Nat) (hS : Skeleton001Trace L t0 (3 * n)) :
    ∀ j, j < 3 * n →
      zrow L (t0 + j) 1 = (pk (tripleBit (pk (fun i => zrow L (t0 + 3 * i + 1) 1) n)) (3 * n)).testBit j := by
  intro j hj
  rw [pk_bit]; simp only [hj, decide_true, Bool.true_and]
  have hf := hS j hj; rw [Rule30EtherThree.fits3_001s] at hf
  unfold tripleBit
  rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with e | e | e
  · simp only [e] at hf ⊢; simpa using hf
  · simp only [e, ↓reduceIte]; rw [pk_bit]; simp only [show j / 3 < n by omega, decide_true, Bool.true_and]
    rw [show t0 + 3 * (j / 3) + 1 = t0 + j by omega]
  · simp only [e] at hf ⊢; simpa using hf

theorem agree_deeper_of_adjacent_agree (L₁ L₂ : Nat → Bool) (t0 N d : Nat)
    (h : ∀ i, i < N → zrow L₁ (t0 + i) d = zrow L₂ (t0 + i) d ∧
      zrow L₁ (t0 + i) (d + 1) = zrow L₂ (t0 + i) (d + 1)) :
    ∀ j i, i + j < N →
      zrow L₁ (t0 + i) (d + j) = zrow L₂ (t0 + i) (d + j) ∧
      zrow L₁ (t0 + i) (d + j + 1) = zrow L₂ (t0 + i) (d + j + 1) := by
  intro j; induction j with
  | zero => intro i hi; simpa using h i (by omega)
  | succ j ih =>
    intro i hi
    obtain ⟨h0, h1⟩ := ih i (by omega)
    have hnext := (ih (i + 1) (by omega)).2
    refine ⟨h1, ?_⟩
    rw [show d + (j + 1) + 1 = (d + j) + 2 by omega,
        zrow_inv L₁ (t0 + i) (d + j), zrow_inv L₂ (t0 + i) (d + j),
        show t0 + i + 1 = t0 + (i + 1) by omega, hnext, h1, h0]

def obs14FromPair (p : Nat × Nat) : Nat :=
  (p.1 % 2 ^ 10) ||| ((p.2 % 2 ^ 10) <<< 10)

def bm14_0 : Nat := 0x69082074448280900d2c00200128114440901329b4a415b2b0442814400a0501a64821300a0660a4a1004303a8a31c084104b094d0280032448122d008120161800454954b40049d409308040a144820142a082264888020d9480129c1060c00113301c240007e421000008a140508c101f0000680882190c144d89000e31908a420886606006c0e02410760c560000c0bf06105840050ac2a10a426c480006e11500842925491503c24060390b043141200058122280c9831a648460b64826003902890b001f9c3828019314202040c0002002e13a8301014308040d4442010b841220190248806005600340208a034430c5d65021038008002bb4420014085

def dec14Bit0 (obs : Nat) : Bool :=
  bm14_0.testBit (((obs * 239081663) >>> 19) &&& 2047) &&
  bm14_0.testBit (((obs * 53710185) >>> 19) &&& 2047) &&
  bm14_0.testBit (((obs * 590620971) >>> 19) &&& 2047) &&
  bm14_0.testBit (((obs * 525901257) >>> 19) &&& 2047) &&
  bm14_0.testBit (((obs * 479341423) >>> 19) &&& 2047)

def bm14_1 : Nat := 0x91e1a30420400a549a499454131c0041000056c8000a0888d4001655702a7045a4dc018184541012b016cc34210c8844a12870c340360a34142879f8700201408422d0102085a240b0300b0882018000880da4a043938480200112905088004012440042586480c178006a082a004788010002092c80000288105524ce2400010c49248c1012004849d00533200c08000090555081082108c93c0084c0d428e3020100e004ca2c0240d0062100a8104809a610581760067040a680423242298029114981000ca820c8028021080c10282a004290124924e403c77111480410408d1081b0ca486135448c108086c0f0028004b0e5890810415c1d0048c08a0114

def dec14Bit1 (obs : Nat) : Bool :=
  bm14_1.testBit (((obs * 427000597) >>> 19) &&& 2047) &&
  bm14_1.testBit (((obs * 900911955) >>> 19) &&& 2047) &&
  bm14_1.testBit (((obs * 473392625) >>> 19) &&& 2047) &&
  bm14_1.testBit (((obs * 964669077) >>> 19) &&& 2047) &&
  bm14_1.testBit (((obs * 597409993) >>> 19) &&& 2047)

def bm14_2 : Nat := 0x43282001a00ab845488ba00010807001185e215071a6b0ccbc02cc0024c00090a0db809261401808080200496e20d001490400d50a1460041c10c88000c00520a8000f24c2a34200c46928919901ac17302d0804821010a5a1a92124050450041903802808090028c000818088140044009301b323124a120003248040288982104091690100104041c242004400045a66a820088e00a286ae1d1030b0960010014300835600208002440000630090d49200152304100324e22201ca000116210a1b2d42026a881660ad2203003834836885821a040181250a33a020009c10081800211053c1a06881a06400038511a98060254423143130a001c203e4018008

def dec14Bit2 (obs : Nat) : Bool :=
  bm14_2.testBit (((obs * 333889689) >>> 19) &&& 2047) &&
  bm14_2.testBit (((obs * 462382781) >>> 19) &&& 2047) &&
  bm14_2.testBit (((obs * 722831293) >>> 19) &&& 2047) &&
  bm14_2.testBit (((obs * 219494903) >>> 19) &&& 2047) &&
  bm14_2.testBit (((obs * 199170185) >>> 19) &&& 2047)

def bm14_3 : Nat := 0x842402000661021004a00010a9400006505004424390400000008a1289050083080304527810c0045200272980e1104162d408118c30c0acef80482d2b096048282aa002091c000e040ca84c06200c44201836c2ac10410431182618104604004058105084091a18011207408808c0294a360b065041b405054c1c18401e000d42812100082d48b54091a0340621c21801403144345202014395a4b80651508041001940228c3681a04834188200c0c34100100148221022493424004c8540001010e54020027a600a2427988610824111484040018004339416c80288018281880a02888899200048133e5ac120f00283b4020e954c52600c60246004132008

def dec14Bit3 (obs : Nat) : Bool :=
  bm14_3.testBit (((obs * 93309105) >>> 19) &&& 2047) &&
  bm14_3.testBit (((obs * 986607411) >>> 19) &&& 2047) &&
  bm14_3.testBit (((obs * 268062141) >>> 19) &&& 2047) &&
  bm14_3.testBit (((obs * 812896393) >>> 19) &&& 2047) &&
  bm14_3.testBit (((obs * 169222133) >>> 19) &&& 2047)

def bm14_4 : Nat := 0x88a98042014600b114dc432425448a832e5142b1010a0003cf14044b4001004106f0c803002912a004a014a010c400080800b8008621d0448000ee1800020189201260a8481400000c0904104010921304b456a8b845220621911b0451001809800b1a06083501a3038921400e96004230432841f8c0000a101011501a0191001a20a0405b02184848089d040c305088201c21a44c80099342c0438273621cd02030eac7202090032a80420021010008535a04c09888012b0cc882e44f10733301b209031610000051140010008da041825010042454102058d22c0000160082180d00001064000e4e10a8c41b300c221c34040810f630ca8083a0344580430c

def dec14Bit4 (obs : Nat) : Bool :=
  bm14_4.testBit (((obs * 629595553) >>> 19) &&& 2047) &&
  bm14_4.testBit (((obs * 776605305) >>> 19) &&& 2047) &&
  bm14_4.testBit (((obs * 412936599) >>> 19) &&& 2047) &&
  bm14_4.testBit (((obs * 149368553) >>> 19) &&& 2047) &&
  bm14_4.testBit (((obs * 98407117) >>> 19) &&& 2047)

def bm14_5 : Nat := 0x21f0110c0021003488a401048805826006854185988e0011109589003465406c30788c010307252003a4820013902008190028c240240a54020824010043018038230138c82912009a00440c40862c00620aa2080846214b8874405105c128440a5801084424ca9100133448b44160101b81c28122037c000108ba8f0c564008b0806200f40c40244a200810256c8a30808270c208bdaa2440f43409a8290a012c1c0355810800a3502093540c087628402e0295d80a4002004f10409c804248800101c65640c00304414402004028084d924c4a4431742912410008958000b47180001070a1232c09100c02055245980f0441c01c0200b00239602800e06400

def dec14Bit5 (obs : Nat) : Bool :=
  bm14_5.testBit (((obs * 489407815) >>> 19) &&& 2047) &&
  bm14_5.testBit (((obs * 621455911) >>> 19) &&& 2047) &&
  bm14_5.testBit (((obs * 171351961) >>> 19) &&& 2047) &&
  bm14_5.testBit (((obs * 499914621) >>> 19) &&& 2047) &&
  bm14_5.testBit (((obs * 216898921) >>> 19) &&& 2047)

def bm14_6 : Nat := 0x520e2018213002c2990611015bf0884408a400500846045c252817eb0940021d0848e4885880800112c1867828415a24800450a4e8820108142580096a08a98a8b9588a0424a40860018e2001101540214021f43200904a00952302c08a828949040b169481783222da6260b02a408280518e1015007288150d800448000b50000a0011c00166519508dc1c0318121d4007452011208302211106881006512012c045201048203b3a170000101eb08030c062090040020c382b46209900010088020080000090610185116821091200cb18082403a104007801224280615406202a000882b6044f1410e8939990ca042208cd680388289843400821902802084

def dec14Bit6 (obs : Nat) : Bool :=
  bm14_6.testBit (((obs * 816314859) >>> 19) &&& 2047) &&
  bm14_6.testBit (((obs * 596943773) >>> 19) &&& 2047) &&
  bm14_6.testBit (((obs * 973691209) >>> 19) &&& 2047) &&
  bm14_6.testBit (((obs * 783471137) >>> 19) &&& 2047) &&
  bm14_6.testBit (((obs * 349297013) >>> 19) &&& 2047)

def bm14_7 : Nat := 0x840560014200798188002115200080004c4050100375108521d0cc111028001c4220042005002aaad92008201100000d08300fd304809080152155821402334100095c141b270d0887940601370c426a4c240400a69211e4c300145e3c8010000099385c0c1840420490901e250a188489032404021f85128c48a0161680011cbc641568a029708288808c222b08020824041881c038e000140829001c31ca4003ab940001000949900912508021404b92a004002044c4041b4a4b04428300284c45104a420a4001081c01a4061c62a188240e4600a582044021194d740a00317004425440030a46804e6d2031c4558fc844c904849840259a033210144d4

def dec14Bit7 (obs : Nat) : Bool :=
  bm14_7.testBit (((obs * 794957573) >>> 19) &&& 2047) &&
  bm14_7.testBit (((obs * 762938025) >>> 19) &&& 2047) &&
  bm14_7.testBit (((obs * 449912919) >>> 19) &&& 2047) &&
  bm14_7.testBit (((obs * 573330499) >>> 19) &&& 2047) &&
  bm14_7.testBit (((obs * 153335723) >>> 19) &&& 2047)

def dec14All8 (obs : Nat) : Nat :=
  (dec14Bit0 obs).toNat |||
  ((dec14Bit1 obs).toNat <<< 1) |||
  ((dec14Bit2 obs).toNat <<< 2) |||
  ((dec14Bit3 obs).toNat <<< 3) |||
  ((dec14Bit4 obs).toNat <<< 4) |||
  ((dec14Bit5 obs).toNat <<< 5) |||
  ((dec14Bit6 obs).toNat <<< 6) |||
  ((dec14Bit7 obs).toNat <<< 7)

theorem dec14All8_table : ∀ u : Fin 256,
    dec14All8 (obs14FromPair (pair (pk (tripleBit u.val) 24) 14)) = u.val := by
  decide +kernel

theorem obs14FromPair_eq_pk (L : Nat → Bool) (t w : Nat)
    (htr : ∀ j, j < 24 → zrow L (t + j) 1 = w.testBit j) :
    obs14FromPair (pair w 14) =
      (pk (fun j => zrow L (t + j) 14) 10) ||| ((pk (fun j => zrow L (t + j) 15) 10) <<< 10) := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold obs14FromPair
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, pk_bit, pk_bit]
  by_cases hi10 : i < 10
  · have hps := pair_sound L t w 24 htr 14 i (by omega)
    have hge : ¬ 10 ≤ i := by omega
    simp [hi10, hge, hps.1]
  · have hge : 10 ≤ i := by omega
    by_cases hi20 : i - 10 < 10
    · have hps := pair_sound L t w 24 htr 14 (i - 10) (by omega)
      simp [hi10, hge, hi20, hps.2]
    · simp [hi10, hge, hi20]

/-- **Full 8-Bit Window Bijection from `(c_{14}, c_{15})` on Bare `(0, u_m, 1)` Skeleton.**
Even without any `Left001` forbidden words, 10 ticks of `(c_{14}, c_{15})` uniquely recover
all 8 free bits `zrow L (t + 3 * r + 1) 1` (`0 ≤ r < 8`). -/
theorem recover_window8_from_14_15 (L : Nat → Bool) (t r : Nat) (hr : r < 8)
    (hS : Skeleton001Trace L t 24) :
    (dec14All8 ((pk (fun j => zrow L (t + j) 14) 10) ||| ((pk (fun j => zrow L (t + j) 15) 10) <<< 10))).testBit r =
      zrow L (t + 3 * r + 1) 1 := by
  let u := fun i => zrow L (t + 3 * i + 1) 1
  have hw : pk u 8 < 256 := pk_lt_pow2 u 8
  have htr := skeleton_window_trace L t 8 hS
  have heq := obs14FromPair_eq_pk L t _ htr
  have hdec := dec14All8_table ⟨pk u 8, hw⟩
  dsimp only at hdec
  rw [← heq, hdec, pk_bit]
  simp [u, hr]

@[irreducible] def bm22 : Nat := 0x1200f590f218a727233528de505acdca52680d741711852444de410ba010e8708fec2bc4489dd84f1424640b16a0545649042d001c53d115e29c00156024c02a0a855e863830620407c6e9211000e643642376b53d1bdec04d060477886a008214983a334809888a99b05512250eae211025e6753242088a3159aefa813c4a240169230a41f5456004448e658800846c0714ab0a7893ab58600a0483a7adea21041c90d685a0c0b512d1887a2b6bb6caa523020969d09e6ccd6111048290030392f6cba113070640694e073726849d5810434a4600fbad21d2058e8a98bc81b4403802522cc451c02282953010923893006b22bcc6de7920490bd2826060882133d02688542f4b20c7241554d814e44502cf626461806a7b4112c018a66684010b1c21d096a92416318b49221299402c20612468080f4629058d53c000c0d2c9894d1ba2e8508b09c6075010813a792535896004ac685cc2b544ab6f08b9abb07802ab307a058a774d4eee619c2ac0846012f487db2138180f080c668067042795e9820c998a6240852c394b3d10489674a121903341b14a21c4c8400058400021cdc6624a26ad267144844189230766a1e8c1fe4c0821d1f254cb88914f4152576f50443c2c74629f0806300b05ca41b62c2650831129251623a5439a744eed0de19015558914e05950a3661b04141906e040478840409414c42050a8aab65659883100248a02b21545324040629146010c0b8d99863190d90519d03c853280f5135652f02a3a8004091e3002040cc2c7a8ea1947941b020c0c400000a21506ad220c5961465c089cf8731f1d9b313deb8d04a2a0150802fd016911d3f7d7401a8e34c3040c8820aae60b9fba9cb64e0b0915c4044c10c9a280161a14233508016cb9e387921c740a9e37e5139910042280a1b01caadbd028ccfa2150ca0646995c0a578941150ad35a2493c40b307260162da0a01261208d7c8041cc4d4e7411c22501700cf1012b833e8c016a11d7e0d943900ea3f1b6b21913226500c035a6455a2015cc3b84a88006832a84af20b80a0521cd0054854004c806380d00889b7003915440ab21a569a1a002683f000e23d64c4a05504f900da800027301c291e8a2488142ce2a160585ed0128b31142c186080d132092040b30f5016da13b1ac16900a8c4888996c4c000e04008520d0222551cdf06a1b52a409aab3053840400e2cbd0ac15c10385cc2bc8ad02c24ac28f8c2282a9566a6e92a814324b928252936186ac4e718b8d28ec86c06a2d8945562cf4120d00073516c12133000ef52a9948484036503434b2dd724d54857b0675e08862b0e086a83fa3d3009bf471100109cd405d005813f24a10062790def4a8d9406067080272150ac851a05ce472a298068c2109b516b52052a8fb1b801820ef128a6070126835a0108e90420b135300aa096a0521902e5951d10a09b41004009ca9d2441a2231142801072c113372093821835c70c89dd70bccc9480c002cb1dc1490d0a60b354c1293c413004804284545283f396cc7f1981b200290d0278fec10d04809642414770671a5719cde1c0f1370542fa1606ea55114081306721055913af860b4bb041120901846625160b60b522298820a8ec0a2038a0e0f82c98ae97210d24a480dfb0878959287b011f98aac135840ae53802c0c704962dcdd3820ea26b299141c002329e8c26134322c8e98c082d08556249169663e2081d0406295011c0dc8fe83158f5cd5506844624c04c0ca86c38aaabee7b80c13471014d04e8035048c8ec0385ce0b7e88939825e00804190001c6209e219179645ec8825fa1245026d542ec85405a6f492ab3002f53fc983109b513009098cf40168b590c20d4b0990ae89cbba0241da9c30c449b48023811b41747b0ed793168bc23e1d8308ae63570472524ef3d58831147c0601538beea18e82a2200404528000a482f9d5415561b015272c664a0ba310646508f6940003d21eba890199d50b3fd44e304768959226d8ec41225188c0a02c2826190385051966450df9e40978008716405ca721894aa81ed1cc22d304420607b5453441032c18f301d86b000246038f0829180535098083990421048bede8d554321242230305a042813075a7e42c06964a9b186468a4ee8fbe2bbd58731405c2232482b34ec2bc9c5a90ea2bb808baaa56094812b0004140170883cc3003aa48b39045595e4692367460202169af185808c87a19a2dc3392897221091681c7a8a25880072718a81b48c4c32c1381046b801d09a01246fc03454259250618100980b610c7303d47c6058285af3d8d8e4ca618012b80c059fca8809eb9a04a0c00816514ce395818bb2e8c9aab8c04383612642c60b44ff50b29cb072000c1514d88da057d7248423801b2021d5d0cc328289f3772273b219203922f4a8b4444f1a35380a5d4319ec0e738f8a8ed0b806d14468489a9af7f423028dd0004c08105195a09c3209402c9ce5505492c28383d149c85160e8a5015189462b7b444038030a12804a4106c0061082c17fa6060c4a232232de2420c8b4e4e62807468256420a88cf81170f3a002e2a41c18009dc781a85a2800af234302016f425eb120959cc94c5626808982ba5c0fdc43c80d0a240120719100784edb86705164181d87f29cc7ad63022e82680471612a38a1846fd84808c32380110a241c10c207c2810554f04b0c27cd20169ac4e900149500094b20ee2816103ed2eed9441286b08041cd0a64820280884a140ac2d6e6434cb61b42194a840822c974518824488af0f6b7e2831c471490c18404402b262340a32377f64581439178020d10d05a2037cb40804602b15202831054e146570e0b6499001b601049850a8c3e42231a1416d29e386e7349235108f2500d7420e74781c38fb6cd29025d91d4901831c5e859220870554880a5efe5c45a1050410cbad02f4144331e62504915c4567424c14e460e091a204a048aa3869842040010e003d63881260d8dc44f210565441164091099f1020c72af45273434e0a1c031fc4a0c3c8d503700040d03904948d99fa300817e5f4195b7d01e89f80f71505a5364126421442c18c22560010062c1401136d47945502b42a71ab4c8962b892d51840780568608ce710004b9069f9164282399261041006a0f1614039902ef249188c66082900531248946055b8511381082012008021ed4a0a11e20818644a91e1c7dd1008a8b840a6d12180ae968c350d39280a8ae189cf4606449b8e5aa0c833a502ee81400bf06405801859f3722910642b42a6452848bb13f5b1104600800f220894131800896130078bc4d559b8582a22421c956546598072ea06bd74210857bca0180db806254f33852baca51718b15cd05b6d914b15aa33d0a7240b018f4464880ce6786a568b708cce21cd5d030a82016e02629b8545c1928832a34255a20414400420910363615c084828269491a99038883221d6217b003c913baf802280c7032175b98a815f8855110c4a08a80b14a258448aa86594d2107284dd88192968952601544028e670f2c60e00cce8074024ef80c440006b2e1065a6b101c63102499018ac48f412e4185a0086907b1b04ddd0c07d2a11131013184916bf132b90251d6223c082f8e2b209186d57258d68a0b0b88c881122210f21b18f28100605e10497e5f95a1edde59813eab928493a46ba689a202484994f02c6945540201265b0a454a008b47a188f434915ba4d10de112080629081051582284c89a3bc741a5c04363d1120198ac808122960bc128a08c881c0364ccc09341735880830b879958241200018f1010b488a04548357ac0802d540301ea0c9b08a85c350c8051dd3aa728ca3119004ba00402c4586c84e2c21045e04a70a89d4a606538386e805e13413101d83ac922480818a67b06a5191044caa16c87ac40c1ae20da517a5a361285e0ac803f2b8db1c880075309335861746601f105400001b125052b00a1a12d044140caf1200a2c90b01523d54d62a42d8101a1940ca480800093c5867070df25982c263811fc010418909f127ab4a4e31eacdb339a37978e012426a0d44a060728c6d26bd8021f2261701262cd916909a006e22035010406e0817485980e6b10608b5ff180905cae71022c481d017f64801163b802a228c2033806ac4910d6b48226f8488170250e69514a7580108496282a0154401418226c30881b8a3b26141e56aef90af240b73075a48812d5ab41a8605c038230c46f8591250df33b8814c8335539d0014003d409020403c1089848020ec2c805008578002d11ea210994ac92722c148b1e2e0576474f198c9b58e500d3342c4262e000502038b00020e04762122422d000a11c18002d1c8b2e6031ed0a54a02702602dc93808f06940b17ac2dc48914618b45e087b01fce10a10100740d2210d56140314350020ac20f8097039d2ba344c12226980728d33050ea9216a694154b289ac283aa850109e8584c48a0181a284a840a8b1a41840802e480078110e2b88731424087e32d9591c000683ee8c2b900908a2f1889c3bcdd513d000c05105fd5312765d47ab64e35208166111d4d1441fb2f78be81b96843d81080462d0301010021c93ccd00c176531e07074fae4120527567629b5a6002feeca572822570008a10447d321b4558aa03a1578770195b0e1038811f0e0c0472db88995b4ac056d1d3a222801a391085e47004652d500097952c30d024315aa09c6c0231b90a8339282a4fa75ca02b11060121966168a0940a98103940828106aa4095203178724899a28804507043813d4b48525098c4003a3118f48ef884ec2003188c408057cb6388b2550592d03881b7f806284e03ef838c94800b678ba1a0418b400c954f09840645d4c043a6546b5a6c0f5643606366e01d863910ec93340b660700254a11b63a70994e0caef8080ae4ec7281400a9f44880f1a9ae8282c80164955a448444dd880750137be082bc73505c198d6d0a9a017b2381c7d64069e810bb91e7078289998006d8c980d5d3916e421a3430e206689f2f210056d822013a578b8622951a9a8690c021440ae6993bcdf8f0c0afe7e484c0474449408c6127879192723906b1518829a0e0b02043c82c309352886a1b6184060ad440247ca6a190700240526284a28f48912418946a4c221202006050540ae20cb299440a44fa48505f414979949a8c20c340088caa4d045005300901052585f4874d2d2449a82191e82cd0402dc030a19d4cdcc430501c0651416b0658416b7a544600c142aa41e0268b8a23864f0514840b111050c254f6e655687020890bb300514d0a53122251220352132f518805c2eacb441d6100ce29a106887119c4a881200a24e1ab8502280aa221a06408292bca71939838f2458f528621a6535c6893c55800248021d8daa29d29d8800f28b84108170cff82c20f9c203056203bac929409000c5b32f0364584a030001d464748ec474280f14261c2913a3b8591486019018a1ef23536464667ec44a1092cc19bc0241481dc4e280b933876b67d0802e0841cb43f0202135313ce21883971438300383a80ad58e6103244086694a5c603054aedc8cdac881162726590444748cf1373174d03949342c9d4cae0810e10d6d124120c58e662e77f40c8ea241088092457c428c006812081c0aa31386e91c02f127058ef31c124e094c55ee0e8214601200f08a4c61a6521b1781c3c0a7318ada20a40690401300925d4456a68d40540

def obs22FromPair (p : Nat × Nat) : Nat :=
  (p.1 % 2 ^ 17) ||| ((p.2 % 2 ^ 17) <<< 17)

def skelTrace : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, u =>
    Nat.lor (Nat.lor 4 (Nat.shiftLeft (Nat.land u 1) 1))
      (Nat.shiftLeft (skelTrace n (Nat.shiftRight u 1)) 3)

theorem skelTrace_bit : ∀ n u j, (skelTrace n u).testBit j =
    (decide (j < 3 * n) && tripleBit u j)
  | 0, _, _ => by simp [skelTrace]
  | n + 1, u, j => by
    unfold skelTrace
    rw [testBit_lor', testBit_lor', testBit_shl', testBit_shl', skelTrace_bit n (Nat.shiftRight u 1)]
    by_cases hj3 : j < 3
    · have hlt : j < 3 * (n + 1) := by omega
      have hge3 : ¬ 3 ≤ j := by omega
      simp only [hlt, decide_true, Bool.true_and, hge3, decide_false, Bool.false_and, Bool.or_false]
      unfold tripleBit
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · have h4 : (4 : Nat).testBit 0 = false := by decide
        rw [h4]; simp
      · have h4 : (4 : Nat).testBit 1 = false := by decide
        have h1 : (1 : Nat).testBit 0 = true := by decide
        rw [h4, Bool.false_or]
        simp only [Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self, testBit_land', h1, Bool.and_true]
        rfl
      · have h4 : (4 : Nat).testBit 2 = true := by decide
        rw [h4, Bool.true_or]; rfl
    · have hge3 : 3 ≤ j := by omega
      have h4 : (4 : Nat).testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 2) hge3))
      have h1 : (Nat.land u 1).testBit (j - 1) = false := by
        have hlt2 : Nat.land u 1 < 2 ^ 1 := by
          change (u &&& (2 ^ 1 - 1)) < 2
          rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [h4, h1, Bool.and_false, Bool.false_or, Bool.false_or]
      simp only [hge3, decide_true, Bool.true_and]
      by_cases hlt : j < 3 * (n + 1)
      · have hlt' : j - 3 < 3 * n := by omega
        simp only [hlt, hlt', decide_true, Bool.true_and]
        unfold tripleBit
        rw [show (j - 3) % 3 = j % 3 by omega]
        by_cases hm1 : j % 3 = 1
        · simp only [hm1, ↓reduceIte, testBit_shr', show 1 + (j - 3) / 3 = j / 3 by omega]
        · simp only [hm1, ↓reduceIte]
      · have hlt' : ¬ (j - 3 < 3 * n) := by omega
        simp [hlt, hlt']

theorem skelTrace_eq_pk (n u : Nat) : skelTrace n u = pk (tripleBit u) (3 * n) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [skelTrace_bit, pk_bit]

def obs22Fast (p : Nat × Nat) : Nat :=
  Nat.lor (Nat.land p.1 131071) (Nat.shiftLeft (Nat.land p.2 131071) 17)

theorem obs22Fast_eq (p : Nat × Nat) : obs22Fast p = obs22FromPair p := by
  unfold obs22Fast obs22FromPair
  change ((p.1 &&& (2 ^ 17 - 1)) ||| ((p.2 &&& (2 ^ 17 - 1)) <<< 17)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]

noncomputable def bmBit (bm idx : Nat) : Bool :=
  Bool.rec true false (Nat.beq (Nat.land 1 (Nat.shiftRight bm idx)) 0)

noncomputable def dec22Skel (obs : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec false
        (Bool.rec false
          (Bool.rec false
            (bmBit bm22 (Nat.land (Nat.shiftRight (Nat.mul obs 702984501) 15) 32767))
            (bmBit bm22 (Nat.land (Nat.shiftRight (Nat.mul obs 814119353) 15) 32767)))
          (bmBit bm22 (Nat.land (Nat.shiftRight (Nat.mul obs 558681427) 15) 32767)))
        (bmBit bm22 (Nat.land (Nat.shiftRight (Nat.mul obs 107985429) 15) 32767)))
      (bmBit bm22 (Nat.land (Nat.shiftRight (Nat.mul obs 390260113) 15) 32767)))
    (bmBit bm22 (Nat.land (Nat.shiftRight (Nat.mul obs 991489871) 15) 32767))

noncomputable def chk22Loop : Nat → Bool :=
  Nat.rec true (fun u ih =>
    Bool.rec false
      (Bool.beq (dec22Skel (obs22Fast (pair (skelTrace 13 u) 22))) (bmBit u 12))
      ih)

theorem chk22Loop_ok : chk22Loop 8192 = true := by decide +kernel

theorem bmBit_eq_testBit (bm idx : Nat) : bmBit bm idx = bm.testBit idx := by
  unfold bmBit Nat.testBit
  have hc : Nat.land 1 (Nat.shiftRight bm idx) = (bm >>> idx) % 2 := by
    change (1 &&& (bm >>> idx)) = (bm >>> idx) % 2
    rw [Nat.and_comm]; exact Nat.and_two_pow_sub_one_eq_mod (bm >>> idx) 1
  have hc2 : (1 &&& (bm >>> idx)) = (bm >>> idx) % 2 := hc
  rw [hc, hc2]
  rcases (by omega : (bm >>> idx) % 2 = 0 ∨ (bm >>> idx) % 2 = 1) with e | e <;> rw [e] <;> rfl

theorem chk22Loop_spec : ∀ N u, u < N → chk22Loop N = true →
    dec22Skel (obs22Fast (pair (skelTrace 13 u) 22)) = u.testBit 12
  | 0, _, hu, _ => absurd hu (Nat.not_lt_zero _)
  | N + 1, u, hu, h => by
    change Bool.rec false _ (chk22Loop N) = true at h
    cases hp : chk22Loop N <;> rw [hp] at h <;> dsimp only at h
    · contradiction
    · by_cases hue : u = N
      · subst hue
        rw [← bmBit_eq_testBit u 12]
        exact eq_of_beq h
      · exact chk22Loop_spec N u (by omega) hp

theorem dec22Skel_table (u : Fin 8192) :
    dec22Skel (obs22FromPair (pair (pk (tripleBit u.val) 39) 22)) = u.val.testBit 12 := by
  have h := chk22Loop_spec 8192 u.val u.isLt chk22Loop_ok
  rwa [obs22Fast_eq, skelTrace_eq_pk] at h

theorem obs22FromPair_eq_pk (L : Nat → Bool) (t w : Nat)
    (htr : ∀ j, j < 39 → zrow L (t + j) 1 = w.testBit j) :
    obs22FromPair (pair w 22) =
      (pk (fun j => zrow L (t + j) 22) 17) ||| ((pk (fun j => zrow L (t + j) 23) 17) <<< 17) := by
  apply Nat.eq_of_testBit_eq; intro i
  unfold obs22FromPair
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, pk_bit, pk_bit]
  by_cases hi17 : i < 17
  · have hps := pair_sound L t w 39 htr 22 i (by omega)
    have hge : ¬ 17 ≤ i := by omega
    simp [hi17, hge, hps.1]
  · have hge : 17 ≤ i := by omega
    by_cases hi34 : i - 17 < 17
    · have hps := pair_sound L t w 39 htr 22 (i - 17) (by omega)
      simp [hi17, hge, hi34, hps.2]
    · simp [hi17, hge, hi34]

/-- **Unconstrained `(0, u_m, 1)` Skeleton Joint `(c_{22}, c_{23})` Decoder (`W_free = 13`).**
With zero `Left001` forbidden words, 17 ticks of `(c_{22}, c_{23})` uniquely recover
`zrow L (t + 37) 1` (`u_{12}`), strictly bypassing single-depth two-phase collisions at `d = 16, 19, 21, 22`. -/
theorem recover_joint_depth22_23_skeleton (L : Nat → Bool) (t : Nat)
    (hS : Skeleton001Trace L t 39) :
    dec22Skel ((pk (fun j => zrow L (t + j) 22) 17) ||| ((pk (fun j => zrow L (t + j) 23) 17) <<< 17)) =
      zrow L (t + 37) 1 := by
  let u := fun i => zrow L (t + 3 * i + 1) 1
  have hw : pk u 13 < 8192 := pk_lt_pow2 u 13
  have htr := skeleton_window_trace L t 13 hS
  have heq := obs22FromPair_eq_pk L t _ htr
  have hdec := dec22Skel_table ⟨pk u 13, hw⟩
  dsimp only at hdec
  rw [← heq, hdec, pk_bit]
  simp [u, show t + 3 * 12 + 1 = t + 37 by omega]

private theorem pk_congr {f g : Nat → Bool} : ∀ n, (∀ i, i < n → f i = g i) → pk f n = pk g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [pk]
    rw [pk_congr n (fun i hi => h i (by omega)), h n (by omega)]

/-- **Uniform Bare-Skeleton Joint `(c_d, c_{d+1})` Period Transfer Across All Depths `d ≤ 22`.**
Even without any `Left001` forbidden words, if `L` satisfies `Skeleton001Trace` on `[3k, 3k + 39)`
and `[3(k + P), 3(k + P) + 39)` and `(c_d, c_{d+1})` agrees on those 39 ticks for any `d ≤ 22`,
then `zrow L (3 * (k + 12 + P) + 1) 1 = zrow L (3 * (k + 12) + 1) 1`. -/
theorem transfer_period_joint_skeleton_le_22 (L : Nat → Bool) (d k P : Nat) (hd : d ≤ 22)
    (hS0 : Skeleton001Trace L (3 * k) 39)
    (hSP : Skeleton001Trace L (3 * (k + P)) 39)
    (hjoint : ∀ i, i < 39 →
      zrow L (3 * (k + P) + i) d = zrow L (3 * k + i) d ∧
      zrow L (3 * (k + P) + i) (d + 1) = zrow L (3 * k + i) (d + 1)) :
    zrow L (3 * (k + 12 + P) + 1) 1 = zrow L (3 * (k + 12) + 1) 1 := by
  have hshift : ∀ i, i < 39 →
      zrow (zrow L (3 * P)) (3 * k + i) d = zrow L (3 * k + i) d ∧
      zrow (zrow L (3 * P)) (3 * k + i) (d + 1) = zrow L (3 * k + i) (d + 1) := by
    intro i hi
    rw [← zrow_shift L (3 * P) (3 * k + i) d, ← zrow_shift L (3 * P) (3 * k + i) (d + 1),
        show 3 * P + (3 * k + i) = 3 * (k + P) + i by omega]
    exact hjoint i hi
  have hag22 : ∀ i, i < 17 →
      zrow L (3 * (k + P) + i) 22 = zrow L (3 * k + i) 22 ∧
      zrow L (3 * (k + P) + i) 23 = zrow L (3 * k + i) 23 := by
    intro i hi
    have hstep := agree_deeper_of_adjacent_agree (zrow L (3 * P)) L (3 * k) 39 d hshift (22 - d) i (by omega)
    rw [show d + (22 - d) = 22 by omega,
        ← zrow_shift L (3 * P) (3 * k + i) 22, ← zrow_shift L (3 * P) (3 * k + i) 23,
        show 3 * P + (3 * k + i) = 3 * (k + P) + i by omega] at hstep
    exact hstep
  have hpk22 : pk (fun j => zrow L (3 * (k + P) + j) 22) 17 = pk (fun j => zrow L (3 * k + j) 22) 17 :=
    pk_congr 17 (fun j hj => (hag22 j hj).1)
  have hpk23 : pk (fun j => zrow L (3 * (k + P) + j) 23) 17 = pk (fun j => zrow L (3 * k + j) 23) 17 :=
    pk_congr 17 (fun j hj => (hag22 j hj).2)
  have rP := recover_joint_depth22_23_skeleton L (3 * (k + P)) hSP
  have r0 := recover_joint_depth22_23_skeleton L (3 * k) hS0
  rw [hpk22, hpk23] at rP
  have heq := rP.symm.trans r0
  rwa [show 3 * (k + P) + 37 = 3 * (k + 12 + P) + 1 by omega,
       show 3 * k + 37 = 3 * (k + 12) + 1 by omega] at heq

end Ruliology.CellularAutomata.Rule30PeriodThreeBackwardPreimage
