module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30Jen
public import Ruliology.CellularAutomata.Rule30Realization
public import Ruliology.CellularAutomata.Rule30LightSpeedEntropy
public import Ruliology.CellularAutomata.Rule30MultiStrainHealing
public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthData
public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthF0
public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthF1
public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthF2
public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS0
public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS1
public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS2
public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS3
public import Ruliology.CellularAutomata.Rule30Certificates.SlantedFluxSubFifthS4

/-!
# Conditional word growth along a Rule 30 ray of slope `-1/2`

Read column `c0 - floor(t/2)` at each tick `t` starting at zero. Compare bi-infinite
configurations with the same initial five cells from `c0 - 2` to `c0 + 2` and the
same six western input bits in each four-tick block. These inputs are observations
of the evolving configuration, defined by `slantedBlockInput`.

* `bellman_perron_kstep_bound` bounds trace counts for an arbitrary common choice
  stream using an integer weight inequality for each choice.
* `slantedRayCount_le_1728_1000` applies the bound to a 1,216-state cover. For `W`
  a list of distinct realized words of length `4 * m + 4` sharing the inputs in
  blocks `0` through `m`, `1000 * 1000 ^ m * W.length ≤ 5136 * 1728 ^ m`.
* `slantedRay_sub_fifth` takes `m = 5 * k` with `k ≥ 1`. It proves
  `1728 ^ 5 < 16 * 1000 ^ 5` and `W.length < 6 * 2 ^ (4 * k)` under the same conditions.

Rule 30 Prize Problems 1, 2, and 3 remain open.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30SlantedFluxSubFifth

open Ruliology.CellularAutomata
open Rule30Jen Rule30Realization Rule30LightSpeedEntropy
open Rule30Certificates.SlantedFluxSubFifthData

/-! ### 1. Reusable adversary-choice Bellman-Perron trace bound -/

/-- Explicit list of `m`-step state traces under an adversary choice stream `L`. -/
def bpTraces (step : Nat → Nat → List Nat) (L : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, s => [[s]]
  | m + 1, s =>
    (step s (L 0)).flatMap fun s' =>
      (bpTraces step (fun k => L (k + 1)) m s').map (s :: ·)

private theorem sum_bound_of_mem {l : List Nat} {f g : Nat → Nat} {c d : Nat}
    (h : ∀ x ∈ l, c * f x ≤ d * g x) :
    c * (l.map f).sum ≤ d * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add hx hxs

/-- Integer adversary-choice Bellman-Perron bound: if `active` is closed under `step · c`,
    `wMin ≤ p s`, and `den * ∑_{s' ∈ step s c} p s' ≤ num * p s` for every active `s` and every
    adversary choice `c`, then for every horizon `m`, choice stream `L`, and active state `s`,
    `wMin * den ^ m * (bpTraces step L m s).length ≤ num ^ m * p s`. -/
theorem bellman_perron_kstep_bound
    (active : Nat → Prop) (step : Nat → Nat → List Nat) (p : Nat → Nat) (wMin num den : Nat)
    (hclosed : ∀ s c, active s → ∀ s' ∈ step s c, active s')
    (hmin : ∀ s, active s → wMin ≤ p s)
    (hbp : ∀ s c, active s → den * ((step s c).map p).sum ≤ num * p s) :
    ∀ m L s, active s →
      wMin * den ^ m * (bpTraces step L m s).length ≤ num ^ m * p s := by
  intro m
  induction m with
  | zero =>
    intro L s hs
    simp only [bpTraces, List.length_cons, List.length_nil, Nat.zero_add,
               Nat.pow_zero, Nat.mul_one, Nat.one_mul]
    exact hmin s hs
  | succ m ih =>
    intro L s hs
    simp only [bpTraces, List.length_flatMap, List.length_map]
    have hstep := hbp s (L 0) hs
    have hchild : wMin * den ^ m * ((step s (L 0)).map fun s' => (bpTraces step (fun k => L (k + 1)) m s').length).sum ≤
        num ^ m * ((step s (L 0)).map p).sum := by
      exact sum_bound_of_mem fun s' hs' =>
        ih (fun k => L (k + 1)) s' (hclosed s (L 0) hs s' hs')
    have h1 : den * (wMin * den ^ m * ((step s (L 0)).map fun s' => (bpTraces step (fun k => L (k + 1)) m s').length).sum) ≤
        den * (num ^ m * ((step s (L 0)).map p).sum) :=
      Nat.mul_le_mul_left den hchild
    have h2 : num ^ m * (den * ((step s (L 0)).map p).sum) ≤ num ^ m * (num * p s) :=
      Nat.mul_le_mul_left (num ^ m) hstep
    have hlhs : wMin * den ^ (m + 1) * ((step s (L 0)).map fun s' => (bpTraces step (fun k => L (k + 1)) m s').length).sum =
        den * (wMin * den ^ m * ((step s (L 0)).map fun s' => (bpTraces step (fun k => L (k + 1)) m s').length).sum) := by
      rw [Nat.pow_succ]; ac_rfl
    have hrhs : num ^ (m + 1) * p s = num ^ m * (num * p s) := by
      rw [Nat.pow_succ]; ac_rfl
    have hcomm : den * (num ^ m * ((step s (L 0)).map p).sum) =
        num ^ m * (den * ((step s (L 0)).map p).sum) := by ac_rfl
    rw [hlhs, hrhs]
    exact Nat.le_trans h1 (hcomm ▸ h2)

/-! ### 2. Rule 30 slanted-ray observables and exact table soundness -/

/-- Pack three Booleans into a 3-bit integer `< 8`. -/
private def pack3 (b0 b1 b2 : Bool) : Nat :=
  bv b0 + 2 * bv b1 + 4 * bv b2

open Ruliology.CellularAutomata.Rule30MultiStrainHealing (pack5)

/-- Five-cell western window `(evol x t c, ..., evol x t (c - 4))` packed as a 5-bit integer `< 32`. -/
def westWindow5 (x : Int → Bool) (t : Nat) (c : Int) : Nat :=
  pack5 (evol x t c) (evol x t (c - 1)) (evol x t (c - 2)) (evol x t (c - 3)) (evol x t (c - 4))

private def eastWindow3 (x : Int → Bool) (t : Nat) (c : Int) : Nat :=
  pack3 (evol x t (c + 1)) (evol x t (c + 2)) (evol x t (c + 3))

/-- Length-`len` word read along the slope-`-1/2` slanted ray `t ↦ evol x t (c0 - t / 2)`. -/
def slantedRayWord (x : Int → Bool) (c0 : Int) (len : Nat) : List Bool :=
  (List.range len).map fun t => evol x t (c0 - (t / 2 : Nat))

/-- Six-bit western-boundary input of block `k` (ticks `4k .. 4k+3`, cut `c = c0 + 2 - 2k`). -/
def slantedBlockInput (x : Int → Bool) (c0 : Int) (k : Nat) : Nat :=
  let c : Int := c0 + 2 - 2 * (k : Int)
  let a0 := bv (evol x (4 * k) (c - 5))
  let b1 := bv (evol x (4 * k + 1) (c - 5)) + 2 * bv (evol x (4 * k + 1) (c - 6))
  let a2 := bv (evol x (4 * k + 2) (c - 6))
  let b3 := bv (evol x (4 * k + 3) (c - 6)) + 2 * bv (evol x (4 * k + 3) (c - 7))
  a0 + 2 * b1 + 8 * a2 + 16 * b3

private theorem pack3_lt (b0 b1 b2 : Bool) : pack3 b0 b1 b2 < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private theorem nu0_pack5 (a u0 u1 u2 u3 u4 : Bool) :
    nu0 (bv a) (pack5 u0 u1 u2 u3 u4) =
      pack5 (rule u1 u0 false) (rule u2 u1 u0) (rule u3 u2 u1) (rule u4 u3 u2) (rule a u4 u3) := by
  cases a <;> cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl

private theorem nu1_pack5 (a u0 u1 u2 u3 u4 : Bool) :
    nu1 (bv a) (pack5 u0 u1 u2 u3 u4) =
      pack5 (rule u1 u0 true) (rule u2 u1 u0) (rule u3 u2 u1) (rule u4 u3 u2) (rule a u4 u3) := by
  cases a <;> cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl

private theorem nls_pack5 (a0 a1 u0 u1 u2 u3 u4 : Bool) :
    nls (bv a0 + 2 * bv a1) (pack5 u0 u1 u2 u3 u4) =
      pack5 (rule u2 u1 u0) (rule u3 u2 u1) (rule u4 u3 u2) (rule a0 u4 u3) (rule a1 a0 u4) := by
  cases a0 <;> cases a1 <;> cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl

private theorem pack5_bit0 (u0 u1 u2 u3 u4 : Bool) :
    (pack5 u0 u1 u2 u3 u4 &&& 1) = bv u0 := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl

private theorem pack5_low2 (u0 u1 u2 u3 u4 : Bool) :
    (pack5 u0 u1 u2 u3 u4 &&& 3) = bv u0 + 2 * bv u1 := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> rfl

private theorem pack3_even_mask (v0 v1 v2 : Bool) (q : Nat)
    (hq : q.testBit (pack3 v0 v1 v2) = true) :
    (v0 = false → (q &&& 85).testBit (pack3 v0 v1 v2) = true) ∧
    (v0 = true → (q &&& 170).testBit (pack3 v0 v1 v2) = true) := by
  constructor
  · intro hv0; subst hv0; rw [Nat.testBit_and, hq, Bool.true_and]
    cases v1 <;> cases v2 <;> rfl
  · intro hv0; subst hv0; rw [Nat.testBit_and, hq, Bool.true_and]
    cases v1 <;> cases v2 <;> rfl

private theorem testBit_eq_shr_and_one (q n : Nat) :
    (((q >>> n) &&& 1) == 1) = q.testBit n := by
  rw [Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  cases h : (q >>> n) % 2 with
  | zero => simp
  | succ k =>
    have hlt : (q >>> n) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk
    rfl

private theorem r30Bit_eq_rule (a b c : Bool) :
    r30Bit (bv a) (bv b) (bv c) = bv (rule a b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem pack3_bits (v0 v1 v2 : Bool) :
    let n := pack3 v0 v1 v2
    (n &&& 1) = bv v0 ∧ ((n >>> 1) &&& 1) = bv v1 ∧ ((n >>> 2) &&& 1) = bv v2 := by
  cases v0 <;> cases v1 <;> cases v2 <;> decide

private theorem pack3_or_form (b0 b1 b2 : Bool) :
    (bv b0 ||| (bv b1 <<< 1) ||| (bv b2 <<< 2)) = pack3 b0 b1 b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> rfl

private theorem stepR3VertSpec_go_mono (u0 q : Nat) :
    ∀ v acc w, acc.testBit w = true → (stepR3VertSpec.go u0 q v acc).testBit w = true
  | 0, acc, w, h => h
  | n + 1, acc, w, h => by
    unfold stepR3VertSpec.go
    apply stepR3VertSpec_go_mono u0 q n
    split
    · rw [Nat.testBit_or, Nat.testBit_or, h]; simp
    · exact h

private theorem stepR3VertSpec_go_mem (u0 : Bool) (q : Nat) (v0 v1 v2 b : Bool)
    (hq : q.testBit (pack3 v0 v1 v2) = true) :
    ∀ v acc, pack3 v0 v1 v2 < v →
      (stepR3VertSpec.go (bv u0) q v acc).testBit
        (pack3 (rule u0 v0 v1) (rule v0 v1 v2) (rule v1 v2 b)) = true
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | n + 1, acc, hlt => by
    unfold stepR3VertSpec.go
    by_cases heq : pack3 v0 v1 v2 = n
    · apply stepR3VertSpec_go_mono (bv u0) q n
      have hcond : (((q >>> n) &&& 1) == 1) = true := by
        rw [testBit_eq_shr_and_one, ← heq]; exact hq
      simp only [hcond, ↓reduceIte]
      have ⟨hb0, hb1, hb2⟩ := pack3_bits v0 v1 v2
      rw [← heq, hb0, hb1, hb2]
      have hr0 := r30Bit_eq_rule u0 v0 v1
      have hr1 := r30Bit_eq_rule v0 v1 v2
      have hrc0 : r30Bit (bv v1) (bv v2) 0 = bv (rule v1 v2 false) :=
        r30Bit_eq_rule v1 v2 false
      have hrc1 : r30Bit (bv v1) (bv v2) 1 = bv (rule v1 v2 true) :=
        r30Bit_eq_rule v1 v2 true
      rw [hr0, hr1, hrc0, hrc1, pack3_or_form, pack3_or_form]
      cases b
      · rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft]; simp
      · rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp
    · exact stepR3VertSpec_go_mem u0 q v0 v1 v2 b hq n _ (by omega)

private theorem stepR3LshiftSpec_go_mono (u1 u0 q : Nat) :
    ∀ v acc w, acc.testBit w = true → (stepR3LshiftSpec.go u1 u0 q v acc).testBit w = true
  | 0, acc, w, h => h
  | n + 1, acc, w, h => by
    unfold stepR3LshiftSpec.go
    apply stepR3LshiftSpec_go_mono u1 u0 q n
    split
    · rw [Nat.testBit_or, h]; simp
    · exact h

private theorem stepR3LshiftSpec_go_mem (u1 u0 : Bool) (q : Nat) (v0 v1 v2 : Bool)
    (hq : q.testBit (pack3 v0 v1 v2) = true) :
    ∀ v acc, pack3 v0 v1 v2 < v →
      (stepR3LshiftSpec.go (bv u1) (bv u0) q v acc).testBit
        (pack3 (rule u1 u0 v0) (rule u0 v0 v1) (rule v0 v1 v2)) = true
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | n + 1, acc, hlt => by
    unfold stepR3LshiftSpec.go
    by_cases heq : pack3 v0 v1 v2 = n
    · apply stepR3LshiftSpec_go_mono (bv u1) (bv u0) q n
      have hcond : (((q >>> n) &&& 1) == 1) = true := by
        rw [testBit_eq_shr_and_one, ← heq]; exact hq
      simp only [hcond, ↓reduceIte]
      have ⟨hb0, hb1, hb2⟩ := pack3_bits v0 v1 v2
      rw [← heq, hb0, hb1, hb2]
      rw [r30Bit_eq_rule u1 u0 v0, r30Bit_eq_rule u0 v0 v1, r30Bit_eq_rule v0 v1 v2, pack3_or_form]
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]; simp
    · exact stepR3LshiftSpec_go_mem u1 u0 q v0 v1 v2 hq n _ (by omega)

/-- Soundness of the packed vertical transition lookup tree `vertTree` against `Rule30Jen.rule`
    for all 256 3-cell masks `q < 256`. -/
private theorem vertTree_rule_sound (q : Nat) (hq : q < 256) (u0 v0 v1 v2 b : Bool)
    (hmem : q.testBit (pack3 v0 v1 v2) = true) :
    let v := getVert q
    let w := pack3 (rule u0 v0 v1) (rule v0 v1 v2) (rule v1 v2 b)
    (u0 = true → (v &&& 255).testBit w = true) ∧
    (u0 = false → v0 = false → ((v >>> 8) &&& 255).testBit w = true) ∧
    (u0 = false → v0 = true → ((v >>> 16) &&& 255).testBit w = true) := by
  have hs := allRangeAux_sound 8 0 _ tree_tables_sound q (Nat.zero_le _) hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  refine ⟨?_, ?_, ?_⟩
  · intro hu0; subst hu0
    rw [hs.1.1.1.1.1.1]
    exact stepR3VertSpec_go_mem true q v0 v1 v2 b hmem 8 0 (pack3_lt v0 v1 v2)
  · intro hu0 hv0; subst hu0
    rw [hs.1.1.1.1.1.2]
    exact stepR3VertSpec_go_mem false (q &&& 85) v0 v1 v2 b
      ((pack3_even_mask v0 v1 v2 q hmem).1 hv0) 8 0 (pack3_lt v0 v1 v2)
  · intro hu0 hv0; subst hu0
    rw [hs.1.1.1.1.2]
    exact stepR3VertSpec_go_mem false (q &&& 170) v0 v1 v2 b
      ((pack3_even_mask v0 v1 v2 q hmem).2 hv0) 8 0 (pack3_lt v0 v1 v2)

/-- Soundness of the packed left-shift transition lookup tree `lshTree` against `Rule30Jen.rule`
    for all 256 3-cell masks `q < 256`. -/
private theorem lshTree_rule_sound (q : Nat) (hq : q < 256) (u1 u0 v0 v1 v2 : Bool)
    (hmem : q.testBit (pack3 v0 v1 v2) = true) :
    let lq := (getLsh q >>> ((bv u0 + 2 * bv u1) <<< 3)) &&& 255
    lq.testBit (pack3 (rule u1 u0 v0) (rule u0 v0 v1) (rule v0 v1 v2)) = true := by
  have hs := allRangeAux_sound 8 0 _ tree_tables_sound q (Nat.zero_le _) hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hs
  cases u1 <;> cases u0
  · change (getLsh q &&& 255).testBit _ = true; rw [hs.1.1.1.2]
    exact stepR3LshiftSpec_go_mem false false q v0 v1 v2 hmem 8 0 (pack3_lt v0 v1 v2)
  · change ((getLsh q >>> 8) &&& 255).testBit _ = true; rw [hs.1.1.2]
    exact stepR3LshiftSpec_go_mem false true q v0 v1 v2 hmem 8 0 (pack3_lt v0 v1 v2)
  · change ((getLsh q >>> 16) &&& 255).testBit _ = true; rw [hs.1.2]
    exact stepR3LshiftSpec_go_mem true false q v0 v1 v2 hmem 8 0 (pack3_lt v0 v1 v2)
  · change ((getLsh q >>> 24) &&& 255).testBit _ = true; rw [hs.2]
    exact stepR3LshiftSpec_go_mem true true q v0 v1 v2 hmem 8 0 (pack3_lt v0 v1 v2)

/-! ### 3. Two-step and four-step physical soundness of `slNext4` -/

private def stateCovers (k : Nat) (u v : Nat) : Prop :=
  (k >>> 8) = u ∧ (k &&& 255).testBit v = true

private structure MidCovers (mv u v : Nat) : Prop where
  covers : stateCovers (mv &&& 8191) u v ∨ stateCovers (mv >>> 13) u v

private theorem pow2_le_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem key_unpack_u (u q : Nat) (hq : q < 256) : (((u <<< 8) ||| q) >>> 8) = u := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hq0 : q.testBit (8 + i) = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hq (pow2_le_of_le (by omega : 8 ≤ 8 + i)))
  rw [hq0, Bool.or_false]
  have hge : 8 ≤ 8 + i := by omega
  have hsub : 8 + i - 8 = i := by omega
  simp [hge, hsub]

private theorem key_unpack_q (u q : Nat) (hq : q < 256) : (((u <<< 8) ||| q) &&& 255) = q := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < 8
  · have hlt : ¬(8 ≤ i) := by omega
    have h255 : (255 : Nat).testBit i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [hlt, h255]
  · have hpow : 256 ≤ 2 ^ i := pow2_le_of_le (by omega : 8 ≤ i)
    have h255 : (255 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by omega)
    have hq0 : q.testBit i = false := Nat.testBit_lt_two_pow (by omega)
    simp [h255, hq0]

private theorem testBit_true_imp_ne_zero {q v : Nat} (h : q.testBit v = true) : q ≠ 0 := by
  intro h0; rw [h0] at h; simp at h

private theorem and_255_lt (n : Nat) : (n &&& 255) < 256 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem nls_lt_32 (b u : Nat) : nls b u < 32 := by
  unfold nls
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem or_lt_256 {a b : Nat} (ha : a < 256) (hb : b < 256) : (a ||| b) < 256 :=
  Nat.or_lt_two_pow (n := 8) ha hb

private theorem ite_zero_lt {c : Bool} {a b : Nat} (hb : 0 < b) (ha : a < b) :
    (if c then 0 else a) < b := by cases c <;> simp [hb, ha]

private theorem packed_key_lt (u q : Nat) (hu : u < 32) (hq : q < 256) :
    ((u <<< 8) ||| q) < 8192 := by
  have h1 : (u <<< 8) < 2 ^ 13 := by rw [Nat.shiftLeft_eq]; omega
  have h2 : q < 2 ^ 13 := by omega
  exact Nat.or_lt_two_pow h1 h2

private theorem projQ_bit {q v : Nat} (hq : q < 256) (hv : q.testBit v = true) :
    (projQ q).testBit v = true := by
  have h := allRangeAux_sound 8 0 _ projQ_sound q (Nat.zero_le _) hq
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have h1 := congrArg (fun n => n.testBit v) h.1
  rw [Nat.testBit_and, hv, Bool.true_and] at h1
  exact h1

private theorem projQ_lt {q : Nat} (hq : q < 256) : projQ q < 256 := by
  have h := allRangeAux_sound 8 0 _ projQ_sound q (Nat.zero_le _) hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

private theorem westWindow5_vert (x : Int → Bool) (t : Nat) (c : Int) :
    (evol x t c = true →
      westWindow5 x (t + 1) c = nu0 (bv (evol x t (c - 5))) (westWindow5 x t c)) ∧
    (evol x t c = false → evol x t (c + 1) = false →
      westWindow5 x (t + 1) c = nu0 (bv (evol x t (c - 5))) (westWindow5 x t c)) ∧
    (evol x t c = false → evol x t (c + 1) = true →
      westWindow5 x (t + 1) c = nu1 (bv (evol x t (c - 5))) (westWindow5 x t c)) := by
  rw [westWindow5, westWindow5, nu0_pack5, nu1_pack5]
  simp only [evol]
  have e1 : (c - 1) - 1 = c - 2 := by omega
  have e2 : (c - 1) + 1 = c := by omega
  have e3 : (c - 2) - 1 = c - 3 := by omega
  have e4 : (c - 2) + 1 = c - 1 := by omega
  have e5 : (c - 3) - 1 = c - 4 := by omega
  have e6 : (c - 3) + 1 = c - 2 := by omega
  have e7 : (c - 4) - 1 = c - 5 := by omega
  have e8 : (c - 4) + 1 = c - 3 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  refine ⟨?_, ?_, ?_⟩
  · intro hc; rw [hc]; cases evol x t (c - 1) <;> cases evol x t (c + 1) <;> rfl
  · intro hc hr; rw [hc, hr]
  · intro hc hr; rw [hc, hr]

private theorem westWindow5_lsh (x : Int → Bool) (t : Nat) (c : Int) :
    westWindow5 x (t + 1) (c - 1) =
      nls (bv (evol x t (c - 5)) + 2 * bv (evol x t (c - 6))) (westWindow5 x t c) := by
  rw [westWindow5, westWindow5, nls_pack5]
  simp only [evol]
  have e1 : (c - 1) - 1 = c - 2 := by omega
  have e2 : (c - 1) + 1 = c := by omega
  have e3 : (c - 1) - 2 = c - 3 := by omega
  have e4 : (c - 1) - 3 = c - 4 := by omega
  have e5 : (c - 1) - 4 = c - 5 := by omega
  have e6 : (c - 2) - 1 = c - 3 := by omega
  have e7 : (c - 2) + 1 = c - 1 := by omega
  have e8 : (c - 3) - 1 = c - 4 := by omega
  have e9 : (c - 3) + 1 = c - 2 := by omega
  have e10 : (c - 4) - 1 = c - 5 := by omega
  have e11 : (c - 4) + 1 = c - 3 := by omega
  have e12 : (c - 5) - 1 = c - 6 := by omega
  have e13 : (c - 5) + 1 = c - 4 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

private theorem eastWindow3_vert (x : Int → Bool) (t : Nat) (c : Int) :
    eastWindow3 x (t + 1) c =
      pack3 (rule (evol x t c) (evol x t (c + 1)) (evol x t (c + 2)))
            (rule (evol x t (c + 1)) (evol x t (c + 2)) (evol x t (c + 3)))
            (rule (evol x t (c + 2)) (evol x t (c + 3)) (evol x t (c + 4))) := by
  unfold eastWindow3
  simp only [evol]
  have e1 : (c + 1) - 1 = c := by omega
  have e2 : (c + 1) + 1 = c + 2 := by omega
  have e3 : (c + 2) - 1 = c + 1 := by omega
  have e4 : (c + 2) + 1 = c + 3 := by omega
  have e5 : (c + 3) - 1 = c + 2 := by omega
  have e6 : (c + 3) + 1 = c + 4 := by omega
  rw [e1, e2, e3, e4, e5, e6]

private theorem eastWindow3_lsh (x : Int → Bool) (t : Nat) (c : Int) :
    eastWindow3 x (t + 1) (c - 1) =
      pack3 (rule (evol x t (c - 1)) (evol x t c) (evol x t (c + 1)))
            (rule (evol x t c) (evol x t (c + 1)) (evol x t (c + 2)))
            (rule (evol x t (c + 1)) (evol x t (c + 2)) (evol x t (c + 3))) := by
  unfold eastWindow3
  simp only [evol]
  have e1 : (c - 1) + 1 = c := by omega
  have e2 : (c - 1) + 2 = c + 1 := by omega
  have e3 : (c - 1) + 3 = c + 2 := by omega
  have e4 : (c + 1) - 1 = c := by omega
  have e5 : (c + 1) + 1 = c + 2 := by omega
  have e6 : (c + 2) - 1 = c + 1 := by omega
  have e7 : (c + 2) + 1 = c + 3 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7]

private theorem lsh_branch_step (x : Int → Bool) (t : Nat) (c : Int) (u1 q1 : Nat)
    (hq1lt : q1 < 256) (hu1 : westWindow5 x (t + 1) c = u1)
    (hq1 : q1.testBit (eastWindow3 x (t + 1) c) = true) :
    let b1 := bv (evol x (t + 1) (c - 5)) + 2 * bv (evol x (t + 1) (c - 6))
    let lq := if q1 == 0 then 0 else (getLsh q1 >>> ((u1 &&& 3) <<< 3)) &&& 255
    lq ≠ 0 ∧ nls b1 u1 = westWindow5 x (t + 2) (c - 1) ∧
      lq.testBit (eastWindow3 x (t + 2) (c - 1)) = true := by
  dsimp only
  have hq1ne : (q1 == 0) = false := by
    cases h : (q1 == 0)
    · rfl
    · exact absurd (beq_iff_eq.mp h) (testBit_true_imp_ne_zero hq1)
  have hlow2 : (u1 &&& 3) = bv (evol x (t + 1) c) + 2 * bv (evol x (t + 1) (c - 1)) := by
    rw [← hu1, westWindow5]; exact pack5_low2 _ _ _ _ _
  have hlq : ((getLsh q1 >>> ((u1 &&& 3) <<< 3)) &&& 255).testBit
      (eastWindow3 x (t + 2) (c - 1)) = true := by
    rw [hlow2, eastWindow3_lsh]
    exact lshTree_rule_sound q1 hq1lt (evol x (t + 1) (c - 1)) (evol x (t + 1) c)
      (evol x (t + 1) (c + 1)) (evol x (t + 1) (c + 2)) (evol x (t + 1) (c + 3)) hq1
  rw [hq1ne]
  exact ⟨testBit_true_imp_ne_zero hlq, by rw [← hu1, ← westWindow5_lsh], hlq⟩

private theorem two_step_single (x : Int → Bool) (t : Nat) (c : Int) (u q : Nat)
    (hq : q < 256) (hu : westWindow5 x t c = u) (hv : q.testBit (eastWindow3 x t c) = true) :
    let a0 := bv (evol x t (c - 5))
    let b1 := bv (evol x (t + 1) (c - 5)) + 2 * bv (evol x (t + 1) (c - 6))
    let vp0 := getVert q
    let u1a := nu0 a0 u
    let q1a := if (u &&& 1) == 1 then vp0 &&& 255 else (vp0 >>> 8) &&& 255
    let u1b := if (u &&& 1) == 1 then 0 else nu1 a0 u
    let q1b := if (u &&& 1) == 1 then 0 else (vp0 >>> 16) &&& 255
    let lq1a := if q1a == 0 then 0 else (getLsh q1a >>> ((u1a &&& 3) <<< 3)) &&& 255
    let lq1b := if q1b == 0 then 0 else (getLsh q1b >>> ((u1b &&& 3) <<< 3)) &&& 255
    ((lq1a ≠ 0 ∧ nls b1 u1a = westWindow5 x (t + 2) (c - 1) ∧ lq1a.testBit (eastWindow3 x (t + 2) (c - 1)) = true) ∨
     (lq1b ≠ 0 ∧ nls b1 u1b = westWindow5 x (t + 2) (c - 1) ∧ lq1b.testBit (eastWindow3 x (t + 2) (c - 1)) = true)) := by
  dsimp only
  have hbit0 : (u &&& 1) = bv (evol x t c) := by
    rw [← hu, westWindow5]; exact pack5_bit0 _ _ _ _ _
  have hv_sound := vertTree_rule_sound q hq (evol x t c) (evol x t (c + 1)) (evol x t (c + 2))
    (evol x t (c + 3)) (evol x t (c + 4)) hv
  have hwv := westWindow5_vert x t c
  have hev := eastWindow3_vert x t c
  cases hc : evol x t c
  · have hu0 : ((u &&& 1) == 1) = false := by rw [hbit0, hc]; rfl
    simp only [hu0, Bool.false_eq_true, ↓reduceIte]
    cases hr : evol x t (c + 1)
    · left
      have hu1 : westWindow5 x (t + 1) c = nu0 (bv (evol x t (c - 5))) u := by
        rw [← hu]; exact hwv.2.1 hc hr
      have hq1 : ((getVert q >>> 8) &&& 255).testBit (eastWindow3 x (t + 1) c) = true := by
        rw [hev]; exact hv_sound.2.1 hc hr
      exact lsh_branch_step x t c _ _ (and_255_lt _) hu1 hq1
    · right
      have hu1 : westWindow5 x (t + 1) c = nu1 (bv (evol x t (c - 5))) u := by
        rw [← hu]; exact hwv.2.2 hc hr
      have hq1 : ((getVert q >>> 16) &&& 255).testBit (eastWindow3 x (t + 1) c) = true := by
        rw [hev]; exact hv_sound.2.2 hc hr
      exact lsh_branch_step x t c _ _ (and_255_lt _) hu1 hq1
  · have hu1bit : ((u &&& 1) == 1) = true := by rw [hbit0, hc]; rfl
    simp only [hu1bit, ↓reduceIte]
    left
    have hu1 : westWindow5 x (t + 1) c = nu0 (bv (evol x t (c - 5))) u := by
      rw [← hu]; exact hwv.1 hc
    have hq1 : (getVert q &&& 255).testBit (eastWindow3 x (t + 1) c) = true := by
      rw [hev]; exact hv_sound.1 hc
    exact lsh_branch_step x t c _ _ (and_255_lt _) hu1 hq1

private theorem and_8191_eq_self (x : Nat) (hx : x < 8192) : (x &&& 8191) = x := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 13
  · have hm : (8191 : Nat).testBit i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
             i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp [hm]
  · have hpow : 8192 ≤ 2 ^ i := pow2_le_of_le (by omega : 13 ≤ i)
    have hm : (8191 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by omega)
    have hx0 : x.testBit i = false := Nat.testBit_lt_two_pow (by omega)
    simp [hm, hx0]

private theorem canonPair_unpack (ka kb : Nat) (hka : ka < 8192) (hkb : kb < 8192) :
    ((canonPair ka kb &&& 8191) = ka ∧ (canonPair ka kb >>> 13) = kb) ∨
    ((canonPair ka kb &&& 8191) = kb ∧ (canonPair ka kb >>> 13) = ka) := by
  have unpack_lo (x y : Nat) (hx : x < 8192) : ((x ||| (y <<< 13)) &&& 8191) = x := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hi : i < 13
    · have hlt : ¬(13 ≤ i) := by omega
      have hm : (8191 : Nat).testBit i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
               i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp [hlt, hm]
    · have hpow : 8192 ≤ 2 ^ i := pow2_le_of_le (by omega : 13 ≤ i)
      have hm : (8191 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by omega)
      have hx0 : x.testBit i = false := Nat.testBit_lt_two_pow (by omega)
      simp [hm, hx0]
  have unpack_hi (x y : Nat) (hx : x < 8192) : ((x ||| (y <<< 13)) >>> 13) = y := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
    have hx0 : x.testBit (13 + i) = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (pow2_le_of_le (by omega : 13 ≤ 13 + i)))
    rw [hx0, Bool.false_or]
    have hge : 13 ≤ 13 + i := by omega
    have hsub : 13 + i - 13 = i := by omega
    simp [hge, hsub]
  unfold canonPair
  cases h0 : (ka == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hsw : (kb != 0 && kb < ka)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      left; exact ⟨unpack_lo ka kb hka, unpack_hi ka kb hka⟩
    · simp only [↓reduceIte]
      right; exact ⟨unpack_lo kb ka hkb, unpack_hi kb ka hkb⟩
  · have hka0 : ka = 0 := beq_iff_eq.mp h0
    simp only [↓reduceIte]
    right
    refine ⟨and_8191_eq_self kb hkb, ?_⟩
    rw [hka0]
    have h := unpack_hi kb 0 hkb
    simpa using h

private theorem step2Pair_merge_sound (u1a lq1a u1b lq1b b1 u v : Nat)
    (hlqa : lq1a < 256) (hlqb : lq1b < 256)
    (h : (lq1a ≠ 0 ∧ nls b1 u1a = u ∧ lq1a.testBit v = true) ∨
         (lq1b ≠ 0 ∧ nls b1 u1b = u ∧ lq1b.testBit v = true)) :
    let u2a := if lq1a == 0 then 0 else nls b1 u1a
    let u2b := if lq1b == 0 then 0 else nls b1 u1b
    let m12 := lq1a != 0 && lq1b != 0 && u2a == u2b
    let q2a := if m12 then lq1a ||| lq1b else lq1a
    let q2b := if m12 then 0 else lq1b
    let ka := if q2a == 0 then 0 else (u2a <<< 8) ||| projQ q2a
    let kb := if q2b == 0 then 0 else (u2b <<< 8) ||| projQ q2b
    let mv := canonPair ka kb
    stateCovers (mv &&& 8191) u v ∨ stateCovers (mv >>> 13) u v := by
  intro u2a u2b m12 q2a q2b ka kb mv
  have hq2a_lt : q2a < 256 := by
    dsimp [q2a]; split
    · exact or_lt_256 hlqa hlqb
    · exact hlqa
  have hq2b_lt : q2b < 256 := by dsimp [q2b]; split; omega; exact hlqb
  have hu2a_lt : u2a < 32 := by dsimp [u2a]; split; omega; exact nls_lt_32 _ _
  have hu2b_lt : u2b < 32 := by dsimp [u2b]; split; omega; exact nls_lt_32 _ _
  have hka_lt : ka < 8192 := by dsimp [ka]; split; omega; exact packed_key_lt _ _ hu2a_lt (projQ_lt hq2a_lt)
  have hkb_lt : kb < 8192 := by dsimp [kb]; split; omega; exact packed_key_lt _ _ hu2b_lt (projQ_lt hq2b_lt)
  have hcov_ab : stateCovers ka u v ∨ stateCovers kb u v := by
    rcases h with ⟨hne, hu2, hv2⟩ | ⟨hne, hu2, hv2⟩
    · left
      have hne_b : (lq1a == 0) = false := by cases h' : (lq1a == 0); rfl; exact absurd (beq_iff_eq.mp h') hne
      have hu2a_eq : u2a = u := by dsimp [u2a]; rw [hne_b]; exact hu2
      have hq2a_bit : q2a.testBit v = true := by
        dsimp [q2a]; split
        · rw [Nat.testBit_or, hv2]; rfl
        · exact hv2
      have hq2a_ne : (q2a == 0) = false := by
        cases h' : (q2a == 0); rfl; exact absurd (beq_iff_eq.mp h') (testBit_true_imp_ne_zero hq2a_bit)
      have hka_eq : ka = (u2a <<< 8) ||| projQ q2a := by dsimp [ka]; rw [hq2a_ne]; rfl
      rw [hka_eq]
      exact ⟨by rw [key_unpack_u _ _ (projQ_lt hq2a_lt), hu2a_eq],
             by rw [key_unpack_q _ _ (projQ_lt hq2a_lt)]; exact projQ_bit hq2a_lt hq2a_bit⟩
    · have hne_b : (lq1b == 0) = false := by cases h' : (lq1b == 0); rfl; exact absurd (beq_iff_eq.mp h') hne
      have hu2b_eq : u2b = u := by dsimp [u2b]; rw [hne_b]; exact hu2
      by_cases hm : m12 = true
      · left
        have hu2a_eq : u2a = u2b := by
          have h' := hm; dsimp [m12] at h'
          simp only [Bool.and_eq_true, beq_iff_eq] at h'
          exact h'.2
        have hq2a_eq : q2a = lq1a ||| lq1b := by dsimp [q2a]; rw [hm]; rfl
        have hq2a_bit : q2a.testBit v = true := by
          rw [hq2a_eq, Nat.testBit_or, hv2]; simp
        have hq2a_ne : (q2a == 0) = false := by
          cases h' : (q2a == 0); rfl; exact absurd (beq_iff_eq.mp h') (testBit_true_imp_ne_zero hq2a_bit)
        have hka_eq : ka = (u2a <<< 8) ||| projQ q2a := by dsimp [ka]; rw [hq2a_ne]; rfl
        rw [hka_eq]
        exact ⟨by rw [key_unpack_u _ _ (projQ_lt hq2a_lt), hu2a_eq, hu2b_eq],
               by rw [key_unpack_q _ _ (projQ_lt hq2a_lt)]; exact projQ_bit hq2a_lt hq2a_bit⟩
      · right
        have hq2b_eq : q2b = lq1b := by dsimp [q2b]; simp [hm]
        have hq2b_ne : (q2b == 0) = false := by rw [hq2b_eq]; exact hne_b
        have hkb_eq : kb = (u2b <<< 8) ||| projQ q2b := by dsimp [kb]; rw [hq2b_ne]; rfl
        rw [hkb_eq]
        exact ⟨by rw [key_unpack_u _ _ (projQ_lt hq2b_lt), hu2b_eq],
               by rw [key_unpack_q _ _ (projQ_lt hq2b_lt), hq2b_eq]; exact projQ_bit hlqb hv2⟩
  rcases canonPair_unpack ka kb hka_lt hkb_lt with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · dsimp [mv]; rw [h1, h2]; exact hcov_ab
  · dsimp [mv]; rw [h1, h2]; exact hcov_ab.symm

private theorem step2Pair_sound (x : Int → Bool) (t : Nat) (c : Int) (k : Nat)
    (hcov : stateCovers k (westWindow5 x t c) (eastWindow3 x t c)) :
    MidCovers (step2Pair k (bv (evol x t (c - 5)))
        (bv (evol x (t + 1) (c - 5)) + 2 * bv (evol x (t + 1) (c - 6))))
      (westWindow5 x (t + 2) (c - 1)) (eastWindow3 x (t + 2) (c - 1)) := by
  constructor
  have hts := two_step_single x t c (k >>> 8) (k &&& 255) (and_255_lt k) hcov.1.symm hcov.2
  dsimp only at hts
  unfold step2Pair
  cases hb : ((k >>> 8 &&& 1) == 1)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hts ⊢
    exact step2Pair_merge_sound _ _ _ _ _ _ _
      (by split; omega; exact and_255_lt _) (by split; omega; exact and_255_lt _) hts
  · simp only [hb, ↓reduceIte] at hts ⊢
    rcases hts with ⟨hne, hu2, hv2⟩ | ⟨hne, _, _⟩
    · have hne_b : ((if (getVert (k &&& 255) &&& 255) == 0 then 0 else
          (getLsh (getVert (k &&& 255) &&& 255) >>> ((nu0 (bv (evol x t (c - 5))) (k >>> 8) &&& 3) <<< 3)) &&& 255) == 0) = false := by
        cases h : (_ == 0); rfl; exact absurd (beq_iff_eq.mp h) hne
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
      have hlq_lt : (if (getVert (k &&& 255) &&& 255) == 0 then 0 else
          (getLsh (getVert (k &&& 255) &&& 255) >>> ((nu0 (bv (evol x t (c - 5))) (k >>> 8) &&& 3) <<< 3)) &&& 255) < 256 := by
        split; omega; exact and_255_lt _
      have hpq_lt : projQ _ < 256 := projQ_lt hlq_lt
      have hk_lt : ((nls (bv (evol x (t + 1) (c - 5)) + 2 * bv (evol x (t + 1) (c - 6)))
          (nu0 (bv (evol x t (c - 5))) (k >>> 8)) <<< 8) ||| projQ _) < 8192 :=
        packed_key_lt _ _ (nls_lt_32 _ _) hpq_lt
      left
      rw [and_8191_eq_self _ hk_lt]
      exact ⟨by rw [key_unpack_u _ _ hpq_lt, hu2],
             by rw [key_unpack_q _ _ hpq_lt]; exact projQ_bit hlq_lt hv2⟩
    · simp at hne

private theorem merge2Slots_mem {u0 q0 u1 q1 u v : Nat}
    (hq0 : q0 < 256) (hq1 : q1 < 256)
    (h : (u0 = u ∧ q0.testBit v = true) ∨ (u1 = u ∧ q1.testBit v = true)) :
    ∃ k ∈ merge2Slots u0 q0 u1 q1, stateCovers k u v := by
  unfold merge2Slots
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hq0ne : (q0 == 0) = false := by
      cases h : (q0 == 0); rfl; exact absurd (beq_iff_eq.mp h) (testBit_true_imp_ne_zero hv)
    simp only [hq0ne, Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨(u0 <<< 8) ||| projQ q0, List.mem_singleton_self _,
        by rw [stateCovers, key_unpack_u _ _ (projQ_lt hq0), key_unpack_q _ _ (projQ_lt hq0)]; exact ⟨hu, projQ_bit hq0 hv⟩⟩
    · split
      · have hor : (q0 ||| q1) < 256 := or_lt_256 hq0 hq1
        exact ⟨(u0 <<< 8) ||| projQ (q0 ||| q1), List.mem_singleton_self _,
          by rw [stateCovers, key_unpack_u _ _ (projQ_lt hor), key_unpack_q _ _ (projQ_lt hor)]
             exact ⟨hu, projQ_bit hor (by rw [Nat.testBit_or, hv]; rfl)⟩⟩
      · exact ⟨(u0 <<< 8) ||| projQ q0, List.mem_cons_self ..,
          by rw [stateCovers, key_unpack_u _ _ (projQ_lt hq0), key_unpack_q _ _ (projQ_lt hq0)]; exact ⟨hu, projQ_bit hq0 hv⟩⟩
  · have hq1ne : (q1 == 0) = false := by
      cases h : (q1 == 0); rfl; exact absurd (beq_iff_eq.mp h) (testBit_true_imp_ne_zero hv)
    split
    · simp only [hq1ne, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(u1 <<< 8) ||| projQ q1, List.mem_singleton_self _,
        by rw [stateCovers, key_unpack_u _ _ (projQ_lt hq1), key_unpack_q _ _ (projQ_lt hq1)]; exact ⟨hu, projQ_bit hq1 hv⟩⟩
    · simp only [hq1ne, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i heq
        have hu0 : u0 = u := (beq_iff_eq.mp heq).symm.trans hu
        have hor : (q0 ||| q1) < 256 := or_lt_256 hq0 hq1
        exact ⟨(u0 <<< 8) ||| projQ (q0 ||| q1), List.mem_singleton_self _,
          by rw [stateCovers, key_unpack_u _ _ (projQ_lt hor), key_unpack_q _ _ (projQ_lt hor)]
             exact ⟨hu0, projQ_bit hor (by rw [Nat.testBit_or, hv]; simp)⟩⟩
      · exact ⟨(u1 <<< 8) ||| projQ q1, List.mem_cons_of_mem _ (List.mem_singleton_self _),
          by rw [stateCovers, key_unpack_u _ _ (projQ_lt hq1), key_unpack_q _ _ (projQ_lt hq1)]; exact ⟨hu, projQ_bit hq1 hv⟩⟩

private theorem merge4Slots_mem {u0 q0 u1 q1 u2 q2 u3 q3 u v : Nat}
    (hq0 : q0 < 256) (hq1 : q1 < 256) (hq2 : q2 < 256) (hq3 : q3 < 256)
    (h : (u0 = u ∧ q0.testBit v = true) ∨ (u1 = u ∧ q1.testBit v = true) ∨
         (u2 = u ∧ q2.testBit v = true) ∨ (u3 = u ∧ q3.testBit v = true)) :
    ∃ k ∈ merge4Slots u0 q0 u1 q1 u2 q2 u3 q3, stateCovers k u v := by
  unfold merge4Slots
  let q0' := if q1 != 0 && q0 != 0 && u1 == u0 then q0 ||| q1 else q0
  let q1' := if q1 != 0 && q0 != 0 && u1 == u0 then 0 else q1
  have hq0' : q0' < 256 := by dsimp only [q0']; split; exact or_lt_256 hq0 hq1; exact hq0
  have hq1' : q1' < 256 := by dsimp only [q1']; split; omega; exact hq1
  have h1 : (u0 = u ∧ q0'.testBit v = true) ∨ (u1 = u ∧ q1'.testBit v = true) ∨
            (u2 = u ∧ q2.testBit v = true) ∨ (u3 = u ∧ q3.testBit v = true) := by
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ | h23
    · left; refine ⟨hu, ?_⟩; dsimp only [q0']; split; rw [Nat.testBit_or, hv]; rfl; exact hv
    · by_cases hm : (q1 != 0 && q0 != 0 && u1 == u0) = true
      · left
        have heq : u1 = u0 := by simp only [Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
        refine ⟨heq.symm.trans hu, ?_⟩
        dsimp only [q0']; simp only [hm, ↓reduceIte, Nat.testBit_or, hv, Bool.or_true]
      · right; left; refine ⟨hu, ?_⟩; dsimp only [q1']; simp [hm, hv]
    · exact Or.inr (Or.inr h23)
  let m20 := (q2 != 0 && q0' != 0 && u2 == u0)
  let m21 := (!m20 && q2 != 0 && q1' != 0 && u2 == u1)
  let q0'' := if m20 then q0' ||| q2 else q0'
  let q1'' := if m21 then q1' ||| q2 else q1'
  let q2'' := if m20 || m21 then 0 else q2
  have hq0'' : q0'' < 256 := by dsimp only [q0'']; split; exact or_lt_256 hq0' hq2; exact hq0'
  have hq1'' : q1'' < 256 := by dsimp only [q1'']; split; exact or_lt_256 hq1' hq2; exact hq1'
  have hq2'' : q2'' < 256 := by dsimp only [q2'']; split; omega; exact hq2
  have h2 : (u0 = u ∧ q0''.testBit v = true) ∨ (u1 = u ∧ q1''.testBit v = true) ∨
            (u2 = u ∧ q2''.testBit v = true) ∨ (u3 = u ∧ q3.testBit v = true) := by
    rcases h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | h3
    · left; refine ⟨hu, ?_⟩; dsimp only [q0'']; split; rw [Nat.testBit_or, hv]; rfl; exact hv
    · right; left; refine ⟨hu, ?_⟩; dsimp only [q1'']; split; rw [Nat.testBit_or, hv]; rfl; exact hv
    · by_cases hm20 : m20 = true
      · left
        have heq : u2 = u0 := by dsimp only [m20] at hm20; simp only [Bool.and_eq_true, beq_iff_eq] at hm20; exact hm20.2
        refine ⟨heq.symm.trans hu, ?_⟩
        dsimp only [q0'']; simp only [hm20, ↓reduceIte, Nat.testBit_or, hv, Bool.or_true]
      · by_cases hm21 : m21 = true
        · right; left
          have heq : u2 = u1 := by dsimp only [m21] at hm21; simp only [Bool.and_eq_true, beq_iff_eq] at hm21; exact hm21.2
          refine ⟨heq.symm.trans hu, ?_⟩
          dsimp only [q1'']; simp only [hm21, ↓reduceIte, Nat.testBit_or, hv, Bool.or_true]
        · right; right; left; refine ⟨hu, ?_⟩; dsimp only [q2'']; simp [hm20, hm21, hv]
    · exact Or.inr (Or.inr (Or.inr h3))
  let m30 := (q3 != 0 && q0'' != 0 && u3 == u0)
  let m31 := (!m30 && q3 != 0 && q1'' != 0 && u3 == u1)
  let m32 := (!m30 && !m31 && q3 != 0 && q2'' != 0 && u3 == u2)
  let q0f := if m30 then q0'' ||| q3 else q0''
  let q1f := if m31 then q1'' ||| q3 else q1''
  let q2f := if m32 then q2'' ||| q3 else q2''
  let q3f := if m30 || m31 || m32 then 0 else q3
  have hq0f : q0f < 256 := by dsimp only [q0f]; split; exact or_lt_256 hq0'' hq3; exact hq0''
  have hq1f : q1f < 256 := by dsimp only [q1f]; split; exact or_lt_256 hq1'' hq3; exact hq1''
  have hq2f : q2f < 256 := by dsimp only [q2f]; split; exact or_lt_256 hq2'' hq3; exact hq2''
  have hq3f : q3f < 256 := by dsimp only [q3f]; split; omega; exact hq3
  have h3 : (u0 = u ∧ q0f.testBit v = true) ∨ (u1 = u ∧ q1f.testBit v = true) ∨
            (u2 = u ∧ q2f.testBit v = true) ∨ (u3 = u ∧ q3f.testBit v = true) := by
    rcases h2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · left; refine ⟨hu, ?_⟩; dsimp only [q0f]; split; rw [Nat.testBit_or, hv]; rfl; exact hv
    · right; left; refine ⟨hu, ?_⟩; dsimp only [q1f]; split; rw [Nat.testBit_or, hv]; rfl; exact hv
    · right; right; left; refine ⟨hu, ?_⟩; dsimp only [q2f]; split; rw [Nat.testBit_or, hv]; rfl; exact hv
    · by_cases hm30 : m30 = true
      · left
        have heq : u3 = u0 := by dsimp only [m30] at hm30; simp only [Bool.and_eq_true, beq_iff_eq] at hm30; exact hm30.2
        refine ⟨heq.symm.trans hu, ?_⟩
        dsimp only [q0f]; simp only [hm30, ↓reduceIte, Nat.testBit_or, hv, Bool.or_true]
      · by_cases hm31 : m31 = true
        · right; left
          have heq : u3 = u1 := by dsimp only [m31] at hm31; simp only [Bool.and_eq_true, beq_iff_eq] at hm31; exact hm31.2
          refine ⟨heq.symm.trans hu, ?_⟩
          dsimp only [q1f]; simp only [hm31, ↓reduceIte, Nat.testBit_or, hv, Bool.or_true]
        · by_cases hm32 : m32 = true
          · right; right; left
            have heq : u3 = u2 := by dsimp only [m32] at hm32; simp only [Bool.and_eq_true, beq_iff_eq] at hm32; exact hm32.2
            refine ⟨heq.symm.trans hu, ?_⟩
            dsimp only [q2f]; simp only [hm32, ↓reduceIte, Nat.testBit_or, hv, Bool.or_true]
          · right; right; right; refine ⟨hu, ?_⟩; dsimp only [q3f]; simp [hm30, hm31, hm32, hv]
  change ∃ k ∈ (if q0f == 0 then [] else [(u0 <<< 8) ||| projQ q0f]) ++
               (if q1f == 0 then [] else [(u1 <<< 8) ||| projQ q1f]) ++
               (if q2f == 0 then [] else [(u2 <<< 8) ||| projQ q2f]) ++
               (if q3f == 0 then [] else [(u3 <<< 8) ||| projQ q3f]), stateCovers k u v
  rcases h3 with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hne : (q0f == 0) = false := by cases h : (q0f == 0); rfl; exact absurd (beq_iff_eq.mp h) (testBit_true_imp_ne_zero hv)
    refine ⟨(u0 <<< 8) ||| projQ q0f, ?_,
      by rw [stateCovers, key_unpack_u _ _ (projQ_lt hq0f), key_unpack_q _ _ (projQ_lt hq0f)]; exact ⟨hu, projQ_bit hq0f hv⟩⟩
    simp [hne]
  · have hne : (q1f == 0) = false := by cases h : (q1f == 0); rfl; exact absurd (beq_iff_eq.mp h) (testBit_true_imp_ne_zero hv)
    refine ⟨(u1 <<< 8) ||| projQ q1f, ?_,
      by rw [stateCovers, key_unpack_u _ _ (projQ_lt hq1f), key_unpack_q _ _ (projQ_lt hq1f)]; exact ⟨hu, projQ_bit hq1f hv⟩⟩
    simp [hne]
  · have hne : (q2f == 0) = false := by cases h : (q2f == 0); rfl; exact absurd (beq_iff_eq.mp h) (testBit_true_imp_ne_zero hv)
    refine ⟨(u2 <<< 8) ||| projQ q2f, ?_,
      by rw [stateCovers, key_unpack_u _ _ (projQ_lt hq2f), key_unpack_q _ _ (projQ_lt hq2f)]; exact ⟨hu, projQ_bit hq2f hv⟩⟩
    simp [hne]
  · have hne : (q3f == 0) = false := by cases h : (q3f == 0); rfl; exact absurd (beq_iff_eq.mp h) (testBit_true_imp_ne_zero hv)
    refine ⟨(u3 <<< 8) ||| projQ q3f, ?_,
      by rw [stateCovers, key_unpack_u _ _ (projQ_lt hq3f), key_unpack_q _ _ (projQ_lt hq3f)]; exact ⟨hu, projQ_bit hq3f hv⟩⟩
    simp [hne]

private theorem two_step_slot_helper (x : Int → Bool) (t : Nat) (c : Int) (k : Nat)
    (hcov : stateCovers k (westWindow5 x t c) (eastWindow3 x t c)) :
    let u2 := k >>> 8
    let q2 := k &&& 255
    let vp2 := if q2 == 0 then 0 else getVert q2
    let a2 := bv (evol x t (c - 5))
    let b3 := bv (evol x (t + 1) (c - 5)) + 2 * bv (evol x (t + 1) (c - 6))
    let u30 := if q2 == 0 then 0 else nu0 a2 u2
    let q30 := if q2 == 0 then 0 else if (u2 &&& 1) == 1 then vp2 &&& 255 else (vp2 >>> 8) &&& 255
    let u31 := if q2 == 0 || (u2 &&& 1) == 1 then 0 else nu1 a2 u2
    let q31 := if q2 == 0 || (u2 &&& 1) == 1 then 0 else (vp2 >>> 16) &&& 255
    let lq30 := if q30 == 0 then 0 else (getLsh q30 >>> ((u30 &&& 3) <<< 3)) &&& 255
    let lq31 := if q31 == 0 then 0 else (getLsh q31 >>> ((u31 &&& 3) <<< 3)) &&& 255
    ((if lq30 == 0 then 0 else nls b3 u30) = westWindow5 x (t + 2) (c - 1) ∧ lq30.testBit (eastWindow3 x (t + 2) (c - 1)) = true) ∨
    ((if lq31 == 0 then 0 else nls b3 u31) = westWindow5 x (t + 2) (c - 1) ∧ lq31.testBit (eastWindow3 x (t + 2) (c - 1)) = true) := by
  dsimp only
  have hq2ne : ((k &&& 255) == 0) = false := by
    cases h : ((k &&& 255) == 0); rfl; exact absurd (beq_iff_eq.mp h) (testBit_true_imp_ne_zero hcov.2)
  have hts := two_step_single x t c (k >>> 8) (k &&& 255) (and_255_lt _) hcov.1.symm hcov.2
  dsimp only at hts
  simp only [hq2ne, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
  rcases hts with ⟨hne, hu, hv⟩ | ⟨hne, hu, hv⟩
  · left
    have hne_b : ((if (if ((k >>> 8) &&& 1) == 1 then getVert (k &&& 255) &&& 255 else (getVert (k &&& 255) >>> 8) &&& 255) == 0 then 0 else
        (getLsh (if ((k >>> 8) &&& 1) == 1 then getVert (k &&& 255) &&& 255 else (getVert (k &&& 255) >>> 8) &&& 255) >>>
          ((nu0 (bv (evol x t (c - 5))) (k >>> 8) &&& 3) <<< 3)) &&& 255) == 0) = false := by
      cases h : (_ == 0); rfl; exact absurd (beq_iff_eq.mp h) hne
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hu, hv⟩
  · right
    have hne_b : ((if (if ((k >>> 8) &&& 1) == 1 then 0 else (getVert (k &&& 255) >>> 16) &&& 255) == 0 then 0 else
        (getLsh (if ((k >>> 8) &&& 1) == 1 then 0 else (getVert (k &&& 255) >>> 16) &&& 255) >>>
          (((if ((k >>> 8) &&& 1) == 1 then 0 else nu1 (bv (evol x t (c - 5))) (k >>> 8)) &&& 3) <<< 3)) &&& 255) == 0) = false := by
      cases h : (_ == 0); rfl; exact absurd (beq_iff_eq.mp h) hne
    simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hu, hv⟩

private theorem step2FromMid_sound (x : Int → Bool) (t : Nat) (c : Int) {mv : Nat}
    (hmc : MidCovers mv (westWindow5 x t c) (eastWindow3 x t c)) :
    ∃ k' ∈ step2FromMid mv (bv (evol x t (c - 5)))
        (bv (evol x (t + 1) (c - 5)) + 2 * bv (evol x (t + 1) (c - 6))),
      stateCovers k' (westWindow5 x (t + 2) (c - 1)) (eastWindow3 x (t + 2) (c - 1)) := by
  have hcov := hmc.covers
  unfold step2FromMid
  dsimp only
  cases hkb0 : ((mv >>> 13) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply merge4Slots_mem
      (ite_zero_lt (by decide) (and_255_lt _))
      (ite_zero_lt (by decide) (and_255_lt _))
      (ite_zero_lt (by decide) (and_255_lt _))
      (ite_zero_lt (by decide) (and_255_lt _))
    rcases hcov with hcova | hcovb
    · rcases two_step_slot_helper x t c (mv &&& 8191) hcova with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    · rcases two_step_slot_helper x t c (mv >>> 13) hcovb with h2 | h3
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
  · have hkb_zero : (mv >>> 13) = 0 := beq_iff_eq.mp hkb0
    have hcova : stateCovers (mv &&& 8191) (westWindow5 x t c) (eastWindow3 x t c) := by
      rcases hcov with ha | hb
      · exact ha
      · exfalso; have hbit := hb.2; rw [hkb_zero] at hbit; simp at hbit
    have hq2a_ne : (((mv &&& 8191) &&& 255) == 0) = false := by
      cases h : (((mv &&& 8191) &&& 255) == 0); rfl; exact absurd (beq_iff_eq.mp h) (testBit_true_imp_ne_zero hcova.2)
    have hts := two_step_single x t c ((mv &&& 8191) >>> 8) ((mv &&& 8191) &&& 255) (and_255_lt _) hcova.1.symm hcova.2
    dsimp only at hts
    simp only [hq2a_ne, Bool.false_eq_true, ↓reduceIte]
    cases hu1b : ((((mv &&& 8191) >>> 8) &&& 1) == 1)
    · simp only [hu1b, Bool.false_eq_true, ↓reduceIte] at hts ⊢
      apply merge2Slots_mem (by split; omega; exact and_255_lt _) (by split; omega; exact and_255_lt _)
      rcases hts with ⟨hne, hu, hv⟩ | ⟨hne, hu, hv⟩
      · left
        have hne_b : ((if ((getVert ((mv &&& 8191) &&& 255) >>> 8) &&& 255) == 0 then 0 else
            (getLsh ((getVert ((mv &&& 8191) &&& 255) >>> 8) &&& 255) >>>
              ((nu0 (bv (evol x t (c - 5))) ((mv &&& 8191) >>> 8) &&& 3) <<< 3)) &&& 255) == 0) = false := by
          cases h : (_ == 0); rfl; exact absurd (beq_iff_eq.mp h) hne
        simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hu, hv⟩
      · right
        have hne_b : ((if ((getVert ((mv &&& 8191) &&& 255) >>> 16) &&& 255) == 0 then 0 else
            (getLsh ((getVert ((mv &&& 8191) &&& 255) >>> 16) &&& 255) >>>
              ((nu1 (bv (evol x t (c - 5))) ((mv &&& 8191) >>> 8) &&& 3) <<< 3)) &&& 255) == 0) = false := by
          cases h : (_ == 0); rfl; exact absurd (beq_iff_eq.mp h) hne
        simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hu, hv⟩
    · simp only [hu1b, ↓reduceIte] at hts ⊢
      rcases hts with ⟨hne, hu, hv⟩ | ⟨hne, _, _⟩
      · have hne_b : ((if (getVert ((mv &&& 8191) &&& 255) &&& 255) == 0 then 0 else
            (getLsh (getVert ((mv &&& 8191) &&& 255) &&& 255) >>>
              ((nu0 (bv (evol x t (c - 5))) ((mv &&& 8191) >>> 8) &&& 3) <<< 3)) &&& 255) == 0) = false := by
          cases h : (_ == 0); rfl; exact absurd (beq_iff_eq.mp h) hne
        have hlq_lt : (if (getVert ((mv &&& 8191) &&& 255) &&& 255) == 0 then 0 else
            (getLsh (getVert ((mv &&& 8191) &&& 255) &&& 255) >>>
              ((nu0 (bv (evol x t (c - 5))) ((mv &&& 8191) >>> 8) &&& 3) <<< 3)) &&& 255) < 256 := by
          split; omega; exact and_255_lt _
        simp only [hne_b, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, List.mem_singleton_self _,
          by rw [stateCovers, key_unpack_u _ _ (projQ_lt hlq_lt), key_unpack_q _ _ (projQ_lt hlq_lt)]
             exact ⟨hu, projQ_bit hlq_lt hv⟩⟩
      · simp at hne

private def slStep (k choice : Nat) : List Nat :=
  slNext4 k (choice &&& 1) ((choice >>> 1) &&& 3) ((choice >>> 3) &&& 1) ((choice >>> 4) &&& 3)

private theorem unpack_blockInput (a0 b1 a2 b3 : Nat)
    (ha0 : a0 < 2) (hb1 : b1 < 4) (ha2 : a2 < 2) (hb3 : b3 < 4) :
    let ch := a0 + 2 * b1 + 8 * a2 + 16 * b3
    (ch &&& 1) = a0 ∧ ((ch >>> 1) &&& 3) = b1 ∧ ((ch >>> 3) &&& 1) = a2 ∧ ((ch >>> 4) &&& 3) = b3 := by
  have h1 : (a0 + 2 * b1 + 8 * a2 + 16 * b3) &&& 1 = a0 := by
    rw [Nat.and_one_is_mod]; omega
  have h2 : ((a0 + 2 * b1 + 8 * a2 + 16 * b3) >>> 1) &&& 3 = b1 := by
    rw [Nat.shiftRight_eq_div_pow, show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have h3 : ((a0 + 2 * b1 + 8 * a2 + 16 * b3) >>> 3) &&& 1 = a2 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; omega
  have h4 : ((a0 + 2 * b1 + 8 * a2 + 16 * b3) >>> 4) &&& 3 = b3 := by
    rw [Nat.shiftRight_eq_div_pow, show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  exact ⟨h1, h2, h3, h4⟩

private theorem slStep_eq_step2 (k a0 b1 a2 b3 : Nat)
    (ha0 : a0 < 2) (hb1 : b1 < 4) (ha2 : a2 < 2) (hb3 : b3 < 4) :
    slStep k (a0 + 2 * b1 + 8 * a2 + 16 * b3) = step2FromMid (step2Pair k a0 b1) a2 b3 := by
  obtain ⟨u0, u1, u2, u3⟩ := unpack_blockInput a0 b1 a2 b3 ha0 hb1 ha2 hb3
  unfold slStep slNext4
  rw [u0, u1, u2, u3]

private theorem slStep_evol_core (x : Int → Bool) (t : Nat) (c : Int) (k : Nat)
    (a0 b1 a2 b3 : Nat)
    (ha0 : a0 < 2) (hb1 : b1 < 4) (ha2 : a2 < 2) (hb3 : b3 < 4)
    (ea0 : a0 = bv (evol x t (c - 5)))
    (eb1 : b1 = bv (evol x (t + 1) (c - 5)) + 2 * bv (evol x (t + 1) (c - 6)))
    (ea2 : a2 = bv (evol x (t + 2) (c - 1 - 5)))
    (eb3 : b3 = bv (evol x (t + 2 + 1) (c - 1 - 5)) + 2 * bv (evol x (t + 2 + 1) (c - 1 - 6)))
    (hcov : stateCovers k (westWindow5 x t c) (eastWindow3 x t c)) :
    ∃ k' ∈ slStep k (a0 + 2 * b1 + 8 * a2 + 16 * b3),
      stateCovers k' (westWindow5 x (t + 2 + 2) (c - 1 - 1))
                     (eastWindow3 x (t + 2 + 2) (c - 1 - 1)) := by
  have h1 := step2Pair_sound x t c k hcov
  have h2 := step2FromMid_sound x (t + 2) (c - 1) h1
  rw [slStep_eq_step2 k a0 b1 a2 b3 ha0 hb1 ha2 hb3, ea0, eb1, ea2, eb3]
  exact h2

private theorem slStep_evol_sound (x : Int → Bool) (c0 : Int) (kStep : Nat) (k : Nat)
    (hcov : stateCovers k (westWindow5 x (4 * kStep) (c0 + 2 - 2 * kStep))
                          (eastWindow3 x (4 * kStep) (c0 + 2 - 2 * kStep))) :
    ∃ k' ∈ slStep k (slantedBlockInput x c0 kStep),
      stateCovers k' (westWindow5 x (4 * (kStep + 1)) (c0 + 2 - 2 * (kStep + 1)))
                     (eastWindow3 x (4 * (kStep + 1)) (c0 + 2 - 2 * (kStep + 1))) := by
  have ha0 : bv (evol x (4 * kStep) (c0 + 2 - 2 * ↑kStep - 5)) < 2 := by
    cases evol x (4 * kStep) (c0 + 2 - 2 * ↑kStep - 5) <;> decide
  have hb1 : bv (evol x (4 * kStep + 1) (c0 + 2 - 2 * ↑kStep - 5)) +
      2 * bv (evol x (4 * kStep + 1) (c0 + 2 - 2 * ↑kStep - 6)) < 4 := by
    cases evol x (4 * kStep + 1) (c0 + 2 - 2 * ↑kStep - 5) <;>
    cases evol x (4 * kStep + 1) (c0 + 2 - 2 * ↑kStep - 6) <;> decide
  have ha2 : bv (evol x (4 * kStep + 2) (c0 + 2 - 2 * ↑kStep - 6)) < 2 := by
    cases evol x (4 * kStep + 2) (c0 + 2 - 2 * ↑kStep - 6) <;> decide
  have hb3 : bv (evol x (4 * kStep + 3) (c0 + 2 - 2 * ↑kStep - 6)) +
      2 * bv (evol x (4 * kStep + 3) (c0 + 2 - 2 * ↑kStep - 7)) < 4 := by
    cases evol x (4 * kStep + 3) (c0 + 2 - 2 * ↑kStep - 6) <;>
    cases evol x (4 * kStep + 3) (c0 + 2 - 2 * ↑kStep - 7) <;> decide
  have ec1 : c0 + 2 - 2 * ↑kStep - 1 - 5 = c0 + 2 - 2 * ↑kStep - 6 := by omega
  have ec2 : c0 + 2 - 2 * ↑kStep - 1 - 6 = c0 + 2 - 2 * ↑kStep - 7 := by omega
  have ec3 : c0 + 2 - 2 * ↑kStep - 1 - 1 = c0 + 2 - 2 * ↑(kStep + 1) := by omega
  have et1 : 4 * kStep + 2 + 1 = 4 * kStep + 3 := by omega
  have et2 : 4 * kStep + 2 + 2 = 4 * (kStep + 1) := by omega
  have hcore := slStep_evol_core x (4 * kStep) (c0 + 2 - 2 * ↑kStep) k
    (bv (evol x (4 * kStep) (c0 + 2 - 2 * ↑kStep - 5)))
    (bv (evol x (4 * kStep + 1) (c0 + 2 - 2 * ↑kStep - 5)) +
     2 * bv (evol x (4 * kStep + 1) (c0 + 2 - 2 * ↑kStep - 6)))
    (bv (evol x (4 * kStep + 2) (c0 + 2 - 2 * ↑kStep - 6)))
    (bv (evol x (4 * kStep + 3) (c0 + 2 - 2 * ↑kStep - 6)) +
     2 * bv (evol x (4 * kStep + 3) (c0 + 2 - 2 * ↑kStep - 7)))
    ha0 hb1 ha2 hb3 rfl rfl (by rw [ec1]) (by rw [et1, ec1, ec2]) hcov
  rw [et2, ec3] at hcore
  exact hcore

/-! ### 4. Deterministic 4-tick slanted-ray decoding from a trace -/

private def decodeBlock4 (u choice : Nat) : List Bool :=
  let a0 := choice &&& 1
  let b1 := (choice >>> 1) &&& 3
  let r0 := u.testBit 2
  let r1 := rule (u.testBit 3) (u.testBit 2) (u.testBit 1)
  let u1 := nu0 a0 u
  let r2 := rule (u1.testBit 4) (u1.testBit 3) (u1.testBit 2)
  let u2 := nls b1 u1
  let r3 := rule (u2.testBit 3) (u2.testBit 2) (u2.testBit 1)
  [r0, r1, r2, r3]

private def decodeTrace (L : Nat → Nat) : List Nat → List Bool
  | [] => []
  | k :: ks => decodeBlock4 (k >>> 8) (L 0) ++ decodeTrace (fun i => L (i + 1)) ks

private theorem pack5_testBits (u0 u1 u2 u3 u4 : Bool) :
    let u := pack5 u0 u1 u2 u3 u4
    u.testBit 0 = u0 ∧ u.testBit 1 = u1 ∧ u.testBit 2 = u2 ∧ u.testBit 3 = u3 ∧ u.testBit 4 = u4 := by
  cases u0 <;> cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> decide

private theorem decodeBlock4_evol_aux (a0 b10 b11 u0 u1 u2 u3 u4 : Bool) :
    let u := pack5 u0 u1 u2 u3 u4
    let u1v := nu0 (bv a0) u
    let u2v := nls (bv b10 + 2 * bv b11) u1v
    let e0 := u2
    let e1 := rule u3 u2 u1
    let c4_1 := rule a0 u4 u3
    let c3_1 := rule u4 u3 u2
    let c2_1 := rule u3 u2 u1
    let c1_1 := rule u2 u1 u0
    let e2 := rule c4_1 c3_1 c2_1
    let c4_2 := rule b10 c4_1 c3_1
    let c3_2 := rule c4_1 c3_1 c2_1
    let c2_2 := rule c3_1 c2_1 c1_1
    let e3 := rule c4_2 c3_2 c2_2
    u.testBit 2 = e0 ∧
    rule (u.testBit 3) (u.testBit 2) (u.testBit 1) = e1 ∧
    rule (u1v.testBit 4) (u1v.testBit 3) (u1v.testBit 2) = e2 ∧
    rule (u2v.testBit 3) (u2v.testBit 2) (u2v.testBit 1) = e3 := by
  dsimp only
  obtain ⟨_, h1, h2, h3, _⟩ := pack5_testBits u0 u1 u2 u3 u4
  rw [nu0_pack5, nls_pack5]
  obtain ⟨_, _, h12, h13, h14⟩ := pack5_testBits (rule u1 u0 false) (rule u2 u1 u0) (rule u3 u2 u1) (rule u4 u3 u2) (rule a0 u4 u3)
  obtain ⟨_, h21, h22, h23, _⟩ := pack5_testBits
    (rule (rule u3 u2 u1) (rule u2 u1 u0) (rule u1 u0 false))
    (rule (rule u4 u3 u2) (rule u3 u2 u1) (rule u2 u1 u0))
    (rule (rule a0 u4 u3) (rule u4 u3 u2) (rule u3 u2 u1))
    (rule b10 (rule a0 u4 u3) (rule u4 u3 u2))
    (rule b11 b10 (rule a0 u4 u3))
  rw [h1, h2, h3, h12, h13, h14, h21, h22, h23]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem decodeBlock4_evol (x : Int → Bool) (c0 : Int) (k : Nat) :
    decodeBlock4 (westWindow5 x (4 * k) (c0 + 2 - 2 * k)) (slantedBlockInput x c0 k) =
      [evol x (4 * k) (c0 - 2 * k),
       evol x (4 * k + 1) (c0 - 2 * k),
       evol x (4 * k + 2) (c0 - 2 * k - 1),
       evol x (4 * k + 3) (c0 - 2 * k - 1)] := by
  unfold decodeBlock4 slantedBlockInput
  have ha0 : bv (evol x (4 * k) (c0 + 2 - 2 * ↑k - 5)) < 2 := by
    cases evol x (4 * k) (c0 + 2 - 2 * ↑k - 5) <;> decide
  have hb1 : bv (evol x (4 * k + 1) (c0 + 2 - 2 * ↑k - 5)) +
      2 * bv (evol x (4 * k + 1) (c0 + 2 - 2 * ↑k - 6)) < 4 := by
    cases evol x (4 * k + 1) (c0 + 2 - 2 * ↑k - 5) <;>
    cases evol x (4 * k + 1) (c0 + 2 - 2 * ↑k - 6) <;> decide
  have ha2 : bv (evol x (4 * k + 2) (c0 + 2 - 2 * ↑k - 6)) < 2 := by
    cases evol x (4 * k + 2) (c0 + 2 - 2 * ↑k - 6) <;> decide
  have hb3 : bv (evol x (4 * k + 3) (c0 + 2 - 2 * ↑k - 6)) +
      2 * bv (evol x (4 * k + 3) (c0 + 2 - 2 * ↑k - 7)) < 4 := by
    cases evol x (4 * k + 3) (c0 + 2 - 2 * ↑k - 6) <;>
    cases evol x (4 * k + 3) (c0 + 2 - 2 * ↑k - 7) <;> decide
  obtain ⟨u0, u1, _, _⟩ := unpack_blockInput _ _ _ _ ha0 hb1 ha2 hb3
  rw [u0, u1]
  let c : Int := c0 + 2 - 2 * ↑k
  obtain ⟨h0, h1, h2, h3⟩ := decodeBlock4_evol_aux
    (evol x (4 * k) (c - 5))
    (evol x (4 * k + 1) (c - 5))
    (evol x (4 * k + 1) (c - 6))
    (evol x (4 * k) c)
    (evol x (4 * k) (c - 1))
    (evol x (4 * k) (c - 2))
    (evol x (4 * k) (c - 3))
    (evol x (4 * k) (c - 4))
  rw [westWindow5]
  change [_, _, _, _] = _
  rw [h1, h2, h3, h0]
  have g0 : c - 2 = c0 - 2 * ↑k := by omega
  have g1 : c - 3 = c0 - 2 * ↑k - 1 := by omega
  have r1 : evol x (4 * k + 1) (c - 2) = rule (evol x (4 * k) (c - 3)) (evol x (4 * k) (c - 2)) (evol x (4 * k) (c - 1)) := by
    simp only [evol]; rw [show c - 2 - 1 = c - 3 by omega, show c - 2 + 1 = c - 1 by omega]
  have r4_1 : evol x (4 * k + 1) (c - 4) = rule (evol x (4 * k) (c - 5)) (evol x (4 * k) (c - 4)) (evol x (4 * k) (c - 3)) := by
    simp only [evol]; rw [show c - 4 - 1 = c - 5 by omega, show c - 4 + 1 = c - 3 by omega]
  have r3_1 : evol x (4 * k + 1) (c - 3) = rule (evol x (4 * k) (c - 4)) (evol x (4 * k) (c - 3)) (evol x (4 * k) (c - 2)) := by
    simp only [evol]; rw [show c - 3 - 1 = c - 4 by omega, show c - 3 + 1 = c - 2 by omega]
  have r1_1 : evol x (4 * k + 1) (c - 1) = rule (evol x (4 * k) (c - 2)) (evol x (4 * k) (c - 1)) (evol x (4 * k) c) := by
    simp only [evol]; rw [show c - 1 - 1 = c - 2 by omega, show c - 1 + 1 = c by omega]
  have r2 : evol x (4 * k + 2) (c - 3) = rule (evol x (4 * k + 1) (c - 4)) (evol x (4 * k + 1) (c - 3)) (evol x (4 * k + 1) (c - 2)) := by
    simp only [evol]; rw [show c - 3 - 1 = c - 4 by omega, show c - 3 + 1 = c - 2 by omega]
  have r4_2 : evol x (4 * k + 2) (c - 4) = rule (evol x (4 * k + 1) (c - 5)) (evol x (4 * k + 1) (c - 4)) (evol x (4 * k + 1) (c - 3)) := by
    simp only [evol]; rw [show c - 4 - 1 = c - 5 by omega, show c - 4 + 1 = c - 3 by omega]
  have r2_2 : evol x (4 * k + 2) (c - 2) = rule (evol x (4 * k + 1) (c - 3)) (evol x (4 * k + 1) (c - 2)) (evol x (4 * k + 1) (c - 1)) := by
    simp only [evol]; rw [show c - 2 - 1 = c - 3 by omega, show c - 2 + 1 = c - 1 by omega]
  have r3 : evol x (4 * k + 3) (c - 3) = rule (evol x (4 * k + 2) (c - 4)) (evol x (4 * k + 2) (c - 3)) (evol x (4 * k + 2) (c - 2)) := by
    simp only [evol]; rw [show c - 3 - 1 = c - 4 by omega, show c - 3 + 1 = c - 2 by omega]
  have hrhs : [evol x (4 * k) (c0 - 2 * ↑k), evol x (4 * k + 1) (c0 - 2 * ↑k),
               evol x (4 * k + 2) (c0 - 2 * ↑k - 1), evol x (4 * k + 3) (c0 - 2 * ↑k - 1)] =
              [evol x (4 * k) (c - 2), evol x (4 * k + 1) (c - 2),
               evol x (4 * k + 2) (c - 3), evol x (4 * k + 3) (c - 3)] := by
    rw [g0, g1]
  rw [hrhs, r3, r4_2, r2, r2_2, r4_1, r3_1, r1, r1_1]

private theorem slantedRayWord_range_block (x : Int → Bool) (c0 : Int) :
    ∀ m k0,
      ((List.range (4 * m + 4)).map fun i => evol x (4 * k0 + i) (c0 - ((4 * k0 + i) / 2 : Nat))) =
      [evol x (4 * k0) (c0 - 2 * k0),
       evol x (4 * k0 + 1) (c0 - 2 * k0),
       evol x (4 * k0 + 2) (c0 - 2 * k0 - 1),
       evol x (4 * k0 + 3) (c0 - 2 * k0 - 1)] ++
      match m with
      | 0 => []
      | m' + 1 => (List.range (4 * m' + 4)).map fun i => evol x (4 * (k0 + 1) + i) (c0 - ((4 * (k0 + 1) + i) / 2 : Nat)) := by
  intro m k0
  have split4 : ∀ n, List.range (n + 4) = [0, 1, 2, 3] ++ (List.range n).map (· + 4) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n + 1 + 4 = (n + 4) + 1 by omega, List.range_succ, ih, List.range_succ, List.map_append]
      simp
  rw [split4 (4 * m), List.map_append, List.map_map]
  congr 1
  · simp only [List.map_cons, List.map_nil]
    have d0 : (4 * k0 + 0) / 2 = 2 * k0 := by omega
    have d1 : (4 * k0 + 1) / 2 = 2 * k0 := by omega
    have d2 : (4 * k0 + 2) / 2 = 2 * k0 + 1 := by omega
    have d3 : (4 * k0 + 3) / 2 = 2 * k0 + 1 := by omega
    have e0 : c0 - ↑((4 * k0 + 0) / 2) = c0 - 2 * ↑k0 := by rw [d0]; omega
    have e1 : c0 - ↑((4 * k0 + 1) / 2) = c0 - 2 * ↑k0 := by rw [d1]; omega
    have e2 : c0 - ↑((4 * k0 + 2) / 2) = c0 - 2 * ↑k0 - 1 := by rw [d2]; omega
    have e3 : c0 - ↑((4 * k0 + 3) / 2) = c0 - 2 * ↑k0 - 1 := by rw [d3]; omega
    rw [e0, e1, e2, e3, Nat.add_zero]
  · cases m with
    | zero => rfl
    | succ m' =>
      rw [show 4 * (m' + 1) = 4 * m' + 4 by omega]
      apply List.map_congr_left
      intro i _
      have h1 : 4 * k0 + (i + 4) = 4 * (k0 + 1) + i := by omega
      change evol x (4 * k0 + (i + 4)) (c0 - ↑((4 * k0 + (i + 4)) / 2)) = _
      rw [h1]

private theorem trace_exists_and_decodes (x : Int → Bool) (c0 : Int) :
    ∀ m k0 k (L : Nat → Nat),
      (∀ j ≤ m, slantedBlockInput x c0 (k0 + j) = L j) →
      stateCovers k (westWindow5 x (4 * k0) (c0 + 2 - 2 * k0))
                    (eastWindow3 x (4 * k0) (c0 + 2 - 2 * k0)) →
      ∃ tr ∈ bpTraces slStep L m k,
        decodeTrace L tr =
          (List.range (4 * m + 4)).map fun i => evol x (4 * k0 + i) (c0 - ((4 * k0 + i) / 2 : Nat)) := by
  intro m
  induction m with
  | zero =>
    intro k0 k L hL hcov
    refine ⟨[k], List.mem_singleton_self _, ?_⟩
    rw [slantedRayWord_range_block x c0 0 k0, List.append_nil]
    simp only [decodeTrace, List.append_nil]
    rw [hcov.1, ← hL 0 (Nat.le_refl _), Nat.add_zero]
    exact decodeBlock4_evol x c0 k0
  | succ m ih =>
    intro k0 k L hL hcov
    obtain ⟨k', hk'mem, hk'cov⟩ := slStep_evol_sound x c0 k0 k hcov
    have hL0 : slantedBlockInput x c0 k0 = L 0 := by simpa using hL 0 (Nat.zero_le _)
    rw [hL0] at hk'mem
    have hL' : ∀ j ≤ m, slantedBlockInput x c0 ((k0 + 1) + j) = L (j + 1) := by
      intro j hj
      rw [show (k0 + 1) + j = k0 + (j + 1) by omega]
      exact hL (j + 1) (by omega)
    obtain ⟨tr', htr'mem, htr'dec⟩ := ih (k0 + 1) k' (fun j => L (j + 1)) hL' hk'cov
    refine ⟨k :: tr', ?_, ?_⟩
    · simp only [bpTraces, List.mem_flatMap, List.mem_map]
      exact ⟨k', hk'mem, tr', htr'mem, rfl⟩
    · rw [slantedRayWord_range_block x c0 (m + 1) k0]
      simp only [decodeTrace]
      rw [htr'dec, hcov.1, ← hL0, decodeBlock4_evol x c0 k0]

/-! ### 5. Connecting the 2-step factored certificate pages to `bellman_perron_kstep_bound` -/

private theorem first_half_all_ok : ∀ s, s < slN → checkFirstHalfState s = true := by
  intro s hs
  unfold slN at hs
  by_cases h0 : s < 512
  · exact allRangeAux_sound 9 0 checkFirstHalfState Rule30Certificates.SlantedFluxSubFifthF0.page_ok s (Nat.zero_le _) h0
  · by_cases h1 : s < 1024
    · exact allRangeAux_sound 9 512 checkFirstHalfState Rule30Certificates.SlantedFluxSubFifthF1.page_ok s (by omega) h1
    · exact allRangeAux_sound 8 1024 checkFirstHalfState Rule30Certificates.SlantedFluxSubFifthF2.page_ok s (by omega) (by have : (1 <<< 8) = 256 := rfl; omega)

private theorem second_half_all_ok : ∀ m, m < slMidN → checkSecondHalf m = true := by
  intro m hm
  unfold slMidN at hm
  by_cases h0 : m < 512
  · exact allRangeAux_sound 9 0 checkSecondHalf Rule30Certificates.SlantedFluxSubFifthS0.page_ok m (Nat.zero_le _) h0
  · by_cases h1 : m < 1024
    · exact allRangeAux_sound 9 512 checkSecondHalf Rule30Certificates.SlantedFluxSubFifthS1.page_ok m (by omega) h1
    · by_cases h2 : m < 1280
      · exact allRangeAux_sound 8 1024 checkSecondHalf Rule30Certificates.SlantedFluxSubFifthS2.page_ok m (by omega) h2
      · by_cases h3 : m < 1536
        · exact allRangeAux_sound 8 1280 checkSecondHalf Rule30Certificates.SlantedFluxSubFifthS3.page_ok m (by omega) h3
        · exact allRangeAux_sound 6 1536 checkSecondHalf Rule30Certificates.SlantedFluxSubFifthS4.page_ok m (by omega) (by have : (1 <<< 6) = 64 := rfl; omega)

private def slActive (k : Nat) : Prop := k < 8192 ∧ uqWeight k ≠ 0

private theorem ble_false_of_lt {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases h' : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true h') (by omega)

private theorem ifZero_eq {α : Type} (n : Nat) (a b : α) :
    ifZero n a b = if n == 0 then a else b := by
  unfold ifZero; cases n <;> rfl

private theorem ifTrue_eq {α : Type} (c : Bool) (a b : α) :
    ifTrue c a b = if c = true then a else b := by
  unfold ifTrue; cases c <;> rfl

private theorem ifOdd_eq {α : Type} (u : Nat) (a b : α) :
    ifOdd u a b = if (u &&& 1) == 1 then a else b := by
  unfold ifOdd
  have hmod : Nat.land u 1 = u % 2 := Nat.and_one_is_mod u
  have hlt : u % 2 < 2 := Nat.mod_lt u (by decide)
  change (match Nat.land u 1 with | 0 => b | _ => a) = (if Nat.land u 1 == 1 then a else b)
  rw [hmod]
  revert hlt; generalize u % 2 = r; intro hlt
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> rfl

private theorem check1SlotBound_sound {pm u0 q0 : Nat}
    (hu0 : u0 < 32) (hq0 : q0 < 256) (h : check1SlotBound pm u0 q0 = true) :
    (∀ k' ∈ (if q0 == 0 then [] else [(u0 <<< 8) ||| projQ q0]), slActive k') ∧
    (((if q0 == 0 then [] else [(u0 <<< 8) ||| projQ q0]).map uqWeight).sum ≤ pm) := by
  unfold check1SlotBound at h
  simp only [ifZero_eq] at h
  cases hq : (q0 == 0)
  · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hw : (uqWeight (Nat.lor (Nat.shiftLeft u0 8) (projQ q0)) == 0)
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
      have hne : uqWeight ((u0 <<< 8) ||| projQ q0) ≠ 0 := by
        intro hz; change (uqWeight ((u0 <<< 8) ||| projQ q0) == 0) = false at hw; rw [hz] at hw; exact Bool.noConfusion hw
      have hsum : uqWeight ((u0 <<< 8) ||| projQ q0) ≤ pm := Nat.le_of_ble_eq_true h
      refine ⟨?_, by simpa using hsum⟩
      intro k' hk'
      rw [List.mem_singleton] at hk'
      subst hk'
      exact ⟨packed_key_lt u0 (projQ q0) hu0 (projQ_lt hq0), hne⟩
    · simp only [hw, ↓reduceIte] at h; exact Bool.noConfusion h
  · simp

private theorem check2SlotsBound_sound {pm u0 q0 u1 q1 : Nat}
    (hu0 : u0 < 32) (hq0 : q0 < 256) (hu1 : u1 < 32) (hq1 : q1 < 256)
    (h : check2SlotsBound pm u0 q0 u1 q1 = true) :
    (∀ k' ∈ merge2Slots u0 q0 u1 q1, slActive k') ∧
    (((merge2Slots u0 q0 u1 q1).map uqWeight).sum ≤ pm) := by
  unfold check2SlotsBound at h
  simp only [ifZero_eq, ifTrue_eq] at h
  unfold merge2Slots
  cases h0 : (q0 == 0)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h1 : (q1 == 0)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases heq : (u1 == u0)
      · have hbeq : Nat.beq u1 u0 = false := heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
        have hw0 : uqWeight ((u0 <<< 8) ||| projQ q0) ≠ 0 := by
          intro hz
          have h1' := h.1.1
          change (if (uqWeight ((u0 <<< 8) ||| projQ q0) == 0) = true then false else true) = true at h1'
          rw [hz] at h1'; exact Bool.noConfusion h1'
        have hw1 : uqWeight ((u1 <<< 8) ||| projQ q1) ≠ 0 := by
          intro hz
          have h1' := h.1.2
          change (if (uqWeight ((u1 <<< 8) ||| projQ q1) == 0) = true then false else true) = true at h1'
          rw [hz] at h1'; exact Bool.noConfusion h1'
        have hle : uqWeight ((u0 <<< 8) ||| projQ q0) + uqWeight ((u1 <<< 8) ||| projQ q1) ≤ pm :=
          Nat.le_of_ble_eq_true h.2
        refine ⟨?_, by simpa using hle⟩
        intro k' hk'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
        rcases hk' with rfl | rfl
        · exact ⟨packed_key_lt u0 (projQ q0) hu0 (projQ_lt hq0), hw0⟩
        · exact ⟨packed_key_lt u1 (projQ q1) hu1 (projQ_lt hq1), hw1⟩
      · have hbeq : Nat.beq u1 u0 = true := heq
        simp only [hbeq, ↓reduceIte] at h ⊢
        have hor : (q0 ||| q1) < 256 := or_lt_256 hq0 hq1
        have hne : ((q0 ||| q1) == 0) = false := by
          cases h' : ((q0 ||| q1) == 0)
          · rfl
          · exfalso
            have h0' : (q0 ||| q1) = 0 := beq_iff_eq.mp h'
            have hq0_0 : q0 = 0 := Nat.eq_of_testBit_eq fun i => by
              have := congrArg (fun n => n.testBit i) h0'
              rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
              simpa using this.1
            rw [hq0_0] at h0; exact Bool.noConfusion h0
        have hc := check1SlotBound_sound hu0 hor h
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc
        exact hc
    · simp only [h1, ↓reduceIte] at h ⊢
      have hc := check1SlotBound_sound hu0 hq0 h
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      exact hc
  · simp only [h0, ↓reduceIte] at h ⊢
    exact check1SlotBound_sound hu1 hq1 h

private theorem check4SlotsBound_sound {pm u0 q0 u1 q1 u2 q2 u3 q3 : Nat}
    (hu0 : u0 < 32) (hq0 : q0 < 256) (hu1 : u1 < 32) (hq1 : q1 < 256)
    (hu2 : u2 < 32) (hq2 : q2 < 256) (hu3 : u3 < 32) (hq3 : q3 < 256)
    (h : check4SlotsBound pm u0 q0 u1 q1 u2 q2 u3 q3 = true) :
    (∀ k' ∈ merge4Slots u0 q0 u1 q1 u2 q2 u3 q3, slActive k') ∧
    (((merge4Slots u0 q0 u1 q1 u2 q2 u3 q3).map uqWeight).sum ≤ pm) := by
  have hm_eq (a b u v : Nat) :
      ifZero a false (ifZero b false (Nat.beq u v)) = (a != 0 && b != 0 && u == v) := by
    unfold ifZero; cases a <;> cases b <;> rfl
  have hnb2 (c1 c2 a b u : Bool) : ifTrue (c1 || c2) false (a && b && u) = (!c1 && !c2 && a && b && u) := by
    unfold ifTrue; cases c1 <;> cases c2 <;> cases a <;> cases b <;> cases u <;> rfl
  have hnb (c a b u : Bool) : ifTrue c false (a && b && u) = (!c && a && b && u) := by
    unfold ifTrue; cases c <;> cases a <;> cases b <;> cases u <;> rfl
  have hnz_w (q w : Nat) : ifZero q true (ifZero w false true) = (q == 0 || w != 0) := by
    unfold ifZero; cases q <;> cases w <;> rfl
  unfold check4SlotsBound at h
  simp only [hm_eq] at h
  simp only [hnb2, hnb, hnz_w] at h
  simp only [ifTrue_eq, ifZero_eq] at h
  unfold merge4Slots
  let q0' := if q1 != 0 && q0 != 0 && u1 == u0 then q0 ||| q1 else q0
  let q1' := if q1 != 0 && q0 != 0 && u1 == u0 then 0 else q1
  have hq0' : q0' < 256 := by dsimp only [q0']; split; exact or_lt_256 hq0 hq1; exact hq0
  have hq1' : q1' < 256 := by dsimp only [q1']; split; omega; exact hq1
  let m20 := (q2 != 0 && q0' != 0 && u2 == u0)
  let m21 := (!m20 && q2 != 0 && q1' != 0 && u2 == u1)
  let q0'' := if m20 then q0' ||| q2 else q0'
  let q1'' := if m21 then q1' ||| q2 else q1'
  let q2'' := if m20 || m21 then 0 else q2
  have hq0'' : q0'' < 256 := by dsimp only [q0'']; split; exact or_lt_256 hq0' hq2; exact hq0'
  have hq1'' : q1'' < 256 := by dsimp only [q1'']; split; exact or_lt_256 hq1' hq2; exact hq1'
  have hq2'' : q2'' < 256 := by dsimp only [q2'']; split; omega; exact hq2
  let m30 := (q3 != 0 && q0'' != 0 && u3 == u0)
  let m31 := (!m30 && q3 != 0 && q1'' != 0 && u3 == u1)
  let m32 := (!m30 && !m31 && q3 != 0 && q2'' != 0 && u3 == u2)
  let q0f := if m30 then q0'' ||| q3 else q0''
  let q1f := if m31 then q1'' ||| q3 else q1''
  let q2f := if m32 then q2'' ||| q3 else q2''
  let q3f := if m30 || m31 || m32 then 0 else q3
  have hq0f : q0f < 256 := by dsimp only [q0f]; split; exact or_lt_256 hq0'' hq3; exact hq0''
  have hq1f : q1f < 256 := by dsimp only [q1f]; split; exact or_lt_256 hq1'' hq3; exact hq1''
  have hq2f : q2f < 256 := by dsimp only [q2f]; split; exact or_lt_256 hq2'' hq3; exact hq2''
  have hq3f : q3f < 256 := by dsimp only [q3f]; split; omega; exact hq3
  have h' : ((q0f == 0 || (if q0f == 0 then 0 else uqWeight ((u0 <<< 8) ||| projQ q0f)) != 0) &&
             (q1f == 0 || (if q1f == 0 then 0 else uqWeight ((u1 <<< 8) ||| projQ q1f)) != 0) &&
             (q2f == 0 || (if q2f == 0 then 0 else uqWeight ((u2 <<< 8) ||| projQ q2f)) != 0) &&
             (q3f == 0 || (if q3f == 0 then 0 else uqWeight ((u3 <<< 8) ||| projQ q3f)) != 0) &&
             Nat.ble ((if q0f == 0 then 0 else uqWeight ((u0 <<< 8) ||| projQ q0f)) +
                      (if q1f == 0 then 0 else uqWeight ((u1 <<< 8) ||| projQ q1f)) +
                      (if q2f == 0 then 0 else uqWeight ((u2 <<< 8) ||| projQ q2f)) +
                      (if q3f == 0 then 0 else uqWeight ((u3 <<< 8) ||| projQ q3f))) pm) = true := h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h'
  obtain ⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, hsum_b⟩ := h'
  have hsum : (if q0f == 0 then 0 else uqWeight ((u0 <<< 8) ||| projQ q0f)) +
              (if q1f == 0 then 0 else uqWeight ((u1 <<< 8) ||| projQ q1f)) +
              (if q2f == 0 then 0 else uqWeight ((u2 <<< 8) ||| projQ q2f)) +
              (if q3f == 0 then 0 else uqWeight ((u3 <<< 8) ||| projQ q3f)) ≤ pm :=
    Nat.le_of_ble_eq_true hsum_b
  have slot_sum (u q : Nat) :
      ((if q == 0 then ([] : List Nat) else [(u <<< 8) ||| projQ q]).map uqWeight).sum =
      if q == 0 then 0 else uqWeight ((u <<< 8) ||| projQ q) := by
    cases (q == 0) <;> simp
  change (∀ k' ∈ (if q0f == 0 then [] else [(u0 <<< 8) ||| projQ q0f]) ++
                 (if q1f == 0 then [] else [(u1 <<< 8) ||| projQ q1f]) ++
                 (if q2f == 0 then [] else [(u2 <<< 8) ||| projQ q2f]) ++
                 (if q3f == 0 then [] else [(u3 <<< 8) ||| projQ q3f]), slActive k') ∧
         ((((if q0f == 0 then [] else [(u0 <<< 8) ||| projQ q0f]) ++
            (if q1f == 0 then [] else [(u1 <<< 8) ||| projQ q1f]) ++
            (if q2f == 0 then [] else [(u2 <<< 8) ||| projQ q2f]) ++
            (if q3f == 0 then [] else [(u3 <<< 8) ||| projQ q3f])).map uqWeight).sum ≤ pm)
  refine ⟨?_, ?_⟩
  · intro k' hk'
    simp only [List.mem_append] at hk'
    rcases hk' with ((h0 | h1) | h2) | h3
    · cases hq : (q0f == 0)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h0 ha0
        subst h0
        rcases ha0 with hbot | hne
        · exact absurd hbot (by decide)
        · exact ⟨packed_key_lt u0 (projQ q0f) hu0 (projQ_lt hq0f), hne⟩
      · simp [hq] at h0
    · cases hq : (q1f == 0)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h1 ha1
        subst h1
        rcases ha1 with hbot | hne
        · exact absurd hbot (by decide)
        · exact ⟨packed_key_lt u1 (projQ q1f) hu1 (projQ_lt hq1f), hne⟩
      · simp [hq] at h1
    · cases hq : (q2f == 0)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h2 ha2
        subst h2
        rcases ha2 with hbot | hne
        · exact absurd hbot (by decide)
        · exact ⟨packed_key_lt u2 (projQ q2f) hu2 (projQ_lt hq2f), hne⟩
      · simp [hq] at h2
    · cases hq : (q3f == 0)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at h3 ha3
        subst h3
        rcases ha3 with hbot | hne
        · exact absurd hbot (by decide)
        · exact ⟨packed_key_lt u3 (projQ q3f) hu3 (projQ_lt hq3f), hne⟩
      · simp [hq] at h3
  · simp only [List.map_append, List.sum_append, slot_sum]
    exact hsum

private theorem second_half_sound (m : Nat) (hm : m < slMidN) (a2 b3 : Nat) (ha2 : a2 < 2) (hb3 : b3 < 4) :
    (∀ k' ∈ step2FromMid (midKey m) a2 b3, slActive k') ∧
    (((step2FromMid (midKey m) a2 b3).map uqWeight).sum ≤ midWeight m) := by
  have h := second_half_all_ok m hm
  unfold checkSecondHalf at h
  simp only [ifTrue_eq, ifZero_eq, ble_false_of_lt hm, Bool.false_eq_true, ↓reduceIte] at h
  unfold step2FromMid midKey midWeight
  dsimp only at h ⊢
  let mv := getMidInfo m &&& 67108863
  let pm := getMidInfo m >>> 26
  let ka := mv &&& 8191
  let kb := mv >>> 13
  let u2a := ka >>> 8
  let q2a := ka &&& 255
  let vp2a := if q2a == 0 then 0 else getVert q2a
  have ha2_cases : a2 = 0 ∨ a2 = 1 := by omega
  have hb3_cases : b3 = 0 ∨ b3 = 1 ∨ b3 = 2 ∨ b3 = 3 := by omega
  cases hkb : (kb == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hpair : checkPairA2 pm u2a q2a vp2a (kb >>> 8) (kb &&& 255)
        (if (kb &&& 255) == 0 then 0 else getVert (kb &&& 255)) 0 = true ∧
        checkPairA2 pm u2a q2a vp2a (kb >>> 8) (kb &&& 255)
        (if (kb &&& 255) == 0 then 0 else getVert (kb &&& 255)) 1 = true := by
      have h' : (if (kb == 0) = true then checkSingA2 pm u2a q2a vp2a 0 && checkSingA2 pm u2a q2a vp2a 1
          else checkPairA2 pm u2a q2a vp2a (kb >>> 8) (kb &&& 255)
            (if (kb &&& 255) == 0 then 0 else getVert (kb &&& 255)) 0 &&
            checkPairA2 pm u2a q2a vp2a (kb >>> 8) (kb &&& 255)
            (if (kb &&& 255) == 0 then 0 else getVert (kb &&& 255)) 1) = true := h
      rw [hkb] at h'
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h'
      exact h'
    let u2b := kb >>> 8
    let q2b := kb &&& 255
    let vp2b := if q2b == 0 then 0 else getVert q2b
    have ha : checkPairA2 pm u2a q2a vp2a u2b q2b vp2b a2 = true := by
      rcases ha2_cases with rfl | rfl; exact hpair.1; exact hpair.2
    unfold checkPairA2 at ha
    have hor_ite (p q : Bool) (x : Nat) :
        (if p = true then 0 else if q = true then 0 else x) = (if (p || q) = true then 0 else x) := by
      cases p <;> cases q <;> rfl
    simp only [ifZero_eq, ifOdd_eq, hor_ite, Bool.and_eq_true] at ha
    have hb : checkPairB3 pm
        (if q2a == 0 then 0 else nu0 a2 u2a)
        (if (if q2a == 0 then 0 else if (u2a &&& 1) == 1 then vp2a &&& 255 else (vp2a >>> 8) &&& 255) == 0 then 0 else
          (getLsh (if q2a == 0 then 0 else if (u2a &&& 1) == 1 then vp2a &&& 255 else (vp2a >>> 8) &&& 255) >>>
            (((if q2a == 0 then 0 else nu0 a2 u2a) &&& 3) <<< 3)) &&& 255)
        (if q2a == 0 || (u2a &&& 1) == 1 then 0 else nu1 a2 u2a)
        (if (if q2a == 0 || (u2a &&& 1) == 1 then 0 else (vp2a >>> 16) &&& 255) == 0 then 0 else
          (getLsh (if q2a == 0 || (u2a &&& 1) == 1 then 0 else (vp2a >>> 16) &&& 255) >>>
            (((if q2a == 0 || (u2a &&& 1) == 1 then 0 else nu1 a2 u2a) &&& 3) <<< 3)) &&& 255)
        (if q2b == 0 then 0 else nu0 a2 u2b)
        (if (if q2b == 0 then 0 else if (u2b &&& 1) == 1 then vp2b &&& 255 else (vp2b >>> 8) &&& 255) == 0 then 0 else
          (getLsh (if q2b == 0 then 0 else if (u2b &&& 1) == 1 then vp2b &&& 255 else (vp2b >>> 8) &&& 255) >>>
            (((if q2b == 0 then 0 else nu0 a2 u2b) &&& 3) <<< 3)) &&& 255)
        (if q2b == 0 || (u2b &&& 1) == 1 then 0 else nu1 a2 u2b)
        (if (if q2b == 0 || (u2b &&& 1) == 1 then 0 else (vp2b >>> 16) &&& 255) == 0 then 0 else
          (getLsh (if q2b == 0 || (u2b &&& 1) == 1 then 0 else (vp2b >>> 16) &&& 255) >>>
            (((if q2b == 0 || (u2b &&& 1) == 1 then 0 else nu1 a2 u2b) &&& 3) <<< 3)) &&& 255)
        b3 = true := by
      rcases hb3_cases with rfl | rfl | rfl | rfl
      · exact ha.1.1.1
      · exact ha.1.1.2
      · exact ha.1.2
      · exact ha.2
    unfold checkPairB3 at hb
    simp only [ifZero_eq] at hb
    exact check4SlotsBound_sound
      (ite_zero_lt (by decide) (nls_lt_32 _ _))
      (ite_zero_lt (by decide) (and_255_lt _))
      (ite_zero_lt (by decide) (nls_lt_32 _ _))
      (ite_zero_lt (by decide) (and_255_lt _))
      (ite_zero_lt (by decide) (nls_lt_32 _ _))
      (ite_zero_lt (by decide) (and_255_lt _))
      (ite_zero_lt (by decide) (nls_lt_32 _ _))
      (ite_zero_lt (by decide) (and_255_lt _)) hb
  · simp only [↓reduceIte]
    have hsing : checkSingA2 pm u2a q2a vp2a 0 = true ∧ checkSingA2 pm u2a q2a vp2a 1 = true := by
      have h' : (if (kb == 0) = true then checkSingA2 pm u2a q2a vp2a 0 && checkSingA2 pm u2a q2a vp2a 1
          else checkPairA2 pm u2a q2a vp2a (kb >>> 8) (kb &&& 255)
            (if (kb &&& 255) == 0 then 0 else getVert (kb &&& 255)) 0 &&
            checkPairA2 pm u2a q2a vp2a (kb >>> 8) (kb &&& 255)
            (if (kb &&& 255) == 0 then 0 else getVert (kb &&& 255)) 1) = true := h
      rw [hkb] at h'
      simp only [↓reduceIte, Bool.and_eq_true] at h'
      exact h'
    have ha : checkSingA2 pm u2a q2a vp2a a2 = true := by
      rcases ha2_cases with rfl | rfl; exact hsing.1; exact hsing.2
    unfold checkSingA2 at ha
    simp only [ifZero_eq, ifOdd_eq] at ha
    cases hqa0 : (q2a == 0)
    · have hvp2a : vp2a = getVert q2a := by dsimp only [vp2a]; rw [hqa0]; rfl
      simp only [hqa0, Bool.false_eq_true, ↓reduceIte] at ha ⊢
      rw [hvp2a] at ha
      cases hu1 : ((u2a &&& 1) == 1)
      · simp only [hu1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ha ⊢
        have hb : check2SlotsBound pm
            (if (if ((getVert q2a >>> 8) &&& 255) == 0 then 0 else (getLsh ((getVert q2a >>> 8) &&& 255) >>> ((nu0 a2 u2a &&& 3) <<< 3)) &&& 255) == 0 then 0 else nls b3 (nu0 a2 u2a))
            (if ((getVert q2a >>> 8) &&& 255) == 0 then 0 else (getLsh ((getVert q2a >>> 8) &&& 255) >>> ((nu0 a2 u2a &&& 3) <<< 3)) &&& 255)
            (if (if ((getVert q2a >>> 16) &&& 255) == 0 then 0 else (getLsh ((getVert q2a >>> 16) &&& 255) >>> ((nu1 a2 u2a &&& 3) <<< 3)) &&& 255) == 0 then 0 else nls b3 (nu1 a2 u2a))
            (if ((getVert q2a >>> 16) &&& 255) == 0 then 0 else (getLsh ((getVert q2a >>> 16) &&& 255) >>> ((nu1 a2 u2a &&& 3) <<< 3)) &&& 255) = true := by
          rcases hb3_cases with rfl | rfl | rfl | rfl
          · exact ha.1.1.1
          · exact ha.1.1.2
          · exact ha.1.2
          · exact ha.2
        exact check2SlotsBound_sound
          (ite_zero_lt (by decide) (nls_lt_32 _ _))
          (ite_zero_lt (by decide) (and_255_lt _))
          (ite_zero_lt (by decide) (nls_lt_32 _ _))
          (ite_zero_lt (by decide) (and_255_lt _)) hb
      · simp only [hu1, ↓reduceIte] at ha ⊢
        let lq30 := if (getVert q2a &&& 255) == 0 then 0 else (getLsh (getVert q2a &&& 255) >>> ((nu0 a2 u2a &&& 3) <<< 3)) &&& 255
        cases hlq : (lq30 == 0)
        · have ha' : check1SlotBound pm (nls 0 (nu0 a2 u2a)) lq30 = true ∧
                     check1SlotBound pm (nls 1 (nu0 a2 u2a)) lq30 = true ∧
                     check1SlotBound pm (nls 2 (nu0 a2 u2a)) lq30 = true ∧
                     check1SlotBound pm (nls 3 (nu0 a2 u2a)) lq30 = true := by
            have h0 : (if (lq30 == 0) = true then true else
                check1SlotBound pm (nls 0 (nu0 a2 u2a)) lq30 &&
                check1SlotBound pm (nls 1 (nu0 a2 u2a)) lq30 &&
                check1SlotBound pm (nls 2 (nu0 a2 u2a)) lq30 &&
                check1SlotBound pm (nls 3 (nu0 a2 u2a)) lq30) = true := ha
            rw [hlq] at h0
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h0
            exact ⟨h0.1.1.1, h0.1.1.2, h0.1.2, h0.2⟩
          have hb : check1SlotBound pm (nls b3 (nu0 a2 u2a)) lq30 = true := by
            rcases hb3_cases with rfl | rfl | rfl | rfl
            · exact ha'.1
            · exact ha'.2.1
            · exact ha'.2.2.1
            · exact ha'.2.2.2
          have hlq_lt : lq30 < 256 := ite_zero_lt (by decide) (and_255_lt _)
          have hc := check1SlotBound_sound (nls_lt_32 _ _) hlq_lt hb
          simp only [hlq, Bool.false_eq_true, ↓reduceIte] at hc
          have hgoal : (if (lq30 == 0) = true then ([] : List Nat) else [(nls b3 (nu0 a2 u2a) <<< 8) ||| projQ lq30]) =
              [(nls b3 (nu0 a2 u2a) <<< 8) ||| projQ lq30] := by rw [hlq]; rfl
          simpa [lq30, hgoal] using hc
        · simp
    · simp

private theorem first_half_sound (k : Nat) (hk : slActive k) (a0 b1 : Nat) (ha0 : a0 < 2) (hb1 : b1 < 4) :
    slWMin ≤ uqWeight k ∧
    ∃ m < slMidN, midKey m = step2Pair k a0 b1 ∧ 1000 * midWeight m ≤ 1728 * uqWeight k := by
  have hsync := allRangeAux_sound 13 0 checkUqSync Rule30Certificates.SlantedFluxSubFifthF2.uq_sync_ok k (Nat.zero_le _) hk.1
  unfold checkUqSync at hsync
  simp only [ifZero_eq] at hsync
  have hwne : (Nat.land (getUqInfo k) 65535 == 0) = false := by
    cases h : (Nat.land (getUqInfo k) 65535 == 0); rfl; exact absurd (beq_iff_eq.mp h) hk.2
  simp only [hwne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsync
  have hid_lt : (getUqInfo k >>> 16) < slN := by
    have hle : (getUqInfo k >>> 16) + 1 ≤ slN := Nat.le_of_ble_eq_true hsync.1.1
    omega
  have hst_k : (getState (getUqInfo k >>> 16) &&& 8191) = k := Nat.eq_of_beq_eq_true hsync.1.2
  have hst_w : ((getState (getUqInfo k >>> 16) >>> 13) &&& 65535) = (getUqInfo k &&& 65535) :=
    Nat.eq_of_beq_eq_true hsync.2
  have hfh := first_half_all_ok (getUqInfo k >>> 16) hid_lt
  unfold checkFirstHalfState at hfh
  simp only [ifTrue_eq, ble_false_of_lt hid_lt, Bool.false_eq_true, ↓reduceIte] at hfh
  change (if Nat.ble slWMin ((getState (getUqInfo k >>> 16) >>> 13) &&& 65535) = true then
      checkFirstHalfA0 (1728 * ((getState (getUqInfo k >>> 16) >>> 13) &&& 65535))
        (getState (getUqInfo k >>> 16) >>> 29) 0 ((getState (getUqInfo k >>> 16) &&& 8191) >>> 8)
        (getVert ((getState (getUqInfo k >>> 16) &&& 8191) &&& 255)) &&
      checkFirstHalfA0 (1728 * ((getState (getUqInfo k >>> 16) >>> 13) &&& 65535))
        (getState (getUqInfo k >>> 16) >>> 29) 1 ((getState (getUqInfo k >>> 16) &&& 8191) >>> 8)
        (getVert ((getState (getUqInfo k >>> 16) &&& 8191) &&& 255))
    else false) = true at hfh
  rw [hst_k, hst_w] at hfh
  cases hwb : Nat.ble slWMin (getUqInfo k &&& 65535) with
  | false =>
    rw [hwb] at hfh
    simp only [Bool.false_eq_true, ↓reduceIte] at hfh
  | true =>
    rw [hwb] at hfh
    simp only [↓reduceIte, Bool.and_eq_true] at hfh
    have hwge : slWMin ≤ uqWeight k := Nat.le_of_ble_eq_true hwb
    refine ⟨hwge, ?_⟩
    have ha0_cases : a0 = 0 ∨ a0 = 1 := by omega
    have hb1_cases : b1 = 0 ∨ b1 = 1 ∨ b1 = 2 ∨ b1 = 3 := by omega
    have ha : checkFirstHalfA0 (1728 * (getUqInfo k &&& 65535)) (getState (getUqInfo k >>> 16) >>> 29) a0 (k >>> 8) (getVert (k &&& 255)) = true := by
      rcases ha0_cases with rfl | rfl; exact hfh.1; exact hfh.2
    unfold checkFirstHalfA0 at ha
    simp only [ifOdd_eq, ifZero_eq] at ha
    unfold step2Pair
    cases hu1 : ((k >>> 8 &&& 1) == 1)
    · simp only [hu1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at ha ⊢
      let u := k >>> 8
      let vp0 := getVert (k &&& 255)
      let u1a := nu0 a0 u
      let q1a := (vp0 >>> 8) &&& 255
      let u1b := nu1 a0 u
      let q1b := (vp0 >>> 16) &&& 255
      let lq1a := if q1a == 0 then 0 else (getLsh q1a >>> ((u1a &&& 3) <<< 3)) &&& 255
      let lq1b := if q1b == 0 then 0 else (getLsh q1b >>> ((u1b &&& 3) <<< 3)) &&& 255
      let mids := getState (getUqInfo k >>> 16) >>> 29
      have hb : checkMidPair (1728 * (getUqInfo k &&& 65535)) mids ((a0 <<< 2) + b1) u1a lq1a u1b lq1b b1 = true := by
        rcases hb1_cases with rfl | rfl | rfl | rfl
        · rw [Nat.add_zero]; exact ha.1.1.1
        · exact ha.1.1.2
        · exact ha.1.2
        · exact ha.2
      unfold checkMidPair at hb
      have hcanon (ka kb : Nat) :
          ifZero ka kb (ifZero kb ka (ifTrue (Nat.ble (Nat.add kb 1) ka) (Nat.lor kb (Nat.shiftLeft ka 13)) (Nat.lor ka (Nat.shiftLeft kb 13)))) = canonPair ka kb := by
        unfold canonPair ifZero ifTrue
        cases ka with
        | zero => rfl
        | succ ka' =>
          cases kb with
          | zero => simp [Nat.or_zero, Nat.zero_shiftLeft]
          | succ kb' =>
            have hka : (ka' + 1 == 0) = false := rfl
            have hkb : (kb' + 1 != 0) = true := rfl
            simp only [hka, hkb, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
            cases hlt : Nat.ble (Nat.add (kb' + 1) 1) (ka' + 1) with
            | true =>
              have hle : kb' + 1 + 1 ≤ ka' + 1 := Nat.le_of_ble_eq_true hlt
              have : kb' + 1 < ka' + 1 := by omega
              simp [this]
            | false =>
              have : ¬(kb' + 1 < ka' + 1) := by
                intro hlt'
                have : Nat.ble (kb' + 1 + 1) (ka' + 1) = true := Nat.ble_eq.mpr (by omega)
                change Nat.ble (kb' + 1 + 1) (ka' + 1) = false at hlt
                rw [this] at hlt; exact Bool.noConfusion hlt
              simp [this]
      have hm12 (a b u v : Nat) :
          ifZero a false (ifZero b false (Nat.beq u v)) = (a != 0 && b != 0 && u == v) := by
        unfold ifZero; cases a <;> cases b <;> rfl
      simp only [hm12, hcanon] at hb
      simp only [ifTrue_eq, ifZero_eq, Bool.and_eq_true] at hb
      have hmlt : ((mids >>> (((a0 <<< 2) + b1) * 11)) &&& 2047) < slMidN := by
        have hle : ((mids >>> (((a0 <<< 2) + b1) * 11)) &&& 2047) + 1 ≤ slMidN := Nat.le_of_ble_eq_true hb.1.1
        omega
      exact ⟨(mids >>> (((a0 <<< 2) + b1) * 11)) &&& 2047, hmlt, Nat.eq_of_beq_eq_true hb.1.2, Nat.le_of_ble_eq_true hb.2⟩
    · simp only [hu1, ↓reduceIte, Bool.and_eq_true] at ha ⊢
      let u := k >>> 8
      let vp0 := getVert (k &&& 255)
      let u1a := nu0 a0 u
      let q1a := vp0 &&& 255
      let lq1a := if q1a == 0 then 0 else (getLsh q1a >>> ((u1a &&& 3) <<< 3)) &&& 255
      let mids := getState (getUqInfo k >>> 16) >>> 29
      have hb : checkMidSingle (1728 * (getUqInfo k &&& 65535)) mids ((a0 <<< 2) + b1) u1a lq1a b1 = true := by
        rcases hb1_cases with rfl | rfl | rfl | rfl
        · rw [Nat.add_zero]; exact ha.1.1.1
        · exact ha.1.1.2
        · exact ha.1.2
        · exact ha.2
      unfold checkMidSingle at hb
      simp only [ifZero_eq, Bool.and_eq_true] at hb
      have hmlt : ((mids >>> (((a0 <<< 2) + b1) * 11)) &&& 2047) < slMidN := by
        have hle : ((mids >>> (((a0 <<< 2) + b1) * 11)) &&& 2047) + 1 ≤ slMidN := Nat.le_of_ble_eq_true hb.1.1
        omega
      exact ⟨(mids >>> (((a0 <<< 2) + b1) * 11)) &&& 2047, hmlt, Nat.eq_of_beq_eq_true hb.1.2, Nat.le_of_ble_eq_true hb.2⟩

private theorem slStep_closed_and_bp (k choice : Nat) (hk : slActive k) :
    1000 ≤ uqWeight k ∧
    (∀ k' ∈ slStep k choice, slActive k') ∧
    1000 * ((slStep k choice).map uqWeight).sum ≤ 1728 * uqWeight k := by
  have ha0 : (choice &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hb1 : ((choice >>> 1) &&& 3) < 4 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have ha2 : ((choice >>> 3) &&& 1) < 2 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hb3 : ((choice >>> 4) &&& 3) < 4 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  obtain ⟨hwmin, m, hm, hmk, hmw⟩ := first_half_sound k hk (choice &&& 1) ((choice >>> 1) &&& 3) ha0 hb1
  obtain ⟨hcl, hsum⟩ := second_half_sound m hm ((choice >>> 3) &&& 1) ((choice >>> 4) &&& 3) ha2 hb3
  unfold slStep slNext4
  rw [← hmk]
  exact ⟨hwmin, hcl, Nat.le_trans (Nat.mul_le_mul_left 1000 hsum) hmw⟩

private theorem sl_bp_traces_bound (u0 : Nat) (hu0 : u0 < 32) (m : Nat) (L : Nat → Nat) :
    1000 * 1000 ^ m * (bpTraces slStep L m ((u0 <<< 8) ||| 255)).length ≤ 5136 * 1728 ^ m := by
  have hinit := allRangeAux_sound 5 0 _ init_weights_ok u0 (Nat.zero_le _) hu0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hinit
  have hact : slActive ((u0 <<< 8) ||| 255) :=
    ⟨packed_key_lt u0 255 hu0 (by decide), by unfold slWMin at hinit; omega⟩
  have hbp := bellman_perron_kstep_bound slActive slStep uqWeight 1000 1728 1000
    (fun s c hs => (slStep_closed_and_bp s c hs).2.1)
    (fun s hs => (slStep_closed_and_bp s 0 hs).1)
    (fun s c hs => (slStep_closed_and_bp s c hs).2.2)
    m L ((u0 <<< 8) ||| 255) hact
  calc 1000 * 1000 ^ m * (bpTraces slStep L m ((u0 <<< 8) ||| 255)).length
      ≤ 1728 ^ m * uqWeight ((u0 <<< 8) ||| 255) := hbp
    _ ≤ 1728 ^ m * slMaxInit := Nat.mul_le_mul_left _ hinit.2
    _ = 5136 * 1728 ^ m := by unfold slMaxInit; ac_rfl

/-! ### 6. Conditional slanted-ray word counts -/

/-- For every column `c0`, initial 5-cell window `u0 < 32`, western-boundary choice stream `L`,
    horizon `m`, and duplicate-free list `W` of length-`(4 * m + 4)` slanted-ray words
    `t ↦ evol x t (c0 - t / 2)` realized by bi-infinite Rule 30 configurations matching `(u0, L)`,
    `1000 * 1000 ^ m * W.length ≤ 5136 * 1728 ^ m`. -/
theorem slantedRayCount_le_1728_1000 (c0 : Int) (u0 : Nat) (hu0 : u0 < 32) (L : Nat → Nat)
    (m : Nat) (W : List (List Bool)) (hnd : W.Nodup)
    (hreal : ∀ w ∈ W, ∃ x : Int → Bool,
      westWindow5 x 0 (c0 + 2) = u0 ∧
      (∀ j ≤ m, slantedBlockInput x c0 j = L j) ∧
      slantedRayWord x c0 (4 * m + 4) = w) :
    1000 * 1000 ^ m * W.length ≤ 5136 * 1728 ^ m := by
  have hsub : W ⊆ (bpTraces slStep L m ((u0 <<< 8) ||| 255)).map (decodeTrace L) := by
    intro w hw
    obtain ⟨x, hx0, hxL, rfl⟩ := hreal w hw
    have ec0 : c0 + 2 - 2 * ↑(0 : Nat) = c0 + 2 := by omega
    have hcov0 : stateCovers ((u0 <<< 8) ||| 255) (westWindow5 x (4 * 0) (c0 + 2 - 2 * ↑(0 : Nat)))
        (eastWindow3 x (4 * 0) (c0 + 2 - 2 * ↑(0 : Nat))) := by
      rw [Nat.mul_zero, ec0]
      refine ⟨by rw [key_unpack_u u0 255 (by decide), hx0], ?_⟩
      rw [key_unpack_q u0 255 (by decide)]
      have hlt : eastWindow3 x 0 (c0 + 2) < 8 := pack3_lt _ _ _
      have : eastWindow3 x 0 (c0 + 2) = 0 ∨ eastWindow3 x 0 (c0 + 2) = 1 ∨
             eastWindow3 x 0 (c0 + 2) = 2 ∨ eastWindow3 x 0 (c0 + 2) = 3 ∨
             eastWindow3 x 0 (c0 + 2) = 4 ∨ eastWindow3 x 0 (c0 + 2) = 5 ∨
             eastWindow3 x 0 (c0 + 2) = 6 ∨ eastWindow3 x 0 (c0 + 2) = 7 := by omega
      rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
    have hL0 : ∀ j ≤ m, slantedBlockInput x c0 (0 + j) = L j := by
      intro j hj; simpa using hxL j hj
    obtain ⟨tr, htr, hdec⟩ := trace_exists_and_decodes x c0 m 0 ((u0 <<< 8) ||| 255) L hL0 hcov0
    refine List.mem_map.mpr ⟨tr, htr, ?_⟩
    simpa [slantedRayWord] using hdec
  have hlen : W.length ≤ (bpTraces slStep L m ((u0 <<< 8) ||| 255)).length := by
    simpa [List.length_map] using hnd.length_le_of_subset hsub
  exact Nat.le_trans (Nat.mul_le_mul_left _ hlen) (sl_bp_traces_bound u0 hu0 m L)

/-- Sub-fifth-bit-per-tick slanted-ray growth bound: `1728 ^ 5 < 16 * 1000 ^ 5`, and for every
    `k ≥ 1`, every duplicate-free list `W` of length-`(20 * k + 4)` slanted-ray words realized by
    bi-infinite Rule 30 configurations matching `(u0, L)` satisfies `W.length < 6 * 2 ^ (4 * k)`. -/
theorem slantedRay_sub_fifth (c0 : Int) (u0 : Nat) (hu0 : u0 < 32) (L : Nat → Nat)
    {k : Nat} (hk : 1 ≤ k) (W : List (List Bool)) (hnd : W.Nodup)
    (hreal : ∀ w ∈ W, ∃ x : Int → Bool,
      westWindow5 x 0 (c0 + 2) = u0 ∧
      (∀ j ≤ 5 * k, slantedBlockInput x c0 j = L j) ∧
      slantedRayWord x c0 (20 * k + 4) = w) :
    1728 ^ 5 < 16 * 1000 ^ 5 ∧ W.length < 6 * 2 ^ (4 * k) := by
  have hrate : 1728 ^ 5 < 16 * 1000 ^ 5 := by decide
  refine ⟨hrate, ?_⟩
  have hreal' : ∀ w ∈ W, ∃ x : Int → Bool,
      westWindow5 x 0 (c0 + 2) = u0 ∧
      (∀ j ≤ 5 * k, slantedBlockInput x c0 j = L j) ∧
      slantedRayWord x c0 (4 * (5 * k) + 4) = w := by
    intro w hw; simpa [show 4 * (5 * k) + 4 = 20 * k + 4 by omega] using hreal w hw
  have hcnt := slantedRayCount_le_1728_1000 c0 u0 hu0 L (5 * k) W hnd hreal'
  have hpow : (1728 ^ 5) ^ k < (16 * 1000 ^ 5) ^ k :=
    Nat.pow_lt_pow_left hrate (by omega)
  have h1 : 1728 ^ (5 * k) < 2 ^ (4 * k) * 1000 ^ (5 * k) := by
    rw [Nat.pow_mul, Nat.pow_mul, Nat.pow_mul, show (2 : Nat) ^ 4 = 16 by rfl, ← Nat.mul_pow]
    exact hpow
  have h2 : 1000 * 1000 ^ (5 * k) * W.length < 1000 * 1000 ^ (5 * k) * (6 * 2 ^ (4 * k)) := by
    have hmul : 5136 * 1728 ^ (5 * k) < 6000 * (2 ^ (4 * k) * 1000 ^ (5 * k)) := by
      calc 5136 * 1728 ^ (5 * k)
          ≤ 6000 * 1728 ^ (5 * k) := Nat.mul_le_mul_right _ (by decide)
        _ < 6000 * (2 ^ (4 * k) * 1000 ^ (5 * k)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
    have hr : 6000 * (2 ^ (4 * k) * 1000 ^ (5 * k)) = 1000 * 1000 ^ (5 * k) * (6 * 2 ^ (4 * k)) := by
      rw [show (6000 : Nat) = 1000 * 6 by rfl]; ac_rfl
    exact Nat.lt_of_le_of_lt hcnt (hr ▸ hmul)
  exact Nat.lt_of_mul_lt_mul_left h2

end Ruliology.CellularAutomata.Rule30SlantedFluxSubFifth
