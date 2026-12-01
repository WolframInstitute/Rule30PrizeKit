module

public import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-!
# Closed Image Automaton and Multi-Step Stripe Synchronization of Integer-Form Rule 30

For the finite zero-boundary left-half operator `Rule30ZeroBoundary.IntegerForm.F : Nat → Nat`
(beside `Rule30ZeroCoastBridge`'s trace-injectivity and two-parent fiber bounds):

1. **Quarter-Band Garden-of-Eden (`not_in_image_quarter_band`):** For every `n ≥ 2` and every
   `Z ∈ [2^n, 2^n + 2^(n-2))`, `F Y ≠ Z` for all `Y : Nat`.
2. **Exact 6-State Minimal Image DFA (`dfa6Accepts_iff_in_image`, `dfa6_minimal`):** A 6-state
   LSB-first DFA `dfa6Step` recognizes `{F Y : Y ∈ Nat}` across all `Z : Nat`, with every pair of
   distinct states separated by one of the valid MSB suffixes `[true]`, `[true, true]`, or
   `[true, true, true]`.
3. **Exact Dyadic-Band Image Counts & Approach to `1/4` (`countP_dfa6Accepts_band_eq_imBand`,
   `n1Band_rec`, `imBand_identity`, `n1Band_exp_decay`):** In each dyadic band `[2^n, 2^(n+1))`,
   the exact reachable-image count `imBand n` satisfies `n1Band n + 2 * n2Band n = 2^(n-1)` and
   `2 * imBand n = 2^(n-1) + n1Band n`, where `n1Band (n + 3) = n1Band (n + 2) + 2 * n1Band n` and
   `n1Band n * 10^n ≤ 270 * 17^(n - 2)` (`O((17/20)^n)` decay to density `1/4`).
4. **Universal `(01)^(2t)` Stripe Synchronization, Omni-Trace Realizability, and `2^(n - 2t)` Band
   Injection (`stripe_sync_all_t`, `stepT_trajStateAt`, `omni_trace_of_stripe`,
   `iter_F_shift_in_band_and_inj`):** For every horizon `t`, `(01)^(2t)` drives all `4^t` states of
   the `t`-step preimage transducer `stepT` to `(true, false)^t`; hence any target `Z = iter F t Y0`
   containing `(01)^(2t)` realizes **every** length-`t` column-1 trace word `trBits`, while
   `K ↦ iter F t (2^t * K)` injects `[2^(n-2t), 2^(n-2t+1))` into `Im(iter F t) ∩ [2^n, 2^(n+1))`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30IntegerFormImage

open Ruliology.CellularAutomata.Rule30ZeroBoundary.IntegerForm

private theorem local_F_zero : F 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => rw [testBit_F_zero]; rfl
  | succ j => simp [testBit_F_succ]

private theorem local_testBit_F_eq_false_of_ge {Y b : Nat}
    (hY : ∀ i, b ≤ i → Y.testBit i = false) {i : Nat} (hi : b + 1 ≤ i) :
    (F Y).testBit i = false := by
  cases i with
  | zero => omega
  | succ j =>
    rw [testBit_F_succ, hY (j + 2) (by omega), hY (j + 1) (by omega), hY j (by omega)]
    rfl

private theorem local_testBit_iter_F_eq_false_of_ge {Y b : Nat}
    (hY : ∀ i, b ≤ i → Y.testBit i = false) :
    ∀ (t : Nat) {i : Nat}, b + t ≤ i → (iter F t Y).testBit i = false
  | 0, _, hi => hY _ (by omega)
  | t + 1, _, hi =>
    local_testBit_F_eq_false_of_ge
      (fun j hj => local_testBit_iter_F_eq_false_of_ge hY t hj) (by omega)

private theorem local_testBit_F_succ_of_top {Y m : Nat}
    (hm : Y.testBit m = true) (hgt : ∀ i, m < i → Y.testBit i = false) :
    (F Y).testBit (m + 1) = true := by
  rw [testBit_F_succ, hgt (m + 2) (by omega), hgt (m + 1) (by omega), hm]
  rfl

private theorem local_testBit_iter_F_add_of_top {Y m : Nat}
    (hm : Y.testBit m = true) (hgt : ∀ i, m < i → Y.testBit i = false) :
    ∀ (t : Nat), (iter F t Y).testBit (m + t) = true
  | 0 => by simpa [iter] using hm
  | t + 1 => by
    rw [show m + (t + 1) = (m + t) + 1 by omega]
    exact local_testBit_F_succ_of_top
      (local_testBit_iter_F_add_of_top hm hgt t)
      (fun i hi =>
        local_testBit_iter_F_eq_false_of_ge (b := m + 1)
          (fun j hj => hgt j (by omega)) t (by omega))

/-! ### 1. Global Parity-Injectivity of `F` and Multi-Step Trace-Injectivity of `iter F t` -/

theorem F_inj_of_testBit_zero_eq {Y1 Y2 : Nat}
    (hF : F Y1 = F Y2) (h0 : Y1.testBit 0 = Y2.testBit 0) : Y1 = Y2 := by
  have hbit : ∀ n, Y1.testBit n = Y2.testBit n ∧ Y1.testBit (n + 1) = Y2.testBit (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨h0, ?_⟩
      have e0 := congrArg (fun z => z.testBit 0) hF
      rw [testBit_F_zero, testBit_F_zero, h0] at e0
      revert e0
      cases Y1.testBit 1 <;> cases Y2.testBit 1 <;> cases Y2.testBit 0 <;> decide
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have ek := congrArg (fun z => z.testBit (k + 1)) hF
      rw [testBit_F_succ, testBit_F_succ, ih.1, ih.2] at ek
      revert ek
      cases Y1.testBit (k + 2) <;> cases Y2.testBit (k + 2) <;>
        cases (Y2.testBit (k + 1) || Y2.testBit k) <;> decide
  exact Nat.eq_of_testBit_eq fun i => (hbit i).1

theorem F_fiber_at_most_two {Y1 Y2 Y3 : Nat}
    (h12 : F Y1 = F Y2) (h23 : F Y2 = F Y3) :
    Y1 = Y2 ∨ Y1 = Y3 ∨ Y2 = Y3 := by
  cases b1 : Y1.testBit 0 <;> cases b2 : Y2.testBit 0 <;> cases b3 : Y3.testBit 0
  · exact Or.inl (F_inj_of_testBit_zero_eq h12 (b1.trans b2.symm))
  · exact Or.inl (F_inj_of_testBit_zero_eq h12 (b1.trans b2.symm))
  · exact Or.inr (Or.inl (F_inj_of_testBit_zero_eq (h12.trans h23) (b1.trans b3.symm)))
  · exact Or.inr (Or.inr (F_inj_of_testBit_zero_eq h23 (b2.trans b3.symm)))
  · exact Or.inr (Or.inr (F_inj_of_testBit_zero_eq h23 (b2.trans b3.symm)))
  · exact Or.inr (Or.inl (F_inj_of_testBit_zero_eq (h12.trans h23) (b1.trans b3.symm)))
  · exact Or.inl (F_inj_of_testBit_zero_eq h12 (b1.trans b2.symm))
  · exact Or.inl (F_inj_of_testBit_zero_eq h12 (b1.trans b2.symm))

theorem iter_F_inj_of_trace_eq : ∀ (t Y1 Y2 : Nat),
    iter F t Y1 = iter F t Y2 →
    (∀ r, r < t → (iter F r Y1).testBit 0 = (iter F r Y2).testBit 0) →
    Y1 = Y2
  | 0, _, _, heq, _ => heq
  | t + 1, Y1, Y2, heq, htr => by
    have ht : iter F t Y1 = iter F t Y2 :=
      F_inj_of_testBit_zero_eq heq (htr t (by omega))
    exact iter_F_inj_of_trace_eq t Y1 Y2 ht (fun r hr => htr r (by omega))

/-! ### 2. Continuous Quarter-Band Garden-of-Eden Theorem `[2^n, 2^n + 2^(n-2))` -/

private theorem testBit_of_div_pow (x i : Nat) : x.testBit i = ((x / 2 ^ i) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

private theorem testBit_zero_eq (x : Nat) : x.testBit 0 = (x % 2 == 1) := by
  simpa using testBit_of_div_pow x 0

private theorem testBit_succ_div2 (x i : Nat) : x.testBit (i + 1) = (x / 2).testBit i := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_succ_inside]

theorem not_in_image_quarter_band {n Z : Nat} (hn : 2 ≤ n)
    (hlo : 2 ^ n ≤ Z) (hhi : Z < 2 ^ n + 2 ^ (n - 2)) (Y : Nat) :
    F Y ≠ Z := by
  intro hFZ
  have hp_nm1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    calc 2 ^ (n - 1) = 2 ^ ((n - 2) + 1) := by congr 1; omega
    _ = 2 * 2 ^ (n - 2) := by rw [Nat.pow_succ']
  have hp_n : 2 ^ n = 4 * 2 ^ (n - 2) := by
    calc 2 ^ n = 2 ^ ((n - 2) + 2) := by congr 1; omega
    _ = 2 ^ (n - 2) * 4 := by rw [Nat.pow_add]
    _ = 4 * 2 ^ (n - 2) := Nat.mul_comm _ _
  have hZ_nm2 : Z.testBit (n - 2) = false := by
    rw [testBit_of_div_pow]
    have hd : Z / 2 ^ (n - 2) = 4 := by
      have hpos : 0 < 2 ^ (n - 2) := Nat.two_pow_pos (n - 2)
      have heq : Z = (Z - 2 ^ n) + 4 * 2 ^ (n - 2) := by omega
      rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hd]; decide
  have hZ_nm1 : Z.testBit (n - 1) = false := by
    rw [testBit_of_div_pow]
    have hd : Z / 2 ^ (n - 1) = 2 := by
      have hpos : 0 < 2 ^ (n - 1) := Nat.two_pow_pos (n - 1)
      have heq : Z = (Z - 2 ^ n) + 2 * 2 ^ (n - 1) := by omega
      rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hd]; decide
  have hZ_n : Z.testBit n = true := by
    rw [testBit_of_div_pow]
    have hd : Z / 2 ^ n = 1 := by
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      have heq : Z = (Z - 2 ^ n) + 1 * 2 ^ n := by omega
      rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hd]; decide
  have hZ_gt : ∀ k, n + 1 ≤ k → Z.testBit k = false := by
    intro k hk
    rw [testBit_of_div_pow]
    have hlt : Z < 2 ^ k := by
      have hle : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have hp1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ']
      omega
    rw [Nat.div_eq_of_lt hlt]; decide
  have hY_eq : Y.testBit (n - 1) = Y.testBit n := by
    cases h2 : n - 2 with
    | zero =>
      have hn2 : n = 2 := by omega
      subst hn2
      have e0 : (F Y).testBit 0 = false := by rw [hFZ]; exact hZ_nm2
      have e1 : (F Y).testBit 1 = false := by rw [hFZ]; exact hZ_nm1
      rw [testBit_F_zero Y] at e0
      rw [testBit_F_succ Y 0] at e1
      revert e0 e1
      cases Y.testBit 0 <;> cases Y.testBit 1 <;> cases Y.testBit 2 <;> decide
    | succ m =>
      have e0 : (F Y).testBit (m + 1) = false := by
        rw [hFZ, show m + 1 = n - 2 by omega]; exact hZ_nm2
      have e1 : (F Y).testBit (m + 2) = false := by
        rw [hFZ, show m + 2 = n - 1 by omega]; exact hZ_nm1
      rw [testBit_F_succ Y m, show m + 1 + 1 = m + 2 by omega] at e0
      rw [testBit_F_succ Y (m + 1), show m + 1 + 1 + 1 = n by omega, show m + 1 + 1 = m + 2 by omega] at e1
      rw [show n - 1 = m + 2 by omega]
      revert e0 e1
      cases Y.testBit m <;> cases Y.testBit (m + 1) <;>
        cases Y.testBit (m + 2) <;> cases Y.testBit n <;> decide
  have hY_or : (Y.testBit (n + 1) || Y.testBit n) = true := by
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have en : (F Y).testBit (m + 1) = true := by rw [hFZ, ← hm]; exact hZ_n
    rw [testBit_F_succ Y m] at en
    rw [hm] at hY_eq ⊢
    simp only [Nat.add_sub_cancel] at hY_eq
    rw [hY_eq] at en
    revert en
    cases Y.testBit (m + 1) <;> cases Y.testBit (m + 1 + 1) <;> decide
  have hY_ones : ∀ d, Y.testBit (n + 2 + d) = true := by
    intro d
    induction d with
    | zero =>
      have ek : (F Y).testBit (n + 1) = false := by rw [hFZ]; exact hZ_gt (n + 1) (by omega)
      rw [testBit_F_succ Y n, hY_or] at ek
      revert ek; cases Y.testBit (n + 1 + 1) <;> decide
    | succ d ih =>
      have ek : (F Y).testBit (n + 2 + d) = false := by rw [hFZ]; exact hZ_gt (n + 2 + d) (by omega)
      have hsucc : n + 2 + d = (n + 1 + d) + 1 := by omega
      rw [hsucc, testBit_F_succ Y (n + 1 + d), show n + 1 + d + 1 = n + 2 + d by omega, ih] at ek
      simp only [Bool.true_or] at ek
      rw [show n + 2 + (d + 1) = n + 1 + d + 2 by omega]
      revert ek; cases Y.testBit (n + 1 + d + 2) <;> decide
  have hlt : Y < 2 ^ (n + 2 + Y) := by
    have h1 : Y < 2 ^ Y := Nat.lt_two_pow_self
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hzero : Y.testBit (n + 2 + Y) = false := by
    rw [testBit_of_div_pow, Nat.div_eq_of_lt hlt]; decide
  rw [hY_ones Y] at hzero
  exact Bool.noConfusion hzero

/-! ### 3. Closed Inverse `buildYLoop` and Exact 6-State Minimal DFA `dfa6` for `Im(F)` -/

def preStep1 (p : Bool × Bool) (z : Bool) : Bool × Bool :=
  (p.2, bne z (p.2 || p.1))

def run1 : Bool × Bool → List Bool → Bool × Bool
  | p, [] => p
  | p, z :: zs => run1 (preStep1 p z) zs

def toBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, z => z.testBit 0 :: toBits k (z / 2)

def buildYLoop : Bool × Bool → List Bool → Nat
  | _, [] => 0
  | p, z :: zs => (if p.2 then 1 else 0) + 2 * buildYLoop (preStep1 p z) zs

private theorem toBits_length : ∀ k z, (toBits k z).length = k
  | 0, _ => rfl
  | k + 1, z => by simp [toBits, toBits_length k]

private theorem toBits_getD : ∀ k z i, i < k → (toBits k z).getD i false = z.testBit i
  | 0, _, _, hi => by omega
  | k + 1, z, 0, _ => rfl
  | k + 1, z, i + 1, hi => by
    change (toBits k (z / 2)).getD i false = z.testBit (i + 1)
    rw [toBits_getD k (z / 2) i (by omega), ← testBit_succ_div2]

private theorem testBit_buildYLoop_zero (p : Bool × Bool) (z : Bool) (zs : List Bool) :
    (buildYLoop p (z :: zs)).testBit 0 = p.2 := by
  dsimp only [buildYLoop]; rw [testBit_zero_eq]; cases p.2 <;> simp

private theorem testBit_buildYLoop_succ (p : Bool × Bool) (z : Bool) (zs : List Bool) (i : Nat) :
    (buildYLoop p (z :: zs)).testBit (i + 1) = (buildYLoop (preStep1 p z) zs).testBit i := by
  dsimp only [buildYLoop]
  rw [testBit_succ_div2]
  have hd : ((if p.2 then 1 else 0) + 2 * buildYLoop (preStep1 p z) zs) / 2 =
      buildYLoop (preStep1 p z) zs := by cases p.2 <;> simp <;> omega
  rw [hd]

private theorem buildYLoop_sound : ∀ (ws : List Bool) (p : Bool × Bool),
    run1 p ws = (false, false) →
    (∀ j, ws.length ≤ j → (buildYLoop p ws).testBit j = false) ∧
    (∀ j, ws.length ≤ j + 1 → (buildYLoop p ws).testBit j = false) ∧
    (∀ i, i < ws.length →
      bne ((buildYLoop p ws).testBit (i + 1))
        ((buildYLoop p ws).testBit i ||
          if i == 0 then p.1 else (buildYLoop p ws).testBit (i - 1)) = ws.getD i false)
  | [], p, _ => ⟨fun _ _ => by simp [buildYLoop], fun _ _ => by simp [buildYLoop], fun _ hi => by simp at hi⟩
  | [z], p, hrun => by
    dsimp only [run1, preStep1] at hrun
    have hp2 : p.2 = false := congrArg Prod.fst hrun
    have hz : bne z (p.2 || p.1) = false := congrArg Prod.snd hrun
    rw [hp2, Bool.false_or] at hz
    have hY0 : buildYLoop p [z] = 0 := by simp [buildYLoop, hp2]
    refine ⟨fun j _ => by simp [hY0], fun j _ => by simp [hY0], fun i hi => ?_⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rw [hY0]; simp only [Nat.zero_testBit, Bool.false_or, beq_self_eq_true, ↓reduceIte]
    revert hz; cases z <;> cases p.1 <;> decide
  | z :: z1 :: zs, p, hrun => by
    dsimp only [run1] at hrun
    let p' := preStep1 p z
    obtain ⟨ih_ge, ih_top, ih_step⟩ := buildYLoop_sound (z1 :: zs) p' hrun
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simp at hj
      | succ j' =>
        rw [testBit_buildYLoop_succ]
        exact ih_ge j' (by simp at hj ⊢; omega)
    · intro j hj
      cases j with
      | zero => simp at hj
      | succ j' =>
        rw [testBit_buildYLoop_succ]
        exact ih_top j' (by simp at hj ⊢; omega)
    · intro i hi
      cases i with
      | zero =>
        rw [testBit_buildYLoop_succ, testBit_buildYLoop_zero, testBit_buildYLoop_zero]
        simp only [beq_self_eq_true, ↓reduceIte, List.getD_cons_zero]
        dsimp only [p', preStep1]
        cases z <;> cases (p.2 || p.1) <;> rfl
      | succ k =>
        have hk_lt : k < (z1 :: zs).length := by simp at hi ⊢; omega
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl,
            testBit_buildYLoop_succ p z (z1 :: zs) (k + 1),
            testBit_buildYLoop_succ p z (z1 :: zs) k]
        have hprev : (if (k + 1 == 0) = true then p.1 else (buildYLoop p (z :: z1 :: zs)).testBit (k + 1 - 1)) =
            (if (k == 0) = true then p'.1 else (buildYLoop p' (z1 :: zs)).testBit (k - 1)) := by
          have hne : (k + 1 == 0) = false := rfl
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          cases k with
          | zero =>
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [testBit_buildYLoop_zero]; rfl
          | succ k' =>
            have hne' : (k' + 1 == 0) = false := rfl
            rw [hne']; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
            exact testBit_buildYLoop_succ p z (z1 :: zs) k'
        rw [hprev]
        have ihk := ih_step k hk_lt
        dsimp only [p'] at ihk ⊢
        exact ihk

private theorem F_buildYLoop_eq {k Z : Nat} (hk : 1 ≤ k) (hZ_lt : Z < 2 ^ k) (b0 : Bool)
    (hrun : run1 (false, b0) (toBits k Z) = (false, false)) :
    F (buildYLoop (false, b0) (toBits k Z)) = Z := by
  let ws := toBits k Z
  let Y := buildYLoop (false, b0) ws
  have hlen : ws.length = k := toBits_length k Z
  obtain ⟨hge, htop, hstep⟩ := buildYLoop_sound ws (false, b0) hrun
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have hs := hstep i (by omega)
    rw [toBits_getD k Z i hi] at hs
    rw [← hs]
    cases i with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, Bool.or_false]
      exact testBit_F_zero Y
    | succ j =>
      have hne : (j + 1 == 0) = false := rfl
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      exact testBit_F_succ Y j
  · have hZ0 : Z.testBit i = false := by
      rw [testBit_of_div_pow]
      have hlt : Z < 2 ^ i := Nat.lt_of_lt_of_le hZ_lt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.div_eq_of_lt hlt]; decide
    rw [hZ0]
    cases i with
    | zero => omega
    | succ j =>
      rw [testBit_F_succ Y j]
      have hj1 : Y.testBit (j + 1 + 1) = false := hge (j + 2) (by omega)
      have hj0 : Y.testBit (j + 1) = false := hge (j + 1) (by omega)
      have hjm : Y.testBit j = false := htop j (by omega)
      rw [hj1, hj0, hjm]; rfl

/-- Exact 6-state minimal LSB-first DFA recognizing `{Z ≥ 1 : ∃ Y, F Y = Z}`. -/
def dfa6Step (q : Nat) (z : Bool) : Nat :=
  match q, z with
  | 0, false => 0 | 0, true => 1
  | 1, false => 2 | 1, true => 3
  | 2, false => 2 | 2, true => 4
  | 3, false => 0 | 3, true => 0
  | 4, false => 2 | 4, true => 5
  | 5, false => 5 | 5, true => 2
  | _, _ => 2

def dfa6Accept (q : Nat) : Bool :=
  q == 0 || q == 3 || q == 5

def dfa6RunBits : Nat → List Bool → Nat
  | q, [] => q
  | q, b :: bs => dfa6RunBits (dfa6Step q b) bs

def dfa6Accepts (Z : Nat) : Bool :=
  if Z == 0 then true
  else dfa6Accept (dfa6RunBits 0 (toBits (Nat.log2 Z + 1) Z))

private def encPair (p : Bool × Bool) : Nat :=
  (if p.1 then 2 else 0) + (if p.2 then 1 else 0)

private def inReach14 (p0 p1 : Bool × Bool) : Bool :=
  let c0 := encPair p0; let c1 := encPair p1
  (c0 == 0 && (c1 == 1 || c1 == 3 || c1 == 2 || c1 == 0)) ||
  (c1 == 0 && (c0 == 1 || c0 == 3 || c0 == 2)) ||
  (c0 == 1 && (c1 == 2 || c1 == 1 || c1 == 3)) ||
  (c0 == 2 && (c1 == 1 || c1 == 2)) ||
  (c0 == 3 && (c1 == 1 || c1 == 3))

private def proj6 (p0 p1 : Bool × Bool) : Nat :=
  let c0 := encPair p0; let c1 := encPair p1
  if c0 == 0 && c1 == 0 then 5
  else if (c0 == 2 && c1 == 0) || (c0 == 0 && c1 == 2) then 3
  else if c0 == 0 || c1 == 0 then 0
  else if (c0 == 1 && c1 == 2) || (c0 == 2 && c1 == 1) then 1
  else if c0 == 2 && c1 == 2 then 4
  else 2

private theorem proj6_hom (p0 p1 : Bool × Bool) (hr : inReach14 p0 p1 = true) (z : Bool) :
    inReach14 (preStep1 p0 z) (preStep1 p1 z) = true ∧
    proj6 (preStep1 p0 z) (preStep1 p1 z) = dfa6Step (proj6 p0 p1) z ∧
    dfa6Accept (proj6 p0 p1) = (p0 == (false, false) || p1 == (false, false)) := by
  rcases p0 with ⟨a0, b0⟩; rcases p1 with ⟨a1, b1⟩
  revert hr
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases z <;> decide

private theorem dfa6RunBits_eq_run1 : ∀ (ws : List Bool) (p0 p1 : Bool × Bool),
    inReach14 p0 p1 = true →
    dfa6Accept (dfa6RunBits (proj6 p0 p1) ws) =
      (run1 p0 ws == (false, false) || run1 p1 ws == (false, false))
  | [], p0, p1, hr => (proj6_hom p0 p1 hr false).2.2
  | z :: zs, p0, p1, hr => by
    obtain ⟨hr', hstep, _⟩ := proj6_hom p0 p1 hr z
    dsimp only [dfa6RunBits, run1]
    rw [← hstep]
    exact dfa6RunBits_eq_run1 zs (preStep1 p0 z) (preStep1 p1 z) hr'

/-- Myhill-Nerode minimality of `dfa6`: every pair of distinct states `p < q < 6` is separated by
a valid positive-integer MSB suffix (`[true]`, `[true, true]`, or `[true, true, true]`). -/
theorem dfa6_minimal (p q : Nat) (hp : p < 6) (hq : q < 6) (hne : p ≠ q) :
    ∃ w : List Bool, w ≠ [] ∧ w.getLastD false = true ∧
      dfa6Accept (dfa6RunBits p w) ≠ dfa6Accept (dfa6RunBits q w) := by
  have hall : (List.range 6).all (fun p =>
      (List.range 6).all (fun q =>
        decide (p = q) ||
        ([[true], [true, true], [true, true, true]] : List (List Bool)).any (fun w =>
          bne (dfa6Accept (dfa6RunBits p w)) (dfa6Accept (dfa6RunBits q w))))) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hall p (List.mem_range.mpr hp)
  have h2 := List.all_eq_true.mp h1 q (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, bne_iff_ne] at h2
  rcases h2 with heq | ⟨w, hw_mem, hdiff⟩
  · exact False.elim (hne heq)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_mem
    rcases hw_mem with rfl | rfl | rfl
    · exact ⟨[true], by decide, rfl, hdiff⟩
    · exact ⟨[true, true], by decide, rfl, hdiff⟩
    · exact ⟨[true, true, true], by decide, rfl, hdiff⟩

/-! ### 4. Universal All-`t` `(01)^{2t}` Stripe Synchronization of `(F^t)^-1` -/

def stepT : List (Bool × Bool) → Bool → List (Bool × Bool)
  | [], _ => []
  | p :: ps, z => preStep1 p z :: stepT ps p.2

def runT (st : List (Bool × Bool)) : List Bool → List (Bool × Bool)
  | [] => st
  | z :: zs => runT (stepT st z) zs

def altPairs : Nat → List Bool
  | 0 => []
  | m + 1 => false :: true :: altPairs m

private theorem stepT_length : ∀ (st : List (Bool × Bool)) (z : Bool),
    (stepT st z).length = st.length
  | [], _ => rfl
  | _ :: ps, _ => by simp [stepT, stepT_length ps]

private theorem runT_append (w1 w2 : List Bool) :
    ∀ st, runT st (w1 ++ w2) = runT (runT st w1) w2 := by
  induction w1 with
  | nil => intro _; rfl
  | cons z zs ih => intro st; exact ih (stepT st z)

private theorem preStep1_four (p : Bool × Bool) :
    preStep1 (preStep1 (preStep1 (preStep1 p false) true) false) true = (true, false) := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl

private theorem runT_locked : ∀ (m : Nat) (ps : List (Bool × Bool)),
    runT ((true, false) :: ps) (altPairs m) = (true, false) :: runT ps (altPairs m)
  | 0, _ => rfl
  | m + 1, ps => by
    dsimp only [altPairs, runT, stepT, preStep1]
    exact runT_locked m (stepT (stepT ps false) true)

theorem stripe_sync_all_t : ∀ (t : Nat) (st : List (Bool × Bool)),
    st.length = t → runT st (altPairs (2 * t)) = List.replicate t (true, false)
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | t + 1, [], h => by simp at h
  | t + 1, p :: ps, h => by
    have hlen : ps.length = t := by simp at h; exact h
    have hsplit : altPairs (2 * (t + 1)) = [false, true, false, true] ++ altPairs (2 * t) := by
      rw [show 2 * (t + 1) = 2 * t + 2 by omega]
      change false :: true :: false :: true :: altPairs (2 * t) =
        [false, true, false, true] ++ altPairs (2 * t)
      rfl
    rw [hsplit, runT_append]
    let p1 := preStep1 p false
    let p2 := preStep1 p1 true
    let p3 := preStep1 p2 false
    let ps' := stepT (stepT (stepT (stepT ps p.2) p1.2) p2.2) p3.2
    have h4 : runT (p :: ps) [false, true, false, true] = (true, false) :: ps' := by
      dsimp only [runT, stepT, p1, p2, p3, ps']
      rw [preStep1_four p]
    have hps'_len : ps'.length = t := by
      dsimp only [ps']
      rw [stepT_length, stepT_length, stepT_length, stepT_length, hlen]
    rw [h4, runT_locked (2 * t) ps', stripe_sync_all_t t ps' hps'_len]
    rfl

/-! ### 5. Exact Connection Between `stepT` / `runT` and `iter F t Y` & Exactness of `dfa6Accepts` -/

def trajStateAt (Y : Nat) : Nat → Nat → List (Bool × Bool)
  | 0, _ => []
  | t + 1, i =>
    let Zk := iter F t Y
    let prev := if i == 0 then false else Zk.testBit (i - 1)
    (prev, Zk.testBit i) :: trajStateAt Y t i

theorem stepT_trajStateAt (Y : Nat) : ∀ (t i : Nat),
    stepT (trajStateAt Y t i) ((iter F t Y).testBit i) = trajStateAt Y t (i + 1)
  | 0, _ => rfl
  | t + 1, i => by
    dsimp only [trajStateAt, stepT, preStep1]
    have ih := stepT_trajStateAt Y t i
    rw [ih]
    congr 2
    let Zk := iter F t Y
    change bne ((F Zk).testBit i) (Zk.testBit i || (if i == 0 then false else Zk.testBit (i - 1))) =
      Zk.testBit (i + 1)
    cases i with
    | zero =>
      simp only [beq_self_eq_true, ↓reduceIte, Bool.or_false]
      rw [testBit_F_zero Zk]
      cases Zk.testBit 1 <;> cases Zk.testBit 0 <;> rfl
    | succ j =>
      have hjne : (j + 1 == 0) = false := rfl
      rw [hjne]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel]
      rw [testBit_F_succ Zk j]
      cases Zk.testBit (j + 1 + 1) <;> cases (Zk.testBit (j + 1) || Zk.testBit j) <;> rfl

private theorem run1_toBits_F : ∀ (k : Nat) (Y : Nat) (i : Nat),
    run1 (if i == 0 then false else Y.testBit (i - 1), Y.testBit i)
      (List.ofFn (fun j : Fin k => (F Y).testBit (i + j.1))) =
    (if i + k == 0 then false else Y.testBit (i + k - 1), Y.testBit (i + k))
  | 0, Y, i => by simp [run1]
  | k + 1, Y, i => by
    rw [List.ofFn_succ]
    dsimp only [run1]
    have hs := stepT_trajStateAt Y 1 i
    dsimp only [trajStateAt, iter, stepT] at hs
    have hp : preStep1 (if i == 0 then false else Y.testBit (i - 1), Y.testBit i) ((F Y).testBit i) =
        (if i + 1 == 0 then false else Y.testBit (i + 1 - 1), Y.testBit (i + 1)) :=
      List.cons.inj hs |>.1
    simp only [Fin.val_zero, Nat.add_zero]
    rw [hp]
    have ih := run1_toBits_F k Y (i + 1)
    have hfn : (List.ofFn fun j : Fin k => (F Y).testBit (i + (Fin.succ j).1)) =
        (List.ofFn fun j : Fin k => (F Y).testBit (i + 1 + j.1)) := by
      congr 1; funext j; congr 1; simp only [Fin.val_succ]; omega
    rw [hfn, ih, show i + 1 + k = i + (k + 1) by omega]

private theorem toBits_eq_ofFn : ∀ (k z i : Nat),
    toBits k (z / 2 ^ i) = List.ofFn (fun j : Fin k => z.testBit (i + j.1))
  | 0, _, _ => rfl
  | k + 1, z, i => by
    rw [List.ofFn_succ]
    dsimp only [toBits]
    congr 1
    · simp only [Fin.val_zero, Nat.add_zero]
      rw [testBit_zero_eq, ← testBit_of_div_pow]
    · rw [Nat.div_div_eq_div_mul, show 2 ^ i * 2 = 2 ^ (i + 1) by rw [Nat.pow_succ],
          toBits_eq_ofFn k z (i + 1)]
      congr 1; funext j; congr 1; simp only [Fin.val_succ]; omega

/-- **Exactness of the 6-state minimal DFA (`dfa6Accepts_iff_in_image`):** for **every** `Z : Nat`,
`dfa6Accepts Z = true` if and only if `Z` belongs to the exact closed image `{F Y : Y ∈ Nat}`. -/
theorem dfa6Accepts_iff_in_image (Z : Nat) :
    dfa6Accepts Z = true ↔ ∃ Y, F Y = Z := by
  by_cases hZ0 : Z = 0
  · subst hZ0
    simp [dfa6Accepts]
    exact ⟨0, local_F_zero⟩
  · have hZ_pos : 1 ≤ Z := by omega
    have hbeq0 : (Z == 0) = false := beq_false_of_ne hZ0
    unfold dfa6Accepts
    rw [hbeq0]; simp only [Bool.false_eq_true, ↓reduceIte]
    let k := Nat.log2 Z + 1
    have hZ_lt : Z < 2 ^ k := Nat.lt_log2_self
    have hr0 : inReach14 (false, false) (false, true) = true := rfl
    have hp0 : proj6 (false, false) (false, true) = 0 := rfl
    rw [← hp0, dfa6RunBits_eq_run1 (toBits k Z) (false, false) (false, true) hr0]
    simp only [Bool.or_eq_true, beq_iff_eq]
    constructor
    · rintro (h0 | h1)
      · exact ⟨buildYLoop (false, false) (toBits k Z), F_buildYLoop_eq (by omega) hZ_lt false h0⟩
      · exact ⟨buildYLoop (false, true) (toBits k Z), F_buildYLoop_eq (by omega) hZ_lt true h1⟩
    · rintro ⟨Y, rfl⟩
      have hY_ne : Y ≠ 0 := by intro h0; subst h0; rw [local_F_zero] at hZ0; exact hZ0 rfl
      have hm_lt : Nat.log2 Y + 2 ≤ k := by
        -- Top bit of Y is d = Nat.log2 Y: (F Y).testBit (d + 1) = true, so 2^(d+1) <= F Y < 2^k!
        let d := Nat.log2 Y
        have hd_bit : Y.testBit d = true := by
          have hle : 2 ^ d ≤ Y := Nat.log2_self_le hY_ne
          have hlt : Y < 2 ^ (d + 1) := Nat.lt_log2_self
          have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ']
          rw [testBit_of_div_pow]
          have hdiv : Y / 2 ^ d = 1 := by
            have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
            have heq : Y = (Y - 2 ^ d) + 1 * 2 ^ d := by omega
            rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
          rw [hdiv]; decide
        have hd_gt : ∀ i, d < i → Y.testBit i = false := by
          intro i hi
          rw [testBit_of_div_pow]
          have hlt1 : Y < 2 ^ (d + 1) := Nat.lt_log2_self
          have hlt2 : Y < 2 ^ i := Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) hi)
          rw [Nat.div_eq_of_lt hlt2]; decide
        have htopF := local_testBit_F_succ_of_top hd_bit hd_gt
        refine Classical.byContradiction fun hcontra => ?_
        have hk_le : k ≤ d + 1 := by omega
        have hltF : F Y < 2 ^ (d + 1) :=
          Nat.lt_of_lt_of_le hZ_lt (Nat.pow_le_pow_right (by decide) hk_le)
        rw [testBit_of_div_pow, Nat.div_eq_of_lt hltF] at htopF
        exact Bool.noConfusion htopF
      have hle_km1 : Nat.log2 Y + 1 ≤ k - 1 := by omega
      have hpow_le : 2 ^ (Nat.log2 Y + 1) ≤ 2 ^ (k - 1) :=
        Nat.pow_le_pow_right (by decide) hle_km1
      have hY_lt_km1 : Y < 2 ^ (k - 1) := Nat.lt_of_lt_of_le Nat.lt_log2_self hpow_le
      have hbit_km1 : Y.testBit (k - 1) = false := by
        rw [testBit_of_div_pow, Nat.div_eq_of_lt hY_lt_km1]; decide
      have hbit_k : Y.testBit k = false := by
        have hlt2 : Y < 2 ^ k := Nat.lt_of_lt_of_le hY_lt_km1 (Nat.pow_le_pow_right (by decide) (by omega))
        rw [testBit_of_div_pow, Nat.div_eq_of_lt hlt2]; decide
      have htb := toBits_eq_ofFn k (F Y) 0
      simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add] at htb
      have hrun := run1_toBits_F k Y 0
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_add,
                 show (k == 0) = false from beq_false_of_ne (by omega), Bool.false_eq_true] at hrun
      rw [hbit_km1, hbit_k] at hrun
      rw [← htb] at hrun
      cases hb0 : Y.testBit 0
      · rw [hb0] at hrun; exact Or.inl hrun
      · rw [hb0] at hrun; exact Or.inr hrun

/-! ### 6. Multi-Step Inverse `invIterK` and Omni-Trace Realizability Under `(01)^{2t}` -/

def emitBits : Bool × Bool → List Bool → List Bool
  | _, [] => []
  | p, z :: zs => p.2 :: emitBits (preStep1 p z) zs

def initStateTopDown (bs : List Bool) : List (Bool × Bool) :=
  bs.map (fun b => (false, b))

def invIterK (k : Nat) : List Bool → Nat → Nat
  | [], Z => Z
  | b :: bs, Z => invIterK k bs (buildYLoop (false, b) (toBits k Z))

private theorem toBits_buildYLoop_eq : ∀ (ws : List Bool) (p : Bool × Bool),
    toBits ws.length (buildYLoop p ws) = emitBits p ws
  | [], _ => rfl
  | z :: zs, p => by
    dsimp only [List.length_cons, toBits, emitBits]
    rw [testBit_buildYLoop_zero]
    congr 1
    have hdiv : buildYLoop p (z :: zs) / 2 = buildYLoop (preStep1 p z) zs := by
      dsimp only [buildYLoop]; cases p.2 <;> simp <;> omega
    rw [hdiv]
    exact toBits_buildYLoop_eq zs (preStep1 p z)

private theorem runT_cons_eq : ∀ (ws : List Bool) (p : Bool × Bool) (ps : List (Bool × Bool)),
    runT (p :: ps) ws = run1 p ws :: runT ps (emitBits p ws)
  | [], _, _ => rfl
  | z :: zs, p, ps => by
    dsimp only [runT, stepT, run1, emitBits]
    exact runT_cons_eq zs (preStep1 p z) (stepT ps p.2)

private theorem buildYLoop_lt_pow_pred {k Z : Nat} (hk : 1 ≤ k) (b : Bool)
    (hrun : run1 (false, b) (toBits k Z) = (false, false)) :
    buildYLoop (false, b) (toBits k Z) < 2 ^ (k - 1) := by
  let ws := toBits k Z
  have hlen : ws.length = k := toBits_length k Z
  obtain ⟨_, htop, _⟩ := buildYLoop_sound ws (false, b) hrun
  let W := buildYLoop (false, b) ws
  by_cases hW0 : W = 0
  · dsimp only [W, ws] at hW0; rw [hW0]; exact Nat.two_pow_pos (k - 1)
  · refine Classical.byContradiction fun hge => ?_
    let d := Nat.log2 W
    have hd_ge : k - 1 ≤ d := by
      have hlt1 : W < 2 ^ (d + 1) := Nat.lt_log2_self
      refine Classical.byContradiction fun hlt => ?_
      have hle : d + 1 ≤ k - 1 := by omega
      exact hge (Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) hle))
    have hd_bit : W.testBit d = true := by
      have hle : 2 ^ d ≤ W := Nat.log2_self_le hW0
      have hlt : W < 2 ^ (d + 1) := Nat.lt_log2_self
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ']
      rw [testBit_of_div_pow]
      have hdiv : W / 2 ^ d = 1 := by
        have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
        have heq : W = (W - 2 ^ d) + 1 * 2 ^ d := by omega
        rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hdiv]; decide
    have hf := htop d (by omega)
    rw [hf] at hd_bit
    exact Bool.noConfusion hd_bit

private theorem invIterK_sound : ∀ (bs : List Bool) (k Z : Nat),
    bs.length + 1 ≤ k → Z < 2 ^ k →
    runT (initStateTopDown bs) (toBits k Z) = List.replicate bs.length (false, false) →
    let Y := invIterK k bs Z
    iter F bs.length Y = Z ∧ Y < 2 ^ k ∧
    ∀ r, r < bs.length → (iter F r Y).testBit 0 = bs.reverse.getD r false
  | [], k, Z, _, hZ_lt, _ => ⟨rfl, hZ_lt, fun _ hr => by simp at hr⟩
  | b :: bs, k, Z, hk, hZ_lt, hrun => by
    have hk2 : 2 ≤ k := by simp at hk; omega
    change runT ((false, b) :: initStateTopDown bs) (toBits k Z) =
        (false, false) :: List.replicate bs.length (false, false) at hrun
    rw [runT_cons_eq] at hrun
    have hrun1 : run1 (false, b) (toBits k Z) = (false, false) := List.cons.inj hrun |>.1
    have hrun_rest : runT (initStateTopDown bs) (emitBits (false, b) (toBits k Z)) =
        List.replicate bs.length (false, false) := List.cons.inj hrun |>.2
    let W := buildYLoop (false, b) (toBits k Z)
    have hFW : F W = Z := F_buildYLoop_eq (by omega) hZ_lt b hrun1
    have hW_lt_km1 : W < 2 ^ (k - 1) := buildYLoop_lt_pow_pred (by omega) b hrun1
    have hW_lt : W < 2 ^ k :=
      Nat.lt_of_lt_of_le hW_lt_km1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hemit : emitBits (false, b) (toBits k Z) = toBits k W := by
      have ht := toBits_buildYLoop_eq (toBits k Z) (false, b)
      rw [toBits_length] at ht
      exact ht.symm
    rw [hemit] at hrun_rest
    have hW_bit0 : W.testBit 0 = b := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      dsimp only [W, toBits]
      exact testBit_buildYLoop_zero (false, b) _ _
    obtain ⟨ih_eq, ih_lt, ih_tr⟩ := invIterK_sound bs k W (by simp at hk; omega) hW_lt hrun_rest
    dsimp only [invIterK]
    refine ⟨?_, ih_lt, ?_⟩
    · change F (iter F bs.length (invIterK k bs W)) = Z
      rw [ih_eq, hFW]
    · intro r hr
      simp only [List.length_cons] at hr
      rw [List.reverse_cons]
      by_cases hrb : r < bs.length
      · have hget : (bs.reverse ++ [b]).getD r false = bs.reverse.getD r false := by
          unfold List.getD
          rw [List.getElem?_append_left (by rw [List.length_reverse]; exact hrb)]
        rw [hget]
        exact ih_tr r hrb
      · have hr_eq : r = bs.length := by omega
        subst hr_eq
        have hget : (bs.reverse ++ [b]).getD bs.length false = b := by
          unfold List.getD
          rw [List.getElem?_append_right (by rw [List.length_reverse]; exact Nat.le_refl _)]
          simp [List.length_reverse]
        rw [hget, ih_eq, hW_bit0]

private theorem trajStateAt_length (Y : Nat) : ∀ (t i : Nat), (trajStateAt Y t i).length = t
  | 0, _ => rfl
  | t + 1, i => by simp [trajStateAt, trajStateAt_length Y t i]

private theorem runT_trajStateAt (Y t : Nat) : ∀ (m i : Nat),
    runT (trajStateAt Y t i) (toBits m ((iter F t Y) / 2 ^ i)) = trajStateAt Y t (i + m)
  | 0, i => by simp [toBits, runT]
  | m + 1, i => by
    dsimp only [toBits, runT]
    have hbit : ((iter F t Y) / 2 ^ i).testBit 0 = (iter F t Y).testBit i := by
      rw [testBit_zero_eq, ← testBit_of_div_pow]
    rw [hbit, stepT_trajStateAt Y t i, Nat.div_div_eq_div_mul,
        show 2 ^ i * 2 = 2 ^ (i + 1) by rw [Nat.pow_succ],
        runT_trajStateAt Y t m (i + 1), show i + 1 + m = i + (m + 1) by omega]

private theorem trajStateAt_eq_replicate_false {Y : Nat} : ∀ (t k : Nat),
    (∀ r, r < t → iter F r Y < 2 ^ (k - 1)) → 1 ≤ k →
    trajStateAt Y t k = List.replicate t (false, false)
  | 0, _, _, _ => rfl
  | t + 1, k, hlt, hk => by
    dsimp only [trajStateAt, List.replicate_succ]
    have ht_lt1 : iter F t Y < 2 ^ (k - 1) := hlt t (by omega)
    have ht_lt2 : iter F t Y < 2 ^ k :=
      Nat.lt_of_lt_of_le ht_lt1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hprev : (if k == 0 then false else (iter F t Y).testBit (k - 1)) = false := by
      have hne : (k == 0) = false := beq_false_of_ne (by omega)
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [testBit_of_div_pow, Nat.div_eq_of_lt ht_lt1]; decide
    have hcur : (iter F t Y).testBit k = false := by
      rw [testBit_of_div_pow, Nat.div_eq_of_lt ht_lt2]; decide
    rw [hprev, hcur, trajStateAt_eq_replicate_false t k (fun r hr => hlt r (by omega)) hk]

private theorem toBits_split : ∀ (a b z : Nat),
    toBits (a + b) z = toBits a z ++ toBits b (z / 2 ^ a)
  | 0, b, z => by simp [toBits]
  | a + 1, b, z => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    dsimp only [toBits, List.cons_append]
    rw [toBits_split a b (z / 2), Nat.div_div_eq_div_mul,
        show 2 * 2 ^ a = 2 ^ (a + 1) by rw [Nat.pow_succ']]

/-- **Omni-Trace Realizability Under `(01)^{2t}` (`omni_trace_of_stripe`):** if `Z = iter F t Y0`
contains the `4t`-bit alternating stripe word `altPairs (2 * t)` starting at bit `i0`, then for
**every** initial column-1 trace word `trBits : List Bool` of length `t`, there exists a unique
seed `Y : Nat` with `iter F t Y = Z` realizing `trBits`. -/
theorem omni_trace_of_stripe {t i0 Y0 Z : Nat}
    (hZ : iter F t Y0 = Z)
    (hstripe : toBits (4 * t) (Z / 2 ^ i0) = altPairs (2 * t))
    (trBits : List Bool) (htr : trBits.length = t) :
    ∃ Y : Nat, iter F t Y = Z ∧
      (∀ r, r < t → (iter F r Y).testBit 0 = trBits.getD r false) ∧
      (∀ Y', iter F t Y' = Z →
        (∀ r, r < t → (iter F r Y').testBit 0 = trBits.getD r false) → Y' = Y) := by
  -- Pick horizon `k` strictly above `Z`, `i0 + 4 * t`, `t + 1`, and all `iter F r Y0`!
  let k := Z + Y0 + i0 + 5 * t + 2
  have hk_t : t + 1 ≤ k := by omega
  have hk_i0 : i0 + 4 * t ≤ k := by omega
  have hZ_lt : Z < 2 ^ k :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega))
  have hiter_lt : ∀ r, r < t → iter F r Y0 < 2 ^ (k - 1) := by
    intro r hr
    have hY_hi : ∀ i, Y0 ≤ i → Y0.testBit i = false := by
      intro i hi
      rw [testBit_of_div_pow]
      have hlt : Y0 < 2 ^ i :=
        Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) hi)
      rw [Nat.div_eq_of_lt hlt]; decide
    refine Classical.byContradiction fun hge => ?_
    let d := Nat.log2 (iter F r Y0)
    have hp_pos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos (k - 1)
    have hne0 : iter F r Y0 ≠ 0 := by omega
    have hd_ge : k - 1 ≤ d := by
      have hlt1 : iter F r Y0 < 2 ^ (d + 1) := Nat.lt_log2_self
      refine Classical.byContradiction fun hlt => ?_
      exact hge (Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega)))
    have hd_bit : (iter F r Y0).testBit d = true := by
      have hle : 2 ^ d ≤ iter F r Y0 := Nat.log2_self_le hne0
      have hlt : iter F r Y0 < 2 ^ (d + 1) := Nat.lt_log2_self
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ']
      rw [testBit_of_div_pow]
      have hdiv : iter F r Y0 / 2 ^ d = 1 := by
        have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
        have heq : iter F r Y0 = (iter F r Y0 - 2 ^ d) + 1 * 2 ^ d := by omega
        rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hdiv]; decide
    have hf := local_testBit_iter_F_eq_false_of_ge hY_hi r (show Y0 + r ≤ d by omega)
    rw [hf] at hd_bit
    exact Bool.noConfusion hd_bit
  -- Decompose `toBits k Z` at `i0` and `i0 + 4 * t`:
  let rem := k - (i0 + 4 * t)
  have hk_decomp : k = i0 + (4 * t + rem) := by omega
  have hbits3 : toBits k Z =
      toBits i0 Z ++ altPairs (2 * t) ++ toBits rem (Z / 2 ^ (i0 + 4 * t)) := by
    conv => lhs; rw [hk_decomp]
    rw [toBits_split i0 (4 * t + rem) Z, toBits_split (4 * t) rem (Z / 2 ^ i0),
        hstripe, Nat.div_div_eq_div_mul, ← Nat.pow_add, List.append_assoc]
  -- Both `initStateTopDown trBits.reverse` and `trajStateAt Y0 t 0` synchronize at `i0 + 4 * t`!
  let bs := trBits.reverse
  have hbs_len : bs.length = t := by simp [bs, htr]
  have hsync_cand :
      runT (initStateTopDown bs) (toBits i0 Z ++ altPairs (2 * t)) =
        List.replicate t (true, false) := by
    rw [runT_append]
    have hlen1 : (runT (initStateTopDown bs) (toBits i0 Z)).length = t := by
      have hpres : ∀ ws st, (runT st ws).length = st.length := by
        intro ws; induction ws with
        | nil => intro _; rfl
        | cons z zs ih => intro st; rw [runT, ih, stepT_length]
      rw [hpres, initStateTopDown, List.length_map, hbs_len]
    exact stripe_sync_all_t t _ hlen1
  have hsync_Y0 :
      trajStateAt Y0 t (i0 + 4 * t) = List.replicate t (true, false) := by
    have hr := runT_trajStateAt Y0 t (i0 + 4 * t) 0
    simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add, hZ] at hr
    rw [toBits_split i0 (4 * t) Z, hstripe, runT_append] at hr
    have hlen1 : (runT (trajStateAt Y0 t 0) (toBits i0 Z)).length = t := by
      have hpres : ∀ ws st, (runT st ws).length = st.length := by
        intro ws; induction ws with
        | nil => intro _; rfl
        | cons z zs ih => intro st; rw [runT, ih, stepT_length]
      rw [hpres, trajStateAt_length]
    rw [stripe_sync_all_t t _ hlen1] at hr
    exact hr.symm
  have hrun_end :
      runT (initStateTopDown bs) (toBits k Z) = List.replicate bs.length (false, false) := by
    rw [hbits3, runT_append, hsync_cand, ← hsync_Y0]
    have hr_tail := runT_trajStateAt Y0 t rem (i0 + 4 * t)
    rw [hZ, show i0 + 4 * t + rem = k by omega] at hr_tail
    rw [hr_tail, hbs_len]
    exact trajStateAt_eq_replicate_false t k hiter_lt (by omega)
  obtain ⟨hY_eq, _, hY_tr⟩ := invIterK_sound bs k Z (by omega) hZ_lt hrun_end
  rw [hbs_len] at hY_eq hY_tr
  simp only [bs, List.reverse_reverse] at hY_tr
  refine ⟨invIterK k bs Z, hY_eq, hY_tr, fun Y' hY'_eq hY'_tr => ?_⟩
  exact iter_F_inj_of_trace_eq t Y' (invIterK k bs Z) (hY'_eq.trans hY_eq.symm)
    (fun r hr => (hY'_tr r hr).trans (hY_tr r hr).symm)

/-! ### 7. Constructive `2^(n - 2t)` Shifted Injection Into Every Dyadic Band `[2^n, 2^(n+1))` -/

private theorem low_zeros_F {Y m : Nat} (hz : ∀ j, j < m + 1 → Y.testBit j = false) :
    ∀ j, j < m → (F Y).testBit j = false := by
  intro j hj
  cases j with
  | zero =>
    rw [testBit_F_zero, hz 1 (by omega), hz 0 (by omega)]; rfl
  | succ i =>
    rw [testBit_F_succ, hz (i + 2) (by omega), hz (i + 1) (by omega), hz i (by omega)]; rfl

private theorem low_zeros_iter_F : ∀ (r m Y : Nat),
    (∀ j, j < m + r → Y.testBit j = false) →
    ∀ j, j < m → (iter F r Y).testBit j = false
  | 0, m, Y, hz, j, hj => hz j (by omega)
  | r + 1, m, Y, hz, j, hj => by
    change (F (iter F r Y)).testBit j = false
    have ih := low_zeros_iter_F r (m + 1) Y (fun l hl => hz l (by omega))
    exact low_zeros_F ih j hj

/-- **Constructive `2^(n - 2t)` Family in `[2^n, 2^(n+1))` (`iter_F_shift_in_band_and_inj`):** for
every horizon `t` and band `n ≥ 2 * t`, `K ↦ iter F t (2 ^ t * K)` maps `[2^(n-2t), 2^(n-2t+1))`
injectively into `Im(iter F t) ∩ [2^n, 2^(n+1))`. -/
theorem iter_F_shift_in_band_and_inj {t n : Nat} (hn : 2 * t ≤ n) :
    (∀ K, 2 ^ (n - 2 * t) ≤ K → K < 2 ^ (n - 2 * t + 1) →
      2 ^ n ≤ iter F t (2 ^ t * K) ∧ iter F t (2 ^ t * K) < 2 ^ (n + 1)) ∧
    (∀ K1 K2, iter F t (2 ^ t * K1) = iter F t (2 ^ t * K2) → K1 = K2) := by
  have hlow0 : ∀ K r, r < t → (iter F r (2 ^ t * K)).testBit 0 = false := by
    intro K r hr
    refine low_zeros_iter_F r 1 (2 ^ t * K) (fun j hj => ?_) 0 (by omega)
    rw [testBit_of_div_pow]
    have hpow : 2 ^ t = 2 ^ (t - 1 - j) * 2 * 2 ^ j := by
      calc 2 ^ t = 2 ^ ((t - 1 - j) + 1 + j) := by congr 1; omega
      _ = 2 ^ ((t - 1 - j) + 1) * 2 ^ j := by rw [Nat.pow_add]
      _ = 2 ^ (t - 1 - j) * 2 * 2 ^ j := by rw [Nat.pow_succ]
    have hdiv : (2 ^ t * K) / 2 ^ j = 2 * (2 ^ (t - 1 - j) * K) := by
      rw [hpow, show 2 ^ (t - 1 - j) * 2 * 2 ^ j * K = (2 * (2 ^ (t - 1 - j) * K)) * 2 ^ j by
        ac_rfl, Nat.mul_div_cancel _ (Nat.two_pow_pos j)]
    rw [hdiv, Nat.mul_mod_right]; decide
  refine ⟨?_, ?_⟩
  · intro K hK_lo hK_hi
    let Y := 2 ^ t * K
    have hY_lo : 2 ^ (n - t) ≤ Y := by
      have hp : 2 ^ (n - t) = 2 ^ t * 2 ^ (n - 2 * t) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hp]; exact Nat.mul_le_mul_left (2 ^ t) hK_lo
    have hY_hi : Y < 2 ^ (n - t + 1) := by
      have hp : 2 ^ (n - t + 1) = 2 ^ t * 2 ^ (n - 2 * t + 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hp]; exact Nat.mul_lt_mul_of_pos_left hK_hi (Nat.two_pow_pos t)
    have htopY : Y.testBit (n - t) = true := by
      rw [testBit_of_div_pow]
      have hp : 2 ^ (n - t + 1) = 2 * 2 ^ (n - t) := by rw [Nat.pow_succ']
      have hdiv : Y / 2 ^ (n - t) = 1 := by
        have hpos : 0 < 2 ^ (n - t) := Nat.two_pow_pos (n - t)
        have heq : Y = (Y - 2 ^ (n - t)) + 1 * 2 ^ (n - t) := by omega
        rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hdiv]; decide
    have hgtY : ∀ i, n - t < i → Y.testBit i = false := by
      intro i hi
      rw [testBit_of_div_pow]
      have hlt : Y < 2 ^ i := Nat.lt_of_lt_of_le hY_hi (Nat.pow_le_pow_right (by decide) hi)
      rw [Nat.div_eq_of_lt hlt]; decide
    have hgeY : ∀ i, (n - t + 1) ≤ i → Y.testBit i = false := fun i hi => hgtY i (by omega)
    have htopZ : (iter F t (2 ^ t * K)).testBit n = true := by
      simpa [Y, show n - t + t = n by omega] using local_testBit_iter_F_add_of_top htopY hgtY t
    have hgtZ : ∀ i, n + 1 ≤ i → (iter F t (2 ^ t * K)).testBit i = false := by
      intro i hi
      exact local_testBit_iter_F_eq_false_of_ge hgeY t (show n - t + 1 + t ≤ i by omega)
    refine ⟨?_, ?_⟩
    · refine Classical.byContradiction fun hlt => ?_
      have hlt' : iter F t (2 ^ t * K) < 2 ^ n := by omega
      rw [testBit_of_div_pow, Nat.div_eq_of_lt hlt'] at htopZ
      exact Bool.noConfusion htopZ
    · refine Classical.byContradiction fun hge => ?_
      have hp1_pos : 0 < 2 ^ (n + 1) := Nat.two_pow_pos (n + 1)
      have hne0 : iter F t Y ≠ 0 := by dsimp only [Y]; omega
      let d := Nat.log2 (iter F t Y)
      have hd_ge : n + 1 ≤ d := by
        have hlt1 : iter F t Y < 2 ^ (d + 1) := Nat.lt_log2_self
        refine Classical.byContradiction fun hlt => ?_
        exact hge (Nat.lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega)))
      have hd_bit : (iter F t Y).testBit d = true := by
        have hle : 2 ^ d ≤ iter F t Y := Nat.log2_self_le hne0
        have hlt : iter F t Y < 2 ^ (d + 1) := Nat.lt_log2_self
        have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ']
        rw [testBit_of_div_pow]
        have hdiv : iter F t Y / 2 ^ d = 1 := by
          have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
          have heq : iter F t Y = (iter F t Y - 2 ^ d) + 1 * 2 ^ d := by omega
          rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        rw [hdiv]; decide
      dsimp only [Y] at hd_bit
      rw [hgtZ d hd_ge] at hd_bit
      exact Bool.noConfusion hd_bit
  · intro K1 K2 heq
    have hY_eq := iter_F_inj_of_trace_eq t (2 ^ t * K1) (2 ^ t * K2) heq
      (fun r hr => (hlow0 K1 r hr).trans (hlow0 K2 r hr).symm)
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t) hY_eq

/-! ### 8. Exact Order-3 Recurrence, Band Conservation, and `(17/20)^n` Asymptotic `1/4` Law on `dfa6` -/

structure DFA6Pop where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat

def dfa6Pop : Nat → DFA6Pop
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | n + 1 =>
    let s := dfa6Pop n
    ⟨s.c0 + 2 * s.c3, s.c0, s.c1 + s.c2 + s.c4 + s.c5, s.c1, s.c2, s.c4 + s.c5⟩

/-- Exact count of `Z ∈ [2^n, 2^(n+1))` (`n ≥ 1`) with `1` preimage (`n1Band`), `2` preimages
(`n2Band`), and `≥ 1` preimage (`imBand`) as computed by the 6-state DFA transitions on MSB `true`. -/
def n1Band (n : Nat) : Nat := (dfa6Pop n).c1 + (dfa6Pop n).c3
def n2Band (n : Nat) : Nat := (dfa6Pop n).c4
def imBand (n : Nat) : Nat := n1Band n + n2Band n

theorem dfa6_c0_rec (n : Nat) :
    (dfa6Pop (n + 3)).c0 = (dfa6Pop (n + 2)).c0 + 2 * (dfa6Pop n).c0 := rfl

theorem n1Band_rec (n : Nat) (hn : 1 ≤ n) :
    n1Band (n + 3) = n1Band (n + 2) + 2 * n1Band n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold n1Band
  have r1 := dfa6_c0_rec m
  have r2 := dfa6_c0_rec (m + 1)
  dsimp only [dfa6Pop] at r1 r2 ⊢
  omega

private theorem dfa6Pop_invariants : ∀ (n : Nat),
    (dfa6Pop n).c0 + (dfa6Pop n).c1 + (dfa6Pop n).c2 +
      (dfa6Pop n).c3 + (dfa6Pop n).c4 + (dfa6Pop n).c5 = 2 ^ n ∧
    (dfa6Pop n).c0 + (dfa6Pop n).c1 + 2 * (dfa6Pop n).c2 = 2 ^ n ∧
    (1 ≤ n → (dfa6Pop n).c1 + (dfa6Pop n).c3 + 2 * (dfa6Pop n).c4 = 2 ^ (n - 1))
  | 0 => ⟨rfl, rfl, fun h => by omega⟩
  | n + 1 => by
    obtain ⟨htot, haux, _⟩ := dfa6Pop_invariants n
    dsimp only [dfa6Pop]
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ']
    refine ⟨by omega, by omega, fun _ => haux⟩

/-- **Exact Dyadic Band Conservation & `1/4 + N1 / (2 * 2^n)` Image Identity (`imBand_identity`):**
for every `n ≥ 1`, `n1Band n + 2 * n2Band n = 2 ^ (n - 1)` and
`2 * imBand n = 2 ^ (n - 1) + n1Band n`. -/
theorem imBand_identity {n : Nat} (hn : 1 ≤ n) :
    n1Band n + 2 * n2Band n = 2 ^ (n - 1) ∧
    2 * imBand n = 2 ^ (n - 1) + n1Band n := by
  have hinv := (dfa6Pop_invariants n).2.2 hn
  unfold imBand n1Band n2Band
  refine ⟨hinv, by omega⟩

private theorem c0_exp_bound_pair : ∀ (n : Nat),
    (dfa6Pop n).c0 * 10 ^ n ≤ 17 ^ n ∧
    (dfa6Pop (n + 1)).c0 * 10 ^ (n + 1) ≤ 17 ^ (n + 1) ∧
    (dfa6Pop (n + 2)).c0 * 10 ^ (n + 2) ≤ 17 ^ (n + 2)
  | 0 => by decide
  | n + 1 => by
    obtain ⟨h0, h1, h2⟩ := c0_exp_bound_pair n
    refine ⟨h1, h2, ?_⟩
    rw [show n + 1 + 2 = n + 3 from rfl, dfa6_c0_rec n, Nat.add_mul]
    have t1 : (dfa6Pop (n + 2)).c0 * 10 ^ (n + 3) ≤ 10 * 17 ^ (n + 2) := by
      rw [show 10 ^ (n + 3) = 10 ^ (n + 2) * 10 by rw [Nat.pow_succ],
          ← Nat.mul_assoc, Nat.mul_comm _ 10]
      exact Nat.mul_le_mul_left 10 h2
    have t2 : 2 * (dfa6Pop n).c0 * 10 ^ (n + 3) ≤ 2000 * 17 ^ n := by
      have eq2 : 2 * (dfa6Pop n).c0 * 10 ^ (n + 3) = 2000 * ((dfa6Pop n).c0 * 10 ^ n) := by
        rw [show 10 ^ (n + 3) = 10 ^ n * 1000 by rw [Nat.pow_add]]
        calc 2 * (dfa6Pop n).c0 * (10 ^ n * 1000)
          _ = 2 * ((dfa6Pop n).c0 * (10 ^ n * 1000)) := Nat.mul_assoc _ _ _
          _ = 2 * (((dfa6Pop n).c0 * 10 ^ n) * 1000) := by rw [Nat.mul_assoc ((dfa6Pop n).c0)]
          _ = 2 * (1000 * ((dfa6Pop n).c0 * 10 ^ n)) := by rw [Nat.mul_comm _ 1000]
          _ = 2000 * ((dfa6Pop n).c0 * 10 ^ n) := by rw [← Nat.mul_assoc]
      rw [eq2]
      exact Nat.mul_le_mul_left 2000 h0
    have p17_2 : 17 ^ (n + 2) = 289 * 17 ^ n := by rw [Nat.pow_add]; exact Nat.mul_comm _ _
    have p17_3 : 17 ^ (n + 3) = 4913 * 17 ^ n := by rw [Nat.pow_add]; exact Nat.mul_comm _ _
    rw [p17_2] at t1
    rw [p17_3]
    omega

/-- **Exponential Decay of Non-Coalesced Multiplicity (`n1Band_exp_decay`):** for every `n ≥ 2`,
`n1Band n * 10 ^ n ≤ 270 * 17 ^ (n - 2)` (bounding `n1Band n / 2^n` by `O((17/20)^n) -> 0` and
driving `imBand n / 2^n -> 1 / 4` exponentially fast). -/
theorem n1Band_exp_decay {n : Nat} (hn : 2 ≤ n) :
    n1Band n * 10 ^ n ≤ 270 * 17 ^ (n - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨hm0, hm1, _⟩ := c0_exp_bound_pair m
  have hn1_eq : n1Band (m + 2) = (dfa6Pop (m + 1)).c0 + (dfa6Pop m).c0 := rfl
  rw [hn1_eq, Nat.add_mul]
  simp only [Nat.add_sub_cancel]
  have t1 : (dfa6Pop (m + 1)).c0 * 10 ^ (m + 2) ≤ 10 * 17 ^ (m + 1) := by
    rw [show 10 ^ (m + 2) = 10 ^ (m + 1) * 10 by rw [Nat.pow_succ],
        ← Nat.mul_assoc, Nat.mul_comm _ 10]
    exact Nat.mul_le_mul_left 10 hm1
  have t2 : (dfa6Pop m).c0 * 10 ^ (m + 2) ≤ 100 * 17 ^ m := by
    rw [show 10 ^ (m + 2) = 10 ^ m * 100 by rw [Nat.pow_add],
        ← Nat.mul_assoc, Nat.mul_comm _ 100]
    exact Nat.mul_le_mul_left 100 hm0
  have p17_1 : 17 ^ (m + 1) = 17 * 17 ^ m := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
  rw [p17_1] at t1
  omega


private theorem range_add_eq (a : Nat) : ∀ b,
    List.range (a + b) = List.range a ++ (List.range b).map (fun x => a + x)
  | 0 => by simp
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, range_add_eq a b,
        List.range_succ, List.map_append]
    simp [List.append_assoc]

private theorem toBits_add_two_pow : ∀ (n u : Nat),
    toBits n (2 ^ n + u) = toBits n u
  | 0, _ => rfl
  | n + 1, u => by
    dsimp only [toBits]
    have hp : 2 ^ (n + 1) + u = u + 2 * 2 ^ n := by rw [Nat.pow_succ']; omega
    have hb0 : (2 ^ (n + 1) + u).testBit 0 = u.testBit 0 := by
      rw [testBit_zero_eq, testBit_zero_eq, hp, Nat.add_mul_mod_self_left]
    have hdiv : (2 ^ (n + 1) + u) / 2 = 2 ^ n + u / 2 := by
      rw [hp, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]; omega
    rw [hb0, hdiv, toBits_add_two_pow n (u / 2)]

private theorem dfa6RunBits_append (w1 w2 : List Bool) :
    ∀ q, dfa6RunBits q (w1 ++ w2) = dfa6RunBits (dfa6RunBits q w1) w2 := by
  induction w1 with
  | nil => intro _; rfl
  | cons b bs ih => intro q; exact ih (dfa6Step q b)

private theorem dfa6Step_lt6 (q : Nat) (hq : q < 6) (b : Bool) : dfa6Step q b < 6 := by
  revert hq; cases b <;>
    (rcases q with _ | _ | _ | _ | _ | _ | q <;> simp [dfa6Step] <;> omega)

private theorem dfa6RunBits_lt6 (ws : List Bool) :
    ∀ q, q < 6 → dfa6RunBits q ws < 6 := by
  induction ws with
  | nil => intro q hq; exact hq
  | cons b bs ih => intro q hq; exact ih (dfa6Step q b) (dfa6Step_lt6 q hq b)

private theorem countP_const_false {α : Type} : ∀ (L : List α), L.countP (fun _ => false) = 0
  | [] => rfl
  | _ :: xs => countP_const_false xs

private theorem countP_or_disj {α : Type} (p q : α → Bool)
    (hdisj : ∀ x, p x = true → q x = true → False) :
    ∀ (L : List α), L.countP (fun x => p x || q x) = L.countP p + L.countP q
  | [] => rfl
  | x :: xs => by
    simp only [List.countP_cons]
    have ih := countP_or_disj p q hdisj xs
    cases hp : p x <;> cases hq : q x
    · simp [ih]
    · simp [ih]; omega
    · simp [ih]; omega
    · exact False.elim (hdisj x hp hq)

private theorem countP_congr_mem {α : Type} {p q : α → Bool} :
    ∀ {L : List α}, (∀ x ∈ L, p x = q x) → L.countP p = L.countP q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.countP_cons]
    rw [h x List.mem_cons_self,
        countP_congr_mem (fun y hy => h y (List.mem_cons_of_mem x hy))]

private def qAt (n u : Nat) : Nat := dfa6RunBits 0 (toBits n u)

private def popCnt (n q : Nat) : Nat :=
  (List.range (2 ^ n)).countP (fun u => qAt n u == q)

private theorem qAt_lt6 (n u : Nat) : qAt n u < 6 :=
  dfa6RunBits_lt6 (toBits n u) 0 (by decide)

private theorem qAt_succ_lo {n u : Nat} (hu : u < 2 ^ n) :
    qAt (n + 1) u = dfa6Step (qAt n u) false := by
  unfold qAt
  rw [toBits_split n 1 u, Nat.div_eq_of_lt hu]
  dsimp only [toBits]
  simp only [Nat.zero_testBit, dfa6RunBits_append, dfa6RunBits]

private theorem qAt_succ_hi {n u : Nat} (hu : u < 2 ^ n) :
    qAt (n + 1) (2 ^ n + u) = dfa6Step (qAt n u) true := by
  unfold qAt
  have hdiv : (2 ^ n + u) / 2 ^ n = 1 := by
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have heq : 2 ^ n + u = u + 1 * 2 ^ n := by omega
    rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hu, Nat.zero_add]
  rw [toBits_split n 1 (2 ^ n + u), toBits_add_two_pow n u, hdiv]
  have htb1 : toBits 1 1 = [true] := rfl
  rw [htb1, dfa6RunBits_append]
  rfl

private theorem dfa6Pop_eq_countP : ∀ (n : Nat),
    (dfa6Pop n).c0 = popCnt n 0 ∧ (dfa6Pop n).c1 = popCnt n 1 ∧ (dfa6Pop n).c2 = popCnt n 2 ∧
    (dfa6Pop n).c3 = popCnt n 3 ∧ (dfa6Pop n).c4 = popCnt n 4 ∧ (dfa6Pop n).c5 = popCnt n 5
  | 0 => by decide
  | n + 1 => by
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := dfa6Pop_eq_countP n
    have hp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ']; omega
    have step_q : ∀ q, q < 6 →
        popCnt (n + 1) q =
        (List.range (2 ^ n)).countP (fun u => dfa6Step (qAt n u) false == q) +
        (List.range (2 ^ n)).countP (fun u => dfa6Step (qAt n u) true == q) := by
      intro q _
      unfold popCnt
      rw [hp, range_add_eq (2 ^ n) (2 ^ n), List.countP_append, List.countP_map]
      congr 1
      · refine countP_congr_mem fun u hu => ?_
        rw [qAt_succ_lo (List.mem_range.mp hu)]
      · refine countP_congr_mem fun u hu => ?_
        dsimp only [Function.comp]
        rw [qAt_succ_hi (List.mem_range.mp hu)]
    have pre_step : ∀ (b : Bool) (q : Nat),
        ∀ u, (dfa6Step (qAt n u) b == q) =
          match b, q with
          | false, 0 => (qAt n u == 0 || qAt n u == 3)
          | false, 1 => false
          | false, 2 => ((qAt n u == 1 || qAt n u == 2) || qAt n u == 4)
          | false, 3 => false
          | false, 4 => false
          | false, 5 => (qAt n u == 5)
          | true, 0 => (qAt n u == 3)
          | true, 1 => (qAt n u == 0)
          | true, 2 => (qAt n u == 5)
          | true, 3 => (qAt n u == 1)
          | true, 4 => (qAt n u == 2)
          | true, 5 => (qAt n u == 4)
          | _, _ => false := by
      intro b q u
      have hlt := qAt_lt6 n u
      rcases hq : qAt n u with _ | _ | _ | _ | _ | _ | k
      · cases b <;> rcases q with _ | _ | _ | _ | _ | _ | m <;> rfl
      · cases b <;> rcases q with _ | _ | _ | _ | _ | _ | m <;> rfl
      · cases b <;> rcases q with _ | _ | _ | _ | _ | _ | m <;> rfl
      · cases b <;> rcases q with _ | _ | _ | _ | _ | _ | m <;> rfl
      · cases b <;> rcases q with _ | _ | _ | _ | _ | _ | m <;> rfl
      · cases b <;> rcases q with _ | _ | _ | _ | _ | _ | m <;> rfl
      · rw [hq] at hlt; omega
    dsimp only [dfa6Pop]
    have disj_eq : ∀ i j, i ≠ j → ∀ u, (qAt n u == i) = true → (qAt n u == j) = true → False := by
      intro i j hij u hi hj
      rw [beq_iff_eq] at hi hj
      exact hij (hi.symm.trans hj)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [step_q 0 (by decide)]
      simp only [pre_step false 0, pre_step true 0,
                 countP_or_disj _ _ (disj_eq 0 3 (by decide))]
      change (dfa6Pop n).c0 + 2 * (dfa6Pop n).c3 = (popCnt n 0 + popCnt n 3) + popCnt n 3
      omega
    · rw [step_q 1 (by decide)]
      simp only [pre_step false 1, pre_step true 1, countP_const_false]
      change (dfa6Pop n).c0 = 0 + popCnt n 0
      omega
    · rw [step_q 2 (by decide)]
      have d12_4 : ∀ u, (qAt n u == 1 || qAt n u == 2) = true → (qAt n u == 4) = true → False := by
        intro u h12 h4
        simp only [Bool.or_eq_true, beq_iff_eq] at h12 h4
        omega
      simp only [pre_step false 2, pre_step true 2,
                 countP_or_disj _ _ d12_4, countP_or_disj _ _ (disj_eq 1 2 (by decide))]
      change (dfa6Pop n).c1 + (dfa6Pop n).c2 + (dfa6Pop n).c4 + (dfa6Pop n).c5 =
        ((popCnt n 1 + popCnt n 2) + popCnt n 4) + popCnt n 5
      omega
    · rw [step_q 3 (by decide)]
      simp only [pre_step false 3, pre_step true 3, countP_const_false]
      change (dfa6Pop n).c1 = 0 + popCnt n 1
      omega
    · rw [step_q 4 (by decide)]
      simp only [pre_step false 4, pre_step true 4, countP_const_false]
      change (dfa6Pop n).c2 = 0 + popCnt n 2
      omega
    · rw [step_q 5 (by decide)]
      simp only [pre_step false 5, pre_step true 5]
      change (dfa6Pop n).c4 + (dfa6Pop n).c5 = popCnt n 5 + popCnt n 4
      omega

/-- **Exact Reachable Image Count in Every Dyadic Band `[2^n, 2^(n+1))` (`countP_dfa6Accepts_band_eq_imBand`):**
for every `n : Nat`, the exact number of integers `Z ∈ [2^n, 2^(n+1))` accepted by `dfa6Accepts`
(i.e. belonging to `Im(F)` by `dfa6Accepts_iff_in_image`) equals `imBand n`. -/
theorem countP_dfa6Accepts_band_eq_imBand (n : Nat) :
    ((List.range (2 ^ n)).map (fun u => 2 ^ n + u)).countP dfa6Accepts = imBand n := by
  obtain ⟨_, e1, _, e3, e4, _⟩ := dfa6Pop_eq_countP n
  rw [List.countP_map]
  have hcongr : ((List.range (2 ^ n)).countP (dfa6Accepts ∘ fun u => 2 ^ n + u)) =
      (List.range (2 ^ n)).countP (fun u => (qAt n u == 1 || qAt n u == 3) || qAt n u == 4) := by
    refine countP_congr_mem fun u hu => ?_
    have hu_lt : u < 2 ^ n := List.mem_range.mp hu
    dsimp only [Function.comp]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have hne0 : (2 ^ n + u == 0) = false := beq_false_of_ne (by omega)
    unfold dfa6Accepts
    rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hlog : Nat.log2 (2 ^ n + u) = n := by
      apply Nat.le_antisymm
      · refine Classical.byContradiction fun hgt => ?_
        have hle1 : n + 1 ≤ Nat.log2 (2 ^ n + u) := by omega
        have hle2 : 2 ^ (n + 1) ≤ 2 ^ Nat.log2 (2 ^ n + u) := Nat.pow_le_pow_right (by decide) hle1
        have hle3 : 2 ^ Nat.log2 (2 ^ n + u) ≤ 2 ^ n + u := Nat.log2_self_le (by omega)
        have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ']
        omega
      · refine Classical.byContradiction fun hlt => ?_
        have hle1 : Nat.log2 (2 ^ n + u) + 1 ≤ n := by omega
        have hlt2 : 2 ^ n + u < 2 ^ (Nat.log2 (2 ^ n + u) + 1) := Nat.lt_log2_self
        have hle3 : 2 ^ (Nat.log2 (2 ^ n + u) + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hle1
        omega
    rw [hlog]
    have hq := qAt_succ_hi hu_lt
    unfold qAt at hq ⊢
    rw [hq]
    have hlt6 := dfa6RunBits_lt6 (toBits n u) 0 (by decide)
    rcases hr : dfa6RunBits 0 (toBits n u) with _ | _ | _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rw [hr] at hlt6; omega
  rw [hcongr]
  have d13_4 : ∀ u, (qAt n u == 1 || qAt n u == 3) = true → (qAt n u == 4) = true → False := by
    intro u h13 h4; simp only [Bool.or_eq_true, beq_iff_eq] at h13 h4; omega
  have d1_3 : ∀ u, (qAt n u == 1) = true → (qAt n u == 3) = true → False := by
    intro u h1 h3; simp only [beq_iff_eq] at h1 h3; omega
  rw [countP_or_disj _ _ d13_4, countP_or_disj _ _ d1_3]
  change (popCnt n 1 + popCnt n 3) + popCnt n 4 = imBand n
  unfold imBand n1Band n2Band
  omega

end Ruliology.CellularAutomata.Rule30IntegerFormImage
