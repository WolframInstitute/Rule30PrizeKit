module

public import Ruliology.CellularAutomata.Rule30Prize
public import Ruliology.CellularAutomata.Rule30PeriodThreeEntry

/-!
# Infinite-depth two-phase decoder collision families beside `001` on `Left001`

Depth one of the zero-boundary left half beside `001` carries triples `(0, u_m, 1)`. A decoder
at depth `d` reads a window of depth-`d` cells at chosen phases and returns one free bit.
Using the left-permutive bitwise pair recursion (`pair_sound`, `cyc_sound`) and the period-5
free stream `y5 = (11100)^∞` (whose depth-one trace avoids the complements of every word in
`Rule30PeriodThreeEntry.words001`), the cyclic checkpoints at depths `143 * (j + 1)` repeat with
period `15` in `j`, proving that at every multiple `143 * (j + 1)` two of the three phases collide
between `y5` and its one-triple shift (`no_two_phase_decoder_depth143`,
`no_phase02_decoder_depth143`, `no_phase01_decoder_depth143`, `no_phase12_decoder_depth143`).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30PeriodThreeDecoderCollisions

open Rule30ZeroBoundary (zrow zrow_inv zrow_wall complete_near_wall)
open Rule30PeriodThreeEntry (words001)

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
    · subst h
      cases f i <;> simp
    · simp [show ¬ i < n by omega, show ¬ i < n + 1 by omega, show i - n ≠ 0 by omega]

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

/-- Depth one from free readings, in the phases of `C3s001`: `(0, u_m, 1)`. -/
def streamFromFree (u : Nat → Bool) (j : Nat) : Bool :=
  if j % 3 = 1 then u (j / 3) else decide (j % 3 = 2)

/-- Depth-`d` cells at times `3 k, 3 k + 1, …`, computed from depth one on `[3 k, 3 k + d + 3)`. -/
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


/-- `Left001` on the depth-one trace up to time `H`, in its own phases. -/
def Left001Trace (L : Nat → Bool) (H : Nat) : Prop :=
  (∀ t, t < H → Rule30EtherThree.fits3 Rule30EtherThree.colPattern001s (t % 3) (zrow L t 1) = true) ∧
  (∀ k, k % 3 = 1 → ∀ v ∈ words001, k + 3 * v.length ≤ H + 2 →
    ¬ ∀ i, i < v.length → zrow L (k + 3 * i) 1 = !v.getD i false)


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

theorem legal_of_free (L u : Nat → Bool) (H : Nat)
    (legal : ∀ m, ∀ v ∈ words001, ¬ ∀ i, i < v.length → u (m + i) = !v.getD i false)
    (h : ∀ t, t < H → zrow L t 1 = streamFromFree u t) : Left001Trace L H := by
  refine ⟨fun t ht => ?_, fun k hk v hv hlen hall => ?_⟩
  · rw [h t ht, Rule30EtherThree.fits3_001s]
    unfold streamFromFree
    have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases this with e | e | e <;> simp [e]
  · refine legal (k / 3) v hv fun i hi => ?_
    have e := hall i hi
    rw [h (k + 3 * i) (by omega)] at e
    unfold streamFromFree at e
    rw [ite_eq_left (by omega), show (k + 3 * i) / 3 = k / 3 + i by omega] at e
    exact e

/-- **Common step for any period `p`.** -/
theorem no_decoder_of_periodic_collision (uA uB : Nat → Bool) (p : Nat) (hp : 0 < p)
    (hA : ∀ m, uA (m + p) = uA m) (hB : ∀ m, uB (m + p) = uB m)
    (legalA : ∀ m, ∀ v ∈ words001, ¬ ∀ i, i < v.length → uA (m + i) = !v.getD i false)
    (legalB : ∀ m, ∀ v ∈ words001, ¬ ∀ i, i < v.length → uB (m + i) = !v.getD i false)
    (d : Nat) (hd : 1 ≤ d) {n : Nat} (ph : Fin n → Nat) (hph : ∀ φ, ph φ < 3)
    (agree : ∀ k, k < p → ∀ φ : Fin n,
      (colAt uA d k).testBit (ph φ) = (colAt uB d k).testBit (ph φ))
    (j0 : Nat) (differ : uA j0 ≠ uB j0)
    (K r : Nat) (dec : (Fin K → Fin n → Bool) → Bool) :
    ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
      Left001Trace L (3 * (m + K + r) + d + 3) →
      dec (fun i φ => zrow L (3 * (m + i.val) + ph φ) d) = zrow L (3 * (m + r) + 1) 1 := by
  intro hdec
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  let m := p' * r + j0
  have hmr : m + r = (p' + 1) * r + j0 := by
    show p' * r + j0 + r = (p' + 1) * r + j0
    rw [Nat.succ_mul]; omega
  let H := 3 * (m + K + r) + d + 3
  obtain ⟨LA, hLAf, hLAt⟩ := complete_near_wall (fun _ => false) (streamFromFree uA) H
  obtain ⟨LB, hLBf, hLBt⟩ := complete_near_wall (fun _ => false) (streamFromFree uB) H
  have eA := hdec LA m ⟨H, hLAf⟩ (legal_of_free LA uA H legalA hLAt)
  have eB := hdec LB m ⟨H, hLBf⟩ (legal_of_free LB uB H legalB hLBt)
  have obs : (fun (i : Fin K) (φ : Fin n) => zrow LA (3 * (m + i.val) + ph φ) d) =
      (fun (i : Fin K) (φ : Fin n) => zrow LB (3 * (m + i.val) + ph φ) d) := by
    funext i φ
    have hi := i.isLt
    rw [colAt_sound LA uA d (m + i.val) (ph φ) hd (hph φ) (fun j hj => hLAt _ (by omega)),
      colAt_sound LB uB d (m + i.val) (ph φ) hd (hph φ) (fun j hj => hLBt _ (by omega)),
      colAt_periodic uA _ hA, colAt_periodic uB _ hB]
    exact agree _ (Nat.mod_lt _ (by omega)) φ
  rw [obs] at eA
  have e := eA.symm.trans eB
  rw [hLAt _ (by omega), hLBt _ (by omega)] at e
  unfold streamFromFree at e
  rw [ite_eq_left (by omega), ite_eq_left (by omega),
    show (3 * (m + r) + 1) / 3 = m + r by omega, hmr, periodic_shift uA _ hA,
    periodic_shift uB _ hB] at e
  exact differ e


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

theorem cycFrom_add (T : Nat) (q : Nat × Nat) (a : Nat) :
    ∀ b, cycFrom T q (a + b) = cycFrom T (cycFrom T q a) b
  | 0 => rfl
  | b + 1 => by
    show cstep T (cycFrom T q (a + b)) = cstep T (cycFrom T (cycFrom T q a) b)
    rw [cycFrom_add T q a b]

theorem cyc_sound (L : Nat → Bool) (T x o H : Nat) (hT : 0 < T)
    (h : ∀ t, t < H → zrow L t 1 = x.testBit ((t + o) % T)) :
    ∀ n t, t + n < H →
      zrow L t n = (cycFrom T (0, x) n).1.testBit ((t + o) % T) ∧
      zrow L t (n + 1) = (cycFrom T (0, x) n).2.testBit ((t + o) % T) := by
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
      ((cycFrom T (0, x) n).2 ||| (cycFrom T (0, x) n).1)).testBit ((t + o) % T)
    rw [Nat.testBit_xor, Nat.testBit_or, rot1_bit T _ _ (Nat.mod_lt _ hT), Nat.mod_add_mod,
      show t + o + 1 = t + 1 + o by omega, ← next, ← s, ← r]
    exact zrow_inv L t n

/-- The free stream `(11100)^∞`. -/
def y5 (m : Nat) : Bool := decide (m % 5 < 3)

/-- One time period of the depth-one trace of `y5`. -/
def x5 : Nat := pk (streamFromFree y5) 15

theorem y5_avoids_mod :
    ∀ r : Fin 5, ∀ v ∈ words001, ¬ ∀ i, i < v.length → y5 (r.val + i) = !v.getD i false := by
  decide

theorem y5_avoids (m : Nat) (v : List Bool) (hv : v ∈ words001) :
    ¬ ∀ i, i < v.length → y5 (m + i) = !v.getD i false := by
  intro hall
  refine y5_avoids_mod ⟨m % 5, Nat.mod_lt _ (by decide)⟩ v hv fun i hi => ?_
  have e := hall i hi
  unfold y5 at e ⊢
  rw [show (m % 5 + i) % 5 = (m + i) % 5 by omega]
  exact e

theorem stream_y5 (o t : Nat) :
    streamFromFree (fun q => y5 (q + o)) t = x5.testBit ((t + 3 * o) % 15) := by
  have hlt : (t + 3 * o) % 15 < 15 := Nat.mod_lt _ (by decide)
  unfold x5
  rw [pk_bit]
  simp only [hlt, decide_true, Bool.true_and]
  simp only [streamFromFree, y5]
  rw [show (t + 3 * o) % 15 % 3 = t % 3 by omega,
    show (t + 3 * o) % 15 / 3 % 5 = (t / 3 + o) % 5 by omega]

def ckpts : List (Nat × Nat) :=
  [(19734, 23421), (2893, 16091), (9867, 28094), (17830, 24429), (21317, 14047), (8915, 28598),
   (27042, 23407), (20841, 14299), (13521, 28087), (26804, 23533), (23144, 30427), (13402, 28150),
   (11572, 31597), (6701, 14075), (5786, 32182)]

def ckpt (i : Nat) : Nat × Nat := ckpts.getD (i % 15) (0, 0)

theorem ckpt_mod (i : Nat) : ckpt (i % 15) = ckpt i := by
  unfold ckpt
  rw [Nat.mod_mod]

theorem ckpt_start : cycFrom 15 (0, x5) 142 = ckpt 0 := by
  decide +kernel

theorem ckpt_step_fin : ∀ i : Fin 15, cycFrom 15 (ckpt i.val) 143 = ckpt (i.val + 1) := by
  decide +kernel

theorem ckpt_step (i : Nat) : cycFrom 15 (ckpt i) 143 = ckpt (i + 1) := by
  rw [← ckpt_mod i,
    (ckpt_step_fin ⟨i % 15, Nat.mod_lt _ (by decide)⟩ :
      cycFrom 15 (ckpt (i % 15)) 143 = ckpt (i % 15 + 1)),
    ← ckpt_mod (i % 15 + 1), ← ckpt_mod (i + 1), show (i % 15 + 1) % 15 = (i + 1) % 15 by omega]

theorem cyc_ckpt : ∀ j, cycFrom 15 (0, x5) (142 + 143 * j) = ckpt j
  | 0 => ckpt_start
  | j + 1 => by
    rw [show 142 + 143 * (j + 1) = (142 + 143 * j) + 143 by omega, cycFrom_add, cyc_ckpt j,
      ckpt_step j]

/-- The two phases checked at the checkpoint `i`. -/
def phases143 (i : Nat) : List Nat :=
  if i % 3 = 0 then [0, 2] else if i % 3 = 1 then [0, 1] else [1, 2]

def goodPair (s : Nat) (ph : List Nat) : Bool :=
  (List.range 15).all fun t => !(ph.contains (t % 3)) || (s.testBit t == s.testBit ((t + 3) % 15))

theorem ckpt_good : ∀ i : Fin 15, goodPair (ckpt i.val).2 (phases143 i.val) = true := by
  decide +kernel

theorem good143 (j : Nat) :
    goodPair (cycFrom 15 (0, x5) (143 * (j + 1) - 1)).2 (phases143 j) = true := by
  rw [show 143 * (j + 1) - 1 = 142 + 143 * j by omega, cyc_ckpt, ← ckpt_mod,
    show phases143 j = phases143 (j % 15) by unfold phases143; rw [show j % 15 % 3 = j % 3 by omega]]
  exact ckpt_good ⟨j % 15, Nat.mod_lt _ (by decide)⟩

theorem agree_of_good (s φ₁ φ₂ : Nat) (h : goodPair s [φ₁, φ₂] = true) (t : Nat) (ht : t < 15)
    (hφ : t % 3 = φ₁ ∨ t % 3 = φ₂) : s.testBit t = s.testBit ((t + 3) % 15) := by
  have e := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  have hc : [φ₁, φ₂].contains (t % 3) = true := by
    rcases hφ with hφ | hφ <;> simp [hφ]
  rw [hc, Bool.not_true, Bool.false_or, beq_iff_eq] at e
  exact e

/-- **Common step for `y5`.** If the depth-`D` column of `y5` agrees with its shift by one triple
on the phases `φ₁, φ₂`, no two-phase decoder at depth `D` recovers the free bits on `Left001`. -/
theorem no_two_phase_decoder_of_y5 (D φ₁ φ₂ : Nat) (hD : 1 ≤ D) (h1 : φ₁ < 3) (h2 : φ₂ < 3)
    (good : goodPair (cycFrom 15 (0, x5) (D - 1)).2 [φ₁, φ₂] = true)
    (K r : Nat) (dec : (Fin K → Bool × Bool) → Bool) :
    ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
      Left001Trace L (3 * (m + K + r) + D + 3) →
      dec (fun i => (zrow L (3 * (m + i.val) + φ₁) D, zrow L (3 * (m + i.val) + φ₂) D)) =
        zrow L (3 * (m + r) + 1) 1 := by
  intro hdec
  let m := (12 - r % 5) % 5
  have hm : (m + r) % 5 = 2 := by omega
  let H := 3 * (m + K + r) + D + 3
  obtain ⟨LA, hLAf, hLAt⟩ := complete_near_wall (fun _ => false) (streamFromFree fun q => y5 (q + 0)) H
  obtain ⟨LB, hLBf, hLBt⟩ := complete_near_wall (fun _ => false) (streamFromFree fun q => y5 (q + 1)) H
  have legal : ∀ o m', ∀ v ∈ words001,
      ¬ ∀ i, i < v.length → (fun q => y5 (q + o)) (m' + i) = !v.getD i false := by
    intro o m' v hv hall
    refine y5_avoids (m' + o) v hv fun i hi => ?_
    have e := hall i hi
    rw [show m' + o + i = m' + i + o by omega]
    exact e
  have eA := hdec LA m ⟨H, hLAf⟩ (legal_of_free LA _ H (legal 0) hLAt)
  have eB := hdec LB m ⟨H, hLBf⟩ (legal_of_free LB _ H (legal 1) hLBt)
  have sA := cyc_sound LA 15 x5 (3 * 0) H (by decide) fun t ht => by rw [hLAt t ht, stream_y5]
  have sB := cyc_sound LB 15 x5 (3 * 1) H (by decide) fun t ht => by rw [hLBt t ht, stream_y5]
  have obs : ∀ (i : Fin K) (φ : Nat), (φ = φ₁ ∨ φ = φ₂) →
      zrow LA (3 * (m + i.val) + φ) D = zrow LB (3 * (m + i.val) + φ) D := by
    intro i φ hφ
    have hi := i.isLt
    have hφ3 : φ < 3 := by omega
    have a1 := (sA (D - 1) (3 * (m + i.val) + φ) (by omega)).2
    have b1 := (sB (D - 1) (3 * (m + i.val) + φ) (by omega)).2
    rw [show D - 1 + 1 = D by omega] at a1 b1
    rw [a1, b1, show (3 * (m + i.val) + φ + 3 * 0) % 15 = (3 * (m + i.val) + φ) % 15 by omega,
      show (3 * (m + i.val) + φ + 3 * 1) % 15 = ((3 * (m + i.val) + φ) % 15 + 3) % 15 by omega]
    exact agree_of_good _ φ₁ φ₂ good _ (Nat.mod_lt _ (by decide)) (by omega)
  have hobs : (fun (i : Fin K) => (zrow LA (3 * (m + i.val) + φ₁) D, zrow LA (3 * (m + i.val) + φ₂) D)) =
      (fun (i : Fin K) => (zrow LB (3 * (m + i.val) + φ₁) D, zrow LB (3 * (m + i.val) + φ₂) D)) := by
    funext i
    rw [obs i φ₁ (Or.inl rfl), obs i φ₂ (Or.inr rfl)]
  rw [hobs] at eA
  have e := eA.symm.trans eB
  rw [hLAt _ (by omega), hLBt _ (by omega)] at e
  have h0 : (m + r) % 5 < 3 := by omega
  have h1' : ¬ (m + r + 1) % 5 < 3 := by omega
  simp only [streamFromFree, y5, show (3 * (m + r) + 1) % 3 = 1 by omega,
    show (3 * (m + r) + 1) / 3 = m + r by omega, Nat.add_zero, ite_true] at e
  simp [h0, h1'] at e

/-- **At every depth `143 (j + 1)` a pair of phases has no decoder on `Left001`**: `(0, 2)` when
`j ≡ 0`, `(0, 1)` when `j ≡ 1`, `(1, 2)` when `j ≡ 2 (mod 3)`. -/
theorem no_two_phase_decoder_depth143 (j : Nat) : ∃ φ₁ φ₂ : Nat, φ₁ < φ₂ ∧ φ₂ < 3 ∧
    ∀ (K r : Nat) (dec : (Fin K → Bool × Bool) → Bool),
      ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
        Left001Trace L (3 * (m + K + r) + 143 * (j + 1) + 3) →
        dec (fun i => (zrow L (3 * (m + i.val) + φ₁) (143 * (j + 1)),
          zrow L (3 * (m + i.val) + φ₂) (143 * (j + 1)))) = zrow L (3 * (m + r) + 1) 1 := by
  have g := good143 j
  unfold phases143 at g
  by_cases h0 : j % 3 = 0
  · rw [ite_eq_left h0] at g
    exact ⟨0, 2, by decide, by decide, fun K r dec =>
      no_two_phase_decoder_of_y5 _ 0 2 (by omega) (by decide) (by decide) g K r dec⟩
  · rw [ite_eq_right h0] at g
    by_cases h1 : j % 3 = 1
    · rw [ite_eq_left h1] at g
      exact ⟨0, 1, by decide, by decide, fun K r dec =>
        no_two_phase_decoder_of_y5 _ 0 1 (by omega) (by decide) (by decide) g K r dec⟩
    · rw [ite_eq_right h1] at g
      exact ⟨1, 2, by decide, by decide, fun K r dec =>
        no_two_phase_decoder_of_y5 _ 1 2 (by omega) (by decide) (by decide) g K r dec⟩

/-- **No `(0, 2)` decoder at any depth `143 (3 k + 1)`.** -/
theorem no_phase02_decoder_depth143 (k K r : Nat) (dec : (Fin K → Bool × Bool) → Bool) :
    ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
      Left001Trace L (3 * (m + K + r) + 143 * (3 * k + 1) + 3) →
      dec (fun i => (zrow L (3 * (m + i.val)) (143 * (3 * k + 1)),
        zrow L (3 * (m + i.val) + 2) (143 * (3 * k + 1)))) = zrow L (3 * (m + r) + 1) 1 := by
  have g := good143 (3 * k)
  unfold phases143 at g
  rw [ite_eq_left (by omega)] at g
  exact no_two_phase_decoder_of_y5 _ 0 2 (by omega) (by decide) (by decide) g K r dec

/-- **No `(0, 1)` decoder at any depth `143 (3 k + 2)`.** -/
theorem no_phase01_decoder_depth143 (k K r : Nat) (dec : (Fin K → Bool × Bool) → Bool) :
    ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
      Left001Trace L (3 * (m + K + r) + 143 * (3 * k + 2) + 3) →
      dec (fun i => (zrow L (3 * (m + i.val)) (143 * (3 * k + 2)),
        zrow L (3 * (m + i.val) + 1) (143 * (3 * k + 2)))) = zrow L (3 * (m + r) + 1) 1 := by
  have g := good143 (3 * k + 1)
  unfold phases143 at g
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show 3 * k + 1 + 1 = 3 * k + 2 by omega] at g
  exact no_two_phase_decoder_of_y5 _ 0 1 (by omega) (by decide) (by decide) g K r dec

/-- **No `(1, 2)` decoder at any depth `143 (3 k + 3)`.** -/
theorem no_phase12_decoder_depth143 (k K r : Nat) (dec : (Fin K → Bool × Bool) → Bool) :
    ¬ ∀ (L : Nat → Bool) (m : Nat), (∃ W, ∀ k, W < k → L k = false) →
      Left001Trace L (3 * (m + K + r) + 143 * (3 * k + 3) + 3) →
      dec (fun i => (zrow L (3 * (m + i.val) + 1) (143 * (3 * k + 3)),
        zrow L (3 * (m + i.val) + 2) (143 * (3 * k + 3)))) = zrow L (3 * (m + r) + 1) 1 := by
  have g := good143 (3 * k + 2)
  unfold phases143 at g
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show 3 * k + 2 + 1 = 3 * k + 3 by omega] at g
  exact no_two_phase_decoder_of_y5 _ 1 2 (by omega) (by decide) (by decide) g K r dec

end Ruliology.CellularAutomata.Rule30PeriodThreeDecoderCollisions
