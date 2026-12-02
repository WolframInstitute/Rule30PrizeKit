module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# The first free bit under the `011` driver

The left inverse triangle depends on its boundary at the current or a
later time. A packed certificate checks that flipping the first free
bit leaves depths 27 and 28 unchanged. The two equal columns then
propagate to every greater depth on the initial row.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FirstBitForgetting

def driver (t : Nat) : Bool := t % 3 != 0

def neighbor (u : Nat → Bool) (t : Nat) : Bool :=
  xor (xor (driver (t+1)) (driver t)) (if t%3=0 then u (t/3) else false)

def inverse (u : Nat → Bool) : Nat → Nat → Bool
  | 0 => driver
  | 1 => neighbor u
  | i+2 => fun t => xor (inverse u (i+1) (t+1)) (inverse u (i+1) t || inverse u i t)

private def pack : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, f => 2 * pack n (fun t => f (t+1)) + (f 0).toNat

private theorem pack_bits (n : Nat) (f : Nat → Bool) (t : Nat) (ht : t<n) :
    (pack n f).testBit t = f t := by
  induction n generalizing f t with
  | zero => omega
  | succ n ih =>
    cases t with
    | zero =>
      cases h : f 0 <;> simp [pack, h, Nat.testBit]
    | succ t =>
      rw [Nat.testBit_succ]
      have hd : pack (n+1) f / 2 = pack n (fun j => f (j+1)) := by
        cases h : f 0 <;> simp [pack, h] <;> omega
      rw [hd]
      exact ih _ _ (by omega)

private theorem pack_bound (n : Nat) (f : Nat → Bool) : pack n f < 2^n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun t => f (t+1))
    rw [Nat.pow_succ]
    cases h0 : f 0 <;> simp [pack, h0] <;> omega

private def packed (a b : Nat) : Nat → Nat
  | 0 => a
  | n+1 => packed b ((b >>> 1) ^^^ (a ||| b)) n


private theorem packed_matches (u : Nat → Bool) (a b k i t j : Nat)
    (ht : t+i<k)
    (ha : ∀ s, s<k → a.testBit s=inverse u j s)
    (hb : ∀ s, s<k → b.testBit s=inverse u (j+1) s) :
    (packed a b i).testBit t = inverse u (j+i) t := by
  induction i generalizing a b k t j with
  | zero => exact ha _ (by omega)
  | succ i ih =>
    simp only [packed]
    rw [show j+(i+1)=j+1+i by omega]
    apply ih b (_ ^^^ _) (k-1) t (j+1) (by omega)
    · intro s hs
      exact hb s (by omega)
    · intro s hs
      change ((b >>> 1) ^^^ (a ||| b)).testBit s =
        xor (inverse u (j+1) (s+1)) (inverse u (j+1) s || inverse u j s)
      simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
      rw [Nat.add_comm 1 s, hb _ (by omega), ha _ (by omega), hb _ (by omega)]
      cases inverse u j s <;> cases inverse u (j+1) s <;> rfl

private def sample (i m : Nat) : Bool :=
  (packed (pack (i+1) driver) (pack (i+1) (neighbor m.testBit)) i).testBit 0

private theorem sample_correct (i m : Nat) : sample i m = inverse m.testBit i 0 := by
  unfold sample
  simpa only [Nat.zero_add, inverse] using
    packed_matches m.testBit _ _ (i+1) i 0 0 (by omega) (pack_bits _ _) (pack_bits _ _)

def flipped (u : Nat → Bool) (j : Nat) : Bool :=
  if j=0 then !u j else u j

private theorem inverse_congr (u v : Nat → Bool) (i t : Nat)
    (h : ∀ s, t≤s → s<t+i → neighbor u s=neighbor v s) :
    inverse u i t=inverse v i t := by
  match i with
  | 0 => rfl
  | 1 => exact h t (Nat.le_refl _) (by omega)
  | i+2 =>
    change xor (inverse u (i+1) (t+1)) (inverse u (i+1) t || inverse u i t) =
      xor (inverse v (i+1) (t+1)) (inverse v (i+1) t || inverse v i t)
    rw [inverse_congr u v (i+1) (t+1) (fun s a b => h s (by omega) (by omega)),
      inverse_congr u v (i+1) t (fun s a b => h s a (by omega)),
      inverse_congr u v i t (fun s a b => h s a (by omega))]
termination_by i

private theorem sample_pair :
    (List.range 512).all (fun m => sample 27 m == sample 27 (m ^^^ 1)) = true ∧
    (List.range 1024).all (fun m => sample 28 m == sample 28 (m ^^^ 1)) = true := by
  decide +kernel

private theorem flip_congr (u : Nat → Bool) (i : Nat) {k : Nat} (hi : i≤3*k)
    (check : (List.range (2^k)).all (fun m => sample i m == sample i (m ^^^ 1)) = true) :
    inverse u i 0=inverse (flipped u) i 0 := by
  let m := pack k u
  have hm := pack_bound k u
  have h := List.all_eq_true.mp check m (List.mem_range.mpr hm)
  simp only [beq_iff_eq] at h
  rw [sample_correct, sample_correct] at h
  have h1 : inverse u i 0 = inverse m.testBit i 0 := by
    apply inverse_congr
    intro s _ hs
    have hs' : s/3<k := by omega
    unfold neighbor
    rw [pack_bits k u (s/3) hs']
  have h2 : inverse (flipped u) i 0 = inverse (m ^^^ 1).testBit i 0 := by
    apply inverse_congr
    intro s _ hs
    have hs' : s/3<k := by omega
    unfold neighbor
    rw [Nat.testBit_xor, pack_bits k u (s/3) hs']
    by_cases hz : s/3=0
    · rw [hz]
      simp [flipped]
    · have hb : (1 : Nat).testBit (s/3)=false := by
        exact Nat.testBit_lt_two_pow (by
          obtain ⟨j,hj⟩ : ∃ j, s/3=j+1 := ⟨s/3-1, by omega⟩
          rw [hj, Nat.pow_succ]
          have := Nat.two_pow_pos j
          omega)
      simp [flipped, hz, hb]
  exact h1.trans (h.trans h2.symm)

theorem forget_first_bit (u : Nat → Bool) (d : Nat) (hd : 27≤d) :
    inverse u d 0 = inverse (flipped u) d 0 := by
  have late (i : Nat) : inverse u i 1 = inverse (flipped u) i 1 := by
    apply inverse_congr
    intro s hs _
    by_cases h : s%3=0
    · have hn : s/3≠0 := by omega
      simp [neighbor, h, flipped, hn]
    · simp [neighbor, h]
  have base27 := flip_congr u 27 (k:=9) (by decide) sample_pair.1
  have base28 := flip_congr u 28 (k:=10) (by decide) sample_pair.2
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h27 : d=27
    · subst d
      exact base27
    by_cases h28 : d=28
    · subst d
      exact base28
    obtain ⟨j,rfl⟩ : ∃ j, d=j+2 := ⟨d-2, by omega⟩
    change xor (inverse u (j+1) 1) (inverse u (j+1) 0 || inverse u j 0) =
      xor (inverse (flipped u) (j+1) 1) (inverse (flipped u) (j+1) 0 || inverse (flipped u) j 0)
    rw [late, ih (j+1) (by omega) (by omega), ih j (by omega) (by omega)]

/-! ## Complete `01^(P - 1)` first-bit forgetting classification (`P >= 2`), sharp thresholds, and shift-iterated prefix forgetting -/

/-- Period-`P` driver `01^(P - 1)`: `false` on multiples of `P` and `true` otherwise. -/
def driverP (P t : Nat) : Bool := t % P != 0

/-- Coupled neighbor column under `driverP P` with free stream `u` injected at multiples of `P`. -/
def neighborP (P : Nat) (u : Nat -> Bool) (t : Nat) : Bool :=
  xor (xor (driverP P (t + 1)) (driverP P t)) (if t % P = 0 then u (t / P) else false)

/-- Leftward sideways Rule 30 inverse under `driverP P`. -/
def inverseP (P : Nat) (u : Nat -> Bool) : Nat -> Nat -> Bool
  | 0 => driverP P
  | 1 => neighborP P u
  | i + 2 => fun t => xor (inverseP P u (i + 1) (t + 1)) (inverseP P u (i + 1) t || inverseP P u i t)

/-- `ForgetsFirstBit P`: beyond some uniform depth `D`, flipping `u 0` leaves the initial row
`t = 0` of `inverseP P` unchanged for every stream `u : Nat -> Bool`. -/
def ForgetsFirstBit (P : Nat) : Prop :=
  exists D, forall u d, D ≤ d -> inverseP P u d 0 = inverseP P (flipped u) d 0

/-- **Agreement at `P = 3` (`inverseP_three_eq`):** `inverseP 3` coincides with `inverse`. -/
theorem inverseP_three_eq (u : Nat -> Bool) : forall d t, inverseP 3 u d t = inverse u d t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      rcases d with _ | _ | i
      · intro _; rfl
      · intro _; rfl
      · intro t
        change xor (inverseP 3 u (i + 1) (t + 1)) (inverseP 3 u (i + 1) t || inverseP 3 u i t) =
          xor (inverse u (i + 1) (t + 1)) (inverse u (i + 1) t || inverse u i t)
        rw [ih (i + 1) (by omega) (t + 1), ih (i + 1) (by omega) t, ih i (by omega) t]

private theorem late_eq_P {P : Nat} (hP : 1 ≤ P) (u : Nat -> Bool) :
    forall d t, 1 ≤ t -> inverseP P (flipped u) d t = inverseP P u d t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      rcases d with _ | _ | i
      · intro _ _; rfl
      · intro t ht
        unfold inverseP neighborP
        by_cases hm : t % P = 0
        · have hdiv : t / P ≠ 0 := by
            intro h0
            have hlt : t < P := (Nat.div_eq_zero_iff_lt (by omega)).mp h0
            have hmod : t % P = t := Nat.mod_eq_of_lt hlt
            omega
          simp [hm, flipped, hdiv]
        · simp [hm]
      · intro t ht
        change xor (inverseP P (flipped u) (i + 1) (t + 1))
            (inverseP P (flipped u) (i + 1) t || inverseP P (flipped u) i t) =
          xor (inverseP P u (i + 1) (t + 1)) (inverseP P u (i + 1) t || inverseP P u i t)
        rw [ih (i + 1) (by omega) (t + 1) (by omega),
            ih (i + 1) (by omega) t ht, ih i (by omega) t ht]

/-! ### 1. Sharpness at `d = 26`, all-time forgetting, and shift-iterated prefix forgetting for `P = 3` -/

private def packP : Nat -> (Nat -> Bool) -> Nat
  | 0, _ => 0
  | n + 1, f => 2 * packP n (fun t => f (t + 1)) + (f 0).toNat

private theorem packP_bits (n : Nat) (f : Nat -> Bool) (t : Nat) (ht : t < n) :
    (packP n f).testBit t = f t := by
  induction n generalizing f t with
  | zero => omega
  | succ n ih =>
      cases t with
      | zero => cases h : f 0 <;> simp [packP, h, Nat.testBit]
      | succ t =>
          rw [Nat.testBit_succ]
          have hd : packP (n + 1) f / 2 = packP n (fun j => f (j + 1)) := by
            cases h : f 0 <;> simp [packP, h] <;> omega
          rw [hd]
          exact ih _ _ (by omega)

private def stepPackP (a b : Nat) : Nat -> Nat
  | 0 => a
  | n + 1 => stepPackP b ((b >>> 1) ^^^ (a ||| b)) n

private theorem stepPackP_matches (P : Nat) (u : Nat -> Bool) (a b k i t j : Nat)
    (ht : t + i < k)
    (ha : forall s, s < k -> a.testBit s = inverseP P u j s)
    (hb : forall s, s < k -> b.testBit s = inverseP P u (j + 1) s) :
    (stepPackP a b i).testBit t = inverseP P u (j + i) t := by
  induction i generalizing a b k t j with
  | zero => exact ha _ (by omega)
  | succ i ih =>
      simp only [stepPackP]
      rw [show j + (i + 1) = j + 1 + i by omega]
      apply ih b ((b >>> 1) ^^^ (a ||| b)) (k - 1) t (j + 1) (by omega)
      · intro s hs; exact hb _ (by omega)
      · intro s hs
        change ((b >>> 1) ^^^ (a ||| b)).testBit s =
          xor (inverseP P u (j + 1) (s + 1)) (inverseP P u (j + 1) s || inverseP P u j s)
        simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight]
        rw [Nat.add_comm 1 s, hb _ (by omega), ha _ (by omega), hb _ (by omega)]
        cases inverseP P u j s <;> cases inverseP P u (j + 1) s <;> rfl

private def evalInvP (P : Nat) (u : Nat -> Bool) (d t : Nat) : Bool :=
  (stepPackP (packP (d + t + 1) (driverP P)) (packP (d + t + 1) (neighborP P u)) d).testBit t

private theorem evalInvP_eq (P : Nat) (u : Nat -> Bool) (d t : Nat) :
    evalInvP P u d t = inverseP P u d t := by
  unfold evalInvP
  simpa only [Nat.zero_add, inverseP] using
    stepPackP_matches P u _ _ (d + t + 1) d t 0 (by omega) (packP_bits _ _) (packP_bits _ _)

/-- **Sharpness of Depth `27` for `011` (`forget_first_bit_sharp_26`):** at depth `26`, the finite
stream `(272 : Nat).testBit` (`u 4 = true, u 8 = true`, shifted onto `j = 4, 8`) witnesses
`inverse u 26 0 != inverse (flipped u) 26 0`. -/
theorem forget_first_bit_sharp_26 :
    inverse (272 : Nat).testBit 26 0 ≠ inverse (flipped (272 : Nat).testBit) 26 0 := by
  rw [← inverseP_three_eq, ← inverseP_three_eq, ← evalInvP_eq, ← evalInvP_eq]
  decide +kernel

/-- **All-Time First-Bit Forgetting (`forget_first_bit_all_time`):** for `d >= 27`, `inverse u d t`
is independent of `u 0` at **every** tick `t : Nat`, not only `t = 0`. -/
theorem forget_first_bit_all_time (u : Nat -> Bool) {d : Nat} (hd : 27 ≤ d) (t : Nat) :
    inverse u d t = inverse (flipped u) d t := by
  cases t with
  | zero => exact forget_first_bit u d hd
  | succ k =>
      rw [← inverseP_three_eq, ← inverseP_three_eq]
      exact (late_eq_P (by decide) u d (k + 1) (by omega)).symm

/-- **Period-`3` Shift Equivariance (`inverse_shift_three`):** advancing time by `3` shifts the
free gate-bit stream `u` by `1`. -/
theorem inverse_shift_three (u : Nat -> Bool) : forall d t,
    inverse u d (t + 3) = inverse (fun j => u (j + 1)) d t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      rcases d with _ | _ | i
      · intro t
        change ((t + 3) % 3 != 0) = (t % 3 != 0)
        rw [Nat.add_mod_right]
      · intro t
        unfold inverse neighbor driver
        have h1 : (t + 3 + 1) % 3 = (t + 1) % 3 := by omega
        have h2 : (t + 3) % 3 = t % 3 := by omega
        have h3 : (t + 3) / 3 = t / 3 + 1 := Nat.add_div_right t (by decide)
        rw [h1, h2, h3]
      · intro t
        change xor (inverse u (i + 1) (t + 3 + 1)) (inverse u (i + 1) (t + 3) || inverse u i (t + 3)) =
          xor (inverse (fun j => u (j + 1)) (i + 1) (t + 1))
            (inverse (fun j => u (j + 1)) (i + 1) t || inverse (fun j => u (j + 1)) i t)
        rw [show t + 3 + 1 = (t + 1) + 3 by omega,
            ih (i + 1) (by omega) (t + 1), ih (i + 1) (by omega) t, ih i (by omega) t]

/-- **Shift-Iterated Prefix Forgetting (`forget_prefix_after_shift`):** once `27 <= d` and
`3 * r <= t`, `inverse u d t` forgets the entire prefix `u 0, ..., u r` and depends only on
`u j` for `j > r`. -/
theorem forget_prefix_after_shift (u v : Nat -> Bool) (r : Nat) {d t : Nat}
    (hd : 27 ≤ d) (ht : 3 * r ≤ t) (hag : forall j, r < j -> u j = v j) :
    inverse u d t = inverse v d t := by
  induction r generalizing u v t with
  | zero =>
      by_cases h0 : u 0 = v 0
      · have heq : u = v := funext fun j => by
          cases j with
          | zero => exact h0
          | succ m => exact hag (m + 1) (by omega)
        rw [heq]
      · have hv : v = flipped u := funext fun j => by
          cases j with
          | zero =>
              unfold flipped; simp only [ite_true]
              revert h0; cases u 0 <;> cases v 0 <;> decide
          | succ m =>
              unfold flipped; simp only [Nat.succ_ne_zero, ite_false]
              exact (hag (m + 1) (by omega)).symm
        rw [hv]
        exact forget_first_bit_all_time u hd t
  | succ r ih =>
      obtain ⟨t0, rfl⟩ : exists t0, t = t0 + 3 := ⟨t - 3, by omega⟩
      rw [inverse_shift_three u d t0, inverse_shift_three v d t0]
      exact ih (fun j => u (j + 1)) (fun j => v (j + 1)) (by omega) (fun j hj => hag (j + 1) (by omega))

/-! ### 2. Spatial period-`7` difference waves refuting `ForgetsFirstBit 2` and `ForgetsFirstBit 4` -/

private theorem inverseP_per4_tail {P : Nat}
    (hdrv : forall t, driverP P (t + 4) = driverP P t)
    {u : Nat -> Bool} (hnb : forall t, 1 ≤ t -> neighborP P u (t + 4) = neighborP P u t) :
    forall d t, 1 ≤ t -> inverseP P u d (t + 4) = inverseP P u d t := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
      rcases d with _ | _ | i
      · intro t _; exact hdrv t
      · intro t ht; exact hnb t ht
      · intro t ht
        change xor (inverseP P u (i + 1) (t + 4 + 1)) (inverseP P u (i + 1) (t + 4) || inverseP P u i (t + 4)) =
          xor (inverseP P u (i + 1) (t + 1)) (inverseP P u (i + 1) t || inverseP P u i t)
        rw [show t + 4 + 1 = (t + 1) + 4 by omega,
            ih (i + 1) (by omega) (t + 1) (by omega),
            ih (i + 1) (by omega) t ht, ih i (by omega) t ht]

private def SliceEq (P : Nat) (u : Nat -> Bool) (i j : Nat) : Prop :=
  inverseP P u i 1 = inverseP P u j 1 ∧
  inverseP P u i 2 = inverseP P u j 2 ∧
  inverseP P u i 3 = inverseP P u j 3 ∧
  inverseP P u i 4 = inverseP P u j 4 ∧
  inverseP P u i 0 = inverseP P u j 0 ∧
  inverseP P (flipped u) i 0 = inverseP P (flipped u) j 0

private def sliceEqBool (P : Nat) (u : Nat -> Bool) (i j : Nat) : Bool :=
  (evalInvP P u i 1 == evalInvP P u j 1) &&
  (evalInvP P u i 2 == evalInvP P u j 2) &&
  (evalInvP P u i 3 == evalInvP P u j 3) &&
  (evalInvP P u i 4 == evalInvP P u j 4) &&
  (evalInvP P u i 0 == evalInvP P u j 0) &&
  (evalInvP P (flipped u) i 0 == evalInvP P (flipped u) j 0)

private theorem sliceEq_of_bool {P : Nat} {u : Nat -> Bool} {i j : Nat}
    (hb : sliceEqBool P u i j = true) : SliceEq P u i j := by
  unfold sliceEqBool at hb
  simp only [Bool.and_eq_true, beq_iff_eq, evalInvP_eq] at hb
  rcases hb with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem sliceEq_step {P : Nat} (hP : 1 ≤ P)
    (hdrv : forall t, driverP P (t + 4) = driverP P t)
    {u : Nat -> Bool} (hnb : forall t, 1 ≤ t -> neighborP P u (t + 4) = neighborP P u t)
    {i j : Nat} (h0 : SliceEq P u i j) (h1 : SliceEq P u (i + 1) (j + 1)) :
    SliceEq P u (i + 2) (j + 2) := by
  have hper := inverseP_per4_tail hdrv hnb
  have hlate := late_eq_P hP u
  rcases h0 with ⟨a1, a2, a3, a4, a0, af0⟩
  rcases h1 with ⟨b1, b2, b3, b4, b0, bf0⟩
  have b5 : inverseP P u (i + 1) 5 = inverseP P u (j + 1) 5 := by
    rw [show (5 : Nat) = 1 + 4 from rfl, hper (i + 1) 1 (by decide), hper (j + 1) 1 (by decide), b1]
  have bf1 : inverseP P (flipped u) (i + 1) 1 = inverseP P (flipped u) (j + 1) 1 := by
    rw [hlate (i + 1) 1 (by decide), hlate (j + 1) 1 (by decide), b1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change xor (inverseP P u (i + 1) 2) (inverseP P u (i + 1) 1 || inverseP P u i 1) = _; rw [b2, b1, a1]; rfl
  · change xor (inverseP P u (i + 1) 3) (inverseP P u (i + 1) 2 || inverseP P u i 2) = _; rw [b3, b2, a2]; rfl
  · change xor (inverseP P u (i + 1) 4) (inverseP P u (i + 1) 3 || inverseP P u i 3) = _; rw [b4, b3, a3]; rfl
  · change xor (inverseP P u (i + 1) 5) (inverseP P u (i + 1) 4 || inverseP P u i 4) = _; rw [b5, b4, a4]; rfl
  · change xor (inverseP P u (i + 1) 1) (inverseP P u (i + 1) 0 || inverseP P u i 0) = _; rw [b1, b0, a0]; rfl
  · change xor (inverseP P (flipped u) (i + 1) 1)
        (inverseP P (flipped u) (i + 1) 0 || inverseP P (flipped u) i 0) = _
    rw [bf1, bf0, af0]; rfl

private theorem sliceEq_period7 {P : Nat} (hP : 1 ≤ P)
    (hdrv : forall t, driverP P (t + 4) = driverP P t)
    {u : Nat -> Bool} (hnb : forall t, 1 ≤ t -> neighborP P u (t + 4) = neighborP P u t)
    {d0 : Nat} (hb0 : SliceEq P u d0 (d0 + 7)) (hb1 : SliceEq P u (d0 + 1) (d0 + 8)) :
    forall m, SliceEq P u (d0 + m) (d0 + m + 7) := by
  have pair : forall m, SliceEq P u (d0 + m) (d0 + m + 7) ∧ SliceEq P u (d0 + m + 1) (d0 + m + 8) := by
    intro m
    induction m with
    | zero => simpa using ⟨hb0, hb1⟩
    | succ m ih =>
        refine ⟨ih.2, ?_⟩
        have hst := sliceEq_step hP hdrv hnb ih.1 ih.2
        simpa [Nat.add_assoc] using hst
  exact fun m => (pair m).1

/-- Alternating stream `uAlt j := decide (j % 2 = 1)` witnessing non-forgetting at `P = 2`. -/
def uAlt (j : Nat) : Bool := decide (j % 2 = 1)

/-- All-false stream `uZero _ := false` witnessing non-forgetting at `P = 4`. -/
def uZero (_ : Nat) : Bool := false

/-- **Failure of First-Bit Forgetting at `P = 2` (`not_forgetsFirstBit_two`):** on `uAlt`,
flipping `uAlt 0` complements `inverseP 2` at every depth `7 * k + 4` (`k : Nat`). -/
theorem not_forgetsFirstBit_two :
    (forall k, inverseP 2 uAlt (7 * k + 4) 0 ≠ inverseP 2 (flipped uAlt) (7 * k + 4) 0) ∧
    ¬ ForgetsFirstBit 2 := by
  have hdrv : forall t, driverP 2 (t + 4) = driverP 2 t := fun t => by
    unfold driverP; rw [show (t + 4) % 2 = t % 2 by omega]
  have hnb : forall t, 1 ≤ t -> neighborP 2 uAlt (t + 4) = neighborP 2 uAlt t := fun t _ => by
    unfold neighborP driverP uAlt
    have h1 : (t + 4 + 1) % 2 = (t + 1) % 2 := by omega
    have h2 : (t + 4) % 2 = t % 2 := by omega
    have h3 : ((t + 4) / 2) % 2 = (t / 2) % 2 := by omega
    rw [h1, h2, h3]
  have hb0 : SliceEq 2 uAlt 4 11 := sliceEq_of_bool (by decide +kernel)
  have hb1 : SliceEq 2 uAlt 5 12 := sliceEq_of_bool (by decide +kernel)
  have hstep7 := sliceEq_period7 (by decide) hdrv hnb (d0 := 4) hb0 hb1
  have hmul : forall k, SliceEq 2 uAlt 4 (7 * k + 4) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
        have hs := hstep7 (7 * k)
        rw [show 4 + 7 * k = 7 * k + 4 by omega,
            show 7 * k + 4 + 7 = 7 * (k + 1) + 4 by omega] at hs
        exact ⟨ih.1.trans hs.1, ih.2.1.trans hs.2.1, ih.2.2.1.trans hs.2.2.1,
               ih.2.2.2.1.trans hs.2.2.2.1, ih.2.2.2.2.1.trans hs.2.2.2.2.1,
               ih.2.2.2.2.2.trans hs.2.2.2.2.2⟩
  have hbase4 : inverseP 2 uAlt 4 0 ≠ inverseP 2 (flipped uAlt) 4 0 := by
    rw [← evalInvP_eq, ← evalInvP_eq]; decide +kernel
  have hall : forall k, inverseP 2 uAlt (7 * k + 4) 0 ≠ inverseP 2 (flipped uAlt) (7 * k + 4) 0 := by
    intro k
    have hm := hmul k
    rw [← hm.2.2.2.2.1, ← hm.2.2.2.2.2]
    exact hbase4
  refine ⟨hall, ?_⟩
  rintro ⟨D, hD⟩
  exact hall D (hD uAlt (7 * D + 4) (by omega))

/-- **Failure of First-Bit Forgetting at `P = 4` (`not_forgetsFirstBit_four`):** on `uZero`,
flipping `uZero 0` complements `inverseP 4` at every depth `7 * k + 1` (`k : Nat`). -/
theorem not_forgetsFirstBit_four :
    (forall k, inverseP 4 uZero (7 * k + 1) 0 ≠ inverseP 4 (flipped uZero) (7 * k + 1) 0) ∧
    ¬ ForgetsFirstBit 4 := by
  have hdrv : forall t, driverP 4 (t + 4) = driverP 4 t := fun t => by
    unfold driverP; rw [Nat.add_mod_right]
  have hnb : forall t, 1 ≤ t -> neighborP 4 uZero (t + 4) = neighborP 4 uZero t := fun t _ => by
    unfold neighborP driverP uZero
    have h1 : (t + 4 + 1) % 4 = (t + 1) % 4 := by omega
    have h2 : (t + 4) % 4 = t % 4 := by omega
    rw [h1, h2]
  have hb0 : SliceEq 4 uZero 0 7 := sliceEq_of_bool (by decide +kernel)
  have hb1 : SliceEq 4 uZero 1 8 := sliceEq_of_bool (by decide +kernel)
  have hstep7 := sliceEq_period7 (by decide) hdrv hnb (d0 := 0) hb0 hb1
  have hmul : forall k, SliceEq 4 uZero 1 (7 * k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ k ih =>
        have hs := hstep7 (7 * k + 1)
        rw [Nat.zero_add, show 7 * k + 1 + 7 = 7 * (k + 1) + 1 by omega] at hs
        exact ⟨ih.1.trans hs.1, ih.2.1.trans hs.2.1, ih.2.2.1.trans hs.2.2.1,
               ih.2.2.2.1.trans hs.2.2.2.1, ih.2.2.2.2.1.trans hs.2.2.2.2.1,
               ih.2.2.2.2.2.trans hs.2.2.2.2.2⟩
  have hbase1 : inverseP 4 uZero 1 0 ≠ inverseP 4 (flipped uZero) 1 0 := by
    rw [← evalInvP_eq, ← evalInvP_eq]; decide +kernel
  have hall : forall k, inverseP 4 uZero (7 * k + 1) 0 ≠ inverseP 4 (flipped uZero) (7 * k + 1) 0 := by
    intro k
    have hm := hmul k
    rw [← hm.2.2.2.2.1, ← hm.2.2.2.2.2]
    exact hbase1
  refine ⟨hall, ?_⟩
  rintro ⟨D, hD⟩
  exact hall D (hD uZero (7 * D + 1) (by omega))

/-! ### 3. Universal sharp depth-`4` forgetting for all `P >= 5` and master `P >= 2` classification -/

/-- **Sharp Universal Depth-`4` First-Bit Forgetting for All `P >= 5` (`forget_first_bit_ge_five_sharp`):**
for every `P >= 5` and every stream `u`, flipping `u 0` complements `inverseP P u d 0` at
`d = 1, 2, 3`, whereas `inverseP P u d t = inverseP P (flipped u) d t` for all `d >= 4` and `t : Nat`. -/
theorem forget_first_bit_ge_five_sharp {P : Nat} (hP : 5 ≤ P) (u : Nat -> Bool) :
    inverseP P u 1 0 = !inverseP P (flipped u) 1 0 ∧
    inverseP P u 2 0 = !inverseP P (flipped u) 2 0 ∧
    inverseP P u 3 0 = !inverseP P (flipped u) 3 0 ∧
    (forall d t, 4 ≤ d -> inverseP P u d t = inverseP P (flipped u) d t) := by
  have hd0 : driverP P 0 = false := by unfold driverP; simp
  have hd_pos : forall s, 1 ≤ s -> s < P -> driverP P s = true := fun s hs1 hsp => by
    unfold driverP; rw [Nat.mod_eq_of_lt hsp]; simp [show s ≠ 0 by omega]
  have hnb0 : forall v : Nat -> Bool, neighborP P v 0 = !v 0 := fun v => by
    unfold neighborP
    rw [hd_pos 1 (by omega) (by omega), hd0]
    simp
  have hnb_pos : forall v : Nat -> Bool, forall s, 1 ≤ s -> s ≤ 3 -> neighborP P v s = false := fun v s hs1 hs3 => by
    unfold neighborP
    rw [hd_pos (s + 1) (by omega) (by omega), hd_pos s hs1 (by omega)]
    have hm : s % P ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [hm]
  have hc1_0 : forall v : Nat -> Bool, inverseP P v 1 0 = !v 0 := hnb0
  have hc2_0 : forall v : Nat -> Bool, inverseP P v 2 0 = !v 0 := fun v => by
    change xor (neighborP P v 1) (neighborP P v 0 || driverP P 0) = !v 0
    rw [hnb_pos v 1 (by omega) (by omega), hnb0 v, hd0]
    cases v 0 <;> rfl
  have hc2_1 : forall v : Nat -> Bool, inverseP P v 2 1 = true := fun v => by
    change xor (neighborP P v 2) (neighborP P v 1 || driverP P 1) = true
    rw [hnb_pos v 2 (by omega) (by omega), hnb_pos v 1 (by omega) (by omega), hd_pos 1 (by omega) (by omega)]
    rfl
  have hc2_2 : forall v : Nat -> Bool, inverseP P v 2 2 = true := fun v => by
    change xor (neighborP P v 3) (neighborP P v 2 || driverP P 2) = true
    rw [hnb_pos v 3 (by omega) (by omega), hnb_pos v 2 (by omega) (by omega), hd_pos 2 (by omega) (by omega)]
    rfl
  have hc3_0 : forall v : Nat -> Bool, inverseP P v 3 0 = v 0 := fun v => by
    change xor (inverseP P v 2 1) (inverseP P v 2 0 || inverseP P v 1 0) = v 0
    rw [hc2_1 v, hc2_0 v, hc1_0 v]
    cases v 0 <;> rfl
  have hc3_1 : forall v : Nat -> Bool, inverseP P v 3 1 = false := fun v => by
    change xor (inverseP P v 2 2) (inverseP P v 2 1 || inverseP P v 1 1) = false
    rw [hc2_2 v, hc2_1 v]; rfl
  have hc4_0 : forall v : Nat -> Bool, inverseP P v 4 0 = true := fun v => by
    change xor (inverseP P v 3 1) (inverseP P v 3 0 || inverseP P v 2 0) = true
    rw [hc3_1 v, hc3_0 v, hc2_0 v]
    cases v 0 <;> rfl
  have hc5_0 : inverseP P u 5 0 = inverseP P (flipped u) 5 0 := by
    change xor (inverseP P u 4 1) (inverseP P u 4 0 || inverseP P u 3 0) =
      xor (inverseP P (flipped u) 4 1) (inverseP P (flipped u) 4 0 || inverseP P (flipped u) 3 0)
    rw [hc4_0 u, hc4_0 (flipped u), Bool.true_or, Bool.true_or,
        (late_eq_P (by omega) u 4 1 (by omega)).symm]
  have hge4_0 : forall d, 4 ≤ d -> inverseP P u d 0 = inverseP P (flipped u) d 0 := by
    intro d hd
    induction d using Nat.strongRecOn with
    | ind d ih =>
        by_cases h4 : d = 4
        · subst h4; rw [hc4_0 u, hc4_0 (flipped u)]
        by_cases h5 : d = 5
        · subst h5; exact hc5_0
        obtain ⟨k, rfl⟩ : exists k, d = k + 2 := ⟨d - 2, by omega⟩
        change xor (inverseP P u (k + 1) 1) (inverseP P u (k + 1) 0 || inverseP P u k 0) =
          xor (inverseP P (flipped u) (k + 1) 1) (inverseP P (flipped u) (k + 1) 0 || inverseP P (flipped u) k 0)
        rw [(late_eq_P (by omega) u (k + 1) 1 (by omega)).symm,
            ih (k + 1) (by omega) (by omega), ih k (by omega) (by omega)]
  refine ⟨?_, ?_, ?_, fun d t hd => ?_⟩
  · rw [hc1_0 u, hc1_0 (flipped u)]; unfold flipped; simp
  · rw [hc2_0 u, hc2_0 (flipped u)]; unfold flipped; simp
  · rw [hc3_0 u, hc3_0 (flipped u)]; unfold flipped; simp
  · cases t with
    | zero => exact hge4_0 d hd
    | succ s => exact (late_eq_P (by omega) u d (s + 1) (by omega)).symm

/-- **Complete Classification of First-Bit Forgetting Across `01^(P - 1)` (`forgetsFirstBit_iff`):**
for every period `P >= 2`, `ForgetsFirstBit P` holds if and only if `P = 3` or `5 <= P`. -/
theorem forgetsFirstBit_iff {P : Nat} (hP : 2 ≤ P) :
    ForgetsFirstBit P ↔ (P = 3 ∨ 5 ≤ P) := by
  constructor
  · intro hf
    by_cases h2 : P = 2
    · subst h2; exact absurd hf not_forgetsFirstBit_two.2
    by_cases h3 : P = 3
    · exact Or.inl h3
    by_cases h4 : P = 4
    · subst h4; exact absurd hf not_forgetsFirstBit_four.2
    exact Or.inr (by omega)
  · rintro (rfl | h5)
    · refine ⟨27, fun u d hd => ?_⟩
      rw [inverseP_three_eq, inverseP_three_eq]
      exact forget_first_bit u d hd
    · exact ⟨4, fun u d hd => (forget_first_bit_ge_five_sharp h5 u).2.2.2 d 0 hd⟩

end Ruliology.CellularAutomata.Rule30FirstBitForgetting
