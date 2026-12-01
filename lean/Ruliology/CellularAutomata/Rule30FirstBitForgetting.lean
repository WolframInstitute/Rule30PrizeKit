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

end Ruliology.CellularAutomata.Rule30FirstBitForgetting
