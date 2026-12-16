module

public import Rule30Equivalents.RowlandMismatch

/-!
# Rule 30: a uniform exclusion for black tails and separated finite rows

For every positive shift n and any natural x, at most 16 out of 32 consecutive
ages t can put x + 2^n * orbit 1 t on the singleton cycle modulo 2^(n+8).
The addend x is unrestricted. The first three bits give at most two classes.
The next five give at most eight extensions per class by the closing law.

A common final time transfers this to a moving lower part and a fixed upper
part before contact. In particular, at most 16 of the corresponding rays with
a black tail can belong to K. These rays are precisely the possible infinite
predecessors of finite rows. No solution of Rowland's conjecture is claimed.
-/

@[expose] public section
namespace Rule30Equivalents.RowlandBlackTail
open TFunction TFunctionCycles RowlandConjecture Odometer
open Ruliology.CellularAutomata
open RowlandMismatch (P positive seen same returns ratio)

variable {n x : ℕ}

/-- A set of indices giving distinct residues on n+5 bits, with
at most two classes on n bits, has size at most 16. The function c
specifies the two classes. -/
theorem two_classes (hn : 4 ≤ n) (S : Finset ℕ) (z c : ℕ → ℕ)
    (small : ∀ i ∈ S, c i < 2)
    (low : ∀ i ∈ S, ∀ j ∈ S, c i = c j → z i % 2^n = z j % 2^n)
    (distinct : ∀ i ∈ S, ∀ j ∈ S, z i % 2^(n+5) = z j % 2^(n+5) → i = j)
    (pass : ∀ i ∈ S, seen (n+5) (z i)) : S.card ≤ 16 := by
  classical
  have witness (i : ℕ) : ∃ t, t < P (n+5) ∧
      (i ∈ S → orbit 1 t % 2^(n+5) = z i % 2^(n+5)) := by
    by_cases hi : i ∈ S
    · obtain ⟨s,h⟩ := pass i hi
      exact ⟨s % P (n+5), Nat.mod_lt _ (positive _),
        fun _ => (orbit_mod_period (returns _) s).symm.trans h⟩
    · exact ⟨0,positive _,fun h => (hi h).elim⟩
  choose w hw using witness
  have card : S.card ≤ ((Finset.range 2) ×ˢ (Finset.range 8)).card := by
    apply Finset.card_le_card_of_injOn (fun i => (c i, w i / P n))
    · intro i hi
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (small i hi),
        Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (positive n)).mpr
          ((hw i).1.trans_le (ratio hn)))⟩
    · intro i hi j hj e
      obtain ⟨ec,ed⟩ := Prod.mk.inj e
      have l := (hw i).2 hi
      have r := (hw j).2 hj
      have m : w i % P n = w j % P n := same
        (((mod_two_pow_of_le (by omega : n ≤ n+5) l).trans (low i hi j hj ec)).trans
          (mod_two_pow_of_le (by omega : n ≤ n+5) r).symm)
      have eq : w i = w j :=
        (Nat.div_add_mod _ _).symm.trans (by rw [ed,m,Nat.div_add_mod])
      apply distinct i hi j hj
      exact l.symm.trans (by rw [eq]; exact r)
  simpa using card

/-- For any positive shift and arbitrary low addend, at most 16 of
32 consecutive upper ages pass the n+8 bit test. Carries are allowed. -/
theorem sixteen_of_thirtytwo (hn : 1 ≤ n) (a : ℕ) (S : Finset ℕ)
    (window : ∀ t ∈ S, a ≤ t ∧ t < a+32)
    (pass : ∀ t ∈ S, seen (n+8) (x+2^n*orbit 1 t)) : S.card ≤ 16 := by
  have p : P 3 = 2 := by decide +kernel
  have q : P 8 = 32 := by decide +kernel
  apply two_classes (n:=n+3) (by omega) S (fun t => x+2^n*orbit 1 t) (fun t => t%2)
    (fun t _ => Nat.mod_lt _ (by decide)) _ _ pass
  · intro i _ j _ he
    have h : orbit 1 i ≡ orbit 1 j [MOD 2^3] := by
      change orbit 1 i % 2^3 = orbit 1 j % 2^3
      rw [orbit_mod_period (returns 3) i,orbit_mod_period (returns 3) j,p,he]
    rw [pow_add]
    exact (h.mul_left' (2^n)).add_left x
  · intro i hi j hj he
    change (x+2^n*orbit 1 i) ≡ (x+2^n*orbit 1 j) [MOD 2^(n+8)] at he
    rw [pow_add] at he
    have h := same (Nat.ModEq.mul_left_cancel' (by positivity : 2^n ≠ 0)
      (Nat.ModEq.add_left_cancel' x he))
    rw [q] at h
    obtain ⟨l,r⟩ := window i hi
    obtain ⟨u,v⟩ := window j hj
    omega


/-- The two parts move separately for one tick when the lower
    part, including its two new places, fits below the cut. -/
theorem disjoint_step (a b : ℕ) (fit : 4*a < 2^n) :
    Phi (a+2^n*b) = Phi a + 2^n*Phi b := by
  have ha : a < 2^n := by omega
  have hb : 2*a < 2^n := by omega
  have low : Phi a < 2^n := Nat.xor_lt_two_pow ha (Nat.or_lt_two_pow hb fit)
  have r : Phi (a+2^n*b) % 2^n = Phi a :=
    (Phi_mod (by simp [Nat.add_mod] : (a+2^n*b)%2^n = a%2^n)).trans (Nat.mod_eq_of_lt low)
  have h (k : ℕ) (hk : k*a < 2^n) :
      k*(a+2^n*b)/2^n = k*b := by
    rw [Nat.mul_add, ← Nat.mul_assoc k, Nat.mul_comm k (2^n), Nat.mul_assoc,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hk, zero_add]
  have q : Phi (a+2^n*b) / 2^n = Phi b := by
    unfold Phi
    rw [Nat.xor_div_two_pow,Nat.or_div_two_pow,h 2 hb,h 4 fit,
        Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha,zero_add]
  exact (Nat.mod_add_div _ (2^n)).symm.trans (by rw [r,q])

/-- Ages for an independently aged singleton over any evolving lower part.
    Only require that the two parts have yet to interact. -/
theorem separated_bound (hn : 1 ≤ n) (a b T : ℕ) (S : Finset ℕ)
    (fit : ∀ i < T, 4 * orbit a i < 2^n)
    (window : ∀ t ∈ S, t ≤ T ∧ T-t < 32)
    (pass : ∀ t ∈ S, seen (n+8) (orbit a t + 2^n*orbit 1 b)) :
    S.card ≤ 16 := by
  have separate (t s : ℕ) (l : t+s ≤ T) :
      orbit (orbit a t + 2^n*orbit 1 b) s = orbit a (t+s) + 2^n*orbit 1 (b+s) := by
    induction s with
    | zero => simp [orbit]
    | succ s ih =>
      rw [orbit,ih (by omega),disjoint_step _ _ (fit (t+s) (by omega)),Nat.add_succ, Nat.add_succ,orbit,orbit]
  let g := fun t : ℕ => b+(T-t)
  have inj : Set.InjOn g ↑S := by
    intro t ht u hu he
    have := (window t ht).1
    have := (window u hu).1
    unfold g at he
    omega
  rw [← Finset.card_image_of_injOn inj]
  apply sixteen_of_thirtytwo (x:=orbit a T) hn b
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    have := (window t ht).2
    unfold g
    omega
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s,h⟩ := pass t ht
    have e : t+(T-t) = T := Nat.add_sub_of_le (window t ht).1
    refine ⟨s+(T-t),?_⟩
    rw [orbit_add]
    have m' := orbit_mod h (T-t)
    rw [separate t (T-t) e.le,e] at m'
    exact m'

/-- The ray that agrees with x below depth n and has a black tail.
    As a signed integer this is (x mod 2^n) - 2^n. -/
def blackTail (n x j : ℕ) : Bool := if j < n then x.testBit j else true

theorem blackTail_test {a : ℕ} (low : a < 2^n)
    (mem : InK (blackTail n a)) : seen (n+8) (a+2^n*orbit 1 31) := by
  obtain ⟨s,h⟩ := mem (n+8)
  refine ⟨s,testBit_agree_iff_mod.mp ?_⟩
  intro j hj
  rw [h j hj,Nat.add_comm, Nat.testBit_two_pow_mul_add _ low]
  unfold blackTail
  split
  · rfl
  · have ones : ∀ i : Fin 8, (orbit 1 31).testBit i.val = true := by decide +kernel
    exact (ones ⟨j-n,by omega⟩).symm

/-- Of any 32 consecutive ages whose lower trajectories fit the
    cut, at most 16 black-tailed predecessors belong to the odometer. -/
theorem blackTail_bound (hn : 1 ≤ n) (a T : ℕ) (S : Finset ℕ)
    (fit : ∀ i < T, 4 * orbit a i < 2^n)
    (last : orbit a T < 2^n)
    (window : ∀ t ∈ S, t ≤ T ∧ T-t < 32)
    (mem : ∀ t ∈ S, InK (blackTail n (orbit a t))) :
    S.card ≤ 16 := by
  exact separated_bound hn a 31 T S fit window (by
    intro t ht
    apply blackTail_test _ (mem t ht)
    rcases (window t ht).1.eq_or_lt with e|l
    · exact e.symm ▸ last
    · have := fit t l
      omega)

/-- At least half of a 32-age window with a fresh isolated black cell
    have periodic trailing black-run sequences. -/
theorem spike_periodic (hn : 1 ≤ n) (a T : ℕ) (S : Finset ℕ)
    (fit : ∀ i < T, 4 * orbit a i < 2^n)
    (window : ∀ t ∈ S, t ≤ T ∧ T-t < 32)
    (bad : ∀ t ∈ S, ¬ ∃ p, 0 < p ∧ Function.Periodic (iota (orbit a t + 2^n)) p) :
    S.card ≤ 16 := by
  exact separated_bound hn a 0 T S fit window (by
    intro t ht
    have b := bad t ht
    rw [iota_periodic_iff,not_not] at b
    simpa only [orbit,mul_one] using (show seen (n+8) (orbit a t + 2^n) from (inK_bits_iff _).mp b (n+8)))
end Rule30Equivalents.RowlandBlackTail
