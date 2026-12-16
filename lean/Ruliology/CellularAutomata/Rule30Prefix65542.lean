module

public import Ruliology.CellularAutomata.Rule30Certificates.Prefix65542Data

/-!
The first 65,542 center bits have linear complexity 32,771. Two Hankel systems
give minimality and a recurrence. Suffix comparison gives the optimal finite
bound T + p ≥ 65,518. These are partial results for Problem 1.

Contributor: Tigran Nersissian.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Prefix65542
open Ruliology.CellularAutomata

namespace Replay
set_option exponentiation.threshold 65542
open Filter Visibility

theorem bits (i : Nat) (hi : i < 65542) : data.testBit i = C i := by
  have a := block65542.2 i
  rw [decide_eq_true hi,Bool.true_and] at a
  exact a

theorem word (u i : Nat) (hi : i < 32771) :
    (response u data % 2^32771).testBit i = filt C i (vector u) := by
  rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,response_spec]
  exact agree _ _ _ _ (by intro j _ hj; rw [vlen] at hj; exact bits j (by omega))

theorem hp (i : Nat) (hi : i < 32771) :
    filt C i (vector p) = decide (i+1=32771) := by
  rw [← word _ _ hi,first,Nat.testBit_two_pow]
  simp [show 32770=i ↔ i+1=32771 by omega]

theorem hq (i : Nat) (hi : i < 32771) :
    filt C i (vector q) = C (i+32771) := by
  rw [← word _ _ hi,second,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and,
    Nat.testBit_shiftRight,bits _ (by omega),Nat.add_comm]

theorem rank32771 : InjectiveHankel C 32771 :=
  both C 32771 (vector p) (vector q) (vlen p) (vlen q) hp hq

theorem bound32771 (T : Nat) (v : List Bool) (h : Rec C T v) :
    32771 ≤ T+v.length := by
  have z (i : Nat) (hi : i < 32770) : filt C i (vector p) = false := by
    rw [hp i (by omega),decide_eq_false (by omega)]
  exact lower _ _ _ _ _ z (hp 32770 (by decide)) h

theorem period32771 (T d : Nat) (hd : 0 < d)
    (h : ∀ i ≥ T, C (i+d) = C i) : 32771 ≤ T+d := by
  have z (i : Nat) (hi : i ≥ T) : filt C (i+d) (vector p) = filt C i (vector p) := by
    rw [← shift]; exact agree _ _ _ _ (by intro j hj _; exact h j (by omega))
  apply Classical.byContradiction
  intro hn
  have e := z (32770-d) (by omega)
  rw [Nat.sub_add_cancel (by omega),hp _ (by omega),hp _ (by omega),
    decide_eq_true (by omega),decide_eq_false (by omega)] at e
  contradiction
end Replay

namespace NersissianAudit
theorem sameCenter : Visibility.C = Rule30Prize.center := rfl
theorem rank : Replay.InjectiveHankel Rule30Prize.center 32771 := Replay.rank32771
end NersissianAudit
namespace BMBridge
open Ruliology.CellularAutomata Rule30BerlekampMassey Rule30Prize Filter

def taps (c : Nat → Bool) : Nat → List Bool
 | 0 => []
 | L+1 => c (L+1) :: taps c L

theorem length (c : Nat → Bool) (L : Nat) : (taps c L).length=L := by
  induction L with
  | zero => rfl
  | succ L ih => rw [taps,List.length_cons,ih]

theorem realize (v : List Bool) : ∃ c, taps c v.length = v := by
  induction v with
  | nil => exact ⟨fun _ => false,rfl⟩
  | cons b v ih =>
    obtain ⟨c,h⟩ := ih
    let d := fun i => if i=v.length+1 then b else c i
    have e (k : Nat) (a : k ≤ v.length) : taps d k = taps c k := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [taps,taps.eq_2 c,ih (by omega),show d (k+1)=c (k+1) by simp [d,show k≠v.length by omega]]
    exact ⟨d,by rw [List.length_cons,taps,e _ (by omega),h]; simp [d]⟩

theorem translate (c : Nat → Bool) (L t : Nat) (f : Stream) :
    xorRange L (fun j => c (j+1) && f (t+L-(j+1))) = filt f t (taps c L) := by
  induction L generalizing t with
  | zero => rfl
  | succ L ih =>
    rw [xorRange,taps,filt,show t+(L+1)=t+1+L by omega,
      ih (t+1),show t+1+L-(L+1)=t by omega,Bool.xor_comm]

theorem discrepancy (c : Nat → Bool) (L t : Nat) (f : Stream) :
    lfsrDiscrepancy f L c (t+L)=false ↔ f (t+L)=filt f t (taps c L) := by
  rw [lfsrDiscrepancy_eq_split,translate]
  cases f (t+L) <;> cases filt f t (taps c L) <;> decide

theorem lower (L : Nat) (c : Nat → Bool) (g : GeneratesPrefix center L c 65542) :
    32771 ≤ L := by
  apply Classical.byContradiction; intro hn
  apply NersissianAudit.rank (taps c L ++ [true]) (by simp [length]; omega) _ (by simp)
  intro i hi
  rw [Replay.append,length]
  have e := (discrepancy c L i center).mp (g (i+L) (by omega) (by omega))
  simp [filt,e]

theorem upper : linComp center 65542 ≤ 32771 := by
  obtain ⟨c,h⟩ := realize (Replay.vector Replay.q)
  rw [Replay.vlen] at h
  apply (berlekamp_massey_exact_minimality center _).2.2.1 _ c
  intro i hi u
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm,discrepancy,h,← NersissianAudit.sameCenter,Replay.hq t (by omega)]

theorem exact : linComp center 65542 = 32771 :=
  Nat.le_antisymm upper (lower _ _ (berlekamp_massey_exact_minimality center _).2.1)

end BMBridge
set_option exponentiation.threshold 65542
namespace Suffix
open Replay Visibility Ruliology.CellularAutomata

def differences (z t : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => differences z t k ||| ((z >>> k) ^^^
      (if z.testBit (t+k) then 2^65542-1 else 0))

theorem matched (z t k i : Nat) (hi : i<65542)
    (h : ∀ r < k, z.testBit (i+r) = z.testBit (t+r)) :
    (differences z t k).testBit i = false := by
  induction k with
  | zero => simp [differences]
  | succ k ih =>
    rw [differences,Nat.testBit_or,ih (fun r hr => h r (by omega)),
        Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm k i,h k (by omega)]
    cases e : z.testBit (t+k) <;> (try simp only [↓reduceIte,Nat.testBit_two_pow_sub_one]) <;> simp [hi]

theorem unique : differences data 65517 25 % 2^65517 = 2^65517-1 := by decide +kernel

theorem finite (T p : Nat) (hp : 0 < p) (h : T+p ≤ 65517) :
    ∃ t ≥ T, t+p < 65542 ∧ Rule30Prize.center (t+p) ≠ Rule30Prize.center t := by
  apply Classical.byContradiction; intro hn
  let i := 65517-p
  have hi : i < 65517 := by unfold i; omega
  have m : (differences data 65517 25).testBit i = false := by
    apply matched _ _ _ _ (by omega)
    intro r hr
    rw [bits _ (by omega),bits _ (by omega),NersissianAudit.sameCenter]
    apply Classical.byContradiction; intro bad
    apply hn
    refine ⟨i+r,by unfold i; omega,by unfold i; omega,?_⟩
    rw [show i+r+p=65517+r by unfold i; omega]
    exact Ne.symm bad
  have z := congrArg (fun u : Nat => u.testBit i) unique
  change (_ % 2^65517 : Nat).testBit i = (2^65517-1 : Nat).testBit i at z
  rw [Nat.testBit_mod_two_pow,m,Nat.testBit_two_pow_sub_one,decide_eq_true hi] at z
  contradiction

theorem bound (T p : Nat) (hp : 0 < p)
    (h : ∀ t ≥ T, Rule30Prize.center (t+p) = Rule30Prize.center t) : 65518 ≤ T+p := by
  apply Classical.byContradiction; intro hn
  obtain ⟨t,a,_,v⟩ := finite T p hp (by omega)
  exact v (h t a)

theorem duplicate : (data >>> 39973) % 2^24 = (data >>> 65518) % 2^24 := by decide +kernel

theorem sharp (t : Nat) (ht : 39973 ≤ t) (u : t+25545 < 65542) :
    Rule30Prize.center (t+25545) = Rule30Prize.center t := by
  let i := t-39973
  have a : i<24 := by unfold i; omega
  have e := congrArg (fun z : Nat => z.testBit i) duplicate
  change ((data >>> 39973) % 2^24).testBit i = ((data >>> 65518) % 2^24).testBit i at e
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true a,
    Bool.true_and,Bool.true_and,Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    show 39973+i=t by unfold i; omega,show 65518+i=t+25545 by unfold i; omega,
    bits t (by omega),bits _ u,NersissianAudit.sameCenter] at e
  exact e.symm

end Suffix

end Ruliology.CellularAutomata.Rule30Prefix65542
