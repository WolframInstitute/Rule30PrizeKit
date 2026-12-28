module
public import Ruliology.CellularAutomata.Rule30Certificates.Mixed1011EightData
public import Ruliology.CellularAutomata.Rule30Mixed1011EdgeRank
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30EdgeRank
open Rule30Realization Rule30FiniteMaskedJen Rule30FiniteConfigs
open Rule30FiniteStrips Rule30FastImage
open Rule30StripCertificates (fullSet)
open Rule30RankDeadline (oneBit flow transfer inside)
variable (X : Int → Bool) (J : Int)

def row (k t : Nat) := encRow X t J k
theorem row_lt (k t : Nat) : row X J k t < 2^k := (enc_encRow (x:=X) k t J).1
theorem first (k t : Nat) (hk : 0 < k) : (row X J k t).testBit 0 = evol X t (J+1) := by
  simpa [row,hk] using testBit_encRow (x:=X) t J k 0
theorem eq_row {k t r : Nat} (e : Enc X k t J r) : r = row X J k t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < k
  · exact (e.2 i h).trans ((enc_encRow (x:=X) k t J).2 i h).symm
  · have a : r < 2^i := Nat.lt_of_lt_of_le e.1 (Nat.pow_le_pow_right (by decide) (by omega))
    have b : row X J k t < 2^i := Nat.lt_of_lt_of_le (row_lt X J _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow a, Nat.testBit_lt_two_pow b]
theorem trace_mem {k T S : Nat} {w : Nat → Bool} (n : Nat)
    (h : ∀ i, i < n → evol X (T+i) J = w i) (init : S.testBit (row X J k T) = true) :
    (flow k w S n).testBit (row X J k (T+n)) = true := by
  induction n with
  | zero => exact init
  | succ n ih =>
    have e := enc_step (enc_encRow (x:=X) k (T+n) J)
    rw [h n (by omega)] at e
    rw [← Nat.add_assoc, ← eq_row X J e]
    exact fimage_mem (row_lt X J _ _) (ih (fun i hi => h i (by omega))) _

theorem member_full (k t : Nat) : (fullSet k).testBit (row X J k t) = true := by
  rw [testBit_fullSet]; exact decide_eq_true (row_lt X J _ _)

theorem oneBit_iff (k t : Nat) (hk : 0 < k) (b : Bool) :
    (oneBit k b).testBit (row X J k t) = true ↔ evol X t (J+1) = b := by
  cases b <;> simp [oneBit,Nat.testBit_xor,testBit_bm, testBit_fullSet,row_lt,first X J k t hk]

end Ruliology.CellularAutomata.Rule30EdgeRank
