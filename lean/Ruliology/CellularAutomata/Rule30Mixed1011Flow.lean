module
public import Ruliology.CellularAutomata.Rule30FastImage
public import Ruliology.CellularAutomata.Rule30Mixed1011RankDeadline
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30RankDeadline
open Rule30Jen Rule30MaskedJen Rule30StripCertificates Rule30FastImage

def row (k t : Nat) := encRow t 0 k
theorem row_lt (k t : Nat) : row k t < 2^k := (enc_encRow k t 0).1
theorem first (k t : Nat) (hk : 0 < k) : (row k t).testBit 0 = cell t 1 := by
  simpa [row,hk] using testBit_encRow t 0 k 0
theorem eq_row {k t r : Nat} (e : Enc k t 0 r) : r = row k t := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i < k
  · exact (e.2 i h).trans ((enc_encRow k t 0).2 i h).symm
  · have a : r < 2^i := Nat.lt_of_lt_of_le e.1 (Nat.pow_le_pow_right (by decide) (by omega))
    have b : row k t < 2^i := Nat.lt_of_lt_of_le (row_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow a, Nat.testBit_lt_two_pow b]
def inside (A B : Nat) : Bool := A &&& B == A
theorem transfer {A B i : Nat} (e : inside A B = true) (h : A.testBit i = true) :
    B.testBit i = true := by
  have f : A &&& B = A := eq_of_beq e
  have := congrArg (fun x : Nat => x.testBit i) f
  simpa [Nat.testBit_and,h] using this

def flow (k : Nat) (w : Nat → Bool) (S : Nat) : Nat → Nat
  | 0 => S
  | n+1 => fimage k (w n) (flow k w S n)

theorem trace_mem {k T S : Nat} {w : Nat → Bool} (n : Nat)
    (h : ∀ i, i < n → cell (T+i) 0 = w i) (init : S.testBit (row k T) = true) :
    (flow k w S n).testBit (row k (T+n)) = true := by
  induction n with
  | zero => exact init
  | succ n ih =>
    have e := enc_step (enc_encRow k (T+n) 0)
    rw [h n (by omega)] at e
    rw [← Nat.add_assoc, ← eq_row e]
    exact fimage_mem (row_lt _ _) (ih (fun i hi => h i (by omega))) _

theorem member_full (k t : Nat) : (fullSet k).testBit (row k t) = true := by
  rw [testBit_fullSet]; exact decide_eq_true (row_lt _ _)

def oneBit (k : Nat) (b : Bool) : Nat :=
  if b then bm 0 k else fullSet k ^^^ bm 0 k
theorem oneBit_iff (k t : Nat) (hk : 0 < k) (b : Bool) :
    (oneBit k b).testBit (row k t) = true ↔ cell t 1 = b := by
  cases b <;> simp [oneBit,Nat.testBit_xor,testBit_bm, testBit_fullSet,row_lt,first k t hk]
end Ruliology.CellularAutomata.Rule30RankDeadline
