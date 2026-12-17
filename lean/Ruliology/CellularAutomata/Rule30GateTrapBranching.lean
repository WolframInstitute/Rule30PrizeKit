module

public import Ruliology.CellularAutomata.Rule30Prize

/-!
# Branching in the 18-column alternating-center strip

The gate-trap strip of the Rule 30 Prize Kit uses the odd-time windows
of an alternating center. Here columns 17 and 18 follow the rule too, while the
two successive values of column 19 remain arbitrary. We show that the
18-column relaxation still admits at least 2^k distinct words of length
28*k on column 1, all beginning at the same accessible state and returning
to that state. It is not a statement about one actual right-half orbit.
-/

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30GateTrapBranching

/-- Rule 30 on a right-half row with externally specified center bit. -/
def rightStep (c : Bool) (x : Nat) : Nat :=
  (((x <<< 1) ||| c.toNat) ^^^ (x ||| (x >>> 1)))

theorem rightStep_bit (c : Bool) (x i : Nat) :
    (rightStep c x).testBit i =
      ((if i = 0 then c else x.testBit (i-1)) ^^ (x.testBit i || x.testBit (i+1))) := by
  simp only [rightStep, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft]
  cases i with
  | zero =>
    have e : c.toNat.testBit 0 = c := by cases c <;> decide
    rw [e]
    rfl
  | succ i =>
    have h : c.toNat < 2^(i+1) := by
      have hh : c.toNat < 2^1 := by cases c <;> decide
      exact Nat.lt_of_lt_of_le hh (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h, Nat.add_comm 1 (i+1)]
    simp

/-- Two steps of the 18-column strip, beginning at a white center.
The two bits of k supply column 19 at the successive ticks. -/
def stripStep (s k : Nat) : Nat :=
  let r := s ||| ((k / 2) <<< 18)
  let q := rightStep false r % 2^18
  let r' := q ||| ((k % 2) <<< 18)
  rightStep true r' % 2^18

/-- The final strip state and the sampled first-column bits after each double step. -/
def run : List Nat → Nat → Nat × List Bool
  | [], s => (s, [])
  | k::ks, s =>
    let t := stripStep s k
    let r := run ks t
    (r.1, t.testBit 0 :: r.2)

theorem run_append (a b : List Nat) (s : Nat) :
    run (a ++ b) s = ((run b (run a s).1).1, (run a s).2 ++ (run b (run a s).1).2) := by
  induction a generalizing s with
  | nil => simp [run]
  | cons k ks ih => simp only [List.cons_append, run, ih]

/-- Driven integer half-line before entry. The left input alternates black first. -/
def drivenEmpty : Nat → Nat
  | 0 => 0
  | n+1 =>
    let x := drivenEmpty n
    (((x <<< 1) ||| (1 - n%2)) ^^^ (x ||| (x >>> 1)))

/-- The first 18 cells of the empty driven half-line at the odd gate-entry tick. -/
theorem entry18 : drivenEmpty 293 % 2^18 = 49415 := by decide +kernel

/-- A controlled access path from the actual entry window to the branching state. -/
def access : List Nat := [0,2,3,0,3,0,3,3,3,0,3,3,1,3,1,2,2,0,3,1,2,3,1,2,3,0]

def pivot : Nat := 22119

theorem access_reaches : (run access 49415).1 = pivot := by decide +kernel

/-- Two equal-length loops, distinguished by sample number 18. -/
def block : Bool → List Nat
  | false => [1,2,2,2,1,3,3,3,3,3,3,3,1,2,1,3,1,3,3,2,3,1,2,1,2,3,3,3]
  | true => [3,3,1,2,1,3,1,3,3,2,3,1,2,1,2,3,3,3,1,2,2,2,1,3,3,3,3,3]

def word (c : Bool) : List Bool := (run (block c) pivot).2

theorem block_returns (c : Bool) : (run (block c) pivot).1 = pivot := by
  cases c <;> decide +kernel

theorem blockLength (c : Bool) : (block c).length = 28 := by
  cases c <;> decide +kernel

theorem wordLength (c : Bool) : (word c).length = 28 := by
  cases c <;> decide +kernel

theorem blockValid (c : Bool) : ∀ k ∈ block c, k < 4 := by
  cases c <;> decide +kernel

def controls : List Bool → List Nat
  | [] => []
  | c::cs => block c ++ controls cs

def encode : List Bool → List Bool
  | [] => []
  | c::cs => word c ++ encode cs

def decode : Nat → List Bool → List Bool
  | 0, _ => []
  | n+1, ms => (ms[17]?.getD false) :: decode n (ms.drop 28)

theorem word_false : word false = [false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,true] := by decide +kernel
theorem word_true : word true = [false,false,false,false,true,false,false,false,false,true,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,false,false,true] := by decide +kernel

theorem decoder_step (c : Bool) (n : Nat) (tail : List Bool) :
    decode (n+1) (word c ++ tail) = c :: decode n tail := by
  cases c
  · rw [word_false]; rfl
  · rw [word_true]; rfl

theorem decode_encode (cs : List Bool) : decode cs.length (encode cs) = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.length_cons, encode, decoder_step, ih]

theorem encode_length (cs : List Bool) : (encode cs).length = 28 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [encode, List.length_append, wordLength, ih, List.length_cons]; omega

theorem run_controls (cs : List Bool) : run (controls cs) pivot = (pivot,encode cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [controls, run_append, block_returns, ih]
    rfl

theorem decode_encode_ofLength (cs : List Bool) (n : Nat) (h : cs.length = n) :
    decode n (encode cs) = cs := by
  rw [← h]
  exact decode_encode cs

theorem controlsValid (cs : List Bool) : ∀ u ∈ controls cs, u < 4 := by
  induction cs with
  | nil => simp [controls]
  | cons c cs ih =>
    intro u hu
    rw [controls, List.mem_append] at hu
    exact hu.elim (blockValid c u) (ih u)

theorem accessValid : ∀ u ∈ access, u < 4 := by decide +kernel

/-- The exponentially branching observation begins at the actual entry window
and is preceded by one fixed legal access path. -/
theorem reachable_branching (cs : List Bool) :
    (∀ u ∈ access ++ controls cs, u < 4) ∧
    run (access ++ controls cs) (drivenEmpty 293 % 2^18) =
      (pivot, (run access 49415).2 ++ encode cs) := by
  constructor
  · intro u hu
    rw [List.mem_append] at hu
    exact hu.elim (accessValid u) (controlsValid cs u)
  · rw [entry18, run_append, access_reaches, run_controls]

/-- For every k, an injection from the binary words of length k into strip observations
of length 28*k, all realized by paths returning to the same window. -/
theorem arbitrary_branching (k : Nat) :
    ∃ f : {cs : List Bool // cs.length = k} → List Bool,
    (∀ a b, f a = f b → a = b) ∧
    ∀ a, (f a).length = 28*k ∧ run (controls a.val) pivot = (pivot,f a) := by
  refine ⟨fun a => encode a.val, ?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    have e := congrArg (decode k) h
    change decode k (encode a.val) = decode k (encode b.val) at e
    calc
      a.val = decode k (encode a.val) := (decode_encode_ofLength a.val k a.property).symm
      _ = decode k (encode b.val) := e
      _ = b.val := decode_encode_ofLength b.val k b.property
  · intro a
    exact ⟨by rw [encode_length, a.property],run_controls a.val⟩

end Ruliology.CellularAutomata.Rule30GateTrapBranching
