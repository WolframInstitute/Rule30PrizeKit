module

public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
public meta import Lean.Elab.Term

/-!
# White padding with endings of at most twelve cells: the checks

Definitions for `LinearWhitePaddingShort`, `Six`, `Eight`, `Ten` and `Twelve`, used by `Rule30MixedWhitePadding`. Nothing is stored except what Lean computes.

* `clear`: after a long white run and a block of `l + 1` ticks, no row is black on `B + 1` cells. Going back from a black row, each tick brings two
  unknown cells, and the two cells fix the row before. So a row `t` ticks earlier is a list of numbers with `4 ^ t` bits, one bit for each choice,
  and all choices are computed together.
* `clean`: the same if the neighbor was black for the last `a` ticks of the white run.
* `fills`: a set of strips that holds all strips at the start of the next block.
* `forced`: the column alone fixes the readings in the next block. This runs over all blocks with the strip sets of `Rule30FastImage`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
open Rule30FastImage Rule30StripCertificates

/-! Rows are lists of cells `m, m - 1, …, 0`; bit `r` of a cell is its color for the choice `r`. -/

/-- The cells of the row before, from the two cells `p`, `q` outside. -/
def scan : Nat → Nat → List Nat → List Nat
  | p, q, y :: y' :: ys => (y ^^^ (p ||| q)) :: scan q (y ^^^ (p ||| q)) (y' :: ys)
  | _, _, _ => []

/-- The choices for which the cells `1, …, k` are a strip of `S`. -/
def member (n m : Nat) (ys : List Nat) : Nat → Nat → Nat
  | 0, S => if S.testBit 0 then fullSet n else 0
  | k+1, S => bif Nat.beq S 0 then 0 else
      (ys.getD (m-(k+1)) 0 &&& member n m ys k (S >>> 2^k)) ||| ((fullSet n ^^^ ys.getD (m-(k+1)) 0) &&& member n m ys k (S % 2^(2^k)))

/-- The choices that agree with the column at the row `t` ticks before the last black tick, if the first black tick is `l` ticks before it. -/
def alive (n l t m : Nat) (ys : List Nat) (A : Nat) : Nat :=
  if t < l then A else if t = l then A &&& ys.getD m 0 else A &&& (fullSet n ^^^ ys.getD m 0)

/-- Go back `c` more ticks from the row at `t`; then no choice is left whose strip of `K` cells is in `S`. -/
def dies (n l K S : Nat) : Nat → Nat → Nat → List Nat → Nat → Bool
  | 0, t, m, ys, A => Nat.ble K m && Nat.beq (alive n l t m ys A &&& member n m ys K S) 0
  | c+1, t, m, ys, A => dies n l K S c (t+1) (m+1) (bm (2*t) n :: bm (2*t+1) n :: scan (bm (2*t) n) (bm (2*t+1) n) ys) (alive n l t m ys A)

/-- No row is black on the cells `0, …, B`, `l` ticks after the first black tick, if the column was white for `h + i` ticks before. -/
def clear (B l : Nat) (p : Nat × Nat × Nat) : Bool :=
  dies (2*(l+p.2.2)) l p.1 (strips p.1 p.2.1) (l+p.2.2) 0 B (List.replicate (B+1) (fullSet (2*(l+p.2.2)))) (fullSet (2*(l+p.2.2)))

/-- `clear` for the strips whose last three cells are the number `q`. Eight small checks need less memory than one. -/
def clearPart (B l : Nat) (p : Nat × Nat × Nat) (q : Nat) : Bool :=
  Nat.ble 3 p.1 && dies (2*(l+p.2.2)) l p.1 (strips p.1 p.2.1 &&& (fullSet (p.1-3) <<< (q*2^(p.1-3)))) (l+p.2.2) 0 B
    (List.replicate (B+1) (fullSet (2*(l+p.2.2)))) (fullSet (2*(l+p.2.2)))

/-! ### The values -/

/-- The strips of `S` after `n` more white ticks. -/
def roll (K S : Nat) : Nat → Nat
  | 0 => S
  | n+1 => fimage K false (roll K S n)

theorem roll_add (K S a : Nat) : ∀ b, roll K S (a+b) = roll K (roll K S a) b
  | 0 => rfl
  | b+1 => congrArg (fimage K false) (roll_add K S a b)

/-- The strips `i` ticks before the end of a run of `R` white ticks, if the neighbor was black for the last `a` of them. -/
def entering (K R a i : Nat) : Nat := roll K (roll K (fullSet K) (R-a) &&& bm 0 K) (a-i)

/-- No row before a row that is black on `B + 1` cells fits, if the neighbor was black for the last `a` of `R` white ticks. -/
def clean (R a B l : Nat) (p : Nat × Nat) : Bool :=
  Nat.blt 0 p.1 && Nat.ble p.2 a && dies (2*(l+p.2)) l p.1 (entering p.1 R a p.2) (l+p.2) 0 B
    (List.replicate (B+1) (fullSet (2*(l+p.2)))) (fullSet (2*(l+p.2)))

def white0 (K S : Nat) : Bool := Nat.beq (S &&& bm 0 K) 0
def black0 (K S : Nat) : Bool := Nat.beq (S &&& (fullSet K ^^^ bm 0 K)) 0

/-- While the column stays white, all strips of `S` give the same neighbor, until it is black. -/
def settles (K : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f+1, S => black0 K S || (white0 K S && settles K f (fimage K false S))

/-- The same if the column is free for the next `n` ticks and white after them. -/
def forced (K f : Nat) : Nat → Nat → Bool
  | 0, S => settles K f S
  | n+1, S => (black0 K S || white0 K S) && (forced K f n (fimage K true S) && forced K f n (fimage K false S))

/-- The strips after at most `n` ticks of any kind and one black tick. -/
def pulses (K : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, U => fimage K true U ||| pulses K n (fimage K false U ||| fimage K true U)

/-- The strips after a block of at most `n + 1` ticks, from the strips `S` before it. -/
def after (K n S : Nat) : Nat := fimage K true S ||| pulses K n (fimage K true S)

/-- `T` holds the strips of `S` after a block of at most `n + 1` ticks and `R` or more white ticks. -/
def fills (K n R S T : Nat) : Bool := Nat.beq (roll K (after K n S) R ||| T) T && Nat.beq (fimage K false T ||| T) T

/-- `S` with the strips after up to `f` more white ticks. -/
def close (K : Nat) : Nat → Nat → Nat
  | 0, S => S
  | f+1, S => close K f (S ||| fimage K false S)

open Lean Meta Elab Term in
/-- The value of a closed number expression, computed by the kernel. -/
elab "nat_value% " t:term : term => do
  let e ← instantiateMVars (← elabTermEnsuringType t (mkConst ``Nat))
  let v ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  unless v.isRawNatLit do throwError "not a number"
  return v

end Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding
