module

/-!
The finite check behind `Rule30FreeRightWords.freeRightBound_eight`: beside each of the `2 ^ 9`
left halves (cells `-8, …, 0`), the `2 ^ 8` right halves (cells `1, …, 8`) give at most `14`
centre words at times `1, …, 8`.

The `2 ^ 17` windows of cells `-8, …, 8` are run at once, bit-sliced: a window is an index
`z < 2 ^ 17` whose bits `0, …, 7` are the cells `1, …, 8` and whose bits `8, …, 16` are the cells
`-8, …, 0`, and a cell is a natural whose bit `z` is its colour in window `z`.

* `varMask i n`: the indices `z < 2 ^ n` with bit `i` set, built by doubling.
* `row0`: the cells `-8, …, 8` at time `0`; `sliceStep` applies rule 30 to every window at once,
  `left ^^^ (centre ||| right)`, and drops the two end cells, whose neighbours are unknown;
  `sliceRun t` is `t` steps.
* `centreMasks`: the centre cell at times `1, …, 8`.
* `refine ms P` splits each class `(w, s)` (a word `w` and a set `s` of indices) by the next
  mask, keeping the nonempty parts; started from the `256` indices of one left half
  (`block L`), it ends with classes whose words include every centre word that occurs there
  (`mem_refine`); by construction there is one class per such word, though only the covering
  is proved and used.

`centreClasses_length_le`: for every `L < 2 ^ 9` at most `14` classes remain. One
`decide +kernel` (about seven seconds; all arithmetic is on `2 ^ 17`-bit naturals).
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30FreeRightWords.Data

/-- The indices `z < 2 ^ n` whose bit `i` is set, as a mask (bit `z` set iff `z` is one). -/
def varMask (i : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if n = i then (2 ^ (2 ^ n) - 1) <<< 2 ^ n
    else varMask i n ||| (varMask i n <<< 2 ^ n)

/-- One rule 30 step on bit-sliced cells, dropping the two end cells. -/
def sliceStep : List Nat → List Nat
  | a :: b :: c :: rest => (a ^^^ (b ||| c)) :: sliceStep (b :: c :: rest)
  | _ => []

/-- `t` bit-sliced steps. -/
def sliceRun : Nat → List Nat → List Nat
  | 0, l => l
  | t + 1, l => sliceStep (sliceRun t l)

/-- The cells `-8, …, 8` at time `0`: cell `j - 8` is bit `(j + 8) % 17` of the index. -/
def row0 : List Nat := (List.range 17).map fun j => varMask ((j + 8) % 17) 17

/-- The centre cell at times `1, …, 8`, bit-sliced. -/
def centreMasks : List Nat :=
  (List.range 8).map fun i => (sliceRun (i + 1) row0).getD (7 - i) 0

/-- Split a class by a mask: the indices where the mask is set extend the word by `true`, the
others by `false`; empty parts are dropped. -/
def split (m : Nat) (p : List Bool × Nat) : List (List Bool × Nat) :=
  (if p.2 &&& m = 0 then [] else [(p.1 ++ [true], p.2 &&& m)]) ++
  (if p.2 ^^^ (p.2 &&& m) = 0 then [] else [(p.1 ++ [false], p.2 ^^^ (p.2 &&& m))])

/-- Split every class by each mask in turn. -/
def refine : List Nat → List (List Bool × Nat) → List (List Bool × Nat)
  | [], P => P
  | m :: ms, P => refine ms (P.flatMap (split m))

/-- The `256` indices of the left half `L`: `256 * L ≤ z < 256 * L + 256`. -/
def block (L : Nat) : Nat := (2 ^ 256 - 1) <<< (256 * L)

/-- **The check.** Beside every left half `L < 2 ^ 9`, at most `14` classes remain. -/
theorem centreClasses_length_le :
    ∀ L, L < 2 ^ 9 → (refine centreMasks [([], block L)]).length ≤ 14 := by
  decide +kernel

end Ruliology.CellularAutomata.Rule30FreeRightWords.Data

end
