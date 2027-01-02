module

public import Ruliology.CellularAutomata.Rule30Certificates.LinearWhitePadding

/-! Which columns can end at a wide black row? Going back from a black row, each tick brings two unknown cells, and the two cells fix the
row before. `walk` follows all rows that occur, keeps only the cells that matter, and collects the column beside them. Of the `2 ^ 20`
columns of 21 cells that end with a black cell only 48 occur (`risky_walk`), and of the
`2 ^ 4` of 5 cells only 6 (`risky5_walk`). Used by `Rule30EndingsOfEveryLength`. -/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.RiskyEndings

/-- The cells of the row before `y`, from two known cells on; bit `i` of the result is the cell `i`. -/
def scan (y : Nat) : Nat → Nat → Nat
  | 0, x => x
  | j+1, x => scan y j (2*x+((y >>> (j+1)) ^^^ (x ||| (x >>> 1)))%2)

def same (p q : Nat × Nat) : Bool := Nat.beq p.1 q.1 && Nat.beq p.2 q.2

def add (p : Nat × Nat) (S : List (Nat × Nat)) : List (Nat × Nat) := if S.any (same p) then S else p :: S

/-- One tick back: from rows on the cells `0, …, w` to rows on `v` cells; the cell `0` becomes bit `t` of the column. -/
def back (w v t : Nat) (S : List (Nat × Nat)) : List (Nat × Nat) :=
  S.foldr (fun p L => [0, 1, 2, 3].foldr (fun s L => add (scan p.1 w s % 2^v, p.2+scan p.1 w s % 2 * 2^t) L) L) []

def walk : Nat → Nat → List Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, _, [], S => S
  | w, t, v :: vs, S => walk v (t+1) vs (back w (v+1) t S)

/-- The 48 endings of 21 cells, as binary numbers in the order of time. -/
def risky : List Nat := [21973, 26375, 70997, 98567, 99169, 122173, 132949, 264327, 324029, 326961, 467041, 491325, 494175, 546261, 640177, 754529, 788309, 812807, 850365, 860257, 988257, 1093473, 1146685, 1239217, 1259989, 1370289, 1372639, 1381473, 1383559, 1388849, 1409287, 1411679, 1443975, 1503677, 1512789, 1646559, 1670751, 1765855, 1776775, 1879905, 1898941, 1908703, 1915349, 2030897, 2044209, 2063967, 2081969, 2088253]

/-- The 6 endings of 5 cells: `00001`, `00111`, `10001`, `10101`, `11101` and `11111`. -/
def risky5 : List Nat := [1, 7, 17, 21, 29, 31]

def widths (n B c : Nat) : List Nat := (List.range n).map fun i => B-c*(i+1)/2

/-- All columns of `n + 1` cells beside a row that is black on the cells `0, …, B` are in the list `L`. -/
def covers (n B c : Nat) (L : List Nat) : Bool := (walk B 1 (widths n B c) [(2^(B+1)-1, 1)]).all fun p => L.any (Nat.beq p.2)

set_option maxRecDepth 100000 in
theorem risky_walk : covers 20 118 10 risky = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem risky5_walk : covers 4 15 3 risky5 = true := by decide +kernel

end Ruliology.CellularAutomata.Rule30Certificates.RiskyEndings
