module
public import Ruliology.CellularAutomata.Rule30HorizontalWords
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenData0
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenData1
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenData2

/-! Seven eastern cells and 8 bits of center lookahead (`19/16`, constant `9`): base definitions and SIMD routing. -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySeven
open Ruliology.CellularAutomata Rule30Jen Rule30Realization

abbrev State := Fin numStates
abbrev Prefix := Fin 256

def getLabelSlice (blk : Nat) : Nat :=
  (if Nat.ble 2 blk then (if Nat.ble 3 blk then (if Nat.ble 4 blk then labelSlice_4 else labelSlice_3) else labelSlice_2) else (if Nat.ble 1 blk then labelSlice_1 else labelSlice_0))

def getEdgeSlice (blk : Nat) : Nat :=
  (if Nat.ble 1 blk then (if Nat.ble 2 blk then edgeSlice_2 else edgeSlice_1) else edgeSlice_0)

def getWSlice (blk : Nat) : Nat :=
  (if Nat.ble 80 blk then (if Nat.ble 120 blk then (if Nat.ble 140 blk then (if Nat.ble 150 blk then (if Nat.ble 155 blk then (if Nat.ble 157 blk then (if Nat.ble 158 blk then (if Nat.ble 159 blk then wSlice_159 else wSlice_158) else wSlice_157) else (if Nat.ble 156 blk then wSlice_156 else wSlice_155)) else (if Nat.ble 152 blk then (if Nat.ble 153 blk then (if Nat.ble 154 blk then wSlice_154 else wSlice_153) else wSlice_152) else (if Nat.ble 151 blk then wSlice_151 else wSlice_150))) else (if Nat.ble 145 blk then (if Nat.ble 147 blk then (if Nat.ble 148 blk then (if Nat.ble 149 blk then wSlice_149 else wSlice_148) else wSlice_147) else (if Nat.ble 146 blk then wSlice_146 else wSlice_145)) else (if Nat.ble 142 blk then (if Nat.ble 143 blk then (if Nat.ble 144 blk then wSlice_144 else wSlice_143) else wSlice_142) else (if Nat.ble 141 blk then wSlice_141 else wSlice_140)))) else (if Nat.ble 130 blk then (if Nat.ble 135 blk then (if Nat.ble 137 blk then (if Nat.ble 138 blk then (if Nat.ble 139 blk then wSlice_139 else wSlice_138) else wSlice_137) else (if Nat.ble 136 blk then wSlice_136 else wSlice_135)) else (if Nat.ble 132 blk then (if Nat.ble 133 blk then (if Nat.ble 134 blk then wSlice_134 else wSlice_133) else wSlice_132) else (if Nat.ble 131 blk then wSlice_131 else wSlice_130))) else (if Nat.ble 125 blk then (if Nat.ble 127 blk then (if Nat.ble 128 blk then (if Nat.ble 129 blk then wSlice_129 else wSlice_128) else wSlice_127) else (if Nat.ble 126 blk then wSlice_126 else wSlice_125)) else (if Nat.ble 122 blk then (if Nat.ble 123 blk then (if Nat.ble 124 blk then wSlice_124 else wSlice_123) else wSlice_122) else (if Nat.ble 121 blk then wSlice_121 else wSlice_120))))) else (if Nat.ble 100 blk then (if Nat.ble 110 blk then (if Nat.ble 115 blk then (if Nat.ble 117 blk then (if Nat.ble 118 blk then (if Nat.ble 119 blk then wSlice_119 else wSlice_118) else wSlice_117) else (if Nat.ble 116 blk then wSlice_116 else wSlice_115)) else (if Nat.ble 112 blk then (if Nat.ble 113 blk then (if Nat.ble 114 blk then wSlice_114 else wSlice_113) else wSlice_112) else (if Nat.ble 111 blk then wSlice_111 else wSlice_110))) else (if Nat.ble 105 blk then (if Nat.ble 107 blk then (if Nat.ble 108 blk then (if Nat.ble 109 blk then wSlice_109 else wSlice_108) else wSlice_107) else (if Nat.ble 106 blk then wSlice_106 else wSlice_105)) else (if Nat.ble 102 blk then (if Nat.ble 103 blk then (if Nat.ble 104 blk then wSlice_104 else wSlice_103) else wSlice_102) else (if Nat.ble 101 blk then wSlice_101 else wSlice_100)))) else (if Nat.ble 90 blk then (if Nat.ble 95 blk then (if Nat.ble 97 blk then (if Nat.ble 98 blk then (if Nat.ble 99 blk then wSlice_99 else wSlice_98) else wSlice_97) else (if Nat.ble 96 blk then wSlice_96 else wSlice_95)) else (if Nat.ble 92 blk then (if Nat.ble 93 blk then (if Nat.ble 94 blk then wSlice_94 else wSlice_93) else wSlice_92) else (if Nat.ble 91 blk then wSlice_91 else wSlice_90))) else (if Nat.ble 85 blk then (if Nat.ble 87 blk then (if Nat.ble 88 blk then (if Nat.ble 89 blk then wSlice_89 else wSlice_88) else wSlice_87) else (if Nat.ble 86 blk then wSlice_86 else wSlice_85)) else (if Nat.ble 82 blk then (if Nat.ble 83 blk then (if Nat.ble 84 blk then wSlice_84 else wSlice_83) else wSlice_82) else (if Nat.ble 81 blk then wSlice_81 else wSlice_80)))))) else (if Nat.ble 40 blk then (if Nat.ble 60 blk then (if Nat.ble 70 blk then (if Nat.ble 75 blk then (if Nat.ble 77 blk then (if Nat.ble 78 blk then (if Nat.ble 79 blk then wSlice_79 else wSlice_78) else wSlice_77) else (if Nat.ble 76 blk then wSlice_76 else wSlice_75)) else (if Nat.ble 72 blk then (if Nat.ble 73 blk then (if Nat.ble 74 blk then wSlice_74 else wSlice_73) else wSlice_72) else (if Nat.ble 71 blk then wSlice_71 else wSlice_70))) else (if Nat.ble 65 blk then (if Nat.ble 67 blk then (if Nat.ble 68 blk then (if Nat.ble 69 blk then wSlice_69 else wSlice_68) else wSlice_67) else (if Nat.ble 66 blk then wSlice_66 else wSlice_65)) else (if Nat.ble 62 blk then (if Nat.ble 63 blk then (if Nat.ble 64 blk then wSlice_64 else wSlice_63) else wSlice_62) else (if Nat.ble 61 blk then wSlice_61 else wSlice_60)))) else (if Nat.ble 50 blk then (if Nat.ble 55 blk then (if Nat.ble 57 blk then (if Nat.ble 58 blk then (if Nat.ble 59 blk then wSlice_59 else wSlice_58) else wSlice_57) else (if Nat.ble 56 blk then wSlice_56 else wSlice_55)) else (if Nat.ble 52 blk then (if Nat.ble 53 blk then (if Nat.ble 54 blk then wSlice_54 else wSlice_53) else wSlice_52) else (if Nat.ble 51 blk then wSlice_51 else wSlice_50))) else (if Nat.ble 45 blk then (if Nat.ble 47 blk then (if Nat.ble 48 blk then (if Nat.ble 49 blk then wSlice_49 else wSlice_48) else wSlice_47) else (if Nat.ble 46 blk then wSlice_46 else wSlice_45)) else (if Nat.ble 42 blk then (if Nat.ble 43 blk then (if Nat.ble 44 blk then wSlice_44 else wSlice_43) else wSlice_42) else (if Nat.ble 41 blk then wSlice_41 else wSlice_40))))) else (if Nat.ble 20 blk then (if Nat.ble 30 blk then (if Nat.ble 35 blk then (if Nat.ble 37 blk then (if Nat.ble 38 blk then (if Nat.ble 39 blk then wSlice_39 else wSlice_38) else wSlice_37) else (if Nat.ble 36 blk then wSlice_36 else wSlice_35)) else (if Nat.ble 32 blk then (if Nat.ble 33 blk then (if Nat.ble 34 blk then wSlice_34 else wSlice_33) else wSlice_32) else (if Nat.ble 31 blk then wSlice_31 else wSlice_30))) else (if Nat.ble 25 blk then (if Nat.ble 27 blk then (if Nat.ble 28 blk then (if Nat.ble 29 blk then wSlice_29 else wSlice_28) else wSlice_27) else (if Nat.ble 26 blk then wSlice_26 else wSlice_25)) else (if Nat.ble 22 blk then (if Nat.ble 23 blk then (if Nat.ble 24 blk then wSlice_24 else wSlice_23) else wSlice_22) else (if Nat.ble 21 blk then wSlice_21 else wSlice_20)))) else (if Nat.ble 10 blk then (if Nat.ble 15 blk then (if Nat.ble 17 blk then (if Nat.ble 18 blk then (if Nat.ble 19 blk then wSlice_19 else wSlice_18) else wSlice_17) else (if Nat.ble 16 blk then wSlice_16 else wSlice_15)) else (if Nat.ble 12 blk then (if Nat.ble 13 blk then (if Nat.ble 14 blk then wSlice_14 else wSlice_13) else wSlice_12) else (if Nat.ble 11 blk then wSlice_11 else wSlice_10))) else (if Nat.ble 5 blk then (if Nat.ble 7 blk then (if Nat.ble 8 blk then (if Nat.ble 9 blk then wSlice_9 else wSlice_8) else wSlice_7) else (if Nat.ble 6 blk then wSlice_6 else wSlice_5)) else (if Nat.ble 2 blk then (if Nat.ble 3 blk then (if Nat.ble 4 blk then wSlice_4 else wSlice_3) else wSlice_2) else (if Nat.ble 1 blk then wSlice_1 else wSlice_0)))))))

def label (s : State) : Nat :=
  (getLabelSlice (s.val >>> 9) >>> (128 * (s.val &&& 511))) % 2^128

def next (s : State) (c o : Bool) : State :=
  Fin.ofNat numStates ((getEdgeSlice (s.val >>> 10) >>> (16 * (4 * (s.val &&& 1023) + 2 * c.toNat + o.toNat))) % 65536)

def rowMask : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

def weightRow (s : State) : Nat :=
  (getWSlice (s.val >>> 4) >>> (5120 * (s.val &&& 15))) &&& rowMask

def digit (x i : Nat) := (x >>> (20 * i)) % 2^20

def route : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (d, m) :: steps, x =>
    let y := route steps x
    y ^^^ ((y ^^^ (y >>> (20 * d))) &&& m)

def stages : List (Nat × Nat) := [
  (64, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (32, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (16, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (8, 0xffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000),
  (4, 0xffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000ffffffffffffffffffff00000000000000000000),
  (2, 0xffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000ffffffffff0000000000),
  (1, 0xfffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000fffff00000)]

def windowMask : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def smallMask : Nat := 0x3fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff03fff
def slackMask : Nat := 0x7fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff07fff

def crop (x : Nat) := x &&& windowMask
def halfRow (s : State) (parity : Nat) := crop (route stages (weightRow s >>> (20 * parity)))
def parentRow (s : State) (c : Bool) := crop (weightRow s >>> (20 * (128 * c.toNat)))

def compareRows (x y z : Nat) : Bool :=
  let slack := 19 * z - 16 * (x + y)
  (x &&& smallMask == x) && (y &&& smallMask == y) && (z &&& smallMask == z) &&
    (slack &&& slackMask == slack) && (16 * (x + y) + slack == 19 * z)

def checkState (s : State) (c : Bool) (e : Nat) :=
  compareRows (halfRow (next s c false) e) (halfRow (next s c true) e) (parentRow s c)

def stateChecked (i : Nat) : Bool :=
  let s := Fin.ofNat numStates i
  (checkState s false 0 && checkState s false 1) &&
  (checkState s true 0 && checkState s true 1)

def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allBelow f n

theorem allBelow_at {f : Nat → Bool} {n i : Nat}
    (ok : allBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨last, rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases eq : i = n
    · exact eq ▸ last
    · exact ih rest (by omega)

def allRange (f : Nat → Bool) (base : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => f (base + n) && allRange f base n

theorem allRange_at {f : Nat → Bool} {base len i : Nat}
    (hlo : base ≤ i) (ok : allRange f base len = true) (hhi : i < base + len) : f i = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    obtain ⟨last, rest⟩ := Bool.and_eq_true_iff.mp ok
    by_cases eq : i = base + len
    · exact eq ▸ last
    · exact ih rest (by omega)

def stripStep (x : Nat) (c i : Bool) : Nat :=
  let v := c.toNat + 2 * x + 256 * i.toNat
  (v ^^^ ((v >>> 1) ||| (v >>> 2))) % 128

def acceptsStep (source zeroTarget oneTarget : Nat) (c : Bool) (x : Nat) : Bool :=
  let target := if c || x.testBit 0 then oneTarget else zeroTarget
  !source.testBit x || (target.testBit (stripStep x c false) && target.testBit (stripStep x c true))

def stateStep (s : State) (c : Bool) : Bool :=
  allBelow (acceptsStep (label s) (label (next s c false)) (label (next s c true)) c) 128

def stateStepBoth (i : Nat) : Bool :=
  let s := Fin.ofNat numStates i
  stateStep s false && stateStep s true

def termPotOk (i : Nat) : Bool := i == 1 || decide (1024 ≤ digit (weightRow (Fin.ofNat numStates i)) 0)

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySeven
