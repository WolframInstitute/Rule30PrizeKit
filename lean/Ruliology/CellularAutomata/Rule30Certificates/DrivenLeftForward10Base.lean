module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardBase
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Data0
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Data1
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Data2

/-!
# Rule 30: depth-10 driven left forward trace (`bCap = 110`, `t = 89..142`) base verifier
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

def numFwd10Groups : Nat := 145387
def numBase89Groups : Nat := 2631
def LayerOff10Packed : Nat := 0x237eb237de237d0237c0237ad237972377d2375f2373b23711236e0236a7236662361b235c623564234f123467233c1232f92320c230f422fa522e1422c31229e0226f72233f21e712182d20fe9204e01f5d61e1271c45619bda1760f1527d1312e111f80f4bc0d96e0bfdb0a8380924807e2306b5405a1604a2403b4e02db4020fd0154400a47000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def layerOff10 (t : Nat) : Nat := (LayerOff10Packed >>> (20 * t)) &&& 1048575

def getG10Slice (blk : Nat) : Nat :=
  if Nat.ble 384 blk then getG10Slice_2 blk
  else if Nat.ble 192 blk then getG10Slice_1 blk
  else getG10Slice_0 blk

def getGroup10Raw (idx : Nat) : Nat :=
  (getG10Slice (idx >>> 8) >>> (216 * (idx &&& 255))) &&& ((1 <<< 216) - 1)

def grp10P (g : Nat) : Nat := g &&& ((1 <<< 104) - 1)
def grp10S (g : Nat) : Nat := (g >>> 104) &&& 0xffffffffffffffff
def grp10Tgt0 (g : Nat) : Nat := (g >>> 168) &&& 1048575
def grp10Tgt1 (g : Nat) : Nat := (g >>> 188) &&& 1048575
def grp10T (g : Nat) : Nat := (g >>> 208) &&& 255

def group10CoversMask (w g m : Nat) : Bool :=
  (grp10P g == (m &&& ((1 <<< w) - 1))) && (grp10S g).testBit ((m >>> w) &&& 63) && Nat.ble (m + 1) (1 <<< (w + 6))

def checkBase89 (j : Nat) : Bool :=
  let gOld := getGroupRaw (layerOff 89 + j)
  let gNew := getGroup10Raw (layerOff10 89 + j)
  (grp10P gNew == grpP gOld) && ((grpS gOld &&& grp10S gNew) == grpS gOld)

def checkFwd10Group (idx : Nat) : Bool :=
  let g := getGroup10Raw idx
  let t := grp10T g
  let p := grp10P g
  let s := grp10S g
  let t0 := grp10Tgt0 g
  let t1 := grp10Tgt1 g
  let len := if Nat.ble (t + 2) 110 then t + 2 else 110
  let w := len - 6
  Nat.ble 89 t && Nat.ble t 142 &&
  Nat.ble (layerOff10 t) idx && Nat.ble (idx + 1) (layerOff10 (t + 1)) &&
  Nat.ble (p + 1) (1 <<< w) &&
  if Nat.ble 142 t then true
  else if Nat.ble 108 t then
    let req := imgCap (p.testBit 102) (p.testBit 103) s
    let gt0 := getGroup10Raw t0
    Nat.ble (layerOff10 (t + 1)) t0 && Nat.ble (t0 + 1) (layerOff10 (t + 2)) &&
    (grp10P gt0 == stepKFwd 104 p) && ((req &&& grp10S gt0) == req)
  else
    let im := imgGrow (p.testBit (w - 1)) s
    let reqE := im &&& 0xffffffffffffffff
    let reqO := (im >>> 64) &&& 0xffffffffffffffff
    let pCore := stepKFwd w p
    let pEven := pCore + (if xor (p.testBit (w - 2)) (p.testBit (w - 1)) then 1 <<< w else 0)
    let pOdd := pCore + (if !(p.testBit (w - 2)) then 1 <<< w else 0)
    ((reqE == 0) || (let gt0 := getGroup10Raw t0; Nat.ble (layerOff10 (t + 1)) t0 && Nat.ble (t0 + 1) (layerOff10 (t + 2)) && (grp10P gt0 == pEven) && ((reqE &&& grp10S gt0) == reqE))) &&
    ((reqO == 0) || (let gt1 := getGroup10Raw t1; Nat.ble (layerOff10 (t + 1)) t1 && Nat.ble (t1 + 1) (layerOff10 (t + 2)) && (grp10P gt1 == pOdd) && ((reqO &&& grp10S gt1) == reqO)))

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
