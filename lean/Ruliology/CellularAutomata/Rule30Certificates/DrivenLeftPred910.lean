module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPredBase
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10Base
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9Base

/-!
# Rule 30: Right-truncation-minimized predecessor DAG certificates for `k = 9` (`81 + 19` nodes) and `k = 10` (`100` nodes)
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred910
open Ruliology.CellularAutomata.Rule30DrivenLeftDepthTwo
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward10
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftExc9
open Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred

structure TrimmedDagNode where
  rem : Nat
  edgeM : Nat
  rMask : Nat
  c00 : Nat
  lo00 : Nat
  c01 : Nat
  lo01 : Nat
  c10 : Nat
  lo10 : Nat
  c11 : Nat
  lo11 : Nat

def checkTrimmedBranch (getNode : Nat → TrimmedDagNode) (dagOff : Nat → Nat)
    (rem edgeM rMask : Nat) (b0 br : Bool) (ch lo : Nat) : Bool :=
  let cnd := getNode ch
  let cM := cnd.edgeM
  Nat.ble (dagOff (rem - 1)) ch && Nat.ble (ch + 1) (dagOff rem) &&
  Nat.ble 1 cM && Nat.ble (cM + 1) edgeM &&
  let s := edgeM - 1 - cM
  Nat.ble (lo + 1) (1 <<< s) &&
  validPredEdge edgeM rMask b0 br (lo + (cnd.rMask <<< s))

def checkTrimmedNode (k : Nat) (getNode : Nat → TrimmedDagNode) (dagOff : Nat → Nat) (idx : Nat) : Bool :=
  let nd := getNode idx
  let rem := nd.rem
  Nat.ble rem k && Nat.ble (dagOff rem) idx && Nat.ble (idx + 1) (dagOff (rem + 1)) &&
  if rem == 0 then
    Nat.ble 1 nd.edgeM && nd.rMask.testBit (nd.edgeM - 1)
  else
    checkTrimmedBranch getNode dagOff rem nd.edgeM nd.rMask false false nd.c00 nd.lo00 &&
    checkTrimmedBranch getNode dagOff rem nd.edgeM nd.rMask false true nd.c01 nd.lo01 &&
    checkTrimmedBranch getNode dagOff rem nd.edgeM nd.rMask true false nd.c10 nd.lo10 &&
    checkTrimmedBranch getNode dagOff rem nd.edgeM nd.rMask true true nd.c11 nd.lo11

def numNodes9Bulk : Nat := 81
def dagOff9Bulk : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 8
  | 4 => 12
  | 5 => 22
  | 6 => 34
  | 7 => 48
  | 8 => 60
  | 9 => 69
  | 10 => 81
  | _ => 81

def getNode9Bulk (idx : Nat) : TrimmedDagNode :=
  if Nat.ble 40 idx then
    if Nat.ble 60 idx then
      if Nat.ble 70 idx then
        if Nat.ble 75 idx then
          if Nat.ble 78 idx then
            if Nat.ble 79 idx then
              if Nat.ble 80 idx then
                ⟨9, 110, 0x32172d4dc4dcd012b590fca99cda, 66, 59020, 66, 59018, 66, 59019, 66, 59019⟩
              else
                ⟨9, 107, 0x642e5a9b89b9a0256b21f95339e, 66, 7396, 66, 7378, 66, 7379, 66, 7379⟩
            else
              ⟨9, 104, 0xc85cb5371373404ad643f2a672, 66, 924, 66, 922, 66, 923, 66, 923⟩
          else
            if Nat.ble 76 idx then
              if Nat.ble 77 idx then
                ⟨9, 103, 0x642e5a9b89b9a0256b21f9533a, 66, 460, 66, 458, 66, 459, 66, 459⟩
              else
                ⟨9, 99, 0x6473c7a3f43f3a305ea3a3142, 68, 124, 68, 122, 68, 123, 68, 123⟩
            else
              ⟨9, 96, 0xc8e78f47e87e7460bd47462a, 68, 12, 68, 10, 68, 11, 68, 11⟩
        else
          if Nat.ble 72 idx then
            if Nat.ble 73 idx then
              if Nat.ble 74 idx then
                ⟨9, 96, 0xc85cb53286e8cb26ccd2b252, 67, 28, 67, 26, 67, 27, 67, 27⟩
              else
                ⟨9, 91, 0x6f34e9792f93983ea57983a, 63, 12, 63, 10, 63, 11, 63, 11⟩
            else
              ⟨9, 90, 0x37b38b0d819838da342d8da, 61, 167564, 61, 167562, 61, 167563, 61, 167563⟩
          else
            if Nat.ble 71 idx then
              ⟨9, 90, 0x37b38b0ced10bfb631be4d6, 65, 4, 64, 2, 64, 3, 64, 3⟩
            else
              ⟨9, 86, 0x3239e3d08bbd92283a270a, 62, 12, 62, 10, 62, 11, 62, 11⟩
      else
        if Nat.ble 65 idx then
          if Nat.ble 67 idx then
            if Nat.ble 68 idx then
              if Nat.ble 69 idx then
                ⟨9, 81, 0x1bcd3a5eecc8dbafcbb9e, 60, 3300, 60, 3282, 60, 3283, 60, 3283⟩
              else
                ⟨8, 91, 0x6f34e9792f93983ea57983a, 57, 12, 57, 10, 57, 11, 57, 11⟩
            else
              ⟨8, 90, 0x37b38b0d819838da342d8da, 52, 167564, 52, 167562, 52, 167563, 52, 167563⟩
          else
            if Nat.ble 66 idx then
              ⟨8, 90, 0x37b38b0ced10bfb631be4d6, 59, 4, 58, 2, 58, 3, 58, 3⟩
            else
              ⟨8, 86, 0x3239e3d08bbd92283a270a, 56, 12, 56, 10, 56, 11, 56, 11⟩
        else
          if Nat.ble 62 idx then
            if Nat.ble 63 idx then
              if Nat.ble 64 idx then
                ⟨8, 85, 0x191cf1e845dec9141d1386, 56, 4, 53, 258, 53, 259, 53, 259⟩
              else
                ⟨8, 85, 0x190b96a6e26e68095ac87e, 54, 4, 55, 2, 55, 3, 55, 3⟩
            else
              ⟨8, 81, 0x1bcd3a5eecc8dbafcbb9e, 51, 3300, 51, 3282, 51, 3283, 51, 3283⟩
          else
            if Nat.ble 61 idx then
              ⟨8, 71, 0x6473c7a3f43f3a305e, 49, 100, 49, 82, 49, 83, 49, 83⟩
            else
              ⟨8, 67, 0x642e5a99437465936, 50, 4, 48, 2, 48, 3, 48, 3⟩
    else
      if Nat.ble 50 idx then
        if Nat.ble 55 idx then
          if Nat.ble 57 idx then
            if Nat.ble 58 idx then
              if Nat.ble 59 idx then
                ⟨7, 86, 0x3239e3d08bbd92283a270a, 47, 12, 47, 10, 47, 11, 47, 11⟩
              else
                ⟨7, 85, 0x191cf1e845dec9141d1386, 47, 4, 44, 258, 44, 259, 44, 259⟩
            else
              ⟨7, 85, 0x190b96a6e26e68095ac87e, 45, 4, 46, 2, 46, 3, 46, 3⟩
          else
            if Nat.ble 56 idx then
              ⟨7, 81, 0x1bcd3a5eecc8dbafcbb9e, 42, 3300, 42, 3282, 42, 3283, 42, 3283⟩
            else
              ⟨7, 81, 0x1bd9c58676885fdb18df2, 35, 144763036, 35, 144763034, 35, 144763035, 35, 144763035⟩
        else
          if Nat.ble 52 idx then
            if Nat.ble 53 idx then
              if Nat.ble 54 idx then
                ⟨7, 80, 0xdece2c33b442fed8c702, 35, 72382972, 35, 72382970, 35, 72382971, 35, 72382971⟩
              else
                ⟨7, 72, 0xde69d2f76646dd7e5e, 42, 4, 43, 2, 43, 3, 43, 3⟩
            else
              ⟨7, 71, 0x6473c7a3f43f3a305e, 40, 100, 40, 82, 40, 83, 40, 83⟩
          else
            if Nat.ble 51 idx then
              ⟨7, 67, 0x642e5a99437465936, 41, 4, 39, 2, 39, 3, 39, 3⟩
            else
              ⟨7, 63, 0x6f67161b033071c2, 36, 124, 36, 122, 36, 123, 36, 123⟩
      else
        if Nat.ble 45 idx then
          if Nat.ble 47 idx then
            if Nat.ble 48 idx then
              if Nat.ble 49 idx then
                ⟨7, 63, 0x6f34e9792f93983e, 38, 4, 34, 18, 34, 19, 34, 19⟩
              else
                ⟨7, 62, 0x37b38b0d819838da, 37, 12, 37, 10, 37, 11, 37, 11⟩
            else
              ⟨6, 81, 0x1bcd3a5eecc8dbafcbb9e, 32, 3300, 32, 3282, 32, 3283, 32, 3283⟩
          else
            if Nat.ble 46 idx then
              ⟨6, 81, 0x1bd9c58676885fdb18df2, 27, 144763036, 27, 144763034, 27, 144763035, 27, 144763035⟩
            else
              ⟨6, 80, 0xdece2c33b442fed8c702, 27, 72382972, 27, 72382970, 27, 72382971, 27, 72382971⟩
        else
          if Nat.ble 42 idx then
            if Nat.ble 43 idx then
              if Nat.ble 44 idx then
                ⟨6, 72, 0xde69d2f76646dd7e5e, 32, 4, 33, 2, 33, 3, 33, 3⟩
              else
                ⟨6, 68, 0xc85cb53286e8cb26a, 31, 12, 31, 10, 31, 11, 31, 11⟩
            else
              ⟨6, 67, 0x642e5a99437465936, 31, 4, 30, 2, 30, 3, 30, 3⟩
          else
            if Nat.ble 41 idx then
              ⟨6, 63, 0x6f67161b033071c2, 22, 2072188, 22, 2072186, 22, 2072187, 22, 2072187⟩
            else
              ⟨6, 63, 0x6f34e9792f93983e, 29, 4, 26, 18, 26, 19, 26, 19⟩
  else
    if Nat.ble 20 idx then
      if Nat.ble 30 idx then
        if Nat.ble 35 idx then
          if Nat.ble 37 idx then
            if Nat.ble 38 idx then
              if Nat.ble 39 idx then
                ⟨6, 62, 0x37b38b0d819838da, 22, 1035916, 22, 1035914, 22, 1035915, 22, 1035915⟩
              else
                ⟨6, 58, 0x32172d4dc4e10fa, 28, 12, 28, 10, 28, 11, 28, 11⟩
            else
              ⟨6, 55, 0x6473c7a3f43f3a, 25, 460, 25, 458, 25, 459, 25, 459⟩
          else
            if Nat.ble 36 idx then
              ⟨6, 54, 0x3239e3d1fa1f9e, 25, 228, 25, 210, 25, 211, 25, 211⟩
            else
              ⟨6, 51, 0x6473c7a1177b2, 24, 28, 24, 26, 24, 27, 24, 27⟩
        else
          if Nat.ble 32 idx then
            if Nat.ble 33 idx then
              if Nat.ble 34 idx then
                ⟨6, 51, 0x642e5a9b89b9a, 23, 268, 23, 266, 23, 267, 23, 267⟩
              else
                ⟨5, 68, 0xc85cb53286e8cb26a, 21, 12, 21, 10, 21, 11, 21, 11⟩
            else
              ⟨5, 67, 0x642e5a99437465936, 21, 4, 20, 2, 20, 3, 20, 3⟩
          else
            if Nat.ble 31 idx then
              ⟨5, 63, 0x6f67161b033071c2, 16, 2072188, 16, 2072186, 16, 2072187, 16, 2072187⟩
            else
              ⟨5, 62, 0x37b38b0d819838da, 16, 1035916, 16, 1035914, 16, 1035915, 16, 1035915⟩
      else
        if Nat.ble 25 idx then
          if Nat.ble 27 idx then
            if Nat.ble 28 idx then
              if Nat.ble 29 idx then
                ⟨5, 58, 0x32172d4dc4e10fa, 19, 12, 19, 10, 19, 11, 19, 11⟩
              else
                ⟨5, 52, 0xdece2c33b9f02, 13, 68092, 13, 68090, 13, 68091, 13, 68091⟩
            else
              ⟨5, 51, 0x6473c7a1177b2, 18, 28, 18, 26, 18, 27, 18, 27⟩
          else
            if Nat.ble 26 idx then
              ⟨5, 51, 0x642e5a9b89b9a, 17, 268, 17, 266, 17, 267, 17, 267⟩
            else
              ⟨5, 44, 0xde69d2f25f2, 15, 28, 15, 26, 15, 27, 15, 27⟩
        else
          if Nat.ble 22 idx then
            if Nat.ble 23 idx then
              if Nat.ble 24 idx then
                ⟨5, 43, 0x6f34e97bb32, 12, 540, 12, 538, 12, 539, 12, 539⟩
              else
                ⟨5, 39, 0x6f671619da, 13, 12, 13, 10, 13, 11, 13, 11⟩
            else
              ⟨5, 38, 0x3239e3d1fa, 14, 12, 14, 10, 14, 11, 14, 11⟩
          else
            if Nat.ble 21 idx then
              ⟨4, 63, 0x6f67161b033071c2, 11, 77210820220, 11, 77210820218, 11, 77210820219, 11, 77210820219⟩
            else
              ⟨4, 62, 0x37b38b0d819838da, 11, 38605409932, 11, 38605409930, 11, 38605409931, 11, 38605409931⟩
    else
      if Nat.ble 10 idx then
        if Nat.ble 15 idx then
          if Nat.ble 17 idx then
            if Nat.ble 18 idx then
              if Nat.ble 19 idx then
                ⟨4, 52, 0xdece2c33b9f02, 11, 34671100, 11, 34671098, 11, 34671099, 11, 34671099⟩
              else
                ⟨4, 43, 0x6f34e97bb32, 10, 51740, 10, 51738, 10, 51739, 10, 51739⟩
            else
              ⟨4, 39, 0x6f671619da, 11, 4236, 11, 4234, 11, 4235, 11, 4235⟩
          else
            if Nat.ble 16 idx then
              ⟨4, 38, 0x3239e3d1fa, 9, 7756, 9, 7754, 9, 7755, 9, 7755⟩
            else
              ⟨4, 37, 0x190b96a6e2, 8, 828, 8, 826, 8, 827, 8, 827⟩
        else
          if Nat.ble 12 idx then
            if Nat.ble 13 idx then
              if Nat.ble 14 idx then
                ⟨4, 32, 0xde69d2f2, 10, 28, 10, 26, 10, 27, 10, 27⟩
              else
                ⟨4, 32, 0xc8e78f42, 9, 124, 9, 122, 9, 123, 9, 123⟩
            else
              ⟨4, 32, 0xc85cb532, 8, 28, 8, 26, 8, 27, 8, 27⟩
          else
            if Nat.ble 11 idx then
              ⟨3, 25, 0x191cf1e, 3, 484, 3, 466, 3, 467, 3, 467⟩
            else
              ⟨3, 25, 0x190b96a, 7, 12, 7, 10, 7, 11, 7, 11⟩
      else
        if Nat.ble 5 idx then
          if Nat.ble 7 idx then
            if Nat.ble 8 idx then
              if Nat.ble 9 idx then
                ⟨3, 24, 0xde69d2, 4, 28, 4, 26, 4, 27, 4, 27⟩
              else
                ⟨3, 23, 0x6f6716, 6, 4, 5, 2, 5, 3, 5, 3⟩
            else
              ⟨2, 20, 0xdece2, 1, 1852, 1, 1850, 1, 1851, 1, 1851⟩
          else
            if Nat.ble 6 idx then
              ⟨2, 19, 0x6473a, 2, 460, 2, 458, 2, 459, 2, 459⟩
            else
              ⟨2, 18, 0x3239e, 2, 228, 2, 210, 2, 211, 2, 211⟩
        else
          if Nat.ble 2 idx then
            if Nat.ble 3 idx then
              if Nat.ble 4 idx then
                ⟨2, 18, 0x32172, 2, 412, 2, 410, 2, 411, 2, 411⟩
              else
                ⟨2, 14, 0x379a, 1, 12, 1, 10, 1, 11, 1, 11⟩
            else
              ⟨1, 8, 0xde, 0, 36, 0, 18, 0, 19, 0, 19⟩
          else
            if Nat.ble 1 idx then
              ⟨1, 6, 0x32, 0, 12, 0, 10, 0, 11, 0, 11⟩
            else
              ⟨0, 1, 0x1, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem dag9Bulk_ok : allBelow (checkTrimmedNode 9 getNode9Bulk dagOff9Bulk) numNodes9Bulk = true := by
  decide +kernel

def numNodes9Exc : Nat := 19
def dagOff9Exc : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | 6 => 8
  | 7 => 11
  | 8 => 14
  | 9 => 16
  | 10 => 19
  | _ => 19

def getNode9Exc (idx : Nat) : TrimmedDagNode :=
  if Nat.ble 9 idx then
    if Nat.ble 14 idx then
      if Nat.ble 16 idx then
        if Nat.ble 17 idx then
          if Nat.ble 18 idx then
            ⟨9, 128, 0xc85cb5371373404ad643f2a673e601be, 15, 36, 14, 15473048850, 14, 15473048851, 14, 15473048851⟩
          else
            ⟨9, 122, 0x32172d4dc4dcd012b590fca99cf9807, 15, 0, 14, 241766388, 14, 241766393, 14, 241766393⟩
        else
          ⟨9, 118, 0x32172d4dc4dcd012b590fca99cf982, 14, 15110396, 14, 15110394, 14, 15110395, 14, 15110395⟩
      else
        if Nat.ble 15 idx then
          ⟨8, 121, 0x1bd9c58676885fdb18df26ad084d002, 13, 8188, 13, 8186, 13, 8187, 13, 8187⟩
        else
          ⟨8, 90, 0x37b38b0ced10bfb631be4d6, 12, 4, 11, 2, 11, 3, 11, 3⟩
    else
      if Nat.ble 11 idx then
        if Nat.ble 12 idx then
          if Nat.ble 13 idx then
            ⟨7, 107, 0x6473c7a1177b2450744e162f7c2, 10, 636, 10, 634, 10, 635, 10, 635⟩
          else
            ⟨7, 86, 0x3239e3d08bbd92283a270a, 9, 12, 9, 10, 9, 11, 9, 11⟩
        else
          ⟨7, 85, 0x191cf1e845dec9141d1386, 9, 4, 8, 258, 8, 259, 8, 259⟩
      else
        if Nat.ble 10 idx then
          ⟨6, 94, 0x379a74bdd991b75f9773e3b2, 6, 26886428, 6, 26886426, 6, 26886427, 6, 26886427⟩
        else
          ⟨6, 81, 0x1bcd3a5eecc8dbafcbb9e, 6, 3300, 6, 3282, 6, 3283, 6, 3283⟩
  else
    if Nat.ble 4 idx then
      if Nat.ble 6 idx then
        if Nat.ble 7 idx then
          if Nat.ble 8 idx then
            ⟨6, 72, 0xde69d2f76646dd7e5e, 6, 4, 7, 2, 7, 3, 7, 3⟩
          else
            ⟨5, 68, 0xc85cb53286e8cb26a, 5, 12, 5, 10, 5, 11, 5, 11⟩
        else
          ⟨5, 67, 0x642e5a99437465936, 5, 4, 4, 2, 4, 3, 4, 3⟩
      else
        if Nat.ble 5 idx then
          ⟨4, 63, 0x6f67161b033071c2, 3, 77210820220, 3, 77210820218, 3, 77210820219, 3, 77210820219⟩
        else
          ⟨4, 62, 0x37b38b0d819838da, 3, 38605409932, 3, 38605409930, 3, 38605409931, 3, 38605409931⟩
    else
      if Nat.ble 2 idx then
        if Nat.ble 3 idx then
          ⟨3, 25, 0x191cf1e, 2, 484, 2, 466, 2, 467, 2, 467⟩
        else
          ⟨2, 14, 0x379a, 1, 12, 1, 10, 1, 11, 1, 11⟩
      else
        if Nat.ble 1 idx then
          ⟨1, 6, 0x32, 0, 12, 0, 10, 0, 11, 0, 11⟩
        else
          ⟨0, 1, 0x1, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem dag9Exc_ok : allBelow (checkTrimmedNode 9 getNode9Exc dagOff9Exc) numNodes9Exc = true := by
  decide +kernel

def numNodes10 : Nat := 100
def dagOff10 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 8
  | 4 => 12
  | 5 => 22
  | 6 => 34
  | 7 => 49
  | 8 => 66
  | 9 => 78
  | 10 => 89
  | 11 => 100
  | _ => 100

def getNode10 (idx : Nat) : TrimmedDagNode :=
  if Nat.ble 50 idx then
    if Nat.ble 75 idx then
      if Nat.ble 87 idx then
        if Nat.ble 93 idx then
          if Nat.ble 96 idx then
            if Nat.ble 98 idx then
              if Nat.ble 99 idx then
                ⟨10, 110, 0x37b38b0d819838da342d8dad9f3a, 85, 460, 85, 458, 85, 459, 85, 459⟩
              else
                ⟨10, 108, 0xde69d2f25f27307d4af3075ee36, 87, 4, 86, 2, 86, 3, 86, 3⟩
            else
              if Nat.ble 97 idx then
                ⟨10, 107, 0x6f34e9792f93983ea57983af718, 86, 0, 88, 0, 88, 1, 88, 1⟩
              else
                ⟨10, 106, 0x37b38b0d819838da342d8dad9f2, 85, 28, 85, 26, 85, 27, 85, 27⟩
          else
            if Nat.ble 94 idx then
              if Nat.ble 95 idx then
                ⟨10, 105, 0x1bd9c586c0cc1c6d1a16c6d6cfa, 85, 12, 85, 10, 85, 11, 85, 11⟩
              else
                ⟨10, 103, 0x642e5a9b89b9a0256b21f9533a, 81, 460, 81, 458, 81, 459, 81, 459⟩
            else
              ⟨10, 102, 0x379a74bdd991b75f9773d5fbd2, 84, 28, 84, 26, 84, 27, 84, 27⟩
        else
          if Nat.ble 90 idx then
            if Nat.ble 91 idx then
              if Nat.ble 92 idx then
                ⟨10, 99, 0x6473c7a3f43f3a305ea3a3142, 83, 124, 83, 122, 83, 123, 83, 123⟩
              else
                ⟨10, 96, 0xc85cb53286e8cb26ccd2b252, 82, 28, 82, 26, 82, 27, 82, 27⟩
            else
              ⟨10, 90, 0x37b38b0ced10bfb631be4d6, 80, 4, 79, 2, 79, 3, 79, 3⟩
          else
            if Nat.ble 88 idx then
              if Nat.ble 89 idx then
                ⟨10, 86, 0x3239e3d08bbd92283a270a, 78, 12, 78, 10, 78, 11, 78, 11⟩
              else
                ⟨9, 105, 0x190b96a6e26e68095ac87e59107, 77, 0, 76, 4, 76, 9, 76, 9⟩
            else
              ⟨9, 104, 0xc85cb5371373404ad643f2c882, 76, 4, 76, 2, 76, 3, 76, 3⟩
      else
        if Nat.ble 81 idx then
          if Nat.ble 84 idx then
            if Nat.ble 85 idx then
              if Nat.ble 86 idx then
                ⟨9, 103, 0x642e5a9b89b9a0256b21f9533a, 73, 460, 73, 458, 73, 459, 73, 459⟩
              else
                ⟨9, 99, 0x6473c7a3f43f3a305ea3a3142, 75, 124, 75, 122, 75, 123, 75, 123⟩
            else
              ⟨9, 96, 0xc85cb53286e8cb26ccd2b252, 74, 28, 74, 26, 74, 27, 74, 27⟩
          else
            if Nat.ble 82 idx then
              if Nat.ble 83 idx then
                ⟨9, 91, 0x6f34e9792f93983ea57983a, 70, 12, 70, 10, 70, 11, 70, 11⟩
              else
                ⟨9, 90, 0x37b38b0d819838da342d8da, 67, 167564, 67, 167562, 67, 167563, 67, 167563⟩
            else
              ⟨9, 90, 0x37b38b0ced10bfb631be4d6, 72, 4, 71, 2, 71, 3, 71, 3⟩
        else
          if Nat.ble 78 idx then
            if Nat.ble 79 idx then
              if Nat.ble 80 idx then
                ⟨9, 86, 0x3239e3d08bbd92283a270a, 69, 12, 69, 10, 69, 11, 69, 11⟩
              else
                ⟨9, 85, 0x191cf1e845dec9141d1386, 69, 4, 68, 258, 68, 259, 68, 259⟩
            else
              ⟨9, 81, 0x1bcd3a5eecc8dbafcbb9e, 66, 3300, 66, 3282, 66, 3283, 66, 3283⟩
          else
            if Nat.ble 76 idx then
              if Nat.ble 77 idx then
                ⟨8, 104, 0xdece2c33b442fed8c6f938de02, 63, 5116, 63, 5114, 63, 5115, 63, 5115⟩
              else
                ⟨8, 100, 0xdece2c33b442fed8c6f938ddf, 65, 0, 64, 4, 62, 137, 62, 137⟩
            else
              ⟨8, 91, 0x6f34e9792f93983ea57983a, 59, 12, 59, 10, 59, 11, 59, 11⟩
    else
      if Nat.ble 62 idx then
        if Nat.ble 68 idx then
          if Nat.ble 71 idx then
            if Nat.ble 73 idx then
              if Nat.ble 74 idx then
                ⟨8, 90, 0x37b38b0d819838da342d8da, 54, 167564, 54, 167562, 54, 167563, 54, 167563⟩
              else
                ⟨8, 90, 0x37b38b0ced10bfb631be4d6, 61, 4, 60, 2, 60, 3, 60, 3⟩
            else
              if Nat.ble 72 idx then
                ⟨8, 86, 0x3239e3d08bbd92283a270a, 58, 12, 58, 10, 58, 11, 58, 11⟩
              else
                ⟨8, 85, 0x191cf1e845dec9141d1386, 58, 4, 55, 258, 55, 259, 55, 259⟩
          else
            if Nat.ble 69 idx then
              if Nat.ble 70 idx then
                ⟨8, 85, 0x190b96a6e26e68095ac87e, 56, 4, 57, 2, 57, 3, 57, 3⟩
              else
                ⟨8, 81, 0x1bcd3a5eecc8dbafcbb9e, 52, 3300, 52, 3282, 52, 3283, 52, 3283⟩
            else
              ⟨8, 72, 0xde69d2f76646dd7e5e, 52, 4, 53, 2, 53, 3, 53, 3⟩
        else
          if Nat.ble 65 idx then
            if Nat.ble 66 idx then
              if Nat.ble 67 idx then
                ⟨8, 71, 0x6473c7a3f43f3a305e, 50, 100, 50, 82, 50, 83, 50, 83⟩
              else
                ⟨8, 67, 0x642e5a99437465936, 51, 4, 49, 2, 49, 3, 49, 3⟩
            else
              ⟨7, 99, 0x6473c7a1177b2450744e10652, 48, 28, 48, 26, 48, 27, 48, 27⟩
          else
            if Nat.ble 63 idx then
              if Nat.ble 64 idx then
                ⟨7, 95, 0x6473c7a1177b2450744e1066, 48, 0, 47, 8002, 47, 8003, 47, 8003⟩
              else
                ⟨7, 90, 0x3239e3d08bbd92283a27082, 47, 252, 47, 250, 47, 251, 47, 251⟩
            else
              ⟨7, 89, 0x191cf1e845dec9141d1373a, 44, 6604, 44, 6602, 44, 6603, 44, 6603⟩
      else
        if Nat.ble 56 idx then
          if Nat.ble 59 idx then
            if Nat.ble 60 idx then
              if Nat.ble 61 idx then
                ⟨7, 86, 0x3239e3d08bbd92283a270a, 47, 12, 47, 10, 47, 11, 47, 11⟩
              else
                ⟨7, 85, 0x191cf1e845dec9141d1386, 47, 4, 44, 258, 44, 259, 44, 259⟩
            else
              ⟨7, 85, 0x190b96a6e26e68095ac87e, 45, 4, 46, 2, 46, 3, 46, 3⟩
          else
            if Nat.ble 57 idx then
              if Nat.ble 58 idx then
                ⟨7, 81, 0x1bcd3a5eecc8dbafcbb9e, 42, 3300, 42, 3282, 42, 3283, 42, 3283⟩
              else
                ⟨7, 81, 0x1bd9c58676885fdb18df2, 35, 144763036, 35, 144763034, 35, 144763035, 35, 144763035⟩
            else
              ⟨7, 80, 0xdece2c33b442fed8c702, 35, 72382972, 35, 72382970, 35, 72382971, 35, 72382971⟩
        else
          if Nat.ble 53 idx then
            if Nat.ble 54 idx then
              if Nat.ble 55 idx then
                ⟨7, 72, 0xde69d2f76646dd7e5e, 42, 4, 43, 2, 43, 3, 43, 3⟩
              else
                ⟨7, 71, 0x6473c7a3f43f3a305e, 40, 100, 40, 82, 40, 83, 40, 83⟩
            else
              ⟨7, 68, 0xc85cb53286e8cb26a, 41, 12, 41, 10, 41, 11, 41, 11⟩
          else
            if Nat.ble 51 idx then
              if Nat.ble 52 idx then
                ⟨7, 67, 0x642e5a99437465936, 41, 4, 39, 2, 39, 3, 39, 3⟩
              else
                ⟨7, 63, 0x6f67161b033071c2, 36, 124, 36, 122, 36, 123, 36, 123⟩
            else
              ⟨7, 63, 0x6f34e9792f93983e, 38, 4, 34, 18, 34, 19, 34, 19⟩
  else
    if Nat.ble 25 idx then
      if Nat.ble 37 idx then
        if Nat.ble 43 idx then
          if Nat.ble 46 idx then
            if Nat.ble 48 idx then
              if Nat.ble 49 idx then
                ⟨7, 62, 0x37b38b0d819838da, 37, 12, 37, 10, 37, 11, 37, 11⟩
              else
                ⟨6, 93, 0x1bcd3a5eecc8dbafcbb9f01a, 32, 13443084, 32, 13443082, 32, 13443083, 32, 13443083⟩
            else
              if Nat.ble 47 idx then
                ⟨6, 81, 0x1bcd3a5eecc8dbafcbb9e, 32, 3300, 32, 3282, 32, 3283, 32, 3283⟩
              else
                ⟨6, 81, 0x1bd9c58676885fdb18df2, 27, 144763036, 27, 144763034, 27, 144763035, 27, 144763035⟩
          else
            if Nat.ble 44 idx then
              if Nat.ble 45 idx then
                ⟨6, 80, 0xdece2c33b442fed8c702, 27, 72382972, 27, 72382970, 27, 72382971, 27, 72382971⟩
              else
                ⟨6, 72, 0xde69d2f76646dd7e5e, 32, 4, 33, 2, 33, 3, 33, 3⟩
            else
              ⟨6, 68, 0xc85cb53286e8cb26a, 31, 12, 31, 10, 31, 11, 31, 11⟩
        else
          if Nat.ble 40 idx then
            if Nat.ble 41 idx then
              if Nat.ble 42 idx then
                ⟨6, 67, 0x642e5a99437465936, 31, 4, 30, 2, 30, 3, 30, 3⟩
              else
                ⟨6, 63, 0x6f67161b033071c2, 22, 2072188, 22, 2072186, 22, 2072187, 22, 2072187⟩
            else
              ⟨6, 63, 0x6f34e9792f93983e, 29, 4, 26, 18, 26, 19, 26, 19⟩
          else
            if Nat.ble 38 idx then
              if Nat.ble 39 idx then
                ⟨6, 62, 0x37b38b0d819838da, 22, 1035916, 22, 1035914, 22, 1035915, 22, 1035915⟩
              else
                ⟨6, 58, 0x32172d4dc4e10fa, 28, 12, 28, 10, 28, 11, 28, 11⟩
            else
              ⟨6, 55, 0x6473c7a3f43f3a, 25, 460, 25, 458, 25, 459, 25, 459⟩
      else
        if Nat.ble 31 idx then
          if Nat.ble 34 idx then
            if Nat.ble 35 idx then
              if Nat.ble 36 idx then
                ⟨6, 54, 0x3239e3d1fa1f9e, 25, 228, 25, 210, 25, 211, 25, 211⟩
              else
                ⟨6, 51, 0x6473c7a1177b2, 24, 28, 24, 26, 24, 27, 24, 27⟩
            else
              ⟨6, 51, 0x642e5a9b89b9a, 23, 268, 23, 266, 23, 267, 23, 267⟩
          else
            if Nat.ble 32 idx then
              if Nat.ble 33 idx then
                ⟨5, 68, 0xc85cb53286e8cb26a, 21, 12, 21, 10, 21, 11, 21, 11⟩
              else
                ⟨5, 67, 0x642e5a99437465936, 21, 4, 20, 2, 20, 3, 20, 3⟩
            else
              ⟨5, 63, 0x6f67161b033071c2, 16, 2072188, 16, 2072186, 16, 2072187, 16, 2072187⟩
        else
          if Nat.ble 28 idx then
            if Nat.ble 29 idx then
              if Nat.ble 30 idx then
                ⟨5, 62, 0x37b38b0d819838da, 16, 1035916, 16, 1035914, 16, 1035915, 16, 1035915⟩
              else
                ⟨5, 58, 0x32172d4dc4e10fa, 19, 12, 19, 10, 19, 11, 19, 11⟩
            else
              ⟨5, 52, 0xdece2c33b9f02, 13, 68092, 13, 68090, 13, 68091, 13, 68091⟩
          else
            if Nat.ble 26 idx then
              if Nat.ble 27 idx then
                ⟨5, 51, 0x6473c7a1177b2, 18, 28, 18, 26, 18, 27, 18, 27⟩
              else
                ⟨5, 51, 0x642e5a9b89b9a, 17, 268, 17, 266, 17, 267, 17, 267⟩
            else
              ⟨5, 44, 0xde69d2f25f2, 15, 28, 15, 26, 15, 27, 15, 27⟩
    else
      if Nat.ble 12 idx then
        if Nat.ble 18 idx then
          if Nat.ble 21 idx then
            if Nat.ble 23 idx then
              if Nat.ble 24 idx then
                ⟨5, 43, 0x6f34e97bb32, 12, 540, 12, 538, 12, 539, 12, 539⟩
              else
                ⟨5, 39, 0x6f671619da, 13, 12, 13, 10, 13, 11, 13, 11⟩
            else
              if Nat.ble 22 idx then
                ⟨5, 38, 0x3239e3d1fa, 14, 12, 14, 10, 14, 11, 14, 11⟩
              else
                ⟨4, 63, 0x6f67161b033071c2, 11, 77210820220, 11, 77210820218, 11, 77210820219, 11, 77210820219⟩
          else
            if Nat.ble 19 idx then
              if Nat.ble 20 idx then
                ⟨4, 62, 0x37b38b0d819838da, 11, 38605409932, 11, 38605409930, 11, 38605409931, 11, 38605409931⟩
              else
                ⟨4, 52, 0xdece2c33b9f02, 11, 34671100, 11, 34671098, 11, 34671099, 11, 34671099⟩
            else
              ⟨4, 43, 0x6f34e97bb32, 10, 51740, 10, 51738, 10, 51739, 10, 51739⟩
        else
          if Nat.ble 15 idx then
            if Nat.ble 16 idx then
              if Nat.ble 17 idx then
                ⟨4, 39, 0x6f671619da, 11, 4236, 11, 4234, 11, 4235, 11, 4235⟩
              else
                ⟨4, 38, 0x3239e3d1fa, 9, 7756, 9, 7754, 9, 7755, 9, 7755⟩
            else
              ⟨4, 37, 0x190b96a6e2, 8, 828, 8, 826, 8, 827, 8, 827⟩
          else
            if Nat.ble 13 idx then
              if Nat.ble 14 idx then
                ⟨4, 32, 0xde69d2f2, 10, 28, 10, 26, 10, 27, 10, 27⟩
              else
                ⟨4, 32, 0xc8e78f42, 9, 124, 9, 122, 9, 123, 9, 123⟩
            else
              ⟨4, 32, 0xc85cb532, 8, 28, 8, 26, 8, 27, 8, 27⟩
      else
        if Nat.ble 6 idx then
          if Nat.ble 9 idx then
            if Nat.ble 10 idx then
              if Nat.ble 11 idx then
                ⟨3, 25, 0x191cf1e, 3, 484, 3, 466, 3, 467, 3, 467⟩
              else
                ⟨3, 25, 0x190b96a, 7, 12, 7, 10, 7, 11, 7, 11⟩
            else
              ⟨3, 24, 0xde69d2, 4, 28, 4, 26, 4, 27, 4, 27⟩
          else
            if Nat.ble 7 idx then
              if Nat.ble 8 idx then
                ⟨3, 23, 0x6f6716, 6, 4, 5, 2, 5, 3, 5, 3⟩
              else
                ⟨2, 20, 0xdece2, 1, 1852, 1, 1850, 1, 1851, 1, 1851⟩
            else
              ⟨2, 19, 0x6473a, 2, 460, 2, 458, 2, 459, 2, 459⟩
        else
          if Nat.ble 3 idx then
            if Nat.ble 4 idx then
              if Nat.ble 5 idx then
                ⟨2, 18, 0x3239e, 2, 228, 2, 210, 2, 211, 2, 211⟩
              else
                ⟨2, 18, 0x32172, 2, 412, 2, 410, 2, 411, 2, 411⟩
            else
              ⟨2, 14, 0x379a, 1, 12, 1, 10, 1, 11, 1, 11⟩
          else
            if Nat.ble 1 idx then
              if Nat.ble 2 idx then
                ⟨1, 8, 0xde, 0, 36, 0, 18, 0, 19, 0, 19⟩
              else
                ⟨1, 6, 0x32, 0, 12, 0, 10, 0, 11, 0, 11⟩
            else
              ⟨0, 1, 0x1, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem dag10_ok : allBelow (checkTrimmedNode 10 getNode10 dagOff10) numNodes10 = true := by
  decide +kernel

def checkRootGroup9Bulk (j : Nat) : Bool :=
  let g := getGroup10Raw (layerOff10 133 + j)
  let p := grp10P g
  let s := grp10S g
  allBelow (fun u =>
    !s.testBit u ||
    let m := p + (u <<< 104)
    (m == excMask9) ||
    let rm := revMaskAux m 110
    anyRange (fun r =>
      let nd := getNode9Bulk r
      Nat.ble 1 nd.edgeM && Nat.ble nd.edgeM 110 && (nd.rMask == (rm >>> (110 - nd.edgeM))))
      (dagOff9Bulk 9) (dagOff9Bulk 10 - dagOff9Bulk 9)) 64

def checkRootGroup9Exc (j : Nat) : Bool :=
  let g := getExcGroupRaw (excOff 133 + j)
  let p := excP g
  let s := excS g
  allBelow (fun u =>
    !s.testBit u ||
    let m := p + (u <<< 122)
    let rm := revMaskAux m 128
    anyRange (fun r =>
      let nd := getNode9Exc r
      Nat.ble 1 nd.edgeM && Nat.ble nd.edgeM 128 && (nd.rMask == (rm >>> (128 - nd.edgeM))))
      (dagOff9Exc 9) (dagOff9Exc 10 - dagOff9Exc 9)) 64

def checkRootGroup10 (j : Nat) : Bool :=
  let g := getGroup10Raw (layerOff10 142 + j)
  let p := grp10P g
  let s := grp10S g
  allBelow (fun u =>
    !s.testBit u ||
    let m := p + (u <<< 104)
    let rm := revMaskAux m 110
    anyRange (fun r =>
      let nd := getNode10 r
      Nat.ble 1 nd.edgeM && Nat.ble nd.edgeM 110 && (nd.rMask == (rm >>> (110 - nd.edgeM))))
      (dagOff10 10) (dagOff10 11 - dagOff10 10)) 64

theorem roots9Bulk_ok : allBelow checkRootGroup9Bulk 49 = true := by decide +kernel
theorem roots9Exc_ok : allBelow checkRootGroup9Exc 4 = true := by decide +kernel
theorem roots10_ok : allBelow checkRootGroup10 13 = true := by decide +kernel

theorem checkRootGroup9Bulk_of_lt {j : Nat} (h : j < 49) : checkRootGroup9Bulk j = true :=
  allBelow_at roots9Bulk_ok h

theorem checkRootGroup9Exc_of_lt {j : Nat} (h : j < 4) : checkRootGroup9Exc j = true :=
  allBelow_at roots9Exc_ok h

theorem checkRootGroup10_of_lt {j : Nat} (h : j < 13) : checkRootGroup10 j = true :=
  allBelow_at roots10_ok h

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftPred910
