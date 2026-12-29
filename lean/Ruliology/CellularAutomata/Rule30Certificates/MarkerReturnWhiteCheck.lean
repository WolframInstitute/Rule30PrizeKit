module

public import Ruliology.CellularAutomata.Rule30Certificates.MarkerReturnCore

/-!
# First-return table for the white starting phase

`init_white` checks the initial marker states and `white_stages` verifies
all 16 transitions used by `Rule30EastMarkerReturns.strip_return_iff`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EastMarkerReturns
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
theorem init_white:table false 0=initial:=by decide +kernel
theorem white_stage_0:checkStage false 0=true:=by decide +kernel
theorem white_stage_1:checkStage false 1=true:=by decide +kernel
theorem white_stage_2:checkStage false 2=true:=by decide +kernel
theorem white_stage_3:checkStage false 3=true:=by decide +kernel
theorem white_stage_4:checkStage false 4=true:=by decide +kernel
theorem white_stage_5:checkStage false 5=true:=by decide +kernel
theorem white_stage_6:checkStage false 6=true:=by decide +kernel
theorem white_stage_7:checkStage false 7=true:=by decide +kernel
theorem white_stage_8:checkStage false 8=true:=by decide +kernel
theorem white_stage_9:checkStage false 9=true:=by decide +kernel
theorem white_stage_10:checkStage false 10=true:=by decide +kernel
theorem white_stage_11:checkStage false 11=true:=by decide +kernel
theorem white_stage_12:checkStage false 12=true:=by decide +kernel
theorem white_stage_13:checkStage false 13=true:=by decide +kernel
theorem white_stage_14:checkStage false 14=true:=by decide +kernel
theorem white_stage_15:checkStage false 15=true:=by decide +kernel

theorem white_stages (i:Nat) (hi:i<16):checkStage false i=true:=by
  have E:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15:=by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact white_stage_0
  · exact white_stage_1
  · exact white_stage_2
  · exact white_stage_3
  · exact white_stage_4
  · exact white_stage_5
  · exact white_stage_6
  · exact white_stage_7
  · exact white_stage_8
  · exact white_stage_9
  · exact white_stage_10
  · exact white_stage_11
  · exact white_stage_12
  · exact white_stage_13
  · exact white_stage_14
  · exact white_stage_15
end Ruliology.CellularAutomata.Rule30EastMarkerReturns
