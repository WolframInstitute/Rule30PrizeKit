module

public import Ruliology.CellularAutomata.Rule30Certificates.MarkerReturnCore

/-!
# First-return table for the black starting phase

`init_black` checks the initial marker states and `black_stages` verifies
all 17 transitions used by `Rule30EastMarkerReturns.strip_return_iff`.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30EastMarkerReturns
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
theorem init_black:table true 0=initial:=by decide +kernel

theorem black_stage_0:checkStage true 0=true:=by decide +kernel
theorem black_stage_1:checkStage true 1=true:=by decide +kernel
theorem black_stage_2:checkStage true 2=true:=by decide +kernel
theorem black_stage_3:checkStage true 3=true:=by decide +kernel
theorem black_stage_4:checkStage true 4=true:=by decide +kernel
theorem black_stage_5:checkStage true 5=true:=by decide +kernel
theorem black_stage_6:checkStage true 6=true:=by decide +kernel
theorem black_stage_7:checkStage true 7=true:=by decide +kernel
theorem black_stage_8:checkStage true 8=true:=by decide +kernel
theorem black_stage_9:checkStage true 9=true:=by decide +kernel
theorem black_stage_10:checkStage true 10=true:=by decide +kernel
theorem black_stage_11:checkStage true 11=true:=by decide +kernel
theorem black_stage_12:checkStage true 12=true:=by decide +kernel
theorem black_stage_13:checkStage true 13=true:=by decide +kernel
theorem black_stage_14:checkStage true 14=true:=by decide +kernel
theorem black_stage_15:checkStage true 15=true:=by decide +kernel
theorem black_stage_16:checkStage true 16=true:=by decide +kernel

theorem black_stages (i:Nat) (hi:i<17):checkStage true i=true:=by
  have E:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15∨i=16:=by omega
  rcases E with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact black_stage_0
  · exact black_stage_1
  · exact black_stage_2
  · exact black_stage_3
  · exact black_stage_4
  · exact black_stage_5
  · exact black_stage_6
  · exact black_stage_7
  · exact black_stage_8
  · exact black_stage_9
  · exact black_stage_10
  · exact black_stage_11
  · exact black_stage_12
  · exact black_stage_13
  · exact black_stage_14
  · exact black_stage_15
  · exact black_stage_16

end Ruliology.CellularAutomata.Rule30EastMarkerReturns
