module

public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardBase
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardCheck0
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardCheck1
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardCheck2
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardCheck3
public import Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForwardCheck4

/-! Aggregated forward `bCap = 91` trace certificate and byte-slice lookup soundness. -/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward

private def growByteOk (b1 : Bool) (bi : Nat) : Bool :=
  allBelow (fun v => allBelow (fun k =>
    !v.testBit k || ((lookupGrowByte b1 bi v &&& growAtom b1 (8 * bi + k)) == growAtom b1 (8 * bi + k))) 8) 256

private theorem growBytes_ok :
    allBelow (fun bi => growByteOk false bi && growByteOk true bi) 8 = true := by
  decide +kernel

private def capByteOk (b2 b1 : Bool) (bi : Nat) : Bool :=
  allBelow (fun v => allBelow (fun k =>
    !v.testBit k || ((lookupCapByte b2 b1 bi v &&& capAtom b2 b1 (8 * bi + k)) == capAtom b2 b1 (8 * bi + k))) 8) 256

private theorem capBytes_ok :
    allBelow (fun bi =>
      capByteOk false false bi && capByteOk false true bi &&
      capByteOk true false bi && capByteOk true true bi) 8 = true := by
  decide +kernel

theorem imgGrow_has_atom (b1 : Bool) (s u : Nat) (hu : u < 64) (hs : s.testBit u = true)
    {q : Nat} (hq : (growAtom b1 u).testBit q = true) : (imgGrow b1 s).testBit q = true := by
  let bi := u / 8
  let k := u % 8
  have hbi : bi < 8 := by dsimp [bi]; omega
  have hk : k < 8 := by dsimp [k]; omega
  let v := (s >>> (8 * bi)) &&& 255
  have hv_lt : v < 256 := by
    dsimp [v]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hvk : v.testBit k = true := by
    dsimp [v]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_shiftRight,
      show 8 * bi + k = u by dsimp [bi, k]; omega]
    exact hs
  have hrow := allBelow_at growBytes_ok hbi
  simp only [Bool.and_eq_true] at hrow
  have hbok : growByteOk b1 bi = true := by cases b1; exact hrow.1; exact hrow.2
  have hv_ok := allBelow_at hbok hv_lt
  have hk_ok := allBelow_at hv_ok hk
  rw [hvk, Bool.not_true, Bool.false_or, beq_iff_eq,
    show 8 * bi + k = u by dsimp [bi, k]; omega] at hk_ok
  have hbit : (lookupGrowByte b1 bi v).testBit q = true := by
    have hc := congrArg (fun x => x.testBit q) hk_ok
    rw [Nat.testBit_and, hq, Bool.and_true] at hc
    exact hc
  have hcases : bi = 0 ∨ bi = 1 ∨ bi = 2 ∨ bi = 3 ∨ bi = 4 ∨ bi = 5 ∨ bi = 6 ∨ bi = 7 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · dsimp [v] at hbit; rw [h0, Nat.mul_zero, Nat.shiftRight_zero] at hbit; simp [imgGrow, hbit]
  · dsimp [v] at hbit; rw [h1] at hbit; simp [imgGrow, hbit]
  · dsimp [v] at hbit; rw [h2] at hbit; simp [imgGrow, hbit]
  · dsimp [v] at hbit; rw [h3] at hbit; simp [imgGrow, hbit]
  · dsimp [v] at hbit; rw [h4] at hbit; simp [imgGrow, hbit]
  · dsimp [v] at hbit; rw [h5] at hbit; simp [imgGrow, hbit]
  · dsimp [v] at hbit; rw [h6] at hbit; simp [imgGrow, hbit]
  · dsimp [v] at hbit; rw [h7] at hbit; simp [imgGrow, hbit]

theorem imgCap_has_atom (b2 b1 : Bool) (s u : Nat) (hu : u < 64) (hs : s.testBit u = true)
    {q : Nat} (hq : (capAtom b2 b1 u).testBit q = true) : (imgCap b2 b1 s).testBit q = true := by
  let bi := u / 8
  let k := u % 8
  have hbi : bi < 8 := by dsimp [bi]; omega
  have hk : k < 8 := by dsimp [k]; omega
  let v := (s >>> (8 * bi)) &&& 255
  have hv_lt : v < 256 := by
    dsimp [v]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hvk : v.testBit k = true := by
    dsimp [v]
    rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_shiftRight,
      show 8 * bi + k = u by dsimp [bi, k]; omega]
    exact hs
  have hrow := allBelow_at capBytes_ok hbi
  simp only [Bool.and_eq_true] at hrow
  have hbok : capByteOk b2 b1 bi = true := by
    cases b2 <;> cases b1
    · exact hrow.1.1.1
    · exact hrow.1.1.2
    · exact hrow.1.2
    · exact hrow.2
  have hv_ok := allBelow_at hbok hv_lt
  have hk_ok := allBelow_at hv_ok hk
  rw [hvk, Bool.not_true, Bool.false_or, beq_iff_eq,
    show 8 * bi + k = u by dsimp [bi, k]; omega] at hk_ok
  have hbit : (lookupCapByte b2 b1 bi v).testBit q = true := by
    have hc := congrArg (fun x => x.testBit q) hk_ok
    rw [Nat.testBit_and, hq, Bool.and_true] at hc
    exact hc
  have hcases : bi = 0 ∨ bi = 1 ∨ bi = 2 ∨ bi = 3 ∨ bi = 4 ∨ bi = 5 ∨ bi = 6 ∨ bi = 7 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · dsimp [v] at hbit; rw [h0, Nat.mul_zero, Nat.shiftRight_zero] at hbit; simp [imgCap, hbit]
  · dsimp [v] at hbit; rw [h1] at hbit; simp [imgCap, hbit]
  · dsimp [v] at hbit; rw [h2] at hbit; simp [imgCap, hbit]
  · dsimp [v] at hbit; rw [h3] at hbit; simp [imgCap, hbit]
  · dsimp [v] at hbit; rw [h4] at hbit; simp [imgCap, hbit]
  · dsimp [v] at hbit; rw [h5] at hbit; simp [imgCap, hbit]
  · dsimp [v] at hbit; rw [h6] at hbit; simp [imgCap, hbit]
  · dsimp [v] at hbit; rw [h7] at hbit; simp [imgCap, hbit]

theorem checkFwdGroup_of_lt {idx : Nat} (h : idx < numFwdGroups) : checkFwdGroup idx = true := by
  have hlim : numFwdGroups = 42212 := rfl
  if h0 : idx < 1024 then exact allRange_at (by omega) fwd_chunk_0 h0
  else if h1 : idx < 2048 then exact allRange_at (by omega) fwd_chunk_1 h1
  else if h2 : idx < 3072 then exact allRange_at (by omega) fwd_chunk_2 h2
  else if h3 : idx < 4096 then exact allRange_at (by omega) fwd_chunk_3 h3
  else if h4 : idx < 5120 then exact allRange_at (by omega) fwd_chunk_4 h4
  else if h5 : idx < 6144 then exact allRange_at (by omega) fwd_chunk_5 h5
  else if h6 : idx < 7168 then exact allRange_at (by omega) fwd_chunk_6 h6
  else if h7 : idx < 8192 then exact allRange_at (by omega) fwd_chunk_7 h7
  else if h8 : idx < 9216 then exact allRange_at (by omega) fwd_chunk_8 h8
  else if h9 : idx < 10240 then exact allRange_at (by omega) fwd_chunk_9 h9
  else if h10 : idx < 11264 then exact allRange_at (by omega) fwd_chunk_10 h10
  else if h11 : idx < 12288 then exact allRange_at (by omega) fwd_chunk_11 h11
  else if h12 : idx < 13312 then exact allRange_at (by omega) fwd_chunk_12 h12
  else if h13 : idx < 14336 then exact allRange_at (by omega) fwd_chunk_13 h13
  else if h14 : idx < 15360 then exact allRange_at (by omega) fwd_chunk_14 h14
  else if h15 : idx < 16384 then exact allRange_at (by omega) fwd_chunk_15 h15
  else if h16 : idx < 17408 then exact allRange_at (by omega) fwd_chunk_16 h16
  else if h17 : idx < 18432 then exact allRange_at (by omega) fwd_chunk_17 h17
  else if h18 : idx < 19456 then exact allRange_at (by omega) fwd_chunk_18 h18
  else if h19 : idx < 20480 then exact allRange_at (by omega) fwd_chunk_19 h19
  else if h20 : idx < 21504 then exact allRange_at (by omega) fwd_chunk_20 h20
  else if h21 : idx < 22528 then exact allRange_at (by omega) fwd_chunk_21 h21
  else if h22 : idx < 23552 then exact allRange_at (by omega) fwd_chunk_22 h22
  else if h23 : idx < 24576 then exact allRange_at (by omega) fwd_chunk_23 h23
  else if h24 : idx < 25600 then exact allRange_at (by omega) fwd_chunk_24 h24
  else if h25 : idx < 26624 then exact allRange_at (by omega) fwd_chunk_25 h25
  else if h26 : idx < 27648 then exact allRange_at (by omega) fwd_chunk_26 h26
  else if h27 : idx < 28672 then exact allRange_at (by omega) fwd_chunk_27 h27
  else if h28 : idx < 29696 then exact allRange_at (by omega) fwd_chunk_28 h28
  else if h29 : idx < 30720 then exact allRange_at (by omega) fwd_chunk_29 h29
  else if h30 : idx < 31744 then exact allRange_at (by omega) fwd_chunk_30 h30
  else if h31 : idx < 32768 then exact allRange_at (by omega) fwd_chunk_31 h31
  else if h32 : idx < 33792 then exact allRange_at (by omega) fwd_chunk_32 h32
  else if h33 : idx < 34816 then exact allRange_at (by omega) fwd_chunk_33 h33
  else if h34 : idx < 35840 then exact allRange_at (by omega) fwd_chunk_34 h34
  else if h35 : idx < 36864 then exact allRange_at (by omega) fwd_chunk_35 h35
  else if h36 : idx < 37888 then exact allRange_at (by omega) fwd_chunk_36 h36
  else if h37 : idx < 38912 then exact allRange_at (by omega) fwd_chunk_37 h37
  else if h38 : idx < 39936 then exact allRange_at (by omega) fwd_chunk_38 h38
  else if h39 : idx < 40960 then exact allRange_at (by omega) fwd_chunk_39 h39
  else if h40 : idx < 41984 then exact allRange_at (by omega) fwd_chunk_40 h40
  else if h41 : idx < 42212 then exact allRange_at (by omega) fwd_chunk_41 h41
  else omega

end Ruliology.CellularAutomata.Rule30Certificates.DrivenLeftForward
