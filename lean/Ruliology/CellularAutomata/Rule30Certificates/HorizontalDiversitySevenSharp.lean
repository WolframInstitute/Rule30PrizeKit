module
public import Ruliology.CellularAutomata.Rule30HorizontalWords
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpBase
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck0
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck1
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck2
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck3
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck4
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck5
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck6
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck7
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck8
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck9
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck10
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck11
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck12
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck13
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck14
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck15
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck16
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck17
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck18
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck19
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck20
public import Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharpCheck21

/-! Seven eastern cells and 11 bits of center lookahead (`13/11`, constant `10`, `2714` compressed states).
The kernel checks the physical transitions and all local integer inequalities. -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1500000000

@[expose] public section
namespace Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
open Ruliology.CellularAutomata Rule30Jen Rule30Realization
open Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversity (segment)

private def prefixCons (b : Bool) (q : Prefix) : Prefix :=
  Fin.ofNat 2048 (1024 * b.toNat + q.val / 2)

private def forecast : List Bool → Prefix
  | [] => 0
  | b :: bs => prefixCons b (forecast bs)

private theorem digit_lt (x i : Nat) : digit x i < 2^20 := Nat.mod_lt _ (by decide)

private theorem digit_and (x y i : Nat) : digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

private theorem digit_xor (x y i : Nat) : digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  simp only [digit, Nat.shiftRight_xor_distrib, ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_xor_distrib_right]

private theorem digit_shift (v k j : Nat) : digit (v >>> (20 * k)) j = digit v (k + j) := by
  simp only [digit, Nat.mul_add, Nat.shiftRight_add]

private theorem full_lane (x i : Nat) : digit x i &&& (2^20 - 1) = digit x i :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (digit_lt x i)

private def address : List (Nat × Nat) → Nat → Nat
  | [], i => i
  | (d, m) :: steps, i => address steps (if digit m i = 0 then i else d + i)

private def validRoute : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (d, m) :: steps, i =>
    if digit m i = 0 then validRoute steps i
    else decide (digit m i = 2^20 - 1) && validRoute steps (d + i)

private theorem route_get (steps : List (Nat × Nat)) (x i : Nat) (valid : validRoute steps i = true) :
    digit (route steps x) i = digit x (address steps i) := by
  induction steps generalizing i with
  | nil => rfl
  | cons step steps ih =>
    obtain ⟨d, m⟩ := step
    by_cases off : digit m i = 0
    · simp only [validRoute, off, ite_true] at valid
      simpa only [route, address, digit_xor, digit_and, off, ite_true, Nat.and_zero, Nat.xor_zero] using ih i valid
    · simp only [validRoute, off, ite_false, Bool.and_eq_true, decide_eq_true_eq] at valid
      have masked (y z j : Nat) : (digit y i ^^^ digit z j) &&& (2^20 - 1) = digit y i ^^^ digit z j :=
        Nat.and_two_pow_sub_one_of_lt_two_pow (Nat.xor_lt_two_pow (digit_lt _ _) (digit_lt _ _))
      rw [address, ite_eq_right off]
      simp only [route, digit_xor, digit_and, digit_shift, valid.1, masked,
        ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      exact ih (d + i) valid.2

private theorem split_digit (v : Nat) : digit v 0 + 1048576 * (v >>> 20) = v := by
  simpa [digit, Nat.shiftRight_eq_div_pow] using Nat.mod_add_div v 1048576

private theorem packed_le {n x y z d : Nat} (eq : 11 * (x + y) + d = 13 * z)
    (bounded : ∀ j < n, digit x j ≤ 16383 ∧ digit y j ≤ 16383 ∧ digit z j ≤ 16383 ∧ digit d j ≤ 32767)
    {i : Nat} (hi : i < n) : 11 * (digit x i + digit y i) ≤ 13 * digit z i := by
  induction n generalizing x y z d i with
  | zero => omega
  | succ n ih =>
    obtain ⟨bx, by', bz, bd⟩ := bounded 0 (by omega)
    have hx := split_digit x
    have hy := split_digit y
    have hz := split_digit z
    have hd := split_digit d
    have tail : 11 * ((x >>> 20) + (y >>> 20)) + (d >>> 20) = 13 * (z >>> 20) := by omega
    cases i with
    | zero => omega
    | succ i =>
      have shift (v j : Nat) : digit (v >>> 20) j = digit v (j + 1) := by
        simpa [Nat.add_comm] using digit_shift v 1 j
      have bounds (j : Nat) (hj : j < n) :
          digit (x >>> 20) j ≤ 16383 ∧ digit (y >>> 20) j ≤ 16383 ∧
          digit (z >>> 20) j ≤ 16383 ∧ digit (d >>> 20) j ≤ 32767 := by
        simpa only [shift] using bounded (j + 1) (by omega)
      simpa only [shift] using ih tail bounds (i := i) (by omega)

private def W (q : Prefix) (s : State) : Nat := digit (weightRow s) q.val

private def pack (a b d e f g h : Bool) : Nat :=
  a.toNat + 2 * b.toNat + 4 * d.toNat + 8 * e.toNat + 16 * f.toNat + 32 * g.toNat + 64 * h.toNat

private def accepts (s : State) (a b d e f g h : Bool) : Bool :=
  (label s).testBit (pack a b d e f g h)

private theorem pack_spec : ∀ (a b d e f g h : Bool),
    pack a b d e f g h < 128 ∧ (pack a b d e f g h).testBit 0 = a := by decide +kernel

private theorem stripStep_spec : ∀ (a b d e f g h c i : Bool),
    stripStep (pack a b d e f g h) c i =
      pack (rule c a b) (rule a b d) (rule b d e) (rule d e f) (rule e f g) (rule f g h) (rule g h i) := by decide +kernel

private theorem stateSteps_at (i : Nat) (hi : i < numStates) : stateStepBoth i = true := by
  have hns : numStates = 2714 := rfl
  if h0 : i < 128 then exact allRange_at (by omega) steps_chunk_0 h0
  else if h1 : i < 256 then exact allRange_at (by omega) steps_chunk_1 h1
  else if h2 : i < 384 then exact allRange_at (by omega) steps_chunk_2 h2
  else if h3 : i < 512 then exact allRange_at (by omega) steps_chunk_3 h3
  else if h4 : i < 640 then exact allRange_at (by omega) steps_chunk_4 h4
  else if h5 : i < 768 then exact allRange_at (by omega) steps_chunk_5 h5
  else if h6 : i < 896 then exact allRange_at (by omega) steps_chunk_6 h6
  else if h7 : i < 1024 then exact allRange_at (by omega) steps_chunk_7 h7
  else if h8 : i < 1152 then exact allRange_at (by omega) steps_chunk_8 h8
  else if h9 : i < 1280 then exact allRange_at (by omega) steps_chunk_9 h9
  else if h10 : i < 1408 then exact allRange_at (by omega) steps_chunk_10 h10
  else if h11 : i < 1536 then exact allRange_at (by omega) steps_chunk_11 h11
  else if h12 : i < 1664 then exact allRange_at (by omega) steps_chunk_12 h12
  else if h13 : i < 1792 then exact allRange_at (by omega) steps_chunk_13 h13
  else if h14 : i < 1920 then exact allRange_at (by omega) steps_chunk_14 h14
  else if h15 : i < 2048 then exact allRange_at (by omega) steps_chunk_15 h15
  else if h16 : i < 2176 then exact allRange_at (by omega) steps_chunk_16 h16
  else if h17 : i < 2304 then exact allRange_at (by omega) steps_chunk_17 h17
  else if h18 : i < 2432 then exact allRange_at (by omega) steps_chunk_18 h18
  else if h19 : i < 2560 then exact allRange_at (by omega) steps_chunk_19 h19
  else if h20 : i < 2688 then exact allRange_at (by omega) steps_chunk_20 h20
  else if h21 : i < 2714 then exact allRange_at (by omega) steps_chunk_21 h21
  else omega

private theorem transition_sound (s : State) (c a b d e f g h i : Bool)
    (accepted : accepts s a b d e f g h = true) :
    accepts (next s c (c || a)) (rule c a b) (rule a b d) (rule b d e) (rule d e f) (rule e f g) (rule f g h) (rule g h i) = true := by
  have eq : Fin.ofNat numStates s.val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  have both := stateSteps_at s.val s.isLt
  change (stateStep (Fin.ofNat numStates s.val) false && stateStep (Fin.ofNat numStates s.val) true) = true at both
  rw [eq] at both
  have ok : stateStep s c = true := by
    cases c
    · exact (Bool.and_eq_true_iff.mp both).1
    · exact (Bool.and_eq_true_iff.mp both).2
  have input := pack_spec a b d e f g h
  have hstep := allBelow_at ok input.1
  change (label s).testBit (pack a b d e f g h) = true at accepted
  simp only [acceptsStep, accepted, input.2, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hstep
  change (label (next s c (c || a))).testBit (pack (rule c a b) (rule a b d) (rule b d e) (rule d e f) (rule e f g) (rule f g h) (rule g h i)) = true
  rw [← stripStep_spec]
  cases arm : c || a <;> cases i <;> simp [arm] at hstep ⊢
  all_goals first | exact hstep.1 | exact hstep.2

private theorem initial_accepts : ∀ a b d e f g h, accepts 0 a b d e f g h = true := by decide +kernel
private theorem empty_rejects : ∀ a b d e f g h, accepts 1 a b d e f g h = false := by decide +kernel

private theorem addresses_raw : allBelow (fun j =>
    validRoute stages j && (address stages j == 2 * j)) 1024 = true := by decide +kernel

private theorem addresses (i : Fin 1024) :
    validRoute stages i.val = true ∧ address stages i.val = 2 * i.val := by
  have h := allBelow_at addresses_raw i.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h

private theorem masks_raw : allBelow (fun j =>
    (digit windowMask j == 2^20 - 1) &&
    (digit smallMask j == 16383) &&
    (digit slackMask j == 32767)) 1024 = true := by decide +kernel

private theorem masks (i : Fin 1024) :
    digit windowMask i.val = 2^20 - 1 ∧ digit smallMask i.val = 16383 ∧ digit slackMask i.val = 32767 := by
  have h := allBelow_at masks_raw i.isLt
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem crop_digit (x : Nat) (i : Fin 1024) : digit (crop x) i.val = digit x i.val := by
  rw [crop, digit_and, (masks i).1, full_lane]

private theorem half_digit (s : State) (e : Nat) (i : Fin 1024) :
    digit (halfRow s e) i.val = digit (weightRow s) (e + 2 * i.val) := by
  rw [halfRow, crop_digit, route_get _ _ _ (addresses i).1, (addresses i).2, digit_shift]

private theorem parent_digit (s : State) (c : Bool) (i : Fin 1024) :
    digit (parentRow s c) i.val = digit (weightRow s) (1024 * c.toNat + i.val) := by
  rw [parentRow, crop_digit, digit_shift]

private theorem fits_digit {v mask : Nat} (eq : v &&& mask = v) (j : Nat) :
    digit v j ≤ digit mask j := by
  have h := congrArg (fun u => digit u j) eq
  rw [digit_and] at h
  rw [← h]
  exact Nat.and_le_right

private theorem compareRows_sound {x y z : Nat} (ok : compareRows x y z = true) (i : Fin 1024) :
    11 * (digit x i.val + digit y i.val) ≤ 13 * digit z i.val := by
  simp only [compareRows, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hx, hy⟩, hz⟩, hd⟩, eq⟩ := ok
  apply packed_le (n := 1024) eq _ i.isLt
  intro j hj
  obtain ⟨_, small, slack⟩ := masks ⟨j, hj⟩
  exact ⟨small ▸ fits_digit hx j, small ▸ fits_digit hy j,
    small ▸ fits_digit hz j, slack ▸ fits_digit hd j⟩

private theorem checked_at (i : Nat) (hi : i < numStates) : stateChecked i = true := by
  have hns : numStates = 2714 := rfl
  if h0 : i < 64 then exact allRange_at (by omega) checked_chunk_0 h0
  else if h1 : i < 128 then exact allRange_at (by omega) checked_chunk_1 h1
  else if h2 : i < 192 then exact allRange_at (by omega) checked_chunk_2 h2
  else if h3 : i < 256 then exact allRange_at (by omega) checked_chunk_3 h3
  else if h4 : i < 320 then exact allRange_at (by omega) checked_chunk_4 h4
  else if h5 : i < 384 then exact allRange_at (by omega) checked_chunk_5 h5
  else if h6 : i < 448 then exact allRange_at (by omega) checked_chunk_6 h6
  else if h7 : i < 512 then exact allRange_at (by omega) checked_chunk_7 h7
  else if h8 : i < 576 then exact allRange_at (by omega) checked_chunk_8 h8
  else if h9 : i < 640 then exact allRange_at (by omega) checked_chunk_9 h9
  else if h10 : i < 704 then exact allRange_at (by omega) checked_chunk_10 h10
  else if h11 : i < 768 then exact allRange_at (by omega) checked_chunk_11 h11
  else if h12 : i < 832 then exact allRange_at (by omega) checked_chunk_12 h12
  else if h13 : i < 896 then exact allRange_at (by omega) checked_chunk_13 h13
  else if h14 : i < 960 then exact allRange_at (by omega) checked_chunk_14 h14
  else if h15 : i < 1024 then exact allRange_at (by omega) checked_chunk_15 h15
  else if h16 : i < 1088 then exact allRange_at (by omega) checked_chunk_16 h16
  else if h17 : i < 1152 then exact allRange_at (by omega) checked_chunk_17 h17
  else if h18 : i < 1216 then exact allRange_at (by omega) checked_chunk_18 h18
  else if h19 : i < 1280 then exact allRange_at (by omega) checked_chunk_19 h19
  else if h20 : i < 1344 then exact allRange_at (by omega) checked_chunk_20 h20
  else if h21 : i < 1408 then exact allRange_at (by omega) checked_chunk_21 h21
  else if h22 : i < 1472 then exact allRange_at (by omega) checked_chunk_22 h22
  else if h23 : i < 1536 then exact allRange_at (by omega) checked_chunk_23 h23
  else if h24 : i < 1600 then exact allRange_at (by omega) checked_chunk_24 h24
  else if h25 : i < 1664 then exact allRange_at (by omega) checked_chunk_25 h25
  else if h26 : i < 1728 then exact allRange_at (by omega) checked_chunk_26 h26
  else if h27 : i < 1792 then exact allRange_at (by omega) checked_chunk_27 h27
  else if h28 : i < 1856 then exact allRange_at (by omega) checked_chunk_28 h28
  else if h29 : i < 1920 then exact allRange_at (by omega) checked_chunk_29 h29
  else if h30 : i < 1984 then exact allRange_at (by omega) checked_chunk_30 h30
  else if h31 : i < 2048 then exact allRange_at (by omega) checked_chunk_31 h31
  else if h32 : i < 2112 then exact allRange_at (by omega) checked_chunk_32 h32
  else if h33 : i < 2176 then exact allRange_at (by omega) checked_chunk_33 h33
  else if h34 : i < 2240 then exact allRange_at (by omega) checked_chunk_34 h34
  else if h35 : i < 2304 then exact allRange_at (by omega) checked_chunk_35 h35
  else if h36 : i < 2368 then exact allRange_at (by omega) checked_chunk_36 h36
  else if h37 : i < 2432 then exact allRange_at (by omega) checked_chunk_37 h37
  else if h38 : i < 2496 then exact allRange_at (by omega) checked_chunk_38 h38
  else if h39 : i < 2560 then exact allRange_at (by omega) checked_chunk_39 h39
  else if h40 : i < 2624 then exact allRange_at (by omega) checked_chunk_40 h40
  else if h41 : i < 2688 then exact allRange_at (by omega) checked_chunk_41 h41
  else if h42 : i < 2714 then exact allRange_at (by omega) checked_chunk_42 h42
  else omega

private theorem potential_step (s : State) (q : Prefix) (c : Bool) :
    11 * (W q (next s c false) + W q (next s c true)) ≤ 13 * W (prefixCons c q) s := by
  have eq : Fin.ofNat numStates s.val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  have h := checked_at s.val s.isLt
  change ((checkState (Fin.ofNat numStates s.val) false 0 && checkState (Fin.ofNat numStates s.val) false 1) &&
    (checkState (Fin.ofNat numStates s.val) true 0 && checkState (Fin.ofNat numStates s.val) true 1)) = true at h
  rw [eq] at h
  simp only [Bool.and_eq_true] at h
  let r : Fin 1024 := ⟨q.val / 2, by have := q.isLt; omega⟩
  have parity : q.val % 2 = 0 ∨ q.val % 2 = 1 := by omega
  have ok : checkState s c (q.val % 2) = true := by
    rcases parity with p | p <;> rw [p] <;> cases c
    · exact h.1.1
    · exact h.2.1
    · exact h.1.2
    · exact h.2.2
  have budget := compareRows_sound ok r
  rw [half_digit, half_digit, parent_digit] at budget
  have child : q.val % 2 + 2 * r.val = q.val := Nat.mod_add_div _ _
  have parent : (prefixCons c q).val = 1024 * c.toNat + r.val := by
    apply Nat.mod_eq_of_lt
    have := q.isLt
    cases c <;> simp <;> omega
  simpa only [W, child, parent] using budget

private theorem initial_potential_raw : allBelow (fun j => decide (digit (weightRow 0) j ≤ 10240)) 2048 = true := by decide +kernel

private theorem initial_potential (q : Prefix) : W q 0 ≤ 10240 :=
  of_decide_eq_true (allBelow_at initial_potential_raw q.isLt)

private theorem termPot_at (i : Nat) (hi : i < numStates) : termPotOk i = true := by
  have hns : numStates = 2714 := rfl
  if h0 : i < 128 then exact allRange_at (by omega) term_chunk_0 h0
  else if h1 : i < 256 then exact allRange_at (by omega) term_chunk_1 h1
  else if h2 : i < 384 then exact allRange_at (by omega) term_chunk_2 h2
  else if h3 : i < 512 then exact allRange_at (by omega) term_chunk_3 h3
  else if h4 : i < 640 then exact allRange_at (by omega) term_chunk_4 h4
  else if h5 : i < 768 then exact allRange_at (by omega) term_chunk_5 h5
  else if h6 : i < 896 then exact allRange_at (by omega) term_chunk_6 h6
  else if h7 : i < 1024 then exact allRange_at (by omega) term_chunk_7 h7
  else if h8 : i < 1152 then exact allRange_at (by omega) term_chunk_8 h8
  else if h9 : i < 1280 then exact allRange_at (by omega) term_chunk_9 h9
  else if h10 : i < 1408 then exact allRange_at (by omega) term_chunk_10 h10
  else if h11 : i < 1536 then exact allRange_at (by omega) term_chunk_11 h11
  else if h12 : i < 1664 then exact allRange_at (by omega) term_chunk_12 h12
  else if h13 : i < 1792 then exact allRange_at (by omega) term_chunk_13 h13
  else if h14 : i < 1920 then exact allRange_at (by omega) term_chunk_14 h14
  else if h15 : i < 2048 then exact allRange_at (by omega) term_chunk_15 h15
  else if h16 : i < 2176 then exact allRange_at (by omega) term_chunk_16 h16
  else if h17 : i < 2304 then exact allRange_at (by omega) term_chunk_17 h17
  else if h18 : i < 2432 then exact allRange_at (by omega) term_chunk_18 h18
  else if h19 : i < 2560 then exact allRange_at (by omega) term_chunk_19 h19
  else if h20 : i < 2688 then exact allRange_at (by omega) term_chunk_20 h20
  else if h21 : i < 2714 then exact allRange_at (by omega) term_chunk_21 h21
  else omega

private theorem terminal_potential (s : State) (hs : s ≠ 1) : 1024 ≤ W 0 s := by
  have eq : Fin.ofNat numStates s.val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  have h := termPot_at s.val s.isLt
  change (s.val == 1 || decide (1024 ≤ W 0 (Fin.ofNat numStates s.val))) = true at h
  rw [eq] at h
  have hne : (s.val == 1) = false := beq_false_of_ne (fun hv => hs (Fin.ext hv))
  rw [hne, Bool.false_or] at h
  exact of_decide_eq_true h

def words : List Bool → State → List (List Bool)
  | [], s => if s = 1 then [] else [[]]
  | c :: bs, s =>
    (words bs (next s c false)).map (false :: ·) ++
    (words bs (next s c true)).map (true :: ·)

private theorem bound (c : List Bool) (s : State) :
    1024 * (words c s).length * 11^c.length ≤ W (forecast c) s * 13^c.length := by
  induction c generalizing s with
  | nil =>
    by_cases h : s = 1
    · simp [words, h]
    · simpa [words, h, forecast] using terminal_potential s h
  | cons b bs ih =>
    let t := next s b false
    let u := next s b true
    have h := Nat.add_le_add (ih t) (ih u)
    have budget := potential_step s (forecast bs) b
    simp only [words, List.length_append, List.length_map, List.length_cons, forecast, Nat.pow_succ]
    change 1024 * ((words bs t).length + (words bs u).length) * (11^bs.length * 11) ≤ _
    calc
      _ = 11 * (1024 * (words bs t).length * 11^bs.length +
          1024 * (words bs u).length * 11^bs.length) := by simp [Nat.mul_add, Nat.add_mul]; ac_rfl
      _ ≤ 11 * (W (forecast bs) t * 13^bs.length + W (forecast bs) u * 13^bs.length) :=
        Nat.mul_le_mul_left 11 h
      _ = (11 * (W (forecast bs) t + W (forecast bs) u)) * 13^bs.length := by rw [Nat.mul_assoc, Nat.add_mul]
      _ ≤ (13 * W (prefixCons b (forecast bs)) s) * 13^bs.length := Nat.mul_le_mul_right _ budget
      _ = _ := by ac_rfl

theorem masked_word_count (c : List Bool) :
    (words c 0).length * 11^c.length ≤ 10 * 13^c.length := by
  have h := Nat.le_trans (bound c 0) (Nat.mul_le_mul_right (13^c.length) (initial_potential (forecast c)))
  rw [Nat.mul_assoc] at h
  omega

private theorem mem_strip (x : Int → Bool) (t n : Nat) (s : State)
    (hs : accepts s (evol x t 1) (evol x t 2) (evol x t 3) (evol x t 4) (evol x t 5) (evol x t 6) (evol x t 7) = true) :
    segment (fun k => evol x k 0 || evol x k 1) t n ∈ words (segment (fun k => evol x k 0) t n) s := by
  induction n generalizing t s with
  | zero =>
    have h : s ≠ 1 := by
      rintro rfl
      rw [empty_rejects] at hs
      contradiction
    simp [Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversity.segment, words, h]
  | succ n ih =>
    have hn := transition_sound s (evol x t 0) _ _ _ _ _ _ _ (evol x t 8) hs
    have hm := ih (t + 1) _ hn
    simp only [Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversity.segment, words, List.mem_append, List.mem_map]
    cases h : evol x t 0 || evol x t 1
    · exact Or.inl ⟨_, by simpa only [h] using hm, rfl⟩
    · exact Or.inr ⟨_, by simpa only [h] using hm, rfl⟩

theorem observations_mem (x : Int → Bool) (t n : Nat) :
    segment (fun k => evol x k 0 || evol x k 1) t n ∈ words (segment (fun k => evol x k 0) t n) 0 :=
  mem_strip x t n 0 (initial_accepts _ _ _ _ _ _ _)

theorem genuine_channel_bound (c : List Bool) :
    ∃ candidates : List (List Bool), candidates.length * 11^c.length ≤ 10 * 13^c.length ∧
      ∀ (x : Int → Bool) (t : Nat), segment (fun k => evol x k 0) t c.length = c →
        segment (fun k => evol x k 0 || evol x k 1) t c.length ∈ candidates := by
  refine ⟨words c 0, masked_word_count c, ?_⟩
  intro x t hc
  simpa only [hc] using observations_mem x t c.length

end Ruliology.CellularAutomata.Rule30Certificates.HorizontalDiversitySevenSharp
