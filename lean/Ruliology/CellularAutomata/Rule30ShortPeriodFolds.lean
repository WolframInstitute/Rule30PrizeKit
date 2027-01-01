module

public import Ruliology.CellularAutomata.Rule30Certificates.ShortPeriodFoldsSeven
public import Ruliology.CellularAutomata.Rule30Certificates.ShortPeriodFoldsEightA
public import Ruliology.CellularAutomata.Rule30Certificates.ShortPeriodFoldsEightB
public import Ruliology.CellularAutomata.Rule30Certificates.ShortPeriodFoldsEightC
public import Ruliology.CellularAutomata.Rule30Certificates.ShortPeriodFoldsNineA
public import Ruliology.CellularAutomata.Rule30Certificates.ShortPeriodFoldsNineB

/-!
# Beside a column of period at most 9 no fold at distance 4 or more repeats

Take a first row with a leftmost black cell; the right half is arbitrary. Let column `i` have a period `P ≤ 9` from some tick on. **Then for every `b ≥ 4` the
fold of column `i` at distance `b`, the XOR of the cells `i - b` and `i + b`, is not eventually periodic** (`no_fold`).

**Proof.** A constant column does not occur. Any other column repeats one of 125 words, up to a shift (`cover`). For each word and each distance the theorem
`Rule30OneFoldSearch.not_periodic` needs a finite search. Beside each word there is a length, at most 50, from which on no white diagonal ends at a white tick of
the repeating part of the column. (A diagonal of length `b` has the cells `b, …, 1` to the right of the column, and the white tick comes after them.) For all
distances from there on one short search is enough; `Rule30FarFolds` has this argument for `b ≥ 60` and the periods up to 13. Each distance before it has a
search of its own, in `Rule30Certificates.ShortPeriodFoldsSeven` and the five modules for the lengths 8 and 9.

`Rule30FoldPairs.four_white` has distance 4 for every period, if the white runs of the column have at most four ticks.
`Rule30AllFolds` has every distance from 1 on beside `01` and `0111` and from 2 on beside `011` and `001`; from distance 3, 4 or 5 on also the XOR of the
cell `i + b` with any function of the nearer cells.

**Limits.** This gives no new exclusion of center words. Distance 3 is not covered: beside `0001` rows that separate can agree again,
by computation also with 16 more cells on the right.
At period 10 the search failed for two words and distance 5 with the settings we tried. For Rule 90 the statement is false.
-/

@[expose] public section

namespace Ruliology.CellularAutomata.Rule30ShortPeriodFolds
open Rule30Jen Rule30Realization Rule30FoldPairs Rule30OneFoldSearch Rule30Certificates.ShortPeriodFolds

/-- The words of length 2 to 9 that are not a repetition, one for each rotation class: length, word, and the word repeated at 18 places. -/
def words : List (Nat × Nat × Nat) :=
  [(2, 2, 174762), (3, 4, 149796), (3, 6, 224694), (4, 8, 559240), (4, 12, 838860), (4, 14, 978670), (5, 16, 541200), (5, 24, 811800), (5, 20,
  676500), (5, 28, 947100), (5, 26, 879450), (5, 30, 1014750), (6, 32, 133152), (6, 48, 199728), (6, 40, 166440), (6, 56, 233016), (6, 52, 216372),
  (6, 44, 183084), (6, 60, 249660), (6, 58, 241338), (6, 62, 257982), (7, 64, 1056832), (7, 96, 1585248), (7, 80, 1321040), (7, 112, 1849456), (7, 72,
  1188936), (7, 104, 1717352), (7, 88, 1453144), (7, 120, 1981560), (7, 100, 1651300), (7, 84, 1387092), (7, 116, 1915508), (7, 108, 1783404), (7, 92,
  1519196), (7, 124, 2047612), (7, 106, 1750378), (7, 122, 2014586), (7, 118, 1948534), (7, 126, 2080638), (8, 128, 8421504), (8, 192, 12632256), (8,
  160, 10526880), (8, 224, 14737632), (8, 144, 9474192), (8, 208, 13684944), (8, 176, 11579568), (8, 240, 15790320), (8, 200, 13158600), (8, 168,
  11053224), (8, 232, 15263976), (8, 152, 10000536), (8, 216, 14211288), (8, 184, 12105912), (8, 248, 16316664), (8, 164, 10790052), (8, 228,
  15000804), (8, 212, 13948116), (8, 180, 11842740), (8, 244, 16053492), (8, 172, 11316396), (8, 236, 15527148), (8, 220, 14474460), (8, 188,
  12369084), (8, 252, 16579836), (8, 234, 15395562), (8, 218, 14342874), (8, 250, 16448250), (8, 246, 16185078), (8, 254, 16711422), (9, 256, 131328),
  (9, 384, 196992), (9, 320, 164160), (9, 448, 229824), (9, 288, 147744), (9, 416, 213408), (9, 352, 180576), (9, 480, 246240), (9, 272, 139536), (9,
  400, 205200), (9, 336, 172368), (9, 464, 238032), (9, 304, 155952), (9, 432, 221616), (9, 368, 188784), (9, 496, 254448), (9, 392, 201096), (9, 328,
  168264), (9, 456, 233928), (9, 296, 151848), (9, 424, 217512), (9, 360, 184680), (9, 488, 250344), (9, 408, 209304), (9, 344, 176472), (9, 472,
  242136), (9, 312, 160056), (9, 440, 225720), (9, 376, 192888), (9, 504, 258552), (9, 420, 215460), (9, 356, 182628), (9, 484, 248292), (9, 404,
  207252), (9, 340, 174420), (9, 468, 240084), (9, 436, 223668), (9, 372, 190836), (9, 500, 256500), (9, 460, 235980), (9, 428, 219564), (9, 364,
  186732), (9, 492, 252396), (9, 348, 178524), (9, 476, 244188), (9, 444, 227772), (9, 380, 194940), (9, 508, 260604), (9, 426, 218538), (9, 490,
  251370), (9, 474, 243162), (9, 442, 226746), (9, 506, 259578), (9, 502, 257526), (9, 494, 253422), (9, 510, 261630)]

theorem certs : ∀ r ∈ words, ∀ b, 4 ≤ b → Cert r.1 r.2.1 b :=
  List.forall_mem_cons.2 ⟨run_sound (by decide) w01, List.forall_mem_cons.2 ⟨run_sound (by decide) w001, List.forall_mem_cons.2 ⟨run_sound (by decide)
  w011, List.forall_mem_cons.2 ⟨run_sound (by decide) w0001, List.forall_mem_cons.2 ⟨run_sound (by decide) w0011, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w0111, List.forall_mem_cons.2 ⟨run_sound (by decide) w00001, List.forall_mem_cons.2 ⟨run_sound (by decide) w00011,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w00101, List.forall_mem_cons.2 ⟨run_sound (by decide) w00111, List.forall_mem_cons.2 ⟨run_sound (by
  decide) w01011, List.forall_mem_cons.2 ⟨run_sound (by decide) w01111, List.forall_mem_cons.2 ⟨run_sound (by decide) w000001, List.forall_mem_cons.2
  ⟨run_sound (by decide) w000011, List.forall_mem_cons.2 ⟨run_sound (by decide) w000101, List.forall_mem_cons.2 ⟨run_sound (by decide) w000111,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w001011, List.forall_mem_cons.2 ⟨run_sound (by decide) w001101, List.forall_mem_cons.2 ⟨run_sound (by
  decide) w001111, List.forall_mem_cons.2 ⟨run_sound (by decide) w010111, List.forall_mem_cons.2 ⟨run_sound (by decide) w011111,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w0000001, List.forall_mem_cons.2 ⟨run_sound (by decide) w0000011, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w0000101, List.forall_mem_cons.2 ⟨run_sound (by decide) w0000111, List.forall_mem_cons.2 ⟨run_sound (by decide) w0001001,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w0001011, List.forall_mem_cons.2 ⟨run_sound (by decide) w0001101, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w0001111, List.forall_mem_cons.2 ⟨run_sound (by decide) w0010011, List.forall_mem_cons.2 ⟨run_sound (by decide) w0010101,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w0010111, List.forall_mem_cons.2 ⟨run_sound (by decide) w0011011, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w0011101, List.forall_mem_cons.2 ⟨run_sound (by decide) w0011111, List.forall_mem_cons.2 ⟨run_sound (by decide) w0101011,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w0101111, List.forall_mem_cons.2 ⟨run_sound (by decide) w0110111, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w0111111, List.forall_mem_cons.2 ⟨run_sound (by decide) w00000001, List.forall_mem_cons.2 ⟨run_sound (by decide) w00000011,
  List.forall_mem_cons.2 ⟨steps_sound w00000101_4 (run_sound (by decide) w00000101_36), List.forall_mem_cons.2 ⟨run_sound (by decide) w00000111,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w00001001, List.forall_mem_cons.2 ⟨run_sound (by decide) w00001011, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w00001101, List.forall_mem_cons.2 ⟨run_sound (by decide) w00001111, List.forall_mem_cons.2 ⟨run_sound (by decide) w00010011,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w00010101, List.forall_mem_cons.2 ⟨run_sound (by decide) w00010111, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w00011001, List.forall_mem_cons.2 ⟨run_sound (by decide) w00011011, List.forall_mem_cons.2 ⟨run_sound (by decide) w00011101,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w00011111, List.forall_mem_cons.2 ⟨run_sound (by decide) w00100101, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w00100111, List.forall_mem_cons.2 ⟨run_sound (by decide) w00101011, List.forall_mem_cons.2 ⟨run_sound (by decide) w00101101,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w00101111, List.forall_mem_cons.2 ⟨run_sound (by decide) w00110101, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w00110111, List.forall_mem_cons.2 ⟨run_sound (by decide) w00111011, List.forall_mem_cons.2 ⟨run_sound (by decide) w00111101,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w00111111, List.forall_mem_cons.2 ⟨run_sound (by decide) w01010111, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w01011011, List.forall_mem_cons.2 ⟨run_sound (by decide) w01011111, List.forall_mem_cons.2 ⟨run_sound (by decide) w01101111,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w01111111, List.forall_mem_cons.2 ⟨run_sound (by decide) w000000001, List.forall_mem_cons.2 ⟨run_sound
  (by decide) w000000011, List.forall_mem_cons.2 ⟨run_sound (by decide) w000000101, List.forall_mem_cons.2 ⟨run_sound (by decide) w000000111,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w000001001, List.forall_mem_cons.2 ⟨run_sound (by decide) w000001011, List.forall_mem_cons.2
  ⟨run_sound (by decide) w000001101, List.forall_mem_cons.2 ⟨run_sound (by decide) w000001111, List.forall_mem_cons.2 ⟨run_sound (by decide)
  w000010001, List.forall_mem_cons.2 ⟨run_sound (by decide) w000010011, List.forall_mem_cons.2 ⟨run_sound (by decide) w000010101,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w000010111, List.forall_mem_cons.2 ⟨run_sound (by decide) w000011001, List.forall_mem_cons.2
  ⟨run_sound (by decide) w000011011, List.forall_mem_cons.2 ⟨run_sound (by decide) w000011101, List.forall_mem_cons.2 ⟨run_sound (by decide)
  w000011111, List.forall_mem_cons.2 ⟨run_sound (by decide) w000100011, List.forall_mem_cons.2 ⟨run_sound (by decide) w000100101,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w000100111, List.forall_mem_cons.2 ⟨run_sound (by decide) w000101001, List.forall_mem_cons.2
  ⟨run_sound (by decide) w000101011, List.forall_mem_cons.2 ⟨run_sound (by decide) w000101101, List.forall_mem_cons.2 ⟨run_sound (by decide)
  w000101111, List.forall_mem_cons.2 ⟨run_sound (by decide) w000110011, List.forall_mem_cons.2 ⟨run_sound (by decide) w000110101,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w000110111, List.forall_mem_cons.2 ⟨run_sound (by decide) w000111001, List.forall_mem_cons.2
  ⟨run_sound (by decide) w000111011, List.forall_mem_cons.2 ⟨run_sound (by decide) w000111101, List.forall_mem_cons.2 ⟨run_sound (by decide)
  w000111111, List.forall_mem_cons.2 ⟨run_sound (by decide) w001001011, List.forall_mem_cons.2 ⟨run_sound (by decide) w001001101,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w001001111, List.forall_mem_cons.2 ⟨run_sound (by decide) w001010011, List.forall_mem_cons.2
  ⟨run_sound (by decide) w001010101, List.forall_mem_cons.2 ⟨run_sound (by decide) w001010111, List.forall_mem_cons.2 ⟨run_sound (by decide)
  w001011011, List.forall_mem_cons.2 ⟨run_sound (by decide) w001011101, List.forall_mem_cons.2 ⟨run_sound (by decide) w001011111,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w001100111, List.forall_mem_cons.2 ⟨run_sound (by decide) w001101011, List.forall_mem_cons.2
  ⟨run_sound (by decide) w001101101, List.forall_mem_cons.2 ⟨run_sound (by decide) w001101111, List.forall_mem_cons.2 ⟨run_sound (by decide)
  w001110101, List.forall_mem_cons.2 ⟨run_sound (by decide) w001110111, List.forall_mem_cons.2 ⟨run_sound (by decide) w001111011,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w001111101, List.forall_mem_cons.2 ⟨run_sound (by decide) w001111111, List.forall_mem_cons.2
  ⟨run_sound (by decide) w010101011, List.forall_mem_cons.2 ⟨run_sound (by decide) w010101111, List.forall_mem_cons.2 ⟨run_sound (by decide)
  w010110111, List.forall_mem_cons.2 ⟨run_sound (by decide) w010111011, List.forall_mem_cons.2 ⟨run_sound (by decide) w010111111,
  List.forall_mem_cons.2 ⟨run_sound (by decide) w011011111, List.forall_mem_cons.2 ⟨run_sound (by decide) w011101111, List.forall_mem_cons.2
  ⟨run_sound (by decide) w011111111, fun _ h => absurd h
  List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem repeated : words.all (fun r => Nat.ble 1 r.1 && Nat.ble r.1 9 && below (fun j => r.2.2.testBit j == r.2.1.testBit (j % r.1)) 18) = true := by decide +kernel

/-- `w` is a part of the repeated word. -/
def part (P w : Nat) (r : Nat × Nat × Nat) : Bool := Nat.beq (P % r.1) 0 && !below (fun s => !Nat.beq (Nat.shiftRight r.2.2 s % 2 ^ P) w) r.1

/-- Every word of length 1 to 9 is constant or a rotation of a repetition of one of the words. -/
theorem cover : below (fun p => below (fun w => Nat.beq w 0 || Nat.beq (w + 1) (2 ^ (p + 1)) || words.any (part (p + 1) w)) (2 ^ (p + 1))) 9 = true := by decide +kernel

theorem below_not {p : Nat → Bool} : ∀ {n : Nat}, below p n = false → ∃ k, k < n ∧ p k = false
  | 0, h => by exact Bool.noConfusion (show true = false from h)
  | n + 1, h => by
    have h : (p n && below p n) = false := h
    cases e : p n
    · exact ⟨n, by omega, e⟩
    · rw [e, Bool.true_and] at h
      obtain ⟨k, hk, g⟩ := below_not h
      exact ⟨k, by omega, g⟩

/-- **No fold beside a short period.** Let column `i` of a row with a leftmost black cell have a period `P ≤ 9` from some tick on. Then for every `b ≥ 4`
the XOR of the cells `i - b` and `i + b` is not eventually periodic. -/
theorem no_fold {x : Int → Bool} {lo : Int} (hlo : x lo = true) (hzero : ∀ p, p < lo → x p = false) (i : Int) {P : Nat} (hP : 0 < P) (h9 : P ≤ 9)
    (hc : ∃ T, ∀ t, T ≤ t → evol x (t + P) i = evol x t i) {b : Nat} (hb : 4 ≤ b) : ¬ EventuallyPeriodic (mirror x i b) := by
  obtain ⟨T, hc⟩ := hc
  have col : ∀ t, T ≤ t → evol x t i = evol x (T + (t - T) % P) i := fun t ht => by
    have := periodic_mul (f := fun t => evol x t i) hc ((t - T) / P) (T + (t - T) % P) (by omega)
    rw [Nat.add_assoc, show (t - T) % P + (t - T) / P * P = t - T by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _, show T + (t - T) = t by omega] at this
    exact this
  let w := Rule30EtherCutEdge.enc P fun k => evol x (T + k) i
  have bit : ∀ k, k < P → w.testBit k = evol x (T + k) i := fun k hk => by
    show (Rule30EtherCutEdge.enc _ _).testBit k = _
    rw [Rule30EtherCutEdge.testBit_enc]; simp [hk]
  have lt : w < 2 ^ P := Nat.lt_pow_two_of_testBit _ fun j hj => by
    show (Rule30EtherCutEdge.enc _ _).testBit j = _
    rw [Rule30EtherCutEdge.testBit_enc]; simp [Nat.not_lt.2 hj]
  have g := below_get cover (P - 1) (by omega)
  simp only [show P - 1 + 1 = P by omega] at g
  have g := below_get g w lt
  simp only [Bool.or_eq_true] at g
  rcases g with (z | z) | z
  · refine absurd ⟨T, false, fun t ht => ?_⟩ (Rule30FiniteConfigs.no_column_eventually_constant hlo hzero i)
    rw [col t ht, ← bit _ (Nat.mod_lt _ hP), Nat.eq_of_beq_eq_true z, Nat.zero_testBit]
  · refine absurd ⟨T, true, fun t ht => ?_⟩ (Rule30FiniteConfigs.no_column_eventually_constant hlo hzero i)
    have e : w = 2 ^ P - 1 := by have := Nat.eq_of_beq_eq_true z; omega
    rw [col t ht, ← bit _ (Nat.mod_lt _ hP), e, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (Nat.mod_lt _ hP)
  · obtain ⟨⟨p, v, V⟩, mem, h⟩ := List.any_eq_true.1 z
    simp only [part, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨d, h⟩ := h
    obtain ⟨s, hs, h⟩ := below_not h
    have h : V >>> s % 2 ^ P = w := Nat.eq_of_beq_eq_true (by revert h; cases Nat.beq (Nat.shiftRight V s % 2 ^ P) w <;> simp)
    have r := List.all_eq_true.1 repeated _ mem
    simp only [Bool.and_eq_true] at r
    have p0 : 1 ≤ p := Nat.le_of_ble_eq_true r.1.1
    have p9 : p ≤ 9 := Nat.le_of_ble_eq_true r.1.2
    have dvd : p ∣ P := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true d)
    refine not_periodic hlo hzero (P := p) (w := v) (T := T) (σ := s + T * (p - 1)) p0 (by omega) (fun t ht => ?_) (certs _ mem b hb)
    have m := Nat.mod_lt (t - T) hP
    have l := below_get r.2 (s + (t - T) % P) (by omega)
    rw [col t ht, ← bit _ m, ← h, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, eq_of_beq l]
    simp only [m, decide_true, Bool.true_and]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ dvd, ← Nat.add_mod, show t + (s + T * (p - 1)) = s + (t - T) + p * T by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_comm q]; omega, Nat.add_mul_mod_self_left]

end Ruliology.CellularAutomata.Rule30ShortPeriodFolds
